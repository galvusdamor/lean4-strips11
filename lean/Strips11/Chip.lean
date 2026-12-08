/-
  **THE CHIP GAME AND THE TOGGLE MODEL: the recoding, machine-checked.**

  Addendum 256 of `HANDOFF.md` records that the last open case of `c2` for closed tracks is
  *equivalent* to a chip game on a cycle, via the substitution `c_v := p_v XOR p_{v-1} XOR delta_v`.
  This file turns that recoding into theorems.

  * `defect eps p v` is the chip occupancy of site `v` for the toggle state `p`, with the licence
    bits `eps u` living on the EDGE `u -> nxt u` (so the toggle constant is `delta_v = eps (prv v)`).
  * `togStep` / `togRun` / `TogValid` are the toggle model; `chipStep` / `chipRun` / `ChipValid`
    the chip game (move the chip at `v` to `nxt v`, both chips vanish if `nxt v` was occupied).
  * `defect_togStep`: toggling `p` at `v` flips the occupancy of `v` and of `nxt v`, and of nothing
    else -- i.e. exactly one chip game move.
  * `chipStep_defect`: on a legal move, the chip step IS the toggle step.
  * `chip_valid_iff_toggle`, `chipRun_defect`, `chip_shortest_iff_toggle`: the legal move sequences
    of the two models from `p` resp. `defect eps p` are the SAME lists of sites, run to the same
    configuration.  Both models' `k_v` is the same `kcount`, so every statement about `k`-profiles
    transfers verbatim.
  * `defect_compl`, `defect_eq_iff`: the chip configuration does not determine the toggle state --
    the kernel of `defect eps` is exactly `{p, complement p}`.  This is the "value gauge"; it is
    also why the LAST link of addendum 256(3)'s chain is not a theorem as stated (see the comment
    at the end of the file).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.ChainProfile
import Strips11.DetEffect

set_option maxHeartbeats 1000000

namespace Strips11
namespace M4Chip

variable {n : ℕ}

/-! ### The cyclic successor and predecessor -/

/-- The cyclic successor, the tree's closed-track successor. -/
abbrev nxt (v : Fin n) : Fin n := M7Profile.succ v

/-- The cyclic predecessor. -/
def prv (v : Fin n) : Fin n :=
  ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by have := v.isLt; omega)⟩

@[simp] theorem prv_val (v : Fin n) : (prv v).val = (v.val + n - 1) % n := rfl

theorem nxt_inj {u v : Fin n} (h : nxt u = nxt v) : u = v := M7Profile.succ_inj h

theorem nxt_ne_self (hn : 2 ≤ n) (v : Fin n) : nxt v ≠ v := M7Profile.succ_ne hn v

theorem nxt_prv (v : Fin n) : nxt (prv v) = v := by
  have hn : 0 < n := by have := v.isLt; omega
  have hlt : v.val < n := v.isLt
  refine Fin.ext ?_
  show ((v.val + n - 1) % n + 1) % n = v.val
  rcases Nat.eq_zero_or_pos v.val with h | h
  · rw [h]
    have h0 : (0 + n - 1) = n - 1 := by omega
    rw [h0]
    have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Nat.mod_self]
  · have hv1 : v.val - 1 < n := by omega
    have h1 : v.val + n - 1 = (v.val - 1) + n := by omega
    rw [h1]
    have hmod : ((v.val - 1) + n) % n = (v.val - 1) % n := Nat.add_mod_right _ _
    rw [hmod]
    have hmod2 : (v.val - 1) % n = v.val - 1 := Nat.mod_eq_of_lt hv1
    rw [hmod2]
    have hsub : v.val - 1 + 1 = v.val := by omega
    rw [hsub]
    exact Nat.mod_eq_of_lt hlt

theorem prv_nxt (v : Fin n) : prv (nxt v) = v :=
  nxt_inj (u := prv (nxt v)) (v := v) (nxt_prv (nxt v))

theorem prv_ne_self (hn : 2 ≤ n) (v : Fin n) : prv v ≠ v := by
  intro h
  have h2 : nxt (prv v) = nxt v := by rw [h]
  rw [nxt_prv] at h2
  exact (nxt_ne_self hn v) h2.symm

theorem nxt_eq_iff {u v : Fin n} : nxt u = v ↔ u = prv v := by
  constructor
  · intro h; rw [← h, prv_nxt]
  · intro h; rw [h, nxt_prv]

theorem prv_eq_iff {u v : Fin n} : prv u = v ↔ u = nxt v := by
  constructor
  · intro h; rw [← h, nxt_prv]
  · intro h; rw [h, prv_nxt]

/-- Applying a `State.set`. -/
theorem state_set_apply {V : Type} [DecidableEq V] (s : State V) (l : Lit V) (w : V) :
    s.set l w = if w = l.var then l.val else s w := rfl

/-! ### Boolean helpers -/

theorem not_xor3 (a b c : Bool) : (!(a ^^ b ^^ c)) = ((!a) ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_not3 (a b c : Bool) : (a ^^ (!b) ^^ c) = (!(a ^^ b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ### The toggle model -/

/-- The **defect**: occupancy of site `v` for the toggle state `p`.  `eps u` is the flip installed
on the edge `u -> nxt u`, so the toggle constant at `v` is `eps (prv v)`, matching
`c_v = p_v XOR p_{v-1} XOR delta_v`. -/
def defect (eps p : Fin n → Bool) (v : Fin n) : Bool := p v ^^ p (prv v) ^^ eps (prv v)

/-- Toggle the variable `v`. -/
def togStep (p : Fin n → Bool) (v : Fin n) : Fin n → Bool := State.set p ⟨v, !(p v)⟩

/-- The toggle model's legal move sequences: `v` may be toggled iff `defect eps p v = true`. -/
def TogValid (eps p : Fin n → Bool) : List (Fin n) → Prop
  | [] => True
  | v :: t => defect eps p v = true ∧ TogValid eps (togStep p v) t

/-- Run the toggle model. -/
def togRun (p : Fin n → Bool) : List (Fin n) → Fin n → Bool
  | [] => p
  | v :: t => togRun (togStep p v) t

@[simp] theorem togRun_nil (p : Fin n → Bool) : togRun p [] = p := rfl

@[simp] theorem togRun_cons (p : Fin n → Bool) (v : Fin n) (t : List (Fin n)) :
    togRun p (v :: t) = togRun (togStep p v) t := rfl

theorem togRun_append (p : Fin n → Bool) (L₁ L₂ : List (Fin n)) :
    togRun p (L₁ ++ L₂) = togRun (togRun p L₁) L₂ := by
  induction L₁ generalizing p with
  | nil => rfl
  | cons v t ih => exact ih (togStep p v)

theorem togValid_append (eps p : Fin n → Bool) (L₁ L₂ : List (Fin n)) :
    TogValid eps p (L₁ ++ L₂) ↔ TogValid eps p L₁ ∧ TogValid eps (togRun p L₁) L₂ := by
  induction L₁ generalizing p with
  | nil => simp [TogValid]
  | cons v t ih =>
    show (defect eps p v = true ∧ TogValid eps (togStep p v) (t ++ L₂)) ↔
      (defect eps p v = true ∧ TogValid eps (togStep p v) t) ∧
        TogValid eps (togRun (togStep p v) t) L₂
    rw [ih (togStep p v)]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem togValid_of_append (eps p : Fin n → Bool) {L₁ L₂ : List (Fin n)}
    (h : TogValid eps p (L₁ ++ L₂)) : TogValid eps p L₁ :=
  ((togValid_append eps p L₁ L₂).1 h).1

/-! ### The chip game -/

/-- One chip move at site `v`: the chip leaves `v` and arrives at `nxt v`; if `nxt v` was
occupied, both chips vanish. -/
def chipStep (c : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  State.set (State.set c ⟨v, false⟩) ⟨nxt v, !(c (nxt v))⟩

/-- Legal chip move sequences: the moved site must be occupied. -/
def ChipValid (c : Fin n → Bool) : List (Fin n) → Prop
  | [] => True
  | v :: t => c v = true ∧ ChipValid (chipStep c v) t

/-- Run the chip game. -/
def chipRun (c : Fin n → Bool) : List (Fin n) → Fin n → Bool
  | [] => c
  | v :: t => chipRun (chipStep c v) t

@[simp] theorem chipRun_nil (c : Fin n → Bool) : chipRun c [] = c := rfl

@[simp] theorem chipRun_cons (c : Fin n → Bool) (v : Fin n) (t : List (Fin n)) :
    chipRun c (v :: t) = chipRun (chipStep c v) t := rfl

theorem chipRun_append (c : Fin n → Bool) (L₁ L₂ : List (Fin n)) :
    chipRun c (L₁ ++ L₂) = chipRun (chipRun c L₁) L₂ := by
  induction L₁ generalizing c with
  | nil => rfl
  | cons v t ih => exact ih (chipStep c v)

theorem chipValid_append (c : Fin n → Bool) (L₁ L₂ : List (Fin n)) :
    ChipValid c (L₁ ++ L₂) ↔ ChipValid c L₁ ∧ ChipValid (chipRun c L₁) L₂ := by
  induction L₁ generalizing c with
  | nil => simp [ChipValid]
  | cons v t ih =>
    show (c v = true ∧ ChipValid (chipStep c v) (t ++ L₂)) ↔
      (c v = true ∧ ChipValid (chipStep c v) t) ∧ ChipValid (chipRun (chipStep c v) t) L₂
    rw [ih (chipStep c v)]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem chipValid_of_append (c : Fin n → Bool) {L₁ L₂ : List (Fin n)}
    (h : ChipValid c (L₁ ++ L₂)) : ChipValid c L₁ :=
  ((chipValid_append c L₁ L₂).1 h).1

/-- **The local computation behind the recoding.**  Toggling `p` at `v` flips exactly the
occupancy of `v` and of `nxt v`. -/
theorem defect_togStep (hn : 2 ≤ n) (eps p : Fin n → Bool) (v w : Fin n) :
    defect eps (togStep p v) w =
      if w = v ∨ w = nxt v then !(defect eps p w) else defect eps p w := by
  have h1 : togStep p v w = if w = v then !(p v) else p w := state_set_apply ..
  have h2 : togStep p v (prv w) = if prv w = v then !(p v) else p (prv w) := state_set_apply ..
  unfold defect
  rw [h1, h2]
  by_cases hw : w = v
  · have hpv : prv w ≠ v := by rw [hw]; exact prv_ne_self hn v
    rw [if_pos hw, if_neg hpv, if_pos (Or.inl hw), hw]
    exact (not_xor3 (p v) (p (prv v)) (eps (prv v))).symm
  · by_cases hw2 : w = nxt v
    · have hpv : prv w = v := by rw [hw2, prv_nxt]
      rw [if_neg hw, if_pos hpv, if_pos (Or.inr hw2), hpv]
      exact xor_not3 (p w) (p v) (eps v)
    · have hpv : prv w ≠ v := by
        intro h; exact hw2 (by rw [← nxt_prv w]; rw [h])
      rw [if_neg hw, if_neg hpv, if_neg (not_or.mpr ⟨hw, hw2⟩)]

/-- A chip step, applied: `nxt v` flips, `v` empties, the rest is untouched. -/
theorem chipStep_apply (c : Fin n → Bool) (v w : Fin n) :
    chipStep c v w = if w = nxt v then !(c (nxt v)) else if w = v then false else c w := rfl

/-- **On a legal move the chip step is the toggle step.** -/
theorem chipStep_defect (hn : 2 ≤ n) (eps p : Fin n → Bool) (v : Fin n)
    (hv : defect eps p v = true) :
    chipStep (defect eps p) v = defect eps (togStep p v) := by
  funext w
  rw [chipStep_apply, defect_togStep hn]
  by_cases h2 : w = nxt v
  · rw [if_pos h2, if_pos (Or.inr h2), h2]
  · by_cases h1 : w = v
    · rw [if_neg h2, if_pos h1, if_pos (Or.inl h1), h1, hv]
      rfl
    · rw [if_neg h2, if_neg h1, if_neg (not_or.mpr ⟨h1, h2⟩)]

/-! ### The recoding theorems -/

/-- **The legal move sequences of the two models are the same lists of sites.** -/
theorem chip_valid_iff_toggle (hn : 2 ≤ n) (eps p : Fin n → Bool) (L : List (Fin n)) :
    ChipValid (defect eps p) L ↔ TogValid eps p L := by
  induction L generalizing p with
  | nil => exact iff_of_true trivial trivial
  | cons v t ih =>
    have hv := chipStep_defect hn eps p v
    constructor
    · intro h
      have h1 : defect eps p v = true := h.1
      refine ⟨h1, ?_⟩
      rw [← ih (togStep p v), ← hv h1]
      exact h.2
    · intro h
      refine ⟨h.1, ?_⟩
      rw [hv h.1]
      exact (ih (togStep p v)).2 h.2

/-- **The configurations agree too**: the chip configuration after a toggle sequence is the defect
of the final toggle state. -/
theorem chipRun_defect (hn : 2 ≤ n) (eps p : Fin n → Bool) (L : List (Fin n))
    (h : TogValid eps p L) :
    chipRun (defect eps p) L = defect eps (togRun p L) := by
  induction L generalizing p with
  | nil => rfl
  | cons v t ih =>
    have h1 : defect eps p v = true := h.1
    show chipRun (chipStep (defect eps p) v) t = defect eps (togRun (togStep p v) t)
    rw [chipStep_defect hn eps p v h1]
    exact ih (togStep p v) h.2

/-- **The site lists of a chip instance and of the corresponding toggle instance coincide**, so
every statement about the per-site move counts `k_v` transfers verbatim. -/
theorem chip_shortest_iff_toggle (hn : 2 ≤ n) (eps p : Fin n → Bool)
    (Good : (Fin n → Bool) → Prop) :
    {L : List (Fin n) | ChipValid (defect eps p) L ∧ Good (chipRun (defect eps p) L)}
      = {L : List (Fin n) | TogValid eps p L ∧ Good (defect eps (togRun p L))} := by
  ext L
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (chip_valid_iff_toggle hn eps p L).1 h1
    exact ⟨h3, by rw [← chipRun_defect hn eps p L h3]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(chip_valid_iff_toggle hn eps p L).2 h1,
      by rw [chipRun_defect hn eps p L h1]; exact h2⟩

/-! ### The gauge: the chip configuration does not determine the toggle state -/

/-- Pointwise complement of a toggle state. -/
def neg (p : Fin n → Bool) : Fin n → Bool := fun v => !(p v)

/-- Complementing every variable leaves every defect unchanged. -/
theorem defect_neg (eps p : Fin n → Bool) : defect eps (neg p) = defect eps p := by
  funext v
  unfold defect neg
  cases p v <;> cases p (prv v) <;> cases eps (prv v) <;> rfl

theorem neg_ne (hn : 1 ≤ n) (p : Fin n → Bool) : p ≠ neg p := by
  intro h
  have h0 : p ⟨0, hn⟩ = !(p ⟨0, hn⟩) := congrFun h ⟨0, hn⟩
  cases hp : p ⟨0, hn⟩
  · rw [hp] at h0; exact Bool.noConfusion h0
  · rw [hp] at h0; exact Bool.noConfusion h0

/-! ### The per-site move count -/

/-- The number of moves out of site `v` in a chip/toggle sequence. -/
def kcount (L : List (Fin n)) (v : Fin n) : ℕ := (L.filter (fun u => decide (u = v))).length

/-- The per-site count of a plan is the `k` count of its written-variable list. -/
theorem writesB_eq (v : Fin n) (a : Action (Fin n)) : writesB v a = decide (a.eff.var = v) := rfl

theorem wcnt_eq_kcount {π : List (Action (Fin n))} (v : Fin n) :
    M7Profile.wcnt π v = kcount (π.map (fun a => a.eff.var)) v := by
  have h1 : kcount (π.map (fun a => a.eff.var)) v
      = (π.filter (fun a => decide (a.eff.var = v))).length := by
    unfold kcount
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1, M7Profile.wcnt]
  exact congrArg List.length (List.filter_congr (fun a _ => writesB_eq v a))

/-! ### Closed tracks with a bijective licence -/

/-- **The bijective-licence closed track.**  Every edge carries both actions, each writing
`b xor eps u` from precondition `b`, and every action of the task is of that form. -/
def BijLicence (eps : Fin n → Bool) (T : Task (Fin n)) : Prop :=
  (∀ (u : Fin n) (b : Bool),
      (⟨⟨u, b⟩, ⟨nxt u, Bool.xor b (eps u)⟩⟩ : Action (Fin n)) ∈ T.acts) ∧
    (∀ a ∈ T.acts, a.eff.var = nxt a.pre.var ∧ a.eff.val = Bool.xor a.pre.val (eps a.pre.var))

theorem noOpFree_head {p : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : NoOpFree p (a :: t)) : ¬ p.Sat a.eff :=
  h [] t a rfl

theorem noOpFree_tail {p : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : NoOpFree p (a :: t)) : NoOpFree (step p a) t := by
  intro π₁ π₂ b hdec
  exact h (a :: π₁) π₂ b (by rw [hdec]; rfl)

theorem set_congr {V : Type} [DecidableEq V] {s : State V} {l l' : Lit V}
    (hv : l.var = l'.var) (hval : l.val = l'.val) : s.set l = s.set l' := by
  funext w
  rw [state_set_apply, state_set_apply, hv, hval]

theorem xor_eq_split {b e q : Bool} (h : Bool.xor (Bool.xor q b) e = true) : Bool.xor b e = !q := by
  rw [Bool.xor_assoc] at h
  cases q
  · simpa using h
  · simpa using h

/-- **A legal action is exactly the toggle of the written variable.** -/
theorem step_eq_togStep {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T)
    {p : State (Fin n)} {a : Action (Fin n)} (ha : a ∈ T.acts) (hpre : p.Sat a.pre)
    (hocc : defect eps p a.eff.var = true) : step p a = togStep p a.eff.var := by
  obtain ⟨heff, hval⟩ := hT.2 a ha
  have hsat : p a.pre.var = a.pre.val := hpre
  have hdef : Bool.xor (Bool.xor (p a.eff.var) (p (prv a.eff.var))) (eps (prv a.eff.var)) = true :=
    hocc
  rw [heff, prv_nxt] at hdef
  have hkey : Bool.xor a.pre.val (eps a.pre.var) = !(p a.eff.var) := by
    rw [← hsat, heff]
    exact xor_eq_split hdef
  refine set_congr rfl ?_
  show a.eff.val = !(p a.eff.var)
  rw [hval, hkey]

/-- **The reduction, step by step**: a no-op-free legal plan of a bijectively-licensed closed track
is a legal chip sequence, with the same final configuration (read as a defect). -/
theorem bij_plan_chip {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T) (hn : 2 ≤ n)
    {p : State (Fin n)} {π : List (Action (Fin n))}
    (hvalid : T.Valid p π) (hnoop : NoOpFree p π) :
    ChipValid (defect eps p) (π.map (fun a => a.eff.var)) ∧
      chipRun (defect eps p) (π.map (fun a => a.eff.var)) = defect eps (run p π) := by
  induction π generalizing p with
  | nil => exact ⟨trivial, rfl⟩
  | cons a t ih =>
    obtain ⟨ha, hpre, hrest⟩ := hvalid
    have hsat : p a.pre.var = a.pre.val := hpre
    obtain ⟨heff, hval⟩ := hT.2 a ha
    -- the moved site is occupied
    have hdef : defect eps p a.eff.var = true := by
      rcases hb : defect eps p a.eff.var with _ | _
      · exfalso
        -- defect = false forces the write to be a no-op
        have hdef' : Bool.xor (Bool.xor (p a.eff.var) (p (prv a.eff.var))) (eps (prv a.eff.var))
            = false := hb
        rw [heff, prv_nxt] at hdef'
        have hkey : Bool.xor a.pre.val (eps a.pre.var) = p a.eff.var := by
          rw [← hsat, heff]
          cases q : p (nxt a.pre.var) <;> cases b : a.pre.val <;> cases e : eps a.pre.var <;>
            simp_all
        exact noOpFree_head hnoop (by rw [State.Sat, hval, hkey])
      · rfl
    have hstep : step p a = togStep p a.eff.var := step_eq_togStep hT ha hpre hdef
    have hchipstep : chipStep (defect eps p) a.eff.var = defect eps (step p a) := by
      rw [hstep]
      exact chipStep_defect hn eps p a.eff.var hdef
    have hrec := ih (p := step p a) hrest (noOpFree_tail hnoop)
    constructor
    · show defect eps p a.eff.var = true ∧
        ChipValid (chipStep (defect eps p) a.eff.var) (t.map (fun a => a.eff.var))
      rw [hchipstep]
      exact ⟨hdef, hrec.1⟩
    · show chipRun (chipStep (defect eps p) a.eff.var) (t.map (fun a => a.eff.var))
        = defect eps (run (step p a) t)
      rw [hchipstep]
      exact hrec.2

/-- The action a bijectively-licensed closed track offers for the write of `v` from state `p`. -/
def mkAct (eps : Fin n → Bool) (p : State (Fin n)) (v : Fin n) : Action (Fin n) :=
  ⟨⟨prv v, p (prv v)⟩, ⟨v, Bool.xor (p (prv v)) (eps (prv v))⟩⟩

/-- The plan that performs the chip sequence `L`, in the bijectively-licensed closed track. -/
def mkActs (eps : Fin n → Bool) (p : State (Fin n)) : List (Fin n) → List (Action (Fin n))
  | [] => []
  | v :: t => mkAct eps p v :: mkActs eps (togStep p v) t

theorem mkAct_mem {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T)
    (p : State (Fin n)) (v : Fin n) : mkAct eps p v ∈ T.acts := by
  have h := hT.1 (prv v) (p (prv v))
  rwa [nxt_prv] at h

theorem mkAct_pre (eps : Fin n → Bool) (p : State (Fin n)) (v : Fin n) :
    p.Sat (mkAct eps p v).pre := rfl

/-- **Every legal chip sequence is a plan** of the bijectively-licensed closed track: the write of
`v` is forced, so the site list determines the action list.  Together with `bij_plan_chip` this is
the two-way correspondence between chip sequences and no-op-free plans. -/
theorem mkActs_spec {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T) (hn : 2 ≤ n)
    (p : State (Fin n)) (L : List (Fin n)) (hL : ChipValid (defect eps p) L) :
    T.Valid p (mkActs eps p L) ∧
      (mkActs eps p L).map (fun a => a.eff.var) = L ∧
        run p (mkActs eps p L) = togRun p L := by
  induction L generalizing p with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons v t ih =>
    obtain ⟨hv, hrest⟩ := hL
    have hstep : step p (mkAct eps p v) = togStep p v := by
      have hpre : p (mkAct eps p v).pre.var = (mkAct eps p v).pre.val := rfl
      have hocc : defect eps p (mkAct eps p v).eff.var = true := hv
      exact step_eq_togStep hT (mkAct_mem hT p v) hpre hocc
    have hchip : chipStep (defect eps p) v = defect eps (togStep p v) :=
      chipStep_defect hn eps p v hv
    have hIH := ih (p := togStep p v) (by rw [← hchip]; exact hrest)
    refine ⟨⟨mkAct_mem hT p v, mkAct_pre eps p v, ?_⟩, ?_, ?_⟩
    · rw [hstep]; exact hIH.1
    · show v :: (mkActs eps (togStep p v) t).map (fun a => a.eff.var) = v :: t
      rw [hIH.2.1]
    · show run (step p (mkAct eps p v)) (mkActs eps (togStep p v) t) = togRun (togStep p v) t
      rw [hstep]
      exact hIH.2.2

/-- **The two-way correspondence of sequences**, packaged: every legal chip sequence is the site
list of a valid plan of the task with the same run (read through `togRun`), and every no-op-free
valid plan is a legal chip sequence.  The only asymmetry is no-op-freeness, which is not a
restriction on shortest plans (`DetEffect.noOpFree_of_shortest`). -/
theorem chip_seq_two_way {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T) (hn : 2 ≤ n)
    (p : State (Fin n)) :
    (∀ L : List (Fin n), ChipValid (defect eps p) L →
        ∃ π : List (Action (Fin n)), T.Valid p π ∧ π.map (fun a => a.eff.var) = L ∧
          run p π = togRun p L) ∧
      (∀ π : List (Action (Fin n)), T.Valid p π → NoOpFree p π →
        ChipValid (defect eps p) (π.map (fun a => a.eff.var))) := by
  refine ⟨fun L hL => ?_, fun π hπ hnoop => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mkActs_spec hT hn p L hL
    exact ⟨mkActs eps p L, h1, h2, h3⟩
  · exact (bij_plan_chip hT hn hπ hnoop).1

/-- **The reduction, for a shortest plan**: every shortest plan of a bijectively-licensed closed
track yields a legal chip sequence from `defect eps T.init` with the SAME length and the SAME
per-site counts. -/
theorem bij_shortest_plan_chip {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T)
    (hn : 2 ≤ n) (hsol : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ChipValid (defect eps T.init) (π.map (fun a => a.eff.var)) ∧
        (∀ v : Fin n, kcount (π.map (fun a => a.eff.var)) v = M7Profile.wcnt π v) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  have hnoop := DetEffect.noOpFree_of_shortest hπ hlen
  obtain ⟨hc, _⟩ := bij_plan_chip hT hn hπ.1 hnoop
  exact ⟨π, hπ, hlen, hc, fun v => (wcnt_eq_kcount v).symm⟩

/-! ### The conjecture, and the transfer between the models -/

/-- **`CHIP-CYCLE` for one instance**: every minimum-length chip sequence from `c` to `C` uses some
site at most twice. -/
def ChipCycle (c C : Fin n → Bool) : Prop :=
  ∀ L : List (Fin n), ChipValid c L → chipRun c L = C →
    (∀ L' : List (Fin n), ChipValid c L' → chipRun c L' = C → L.length ≤ L'.length) →
      ∃ v : Fin n, kcount L v ≤ 2

/-- **`CHIP-CYCLE` is exactly the toggle statement for the defect class of `C`.**  Note the target:
the chip configuration `C` corresponds to the *set* `{P | defect eps P = C}` of toggle states, i.e.
to a full gauge orbit `{P, complement P}` -- see `defect_neg` and `defect_eq_iff`. -/
theorem chipCycle_iff_toggle (hn : 2 ≤ n) (eps p : Fin n → Bool) (C : Fin n → Bool) :
    ChipCycle (defect eps p) C ↔
      ∀ L : List (Fin n), TogValid eps p L → defect eps (togRun p L) = C →
        (∀ L' : List (Fin n), TogValid eps p L' → defect eps (togRun p L') = C →
          L.length ≤ L'.length) →
        ∃ v : Fin n, kcount L v ≤ 2 := by
  constructor
  · intro h L hv hd hmin
    refine h L ((chip_valid_iff_toggle hn eps p L).2 hv) ?_ ?_
    · rw [chipRun_defect hn eps p L hv]; exact hd
    · intro L' hc' hd'
      have hv' := (chip_valid_iff_toggle hn eps p L').1 hc'
      exact hmin L' hv' (by rw [← chipRun_defect hn eps p L' hv']; exact hd')
  · intro h L hc hd hmin
    have hv := (chip_valid_iff_toggle hn eps p L).1 hc
    refine h L hv ?_ ?_
    · rw [← chipRun_defect hn eps p L hv]; exact hd
    · intro L' hv' hd'
      exact hmin L' ((chip_valid_iff_toggle hn eps p L').2 hv')
        (by rw [chipRun_defect hn eps p L' hv']; exact hd')

/-- **Single-target `CHIP-CYCLE` gives it for arbitrary target SETS**: a sequence that is shortest to
a set already has its own endpoint as the only target that matters.  This is the form the closed
track reduction actually needs (the chip target is the defect image of a goal set). -/
theorem chipCycle_set (c : Fin n → Bool) (S : (Fin n → Bool) → Prop)
    (h : ∀ C, ChipCycle c C) :
    ∀ L : List (Fin n), ChipValid c L → S (chipRun c L) →
      (∀ L' : List (Fin n), ChipValid c L' → S (chipRun c L') → L.length ≤ L'.length) →
      ∃ v : Fin n, kcount L v ≤ 2 := by
  intro L hc hs hmin
  exact h (chipRun c L) L hc rfl
    (fun L' hc' hEq => hmin L' hc' (by rw [hEq]; exact hs))

/-! ### The kernel of the defect map -/

theorem xor_cross {a b c d : Bool} (h : Bool.xor a b = Bool.xor c d) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem xor_eq_false_iff {a b : Bool} : (Bool.xor a b = false) ↔ a = b := by
  cases a <;> cases b <;> simp

theorem xor_eq_true_iff {a b : Bool} : (Bool.xor a b = true) ↔ a = !b := by
  cases a <;> cases b <;> simp

/-- A function `Fin n -> Bool` that is invariant under `nxt` is constant. -/
theorem bool_const_of_nxt {r : Fin n → Bool} (h : ∀ u, r (nxt u) = r u) :
    ∀ u v : Fin n, r u = r v := by
  have key : ∀ (m : ℕ) (hm : m < n) (h0 : 0 < n), r ⟨m, hm⟩ = r ⟨0, h0⟩ := by
    intro m
    induction m with
    | zero => intro hm h0; rfl
    | succ k ih =>
      intro hm h0
      have hk : k < n := by omega
      have e : (⟨k + 1, hm⟩ : Fin n) = nxt ⟨k, hk⟩ := by
        refine Fin.ext ?_
        show k + 1 = (k + 1) % n
        rw [Nat.mod_eq_of_lt hm]
      rw [e, h, ih hk h0]
  intro u v
  have hu : 0 < n := by have := u.isLt; omega
  have hv : 0 < n := by have := v.isLt; omega
  show r ⟨u.val, u.isLt⟩ = r ⟨v.val, v.isLt⟩
  rw [key u.val u.isLt hu, key v.val v.isLt hv]

/-- **The kernel of the defect map is exactly the pair `{p, complement p}`**: the recoding is
two-to-one, and the chip configuration provably does not determine the toggle state. -/
theorem defect_eq_iff (hn : 1 ≤ n) (eps p q : Fin n → Bool) :
    defect eps p = defect eps q ↔ p = q ∨ p = neg q := by
  constructor
  · intro h
    have hstep : ∀ u : Fin n,
        Bool.xor (p (nxt u)) (q (nxt u)) = Bool.xor (p u) (q u) := by
      intro u
      have hh : defect eps p (nxt u) = defect eps q (nxt u) := by rw [h]
      unfold defect at hh
      rw [prv_nxt] at hh
      exact xor_cross (Bool.xor_left_inj.1 hh)
    have hconst := bool_const_of_nxt (r := fun u => Bool.xor (p u) (q u)) hstep
    rcases hc : Bool.xor (p ⟨0, hn⟩) (q ⟨0, hn⟩) with _ | _
    · left
      funext v
      have hv := hconst v ⟨0, hn⟩
      rw [hc] at hv
      exact xor_eq_false_iff.1 hv
    · right
      funext v
      have hv := hconst v ⟨0, hn⟩
      rw [hc] at hv
      show p v = !(q v)
      exact xor_eq_true_iff.1 hv
  · rintro (rfl | h)
    · rfl
    · rw [h]
      exact defect_neg eps q

end M4Chip
end Strips11

/-! ### The gauge obstruction, machine-checked on a two-site instance

The chip configuration is the defect, and `defect_eq_iff` says the defect map is two-to-one with
kernel `{p, complement p}`.  So a chip instance determines its target only up to complement, while a
closed track's goal fixes a *state*.  Below is the smallest case in which the two instances have
different minimum length: `n = 2`, licence on the edges `eps 0 = true`, `eps 1 = false` (so the
toggle constant is `delta 0 = false`, `delta 1 = true`).  The start state `0,0` and the target state
`1,1` have the SAME chip configuration, so the chip instance is solved by the empty sequence while
the toggle instance is not.  Hence the correspondence does not preserve minimum length, and
"CHIP-CYCLE for this chip instance" cannot imply "every shortest plan to `1,1` has a cheap site". -/

namespace Strips11
namespace Gauge2

/-- The licence on the two edges: edge `0` flips, edge `1` does not. -/
def eps2 : Fin 2 → Bool := fun v => decide (v = 0)

/-- The all-false state. -/
def z2 : Fin 2 → Bool := fun _ => false

/-- The all-true state, which is the complement of `z2`. -/
def o2 : Fin 2 → Bool := fun _ => true

theorem neg_z2 : Strips11.M4Chip.neg z2 = o2 := rfl

theorem z2_ne_o2 : z2 ≠ o2 := by
  intro h
  have h0 : z2 0 = o2 0 := congrFun h 0
  exact absurd h0 (by decide)

/-- **The value gauge**: two different states, one chip configuration. -/
theorem same_chip_config : Strips11.M4Chip.defect eps2 z2 = Strips11.M4Chip.defect eps2 o2 := by
  rw [← neg_z2]
  exact Strips11.M4Chip.defect_neg eps2 z2

/-- **The chip instance is solved by the empty sequence**, the toggle instance is not. -/
theorem chip_empty :
    Strips11.M4Chip.ChipValid (Strips11.M4Chip.defect eps2 z2) [] ∧
      Strips11.M4Chip.chipRun (Strips11.M4Chip.defect eps2 z2) [] =
        Strips11.M4Chip.defect eps2 o2 :=
  ⟨trivial, same_chip_config⟩

/-- **The obstruction, in one statement.**  A chip instance solved in zero moves, and a toggle task
whose start and target are distinct (so not solved in zero moves), with the same chip data. -/
theorem gauge_obstruction :
    Strips11.M4Chip.chipRun (Strips11.M4Chip.defect eps2 z2) [] =
        Strips11.M4Chip.defect eps2 o2 ∧
      z2 ≠ o2 ∧ Strips11.M4Chip.defect eps2 z2 = Strips11.M4Chip.defect eps2 o2 :=
  ⟨rfl, z2_ne_o2, same_chip_config⟩

end Gauge2
end Strips11

/-! ### Axiom audit -/

#print axioms Strips11.M4Chip.chip_valid_iff_toggle
#print axioms Strips11.M4Chip.chipRun_defect
#print axioms Strips11.M4Chip.chip_shortest_iff_toggle
#print axioms Strips11.M4Chip.chipCycle_iff_toggle
#print axioms Strips11.M4Chip.defect_eq_iff
#print axioms Strips11.M4Chip.bij_plan_chip
#print axioms Strips11.M4Chip.bij_shortest_plan_chip
#print axioms Strips11.M4Chip.wcnt_eq_kcount
#print axioms Strips11.M4Chip.chipCycle_set
#print axioms Strips11.M4Chip.chip_seq_two_way
#print axioms Strips11.M4Chip.mkActs_spec
#print axioms Strips11.Gauge2.gauge_obstruction
#print axioms Strips11.Gauge2.chip_empty
