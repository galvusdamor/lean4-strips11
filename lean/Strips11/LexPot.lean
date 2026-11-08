/-
  LEXICOGRAPHIC POTENTIALS: dimension adds nothing, and on the closed track the class is EMPTY
  (swarm smw7y7bn2 m2; addendum 188).

  lex_run_bound / lex_minLen_bound : a strictly lex-descending sequence in a box x i <= b i has
  distinct entries, so minLen T + 1 <= prod (b i + 1) -- DIMENSION ADDS NOTHING beyond the range
  product.  not_descends_of_cycle : a cycle of state-changing legal steps through a reachable state
  kills every potential into ANY type with an asymmetric relation (not just Nat, not just 1-dim);
  not_descends_of_same_pre is the gate shape (same precondition literal, opposite writes).
  On gateT: gateT_effective_cycle (copying false up 0->1->...->L makes all-false reachable) gives
  gateT_no_lex_potential (no k, no box), gateT_no_potential, gateT_not_descendsReach, gateT_long_runs.
  So NO potential of any dimension certifies anything on gateT -- which is exactly solved
  (GateExact), so the law is a theorem while no potential proves it.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **LEXICOGRAPHIC POTENTIALS OF DIMENSION k: the transfer theorem, and its exact
  obstruction on the closed track**  (swarm smw7y7bn2, member m2, direction d2.)

  PART 1 (`lex_run_bound`, `lex_minLen_bound`).  If every no-op-free legal step strictly
  lex-decreases a potential `Phi : State V -> Fin k -> Nat` whose `i`-th coordinate stays
  inside `[0, b i]`, then every no-op-free legal run has length at most
  `prod i, (b i + 1) - 1`, hence `minLen + 1 <= prod i, (b i + 1)`.  Proved for ARBITRARY
  tasks, ANY dimension `k`, ANY box `b`: the values of `Phi` along such a run form a strictly
  lex-descending sequence of DISTINCT box elements, and the box has exactly `prod (b i + 1)`
  elements.  No arithmetic encoding, no telescoping: the count is the whole proof.

  PART 2 (`not_descends_of_cycle`, `gateT_no_potential`, `gateT_no_lex_potential`).  The
  obstruction that decides the technique, in arbitrary codomain and arbitrary dimension:
  a potential into ANY type carrying an asymmetric relation cannot descend along a cycle of
  state-changing legal steps through a REACHABLE state.  The closed track's parametric family
  `M4Gate.gateT L` has such a cycle for every `L >= 1`, because its two gate actions
  `gw L true` and `gw L false` share the precondition `x_L = false` and write opposite values
  to `x_0`: the reachable all-false state `st L L` and the unit state `x_0 = true` form a
  two-cycle of effective steps.  Hence NO lexicographic potential of ANY dimension into ANY
  box certifies `gateT L`, and the class of dimension-2 potentials with range `O(n^2)` is not
  merely hard to find for the closed track -- it is EMPTY.

  Axioms: propext, Classical.choice, Quot.sound (no `sorry`).
-/
import Strips11.GateTrack
import Strips11.L4Energy

set_option maxHeartbeats 1000000

namespace Strips11
namespace LexPot

universe u

variable {V : Type u} [DecidableEq V]

/-! ## Part 1: lexicographic descent into a box -/

/-- Lexicographic comparison of `k`-tuples of naturals at the first differing index. -/
def LexLt {k : ℕ} (x y : Fin k → ℕ) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → x j = y j) ∧ x i < y i

theorem lexLt_irrefl {k : ℕ} (x : Fin k → ℕ) : ¬ LexLt x x := by
  rintro ⟨i, -, h⟩
  exact absurd h (lt_irrefl _)

theorem lexLt_trans {k : ℕ} {x y z : Fin k → ℕ} (h₁ : LexLt x y) (h₂ : LexLt y z) :
    LexLt x z := by
  obtain ⟨i, hi, hlt⟩ := h₁
  obtain ⟨i', hi', hlt'⟩ := h₂
  rcases lt_trichotomy i i' with h | h | h
  · refine ⟨i, fun j hj => (hi j hj).trans (hi' j (lt_trans hj h)), ?_⟩
    have h2 : y i = z i := hi' i h
    omega
  · subst h
    exact ⟨i, fun j hj => (hi j hj).trans (hi' j hj), by omega⟩
  · refine ⟨i', fun j hj => (hi j (lt_trans hj h)).trans (hi' j hj), ?_⟩
    have h1 : x i' = y i' := hi i' h
    omega

theorem lexLt_asymm {k : ℕ} {x y : Fin k → ℕ} (h : LexLt x y) : ¬ LexLt y x :=
  fun h' => lexLt_irrefl x (lexLt_trans h h')

/-! ### Lists whose consecutive entries strictly descend -/

/-- Consecutive entries strictly descend lexicographically. -/
def Desc {k : ℕ} : List (Fin k → ℕ) → Prop
  | [] => True
  | x :: t => (∀ y, t.head? = some y → LexLt y x) ∧ Desc t

/-- In a descending list every later entry is lexicographically below the first. -/
theorem desc_singleton {k : ℕ} (x : Fin k → ℕ) : Desc [x] := by
  refine ⟨?_, trivial⟩
  intro y hy
  simp at hy

theorem desc_head_lt {k : ℕ} {l : List (Fin k → ℕ)} {x : Fin k → ℕ}
    (h : Desc (x :: l)) : ∀ z ∈ l, LexLt z x := by
  induction l generalizing x with
  | nil =>
      intro z hz
      simp at hz
  | cons y t ih =>
      have hy : LexLt y x := h.1 y rfl
      intro z hz
      rcases List.mem_cons.mp hz with heq | hz
      · rw [heq]; exact hy
      · exact lexLt_trans (ih h.2 z hz) hy

/-- A descending list has no repeated entry. -/
theorem desc_nodup {k : ℕ} : ∀ {l : List (Fin k → ℕ)}, Desc l → l.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
      refine List.Nodup.cons ?_ (desc_nodup h.2)
      intro hx
      exact lexLt_irrefl x (desc_head_lt h x hx)

/-- A nodup list of box elements is no longer than the box. -/
theorem nodup_box_bound {k : ℕ} {b : Fin k → ℕ} {l : List (Fin k → ℕ)}
    (hbox : ∀ x ∈ l, ∀ i, x i ≤ b i) (hnd : l.Nodup) :
    l.length ≤ ∏ i, (b i + 1) := by
  have hsub : l.toFinset ⊆ Fintype.piFinset (fun i : Fin k => Finset.range (b i + 1)) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hbox x (by simpa using hx) i)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Fintype.piFinset (fun i : Fin k => Finset.range (b i + 1))).card :=
        Finset.card_le_card hsub
    _ = ∏ i, (b i + 1) := by simp [Fintype.card_piFinset]

/-! ### The potential values along a run -/

/-- The list of potential values along a run. -/
def potL {k : ℕ} (Φ : State V → Fin k → ℕ) (s : State V) :
    List (Action V) → List (Fin k → ℕ)
  | [] => [Φ s]
  | a :: t => Φ s :: potL Φ (step s a) t

theorem potL_head {k : ℕ} (Φ : State V → Fin k → ℕ) (s : State V)
    (π : List (Action V)) : (potL Φ s π).head? = some (Φ s) := by
  cases π with
  | nil => rfl
  | cons a t => rfl

theorem potL_ne_nil {k : ℕ} (Φ : State V → Fin k → ℕ) (s : State V) (π : List (Action V)) :
    potL Φ s π ≠ [] := by
  cases π with
  | nil => simp [potL]
  | cons a t => simp [potL]

theorem potL_length {k : ℕ} (Φ : State V → Fin k → ℕ) (s : State V) (π : List (Action V)) :
    (potL Φ s π).length = π.length + 1 := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih => simp [potL, ih]

theorem potL_mem {k : ℕ} (Φ : State V → Fin k → ℕ) (s : State V) (π : List (Action V))
    {x : Fin k → ℕ} (hx : x ∈ potL Φ s π) : ∃ t : State V, x = Φ t := by
  induction π generalizing s with
  | nil =>
      simp only [potL, List.mem_singleton] at hx
      exact ⟨s, hx⟩
  | cons a t ih =>
      simp only [potL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨s, rfl⟩
      · exact ih (step s a) hx

/-- The potential values along a no-op-free run strictly descend. -/
theorem potL_desc {k : ℕ} {T : Task V} {Φ : State V → Fin k → ℕ}
    (hdesc : ∀ (s : State V) (a : Action V), a ∈ T.acts → s.Sat a.pre → step s a ≠ s →
      LexLt (Φ (step s a)) (Φ s))
    {s : State V} {π : List (Action V)} (h : M5L4.Eff T s π) : Desc (potL Φ s π) := by
  induction h with
  | nil s => exact desc_singleton (Φ s)
  | @cons s a t ha hp hch ht ih =>
      refine ⟨?_, ih⟩
      intro y hy
      rw [potL_head] at hy
      have hyv : y = Φ (step s a) := (Option.some.inj hy).symm
      rw [hyv]
      exact hdesc s a ha hp hch

/-- **The transfer theorem.**  A `k`-dimensional box potential bounds every no-op-free legal
run by the size of its box. -/
theorem lex_run_bound {k : ℕ} {T : Task V} {Φ : State V → Fin k → ℕ} {b : Fin k → ℕ}
    (hbox : ∀ (s : State V) (i : Fin k), Φ s i ≤ b i)
    (hdesc : ∀ (s : State V) (a : Action V), a ∈ T.acts → s.Sat a.pre → step s a ≠ s →
      LexLt (Φ (step s a)) (Φ s))
    {s : State V} {π : List (Action V)} (h : M5L4.Eff T s π) :
    π.length + 1 ≤ ∏ i, (b i + 1) := by
  have hbox' : ∀ x ∈ potL Φ s π, ∀ i, x i ≤ b i := by
    intro x hx i
    obtain ⟨t, rfl⟩ := potL_mem Φ s π hx
    exact hbox t i
  have hb := nodup_box_bound hbox' (desc_nodup (potL_desc hdesc h))
  have hlen := potL_length Φ s π
  omega

/-- **The run bound for `minLen`.**  A `k`-dimensional box potential bounds the shortest plan
by the size of the box. -/
theorem lex_minLen_bound {n : ℕ} {T : Task (Fin n)} {k : ℕ} {Φ : State (Fin n) → Fin k → ℕ}
    {b : Fin k → ℕ}
    (hbox : ∀ (s : State (Fin n)) (i : Fin k), Φ s i ≤ b i)
    (hdesc : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → s.Sat a.pre →
      step s a ≠ s → LexLt (Φ (step s a)) (Φ s))
    (h : T.Solvable) : Witness.minLen T + 1 ≤ ∏ i, (b i + 1) := by
  obtain ⟨σ, hsolve, -⟩ := Witness.minLen_spec h
  obtain ⟨π', heff, hrun, hshort⟩ := M5L4.exists_eff_of_valid T.init σ hsolve.1
  have hbound := lex_run_bound hbox hdesc heff
  have hplan : T.Solves π' :=
    ⟨M5L4.eff_valid heff, fun l hl => by rw [hrun]; exact hsolve.2 l hl⟩
  have := Witness.minLen_le hplan
  omega

/-! ## Part 2: the obstruction, in arbitrary codomain and dimension -/

/-- **A potential into any asymmetric order cannot descend round a cycle of state-changing
legal steps through a reachable state.** -/
theorem not_descends_of_cycle {α : Type*} {r : α → α → Prop}
    (hr : ∀ x y : α, r x y → ¬ r y x)
    {T : Task V} {Φ : State V → α} {s s' : State V} {a a' : Action V}
    (hs : M5L4.Reachable T s) (ha : a ∈ T.acts) (ha' : a' ∈ T.acts)
    (hp : s.Sat a.pre) (hsa : step s a = s')
    (hp' : s'.Sat a'.pre) (hs' : step s' a' = s) (hne : s' ≠ s)
    (hΦ : ∀ (t : State V) (b : Action V), M5L4.Reachable T t → b ∈ T.acts → t.Sat b.pre →
      step t b ≠ t → r (Φ (step t b)) (Φ t)) : False := by
  have h1 : r (Φ s') (Φ s) := by
    have h := hΦ s a hs ha hp (by rw [hsa]; exact hne)
    rwa [hsa] at h
  have hR' : M5L4.Reachable T s' := by
    rw [← hsa]
    exact M5L4.reachable_step hs ha hp
  have h2 : r (Φ s) (Φ s') := by
    have h := hΦ s' a' hR' ha' hp' (by rw [hs']; exact Ne.symm hne)
    rwa [hs'] at h
  exact hr _ _ h1 h2

/-- **The reusable criterion.**  Two actions with *the same precondition literal* that write
opposite values to one variable, at a reachable state satisfying that precondition whose
effect variable carries the second action's value, admit no potential at all.  This is the
gate shape: `gateT`'s two gate actions `gw L true`, `gw L false` have identical preconditions,
which is why the closed track is closed to the whole potential family. -/
theorem not_descends_of_same_pre {α : Type*} {r : α → α → Prop}
    (hr : ∀ x y : α, r x y → ¬ r y x)
    {T : Task V} {Φ : State V → α} {a a' : Action V}
    (ha : a ∈ T.acts) (ha' : a' ∈ T.acts) (hpre : a.pre = a'.pre)
    (heff : a.eff.var = a'.eff.var) (hval : a.eff.val ≠ a'.eff.val)
    (hne : a.pre.var ≠ a.eff.var) {s : State V} (hs : M5L4.Reachable T s)
    (hp : s.Sat a.pre) (h0 : s a.eff.var = a'.eff.val)
    (hΦ : ∀ (t : State V) (b : Action V), M5L4.Reachable T t → b ∈ T.acts → t.Sat b.pre →
      step t b ≠ t → r (Φ (step t b)) (Φ t)) : False := by
  have hsat1 : s.Sat a'.pre := by rw [← hpre]; exact hp
  have hne' : a'.pre.var ≠ a'.eff.var := by rw [← hpre, ← heff]; exact hne
  have hstepne : step s a ≠ s := by
    intro h
    have h1 : step s a a.eff.var = a.eff.val := by simp [step]
    rw [h, h0] at h1
    exact hval h1.symm
  have hstep2 : step (step s a) a' = s := by
    funext v
    show (if v = a'.eff.var then a'.eff.val
          else (if v = a.eff.var then a.eff.val else s v)) = s v
    by_cases hv : v = a.eff.var
    · subst hv
      rw [if_pos heff]
      exact h0.symm
    · rw [if_neg hv]
      by_cases hw : v = a'.eff.var
      · subst hw
        rw [if_pos rfl, ← heff]
        exact h0.symm
      · rw [if_neg hw]
  have hne'' : a'.pre.var ≠ a.eff.var := by rw [heff]; exact hne'
  have hsat2 : (step s a).Sat a'.pre := by
    show s.set a.eff a'.pre.var = a'.pre.val
    rw [State.set_other _ _ hne'', ← hpre]
    exact hp
  have hR1 : M5L4.Reachable T (step s a) := M5L4.reachable_step hs ha hp
  have h1 : r (Φ (step s a)) (Φ s) := hΦ s a hs ha hp hstepne
  have h2 : r (Φ s) (Φ (step s a)) := by
    have h := hΦ (step s a) a' hR1 ha' hsat2 (by rw [hstep2]; exact Ne.symm hstepne)
    rwa [hstep2] at h
  exact hr _ _ h1 h2

/-! ### The closed track: `gateT L` has a two-cycle of effective steps at a reachable state -/

open Strips11.M4Gate

/-- The state `false` up to index `m` and `true` above it.  `st L 0` is `gateT`'s initial
state and `st L L` is the all-false state. -/
def st (L : ℕ) (m : ℕ) : State (Fin (L + 1)) := fun i => decide (m < (i : ℕ))

/-- The unit state `x_0 = true`, everything else false. -/
def unit (L : ℕ) : State (Fin (L + 1)) := fun i => decide ((i : ℕ) = 0)

theorem st_zero (L : ℕ) : st L 0 = ginit L := by
  funext i
  simp [st, ginit, Nat.pos_iff_ne_zero]

theorem st_pre (L m : ℕ) (hm : m < L) : (st L m).Sat (cp L m hm false).pre := by
  show st L m (cp L m hm false).pre.var = false
  have hval : ((cp L m hm false).pre.var : ℕ) = m := rfl
  simp only [st, hval]
  simp

theorem st_step (L m : ℕ) (hm : m < L) :
    step (st L m) (cp L m hm false) = st L (m + 1) := by
  funext i
  show (if i = (⟨m + 1, by omega⟩ : Fin (L + 1)) then false
        else st L m i) = decide (m + 1 < (i : ℕ))
  by_cases h : i = (⟨m + 1, by omega⟩ : Fin (L + 1))
  · subst h
    simp
  · rw [if_neg h]
    have hne : (i : ℕ) ≠ m + 1 := fun e => h (Fin.ext e)
    simp only [st]
    by_cases hlt : m + 1 < (i : ℕ)
    · rw [show decide (m < (i : ℕ)) = true from by rw [decide_eq_true_eq]; omega,
        show decide (m + 1 < (i : ℕ)) = true from by rw [decide_eq_true_eq]; exact hlt]
    · rw [show decide (m < (i : ℕ)) = false from by rw [decide_eq_false_iff_not]; omega,
        show decide (m + 1 < (i : ℕ)) = false from by rw [decide_eq_false_iff_not]; exact hlt]

/-- The states `st L m` are reachable from the initial state. -/
theorem reachable_st (L : ℕ) : ∀ m, m ≤ L → M5L4.Reachable (gateT L) (st L m) := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨[], trivial, ?_⟩
      show run (ginit L) [] = st L 0
      rw [st_zero]
      rfl
  | succ m ih =>
      intro hm
      have hm' : m < L := by omega
      have h := ih (by omega)
      rw [← st_step L m hm']
      exact M5L4.reachable_step h (cp_mem L ⟨m, hm'⟩ false) (st_pre L m hm')

/-- The gate action `gw L true` takes the all-false state to the unit state. -/
theorem step_allFalse (L : ℕ) : step (st L L) (gw L true) = unit L := by
  funext i
  show (if i = (⟨0, by omega⟩ : Fin (L + 1)) then true else st L L i) = decide ((i : ℕ) = 0)
  by_cases h : i = (⟨0, by omega⟩ : Fin (L + 1))
  · subst h
    simp
  · rw [if_neg h]
    have hne : (i : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    have hL : ¬ (L < (i : ℕ)) := by have := i.isLt; omega
    simp only [st]
    rw [show decide (L < (i : ℕ)) = false from by simp [hL],
      show decide ((i : ℕ) = 0) = false from by simp [hne]]

/-- The gate action `gw L false` takes the unit state back to the all-false state. -/
theorem step_unit (L : ℕ) (hL : 1 ≤ L) : step (unit L) (gw L false) = st L L := by
  funext i
  show (if i = (⟨0, by omega⟩ : Fin (L + 1)) then false else unit L i) = decide (L < (i : ℕ))
  by_cases h : i = (⟨0, by omega⟩ : Fin (L + 1))
  · subst h
    simp
  · rw [if_neg h]
    have hne : (i : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    have hL' : ¬ (L < (i : ℕ)) := by have := i.isLt; omega
    simp only [unit]
    rw [show decide ((i : ℕ) = 0) = false from by simp [hne],
      show decide (L < (i : ℕ)) = false from by simp [hL']]

theorem unit_ne_st (L : ℕ) : unit L ≠ st L L := by
  intro h
  have h1 : unit L (⟨0, by omega⟩ : Fin (L + 1)) = true := by simp [unit]
  rw [h] at h1
  have h2 : st L L (⟨0, by omega⟩ : Fin (L + 1)) = false := by
    show decide (L < 0) = false
    simp
  rw [h2] at h1
  exact Bool.noConfusion h1

/-- **The closed track has a two-cycle of state-changing legal steps through a reachable
state**, for every `L >= 1`. -/
theorem gateT_effective_cycle (L : ℕ) (hL : 1 ≤ L) :
    M5L4.Reachable (gateT L) (st L L) ∧ gw L true ∈ (gateT L).acts ∧
      gw L false ∈ (gateT L).acts ∧ (st L L).Sat (gw L true).pre ∧
      step (st L L) (gw L true) = unit L ∧ (unit L).Sat (gw L false).pre ∧
      step (unit L) (gw L false) = st L L ∧ unit L ≠ st L L := by
  refine ⟨reachable_st L L le_rfl, gw_mem L true, gw_mem L false, ?_, step_allFalse L, ?_,
    step_unit L hL, unit_ne_st L⟩
  · show st L L (⟨L, by omega⟩ : Fin (L + 1)) = false
    simp only [st]
    simp
  · show unit L (⟨L, by omega⟩ : Fin (L + 1)) = false
    have hne : ¬ (L = 0) := by omega
    simp only [unit]
    simp [hne]

/-- **No potential at all for the closed track**, into any type with an asymmetric relation. -/
theorem gateT_no_potential {α : Type*} {r : α → α → Prop}
    (hr : ∀ x y : α, r x y → ¬ r y x) (L : ℕ) (hL : 1 ≤ L)
    (Φ : State (Fin (L + 1)) → α) :
    ¬ (∀ (s : State (Fin (L + 1))) (a : Action (Fin (L + 1))),
        M5L4.Reachable (gateT L) s → a ∈ (gateT L).acts → s.Sat a.pre →
        step s a ≠ s → r (Φ (step s a)) (Φ s)) := by
  intro hΦ
  obtain ⟨hR, ha, ha', hp, hstep, hp', hstep', hne⟩ := gateT_effective_cycle L hL
  exact not_descends_of_cycle hr hR ha ha' hp hstep hp' hstep' hne hΦ

/-- **No lexicographic potential of any dimension, and no box, certifies `gateT`.** -/
theorem gateT_no_lex_potential (L : ℕ) (hL : 1 ≤ L) (k : ℕ)
    (Φ : State (Fin (L + 1)) → Fin k → ℕ) :
    ¬ (∀ (s : State (Fin (L + 1))) (a : Action (Fin (L + 1))),
        M5L4.Reachable (gateT L) s → a ∈ (gateT L).acts → s.Sat a.pre →
        step s a ≠ s → LexLt (Φ (step s a)) (Φ s)) := by
  intro hΦ
  exact (gateT_no_potential (α := Fin k → ℕ) (r := LexLt)
    (fun x y h => lexLt_asymm h) L hL Φ) hΦ

/-! ### Arbitrarily long no-op-free runs on the closed track -/

theorem eff_append {T : Task V} {s : State V} {π τ : List (Action V)}
    (h1 : M5L4.Eff T s π) (h2 : M5L4.Eff T (run s π) τ) : M5L4.Eff T s (π ++ τ) := by
  induction h1 with
  | nil s => exact h2
  | cons s a t ha hp hch ht ih => exact M5L4.Eff.cons s a (t ++ τ) ha hp hch (ih h2)

theorem run_cycle (L : ℕ) (hL : 1 ≤ L) :
    run (st L L) [gw L true, gw L false] = st L L := by
  show step (step (st L L) (gw L true)) (gw L false) = st L L
  rw [step_allFalse, step_unit L hL]

theorem eff_cycle (L : ℕ) (hL : 1 ≤ L) :
    M5L4.Eff (gateT L) (st L L) [gw L true, gw L false] := by
  obtain ⟨-, ha, ha', hp, hstep, hp', hstep', hne⟩ := gateT_effective_cycle L hL
  refine M5L4.Eff.cons (st L L) (gw L true) [gw L false] ha hp ?_ ?_
  · rw [hstep]; exact hne
  · rw [hstep]
    refine M5L4.Eff.cons (unit L) (gw L false) [] ha' hp' ?_
      (M5L4.Eff.nil (step (unit L) (gw L false)))
    rw [hstep']
    exact Ne.symm hne

/-- **`gateT` has no-op-free legal runs of every even length** from the reachable all-false
state, so no state function bounds its runs. -/
theorem gateT_long_runs (L : ℕ) (hL : 1 ≤ L) :
    ∀ j : ℕ, ∃ π : List (Action (Fin (L + 1))),
      M5L4.Eff (gateT L) (st L L) π ∧ π.length = 2 * j ∧ run (st L L) π = st L L := by
  intro j
  induction j with
  | zero => exact ⟨[], M5L4.Eff.nil _, rfl, rfl⟩
  | succ j ih =>
      obtain ⟨π, heff, hlen, hret⟩ := ih
      refine ⟨π ++ [gw L true, gw L false], ?_, ?_, ?_⟩
      · exact eff_append heff (by rw [hret]; exact eff_cycle L hL)
      · rw [List.length_append, hlen]
        simp
        ring
      · rw [M5L4.run_append, hret, run_cycle L hL]

/-! ### Corollaries in the tree's own vocabulary -/

/-- The closed track's family has no state potential even in the weakest recorded form
(`M5L4.DescendsReach`: a natural-valued potential descending at every state-changing legal
step from a reachable state).  This is the statement that was missing for `gateT`. -/
theorem gateT_not_descendsReach (L : ℕ) (hL : 1 ≤ L) (Φ : State (Fin (L + 1)) → ℕ) :
    ¬ M5L4.DescendsReach (gateT L) Φ := by
  intro h
  exact (gateT_no_potential (α := ℕ) (r := (· < ·)) (fun x y hxy => Nat.lt_asymm hxy)
    L hL Φ) h

/-- A global potential is a potential on reachable states. -/
theorem descends_to_reach {T : Task V} {Φ : State V → ℕ} (h : M5L4.Descends T Φ) :
    M5L4.DescendsReach T Φ :=
  fun s a _ ha hp hne => h s a ha hp hne

/-- The same in the global form `M5L4.Descends`. -/
theorem gateT_not_descends (L : ℕ) (hL : 1 ≤ L) (Φ : State (Fin (L + 1)) → ℕ) :
    ¬ M5L4.Descends (gateT L) Φ :=
  fun h => gateT_not_descendsReach L hL Φ (descends_to_reach h)

/-- Dimension one is the case `k = 1`: the box product is `b 0 + 1`, so a one-dimensional
potential with range `B` gives the familiar `minLen + 1 <= B + 1`. -/
theorem lex_minLen_bound_one {n : ℕ} {T : Task (Fin n)} {Φ : State (Fin n) → Fin 1 → ℕ} {B : ℕ}
    (hbox : ∀ (s : State (Fin n)) (i : Fin 1), Φ s i ≤ B)
    (hdesc : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → s.Sat a.pre →
      step s a ≠ s → LexLt (Φ (step s a)) (Φ s))
    (h : T.Solvable) : Witness.minLen T + 1 ≤ B + 1 := by
  have hb := lex_minLen_bound hbox hdesc h
  simpa using hb

/-! ### Axiom check -/

#print axioms LexLt
#print axioms lexLt_trans
#print axioms lexLt_asymm
#print axioms desc_head_lt
#print axioms desc_nodup
#print axioms nodup_box_bound
#print axioms potL_desc
#print axioms lex_run_bound
#print axioms lex_minLen_bound
#print axioms lex_minLen_bound_one
#print axioms not_descends_of_cycle
#print axioms not_descends_of_same_pre
#print axioms reachable_st
#print axioms gateT_effective_cycle
#print axioms gateT_no_potential
#print axioms gateT_no_lex_potential
#print axioms gateT_long_runs
#print axioms descends_to_reach
#print axioms gateT_not_descendsReach
#print axioms gateT_not_descends
end LexPot
end Strips11
