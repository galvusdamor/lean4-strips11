import StripsOneOne.MXFlowerFold
import StripsOneOne.MXDominance

/-!
# Regular windows of the flower fold: transport and blocking (HANDOFF.md §46, F1–F3)

We continue `MXFlowerFold.lean`.  There the fold marking `mark tw (conf A) lk h₀` was defined at
off-hub cuts and the state equation was proved for two cuts with equal positions and balanced
lobe counts (L2).  Here we follow the fold marking along a cheapest run between *arbitrary*
off-hub cuts, as long as no hub event is irregular.

**Hub events** (`head`, `pre`, `ent_from`, `dep_to`).  A flower enters its hub from the last state
of a lobe, through copy `a` (`a = true` iff it comes from `last b`, the end of `λ₁`).  It leaves
the hub for the head `head b a` of lobe `a`.
* `pc b t`: the *pending copy*, `some a` while flower `b` sits on its hub, entered through `a`.
* `orb t`: the *hub-orbit token*.  It starts at `h₀` at time `A` and moves to copy `a` of `b` when
  `b` leaves for lobe `a`.
* `Reg tw conf o A A' h₀`: the window `[A, A')` is *regular*.  Every departure goes to the lobe after
  the entry copy (no repeated lobe), and every entry is through the copy `lnext (orb t)` (no
  pairing mismatch).  Irregular hub events are exactly the deviations of §46.

**The invariant** (`RInv`, `rinv`).  In a regular window the counts at the hub copies and at the
hub-orbit places are exact: copy `a` of `b` is entered as often as lobe `a` is started, up to the
pending copy, and the hub-orbit token moves as in the marked graph.

**Results.**
* `dom_place`: in a regular window, every place of the fold satisfies the marked-graph inequality
  `#out ≤ M_A + #in` on every prefix `[A, t)`.  Token places use flow conservation, twin locks
  use `twin_lock_le` (`dom_lock`, valid up to `L`), hub places use the invariant.
* **`blocked`** (T2): if the fold marking at an off-hub cut `A` has a token-free circuit `Γ`, no
  transition of `Γ` occurs in a regular window `[A, A')`.  The proof takes the first firing of a
  `Γ`-transition: its input place on `Γ` is empty and its input transition has not fired, unless
  the place is a self-loop, and empty self-loops cannot fire first (`selfloop`).
  `blocked_next` uses the canonical lock places; `irregular_of_fires`: a dead circuit fires only
  after an irregular hub event.
* **`transport`** (T1): for off-hub cuts `A ≤ A'` with a regular window, the state equation is
  exact and `M_A + C·cnt[A, A')` is the fold marking of `conf A'`, with lock places `lkT` and
  hub-orbit token `orb A'`.  `lkT` satisfies the lock invariant and the next-entry rule again, so
  `flower_fold_shortcut` applies at `A'`.  `tok_transport`: every circuit has the same token count
  at `A` and `A'`; `live_transport`: liveness is preserved.
* `chain_dom`: count dominance along a token's fold positions in a regular window.

**What remains for the two-lobe theorem** (§46, steps 2–5).
* *Deviation step*: the effect of one irregular hub event on the fold marking, and the fact that
  a deviation that empties a circuit leaves a transition of that circuit ahead of the deviating
  flower before its next hub entry.  With `blocked` this freezes the flower until the partner's
  next irregular event.
* *Alternation*: `nEnt_twin_le` at `x ~ y` then gives the partner at most one hub entry; if that
  entry is regular the run deadlocks, and `walls_moves` plus rigidity bound the rest of the run.
* *Chains are blocks*: consecutive forced deviations repeat the same lobe, so `nEnt_rigid_win`
  bounds them, and a live off-hub cut occurs every `O(δ)` hub decisions.
* *Assembly*: `far_repeat` on the key `(conf X, conf Y, lobe-start differences)` at live cuts gives
  `A < B` with `hsame` and `hbal`; `flower_fold_shortcut` (with the transported lock places) then
  contradicts cheapness.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

/-! ### Heads, hub entries and hub departures -/

/-- The head of lobe `a` of flower `b`: `a = false` is `λ₁` (after the copy `x¹`), `a = true` is
`λ₂` (after `x²`). -/
def head (b a : Bool) : Fin m := D.nxt (if a then D.last b else D.hub b)

/-- The state before hub copy `a` of flower `b`: the last state of the lobe before it. -/
def pre (b a : Bool) : Fin m := if a then D.last b else D.nxt.symm (D.hub b)

lemma symm_hub (b : Bool) : D.nxt.symm (D.hub b) = D.nxt^[D.len b - 1] (D.hub b) := by
  rw [Equiv.symm_apply_eq, ← Function.iterate_succ_apply' D.nxt,
    Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := D.pos_lt b; omega), D.per]

lemma symm_hub_ne_last (b b' : Bool) : D.nxt.symm (D.hub b) ≠ D.last b' := by
  rw [D.symm_hub]
  exact D.iter_ne_last b b' (by have := D.pos_lt b; omega) (by have := D.pos_lt b; omega)

lemma nextP_cp_head (b a : Bool) : D.nextP (D.cp b a) = .inl (D.head b a) := D.nextP_cp b a

lemma prev_cp (b a : Bool) : D.nextP.symm (D.cp b a) = .inl (D.pre b a) := by
  rw [Equiv.symm_apply_eq]
  cases a
  · simp only [cp, pre, Bool.false_eq_true, ite_false, nextP_apply]
    rw [D.nextF_inl (D.symm_hub_ne_last b), Equiv.apply_symm_apply]
  · simp only [cp, pre, ite_true, nextP_apply]
    rw [D.nextF_last]

lemma prev_head (b a : Bool) : D.nextP.symm (.inl (D.head b a)) = D.cp b a := by
  rw [Equiv.symm_apply_eq, D.nextP_cp_head]

lemma own_head (b a : Bool) : I.owner (D.head b a) = D.tk b := by
  unfold head
  rw [D.own_nxt]
  split_ifs
  · exact D.own_last b
  · exact D.own_hub b

lemma head_ne_hub (b a b' : Bool) : D.head b a ≠ D.hub b' := by
  unfold head
  split_ifs
  · exact D.nxt_last_ne_hub b b'
  · exact D.nxt_hub_ne_hub b b'

lemma head_tf (b : Bool) : D.head b true ≠ D.head b false := by
  unfold head
  simp only [ite_true, Bool.false_eq_true, ite_false]
  intro h
  exact D.hub_ne_last b b (D.nxt.injective h).symm

lemma pre_tf (b : Bool) : D.pre b true ≠ D.pre b false := by
  unfold pre
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact fun h => D.symm_hub_ne_last b b h.symm

/-- Transition `j` fires at time `r`: `tok j` moves into `st j` from the previous position. -/
abbrev Fires (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (j : Pos m) (r : ℕ) :
    Prop :=
  o r = some (I.owner (D.st j), D.st j) ∧ conf r (I.owner (D.st j)) = D.st (D.nextP.symm j)

section Run

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma cnt_self (A : ℕ) (j : Pos m) : D.cnt conf o A A j = 0 := by
  simp [cnt]

lemma cnt_succ {A t : ℕ} (hAt : A ≤ t) (j : Pos m) :
    D.cnt conf o A (t + 1) j = D.cnt conf o A t j + if D.Fires conf o j t then 1 else 0 :=
  card_filter_Ico_succ _ hAt

/-- At most one transition fires at a time. -/
lemma fires_unique {j j' : Pos m} {r : ℕ} (h1 : D.Fires conf o j r) (h2 : D.Fires conf o j' r) :
    j = j' := by
  obtain ⟨g1, g2⟩ := h1
  obtain ⟨g3, g4⟩ := h2
  rw [g1] at g3
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some_inj.1 g3)
  rw [e1] at g2
  have := D.arc_inj (g2.symm.trans g4) (by simp only [Equiv.apply_symm_apply]; exact e2)
  simpa using congrArg D.nextP this

lemma fires_head_iff (b a : Bool) (r : ℕ) :
    D.Fires conf o (.inl (D.head b a)) r ↔
      conf r (D.tk b) = D.hub b ∧ o r = some (D.tk b, D.head b a) := by
  simp only [Fires, st_inl, D.own_head, D.prev_head, D.st_cp]
  exact ⟨fun ⟨a1, a2⟩ => ⟨a2, a1⟩, fun ⟨a1, a2⟩ => ⟨a2, a1⟩⟩

/-- A hub entry comes from the last state of a lobe. -/
lemma ent_from (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {t : ℕ}
    (ht : t < L) {b : Bool} (he : o t = some (D.tk b, D.hub b)) :
    conf t (D.tk b) = D.pre b true ∨ conf t (D.tk b) = D.pre b false := by
  have hm := h t ht
  rw [he] at hm
  have ho : I.owner (D.hub b) = I.owner (conf t (D.tk b)) := by
    rw [hown t ht.le, D.own_hub]
  rcases D.edge_only _ _ ho hm.1.1 with ⟨hs, he'⟩ | ⟨b', h1, h2⟩ | ⟨b', h1, h2⟩
  · right
    simp only [pre, Bool.false_eq_true, ite_false]
    rw [he', Equiv.symm_apply_apply]
  · left
    have := D.hub_inj h2
    subst this
    simpa [pre] using h1
  · exact absurd h2.symm (D.nxt_last_ne_hub b' b)

lemma ent_off (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {t : ℕ}
    (ht : t < L) {b : Bool} (he : o t = some (D.tk b, D.hub b)) : conf t (D.tk b) ≠ D.hub b := by
  rcases D.ent_from h hown ht he with h1 | h1 <;> rw [h1]
  · exact fun e => D.hub_ne_last b b e.symm
  · simp only [pre, Bool.false_eq_true, ite_false, D.symm_hub]
    exact D.iter_ne_hub b b (by have := D.pos_lt b; omega) (by have := D.pos_lt b; omega)

/-- A hub entry needs the other hub free. -/
lemma ent_other_off (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {b : Bool}
    (he : o t = some (D.tk b, D.hub b)) : conf t (D.tk (!b)) ≠ D.hub (!b) := by
  have hm := h t ht
  rw [he] at hm
  intro hc
  apply hm.1.2.2 (D.tk (!b)) (fun e => by cases b <;> simp_all [D.tk_ne, D.tk_ne.symm])
  rw [hc, D.twin_hub']

/-- A hub departure goes to a lobe head. -/
lemma dep_to (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {b : Bool} (hc : conf t (D.tk b) = D.hub b) {s' : Fin m}
    (ho : o t = some (D.tk b, s')) : s' = D.head b false ∨ s' = D.head b true := by
  have hm := h t ht
  rw [ho] at hm
  have hm' : I.CanMove (conf t) (D.tk b) s' := hm.1
  rw [Inst.CanMove, hc] at hm'
  have hown' : I.owner s' = I.owner (D.hub b) := by rw [hm'.2.1, D.own_hub]
  rcases D.edge_only _ _ hown' hm'.1 with ⟨_, he'⟩ | ⟨b', h1, _⟩ | ⟨b', h1, h2⟩
  · left; simp [head, he']
  · exact absurd h1 (D.hub_ne_last b b')
  · right
    rw [D.hub_inj h1]
    simp [head, h2]

lemma fires_cp_iff (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {t : ℕ} (ht : t < L) (b a : Bool) :
    D.Fires conf o (D.cp b a) t ↔
      o t = some (D.tk b, D.hub b) ∧ decide (conf t (D.tk b) = D.last b) = a := by
  simp only [Fires, D.st_cp, D.own_hub, D.prev_cp, st_inl]
  constructor
  · rintro ⟨he, hc⟩
    refine ⟨he, ?_⟩
    rw [hc]
    cases a
    · simp only [pre, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
      exact D.symm_hub_ne_last b b
    · simp [pre]
  · rintro ⟨he, hc⟩
    refine ⟨he, ?_⟩
    rcases D.ent_from h hown ht he with h1 | h1
    · cases a
      · simp only [pre, ite_true] at h1
        simp [h1] at hc
      · simpa [pre] using h1
    · cases a
      · exact h1
      · simp only [decide_eq_true_eq] at hc
        exact absurd (hc.symm.trans h1) (by simpa [pre] using D.pre_tf b)

end Run

/-! ### Pending copies, the hub-orbit token, regular windows -/

open Classical in
/-- The *pending copy* of flower `b` after time `A`: `some a` while `b` sits on its hub, having
entered it through copy `a` (`a = true` iff it came from `last b`, the end of `λ₁`). -/
noncomputable def pc (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (A : ℕ) (b : Bool) :
    ℕ → Option Bool
  | 0 => none
  | t + 1 =>
    if A ≤ t then
      if o t = some (D.tk b, D.hub b) then some (decide (conf t (D.tk b) = D.last b))
      else if conf t (D.tk b) = D.hub b ∧ ∃ s', o t = some (D.tk b, s') then none
      else pc conf o A b t
    else none

open Classical in
/-- The *hub-orbit token* after time `A`: the hub copy on whose lock place it sits.  It starts at
`h₀` and moves to copy `a` of flower `b` when `b` leaves its hub for the head of lobe `a`. -/
noncomputable def orb (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (A : ℕ)
    (h₀ : Pos m) : ℕ → Pos m
  | 0 => h₀
  | t + 1 =>
    if A ≤ t then
      if conf t (D.tk false) = D.hub false ∧ ∃ s', o t = some (D.tk false, s') then
        D.cp false (decide (o t = some (D.tk false, D.head false true)))
      else if conf t (D.tk true) = D.hub true ∧ ∃ s', o t = some (D.tk true, s') then
        D.cp true (decide (o t = some (D.tk true, D.head true true)))
      else orb conf o A h₀ t
    else h₀

/-- **Regular windows.**  `[A, A')` contains no *irregular hub event* for the fold with hub-orbit
token `h₀` at `A`: every hub departure goes to the lobe after the copy through which the flower
entered (no repeated lobe), and every hub entry is through the copy that the hub-orbit token
points to (no pairing mismatch). -/
def Reg (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (A A' : ℕ)
    (h₀ : Pos m) : Prop :=
  ∀ b t, A ≤ t → t < A' →
    (conf t (D.tk b) = D.hub b → ∀ s', o t = some (D.tk b, s') →
      D.pc conf o A b t = some (decide (s' = D.head b true))) ∧
    (o t = some (D.tk b, D.hub b) →
      D.lnext tw (D.orb conf o A h₀ t) = D.cp b (decide (conf t (D.tk b) = D.last b)))

section Eval

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {A t : ℕ} {b : Bool}

lemma pc_le (ht : t ≤ A) : D.pc conf o A b t = none := by
  cases t with
  | zero => rfl
  | succ t => simp [pc, show ¬ A ≤ t by omega]

lemma pc_ent (hAt : A ≤ t) (he : o t = some (D.tk b, D.hub b)) :
    D.pc conf o A b (t + 1) = some (decide (conf t (D.tk b) = D.last b)) := by
  simp [pc, hAt, he]

lemma pc_dep (hAt : A ≤ t) (hne : o t ≠ some (D.tk b, D.hub b)) (hc : conf t (D.tk b) = D.hub b)
    (hm : ∃ s', o t = some (D.tk b, s')) : D.pc conf o A b (t + 1) = none := by
  simp [pc, hAt, hne, hc, hm]

lemma pc_other (hAt : A ≤ t) (hne : o t ≠ some (D.tk b, D.hub b))
    (hnd : ¬ (conf t (D.tk b) = D.hub b ∧ ∃ s', o t = some (D.tk b, s'))) :
    D.pc conf o A b (t + 1) = D.pc conf o A b t := by
  simp only [pc, hAt, ite_true, hne, ite_false]
  rw [ite_eq_right hnd]

lemma orb_le {h₀ : Pos m} (ht : t ≤ A) : D.orb conf o A h₀ t = h₀ := by
  cases t with
  | zero => rfl
  | succ t => simp [orb, show ¬ A ≤ t by omega]

lemma orb_dep {h₀ : Pos m} (hAt : A ≤ t) (hc : conf t (D.tk b) = D.hub b)
    (hm : ∃ s', o t = some (D.tk b, s')) :
    D.orb conf o A h₀ (t + 1) = D.cp b (decide (o t = some (D.tk b, D.head b true))) := by
  cases b
  · simp [orb, hAt, hc, hm]
  · have : ¬ (conf t (D.tk false) = D.hub false ∧ ∃ s', o t = some (D.tk false, s')) := by
      rintro ⟨-, s', hs'⟩
      obtain ⟨s'', hs''⟩ := hm
      rw [hs''] at hs'
      exact D.tk_ne (Prod.ext_iff.1 (Option.some_inj.1 hs')).1.symm
    simp only [orb, hAt, ite_true]
    rw [ite_eq_right this, ite_eq_left ⟨hc, hm⟩]

lemma orb_other {h₀ : Pos m} (hAt : A ≤ t)
    (hnd : ∀ b, ¬ (conf t (D.tk b) = D.hub b ∧ ∃ s', o t = some (D.tk b, s'))) :
    D.orb conf o A h₀ (t + 1) = D.orb conf o A h₀ t := by
  simp only [orb, hAt, ite_true]
  rw [ite_eq_right (hnd false), ite_eq_right (hnd true)]

end Eval

/-! ### The invariant of regular windows -/

lemma bool_cases (b' b : Bool) : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp

lemma cp_eq_iff {b a b' a' : Bool} : D.cp b a = D.cp b' a' ↔ b = b' ∧ a = a' :=
  ⟨D.cp_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

lemma cp_ne_head (b a b' a' : Bool) : D.cp b a ≠ .inl (D.head b' a') := by
  cases a
  · simp only [cp, Bool.false_eq_true, ite_false, ne_eq, Sum.inl.injEq]
    exact fun h => D.head_ne_hub b' a' b h.symm
  · simp [cp]

lemma head_eq_iff {b a b' a' : Bool} :
    (.inl (D.head b a) : Pos m) = .inl (D.head b' a') ↔ b = b' ∧ a = a' := by
  constructor
  · intro h
    have h := Sum.inl.inj h
    have hb : b = b' := D.tk_inj (by rw [← D.own_head b a, h, D.own_head])
    subst hb
    refine ⟨rfl, ?_⟩
    cases a <;> cases a'
    · rfl
    · exact absurd h.symm (D.head_tf b)
    · exact absurd h (D.head_tf b)
    · rfl
  · rintro ⟨rfl, rfl⟩; rfl

lemma head_ne_cp (b a b' a' : Bool) : (.inl (D.head b' a') : Pos m) ≠ D.cp b a :=
  (D.cp_ne_head b a b' a').symm

lemma decide_head (b a : Bool) : decide (D.head b a = D.head b true) = a := by
  cases a
  · simpa using fun e => D.head_tf b e.symm
  · simp

lemma tk_not (b : Bool) : D.tk (!b) ≠ D.tk b := fun e => by
  have := D.tk_inj e; cases b <;> simp at this

lemma lnext_cp (tw b a : Bool) : D.lnext tw (D.cp b a) = D.cp (!b) (a ^^ tw ^^ b) := by
  rw [lnext_apply, D.lnextF_cp]

section Step

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma cnt_step {A t : ℕ} (hAt : A ≤ t) {j₀ : Pos m} (hf : D.Fires conf o j₀ t) (j : Pos m) :
    D.cnt conf o A (t + 1) j = D.cnt conf o A t j + if j = j₀ then 1 else 0 := by
  rw [D.cnt_succ hAt]
  congr 1
  by_cases hj : j = j₀
  · subst hj; simp [hf]
  · rw [ite_eq_right hj, ite_eq_right (fun hf' => hj (D.fires_unique hf' hf))]

lemma cnt_step_none {A t : ℕ} (hAt : A ≤ t) (hn : o t = none) (j : Pos m) :
    D.cnt conf o A (t + 1) j = D.cnt conf o A t j := by
  rw [D.cnt_succ hAt]
  simp [Fires, hn]

lemma exists_fires (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {t : ℕ} (ht : t < L) {z : Fin k} {s : Fin m} (hm : o t = some (z, s)) :
    ∃ j, D.Fires conf o j t := by
  obtain ⟨i, h1, h2⟩ := D.move_pos h hown ht hm
  have hmv := h t ht
  rw [hm] at hmv
  have hz : I.owner s = z := hmv.1.2.1
  refine ⟨D.nextP i, ?_, ?_⟩
  · rw [h2, hz, hm]
  · rw [h2, hz, Equiv.symm_apply_apply, h1]

open Classical in
/-- The invariant of a regular window, at time `t`: pending copies match hub occupancy, at most
one flower sits on its hub, and the counts at hub copies and hub-orbit places are exact. -/
def RInv (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (A : ℕ)
    (h₀ : Pos m) (t : ℕ) : Prop :=
  (∀ b, D.pc conf o A b t = none ↔ conf t (D.tk b) ≠ D.hub b) ∧
  ¬ (conf t (D.tk false) = D.hub false ∧ conf t (D.tk true) = D.hub true) ∧
  (∀ b a, D.cnt conf o A t (D.cp b a) =
    D.cnt conf o A t (.inl (D.head b a)) + if D.pc conf o A b t = some a then 1 else 0) ∧
  (∀ b a, (if D.cp b a = h₀ then 1 else 0) + D.cnt conf o A t (.inl (D.head b a)) =
    D.cnt conf o A t (D.lnext tw (D.cp b a)) +
      if D.orb conf o A h₀ t = D.cp b a ∧ ∀ b', conf t (D.tk b') ≠ D.hub b' then 1 else 0)

lemma other_off {conf' : Conf k m} (hmx : ¬ (conf' (D.tk false) = D.hub false ∧
    conf' (D.tk true) = D.hub true)) {b : Bool} (hb : conf' (D.tk b) = D.hub b) :
    conf' (D.tk (!b)) ≠ D.hub (!b) := by
  cases b
  · exact fun h => hmx ⟨hb, h⟩
  · exact fun h => hmx ⟨h, hb⟩

lemma rinv_base (tw : Bool) {A : ℕ} (h₀ : Pos m) (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) :
    D.RInv tw conf o A h₀ A := by
  classical
  refine ⟨fun b => ⟨fun _ => hlobe b, fun _ => D.pc_le le_rfl⟩, fun h => hlobe false h.1,
    fun b a => ?_, fun b a => ?_⟩
  · simp [D.cnt_self, D.pc_le (le_refl A)]
  · simp only [D.cnt_self, D.orb_le (le_refl A), add_zero, zero_add]
    by_cases hb : D.cp b a = h₀
    · subst hb; simp [hlobe]
    · simp [hb, Ne.symm hb]

lemma rinv_step (tw : Bool) (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A t : ℕ} (hAt : A ≤ t) (htL : t < L) {h₀ : Pos m}
    (hdep : ∀ b, conf t (D.tk b) = D.hub b → ∀ s', o t = some (D.tk b, s') →
      D.pc conf o A b t = some (decide (s' = D.head b true)))
    (hent : ∀ b, o t = some (D.tk b, D.hub b) →
      D.lnext tw (D.orb conf o A h₀ t) = D.cp b (decide (conf t (D.tk b) = D.last b)))
    (hI : D.RInv tw conf o A h₀ t) : D.RInv tw conf o A h₀ (t + 1) := by
  classical
  obtain ⟨I1, I2, I3, I4⟩ := hI
  cases hot : o t with
  | none =>
    have hc : conf (t + 1) = conf t := by have := h t htL; rw [hot] at this; exact this
    have hpc : ∀ b, D.pc conf o A b (t + 1) = D.pc conf o A b t := fun b =>
      D.pc_other hAt (by rw [hot]; simp) (by rw [hot]; simp)
    have horb : D.orb conf o A h₀ (t + 1) = D.orb conf o A h₀ t :=
      D.orb_other hAt (fun b => by rw [hot]; simp)
    refine ⟨fun b => ?_, ?_, fun b a => ?_, fun b a => ?_⟩
    · rw [hpc, hc]; exact I1 b
    · rw [hc]; exact I2
    · rw [D.cnt_step_none hAt hot, D.cnt_step_none hAt hot, hpc]; exact I3 b a
    · rw [D.cnt_step_none hAt hot, D.cnt_step_none hAt hot, horb, hc]; exact I4 b a
  | some p =>
    obtain ⟨z, s⟩ := p
    have hother : ∀ b, z = D.tk b → conf (t + 1) (D.tk (!b)) = conf t (D.tk (!b)) := by
      intro b hz
      apply run_other h htL
      intro s' e
      rw [hot] at e
      exact D.tk_not b ((Prod.mk.inj (Option.some_inj.1 e)).1.symm.trans hz)
    by_cases hE : ∃ b, z = D.tk b ∧ s = D.hub b
    · -- an entry of flower `b`
      obtain ⟨b, rfl, rfl⟩ := hE
      have hoff := D.ent_off h hown htL hot
      have hoff' := D.ent_other_off h htL hot
      set c := decide (conf t (D.tk b) = D.last b) with hcdef
      have hf : D.Fires conf o (D.cp b c) t := (D.fires_cp_iff h hown htL b c).2 ⟨hot, rfl⟩
      have hcnt := D.cnt_step hAt hf
      have hcb : conf (t + 1) (D.tk b) = D.hub b := conf_entry h htL hot
      have hcb' := hother b rfl
      have hpcb : D.pc conf o A b (t + 1) = some c := D.pc_ent hAt hot
      have hpcb' : D.pc conf o A (!b) (t + 1) = D.pc conf o A (!b) t :=
        D.pc_other hAt (by
          rw [hot]; intro e; exact D.tk_not b (Prod.mk.inj (Option.some_inj.1 e)).1.symm)
          (by rintro ⟨hc', -⟩; exact hoff' hc')
      have hall : ∀ b'', conf t (D.tk b'') ≠ D.hub b'' := by
        intro b''
        rcases bool_cases b'' b with rfl | rfl
        · exact hoff
        · exact hoff'
      have horb : D.orb conf o A h₀ (t + 1) = D.orb conf o A h₀ t :=
        D.orb_other hAt (fun b'' => by rintro ⟨hc', -⟩; exact hall b'' hc')
      have hreg := hent b hot
      have hpc0 : D.pc conf o A b t = none := (I1 b).2 hoff
      refine ⟨fun b' => ?_, ?_, fun b' a => ?_, fun b' a => ?_⟩
      · rcases bool_cases b' b with rfl | rfl
        · rw [hpcb, hcb]; simp
        · rw [hpcb', hcb']; exact I1 _
      · rintro ⟨h1, h2⟩
        cases b
        · exact hoff' (hcb' ▸ h2)
        · exact hoff' (hcb' ▸ h1)
      · rw [hcnt, hcnt, ite_eq_right (D.head_ne_cp b c b' a)]
        rcases bool_cases b' b with rfl | rfl
        · rw [hpcb, I3 b' a, hpc0]
          by_cases hac : a = c
          · subst hac; simp
          · simp [D.cp_eq_iff, hac, Ne.symm hac]
        · rw [hpcb', ite_eq_right (show ¬ D.cp (!b) a = D.cp b c from fun e => by
            have := (D.cp_eq_iff.1 e).1; cases b <;> simp at this)]
          simpa using I3 (!b) a
      · rw [hcnt, hcnt, horb, ite_eq_right (D.head_ne_cp b c b' a)]
        have hnall : ¬ (D.orb conf o A h₀ t = D.cp b' a ∧
            ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'') := fun hh => hh.2 b hcb
        rw [ite_eq_right hnall]
        have key : D.lnext tw (D.cp b' a) = D.cp b c ↔ D.orb conf o A h₀ t = D.cp b' a := by
          rw [← hreg]
          exact ⟨fun e => ((D.lnext tw).injective e).symm, fun e => by rw [e]⟩
        have := I4 b' a
        by_cases hk : D.orb conf o A h₀ t = D.cp b' a
        · rw [ite_eq_left (show D.orb conf o A h₀ t = D.cp b' a ∧
            ∀ b'', conf t (D.tk b'') ≠ D.hub b'' from ⟨hk, hall⟩)] at this
          rw [ite_eq_left (key.2 hk)]
          omega
        · rw [ite_eq_right (show ¬ (D.orb conf o A h₀ t = D.cp b' a ∧
            ∀ b'', conf t (D.tk b'') ≠ D.hub b'') from fun hh => hk hh.1)] at this
          rw [ite_eq_right (fun hh => hk (key.1 hh))]
          omega
    by_cases hD : ∃ b, z = D.tk b ∧ conf t (D.tk b) = D.hub b
    · -- a departure of flower `b`
      obtain ⟨b, rfl, hc⟩ := hD
      have hs := D.dep_to h htL hc hot
      obtain ⟨a', hsa⟩ : ∃ a', s = D.head b a' := by
        rcases hs with hs | hs
        · exact ⟨false, hs⟩
        · exact ⟨true, hs⟩
      have hsh : s ≠ D.hub b := by rw [hsa]; exact D.head_ne_hub b a' b
      have hf : D.Fires conf o (.inl (D.head b a')) t :=
        (D.fires_head_iff b a' t).2 ⟨hc, by rw [hot, hsa]⟩
      have hcnt := D.cnt_step hAt hf
      have hpc : D.pc conf o A b t = some a' := by
        rw [hdep b hc s hot, hsa, D.decide_head]
      have hcb : conf (t + 1) (D.tk b) = s := conf_entry h htL hot
      have hcb' := hother b rfl
      have hoff' := D.other_off I2 hc
      have hnent : o t ≠ some (D.tk b, D.hub b) := by
        rw [hot]; intro e; exact hsh (Prod.mk.inj (Option.some_inj.1 e)).2
      have hpcb : D.pc conf o A b (t + 1) = none := D.pc_dep hAt hnent hc ⟨s, hot⟩
      have hpcb' : D.pc conf o A (!b) (t + 1) = D.pc conf o A (!b) t :=
        D.pc_other hAt (by
          rw [hot]; intro e; exact D.tk_not b (Prod.mk.inj (Option.some_inj.1 e)).1.symm)
          (by rintro ⟨hc', -⟩; exact hoff' hc')
      have horb : D.orb conf o A h₀ (t + 1) = D.cp b a' := by
        rw [D.orb_dep hAt hc ⟨s, hot⟩, hot, hsa]
        congr 1
        simpa using D.decide_head b a'
      have hall' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
        intro b''
        rcases bool_cases b'' b with rfl | rfl
        · rw [hcb]; exact hsh
        · rw [hcb']; exact hoff'
      refine ⟨fun b' => ?_, ?_, fun b' a => ?_, fun b' a => ?_⟩
      · rcases bool_cases b' b with rfl | rfl
        · rw [hpcb, hcb]; simp [hsh]
        · rw [hpcb', hcb']; exact I1 _
      · rintro ⟨h1, h2⟩
        cases b
        · exact hall' false h1
        · exact hall' true h2
      · rw [hcnt, hcnt, ite_eq_right (D.cp_ne_head b' a b a')]
        rcases bool_cases b' b with rfl | rfl
        · rw [hpcb, I3 b' a, hpc]
          by_cases hac : a = a'
          · subst hac; simp
          · simp [D.head_eq_iff, hac, Ne.symm hac]
        · rw [hpcb', ite_eq_right (show ¬ ((.inl (D.head (!b) a) : Pos m) =
            .inl (D.head b a')) from fun e => by
            have := (D.head_eq_iff.1 e).1; cases b <;> simp at this)]
          simpa using I3 (!b) a
      · rw [hcnt, hcnt, horb, D.lnext_cp, ite_eq_right (D.cp_ne_head _ _ b a')]
        have := I4 b' a
        rw [ite_eq_right (show ¬ (D.orb conf o A h₀ t = D.cp b' a ∧
            ∀ b'', conf t (D.tk b'') ≠ D.hub b'') from fun hh => hh.2 b hc), D.lnext_cp] at this
        have key : ((.inl (D.head b' a) : Pos m) = .inl (D.head b a')) ↔
            (D.cp b a' = D.cp b' a ∧ ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'') := by
          rw [D.head_eq_iff, D.cp_eq_iff]
          exact ⟨fun ⟨e1, e2⟩ => ⟨⟨e1.symm, e2.symm⟩, hall'⟩, fun ⟨⟨e1, e2⟩, _⟩ =>
            ⟨e1.symm, e2.symm⟩⟩
        by_cases hk : (.inl (D.head b' a) : Pos m) = .inl (D.head b a')
        · rw [ite_eq_left hk, ite_eq_left (key.1 hk)]; omega
        · rw [ite_eq_right hk, ite_eq_right (fun hh => hk (key.2 hh))]; omega
    · -- any other move
      push Not at hE hD
      obtain ⟨j₀, hf⟩ := D.exists_fires h hown htL hot
      have hcnt := D.cnt_step hAt hf
      have hj₀cp : ∀ b a, D.cp b a ≠ j₀ := by
        intro b a e
        rw [← e] at hf
        have := ((D.fires_cp_iff h hown htL b a).1 hf).1
        rw [hot] at this
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some_inj.1 this)
        exact hE b e1 e2
      have hj₀h : ∀ b a, (.inl (D.head b a) : Pos m) ≠ j₀ := by
        intro b a e
        rw [← e] at hf
        obtain ⟨hc', ho'⟩ := (D.fires_head_iff b a t).1 hf
        rw [hot] at ho'
        exact hD b (Prod.mk.inj (Option.some_inj.1 ho')).1 hc'
      have hst : ∀ b, conf (t + 1) (D.tk b) = D.hub b ↔ conf t (D.tk b) = D.hub b := by
        intro b
        by_cases hz : z = D.tk b
        · subst hz
          rw [conf_entry h htL hot]
          exact ⟨fun e => absurd e (hE b rfl), fun e => absurd e (hD b rfl)⟩
        · rw [run_other h htL (fun s' e => by
            rw [hot] at e; exact hz (Prod.mk.inj (Option.some_inj.1 e)).1)]
      have hnd : ∀ b, ¬ (conf t (D.tk b) = D.hub b ∧ ∃ s', o t = some (D.tk b, s')) := by
        rintro b ⟨hc', s', hs'⟩
        rw [hot] at hs'
        exact hD b (Prod.mk.inj (Option.some_inj.1 hs')).1 hc'
      have hpc : ∀ b, D.pc conf o A b (t + 1) = D.pc conf o A b t := fun b =>
        D.pc_other hAt (by
          rw [hot]; intro e
          obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some_inj.1 e)
          exact hE b e1 e2) (hnd b)
      have horb := D.orb_other (h₀ := h₀) hAt hnd
      refine ⟨fun b => ?_, ?_, fun b a => ?_, fun b a => ?_⟩
      · rw [hpc, Ne, hst]; exact I1 b
      · rw [hst, hst]; exact I2
      · rw [hcnt, hcnt, hpc, ite_eq_right (hj₀cp b a), ite_eq_right (hj₀h b a)]
        simpa using I3 b a
      · rw [hcnt, hcnt, horb, ite_eq_right (hj₀h b a), D.lnext_cp, ite_eq_right (hj₀cp _ _)]
        simp only [Ne, hst]
        have := I4 b a
        rw [D.lnext_cp] at this
        simpa using this

/-- **The invariant holds throughout a regular window.** -/
theorem rinv (tw : Bool) (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A A' : ℕ} (hA'L : A' ≤ L) (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) {h₀ : Pos m}
    (hreg : D.Reg tw conf o A A' h₀) : ∀ t, A ≤ t → t ≤ A' → D.RInv tw conf o A h₀ t := by
  intro t hAt htA'
  induction t, hAt using Nat.le_induction with
  | base => exact D.rinv_base tw h₀ hlobe
  | succ t hAt ih =>
    exact D.rinv_step tw h hown hAt (by omega) (fun b => (hreg b t hAt (by omega)).1)
      (fun b => (hreg b t hAt (by omega)).2) (ih (by omega))

end Step

/-! ### Count dominance at every place, and blocking (T2) -/

section Dom

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma cnt_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : Pos m) :
    D.cnt conf o a c j = D.cnt conf o a b j + D.cnt conf o b c j := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma mem_cnt {A t r : ℕ} {j : Pos m} (h1 : A ≤ r) (h2 : r < t) (hf : D.Fires conf o j r) :
    1 ≤ D.cnt conf o A t j :=
  Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hf⟩⟩

lemma exists_of_cnt {A t : ℕ} {j : Pos m} (hc : 1 ≤ D.cnt conf o A t j) :
    ∃ r, A ≤ r ∧ r < t ∧ D.Fires conf o j r := by
  obtain ⟨r, hr⟩ := Finset.card_pos.1 hc
  rw [Finset.mem_filter, Finset.mem_Ico] at hr
  exact ⟨r, hr.1.1, hr.1.2, hr.2⟩

/-- Every entry into a non-hub state is the transition of that state. -/
lemma fires_inl_of_ent (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {r : ℕ} (hr : r < L) {s : Fin m} (hs : ∀ b, s ≠ D.hub b) (hot : o r = some (I.owner s, s)) :
    D.Fires conf o (.inl s) r := by
  refine ⟨hot, ?_⟩
  obtain ⟨i, h1, h2⟩ := D.move_pos h hown hr hot
  have : D.nextP.symm (.inl s) = i := by
    rw [← D.eq_inl_of_st hs h2, Equiv.symm_apply_apply]
  show conf r (I.owner s) = D.st (D.nextP.symm (.inl s))
  rw [this, h1]

lemma mark_inl_nonhub (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) {s : Fin m}
    (hs : ∀ b, s ≠ D.hub b) :
    D.mark tw c lk h₀ (.inl (.inl s)) = if c (I.owner s) = s then 1 else 0 := by
  simp [mark, D.not_hub_inl.2 hs]

lemma mark_inl_hub (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) (b a : Bool) :
    D.mark tw c lk h₀ (.inl (D.cp b a)) = 0 := by
  simp [mark, D.hub_cp b a]

lemma mark_inr_hub (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) (b a : Bool)
    (hl : (D.fold tw).Locked (D.cp b a)) :
    D.mark tw c lk h₀ (.inr ⟨D.cp b a, hl⟩) = if D.cp b a = h₀ then 1 else 0 := by
  simp [mark, D.hub_cp b a]

open Classical in
lemma mark_inr_nonhub (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) {s : Fin m}
    (hs : ∀ b, s ≠ D.hub b) (hl : (D.fold tw).Locked (.inl s)) :
    D.mark tw c lk h₀ (.inr ⟨.inl s, hl⟩) = if lk s then 1 else 0 := by
  by_cases h : lk s <;> simp [mark, D.not_hub_inl.2 hs, h]

open Classical in
/-- **Dominance at twin-pair lock places**, on every prefix `[A, t)` with `t ≤ L`. -/
theorem dom_lock (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A : ℕ} (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {t : ℕ} (htL : t ≤ L) {s s' : Fin m} (hs : ∀ b, s ≠ D.hub b) (hj' : I.twin s = some s') :
    D.cnt conf o A t (.inl s') ≤ (if lk s then 1 else 0) + D.cnt conf o A t (D.nextP (.inl s)) := by
  have hzz : I.owner s ≠ I.owner s' := fun he => D.noself _ _ hj' he.symm
  rw [D.cnt_inl h.1 hown htL (D.not_hub_of_twin hs hj'), D.cnt_next h.1 hown htL hs]
  apply twin_lock_le D.symm h hj' rfl hzz htL
  intro hε
  have hlk0 : ¬ lk s := by intro hl; simp [hl] at hε
  apply exit_before_entry D.symm h hj' rfl hzz htL
  by_cases h1 : conf A (I.owner s) = s
  · exact Or.inl h1
  · by_cases h2 : conf A (I.owner s') = s'
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr fun a ha1 ha2 hoa =>
        hnext s s' hs hj' hlk0 h1 h2 a ha1 (by omega) hoa)

/-- **Count dominance at every place** of the fold, on every prefix `[A, t)` of a regular
window: the marked-graph inequality `#out ≤ M_A + #in` holds in the real run. -/
theorem dom_place (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hA'L : A' ≤ L)
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀) {t : ℕ} (hAt : A ≤ t) (htA' : t ≤ A')
    (p : (D.fold tw).Pl) :
    D.cnt conf o A t ((D.fold tw).net.outT p) ≤
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A t ((D.fold tw).net.inT p) := by
  classical
  obtain ⟨-, -, I3, I4⟩ := D.rinv tw h.1 hown hA'L hlobe hreg t hAt htA'
  rcases p with i | ⟨i, hi⟩
  · show D.cnt conf o A t (D.nextP i) ≤ D.mark tw (conf A) lk h₀ (.inl i) + D.cnt conf o A t i
    by_cases hh : D.Hub i
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
      rw [D.nextP_cp_head]
      have := I3 b a
      omega
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      have := nEnt_flow h.1 (I.owner s) s hAt (by omega : t ≤ L)
      rw [← D.cnt_inl h.1 hown (by omega : t ≤ L) hs,
        ← D.cnt_next h.1 hown (by omega : t ≤ L) hs] at this
      rw [D.mark_inl_nonhub tw _ lk h₀ hs]
      split_ifs at this ⊢ <;> omega
  · show D.cnt conf o A t (D.lnext tw i) ≤
      D.mark tw (conf A) lk h₀ (.inr ⟨i, hi⟩) + D.cnt conf o A t (D.nextP i)
    by_cases hh : D.Hub i
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inr_hub tw _ lk h₀ b a hi, D.nextP_cp_head]
      have := I4 b a
      omega
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      obtain ⟨s', hj'⟩ : ∃ s', I.twin s = some s' := by
        obtain ⟨j', hj'⟩ := hi
        exact ⟨_, hj'⟩
      rw [D.mark_inr_nonhub tw _ lk h₀ hs hi, lnext_apply, D.lnextF_inl hs, Inst.lnS_of_twin hj']
      exact D.dom_lock h hown lk hnext (by omega) hs hj'

/-- An empty self-loop place: its transition cannot fire first after `A`. -/
lemma selfloop (tw : Bool) (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A t₀ : ℕ} (hAt : A ≤ t₀) (ht₀L : t₀ < L) {lk : Fin m → Prop} {h₀ : Pos m}
    (p : (D.fold tw).Pl) (hloop : (D.fold tw).net.inT p = (D.fold tw).net.outT p)
    (hzero : D.mark tw (conf A) lk h₀ p = 0)
    (hf : D.Fires conf o ((D.fold tw).net.outT p) t₀)
    (hmin : ∀ r, A ≤ r → r < t₀ → ¬ D.Fires conf o ((D.fold tw).net.outT p) r) : False := by
  rcases p with j | ⟨j, hj⟩
  · change j = D.nextP j at hloop
    change D.Fires conf o (D.nextP j) t₀ at hf
    change ∀ r, A ≤ r → r < t₀ → ¬ D.Fires conf o (D.nextP j) r at hmin
    by_cases hh : D.Hub j
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
      rw [D.nextP_cp_head] at hloop
      exact D.cp_ne_head _ _ _ _ hloop
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      rw [D.mark_inl_nonhub tw _ lk h₀ hs] at hzero
      have hA : conf A (I.owner s) ≠ s := by intro e; simp [e] at hzero
      rw [← hloop] at hf hmin
      have hprev : D.nextP.symm (.inl s) = .inl s := by
        rw [Equiv.symm_apply_eq]; exact hloop
      have hct : conf t₀ (I.owner s) = s := by
        have := hf.2
        rw [hprev] at this
        exact this
      obtain ⟨r, hr1, hr2, hot⟩ := exists_ent h (a := A) (b := t₀) hAt ht₀L.le hA hct
      exact hmin r hr1 hr2 (D.fires_inl_of_ent h hown (by omega) hs hot)
  · change D.nextP j = D.lnext tw j at hloop
    by_cases hh : D.Hub j
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
      rw [D.nextP_cp_head, D.lnext_cp] at hloop
      exact D.cp_ne_head _ _ _ _ hloop.symm
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      obtain ⟨s', hj'⟩ : ∃ s', I.twin s = some s' := by
        obtain ⟨j', hj'⟩ := hj
        exact ⟨_, hj'⟩
      rw [lnext_apply, D.lnextF_inl hs, Inst.lnS_of_twin hj'] at hloop
      have := D.own_st_nextP (.inl s)
      rw [hloop] at this
      exact D.noself _ _ hj' this

/-- **Blocking (T2).**  Let `A` be an off-hub cut whose fold marking has a token-free circuit
`Γ`.  Then no transition of `Γ` occurs in a regular window `[A, A')`: the circuit stays dead
until the next irregular hub event. -/
theorem blocked (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hA'L : A' ≤ L)
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀) {n : ℕ}
    {c : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit c)
    (hdead : MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) c = 0) (i : Fin (n + 1)) :
    D.cnt conf o A A' ((D.fold tw).net.outT (c i)) = 0 := by
  classical
  have hz : ∀ j, D.mark tw (conf A) lk h₀ (c j) = 0 := fun j =>
    (Finset.sum_eq_zero_iff.1 hdead) j (Finset.mem_univ _)
  by_contra hpos
  have hex : ∃ r, A ≤ r ∧ r < A' ∧ ∃ j, D.Fires conf o ((D.fold tw).net.outT (c j)) r := by
    obtain ⟨r, h1, h2, hf⟩ := D.exists_of_cnt (Nat.one_le_iff_ne_zero.2 hpos)
    exact ⟨r, h1, h2, i, hf⟩
  obtain ⟨h1, h2, j₀, hf⟩ := Nat.find_spec hex
  have hmin : ∀ r, A ≤ r → r < Nat.find hex → ∀ j,
      ¬ D.Fires conf o ((D.fold tw).net.outT (c j)) r :=
    fun r hr1 hr2 j hj => Nat.find_min hex hr2 ⟨hr1, by omega, j, hj⟩
  have hdom := D.dom_place tw h hown hA'L hlobe lk hnext hreg (t := Nat.find hex + 1)
    (by omega) (by omega) (c j₀)
  rw [hz j₀, zero_add] at hdom
  have hT := D.mem_cnt (A := A) (t := Nat.find hex + 1) h1 (by omega) hf
  obtain ⟨r, hr1, hr2, hfr⟩ := D.exists_of_cnt (le_trans hT hdom)
  have hin : (D.fold tw).net.inT (c j₀) = (D.fold tw).net.outT (c (j₀ - 1)) := by
    rw [hc (j₀ - 1), sub_add_cancel]
  rw [hin] at hfr
  have hr : r = Nat.find hex := by
    by_contra hne
    exact hmin r hr1 (by omega) (j₀ - 1) hfr
  rw [hr] at hfr
  have hloop : (D.fold tw).net.inT (c j₀) = (D.fold tw).net.outT (c j₀) := by
    rw [hin]; exact D.fires_unique hfr hf
  exact D.selfloop tw h.1 hown h1 (by omega) (c j₀) hloop (hz j₀) hf
    (fun r hr1 hr2 => hmin r hr1 hr2 j₀)

end Dom

/-! ### Transport of the fold marking along regular windows (T1) -/

section Transport

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The *transported marking* `M_A + C·cnt[A, A')` (truncated subtraction; exact under
dominance). -/
noncomputable def trans (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (A A' : ℕ) (lk : Fin m → Prop) (h₀ : Pos m) : (D.fold tw).Pl → ℕ := fun p =>
  D.mark tw (conf A) lk h₀ p + D.cnt conf o A A' ((D.fold tw).net.inT p) -
    D.cnt conf o A A' ((D.fold tw).net.outT p)

/-- The twin-pair lock places of the transported marking. -/
def lkT (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (A A' : ℕ)
    (lk : Fin m → Prop) (h₀ : Pos m) (s : Fin m) : Prop :=
  ∃ hl : (D.fold tw).Locked (.inl s), D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, hl⟩) = 1

lemma orb_hub {A : ℕ} {h₀ : Pos m} (hh₀ : D.Hub h₀) (t : ℕ) : D.Hub (D.orb conf o A h₀ t) := by
  induction t with
  | zero => exact hh₀
  | succ t ih =>
    unfold orb
    split_ifs
    · exact D.hub_cp _ _
    · exact D.hub_cp _ _
    · exact ih
    · exact hh₀

open Classical in
/-- The lock invariant of a twin pair in a fold marking. -/
lemma lock_pair (c : Conf k m) (lk : Fin m → Prop)
    (hval : ∀ z z', z ≠ z' → I.twin (c z) ≠ some (c z'))
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ c (I.owner s) ≠ s ∧ c (I.owner s') ≠ s' ∧ ¬ lk s'))
    {s s' : Fin m} (hs : ∀ b, s ≠ D.hub b) (hj' : I.twin s = some s') :
    (if c (I.owner s) = s then 1 else 0) + (if c (I.owner s') = s' then 1 else 0) +
      (if lk s then 1 else 0) + (if lk s' then 1 else 0) = 1 := by
  have e1 := hlk s s' hs hj'
  have e2 := hlk s' s (D.not_hub_of_twin hs hj') (D.symm _ _ hj')
  have hv : ¬ (c (I.owner s) = s ∧ c (I.owner s') = s') := by
    rintro ⟨h1, h2⟩
    have hzz : I.owner s ≠ I.owner s' := fun he => D.noself _ _ hj' he.symm
    exact hval _ _ hzz (by rw [h1, h2]; exact hj')
  by_cases h1 : c (I.owner s) = s <;> by_cases h2 : c (I.owner s') = s' <;>
    by_cases l1 : lk s <;> by_cases l2 : lk s' <;> simp_all

/-- **Transport (T1).**  Let `A ≤ A'` be off-hub cuts and `[A, A')` a regular window.  Then the
state equation is exact, and the transported marking `M_A + C·cnt[A, A')` is the fold marking of
`conf A'`, with twin-pair lock places `lkT` and hub-orbit token `orb A'`.  The new lock places
satisfy the lock invariant and the next-entry rule again. -/
theorem transport (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hAA' : A ≤ A') (hA'L : A' ≤ L)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (hlobe' : ∀ b, conf A' (D.tk b) ≠ D.hub b)
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀) :
    (∀ p, D.trans tw conf o A A' lk h₀ p + D.cnt conf o A A' ((D.fold tw).net.outT p) =
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A A' ((D.fold tw).net.inT p)) ∧
    D.trans tw conf o A A' lk h₀ =
      D.mark tw (conf A') (D.lkT tw conf o A A' lk h₀) (D.orb conf o A h₀ A') ∧
    (∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (D.lkT tw conf o A A' lk h₀ s ↔ conf A' (I.owner s) ≠ s ∧ conf A' (I.owner s') ≠ s' ∧
        ¬ D.lkT tw conf o A A' lk h₀ s')) ∧
    (∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ D.lkT tw conf o A A' lk h₀ s →
      conf A' (I.owner s) ≠ s → conf A' (I.owner s') ≠ s' →
      ∀ a, A' ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A' ≤ t ∧ t < a ∧ o t = some (I.owner s, s)) := by
  classical
  have hdom := fun p => D.dom_place tw h hown hA'L hlobe lk hnext hreg hAA' le_rfl p
  obtain ⟨I1, -, I3, I4⟩ := D.rinv tw h.1 hown hA'L hlobe hreg A' hAA' le_rfl
  have hst : ∀ p, D.trans tw conf o A A' lk h₀ p + D.cnt conf o A A' ((D.fold tw).net.outT p) =
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A A' ((D.fold tw).net.inT p) := by
    intro p; have := hdom p; unfold trans; omega
  -- token places at non-hub states: flow conservation
  have hnon : ∀ s, (∀ b, s ≠ D.hub b) →
      D.trans tw conf o A A' lk h₀ (.inl (.inl s)) = if conf A' (I.owner s) = s then 1 else 0 := by
    intro s hs
    have := nEnt_flow h.1 (I.owner s) s hAA' hA'L
    rw [← D.cnt_inl h.1 hown hA'L hs, ← D.cnt_next h.1 hown hA'L hs] at this
    unfold trans
    show D.mark tw (conf A) lk h₀ (.inl (.inl s)) + D.cnt conf o A A' (.inl s) -
      D.cnt conf o A A' (D.nextP (.inl s)) = _
    rw [D.mark_inl_nonhub tw _ lk h₀ hs]
    split_ifs at this ⊢ <;> omega
  -- twin-pair lock places
  have hval : ∀ s s', (∀ b, s ≠ D.hub b) → (hj' : I.twin s = some s') →
      D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
        D.cnt conf o A A' (.inl s') =
      (if lk s then 1 else 0) + D.cnt conf o A A' (D.nextP (.inl s)) := by
    intro s s' hs hj'
    have := hst (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩)
    change D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
      D.cnt conf o A A' (D.lnext tw (.inl s)) =
      D.mark tw (conf A) lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
        D.cnt conf o A A' (D.nextP (.inl s)) at this
    rwa [D.mark_inr_nonhub tw _ lk h₀ hs ⟨.inl s', hj'⟩, lnext_apply, D.lnextF_inl hs,
      Inst.lnS_of_twin hj'] at this
  have hpair : ∀ s s', (∀ b, s ≠ D.hub b) → (hj' : I.twin s = some s') →
      (if conf A' (I.owner s) = s then 1 else 0) + (if conf A' (I.owner s') = s' then 1 else 0) +
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s', ⟨.inl s, D.symm _ _ hj'⟩⟩) = 1 := by
    intro s s' hs hj'
    have hs' := D.not_hub_of_twin hs hj'
    have v1 := hval s s' hs hj'
    have v2 := hval s' s hs' (D.symm _ _ hj')
    have f1 := nEnt_flow h.1 (I.owner s) s hAA' hA'L
    have f2 := nEnt_flow h.1 (I.owner s') s' hAA' hA'L
    rw [← D.cnt_inl h.1 hown hA'L hs, ← D.cnt_next h.1 hown hA'L hs] at f1
    rw [← D.cnt_inl h.1 hown hA'L hs', ← D.cnt_next h.1 hown hA'L hs'] at f2
    have lp := D.lock_pair (conf A) lk hvalA hlk hs hj'
    split_ifs at f1 f2 lp v1 v2 ⊢ <;> omega
  have hlkT : ∀ s s', (∀ b, s ≠ D.hub b) → (hj' : I.twin s = some s') →
      (D.lkT tw conf o A A' lk h₀ s ↔
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 1) :=
    fun s s' hs hj' => ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
  refine ⟨hst, ?_, ?_, ?_⟩
  · funext p
    rcases p with i | ⟨i, hi⟩
    · by_cases hh : D.Hub i
      · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
        rw [D.mark_inl_hub]
        have e1 := I3 b a
        rw [ite_eq_right (show ¬ D.pc conf o A b A' = some a from fun e => by
          rw [(I1 b).2 (hlobe' b)] at e; cases e)] at e1
        unfold trans
        show D.mark tw (conf A) lk h₀ (.inl (D.cp b a)) + D.cnt conf o A A' (D.cp b a) -
          D.cnt conf o A A' (D.nextP (D.cp b a)) = 0
        rw [D.mark_inl_hub, D.nextP_cp_head]
        omega
      · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
        rw [hnon s hs, D.mark_inl_nonhub tw _ _ _ hs]
    · by_cases hh : D.Hub i
      · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
        rw [D.mark_inr_hub]
        have e1 := I4 b a
        have hall : ∀ b', conf A' (D.tk b') ≠ D.hub b' := hlobe'
        unfold trans
        show D.mark tw (conf A) lk h₀ (.inr ⟨D.cp b a, hi⟩) +
          D.cnt conf o A A' (D.nextP (D.cp b a)) - D.cnt conf o A A' (D.lnext tw (D.cp b a)) = _
        rw [D.mark_inr_hub, D.nextP_cp_head]
        by_cases hk : D.orb conf o A h₀ A' = D.cp b a
        · rw [ite_eq_left (show D.orb conf o A h₀ A' = D.cp b a ∧
            ∀ b', conf A' (D.tk b') ≠ D.hub b' from ⟨hk, hall⟩)] at e1
          rw [ite_eq_left hk.symm]
          omega
        · rw [ite_eq_right (show ¬ (D.orb conf o A h₀ A' = D.cp b a ∧
            ∀ b', conf A' (D.tk b') ≠ D.hub b') from fun hh => hk hh.1)] at e1
          rw [ite_eq_right (show ¬ D.cp b a = D.orb conf o A h₀ A' from fun e => hk e.symm)]
          omega
      · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
        obtain ⟨s', hj'⟩ : ∃ s', I.twin s = some s' := by
          obtain ⟨j', hj'⟩ := hi
          exact ⟨_, hj'⟩
        rw [D.mark_inr_nonhub tw _ _ _ hs]
        have hp := hpair s s' hs hj'
        have e := hlkT s s' hs hj'
        change D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = _
        by_cases hv : D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 1
        · rw [ite_eq_left (e.2 hv), hv]
        · rw [ite_eq_right (fun e' => hv (e.1 e'))]
          split_ifs at hp <;> omega
  · intro s s' hs hj'
    have hs' := D.not_hub_of_twin hs hj'
    have hp := hpair s s' hs hj'
    rw [hlkT s s' hs hj', hlkT s' s hs' (D.symm _ _ hj')]
    constructor
    · intro hv
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [ite_eq_left e] at hp; omega
      · rw [ite_eq_left e] at hp; omega
      · omega
    · rintro ⟨n1, n2, n3⟩
      rw [ite_eq_right n1, ite_eq_right n2] at hp
      omega
  · intro s s' hs hj' hn h1 h2 a ha1 ha2 hoa
    by_contra hno
    push Not at hno
    have hs' := D.not_hub_of_twin hs hj'
    have hp := hpair s s' hs hj'
    have hv := hval s s' hs hj'
    have hn' : D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 0 := by
      rw [hlkT s s' hs hj'] at hn
      rw [ite_eq_right h1, ite_eq_right h2] at hp
      omega
    -- dominance at `A`, on the prefix `[A, a + 1)`
    have hd := D.dom_lock h hown lk hnext (t := a + 1) (by omega) hs hj'
    rw [D.cnt_split (c := a + 1) hAA' (by omega) (.inl s'),
      D.cnt_split (c := a + 1) hAA' (by omega) (D.nextP (.inl s))] at hd
    have hE : 1 ≤ D.cnt conf o A' (a + 1) (.inl s') :=
      D.mem_cnt (le_refl _ |>.trans ha1) (by omega)
        (D.fires_inl_of_ent h.1 hown ha2 hs' hoa)
    have hX : 1 ≤ D.cnt conf o A' (a + 1) (D.nextP (.inl s)) := by
      split_ifs at hd hv <;> omega
    obtain ⟨r, hr1, hr2, hfr⟩ := D.exists_of_cnt hX
    have hcr : conf r (I.owner s) = s := by
      have := hfr.2
      rwa [Equiv.symm_apply_apply, D.own_st_nextP] at this
    obtain ⟨t, ht1, ht2, hot⟩ := exists_ent h.1 (a := A') (b := r) hr1 (by omega) h1 hcr
    have hra : r ≠ a := by
      intro e
      subst e
      have := hfr.1
      rw [hoa, D.own_st_nextP] at this
      have hz := (Prod.mk.inj (Option.some_inj.1 this)).1
      exact D.noself _ _ hj' hz
    exact hno t ht1 (by omega) hot

/-- **Circuit counts are preserved along regular windows.** -/
theorem tok_transport (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hAA' : A ≤ A') (hA'L : A' ≤ L)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (hlobe' : ∀ b, conf A' (D.tk b) ≠ D.hub b)
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀) {n : ℕ}
    {c : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit c) :
    MarkedGraph.Net.tok
        (D.mark tw (conf A') (D.lkT tw conf o A A' lk h₀) (D.orb conf o A h₀ A')) c =
      MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) c := by
  obtain ⟨hst, heq, -, -⟩ := D.transport tw h hown hAA' hA'L hvalA hlobe hlobe' lk hlk hnext hreg
  rw [← heq]
  have hshift : ∑ i, D.cnt conf o A A' ((D.fold tw).net.outT (c i)) =
      ∑ i, D.cnt conf o A A' ((D.fold tw).net.inT (c i)) := by
    simp only [show ∀ i, (D.fold tw).net.outT (c i) = (D.fold tw).net.inT (c (i + 1)) from hc]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
      (fun j => D.cnt conf o A A' ((D.fold tw).net.inT (c j)))
  have key : ∑ i, (D.trans tw conf o A A' lk h₀ (c i) +
      D.cnt conf o A A' ((D.fold tw).net.outT (c i))) =
      ∑ i, (D.mark tw (conf A) lk h₀ (c i) + D.cnt conf o A A' ((D.fold tw).net.inT (c i))) :=
    Finset.sum_congr rfl (fun i _ => hst (c i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift] at key
  unfold MarkedGraph.Net.tok
  omega

end Transport

/-! ### Corollaries -/

section Cor

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Blocking with the canonical lock places** `nextLk`. -/
theorem blocked_next (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hA'L : A' ≤ L)
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀)
    {n : ℕ} {c : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit c)
    (hdead : MarkedGraph.Net.tok (D.mark tw (conf A) (nextLk I conf o L A) h₀) c = 0)
    (i : Fin (n + 1)) : D.cnt conf o A A' ((D.fold tw).net.outT (c i)) = 0 :=
  D.blocked tw h hown hA'L hlobe _ (fun _ _ _ hss hn h1 h2 => nextLk_next hss le_rfl hn h1 h2)
    hreg hc hdead i

/-- **Dead circuits wait for an irregular hub event.**  If the fold marking at an off-hub cut `A`
has a token-free circuit and one of its transitions occurs at time `r ≥ A`, then some hub event
in `[A, r]` is irregular. -/
theorem irregular_of_fires (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A r : ℕ} (hAr : A ≤ r) (hrL : r < L)
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} {n : ℕ} {c : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit c)
    (hdead : MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) c = 0) {i : Fin (n + 1)}
    (hf : D.Fires conf o ((D.fold tw).net.outT (c i)) r) : ¬ D.Reg tw conf o A (r + 1) h₀ := by
  intro hreg
  have := D.blocked tw h hown (A' := r + 1) (by omega) hlobe lk hnext hreg hc hdead i
  have := D.mem_cnt (A := A) (t := r + 1) hAr (by omega) hf
  omega

/-- **Liveness is preserved along regular windows**: if the fold marking at `A` is live, so is
the transported marking at `A'`, which is again an admissible fold marking (`transport`). -/
theorem live_transport (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hAA' : A ≤ A') (hA'L : A' ≤ L)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (hlobe' : ∀ b, conf A' (D.tk b) ≠ D.hub b)
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀)
    (hlive : ∀ (n : ℕ) (c : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit c →
      1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) c) :
    ∀ (n : ℕ) (c : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit c →
      1 ≤ MarkedGraph.Net.tok
        (D.mark tw (conf A') (D.lkT tw conf o A A' lk h₀) (D.orb conf o A h₀ A')) c := by
  intro n c hc
  rw [D.tok_transport tw h hown hAA' hA'L hvalA hlobe hlobe' lk hlk hnext hreg hc]
  exact hlive n c hc

/-- **Count dominance along a token's positions** in a regular window: after `n` fold steps from
position `i`, the count exceeds that of `i` by at most the tokens met on the way at `A`. -/
theorem chain_dom (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hA'L : A' ≤ L)
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o A A' h₀) {t : ℕ} (hAt : A ≤ t) (htA' : t ≤ A')
    (i : Pos m) (n : ℕ) :
    D.cnt conf o A t (D.nextP^[n] i) ≤ D.cnt conf o A t i +
      ∑ j ∈ Finset.range n, D.mark tw (conf A) lk h₀ (.inl (D.nextP^[j] i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := D.dom_place tw h hown hA'L hlobe lk hnext hreg hAt htA' (.inl (D.nextP^[n] i))
    change D.cnt conf o A t (D.nextP (D.nextP^[n] i)) ≤ _ + D.cnt conf o A t (D.nextP^[n] i) at this
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    omega

/-- **Hub alternation** (for step 3 of §46): in every window of a cheapest run, each flower
enters its hub at most once more than the other one. -/
theorem hub_alternation (h : IsShortest I conf o L) (b : Bool) (a c : ℕ) (hc : c ≤ L) :
    nEnt o (D.tk b) (D.hub b) a c ≤ nEnt o (D.tk (!b)) (D.hub (!b)) a c + 1 :=
  nEnt_twin_le D.symm h (D.twin_hub' b) (D.own_hub (!b)) (D.tk_not b) a c hc

end Cor

end FlowerFold

end MX
