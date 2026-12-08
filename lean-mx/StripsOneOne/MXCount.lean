import StripsOneOne.MXWindow
import Mathlib.Data.Finset.Max

/-!
# Counting entries in MX (HANDOFF.md §32)

`nEnt o z s a b` counts the moves of token `z` into state `s` at times in `[a, b)`.

* `card_le_of_between`: if between any two elements of `A` lies an element of `B`, then
  `|A| ≤ |B| + 1`.
* **Twin alternation for counts** (`nEnt_twin_le`): in a cheapest run, if `s` and `s'` are twins
  owned by different tokens `z` and `u`, then `u` enters `s'` at most once more than `z` enters `s`,
  in every time interval.  This is the Lipschitz step of Theorem E and of the counting route.
-/

namespace MX

variable {k m : ℕ}

/-- An instance whose twin relation is symmetric. -/
def Inst.SymmTwin (I : Inst k m) : Prop := ∀ a b, I.twin a = some b → I.twin b = some a

open Classical in
/-- The times in `[a, b)` at which token `z` moves into state `s`. -/
noncomputable def entSet (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) (a b : ℕ) :
    Finset ℕ :=
  (Finset.Ico a b).filter (fun t => o t = some (z, s))

/-- The number of moves of `z` into `s` at times in `[a, b)`. -/
noncomputable def nEnt (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) (a b : ℕ) : ℕ :=
  (entSet o z s a b).card

/-- If between any two elements of `A` there is an element of `B`, then `|A| ≤ |B| + 1`. -/
theorem card_le_of_between :
    ∀ (A B : Finset ℕ), (∀ a ∈ A, ∀ a' ∈ A, a < a' → ∃ b ∈ B, a ≤ b ∧ b < a') →
      A.card ≤ B.card + 1 := by
  intro A
  induction A using Finset.induction_on_max with
  | empty => intro B _; simp
  | insert a A hlt ih =>
    intro B h
    have haA : a ∉ A := fun ha => lt_irrefl a (hlt a ha)
    rw [Finset.card_insert_of_notMem haA]
    rcases A.eq_empty_or_nonempty with hA | hA
    · rw [hA]; simp
    · set a₂ := A.max' hA
      have ha₂ : a₂ ∈ A := A.max'_mem hA
      obtain ⟨b, hb, hb1, hb2⟩ := h a₂ (Finset.mem_insert_of_mem ha₂) a
        (Finset.mem_insert_self a A) (hlt a₂ ha₂)
      have hih := ih (B.filter (· < a₂)) (by
        intro x hx y hy hxy
        obtain ⟨c, hc, hc1, hc2⟩ := h x (Finset.mem_insert_of_mem hx) y
          (Finset.mem_insert_of_mem hy) hxy
        refine ⟨c, Finset.mem_filter.2 ⟨hc, ?_⟩, hc1, hc2⟩
        exact lt_of_lt_of_le hc2 (A.le_max' y hy))
      have hsub : B.filter (· < a₂) ⊂ B := by
        refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2 ⟨b, hb, ?_⟩
        simp only [Finset.mem_filter, not_and, not_lt]; intro _; exact hb1
      have := Finset.card_lt_card hsub
      omega

/-- **Twin alternation for counts.**  In a cheapest run, let `z ≠ u` own the twins `s` and `s'`.
Between two entries of `u` into `s'` there is an entry of `z` into `s`, so `u` enters `s'` at most
once more than `z` enters `s`. -/
theorem nEnt_twin_le {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s' = some s) {z u : Fin k} (hz : I.owner s = z) (hzu : z ≠ u) (a b : ℕ)
    (hb : b ≤ L) : nEnt o u s' a b ≤ nEnt o z s a b + 1 := by
  unfold nEnt
  apply card_le_of_between
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
  have hmv₁ := h.1 t₁ (by omega)
  rw [ht₁.2] at hmv₁
  have hmv₂ := h.1 t₂ (by omega)
  rw [ht₂.2] at hmv₂
  have hc₁ : conf (t₁ + 1) u = s' := by rw [hmv₁.2, Function.update_self]
  have hc₂ : conf (t₂ + 1) u = s' := by rw [hmv₂.2, Function.update_self]
  obtain ⟨t, h1, h2, i, s₂, hot, htw⟩ := return_lemma h (z := u) (T := t₁ + 1) (R := t₂ + 1)
    (by omega) (by rw [hc₁, hc₂]) (t₀ := t₂) (by omega) (by omega) ht₂.2
  rw [hc₁] at htw
  have hs₂ : s₂ = s := by
    have := hI _ _ htw; rw [hss] at this; exact (Option.some_inj.1 this).symm
  subst hs₂
  have hmv := h.1 t (by omega)
  rw [hot] at hmv
  have hi : i = z := by rw [← hmv.1.2.1, hz]
  subst hi
  refine ⟨t, ?_, by omega, ?_⟩
  · simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hot⟩
  · by_contra hge
    have : t = t₂ := by omega
    subst this
    rw [ht₂.2] at hot
    exact hzu (Prod.ext_iff.1 (Option.some_inj.1 hot)).1.symm

/-! ### Cycle tokens -/

/-- Token `z` only moves along the successor function `nxt`. -/
def Inst.Follows (I : Inst k m) (z : Fin k) (nxt : Fin m → Fin m) : Prop :=
  ∀ s s', I.owner s = z → I.edge s s' → s' = nxt s

open Classical in
/-- The number of moves of `z` at times in `[a, b)`. -/
noncomputable def zMoves (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun t => ∃ s, o t = some (z, s))).card

lemma zMoves_succ (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) {a b : ℕ} (hab : a ≤ b) :
    zMoves o z a (b + 1) = zMoves o z a b + (if ∃ s, o b = some (z, s) then 1 else 0) := by
  classical
  unfold zMoves
  rw [show b + 1 = b.succ from rfl, Nat.Ico_succ_right_eq_insert_Ico hab, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- Along a run, a token that follows `nxt` is at `nxt^[j] (conf a z)` after `j` moves. -/
theorem conf_iter {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {z : Fin k} {nxt : Fin m → Fin m} (hf : I.Follows z nxt)
    (hown : ∀ t, I.owner (conf t z) = z) {a : ℕ} :
    ∀ t, a ≤ t → t ≤ L → conf t z = nxt^[zMoves o z a t] (conf a z) := by
  intro t hat htL
  induction t, hat using Nat.le_induction with
  | base => simp [zMoves]
  | succ t hat ih =>
    rw [zMoves_succ o z hat]
    have hmv := h t (by omega)
    have ih := ih (by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hmv
      simp only [reduceCtorEq, exists_false, ite_false, add_zero]
      rw [hmv, ih]
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hmv
      by_cases hiz : i = z
      · subst hiz
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq', ite_true]
        rw [hmv.2, Function.update_self, Function.iterate_succ_apply', ← ih]
        exact hf _ _ (hown t) hmv.1.1
      · have : ¬ ∃ s', some (i, s) = some (z, s') := by
          rintro ⟨s', hs'⟩
          exact hiz (Prod.ext_iff.1 (Option.some_inj.1 hs')).1
        rw [ite_eq_right_iff.2 (fun h => absurd h this), hmv.2,
          Function.update_of_ne (Ne.symm hiz), ih]
        rfl

/-- Discrete intermediate values: if a counter that grows by at most one per step passes from
`≤ j` to `> j`, some step raises it from `j` to `j + 1`. -/
lemma exists_step_eq {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) (hstep : ∀ t, f (t + 1) ≤ f t + 1)
    {j : ℕ} (ha : f a ≤ j) (hb : j < f b) : ∃ t, a ≤ t ∧ t < b ∧ f t = j ∧ f (t + 1) = j + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases hfb : j < f b
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hfb; exact ⟨t, h1, by omega, h3, h4⟩
    · exact ⟨b, hab, by omega, by have := hstep b; omega, by have := hstep b; omega⟩

/-- `s` lies on every `nxt`-cycle through `s'`, strictly inside. -/
def OnEveryReturn (nxt : Fin m → Fin m) (s' s : Fin m) : Prop :=
  ∀ j, 0 < j → nxt^[j] s' = s' → ∃ i, 0 < i ∧ i < j ∧ nxt^[i] s' = s

/-- **Cycle step from a position.**  If a token that follows `nxt` is on `s'` at time `a` and enters
`s'` at time `t₂ ≥ a`, it enters every state `s ≠ s'` on all returns to `s'` at some time in
`[a, t₂)`. -/
theorem cycle_from {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {z : Fin k} {nxt : Fin m → Fin m} (hf : I.Follows z nxt)
    (hown : ∀ t, I.owner (conf t z) = z) {s s' : Fin m} (hne : s ≠ s')
    (hcyc : OnEveryReturn nxt s' s) {a t₂ : ℕ} (hat : a ≤ t₂) (ht₂ : t₂ < L)
    (hc₁ : conf a z = s') (h₂ : o t₂ = some (z, s')) :
    ∃ t, a ≤ t ∧ t < t₂ ∧ o t = some (z, s) := by
  classical
  have hc₂ : conf (t₂ + 1) z = s' := by
    have := h t₂ ht₂; rw [h₂] at this; rw [this.2, Function.update_self]
  set f := fun t => zMoves o z a t with hfdef
  have hstep : ∀ t, a ≤ t → f (t + 1) ≤ f t + 1 := by
    intro t ht; simp only [hfdef]; rw [zMoves_succ o z ht]; split_ifs <;> omega
  have hpos : 0 < f (t₂ + 1) := by
    simp only [hfdef]; rw [zMoves_succ o z hat]
    rw [ite_eq_left_iff.2 (fun hn => absurd ⟨s', h₂⟩ hn)]; omega
  have hit := conf_iter h hf hown (a := a) (t₂ + 1) (by omega) (by omega)
  rw [hc₁, hc₂] at hit
  obtain ⟨i, hi0, hic, hi⟩ := hcyc _ hpos hit.symm
  set g := fun t => f (max t a) with hgdef
  have hgstep : ∀ t, g (t + 1) ≤ g t + 1 := by
    intro t; simp only [hgdef]
    by_cases ht : a ≤ t
    · rw [max_eq_left ht, max_eq_left (by omega)]; exact hstep t ht
    · rw [max_eq_right (by omega : t ≤ a)]
      by_cases ht' : a ≤ t + 1
      · have : t + 1 = a := by omega
        rw [this, max_self]; omega
      · rw [max_eq_right (by omega)]; omega
  obtain ⟨t, hat', htb, hft, hft'⟩ := exists_step_eq (f := g) (a := a) (b := t₂ + 1)
    (by omega) hgstep (j := i - 1) (by simp [hgdef, hfdef, zMoves]) (by
      simp only [hgdef, max_eq_left (by omega : a ≤ t₂ + 1)]; omega)
  simp only [hgdef, max_eq_left hat', max_eq_left (by omega : a ≤ t + 1)] at hft hft'
  have hmz : ∃ s₂, o t = some (z, s₂) := by
    by_contra hn
    have := zMoves_succ o z (a := a) hat'
    rw [ite_eq_right_iff.2 (fun h => absurd h hn)] at this
    simp only [hfdef] at hft hft'; omega
  obtain ⟨s₂, hs₂⟩ := hmz
  have hpos' := conf_iter h hf hown (a := a) (t + 1) (by omega) (by omega)
  have hmv := h t (by omega)
  rw [hs₂] at hmv
  rw [hmv.2, Function.update_self, hc₁] at hpos'
  simp only [hfdef] at hft'
  rw [hft', show i - 1 + 1 = i by omega, hi] at hpos'
  subst hpos'
  refine ⟨t, hat', ?_, hs₂⟩
  by_contra hge
  have : t = t₂ := by omega
  subst this
  rw [h₂] at hs₂
  exact hne (Prod.ext_iff.1 (Option.some_inj.1 hs₂)).2.symm

/-- **Cycle step.**  Between two entries of a token that follows `nxt` into `s'`, it enters every
state `s ≠ s'` that lies on all returns to `s'`. -/
theorem cycle_between {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {z : Fin k} {nxt : Fin m → Fin m} (hf : I.Follows z nxt)
    (hown : ∀ t, I.owner (conf t z) = z) {s s' : Fin m} (hne : s ≠ s')
    (hcyc : OnEveryReturn nxt s' s) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (ht₂ : t₂ < L)
    (h₁ : o t₁ = some (z, s')) (h₂ : o t₂ = some (z, s')) :
    ∃ t, t₁ < t ∧ t < t₂ ∧ o t = some (z, s) := by
  have hc₁ : conf (t₁ + 1) z = s' := by
    have := h t₁ (by omega); rw [h₁] at this; rw [this.2, Function.update_self]
  obtain ⟨t, h1, h2, h3⟩ := cycle_from h hf hown hne hcyc (a := t₁ + 1) (by omega) ht₂ hc₁ h₂
  exact ⟨t, by omega, h2, h3⟩

/-- **Cycle step for counts.** -/
theorem nEnt_cycle_le {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {z : Fin k} {nxt : Fin m → Fin m} (hf : I.Follows z nxt)
    (hown : ∀ t, I.owner (conf t z) = z) {s s' : Fin m} (hne : s ≠ s')
    (hcyc : OnEveryReturn nxt s' s) (a b : ℕ) (hb : b ≤ L) :
    nEnt o z s' a b ≤ nEnt o z s a b + 1 := by
  unfold nEnt
  apply card_le_of_between
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
  obtain ⟨t, h1, h2, hot⟩ := cycle_between h hf hown hne hcyc hlt (by omega) ht₁.2 ht₂.2
  exact ⟨t, by simp only [entSet, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, hot⟩,
    by omega, h2⟩

end MX
