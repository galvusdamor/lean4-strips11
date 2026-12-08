import StripsOneOne.MXCutVertexProbe
import StripsOneOne.MXRingInterleave

/-!
# Relay entries of a cut vertex: chase lemma and the pressed dichotomy (HANDOFF.md §47)

`MXCutVertexProbe.lean` bounds free entries and closed-pair entries of a cut vertex `X`; what
remains for the bowtie are *relay entries* (`X` enters a state twinned with `x₁` while the other
neighbour `x_b` on the same side points at `X`).

* **`cut_chase`** (the box lemma without closedness).  For any token set `S` and times `p ≤ q`:
  if some token returns, with a move in between, to an interface state of the cut `S | Sᶜ` within
  `[p, q]`, then either an `S`-move of `[p, q)` enters the twin of a state held by a non-`S` token
  at time `p`, or a non-`S` move of `[p, q)` enters the twin of a state held by an `S`-token at
  time `q`.  (Split run `S` first; only the *actual* moves have to avoid the frozen side.)
  `cut_once` is the special case of closed sides, `cv_engage_fwd/bwd` the special case `S = A`
  for a cut vertex.  Applied with `Sᶜ` it gives the mirror statement.
* `cv_outClosed`, `cv_inClosed`: for a cut vertex, "`X` does not point into `A`" and "no `A`-token
  points at `X`" are exactly the two closedness notions of the cut `A`.
* **`cv_unpressed_cross`** (the pressed dichotomy).  Call an entry of `X` into a state twinned
  into `A` a *crossing* if `X` did not point into `A` just before (`cvCross`).  If at a single time
  `t₀` no `A`-token points at `X`, then `X` crosses into `A` at most `2 |S| + 1` times
  (`S = cvStates I A X`): every crossing time is a closed time of the outer side, so the crossings
  before `t₀` lie in one box and those after `t₀` in another (`box_card`).
* **`cv_pressed`**: hence if `X` crosses into `A` more than `2 |S| + 1` times, then at *every*
  time some `A`-token points at `X` ("`X` is pressed from `A` throughout").  For a bowtie this
  holds for both sides at once, or the crossings, and with them the whole run, are polynomial
  (paper: between crossings the run is a ring plus a hanging path).

All relay entries of unbounded multiplicity therefore live in the *doubly pressed* regime, in
which, between wall and free-state events, both cycles of the bowtie behave like pendulums.  The
report of 2026-11-03 (relay entries) uses `cut_chase` on the interior cuts of a cycle to force
commensurable rhythms there; the general pendulum is open.
-/

namespace MX

variable {k m : ℕ}

section Relay

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Chase lemma.**  In a walk-deletion-free run, an interface return of the cut `S | Sᶜ`
within `[p, q]` forces an `S`-move of `[p, q)` into the twin of a non-`S` position at `p`, or a
non-`S` move of `[p, q)` into the twin of an `S`-position at `q`. -/
theorem cut_chase (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (S : Finset (Fin k)) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    {z : Fin k} {t₁ t₂ : ℕ} (h1 : p ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ q)
    (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂) {s' : Fin m}
    (htw : I.twin (conf t₁ z) = some s') (hcross : I.owner s' ∈ S ↔ z ∉ S) :
    (∃ t, p ≤ t ∧ t < q ∧ ∃ i s, o t = some (i, s) ∧ i ∈ S ∧
      ∃ j, j ∉ S ∧ I.twin s = some (conf p j)) ∨
    (∃ t, p ≤ t ∧ t < q ∧ ∃ i s, o t = some (i, s) ∧ i ∉ S ∧
      ∃ j, j ∈ S ∧ I.twin s = some (conf q j)) := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hnA, hnB⟩ := hno
  obtain ⟨hrun, -, -⟩ := split_run h S hpq hqL
    (fun t ht1 ht2 i s hot hi j hj htw' => hnA ⟨t, ht1, ht2, i, s, hot, hi, j, hj, htw'⟩)
    (fun t ht1 ht2 i s hot hi j hj htw' => hnB ⟨t, ht1, ht2, i, s, hot, hi, j, hj, htw'⟩)
  have hdf := hw _ _ _ hrun (split_walkEq S hpq hqL conf o)
  have hown : ∀ t, t < L → ∀ i s, o t = some (i, s) → I.twin s = some (conf t₁ z) →
      i = I.owner s' := by
    intro t ht i s hot hts
    have hmv' := h t ht
    rw [hot] at hmv'
    have : s = s' := by
      have := hI _ _ hts; rw [htw] at this; exact (Option.some.inj this).symm
    rw [← this]; exact hmv'.1.2.1.symm
  by_cases hz : z ∈ S
  · refine split_not_delFree_A S hrun hqL hz h1 h12 h2 hsame hmv ?_ hdf
    intro t ha hb i s hot hi _ hts
    have := hown t (by omega) i s hot hts
    exact (hcross.1 (this ▸ hi)) hz
  · refine split_not_delFree_B S hpq hrun hqL hz h1 h12 h2 hsame hmv ?_ hdf
    intro t ha hb i s hot hi _ hts
    have := hown t (by omega) i s hot hts
    exact hi (this ▸ hcross.2 hz)

/-- If `X` does not point into `A`, the outside of the cut vertex cut is closed. -/
lemma cv_outClosed (hI : I.SymmTwin) {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X)
    {t : ℕ} (hown : ∀ j, I.owner (conf t j) = j) (hX : ¬ PtsInto I conf A X t) :
    OutClosed I conf A t := by
  intro j hj s' htw hs'
  have e := hcut.2 s' (conf t j) (hI _ _ htw) hs' (by rw [hown j]; exact hj)
  rw [hown j] at e
  subst e
  exact hX ⟨s', htw, hs'⟩

/-- If no `A`-token points at `X`, the side `A` of the cut vertex cut is closed. -/
lemma cv_inClosed {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X) {t : ℕ}
    (hown : ∀ j, I.owner (conf t j) = j)
    (hfree : ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X) :
    InClosed I conf A t := by
  intro j hj s' htw
  by_contra hs'
  exact hfree j hj s' htw (hcut.2 (conf t j) s' htw (by rw [hown j]; exact hj) hs')

open Classical in
/-- The crossings of `X` into `A`: entries into states twinned into `A` at times where `X` did
not point into `A`. -/
noncomputable def cvCross (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (A : Finset (Fin k)) (X : Fin k) (L : ℕ) : Finset ℕ :=
  (entIn o X (cvStates I A X) 0 L).filter (fun t => ¬ PtsInto I conf A X t)

/-- **The pressed dichotomy.**  If at one time `t₀` no `A`-token points at `X` (the side `A` is
closed), then `X` crosses into `A` at most `2 |S| + 1` times. -/
theorem cv_unpressed_cross (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X)
    {t₀ : ℕ} (ht₀ : t₀ ≤ L) (hfree : InClosed I conf A t₀) :
    (cvCross I conf o A X L).card ≤ 2 * (cvStates I A X).card + 1 := by
  classical
  set S := cvStates I A X with hSdef
  set C := cvCross I conf o A X L with hCdef
  have hS : ∀ s ∈ S, ∃ s', I.twin s = some s' ∧ (I.owner s' ∈ A ↔ X ∉ A) := by
    intro s hs
    obtain ⟨-, s', htw, hA⟩ := mem_cvStates.1 hs
    exact ⟨s', htw, ⟨fun _ => hcut.1, fun _ => hA⟩⟩
  have memC : ∀ t ∈ C, t < L ∧ (∃ s ∈ S, o t = some (X, s)) ∧ OutClosed I conf A t := by
    intro t ht
    rw [hCdef, cvCross, Finset.mem_filter, mem_entIn] at ht
    obtain ⟨⟨⟨-, htL⟩, hs⟩, hX⟩ := ht
    exact ⟨htL, hs, cv_outClosed hI hcut (hown t (by omega)) hX⟩
  set C₁ := C.filter (fun t => t < t₀) with hC₁
  set C₂ := C.filter (fun t => ¬ t < t₀) with hC₂
  have hsplit : C₁.card + C₂.card = C.card := Finset.card_filter_add_card_filter_not _
  have b₁ : C₁.card ≤ S.card := by
    rcases C₁.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    · set c₁ := C₁.min' hne
      have hc₁ : c₁ ∈ C₁ := C₁.min'_mem hne
      rw [hC₁, Finset.mem_filter] at hc₁
      obtain ⟨-, -, hcl⟩ := memC c₁ hc₁.1
      have hbox := box_card hI h hw A ht₀ (Or.inl ⟨hcl, hfree⟩) X S hS (p := c₁)
      refine le_trans (Finset.card_le_card ?_) hbox
      intro t ht
      have hle : c₁ ≤ t := C₁.min'_le t ht
      rw [hC₁, Finset.mem_filter] at ht
      obtain ⟨-, hs, -⟩ := memC t ht.1
      exact mem_entIn.2 ⟨⟨hle, ht.2⟩, hs⟩
  have b₂ : C₂.card ≤ S.card + 1 := by
    rcases C₂.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    · set c₂ := C₂.max' hne
      have hc₂ : c₂ ∈ C₂ := C₂.max'_mem hne
      rw [hC₂, Finset.mem_filter] at hc₂
      obtain ⟨hc₂L, -, hcl⟩ := memC c₂ hc₂.1
      have hbox := box_card hI h hw A (p := t₀) (q := c₂) (by omega) (Or.inr ⟨hfree, hcl⟩) X S hS
      have hsub : C₂ ⊆ entIn o X S t₀ c₂ ∪ {c₂} := by
        intro t ht
        have hle : t ≤ c₂ := C₂.le_max' t ht
        rw [hC₂, Finset.mem_filter] at ht
        obtain ⟨-, hs, -⟩ := memC t ht.1
        rw [Finset.mem_union, Finset.mem_singleton]
        rcases Nat.lt_or_ge t c₂ with hlt | hge
        · left; exact mem_entIn.2 ⟨⟨by omega, hlt⟩, hs⟩
        · right; omega
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at this
      omega
  omega

/-- **Pressed throughout.**  If `X` crosses into `A` more than `2 |S| + 1` times, then at every
time some `A`-token points at `X`. -/
theorem cv_pressed (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X)
    (hmany : 2 * (cvStates I A X).card + 1 < (cvCross I conf o A X L).card) :
    ∀ t, t ≤ L → ∃ j ∈ A, ∃ y, I.twin (conf t j) = some y ∧ I.owner y = X := by
  intro t ht
  by_contra hno
  have hfree : ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X :=
    fun j hj y hy e => hno ⟨j, hj, y, hy, e⟩
  have := cv_unpressed_cross hI h hw hown hcut ht (cv_inClosed hcut (hown t ht) hfree)
  omega

end Relay

end MX
