import StripsOneOne.MXWindowAnchor
import StripsOneOne.MXTrace
import StripsOneOne.MXSmall

/-!
# Returning windows between cuts (HANDOFF.md §42)

`no_returning_window` (`MXWindowAnchor.lean`) needs one common start time `T₀` for all tokens.  For
the joint parking problem (§40, §41) this is the obstruction: two choice tokens may be parked well
(fully visible) only at different times.  Here the window is bounded by two **cuts** of the trace
instead of two times, so every token has its own window.

* **`relinearise`**: for downsets `A₁ ⊆ A₂` of a cheapest run there is a cheapest run of three
  phases (`A₁`, then `A₂ \ A₁`, then the rest, each in the original order) that passes through the
  configurations after `A₁` and after `A₂` at times `L` and `L + L`.  It keeps the owner and
  validity invariants at all times, so every time-based lemma applies to cuts.
* **`no_returning_cut`**: in a cheapest run there are no downsets `A₁ ⊆ A₂` such that some token
  moves in `A₂ \ A₁`, every token that moves there returns there to its position after `A₁`, and no
  token skips (a token that enters the twin of another token's position after `A₁` does so before
  its own first return).  The conditions only involve each token's own walk between its two cut
  points, so the parking positions of different tokens are decoupled up to causal closure.
* **`anchor_cut`**: `anchor_vis` at a cut.  Visibility is only required for the states held at the
  cut, and the cut can let tokens lag behind (a minimal cut holds fewer states).
-/

namespace MX

variable {k m : ℕ}

/-- **Re-linearisation at two cuts.** -/
theorem relinearise {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    {A₁ A₂ : Finset ℕ} (h12 : A₁ ⊆ A₂) (hA₂ : ∀ u ∈ A₂, u < L)
    (hd₁ : Down I conf o A₁) (hd₂ : Down I conf o A₂) :
    ∃ (C : ℕ → Conf k m) (O : ℕ → Option (Fin k × Fin m)), IsShortest I C O (L + L + L) ∧
      (∀ t z, I.owner (C t z) = z) ∧ (∀ t z z', z ≠ z' → I.twin (C t z) ≠ some (C t z')) ∧
      C L = posAfter conf o A₁ ∧ C (L + L) = posAfter conf o A₂ ∧
      ∀ t, t < L → O (L + t) = if t ∈ A₂ ∧ t ∉ A₁ then o t else none := by
  classical
  set R := Finset.range L
  have hR : ∀ u ∈ R, u < L := fun u hu => Finset.mem_range.1 hu
  have hRd : Down I conf o R := fun t' ht' u hdep =>
    Finset.mem_range.2 (lt_trans hdep.1 (Finset.mem_range.1 ht'))
  have hd₀ : Down I conf o ∅ := fun t' ht' => absurd ht' (Finset.notMem_empty _)
  obtain ⟨c₁, o₁, r₁, s₁, e₁, ho₁⟩ := run_between h.1 (Finset.empty_subset A₁)
    (fun u hu => hA₂ u (h12 hu)) hd₀ hd₁
  obtain ⟨c₂, o₂, r₂, s₂, e₂, ho₂⟩ := run_between h.1 h12 hA₂ hd₁ hd₂
  obtain ⟨c₃, o₃, r₃, s₃, e₃, ho₃⟩ := run_between h.1 (fun u hu => Finset.mem_range.2 (hA₂ u hu))
    hR hd₂ hRd
  have r₁₂ := isRun_glue r₁ r₂ (by rw [e₁, s₂])
  have hA₂e : L = 0 → A₂ = ∅ := by
    intro hL; ext u; simp only [Finset.notMem_empty, iff_false]; intro hu; have := hA₂ u hu; omega
  have r₁₂₃ := isRun_glue r₁₂ r₃ (by
    by_cases hL : L = 0
    · have h2 := hA₂e hL
      have h1 : A₁ = ∅ := Finset.subset_empty.1 (h2 ▸ h12)
      subst hL
      simp only [le_refl, ite_true]
      rw [s₃, h2, ← h1, ← e₁]
    · simp only [show ¬ L + L ≤ L by omega, ite_false, show L + L - L = L by omega]
      rw [e₂, s₃])
  set C' := fun t => if t ≤ L + L then (fun t => if t ≤ L then c₁ t else c₂ (t - L)) t
    else c₃ (t - (L + L)) with hC'
  set O' := fun t => if t < L + L then (fun t => if t < L then o₁ t else o₂ (t - L)) t
    else o₃ (t - (L + L)) with hO'
  have hcount : nMoves O' (L + L + L) = nMoves o L := by
    rw [nMoves_glue, nMoves_glue, nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [ho₁, ho₂, ho₃]
    have htL : t < L := Finset.mem_range.1 ht
    by_cases h1 : t ∈ A₁
    · simp [h1, h12 h1]
    · by_cases h2 : t ∈ A₂
      · simp [h1, h2]
      · simp [h1, h2, htL]
  have hC0 : C' 0 = conf 0 := by
    simp only [hC', Nat.zero_le, ite_true]; rw [s₁, posAfter_empty]
  have hCL : C' (L + L + L) = conf L := by
    simp only [hC']
    by_cases hL : L = 0
    · subst hL; simp only [le_refl, ite_true]; rw [s₁, posAfter_empty]
    · simp only [show ¬ L + L + L ≤ L + L by omega, ite_false, show L + L + L - (L + L) = L by omega]
      rw [e₃]; funext z
      exact posAfter_eq h.1 le_rfl (fun u hu => by
        simp only [movesIn, Finset.mem_filter] at hu; exact hR u hu.1)
        (fun u hu s _ => Finset.mem_range.2 hu)
  have hC₁ : C' L = posAfter conf o A₁ := by
    simp only [hC', show L ≤ L + L by omega, le_refl, ite_true]; exact e₁
  have hC₂ : C' (L + L) = posAfter conf o A₂ := by
    by_cases hL : L = 0
    · have h2 := hA₂e hL
      have h1 : A₁ = ∅ := Finset.subset_empty.1 (h2 ▸ h12)
      subst hL
      simp only [hC', le_refl, ite_true]
      rw [e₁, h1, h2]
    · simp only [hC', le_refl, ite_true, show ¬ L + L ≤ L by omega, ite_false,
        show L + L - L = L by omega]
      exact e₂
  -- freeze the configuration after the end, so that the invariants hold at all times
  set C : ℕ → Conf k m := fun t => C' (min t (L + L + L)) with hCdef
  have hCmin : ∀ t, t ≤ L + L + L → C t = C' t := by
    intro t ht; simp only [hCdef]; rw [min_eq_left ht]
  have hrun : IsRun I C O' (L + L + L) := by
    intro t ht
    rw [hCmin t (by omega), hCmin (t + 1) (by omega)]
    exact r₁₂₃ t ht
  have hC00 : C 0 = conf 0 := by rw [hCmin 0 (by omega)]; exact hC0
  have hCfix : ∀ t, C t = C (min t (L + L + L)) := by
    intro t; simp only [hCdef]; rw [min_eq_left (min_le_right _ _)]
  have hshort : IsShortest I C O' (L + L + L) := by
    refine ⟨hrun, fun N hN => ?_⟩
    rw [hC00, hCmin _ le_rfl, hCL] at hN
    rw [hcount]; exact h.2 N hN
  refine ⟨C, O', hshort, ?_, ?_, ?_, ?_, ?_⟩
  · intro t z
    rw [hCfix t]
    exact owner_conf hrun (by rw [hC00]; exact hown) _ (min_le_right _ _) z
  · intro t z z' hzz'
    rw [hCfix t]
    exact valid_run hI hrun (by rw [hC00]; exact hval) _ (min_le_right _ _) z z' hzz'
  · rw [hCmin L (by omega)]; exact hC₁
  · rw [hCmin (L + L) (by omega)]; exact hC₂
  · intro t ht
    simp only [hO', show L + t < L + L by omega, ite_true, show ¬ L + t < L by omega,
      ite_false, show L + t - L = t by omega]
    rw [ho₂]

/-- **No returning window between cuts.**  See the module docstring. -/
theorem no_returning_cut {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    {A₁ A₂ : Finset ℕ} (h12 : A₁ ⊆ A₂) (hA₂ : ∀ u ∈ A₂, u < L)
    (hd₁ : Down I conf o A₁) (hd₂ : Down I conf o A₂)
    {t₀ : ℕ} {i₀ : Fin k} {s₀ : Fin m} (ht₀ : t₀ ∈ A₂) (ht₀' : t₀ ∉ A₁)
    (hmv : o t₀ = some (i₀, s₀))
    (hret : ∀ u, (∃ t s, t ∈ A₂ ∧ t ∉ A₁ ∧ o t = some (u, s)) →
      ∃ t, t ∈ A₂ ∧ t ∉ A₁ ∧ o t = some (u, posAfter conf o A₁ u))
    (hnoskip : ∀ z u s', I.twin (posAfter conf o A₁ z) = some s' → I.owner s' = u → u ≠ z →
      ∀ t₂ t, t₂ < t → t₂ ∈ A₂ → t₂ ∉ A₁ → t ∈ A₂ → t ∉ A₁ →
        o t₂ = some (u, posAfter conf o A₁ u) → o t = some (u, s') →
        ∃ t₁, t₁ < t₂ ∧ t₁ ∈ A₂ ∧ t₁ ∉ A₁ ∧ o t₁ = some (u, s')) : False := by
  classical
  obtain ⟨C, O, hs, hown', hval', hC₁, -, hO⟩ := relinearise hI h hown hval h12 hA₂ hd₁ hd₂
  -- a move in the middle phase is a move of `A₂ \ A₁`
  have hdec : ∀ t p, L ≤ t → t < L + L → O t = some p →
      t - L ∈ A₂ ∧ t - L ∉ A₁ ∧ o (t - L) = some p := by
    intro t p h1 h2 hp
    have e := hO (t - L) (by omega)
    rw [show L + (t - L) = t by omega, hp] at e
    by_cases hc : t - L ∈ A₂ ∧ t - L ∉ A₁
    · rw [ite_eq_left hc] at e; exact ⟨hc.1, hc.2, e.symm⟩
    · rw [ite_eq_right hc] at e; exact absurd e (by simp)
  have henc : ∀ t, t ∈ A₂ → t ∉ A₁ → O (L + t) = o t := by
    intro t h1 h2; rw [hO t (hA₂ t h1), ite_eq_left ⟨h1, h2⟩]
  refine no_returning_window hI hs hown' hval' (T₀ := L) (T₁ := L + L) (by omega)
    (t₀ := L + t₀) (by omega) (by have := hA₂ t₀ ht₀; omega)
    (by rw [henc t₀ ht₀ ht₀']; exact hmv) ?_ ?_
  · rintro u ⟨t, s, h1, h2, hot⟩
    obtain ⟨a1, a2, a3⟩ := hdec t _ h1 h2 hot
    obtain ⟨t', b1, b2, b3⟩ := hret u ⟨t - L, s, a1, a2, a3⟩
    exact ⟨L + t', by omega, by have := hA₂ t' b1; omega, by rw [henc t' b1 b2, b3, hC₁]⟩
  · intro z u s' hs' hu hne t₂ t h1 h2 h3 ht₂ hot
    rw [hC₁] at hs' ht₂
    obtain ⟨a1, a2, a3⟩ := hdec t₂ _ h1 (by omega) ht₂
    obtain ⟨b1, b2, b3⟩ := hdec t _ (by omega) h3 hot
    obtain ⟨t₁, c1, c2, c3, c4⟩ := hnoskip z u s' hs' hu hne (t₂ - L) (t - L) (by omega)
      a1 a2 b1 b2 a3 b3
    exact ⟨L + t₁, by omega, by omega, by rw [henc t₁ c2 c3]; exact c4⟩

/-- **The anchor lemma on a cut.**  `anchor_vis` with the start time replaced by a downset `A`:
if every token of `K` sees, after `A`, the states held at `A` by `K` (a token entering the twin of a
`K`-position after `A` does so before its own first return, or the token never enters it), then some
`z ∈ K` never returns after `A` to its position at `A`. -/
theorem anchor_cut {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    {A : Finset ℕ} (hA : ∀ u ∈ A, u < L) (hd : Down I conf o A) (K : Finset (Fin k))
    (hK : K.Nonempty)
    (hvis : ∀ z ∈ K, ∀ s', I.twin (posAfter conf o A z) = some s' → I.owner s' ≠ z →
      (I.owner s' ∈ K ∧ ∀ t₂, t₂ < L → t₂ ∉ A →
        o t₂ = some (I.owner s', posAfter conf o A (I.owner s')) →
        ∃ t₁, t₁ < t₂ ∧ t₁ ∉ A ∧ o t₁ = some (I.owner s', s')) ∨
      ∀ t, t < L → t ∉ A → o t ≠ some (I.owner s', s')) :
    ∃ z ∈ K, ∀ t, t < L → t ∉ A → o t ≠ some (z, posAfter conf o A z) := by
  classical
  set R := Finset.range L
  have hAR : A ⊆ R := fun u hu => Finset.mem_range.2 (hA u hu)
  have hRd : Down I conf o R := fun t' ht' u hdep =>
    Finset.mem_range.2 (lt_trans hdep.1 (Finset.mem_range.1 ht'))
  obtain ⟨C, O, hs, hown', hval', hC₁, -, hO⟩ :=
    relinearise hI h hown hval hAR (fun u hu => Finset.mem_range.1 hu) hd hRd
  have hdec : ∀ t p, L ≤ t → t < L + L → O t = some p →
      t - L < L ∧ t - L ∉ A ∧ o (t - L) = some p := by
    intro t p h1 h2 hp
    have e := hO (t - L) (by omega)
    rw [show L + (t - L) = t by omega, hp] at e
    by_cases hc : t - L ∈ R ∧ t - L ∉ A
    · rw [ite_eq_left hc] at e; exact ⟨Finset.mem_range.1 hc.1, hc.2, e.symm⟩
    · rw [ite_eq_right hc] at e; exact absurd e (by simp)
  have henc : ∀ t, t < L → t ∉ A → O (L + t) = o t := by
    intro t h1 h2; rw [hO t h1, ite_eq_left ⟨Finset.mem_range.2 h1, h2⟩]
  obtain ⟨z, hz, hz'⟩ := anchor_window hI hs hown' K hK (T₀ := L) (T₁ := L + L) (by omega) (by
    intro z hz s' hs' hne
    rw [hC₁] at hs'
    rcases hvis z hz s' hs' hne with ⟨hin, hv⟩ | hnot
    · left
      refine ⟨hin, fun t₂ h1 h2 h3 => ?_⟩
      rw [hC₁] at h3
      obtain ⟨a1, a2, a3⟩ := hdec t₂ _ h1 h2 h3
      obtain ⟨t₁, b1, b2, b3⟩ := hv (t₂ - L) a1 a2 a3
      exact ⟨L + t₁, by omega, by omega, by rw [henc t₁ (by omega) b2]; exact b3⟩
    · right
      intro t h1 h2 hot
      obtain ⟨a1, a2, a3⟩ := hdec t _ h1 h2 hot
      exact hnot (t - L) a1 a2 a3)
  refine ⟨z, hz, fun t h1 h2 hot => hz' (L + t) (by omega) (by omega) ?_⟩
  rw [henc t h1 h2, hot, hC₁]

end MX
