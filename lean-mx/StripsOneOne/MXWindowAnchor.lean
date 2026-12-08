import StripsOneOne.MXOneChoice

/-!
# The anchor lemma on a bounded window, and the skip characterisation (HANDOFF.md §40)

* `isShortest_prefix`: a prefix of a cheapest run is a cheapest run.
* **`anchor_window`**: `anchor_vis` on a window `[T₀, T₁)`.  Owners outside `K` only have to stay
  away from the relevant twins *inside the window*, and the anchor never re-enters its state inside
  the window.
* **`skip_of_returns`** (the deletion half in its final form): in a cheapest run, let every token
  of a nonempty set `K` re-enter its time-`T₀` state inside `[T₀, T₁)`.  Then some `z ∈ K` sits at
  `T₀` on the twin of a state `s'` of another token `u` that `u` enters inside the window, and
  either `u ∉ K` (`u` does not return inside the window), or `u` returns to its own time-`T₀` state
  *before* entering `s'` (a **skip**: `u` completes a cycle avoiding the state held by `z`).
  Cycle tokens never skip, so every obstruction to the deletion half is a choice token skipping a
  held state, or a token leaving the window without returning.
-/

namespace MX

variable {k m : ℕ}

/-- A prefix of a cheapest run is a cheapest run. -/
lemma isShortest_prefix {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {T : ℕ} (hT : T ≤ L) : IsShortest I conf o T := by
  refine ⟨fun t ht => h.1 t (by omega), fun N hN => ?_⟩
  have hsuf := reach_suffix h.1 hT
  have := h.2 _ (reach_trans hN hsuf)
  have hsplit := nMoves_split o T (L - T)
  rw [show T + (L - T) = L by omega] at hsplit
  omega

/-- **Anchor lemma on a window.** -/
theorem anchor_window {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (K : Finset (Fin k)) (hK : K.Nonempty) {T₀ T₁ : ℕ}
    (hT₁ : T₁ ≤ L)
    (hvis : ∀ z ∈ K, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ≠ z →
      (I.owner s' ∈ K ∧ ∀ t₂, T₀ ≤ t₂ → t₂ < T₁ →
        o t₂ = some (I.owner s', conf T₀ (I.owner s')) →
        ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (I.owner s', s')) ∨
      ∀ t, T₀ ≤ t → t < T₁ → o t ≠ some (I.owner s', s')) :
    ∃ z ∈ K, ∀ t, T₀ ≤ t → t < T₁ → o t ≠ some (z, conf T₀ z) :=
  anchor_vis hI (isShortest_prefix h hT₁) hown K hK hvis

/-- **The skip characterisation.**  See the module docstring. -/
theorem skip_of_returns {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (K : Finset (Fin k)) (hK : K.Nonempty) {T₀ T₁ : ℕ}
    (hT₁ : T₁ ≤ L)
    (hret : ∀ z ∈ K, ∃ t, T₀ ≤ t ∧ t < T₁ ∧ o t = some (z, conf T₀ z)) :
    ∃ z ∈ K, ∃ s', I.twin (conf T₀ z) = some s' ∧ I.owner s' ≠ z ∧
      (∃ t, T₀ ≤ t ∧ t < T₁ ∧ o t = some (I.owner s', s')) ∧
      (I.owner s' ∉ K ∨ ∃ t₂, T₀ ≤ t₂ ∧ t₂ < T₁ ∧
        o t₂ = some (I.owner s', conf T₀ (I.owner s')) ∧
        ∀ t₁, T₀ ≤ t₁ → t₁ < t₂ → o t₁ ≠ some (I.owner s', s')) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨z, hz, hz'⟩ := anchor_window hI h hown K hK hT₁ (by
    intro z hz s' hs' hne
    by_cases hent : ∃ t, T₀ ≤ t ∧ t < T₁ ∧ o t = some (I.owner s', s')
    · left
      obtain ⟨hin, hvis⟩ := hno z hz s' hs' hne hent
      exact ⟨hin, fun t₂ h1 h2 h3 => by
        by_contra hc
        push Not at hc
        obtain ⟨t₁, a1, a2, a3⟩ := hvis t₂ h1 h2 h3
        exact hc t₁ a1 a2 a3⟩
    · right
      intro t h1 h2 hot
      exact hent ⟨t, h1, h2, hot⟩)
  obtain ⟨t, h1, h2, h3⟩ := hret z hz
  exact hz' t h1 h2 h3

/-- **No returning window.**  In a cheapest run there is no window `[T₀, T₁)` in which some token
moves, every token that moves returns to its time-`T₀` state, and no token skips: whenever a token
`u` enters, inside the window, the twin of the time-`T₀` state of another token, it does so before
its own first return.  (The single-rate case of the rigid/soft attack: all relevant tokens are fast
enough to return, and full-visibility parking rules out skips.) -/
theorem no_returning_window {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) {T₀ T₁ : ℕ} (hT₁ : T₁ ≤ L)
    {t₀ : ℕ} {i₀ : Fin k} {s₀ : Fin m} (h₀ : T₀ ≤ t₀) (h₁ : t₀ < T₁) (hmv : o t₀ = some (i₀, s₀))
    (hret : ∀ u, (∃ t s, T₀ ≤ t ∧ t < T₁ ∧ o t = some (u, s)) →
      ∃ t, T₀ ≤ t ∧ t < T₁ ∧ o t = some (u, conf T₀ u))
    (hnoskip : ∀ z u s', I.twin (conf T₀ z) = some s' → I.owner s' = u → u ≠ z →
      ∀ t₂ t, T₀ ≤ t₂ → t₂ < t → t < T₁ → o t₂ = some (u, conf T₀ u) → o t = some (u, s') →
        ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (u, s')) : False := by
  classical
  set K := Finset.univ.filter (fun u => ∃ t s, T₀ ≤ t ∧ t < T₁ ∧ o t = some (u, s))
  have hK : K.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, t₀, s₀, h₀, h₁, hmv⟩⟩
  have hretK : ∀ z ∈ K, ∃ t, T₀ ≤ t ∧ t < T₁ ∧ o t = some (z, conf T₀ z) :=
    fun z hz => hret z (Finset.mem_filter.1 hz).2
  obtain ⟨z, hz, s', hs', hne, ⟨t, ht1, ht2, hot⟩, hcase⟩ := skip_of_returns hI h hown K hK hT₁ hretK
  have huK : I.owner s' ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ _, t, s', ht1, ht2, hot⟩
  rcases hcase with hnot | ⟨t₂, a1, a2, a3, a4⟩
  · exact hnot huK
  · -- the skip: `u` returned at `t₂` before entering `s'`; take its first entry after `t₂`
    have hex : ∃ t', t₂ < t' ∧ t' < T₁ ∧ o t' = some (I.owner s', s') := by
      by_contra hc
      push Not at hc
      rcases lt_trichotomy t t₂ with hlt | heq | hgt
      · exact a4 t ht1 hlt hot
      · subst heq; rw [a3] at hot
        have := (Prod.mk.inj (Option.some.inj hot)).2
        exact hval T₀ z _ (Ne.symm hne) (by rw [this]; exact hs')
      · exact hc t hgt ht2 hot
    obtain ⟨t', b1, b2, b3⟩ := hex
    obtain ⟨t₁, c1, c2, c3⟩ := hnoskip z (I.owner s') s' hs' rfl hne t₂ t' a1 b1 b2 a3 b3
    exact a4 t₁ c1 c2 c3

end MX
