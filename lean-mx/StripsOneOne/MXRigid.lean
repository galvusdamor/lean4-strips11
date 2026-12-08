import StripsOneOne.MXLive

/-!
# Rigid flowers (HANDOFF.md §45)

Let `X` have a dominating state `x` (`OnAllCycles`), and two states `a`, `b` in different *lobes*:
a labelling `κ` that arcs avoiding `x` preserve gives `κ a ≠ κ b`.  Let the twins of `x`, `a`, `b`
belong to a set `C` of cycle tokens joined within distance `δ`.  Then `X` enters `x` at most
`4δ + 7` times in a cheapest run, whatever else the instance contains (`rigid_flower_bound`).
* Every lap passes `x` and at most one of `a`, `b`, so `V(a) + V(b) ≤ V(x) + 1` (`ent_ab_le`).
* Through `C`, twin alternation and relative Lipschitz give `V(x) ≤ V(a) + 2δ + 3` and the same
  for `b`.
* Together these give `2V(x) ≤ V(x) + 4δ + 7`.

So a flower whose hub and two lobes are locked to one rigid component cannot revolve.  In the
remaining core of MX (HANDOFF §45) the hubs of the doubly-cyclic tokens are therefore twinned
outside the shared rigid components, as in a mutual top.
-/

namespace MX

variable {k m : ℕ}

section Flower

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {X : Fin k} {x : Fin m} {κ : Fin m → ℕ}

/-- While `X` avoids its hub, its lobe label does not change. -/
lemma label_const (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j)
    (hκ : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κ s = κ s') {a b : ℕ}
    (hb : b ≤ L) (hd : conf a X ≠ x) (hno : ∀ t, a ≤ t → t < b → o t ≠ some (X, x)) :
    ∀ u, a ≤ u → u ≤ b → κ (conf u X) = κ (conf a X) ∧ conf u X ≠ x := by
  have howt := owner_conf h hown0
  intro u hau hub
  induction u with
  | zero => have : a = 0 := by omega
            subst this; exact ⟨rfl, hd⟩
  | succ u ih =>
    rcases Nat.eq_or_lt_of_le hau with e | hlt
    · rw [← e]; exact ⟨rfl, hd⟩
    obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
    have hst := h u (by omega)
    cases hot : o u with
    | none => rw [hot] at hst; rw [hst]; exact ⟨ih1, ih2⟩
    | some p =>
      obtain ⟨j, s⟩ := p
      rw [hot] at hst
      by_cases hjX : j = X
      · subst hjX
        have hsx : s ≠ x := fun e => hno u (by omega) (by omega) (by rw [hot, e])
        rw [hst.2, Function.update_self]
        exact ⟨(hκ _ _ (howt u (by omega) j) hst.1.1 ih2 hsx).symm.trans ih1, hsx⟩
      · rw [hst.2, Function.update_of_ne (Ne.symm hjX)]; exact ⟨ih1, ih2⟩

/-- **Each lap enters at most one of two states in different lobes.** -/
lemma ent_ab_le (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j) {ρ : Fin m → ℕ}
    (hcyc : OnAllCycles I X x ρ)
    (hκ : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κ s = κ s') {a b : Fin m}
    (hab : κ a ≠ κ b) (hax : a ≠ x) (hbx : b ≠ x) :
    nEnt o X a 0 L + nEnt o X b 0 L ≤ nEnt o X x 0 L + 1 := by
  classical
  have hne : a ≠ b := fun e => hab (by rw [e])
  have hdisj : Disjoint (entSet o X a 0 L) (entSet o X b 0 L) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [entSet, Finset.mem_filter] at h1 h2
    exact hne (Prod.mk.inj (Option.some_inj.1 (h1.2.symm.trans h2.2))).2
  have hcard := card_le_of_between (entSet o X a 0 L ∪ entSet o X b 0 L) (entSet o X x 0 L) (by
    intro t ht t' ht' htt
    have hmem : ∀ u, u ∈ entSet o X a 0 L ∪ entSet o X b 0 L →
        u < L ∧ (o u = some (X, a) ∨ o u = some (X, b)) := by
      intro u hu
      rcases Finset.mem_union.1 hu with hu | hu <;>
        simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hu
      · exact ⟨hu.1.2, Or.inl hu.2⟩
      · exact ⟨hu.1.2, Or.inr hu.2⟩
    obtain ⟨htL, hot⟩ := hmem t ht
    obtain ⟨ht'L, hot'⟩ := hmem t' ht'
    have hx : ∀ u, t < u → u < t' → o u = some (X, x) →
        ∃ c ∈ entSet o X x 0 L, t ≤ c ∧ c < t' := by
      intro u h1 h2 hu
      refine ⟨u, ?_, by omega, h2⟩
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.zero_le _, by omega⟩, hu⟩
    -- the same state twice: the dominating state lies between
    have hsame : ∀ s, s ≠ x → o t = some (X, s) → o t' = some (X, s) →
        ∃ c ∈ entSet o X x 0 L, t ≤ c ∧ c < t' := by
      intro s hsx h1 h2
      obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hsx htt ht'L h1 h2
      exact hx u hu1 hu2 hu3
    -- different lobes: the hub lies between
    have hdiff : ∀ s s', s ≠ x → s' ≠ x → κ s ≠ κ s' → o t = some (X, s) →
        o t' = some (X, s') → ∃ c ∈ entSet o X x 0 L, t ≤ c ∧ c < t' := by
      intro s s' hsx hs'x hss h1 h2
      by_contra hno
      push Not at hno
      have hno' : ∀ u, t + 1 ≤ u → u < t' → o u ≠ some (X, x) := by
        intro u hu1 hu2 hu
        obtain ⟨c, hc, hc1, hc2⟩ := hx u (by omega) hu2 hu
        exact absurd (hno c hc hc1) (by omega)
      have hc1 : conf (t + 1) X = s := by
        have := h t htL; rw [h1] at this; rw [this.2, Function.update_self]
      obtain ⟨hk, hnx⟩ := label_const h hown0 hκ (a := t + 1) (b := t') (by omega)
        (by rw [hc1]; exact hsx) hno' t' (by omega) le_rfl
      have hst := h t' ht'L
      rw [h2] at hst
      have howt := owner_conf h hown0
      have := hκ _ _ (howt t' (by omega) X) hst.1.1 hnx hs'x
      rw [hc1] at hk
      exact hss (hk.symm.trans this)
    rcases hot with h1 | h1 <;> rcases hot' with h2 | h2
    · exact hsame a hax h1 h2
    · exact hdiff a b hax hbx hab h1 h2
    · exact hdiff b a hbx hax (Ne.symm hab) h1 h2
    · exact hsame b hbx h1 h2)
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  exact hcard

end Flower

/-- **Rigid flower lemma.**  See the module docstring. -/
theorem rigid_flower_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {X : Fin k} {x a b : Fin m} {ρ : Fin m → ℕ}
    (hcyc : OnAllCycles I X x ρ) {κ : Fin m → ℕ}
    (hκ : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κ s = κ s')
    (hab : κ a ≠ κ b) (hax : a ≠ x) (hbx : b ≠ x) (hoa : I.owner a = X) (hob : I.owner b = X)
    {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ C, I.CycleTok z (nxt z)) {δ : ℕ}
    (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d) (hXC : X ∉ C)
    {x' a' b' : Fin m} (hx' : I.twin x = some x') (ha' : I.twin a = some a')
    (hb' : I.twin b = some b') (hx'C : I.owner x' ∈ C) (ha'C : I.owner a' ∈ C)
    (hb'C : I.owner b' ∈ C) :
    nEnt o X x 0 L ≤ 4 * δ + 7 := by
  have hown0 : ∀ j, I.owner (conf 0 j) = j := hown 0
  have hne : ∀ s, I.owner s ∈ C → I.owner s ≠ X := fun s hs e => hXC (e ▸ hs)
  -- the hub is entered at most `2δ + 3` more often than each lobe state
  have hub_le : ∀ s s', I.owner s = X → I.twin s = some s' → I.owner s' ∈ C →
      nEnt o X x 0 L ≤ nEnt o X s 0 L + 2 * δ + 3 := by
    intro s s' hos hss' hs'C
    have e1 := nEnt_twin_le hI h hx' rfl (hne x' hx'C) 0 L le_rfl
    obtain ⟨d, hd, hw⟩ := hconn _ hs'C _ hx'C
    have e2 := nEnt_within_rel hI h hown hS 0 hs'C (s' := s') rfl _ d hw x' rfl
    have e3 := nEnt_twin_le hI h (hI _ _ hss') hos (Ne.symm (hne s' hs'C)) 0 L le_rfl
    omega
  have ea := hub_le a a' hoa ha' ha'C
  have eb := hub_le b b' hob hb' hb'C
  have eab := ent_ab_le h.1 hown0 hcyc hκ hab hax hbx (L := L) (o := o)
  omega

/-- Every state of a rigid flower is entered at most `4δ + 8` times. -/
theorem rigid_flower_states {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {X : Fin k} {x a b : Fin m} {ρ : Fin m → ℕ}
    (hcyc : OnAllCycles I X x ρ) {κ : Fin m → ℕ}
    (hκ : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κ s = κ s')
    (hab : κ a ≠ κ b) (hax : a ≠ x) (hbx : b ≠ x) (hoa : I.owner a = X) (hob : I.owner b = X)
    {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ C, I.CycleTok z (nxt z)) {δ : ℕ}
    (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d) (hXC : X ∉ C)
    {x' a' b' : Fin m} (hx' : I.twin x = some x') (ha' : I.twin a = some a')
    (hb' : I.twin b = some b') (hx'C : I.owner x' ∈ C) (ha'C : I.owner a' ∈ C)
    (hb'C : I.owner b' ∈ C) (s : Fin m) :
    nEnt o X s 0 L ≤ 4 * δ + 8 := by
  have hx := rigid_flower_bound hI h hown hcyc hκ hab hax hbx hoa hob hS hconn hXC hx' ha'
    hb' hx'C ha'C hb'C
  by_cases hs : s = x
  · rw [hs]; omega
  · have := nEnt_le_dom h.1 (hown 0) hcyc hs (a := 0) (b := L) le_rfl
    omega

end MX
