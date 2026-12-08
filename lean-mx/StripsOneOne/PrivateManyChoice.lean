import StripsOneOne.PrivateTwoChoice
import StripsOneOne.MXManyChoice

/-!
# STRIPS-1-1 with a bounded number of non-cyclic goal components (HANDOFF.md §47)

A private-track task in which every goal component except those of the goal literals in a set
`G₀` is a simple directed cycle has plans of length polynomial in the number of literals and
goals, for each fixed `|G₀|` (`private_manyChoice_plan`).  The degree is `O(|G₀|²)`.

This is `MX.manyLive_bound` transported through Theorem C′ (`mx_isShortestFrom`), as in
`private_twoChoice_plan`: the tokens of the goal literals in `G₀` are the choice tokens (one of
them, that of `g₁ ∈ G₀`, also owns the dead literals of goal-free components), and every other
token is live on its own states, its arcs following `succ`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A literal whose token is not the token of any goal literal in `G₀` lies in a goal component
connected to no literal of `G₀`. -/
lemma tok_liveQ {T : Task n} (hpt : T.PrivateTrack) {g₁ : Lit n} (hg₁ : g₁ ∈ T.goal)
    {G₀ : Finset (Lit n)} (hg₁G : g₁ ∈ G₀) {l : Lit n} {z : Fin T.goal.card}
    (hz : tok T hg₁ l = z) (hzQ : z ∉ G₀.image (tok T hg₁)) :
    T.Conn l (gOf T z) ∧ ∀ g' ∈ G₀, ¬ T.Conn (gOf T z) g' := by
  have hzX : z ≠ tok T hg₁ g₁ := fun e => hzQ (Finset.mem_image.2 ⟨g₁, hg₁G, e.symm⟩)
  obtain ⟨hc, -⟩ := tok_live hpt hg₁ hz hzX
  refine ⟨hc, fun g' hg' hc' => hzQ (Finset.mem_image.2 ⟨g', hg', ?_⟩)⟩
  exact tok_eq hpt hg₁ (T.conn_symm hc')

/-- **STRIPS-1-1 with a bounded number of non-cyclic goal components.** -/
theorem private_manyChoice_plan {T : Task n} (hpt : T.PrivateTrack) {succ : Lit n → Lit n}
    {g₁ : Lit n} (hg₁ : g₁ ∈ T.goal) {G₀ : Finset (Lit n)} (hg₁G : g₁ ∈ G₀)
    (hgc1 : ∀ a ∈ T.acts, (∃ g ∈ T.goal, T.Conn a.pre g ∧ ∀ g' ∈ G₀, ¬ T.Conn g g') →
      a.eff = succ a.pre)
    (hgc2 : ∀ g ∈ T.goal, (∀ g' ∈ G₀, ¬ T.Conn g g') → ∀ l l', T.Conn g l → T.Conn g l' →
      l ≠ l' → ∀ j, 0 < j → succ^[j] l' = l' → ∃ i, 0 < i ∧ i < j ∧ succ^[i] l' = l)
    {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧
      π'.length ≤ MX.mlB (Fintype.card (Lit n)) T.goal.card (G₀.image (tok T hg₁)).card := by
  classical
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  refine ⟨_, plan_of_tgSolution h.1, ?_⟩
  simp only [List.length_map]
  have hsh := (mx_isShortestFrom hpt hg₁ h).isShortest
  set Q := G₀.image (tok T hg₁) with hQ
  have hown : ∀ t ≤ ss.length, ∀ z, (mxInst T hg₁).owner (mxConf T (conf P₀ ss t) z) = z := by
    intro t ht z
    show tok T hg₁ ((eL n).symm (eL n _)) = z
    rw [Equiv.symm_apply_apply]
    exact tok_eq hpt hg₁ (T.conn_symm (conf_litIn hpt h.1 ht z).2)
  have hval : MX.Valid (mxInst T hg₁) (mxConf T (conf P₀ ss 0)) := by
    have hcons : Consistent P₀ := consistent_of_subset_lits h.1.1
    intro i j hij htw
    simp only [mxConf, mxInst, conf_zero, Equiv.symm_apply_apply, Option.some.injEq] at htw
    have he := (eL n).injective htw
    obtain ⟨hi, _⟩ := conf_litIn hpt h.1 (Nat.zero_le _) i
    obtain ⟨hj, _⟩ := conf_litIn hpt h.1 (Nat.zero_le _) j
    simp only [conf_zero] at hi hj
    have hvar := hcons _ hi _ hj (by rw [← he]; rfl)
    rw [← he] at hvar
    exact Lit.neg_ne _ hvar.symm
  set nxt : Fin T.goal.card → Fin (Fintype.card (Lit n)) → Fin (Fintype.card (Lit n)) :=
    fun _ s => eL n (succ ((eL n).symm s)) with hnxt
  have hbound := MX.manyLive_bound (mxInst_symm hg₁) Q
    (St := fun z => {s | (mxInst T hg₁).owner s = z}) (nxt := nxt)
    (fun z hzQ s s' hs hed => by
      obtain ⟨hc, hnc⟩ := tok_liveQ hpt hg₁ hg₁G hs hzQ
      obtain ⟨⟨a, hact, hpre, heff⟩, _⟩ := hed
      have hss : a.eff = succ a.pre :=
        hgc1 a hact ⟨gOf T z, gOf_mem z, by rw [hpre]; exact hc, hnc⟩
      refine ⟨hs, ?_, ?_⟩
      · show tok T hg₁ ((eL n).symm s') = z
        have hc' := T.conn_act hact
        rw [hpre, heff] at hc'
        exact tok_eq hpt hg₁ (T.conn_trans (T.conn_symm hc') hc)
      · rw [heff, hpre] at hss
        show s' = eL n (succ ((eL n).symm s))
        rw [← hss, Equiv.apply_symm_apply])
    (fun z hzQ s hs s' hs' hne => by
      obtain ⟨hc, hnc⟩ := tok_liveQ hpt hg₁ hg₁G hs hzQ
      obtain ⟨hc', _⟩ := tok_liveQ hpt hg₁ hg₁G hs' hzQ
      intro j hj hret
      have hne' : (eL n).symm s ≠ (eL n).symm s' := fun e => hne ((eL n).symm.injective e)
      have hret' : succ^[j] ((eL n).symm s') = (eL n).symm s' := by
        have := iterate_conj succ j ((eL n).symm s')
        rw [Equiv.apply_symm_apply] at this
        rw [this] at hret
        have := congrArg (eL n).symm hret
        simpa using this
      obtain ⟨i, hi0, hij, hi⟩ := hgc2 (gOf T z) (gOf_mem z) hnc _ _ (T.conn_symm hc)
        (T.conn_symm hc') hne' j hj hret'
      refine ⟨i, hi0, hij, ?_⟩
      have := iterate_conj succ i ((eL n).symm s')
      rw [Equiv.apply_symm_apply] at this
      rw [this, hi, Equiv.apply_symm_apply])
    hsh (hown 0 (Nat.zero_le _)) hval (fun t ht z _ => hown t ht z)
  rwa [nMoves_mxStep] at hbound

end STRIPS.OneOne
