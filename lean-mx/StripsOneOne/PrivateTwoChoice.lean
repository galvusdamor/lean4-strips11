import StripsOneOne.PrivateOneChoice
import StripsOneOne.MXTwoDoublyCyclic

/-!
# STRIPS-1-1 with two non-cyclic goal components (HANDOFF.md §47)

A private-track task in which every goal component except those of two goal literals `g₁`, `g₂`
is a simple directed cycle has short plans, whatever the components of `g₁` and `g₂` look like.

**`private_twoChoice_plan`**: if such a task is solvable, it has a plan of length at most
`MX.tncP m k` with `m = 2n` literals and `k = |G|` goal literals, where
`tncP m k = ((9 m⁴ (2m + 1)² (2m + 2)² + 1)(dcB k m + 1) + 1)(dcB k m + 1)` and
`dcB k m = (k (2m + 1) + 1)(m (m + 1)(m (2(k − 1) + 3) + 1) + 1)`.
* If `g₁ ≠ g₂`, this is `MX.twoLive_bound` transported through Theorem C′ (`mx_isShortestFrom`):
  the tokens of `g₁` and `g₂` are the two choice tokens `X ≠ Y`, every other token is live on its
  own states (the literals of its cycle), and its arcs stay there and follow `succ`.  In `mxInst`
  the twin of a literal is its negation, and the token of `g₁` also owns the dead literals of
  goal-free components, so a token may own a literal and its negation; `twoLive_bound` does not
  exclude this.
* If `g₁ = g₂`, this is `private_oneChoice_plan`, whose bound is at most `dcB k m ≤ tncP m k`.

This extends `private_oneChoice_plan` from one to two non-cyclic goal components.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A literal whose token is neither the token of `g₁` nor that of `g₂` lies in a goal component
without `g₁` and `g₂`. -/
lemma tok_live₂ {T : Task n} (hpt : T.PrivateTrack) {g₁ g₂ : Lit n} (hg₁ : g₁ ∈ T.goal)
    {l : Lit n} {z : Fin T.goal.card} (hz : tok T hg₁ l = z) (hzX : z ≠ tok T hg₁ g₁)
    (hzY : z ≠ tok T hg₁ g₂) :
    T.Conn l (gOf T z) ∧ ¬ T.Conn (gOf T z) g₁ ∧ ¬ T.Conn (gOf T z) g₂ := by
  obtain ⟨hc, hnc⟩ := tok_live hpt hg₁ hz hzX
  exact ⟨hc, hnc, fun hc₂ => hzY (tok_eq hpt hg₁ (T.conn_symm hc₂)).symm⟩

/-- Different goal literals have different tokens. -/
lemma tok_goal_ne {T : Task n} (hpt : T.PrivateTrack) {g₁ g₂ : Lit n} (hg₁ : g₁ ∈ T.goal)
    (hg₂ : g₂ ∈ T.goal) (hg : g₁ ≠ g₂) : tok T hg₁ g₁ ≠ tok T hg₁ g₂ := by
  intro e
  have e' := congrArg Subtype.val (T.goal.equivFin.injective e)
  simp only at e'
  rw [goalOf_eq hpt hg₁ (T.conn_refl g₁), goalOf_eq hpt hg₂ (T.conn_refl g₂)] at e'
  exact hg e'

/-- **STRIPS-1-1 with two non-cyclic goal components.** -/
theorem private_twoChoice_plan {T : Task n} (hpt : T.PrivateTrack) {succ : Lit n → Lit n}
    {g₁ g₂ : Lit n} (hg₁ : g₁ ∈ T.goal) (hg₂ : g₂ ∈ T.goal)
    (hgc1 : ∀ a ∈ T.acts, (∃ g ∈ T.goal, T.Conn a.pre g ∧ ¬ T.Conn g g₁ ∧ ¬ T.Conn g g₂) →
      a.eff = succ a.pre)
    (hgc2 : ∀ g ∈ T.goal, ¬ T.Conn g g₁ → ¬ T.Conn g g₂ → ∀ l l', T.Conn g l → T.Conn g l' →
      l ≠ l' → ∀ j, 0 < j → succ^[j] l' = l' → ∃ i, 0 < i ∧ i < j ∧ succ^[i] l' = l)
    {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ MX.tncP (Fintype.card (Lit n)) T.goal.card := by
  classical
  by_cases hg : g₁ = g₂
  · -- one non-cyclic goal component
    subst hg
    obtain ⟨π', hπ', hlen⟩ := private_oneChoice_plan hpt hg₁
      (fun a ha ⟨g, hg, hc, hn⟩ => hgc1 a ha ⟨g, hg, hc, hn, hn⟩)
      (fun g hg hn => hgc2 g hg hn hn) hπ
    refine ⟨π', hπ', le_trans hlen (le_trans ?_ MX.dcB_le_tncP)⟩
    unfold MX.dcB
    exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  -- two non-cyclic goal components
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  refine ⟨_, plan_of_tgSolution h.1, ?_⟩
  simp only [List.length_map]
  have hsh := (mx_isShortestFrom hpt hg₁ h).isShortest
  have hXY := tok_goal_ne hpt hg₁ hg₂ hg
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
  have hbound := MX.twoLive_bound (mxInst_symm hg₁) hXY
    (St := fun z => {s | (mxInst T hg₁).owner s = z}) (nxt := nxt)
    (fun z hzX hzY s s' hs hed => by
      obtain ⟨hc, hnc₁, hnc₂⟩ := tok_live₂ hpt hg₁ hs hzX hzY
      obtain ⟨⟨a, hact, hpre, heff⟩, _⟩ := hed
      have hss : a.eff = succ a.pre :=
        hgc1 a hact ⟨gOf T z, gOf_mem z, by rw [hpre]; exact hc, hnc₁, hnc₂⟩
      refine ⟨hs, ?_, ?_⟩
      · show tok T hg₁ ((eL n).symm s') = z
        have hc' := T.conn_act hact
        rw [hpre, heff] at hc'
        exact tok_eq hpt hg₁ (T.conn_trans (T.conn_symm hc') hc)
      · rw [heff, hpre] at hss
        show s' = eL n (succ ((eL n).symm s))
        rw [← hss, Equiv.apply_symm_apply])
    (fun z hzX hzY s hs s' hs' hne => by
      obtain ⟨hc, hnc₁, hnc₂⟩ := tok_live₂ hpt hg₁ hs hzX hzY
      obtain ⟨hc', _⟩ := tok_live₂ hpt hg₁ hs' hzX hzY
      intro j hj hret
      have hne' : (eL n).symm s ≠ (eL n).symm s' := fun e => hne ((eL n).symm.injective e)
      have hret' : succ^[j] ((eL n).symm s') = (eL n).symm s' := by
        have := iterate_conj succ j ((eL n).symm s')
        rw [Equiv.apply_symm_apply] at this
        rw [this] at hret
        have := congrArg (eL n).symm hret
        simpa using this
      obtain ⟨i, hi0, hij, hi⟩ := hgc2 (gOf T z) (gOf_mem z) hnc₁ hnc₂ _ _ (T.conn_symm hc)
        (T.conn_symm hc') hne' j hj hret'
      refine ⟨i, hi0, hij, ?_⟩
      have := iterate_conj succ i ((eL n).symm s')
      rw [Equiv.apply_symm_apply] at this
      rw [this, hi, Equiv.apply_symm_apply])
    hsh (hown 0 (Nat.zero_le _)) hval (fun t ht z _ _ => hown t ht z)
  rwa [nMoves_mxStep] at hbound

end STRIPS.OneOne
