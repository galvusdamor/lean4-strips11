import StripsOneOne.PrivateCycle
import StripsOneOne.MXComponent

/-!
# STRIPS-1-1 with one non-cyclic goal component (HANDOFF.md §45)

A private-track task in which every goal component except the one of a goal literal `g₁` is a
simple directed cycle has short plans, whatever the component of `g₁` looks like.

**`private_oneChoice_plan`**: if such a task is solvable, it has a plan of length at most
`m·(m + 1)·(m(2|G| + 1) + 1)` with `m = 2n`.  This is `MX.oneChoice_bound` transported through
Theorem C′ (`mx_isShortestFrom`).
* The token of `g₁`'s component is the one non-cycle token.
* Its digraph is arbitrary, and it also owns the dead literals of goal-free components (the encoding
  sends them to `g₁`).
* Every other token owns exactly the literals of its own cycle.

This extends `private_cycle_plan` (Theorem E).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A literal whose token is not the token of `g₁` lies in a goal component without `g₁`. -/
lemma tok_live {T : Task n} (hpt : T.PrivateTrack) {g₁ : Lit n} (hg₁ : g₁ ∈ T.goal) {l : Lit n}
    {z : Fin T.goal.card} (hz : tok T hg₁ l = z) (hzW : z ≠ tok T hg₁ g₁) :
    T.Conn l (gOf T z) ∧ ¬ T.Conn (gOf T z) g₁ := by
  classical
  have hW : tok T hg₁ g₁ = T.goal.equivFin ⟨g₁, hg₁⟩ := by
    unfold tok
    congr 1
    exact Subtype.ext (goalOf_eq hpt hg₁ (T.conn_refl g₁))
  by_cases h : ∃ g ∈ T.goal, T.Conn l g
  · obtain ⟨hgm, hc⟩ := goalOf_spec (g₀ := g₁) h
    have hgz : gOf T z = goalOf T g₁ l := by
      rw [← hz]; unfold tok gOf; rw [Equiv.symm_apply_apply]
    refine ⟨hgz ▸ hc, fun hc' => hzW ?_⟩
    rw [← hz, hW]
    unfold tok
    congr 1
    exact Subtype.ext (hpt _ hgm _ hg₁ (hgz ▸ hc'))
  · exfalso
    apply hzW
    rw [← hz, hW]
    unfold tok
    congr 1
    apply Subtype.ext
    show goalOf T g₁ l = g₁
    unfold goalOf
    rw [dite_eq_right h]

/-- **STRIPS-1-1 with one non-cyclic goal component.** -/
theorem private_oneChoice_plan {T : Task n} (hpt : T.PrivateTrack) {succ : Lit n → Lit n}
    {g₁ : Lit n} (hg₁ : g₁ ∈ T.goal)
    (hgc1 : ∀ a ∈ T.acts, (∃ g ∈ T.goal, T.Conn a.pre g ∧ ¬ T.Conn g g₁) → a.eff = succ a.pre)
    (hgc2 : ∀ g ∈ T.goal, ¬ T.Conn g g₁ → ∀ l l', T.Conn g l → T.Conn g l' → l ≠ l' →
      ∀ j, 0 < j → succ^[j] l' = l' → ∃ i, 0 < i ∧ i < j ∧ succ^[i] l' = l)
    {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ Fintype.card (Lit n) * ((Fintype.card (Lit n) + 1) *
      (Fintype.card (Lit n) * (2 * (T.goal.card - 1) + 3) + 1)) := by
  classical
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  refine ⟨_, plan_of_tgSolution h.1, ?_⟩
  simp only [List.length_map]
  have hsh := (mx_isShortestFrom hpt hg₁ h).isShortest
  have ht := MX.isShortest_trunc hsh
  set L := ss.length
  have hle : ∀ t, min t L ≤ ss.length := fun t => min_le_right _ _
  have hcons : ∀ t, Consistent (conf P₀ ss (min t L)) :=
    fun t => consistent_conf h.1.2 (consistent_of_subset_lits h.1.1) _ (hle t)
  have hown : ∀ t z, (mxInst T hg₁).owner (mxConf T (conf P₀ ss (min t L)) z) = z := by
    intro t z
    show tok T hg₁ ((eL n).symm (eL n _)) = z
    rw [Equiv.symm_apply_apply]
    exact tok_eq hpt hg₁ (T.conn_symm (conf_litIn hpt h.1 (hle t) z).2)
  have hval : ∀ t z z', z ≠ z' → (mxInst T hg₁).twin (mxConf T (conf P₀ ss (min t L)) z) ≠
      some (mxConf T (conf P₀ ss (min t L)) z') := by
    intro t i j hij htw
    simp only [mxConf, mxInst, Equiv.symm_apply_apply, Option.some.injEq] at htw
    have he := (eL n).injective htw
    obtain ⟨hi, _⟩ := conf_litIn hpt h.1 (hle t) i
    obtain ⟨hj, _⟩ := conf_litIn hpt h.1 (hle t) j
    have hvar := hcons t _ hi _ hj (by rw [← he]; rfl)
    rw [← he] at hvar
    exact Lit.neg_ne _ hvar.symm
  set nxt : Fin T.goal.card → Fin (Fintype.card (Lit n)) → Fin (Fintype.card (Lit n)) :=
    fun _ s => eL n (succ ((eL n).symm s)) with hnxt
  have hbound := MX.oneChoice_bound (mxInst_symm hg₁) (W := tok T hg₁ g₁) (nxt := nxt)
    (fun z hzW => by
      refine ⟨fun s s' hs hed => ?_, fun s s' hs hs' hne => ?_⟩
      · obtain ⟨hc, hnc⟩ := tok_live hpt hg₁ hs hzW
        obtain ⟨⟨a, hact, hpre, heff⟩, _⟩ := hed
        have := hgc1 a hact ⟨gOf T z, gOf_mem z, by rw [hpre]; exact T.conn_trans hc (T.conn_refl _), hnc⟩
        rw [heff, hpre] at this
        show s' = eL n (succ ((eL n).symm s))
        rw [← this, Equiv.apply_symm_apply]
      · obtain ⟨hc, hnc⟩ := tok_live hpt hg₁ hs hzW
        obtain ⟨hc', _⟩ := tok_live hpt hg₁ hs' hzW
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
    ht hown hval
  rwa [nMoves_mxStep] at hbound

end STRIPS.OneOne
