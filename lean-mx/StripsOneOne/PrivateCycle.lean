import StripsOneOne.PrivateTrack
import StripsOneOne.MXCycleSt

/-!
# Theorem E for STRIPS-1-1: private tracks on cycles (HANDOFF.md §19)

A private-track task whose goal components are directed cycles has short plans.  `GoalCycles T succ`
says that every action starting in a goal component goes to `succ` of its precondition, and that
every literal of a goal component lies on every return of `succ` to any other literal of the
component (the component is one simple directed cycle).

**`private_cycle_plan`**: such a task, if solvable, has a plan of length at most
`2n · (2|G| − 1)`.  This is Theorem E (`MX.theoremE_live'`) transported through Theorem C′
(`mx_isShortestFrom`); the literals of goal-free components are dead states of the encoding.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- The goal components are simple directed cycles with successor function `succ`. -/
def GoalCycles (T : Task n) (succ : Lit n → Lit n) : Prop :=
  (∀ a ∈ T.acts, (∃ g ∈ T.goal, T.Conn a.pre g) → a.eff = succ a.pre) ∧
  (∀ g ∈ T.goal, ∀ l l', T.Conn g l → T.Conn g l' → l ≠ l' →
    ∀ j, 0 < j → succ^[j] l' = l' → ∃ i, 0 < i ∧ i < j ∧ succ^[i] l' = l)

lemma iterate_conj (succ : Lit n → Lit n) :
    ∀ j (l : Lit n), (fun s => eL n (succ ((eL n).symm s)))^[j] (eL n l) = eL n (succ^[j] l)
  | 0, l => rfl
  | j + 1, l => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Equiv.symm_apply_apply,
      iterate_conj succ j]

/-- **Theorem E for STRIPS-1-1.** -/
theorem private_cycle_plan {T : Task n} (hpt : T.PrivateTrack) {succ : Lit n → Lit n}
    (hgc : GoalCycles T succ) {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ Fintype.card (Lit n) * (2 * T.goal.card - 1) := by
  classical
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  refine ⟨_, plan_of_tgSolution h.1, ?_⟩
  simp only [List.length_map]
  by_cases hG : T.goal.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    have hsh := (mx_isShortestFrom hpt hg₀ h).isShortest
    have ht := MX.isShortest_trunc hsh
    set L := ss.length
    have hle : ∀ t, min t L ≤ ss.length := fun t => min_le_right _ _
    have hcons : ∀ t, Consistent (conf P₀ ss (min t L)) :=
      fun t => consistent_conf h.1.2 (consistent_of_subset_lits h.1.1) _ (hle t)
    have hown : ∀ t z, (mxInst T hg₀).owner (mxConf T (conf P₀ ss (min t L)) z) = z := by
      intro t z
      show tok T hg₀ ((eL n).symm (eL n _)) = z
      rw [Equiv.symm_apply_apply]
      exact tok_eq hpt hg₀ (T.conn_symm (conf_litIn hpt h.1 (hle t) z).2)
    have hval : ∀ t z z', z ≠ z' → (mxInst T hg₀).twin (mxConf T (conf P₀ ss (min t L)) z) ≠
        some (mxConf T (conf P₀ ss (min t L)) z') := by
      intro t i j hij htw
      simp only [mxConf, mxInst, Equiv.symm_apply_apply, Option.some.injEq] at htw
      have he := (eL n).injective htw
      obtain ⟨hi, _⟩ := conf_litIn hpt h.1 (hle t) i
      obtain ⟨hj, _⟩ := conf_litIn hpt h.1 (hle t) j
      have hvar := hcons t _ hi _ hj (by rw [← he]; rfl)
      rw [← he] at hvar
      exact Lit.neg_ne _ hvar.symm
    set St : Fin T.goal.card → Set (Fin (Fintype.card (Lit n))) :=
      fun z => {s | T.Conn (gOf T z) ((eL n).symm s)} with hStdef
    set nxt : Fin T.goal.card → Fin (Fintype.card (Lit n)) → Fin (Fintype.card (Lit n)) :=
      fun _ s => eL n (succ ((eL n).symm s)) with hnxt
    have hbound := MX.theoremE_live' (mxInst_symm hg₀) ht hown hval nxt St
      (fun z t => by
        show T.Conn (gOf T z) ((eL n).symm (eL n _))
        rw [Equiv.symm_apply_apply]
        exact (conf_litIn hpt h.1 (hle t) z).2)
      (fun z s hs => tok_eq hpt hg₀ (T.conn_symm hs))
      (fun z s s' _ hed => by
        obtain ⟨⟨a, hact, hpre, heff⟩, hgc'⟩ := hed
        have := hgc.1 a hact (by rw [hpre]; exact hgc')
        rw [heff, hpre] at this
        show s' = eL n (succ ((eL n).symm s))
        rw [← this, Equiv.apply_symm_apply])
      (fun z s hs s' hs' hne => by
        intro j hj hret
        have hne' : (eL n).symm s ≠ (eL n).symm s' := fun e => hne ((eL n).symm.injective e)
        have hret' : succ^[j] ((eL n).symm s') = (eL n).symm s' := by
          have := iterate_conj succ j ((eL n).symm s')
          rw [Equiv.apply_symm_apply] at this
          rw [this] at hret
          have := congrArg (eL n).symm hret
          simpa using this
        obtain ⟨i, hi0, hij, hi⟩ := hgc.2 (gOf T z) (gOf_mem z) _ _ hs hs' hne' j hj hret'
        refine ⟨i, hi0, hij, ?_⟩
        have := iterate_conj succ i ((eL n).symm s')
        rw [Equiv.apply_symm_apply] at this
        rw [this, hi, Equiv.apply_symm_apply])
    rwa [nMoves_mxStep] at hbound
  · -- an empty goal admits only the empty solution
    rw [Finset.not_nonempty_iff_eq_empty] at hG
    cases hss : ss with
    | nil => simp
    | cons st rest =>
      exfalso
      have h0 : 0 < ss.length := by rw [hss]; simp
      obtain ⟨_, hval⟩ := valid_conf h.1.2 0 h0
      have hc := ccount_conf hpt h.1 (Nat.zero_le ss.length) (ss[0].act.pre)
      rw [hG] at hc
      unfold ccount at hc
      simp only [Finset.filter_empty, Finset.card_empty, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hc
      exact hc hval.1 (T.conn_refl _)

end STRIPS.OneOne
