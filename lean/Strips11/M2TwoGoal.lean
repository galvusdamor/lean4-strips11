/-
  DIRECTION 6 (swarm smw9u7ohw, member m2) — the `|G| = 2` constant, improved from 4 to 2.

  `Bounds.minLen_le_pow_goal_card : minLen T ≤ (2n+1)^|G|` has stood since addendum 49.  At
  `|G| = 2` that is `4n² + 4n + 1`, so the record's two-goal constant was bracketed by `1/2`
  (the exactly solved family `TwoGoalAll.T n`, `minLen = n(n+1)/2`) and `4`.  This file moves the
  upper end to `2`:

      M2TwoGoal.minLen_le_two_goal :  minLen T ≤ 2n² + 2n + 1        (|G| ≤ 2, solvable)

  and it does so for every goal size at once, in the sharp counting form

      M2TwoGoal.minLen_le_card_cfg :  minLen T ≤ #{P : Cfg (Fin n) // tcount P ≤ |G|}

  which at `|G| = c` costs `Σ_{k ≤ c} (2n choose k)` against the record's `(2n+1)^c`.

  THE MECHANISM, and why the record's count was lossy.  `Bounds.minLen_le_pow_goal_card` counts the
  token-game configurations with `tcount ≤ |G|` through the code
  `enc : (Fin c → Option (Fin n × Bool))`, which permits the SAME variable to occupy two slots and
  an empty slot to sit in the middle: `(2n+1)^c`.  The configuration type is
  `Cfg (Fin n) = Fin n → Option Bool`, so a configuration is a *partial assignment*: at most `c`
  occupied variables, each with one value.  Its set of true literals (`trueLits`) is a `≤ c`-element
  subset of the `2n` literals, and it determines the configuration.  Counting all `≤ c`-element
  subsets of the `2n` literals — the "no two literals on one variable" restriction only throws sets
  away — gives `Σ_{k ≤ c} (2n choose k)`, and at `c = 2` this is `1 + 2n + n(2n−1) = 2n² + n + 1`.

  WHAT THIS IS NOT.  It is not the sharp constant.  The evidence in the tree is that the two-goal
  class maximum is triangular: `TwoGoalAll.T n` has `minLen = n(n+1)/2` exactly, and `Cert6Two`,
  `TwoGoal8b`, `TwoGoal9`, `TwoGoal10` attain `tri n` at `n = 6, 8, 9, 10` with exactly two goals.
  So the truth is conjecturally `1/2` and this file proves `2`.  Counting cannot be pushed below
  `2` by this route: the token chain can in principle run through every `≤ 2`-token configuration,
  so any further gain has to come from the dynamics, not the count.
  Everything is inside `namespace Strips11`, no `sorry`, and the axiom audit is in-file.
-/
import Strips11.Bounds

namespace Strips11

open Classical
open Strips11.Witness

variable {n : ℕ}

namespace M2TwoGoal

/-! ### 1  The true-literal set of a configuration -/

/-- The set of literals true in a configuration: one literal per occupied variable. -/
noncomputable def trueLits (P : Cfg (Fin n)) : Finset (Lit (Fin n)) :=
  (Bounds.supp P).image (fun v => (⟨v, (P v).getD false⟩ : Lit (Fin n)))

/-- Membership in `trueLits`, read back as a value of the configuration. -/
theorem mem_trueLits (P : Cfg (Fin n)) (v : Fin n) (b : Bool) :
    (⟨v, b⟩ : Lit (Fin n)) ∈ trueLits P ↔ P v = some b := by
  simp only [trueLits, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, h⟩
    have hu1 : P u ≠ none := Bounds.mem_supp.mp hu
    simp only [Lit.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    have hu2 : P v ≠ none := by rw [← h1]; exact hu1
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hu2
    rw [← h2, hc]
    rfl
  · intro h
    refine ⟨v, Bounds.mem_supp.mpr (by rw [h]; simp), ?_⟩
    rw [h]
    rfl

/-- A configuration has exactly as many true literals as tokens. -/
theorem trueLits_card (P : Cfg (Fin n)) : (trueLits P).card = Bounds.tcount P := by
  rw [trueLits, Bounds.tcount]
  refine Finset.card_image_of_injective _ ?_
  intro a b hab
  exact congrArg Lit.var hab

/-- **The true-literal set determines the configuration.** -/
theorem trueLits_injective (c : ℕ) :
    Function.Injective
      (fun P : {P : Cfg (Fin n) // Bounds.tcount P ≤ c} =>
        (⟨trueLits P.1, by rw [trueLits_card]; exact P.2⟩ :
          {S : Finset (Lit (Fin n)) // S.card ≤ c})) := by
  intro P Q hPQ
  have h : trueLits P.1 = trueLits Q.1 := congrArg Subtype.val hPQ
  refine Subtype.ext (funext fun v => ?_)
  have hmem : ∀ b : Bool, (P.1 v = some b) ↔ (Q.1 v = some b) := by
    intro b
    rw [← mem_trueLits P.1 v b, ← mem_trueLits Q.1 v b, h]
  cases hp : P.1 v with
  | none =>
    cases hq : Q.1 v with
    | none => rfl
    | some b =>
        have h2 : P.1 v = some b := (hmem b).mpr hq
        rw [hp] at h2
        exact absurd h2 (by simp)
  | some b => exact ((hmem b).mp hp).symm

/-- **Configurations with at most `c` tokens inject into `≤ c`-element sets of literals.** -/
theorem card_cfg_le_finset (c : ℕ) :
    Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ c}
      ≤ Fintype.card {S : Finset (Lit (Fin n)) // S.card ≤ c} :=
  Fintype.card_le_of_injective _ (trueLits_injective c)

/-! ### 2  Counting the `≤ 2`-element subsets of a finite type -/

/-- The `≤ 2`-element subsets of `α` are the disjoint union of the `0`-, `1`- and `2`-element
ones, so there are `1 + |α| + (|α| choose 2)` of them. -/
theorem card_finset_le_two (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {S : Finset α // S.card ≤ 2}
      = 1 + Fintype.card α + (Fintype.card α).choose 2 := by
  classical
  have hd01 : Disjoint (Finset.univ.powersetCard (0 : ℕ) : Finset (Finset α))
      (Finset.univ.powersetCard 1) := by
    rw [Finset.disjoint_left]
    intro S hS hT
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS hT
    omega
  have hd012 : Disjoint ((Finset.univ.powersetCard (0 : ℕ) : Finset (Finset α)) ∪
      (Finset.univ.powersetCard 1)) (Finset.univ.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro S hS hT
    rcases Finset.mem_union.mp hS with hS | hS <;>
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS hT <;> omega
  have hmain : Fintype.card {S : Finset α // S.card ≤ 2}
      = ((Finset.univ.powersetCard (0 : ℕ) : Finset (Finset α)) ∪
          (Finset.univ.powersetCard 1) ∪ Finset.univ.powersetCard 2).card := by
    rw [← Finset.card_univ (α := {S : Finset α // S.card ≤ 2})]
    refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      omega
    · intro S _ S' _ h
      exact Subtype.ext h
    · intro T hT
      simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      rcases hT with (hT | hT) | hT
      · exact ⟨⟨T, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨T, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨T, by omega⟩, Finset.mem_univ _, rfl⟩
  rw [hmain, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Nat.choose_zero_right, Nat.choose_one_right]

/-! ### 3  The two-goal count is `2n² + 2n + 1` (and `2n² + n + 1` exactly) -/

theorem card_lit : Fintype.card (Lit (Fin n)) = 2 * n := by
  rw [Fintype.card_congr
    ⟨fun l => (l.var, l.val), fun p => ⟨p.1, p.2⟩,
      fun x => by cases x with | mk a b => rfl,
      fun x => by cases x with | mk a b => rfl⟩]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- **Few tokens, far fewer configurations than `(2n+1)^c` at `c = 2`.** -/
theorem card_cfg_le_two (n : ℕ) :
    Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ 2} ≤ 2 * n * n + 2 * n + 1 := by
  have hchoose : (2 * n).choose 2 ≤ 2 * n * n := by
    have h3 : (2 * n) * (2 * n - 1) ≤ 2 * (2 * n * n) := by
      have h4 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
      calc (2 * n) * (2 * n - 1) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_left _ h4
        _ = 2 * (2 * n * n) := by ring
    calc (2 * n).choose 2 = (2 * n) * (2 * n - 1) / 2 := Nat.choose_two_right _
      _ ≤ 2 * (2 * n * n) / 2 := Nat.div_le_div_right h3
      _ = 2 * n * n := Nat.mul_div_right _ (by norm_num : 0 < 2)
  calc Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ 2}
      ≤ Fintype.card {S : Finset (Lit (Fin n)) // S.card ≤ 2} := card_cfg_le_finset 2
    _ = 1 + Fintype.card (Lit (Fin n)) + (Fintype.card (Lit (Fin n))).choose 2 :=
        card_finset_le_two _
    _ = 1 + 2 * n + (2 * n).choose 2 := by rw [card_lit]
    _ ≤ 2 * n * n + 2 * n + 1 := by omega

/-! ### 4  The plan-length bound, re-derived with the true count -/

/-- A filtered `univ` counts a subtype. -/
theorem card_filter_univ_le (p : Cfg (Fin n) → Prop) [DecidablePred p] :
    Fintype.card {P : Cfg (Fin n) // p P} = (Finset.univ.filter p).card := by
  classical
  rw [← Finset.card_univ (α := {P : Cfg (Fin n) // p P})]
  refine Finset.card_bij (fun P _ => P.1) ?_ ?_ ?_
  · intro P _
    simpa using P.2
  · intro P _ P' _ h
    exact Subtype.ext h
  · intro Q hQ
    exact ⟨⟨Q, by simpa using hQ⟩, Finset.mem_univ _, rfl⟩

/-- **The sharp counting form.**  A solvable task has a shortest plan no longer than the number of
token-game configurations with at most `|G|` tokens.  This is `Bounds.minLen_le_pow_goal_card`
before the code `enc` throws the count away. -/
theorem minLen_le_card_cfg (T : Task (Fin n)) (h : T.Solvable) :
    minLen T ≤ Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ T.goal.card} := by
  obtain ⟨π, hπ, hπlen⟩ := Witness.minLen_spec h
  obtain ⟨hv, hgoal⟩ := hπ
  obtain ⟨π', P₀, hag, hrun, hπ'len⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
  have hcons : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b' := Task.goal_consistent hgoal
  obtain ⟨l, hhead, hlast, hlenl, hchain⟩ := Bounds.exists_chain_of_run hrun
  obtain ⟨l', hchain', hnodup', hhead', hlast'⟩ := Bounds.exists_nodup_chain l hchain
  have hcnt' : ∀ x ∈ l', Bounds.tcount x ≤ T.goal.card := by
    intro x hx
    have h3 : l'.getLast? = some (goalCfg T) := by rw [hlast']; exact hlast
    have h1 : Bounds.tcount x ≤ Bounds.tcount (goalCfg T) :=
      Bounds.tcount_chain_le_last l' hchain' x hx (goalCfg T) h3
    rw [Bounds.tcount_goalCfg T hcons] at h1
    exact h1
  have hbound : l'.length
      ≤ Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ T.goal.card} := by
    rw [← List.toFinset_card_of_nodup hnodup',
      card_filter_univ_le (fun P : Cfg (Fin n) => Bounds.tcount P ≤ T.goal.card)]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcnt' x (List.mem_toFinset.mp hx)
  have hhead'' : l'.head? = some P₀ := by rw [hhead']; exact hhead
  obtain ⟨Q, π'', hrun', hlastQ, hlen''⟩ := Bounds.exists_run_of_chain T l' P₀ hhead'' hchain'
  have hQ : Q = goalCfg T := by
    rw [hlast'] at hlastQ
    rw [hlast] at hlastQ
    exact (Option.some.inj hlastQ).symm
  subst hQ
  have hlen''le : π''.length
      ≤ Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ T.goal.card} := by omega
  obtain ⟨σ, hσ, hσlen⟩ := (exists_plan_le_iff_exists_run_le T π''.length).2
    ⟨π'', P₀, goalCfg T, hag, hrun', isGoal_goalCfg T hcons, le_rfl⟩
  exact le_trans (Witness.minLen_le hσ) (le_trans hσlen hlen''le)

/-- **THE TWO-GOAL CONSTANT IS AT MOST `2`.**  A solvable task with at most two goal literals has
a plan of length at most `2n² + 2n + 1`, against `(2n+1)² = 4n² + 4n + 1` from the record. -/
theorem minLen_le_two_goal (T : Task (Fin n)) (h : T.Solvable) (hcard : T.goal.card ≤ 2) :
    minLen T ≤ 2 * n * n + 2 * n + 1 := by
  refine le_trans (minLen_le_card_cfg T h) ?_
  refine le_trans (Fintype.card_le_of_injective
    (fun P : {P : Cfg (Fin n) // Bounds.tcount P ≤ T.goal.card} =>
      (⟨P.1, le_trans P.2 hcard⟩ : {P : Cfg (Fin n) // Bounds.tcount P ≤ 2})) ?_)
    (card_cfg_le_two n)
  intro P Q hPQ
  exact Subtype.ext (congrArg (fun z => z.1) hPQ)

/-- The new bound really is below the record's `(2n+1)^|G|` at `|G| = 2`. -/
theorem two_goal_beats_record :
    2 * n * n + 2 * n + 1 ≤ (2 * n + 1) ^ 2 := by
  have hsq : (2 * n + 1) ^ 2 = 4 * n * n + 4 * n + 1 := by ring
  rw [hsq]
  nlinarith [Nat.zero_le n]

/-- And below the trivial state count `2ⁿ − 1` from `n = 8` on, where the record's two-goal bound
`(2n+1)²` is *above* it (`225 > 127` at `n = 7`). -/
theorem two_goal_beats_top : ∀ n : ℕ, 8 ≤ n → 2 * n * n + 2 * n + 1 < 2 ^ n - 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have h : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    rw [h]
    have h2 : 2 * (2 * k * k + 2 * k + 1) + 1 ≤ (2 ^ k - 1) + 2 ^ k := by omega
    nlinarith [h2, Nat.zero_le k]


/-! ### 5  Every goal size: `Σ_{k ≤ c} (2n choose k)` instead of `(2n+1)^c` -/

/-- **The exact number of `≤ c`-element subsets**: the `≤ c`-cardinality strata are a disjoint
union of the `powersetCard k`, so the count is `Σ_{k ≤ c} (|α| choose k)`. -/
theorem card_finset_le_card (α : Type*) [Fintype α] [DecidableEq α] (c : ℕ) :
    Fintype.card {S : Finset α // S.card ≤ c}
      = ∑ k ∈ Finset.range (c + 1), (Fintype.card α).choose k := by
  classical
  have hdisj : (↑(Finset.range (c + 1)) : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.univ.powersetCard k : Finset (Finset α))) := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.mpr (fun S hS hT => ?_)
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS hT
    exact hne (by omega)
  have hmain : Fintype.card {S : Finset α // S.card ≤ c}
      = ((Finset.range (c + 1)).biUnion
          (fun k => (Finset.univ.powersetCard k : Finset (Finset α)))).card := by
    rw [← Finset.card_univ (α := {S : Finset α // S.card ≤ c})]
    refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨S.1.card, by omega, rfl⟩
    · intro S _ S' _ h
      exact Subtype.ext h
    · intro T hT
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hT
      obtain ⟨k, hk, hcard⟩ := hT
      exact ⟨⟨T, by omega⟩, Finset.mem_univ _, rfl⟩
  rw [hmain, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun k _ => by rw [Finset.card_powersetCard, Finset.card_univ])

/-- **The token count at an arbitrary goal size.** -/
theorem card_cfg_le_choose (c : ℕ) :
    Fintype.card {P : Cfg (Fin n) // Bounds.tcount P ≤ c}
      ≤ ∑ k ∈ Finset.range (c + 1), (2 * n).choose k := by
  refine le_trans (card_cfg_le_finset c) ?_
  rw [card_finset_le_card, card_lit]

/-- **`(2n+1)^|G|` improved at EVERY goal size.**  A solvable task has a plan no longer than the
number of token-game configurations with at most `|G|` tokens, which is `Σ_{k ≤ |G|} (2n choose k)`
— asymptotically `2^|G| n^|G| / |G|!` instead of `Bounds`' `2^|G| n^|G|`. -/
theorem minLen_le_goal_card (T : Task (Fin n)) (h : T.Solvable) :
    minLen T ≤ ∑ k ∈ Finset.range (T.goal.card + 1), (2 * n).choose k := by
  refine le_trans (minLen_le_card_cfg T h) ?_
  exact card_cfg_le_choose (n := n) T.goal.card

end M2TwoGoal

/-! ### Axiom audit (inside the file, as the standing rule requires) -/

#print axioms M2TwoGoal.trueLits_card
#print axioms M2TwoGoal.trueLits_injective
#print axioms M2TwoGoal.card_cfg_le_finset
#print axioms M2TwoGoal.card_finset_le_two
#print axioms M2TwoGoal.card_lit
#print axioms M2TwoGoal.card_cfg_le_two
#print axioms M2TwoGoal.card_filter_univ_le
#print axioms M2TwoGoal.minLen_le_card_cfg
#print axioms M2TwoGoal.minLen_le_two_goal
#print axioms M2TwoGoal.card_finset_le_card
#print axioms M2TwoGoal.card_cfg_le_choose
#print axioms M2TwoGoal.minLen_le_goal_card
#print axioms M2TwoGoal.two_goal_beats_record
#print axioms M2TwoGoal.two_goal_beats_top

end Strips11
