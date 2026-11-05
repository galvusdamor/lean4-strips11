/-
Canonical forms of the residual: the plan-length question may be restricted, without loss of
generality, to either *extreme* goal-size regime.

`TotalGoalBound p` : every solvable task with a **total** goal (`|goal| = n`) has a plan of length
at most `p n`.  Every solvable task `T` has a total-goal sibling `padTask T t` with the same
`init`, the same actions, the same number of variables and **exactly the same minimum plan
length** (`exists_totalGoal_minLen_eq`): pad the goal with the literals of the state `t` in which
a shortest plan of `T` ends.  Consequences:

  PolyPlans ↔ ∃ p polynomial, TotalGoalBound p,            (`polyPlans_iff_totalGoalBound`)
  PolyPlans ↔ ∃ p polynomial, PartialGoalBound p,          (`polyPlans_iff_partialGoalBound`)

where `PartialGoalBound p` is the `|goal| ≤ n - 1` regime with an *arbitrary* polynomial; this
generalises the known chain `HoleBound C → PolyPlans`, which fixes `p = C n²`.

Every extremal family known at the time of writing (the engine, the twisted cycle) has `|goal| = n`,
so the total-goal regime is where the open question lives; and `HoleBound` shows that the opposite
extreme is equally hard.  The two extremes together cover every task.
-/
import Strips11.Sens
import Strips11.HoleBound
import Strips11.Peel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

open Classical

variable {n : ℕ}

/-! ### Padding the goal to a total goal -/

/-- The task with the same start and actions whose goal is the total goal at `t`. -/
def padTask (T : Task (Fin n)) (t : State (Fin n)) : Task (Fin n) :=
  Sens.goalSet T (Sens.fullGoal t)

theorem padTask_goal (T : Task (Fin n)) (t : State (Fin n)) :
    (padTask T t).goal = Sens.fullGoal t := rfl

/-- A padded goal is total: one literal per variable. -/
theorem card_padTask (T : Task (Fin n)) (t : State (Fin n)) : (padTask T t).goal.card = n := by
  rw [padTask_goal, Sens.fullGoal]
  have hinj : ∀ x ∈ (Finset.univ : Finset (Fin n)), ∀ y ∈ Finset.univ,
      (⟨x, t x⟩ : Lit (Fin n)) = (⟨y, t y⟩ : Lit (Fin n)) → x = y := by
    intro x _ y _ h
    simpa using congrArg Lit.var h
  rw [Finset.card_image_of_injOn hinj]
  simp

/-- A plan solves the padded task exactly when it is valid and ends at `t`. -/
theorem padTask_solves_iff (T : Task (Fin n)) (t : State (Fin n))
    (π : List (Action (Fin n))) :
    (padTask T t).Solves π ↔ T.Valid T.init π ∧ run T.init π = t := by
  constructor
  · rintro ⟨hv, hg⟩
    exact ⟨(Sens.valid_goalSet T (Sens.fullGoal t) T.init π).1 hv, Sens.sat_fullGoal.1 hg⟩
  · rintro ⟨hv, hx⟩
    exact ⟨(Sens.valid_goalSet T (Sens.fullGoal t) T.init π).2 hv, Sens.sat_fullGoal.2 hx⟩

/-- A solution of the padded task solves the original task, provided `t` satisfies its goal. -/
theorem solves_of_padTask {T : Task (Fin n)} {t : State (Fin n)}
    (ht : ∀ l ∈ T.goal, t.Sat l) {π : List (Action (Fin n))} (h : (padTask T t).Solves π) :
    T.Solves π := by
  obtain ⟨hv, hx⟩ := (padTask_solves_iff T t π).1 h
  refine ⟨hv, fun l hl => ?_⟩
  rw [hx]
  exact ht l hl

/-- **Every solvable task has a total-goal sibling of exactly the same shortest-plan length.** -/
theorem exists_totalGoal_minLen_eq (T : Task (Fin n)) (h : T.Solvable) :
    ∃ t : State (Fin n), (∀ l ∈ T.goal, t.Sat l) ∧ (padTask T t).goal.card = n ∧
      minLen (padTask T t) = minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec h
  obtain ⟨hv, hg⟩ := hπ
  refine ⟨run T.init π, hg, card_padTask T _, ?_⟩
  have hsol : (padTask T (run T.init π)).Solvable :=
    ⟨π, (padTask_solves_iff T _ π).2 ⟨hv, rfl⟩⟩
  have hle : minLen (padTask T (run T.init π)) ≤ minLen T := by
    rw [← hlen]
    exact minLen_le ((padTask_solves_iff T _ π).2 ⟨hv, rfl⟩)
  have hge : minLen T ≤ minLen (padTask T (run T.init π)) := by
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsol
    have h1 : minLen T ≤ σ.length := minLen_le (solves_of_padTask hg hσ)
    omega
  omega

/-! ### The two extreme regimes -/

/-- Every solvable task with a **total** goal has a plan of length at most `p n`. -/
def TotalGoalBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n → minLen T ≤ p n

/-- Every solvable task with a **partial** goal (`|goal| ≤ n - 1`) has a plan of length at most
`p n`.  `HoleBound C` is the special case `p = C n²`. -/
def PartialGoalBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n - 1 → minLen T ≤ p n

theorem partialGoalBound_of_holeBound {C : ℕ} (h : HoleBound C) :
    PartialGoalBound (fun m => C * m * m) :=
  fun n T hT hc => h n T hT hc

/-- **The total-goal regime suffices.** -/
theorem polyPlans_of_totalGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : TotalGoalBound p) :
    PolyPlans := by
  refine ⟨p, hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  obtain ⟨hv, hg⟩ := hπ
  have hsol : (padTask T (run T.init π)).Solvable :=
    ⟨π, (padTask_solves_iff T _ π).2 ⟨hv, rfl⟩⟩
  have hbound : minLen (padTask T (run T.init π)) ≤ p n :=
    h n _ hsol (card_padTask T _)
  obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsol
  exact ⟨σ, solves_of_padTask hg hσ, by omega⟩

/-- A solvable task has at most `n` goal literals. -/
theorem goal_card_le_of_solvable (T : Task (Fin n)) (h : T.Solvable) : T.goal.card ≤ n := by
  obtain ⟨π, hπ, -⟩ := minLen_spec h
  have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
    intro l hl l' hl' hh
    have e1 : (run T.init π) l.var = l.val := hπ.2 l hl
    have e2 : (run T.init π) l'.var = l'.val := hπ.2 l' hl'
    rw [← hh] at e2
    rw [e1] at e2
    cases l; cases l'; simp_all
  exact goal_card_le_of_consistent T hcons

theorem isPoly_succ {p : ℕ → ℕ} (hp : IsPoly p) : IsPoly (fun m => p m + 1) := by
  obtain ⟨C, k, hC⟩ := hp
  refine ⟨C + 1, k, fun m => ?_⟩
  have h1 : p m ≤ C * (m + 1) ^ k := hC m
  have h2 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  calc p m + 1 ≤ C * (m + 1) ^ k + (m + 1) ^ k := by omega
    _ = (C + 1) * (m + 1) ^ k := by ring

/-- **The partial-goal regime suffices, for an arbitrary polynomial.** -/
theorem polyPlans_of_partialGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : PartialGoalBound p) :
    PolyPlans := by
  refine ⟨fun m => p m + 1, isPoly_succ hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  rcases eq_zero_or_pos n with hn | hn
  · -- no variables: the goal is empty and the empty plan works
    have h1 : T.goal.card ≤ 0 := by
      have := goal_card_le_of_solvable T hT
      omega
    have hgoal : T.goal = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h1)
    refine ⟨[], ⟨trivial, fun l hl => ?_⟩, ?_⟩
    · rw [hgoal] at hl
      exact absurd hl (by simp)
    · simp
  · by_cases hcard : T.goal.card ≤ n - 1
    · have hb := h n T hT hcard
      exact ⟨π, hπ, by show π.length ≤ p n + 1; omega⟩
    · -- at a total goal one goal literal costs one step to delete
      have hcardn : T.goal.card = n := by
        have := goal_card_le_of_solvable T hT
        omega
      obtain ⟨l, hl, hstep⟩ := minLen_le_succ_of_total_goal hT hcardn hn
      have hsol' : (restrictTask T l).Solvable := by
        obtain ⟨σ, hσ, -⟩ := minLen_spec hT
        exact ⟨σ, restrict_solves hσ⟩
      have hcard' : (restrictTask T l).goal.card ≤ n - 1 := by
        show (T.goal.erase l).card ≤ n - 1
        rw [Finset.card_erase_of_mem hl]
        omega
      have hb := h n (restrictTask T l) hsol' hcard'
      exact ⟨π, hπ, by show π.length ≤ p n + 1; omega⟩

/-- **The small-solution hypothesis implies the total-goal bound.** -/
theorem totalGoalBound_of_polyPlans (h : PolyPlans) :
    ∃ p : ℕ → ℕ, IsPoly p ∧ TotalGoalBound p := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun n T hT _ => by
    obtain ⟨π, hπ, hlen⟩ := hb n T hT
    exact le_trans (minLen_le hπ) hlen⟩

/-- **The small-solution hypothesis implies the partial-goal bound** (a fortiori). -/
theorem partialGoalBound_of_polyPlans (h : PolyPlans) :
    ∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun n T hT _ => by
    obtain ⟨π, hπ, hlen⟩ := hb n T hT
    exact le_trans (minLen_le hπ) hlen⟩

/-- **The residual may be taken to be the total-goal regime.** -/
theorem polyPlans_iff_totalGoalBound :
    PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ TotalGoalBound p :=
  ⟨totalGoalBound_of_polyPlans, fun ⟨_, hp, h⟩ => polyPlans_of_totalGoalBound hp h⟩

/-- **The residual may be taken to be the partial-goal regime, with any polynomial.** -/
theorem polyPlans_iff_partialGoalBound :
    PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p :=
  ⟨partialGoalBound_of_polyPlans, fun ⟨_, hp, h⟩ => polyPlans_of_partialGoalBound hp h⟩

/-- **Either extreme regime settles the question.** -/
theorem inNP_of_totalGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : TotalGoalBound p) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_totalGoalBound hp h)

theorem inNP_of_partialGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : PartialGoalBound p) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_partialGoalBound hp h)

/-! ### The total-goal regime in the relocation (peel) formulation -/

theorem isPoly_add_id {q : ℕ → ℕ} (hq : IsPoly q) : IsPoly (fun m => q m + m) := by
  obtain ⟨C, k, hC⟩ := hq
  refine ⟨C + 1, k + 1, fun m => ?_⟩
  have h1 : q m ≤ C * (m + 1) ^ k := hC m
  have hpos : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : m ≤ (m + 1) ^ (k + 1) := by
    have hEq : (m + 1) ^ (k + 1) = (m + 1) ^ k * (m + 1) := by rw [pow_succ]
    rw [hEq]
    calc m ≤ m + 1 := Nat.le_succ m
      _ = 1 * (m + 1) := (Nat.one_mul _).symm
      _ ≤ (m + 1) ^ k * (m + 1) := Nat.mul_le_mul_right _ hpos
  have h6 : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h7 : C * (m + 1) ^ k ≤ C * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left C h6
  have hX : (C + 1) * (m + 1) ^ (k + 1) = C * (m + 1) ^ (k + 1) + (m + 1) ^ (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hX]
  exact Nat.add_le_add (le_trans h1 h7) h2

open Reverse in
/-- Some polynomial bounds the relocations of a peel from the goal configuration **of a task with
a total goal**. -/
def TotalGoalPeelRelocPoly : Prop :=
  ∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n →
    ∃ (π : List (Action (Fin n))) (P₀ : Cfg (Fin n)) (ρ : Reverse.Peel T (goalCfg T) π P₀),
      P₀.agrees T.init ∧ ρ.relocCount ≤ q n

/-- **A total-goal relocation bound gives small solutions.** -/
theorem polyPlans_of_totalGoalPeelRelocPoly (h : TotalGoalPeelRelocPoly) : PolyPlans := by
  obtain ⟨q, hq, hq'⟩ := h
  refine ⟨fun m => q m + m, isPoly_add_id hq, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  obtain ⟨hv, hg⟩ := hπ
  have hsol : (padTask T (run T.init π)).Solvable :=
    ⟨π, (padTask_solves_iff T _ π).2 ⟨hv, rfl⟩⟩
  obtain ⟨π', P₀, ρ, hag, hrel⟩ := hq' n _ hsol (card_padTask T _)
  -- consistency of the padded goal, from a solution
  have hc : ∀ l ∈ (padTask T (run T.init π)).goal, ∀ l' ∈ (padTask T (run T.init π)).goal,
      l.var = l'.var → l = l' := by
    obtain ⟨σ, hσ, -⟩ := minLen_spec hsol
    intro l hl l' hl' hh
    have e1 : (run (padTask T (run T.init π)).init σ) l.var = l.val := hσ.2 l hl
    have e2 : (run (padTask T (run T.init π)).init σ) l'.var = l'.val := hσ.2 l' hl'
    rw [← hh] at e2
    rw [e1] at e2
    cases l; cases l'; simp_all
  obtain ⟨σ, hσ, hσlen⟩ := Reverse.exists_plan_le_of_peel ρ hag hc (q n) hrel
  exact ⟨σ, solves_of_padTask hg hσ, by show σ.length ≤ q n + n; omega⟩

/-- **Small solutions give a total-goal relocation bound** (converse). -/
theorem totalGoalPeelRelocPoly_of_polyPlans (h : PolyPlans) : TotalGoalPeelRelocPoly := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨p, hp, fun n T hT _ => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  obtain ⟨hv, hg⟩ := hπ
  have hag : (goalCfg T).agrees (run T.init π) := goalCfg_agrees hg
  obtain ⟨π', M, hlen', ⟨ρ⟩, hag'⟩ := Reverse.exists_peel_of_plan (T := T) π T.init (goalCfg T) hv hag
  refine ⟨π', M, ρ, hag', ?_⟩
  have h1 : ρ.relocCount ≤ π'.length := by
    have := Reverse.Peel.length_eq ρ
    omega
  have h2 : π'.length ≤ p n := by
    obtain ⟨σ, hσ, hσlen⟩ := hb n T hT
    have h3 : minLen T ≤ σ.length := minLen_le hσ
    omega
  omega

/-- **The residual may be taken to be a total-goal *relocation* bound.** -/
theorem polyPlans_iff_totalGoalPeelRelocPoly :
    PolyPlans ↔ TotalGoalPeelRelocPoly :=
  ⟨totalGoalPeelRelocPoly_of_polyPlans, polyPlans_of_totalGoalPeelRelocPoly⟩

end Witness

end Strips11
