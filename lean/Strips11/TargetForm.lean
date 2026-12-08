/-
Canonical form of the open target: the WLOG reductions of `HoleBound C`, collected.

The open statement of the development is `HoleBound 1` (see `FormDict.lean`): every solvable
`n`-variable task whose goal occupies at most `n - 1` literals has a plan of length `≤ n²`.
This file shows that a proof of it may assume, without loss of generality, all of

* the initial state is `0^n`                       (`compTask`, the complement automorphism),
* the goal occupies *exactly* `n - 1` literals     (`LastStep.exists_sibling_of_card`),
* the goal is consistent and the task solvable     (no change).

So the target is a statement about one canonical shape, which is what a prover or a searcher
should attack:

  `holeBound_one_normalForm` : `HoleBound 1 ↔ ∀ n T, T.Solvable → T.init = 0^n →
  T.goal.card = n - 1 → minLen T ≤ n * n`.

The same normalisation is available for the surviving conjecture `RelocGoalBound`
(`relocGoalBound_iff_zeroInit`): complementing the literals against the initial state preserves
the relocation count of every plan, because it preserves every action's precondition variable and
effect variable (`isRelocB_compAct`, `relocCount_map_compAct`).

No `sorry`; standard axioms only.
-/
import Strips11.LastStep
import Strips11.FormDict

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### Complementing a task preserves the relocation count -/

theorem isRelocB_compAct (base : State (Fin n)) (a : Action (Fin n)) :
    isRelocB (compAct base a) = isRelocB a := rfl

theorem countP_map_compAct (base : State (Fin n)) (π : List (Action (Fin n))) :
    List.countP isRelocB (π.map (compAct base)) = List.countP isRelocB π := by
  induction π with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons, isRelocB_compAct, ih]

theorem relocCount_map_compAct (base : State (Fin n)) (π : List (Action (Fin n))) :
    relocCount (π.map (compAct base)) = relocCount π :=
  countP_map_compAct base π

/-! ### `HoleBound` may be assumed to start at `0^n` -/

theorem holeBound_of_zeroInit (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
      T.goal.card ≤ n - 1 → minLen T ≤ C * n * n) : HoleBound C := by
  intro n T hsol hcard
  have hinit : (compTask T.init T).init = allFalse n := compTask_self_init T
  have hcard' : (compTask T.init T).goal.card ≤ n - 1 := by
    rw [compTask_goal_card]; exact hcard
  have hsol' : (compTask T.init T).Solvable := (compTask_solvable T.init T).1 hsol
  have h4 := h n (compTask T.init T) hsol' hinit hcard'
  rwa [compTask_minLen] at h4

theorem holeBound_iff_zeroInit (C : ℕ) :
    HoleBound C ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
      T.goal.card ≤ n - 1 → minLen T ≤ C * n * n := by
  refine ⟨fun h n T hT _ hc => h n T hT hc, holeBound_of_zeroInit C⟩

/-! ### The canonical form of the open target -/

/-- **The open target in canonical form.**  `HoleBound C` for tasks that start at `0^n` and whose
goal has *exactly* `n - 1` literals. -/
theorem holeBound_iff_canonical (C : ℕ) :
    HoleBound C ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
      T.goal.card = n - 1 → minLen T ≤ C * n * n := by
  constructor
  · intro h n T hT _ hc
    exact h n T hT (by omega)
  · intro h
    refine holeBound_of_zeroInit C (fun n T hT hinit hcard => ?_)
    obtain ⟨T', hT'init, hT'acts, hT'sol, -, hT'card, hT'min⟩ :=
      LastStep.exists_sibling_of_card T hT (n - 1) hcard (by omega)
    have h1 : minLen T ≤ C * n * n := by
      rw [← hT'min]
      exact h n T' hT'sol (by rw [hT'init]; exact hinit) hT'card
    exact h1

/-- **The open statement, for a prover.**  `HoleBound 1` in canonical form: the start is `0^n` and
the goal has exactly `n - 1` literals. -/
theorem holeBound_one_normalForm :
    HoleBound 1 ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
      T.goal.card = n - 1 → minLen T ≤ n * n := by
  have := holeBound_iff_canonical 1
  simpa using this

/-! ### The surviving conjecture may be assumed to start at `0^n` -/

theorem relocGoalBound_of_zeroInit
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card) :
    RelocGoalBound := by
  intro n T hsol
  have hsol' : (compTask T.init T).Solvable := (compTask_solvable T.init T).1 hsol
  obtain ⟨π, hπ, hR⟩ := h n (compTask T.init T) hsol' (compTask_self_init T)
  have h2 : (compTask T.init (compTask T.init T)).Solves (π.map (compAct T.init)) :=
    (compTask_solves T.init (compTask T.init T) π).1 hπ
  rw [compTask_compTask] at h2
  refine ⟨π.map (compAct T.init), h2, ?_⟩
  have hR' : relocCount π ≤ n * T.goal.card := by
    rw [compTask_goal_card] at hR
    exact hR
  rw [relocCount_map_compAct]
  exact hR'

theorem relocGoalBound_iff_zeroInit :
    RelocGoalBound ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card := by
  refine ⟨fun h n T hT _ => h n T hT, relocGoalBound_of_zeroInit⟩

/-! ### The two constant regimes differ by exactly one

The one-hole constant `C = 1` and the total-goal constant `n²` are the same question up to one
step: padding a partial goal to the total goal of a shortest plan's end state keeps `minLen`
(`padTask`), so

  `TotalGoalBound (n ↦ n²) ⟹ HoleBound 1 ⟹ TotalGoalBound (n ↦ n² + 1)`.

The right-hand inequality is `minLen_le_of_holeBound`.  The sandwich says that no proof of the
hole form can be more than one step sharper than a proof at total goals, and conversely a `n²`
bound at total goals settles the hole form *with the sharp constant*. -/

/-- **A total-goal `n²` bound gives the sharp one-hole constant.** -/
theorem holeBound_one_of_totalGoalBound_sq
    (h : TotalGoalBound (fun m => m * m)) : HoleBound 1 := by
  intro n T hsol _hcard
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  obtain ⟨hv, hg⟩ := hπ
  set t : State (Fin n) := run T.init π with ht
  have hsol' : (padTask T t).Solvable :=
    ⟨π, (padTask_solves_iff T t π).2 ⟨hv, rfl⟩⟩
  have hb : minLen (padTask T t) ≤ n * n :=
    h n (padTask T t) hsol' (card_padTask T t)
  have hle : minLen T ≤ minLen (padTask T t) := by
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsol'
    have h1 := minLen_le (solves_of_padTask hg hσ)
    omega
  show minLen T ≤ 1 * n * n
  simpa using le_trans hle hb

/-- **The sharp one-hole constant gives a total-goal `n² + 1` bound.** -/
theorem totalGoalBound_sq_succ_of_holeBound_one (h : HoleBound 1) :
    TotalGoalBound (fun m => m * m + 1) := by
  intro n T hsol _
  have h1 := minLen_le_of_holeBound 1 h n T hsol
  simpa using h1

/-- **The sandwich.** -/
theorem constant_sandwich :
    (TotalGoalBound (fun m => m * m) → HoleBound 1) ∧
      (HoleBound 1 → TotalGoalBound (fun m => m * m + 1)) :=
  ⟨holeBound_one_of_totalGoalBound_sq, totalGoalBound_sq_succ_of_holeBound_one⟩

end Witness

end Strips11
