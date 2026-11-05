/-
Negative results: the sufficient condition `GR 1` is *false*.

`Witness.GR C` (`Strips11/Residual.lean`) says: every solvable `n`-variable task has a goal
literal whose deletion shortens a shortest plan by at most `C * n`, and `inNP_of_GR` turns
`GR C` into NP membership.  This file refutes the case `C = 1` with an explicit 5-variable,
9-action task:

    init  = 0 0 0 0 0,     goal = {x₀, x₁, x₃},     L(T) = 12,

while deleting any one of the three goal literals leaves a task of optimum `5, 3, 3`, so that
`L(T) - L(T - λ)` is `7, 9, 9` — every one of them larger than `n = 5`.

Contents:

* `minLen_T` : `minLen T = 12` (upper bound by an explicit plan of length 12, lower bound by the
  potential `rho`, a distance-to-goal table checked locally: `rho_step`).
* `not_GR_one` : `¬ Witness.GR 1`, and `not_GR_zero : ¬ Witness.GR 0`.
* `not_linear_bound` : no constant `c ≤ 2` bounds plans by `c * n`.
* `sum_deletions_lt` : the sum of the single-deletion optima is *not* an upper bound for `L`.

Every numeric check is a kernel `decide` on a finite type (`Fin 5 → Bool` has 32 elements,
`acts` has 9), so no `native_decide` and no extra axioms are used.
-/
import Strips11.Hamming

namespace Strips11
namespace Refute

open Witness

/-! ## The witness task -/

/-- Initial state: all five variables false. -/
def init : State (Fin 5) := fun _ => false

/-- The goal literals: `x₀`, `x₁`, `x₃` (consistent: one value per variable). -/
def goal : Finset (Lit (Fin 5)) := {⟨0, true⟩, ⟨1, true⟩, ⟨3, true⟩}

/-- The nine actions. -/
def acts : Finset (Action (Fin 5)) :=
  {⟨⟨1, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨2, false⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩,
   ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨1, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩,
   ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨1, false⟩, ⟨0, true⟩⟩}

/-- The witness task. -/
def T : Task (Fin 5) := ⟨init, goal, acts⟩

/-! ## The potential (a distance-to-goal table)

`rho` is the distance from a state to the goal set, except that states from which no goal state
is reachable get the value `12` (which is at least every value on the states that do reach the
goal; a step out of such a state never leaves the set of such states).  The three lemmas below
are pure finite checks. -/

/-- Binary code of a state: bit `i` is the value of variable `i`. -/
def code (s : State (Fin 5)) : ℕ :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0)
    + (if s 3 then 8 else 0) + (if s 4 then 16 else 0)

/-- The potential, indexed by `code`. -/
def tbl : List ℕ :=
  [12, 12, 9, 2, 12, 12, 8, 1, 3, 2, 4, 0, 12, 12, 7, 0,
   11, 12, 10, 12, 3, 2, 7, 1, 2, 1, 5, 0, 2, 1, 6, 0]

/-- The potential function. -/
def rho (s : State (Fin 5)) : ℕ := tbl.getD (code s) 0

/-- Goal states have potential `0`. -/
theorem rho_goal : ∀ s : State (Fin 5), (∀ l ∈ goal, s.Sat l) → rho s = 0 := by
  decide

/-- The potential never drops faster than the plan length increases. -/
theorem rho_step : ∀ s : State (Fin 5), ∀ a ∈ acts, s.Sat a.pre → rho s ≤ rho (step s a) + 1 := by
  decide

/-- The initial state has potential `12`. -/
theorem rho_init : rho init = 12 := by
  decide

/-- Potential inequality along a valid action sequence. -/
theorem rho_le_run : ∀ (s : State (Fin 5)) (π : List (Action (Fin 5))), T.Valid s π →
    rho s ≤ rho (run s π) + π.length := by
  intro s π
  induction π generalizing s with
  | nil => intro _; simp [run]
  | cons a t ih =>
    intro h
    have h1 : a ∈ acts := h.1
    have h2 : s.Sat a.pre := h.2.1
    have h3 : T.Valid (step s a) t := h.2.2
    have h4 := rho_step s a h1 h2
    have h5 := ih (step s a) h3
    simp only [run, List.length_cons]
    omega

/-! ## Decidability of `Task.Valid`

`Task.Valid` is a recursive `Prop`, so `decide` needs a `Decidable` instance; a Boolean
recursion and its correctness lemma supply it. -/

section Decidable

variable {V : Type u} [DecidableEq V]

/-- Boolean version of `Task.Valid`. -/
def validB (T : Task V) : State V → List (Action V) → Bool
  | _, [] => true
  | s, a :: t => decide (a ∈ T.acts) && decide (s.Sat a.pre) && validB T (step s a) t

theorem validB_iff (T : Task V) : ∀ (s : State V) (π : List (Action V)),
    (validB T s π = true ↔ T.Valid s π)
  | _, [] => by simp [validB, Task.Valid]
  | s, a :: t => by
    have ih := validB_iff T (step s a) t
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, Task.Valid]
    constructor
    · rintro ⟨⟨ha, hp⟩, ht⟩
      exact ⟨ha, hp, ih.mp ht⟩
    · rintro ⟨ha, hp, ht⟩
      exact ⟨⟨ha, hp⟩, ih.mpr ht⟩

instance decidableValid (T : Task V) (s : State V) (π : List (Action V)) :
    Decidable (T.Valid s π) :=
  decidable_of_iff _ (validB_iff T s π)

end Decidable

/-! ## An explicit optimal plan -/

/-- A plan of length 12 solving `T`. -/
def plan12 : List (Action (Fin 5)) :=
  [⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨4, false⟩⟩,
   ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩,
   ⟨⟨4, true⟩, ⟨2, false⟩⟩, ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨1, false⟩⟩,
   ⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩]

theorem plan12_valid : T.Valid init plan12 := by
  decide

theorem plan12_goal : ∀ l ∈ goal, (run init plan12).Sat l := by
  decide

theorem T_solvable : T.Solvable := ⟨plan12, plan12_valid, plan12_goal⟩

/-- The upper half of the optimum. -/
theorem minLen_le_twelve : minLen T ≤ 12 := by
  have h := minLen_le (T := T) (π := plan12) ⟨plan12_valid, plan12_goal⟩
  have hlen : plan12.length = 12 := rfl
  omega

/-- The lower half of the optimum: no plan reaches the goal in fewer than twelve steps. -/
theorem minLen_ge_twelve : 12 ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec T_solvable
  have h := rho_le_run init π hπ.1
  have h0 : rho (run init π) = 0 := rho_goal _ hπ.2
  rw [rho_init, h0] at h
  omega

/-- **The optimum of the witness task is exactly 12.** -/
theorem minLen_T : minLen T = 12 := le_antisymm minLen_le_twelve minLen_ge_twelve

/-! ## Deleting one goal literal

Each single deletion is solved by a much shorter plan. -/

/-- Solving `T` without the goal literal `x₀` in 5 steps. -/
def plan5 : List (Action (Fin 5)) :=
  [⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨4, false⟩⟩,
   ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩]

/-- Solving `T` without the goal literal `x₁` in 3 steps. -/
def plan3a : List (Action (Fin 5)) :=
  [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩]

/-- Solving `T` without the goal literal `x₃` in 3 steps. -/
def plan3b : List (Action (Fin 5)) :=
  [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩]

theorem minLen_restrict_zero : minLen (restrictTask T ⟨0, true⟩) ≤ 5 := by
  have h : (restrictTask T ⟨0, true⟩).Solves plan5 := ⟨by decide, by decide⟩
  have h' := minLen_le h
  have hlen : plan5.length = 5 := rfl
  omega

theorem minLen_restrict_one : minLen (restrictTask T ⟨1, true⟩) ≤ 3 := by
  have h : (restrictTask T ⟨1, true⟩).Solves plan3a := ⟨by decide, by decide⟩
  have h' := minLen_le h
  have hlen : plan3a.length = 3 := rfl
  omega

theorem minLen_restrict_three : minLen (restrictTask T ⟨3, true⟩) ≤ 3 := by
  have h : (restrictTask T ⟨3, true⟩).Solves plan3b := ⟨by decide, by decide⟩
  have h' := minLen_le h
  have hlen : plan3b.length = 3 := rfl
  omega

/-! ## The refutations -/

theorem goal_mem_cases : ∀ l ∈ goal, l = ⟨0, true⟩ ∨ l = ⟨1, true⟩ ∨ l = ⟨3, true⟩ := by
  intro l hl
  simpa [goal] using hl

theorem goal_nonempty : goal.Nonempty := ⟨⟨0, true⟩, by simp [goal]⟩

/-- **No goal literal of the witness task is cheap to delete.**  The three deletion increments are
`7`, `9`, `9`, so for `C * 5 < 7` none of them is within `C * 5`. -/
theorem no_cheap_literal (C : ℕ) (hC : C * 5 < 7) :
    ¬ ∃ l ∈ goal, minLen T ≤ minLen (restrictTask T l) + C * 5 := by
  rintro ⟨l, hl, hle⟩
  obtain rfl | rfl | rfl := goal_mem_cases l hl
  · have h5 := minLen_restrict_zero
    rw [minLen_T] at hle
    omega
  · have h3 := minLen_restrict_one
    rw [minLen_T] at hle
    omega
  · have h3 := minLen_restrict_three
    rw [minLen_T] at hle
    omega

/-- **`GR 1` is false.**  Every goal literal of the witness task has deletion increment `7`, `9` or
`9`, all strictly larger than `n = 5`. -/
theorem not_GR_one : ¬ GR 1 := fun h =>
  no_cheap_literal 1 (by norm_num) (h 5 T T_solvable)

/-- `GR 0` is false as well. -/
theorem not_GR_zero : ¬ GR 0 := fun h =>
  no_cheap_literal 0 (by norm_num) (h 5 T T_solvable)

/-- **The corrected residual `Increment.GRne` (non-empty goal, `Strips11/Hamming.lean`) also fails
at `C = 1`.**  The witness has a non-empty goal, so the empty-goal vacuity of `Witness.GR` is not
what is being used here. -/
theorem not_GRne (C : ℕ) (hC : C * 5 < 7) : ¬ Increment.GRne C := fun h =>
  no_cheap_literal C hC (h 5 T T_solvable goal_nonempty)

/-- **The universal increment bound `Increment.GRU` is false at `C = 1` too.** -/
theorem not_GRU (C : ℕ) (hC : C * 5 < 7) : ¬ Increment.GRU C := by
  intro h
  refine no_cheap_literal C hC ⟨⟨0, true⟩, ?_, ?_⟩
  · simp [goal]
  · exact h 5 T ⟨0, true⟩ T_solvable (by simp [T, goal])

/-- No constant `c <= 2` bounds the plan length of every solvable `n`-variable task by `c * n`:
the witness task needs `12 > 2 * 5` steps. -/
theorem not_linear_bound_two :
    ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ 2 * n := by
  intro h
  have h' := h 5 T T_solvable
  rw [minLen_T] at h'
  omega

/-- The sum of the single-deletion optima is **not** an upper bound for the plan length:
here it is at most `5 + 3 + 3 = 11 < 12 = L(T)`. -/
theorem sum_deletions_lt :
    minLen (restrictTask T ⟨0, true⟩) + minLen (restrictTask T ⟨1, true⟩)
      + minLen (restrictTask T ⟨3, true⟩) < minLen T := by
  have h0 := minLen_restrict_zero
  have h1 := minLen_restrict_one
  have h3 := minLen_restrict_three
  rw [minLen_T]
  omega

/-- The deletion increments at the witness task: `7, 9, 9` against `n = 5`. -/
theorem deletion_increments :
    7 ≤ minLen T - minLen (restrictTask T ⟨0, true⟩) ∧
    9 ≤ minLen T - minLen (restrictTask T ⟨1, true⟩) ∧
    9 ≤ minLen T - minLen (restrictTask T ⟨3, true⟩) := by
  have h0 := minLen_restrict_zero
  have h1 := minLen_restrict_one
  have h3 := minLen_restrict_three
  rw [minLen_T]
  omega

/-! ## Axiom check -/

#print axioms Strips11.Refute.minLen_T
#print axioms Strips11.Refute.not_GR_one
#print axioms Strips11.Refute.not_GR_zero
#print axioms Strips11.Refute.not_linear_bound_two
#print axioms Strips11.Refute.sum_deletions_lt
#print axioms Strips11.Refute.deletion_increments
#print axioms Strips11.Refute.no_cheap_literal
#print axioms Strips11.Refute.not_GRne
#print axioms Strips11.Refute.not_GRU

#eval Strips11.Refute.validB Strips11.Refute.T Strips11.Refute.init Strips11.Refute.plan12
#eval (Strips11.Refute.plan12.length, Strips11.Refute.plan5.length)
