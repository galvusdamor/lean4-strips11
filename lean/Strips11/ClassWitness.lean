/-
Non-vacuity and sharpness witnesses for the unconditional class theorems.

The tree's class theorems are proved from a hypothesis on the task (`IsRank T rk`,
`EffectsDetermined T`, `SpawnCert`, `SupplyCert`, …).  A class theorem whose hypothesis is
unsatisfiable is vacuous, so each class needs a machine-checked instance that

(a) satisfies the hypothesis (`IsRank` and `EffectsDetermined` had **no** such witness in the
    tree — the only `IsRank` instances there are *non*-rankable ones, `exTask_not_rankable`
    and `supTask_not_rankable`), and
(b) has `minLen > 0`, so the conclusion is not trivially true, and where the bound is small
    enough, attains it, so the constant cannot be improved.

`chainTask2` (from `Strips11/SingleGoal.lean`) is the 2-variable chain task with `minLen = 2`.
It is ranked, has determined effects, and attains both `2n`-free bounds:

* acyclic/ranked class: `minLen ≤ 2n²` — satisfied, with `minLen = 2 > 0`;
* determined-effects class: `minLen ≤ n` — **attained**: `minLen = 2 = n`;
* single-goal class: `minLen ≤ n` — **attained**: `minLen = 2 = n`
  (`Witness.chainTask2_minLen`).

No `sorry`; standard axioms only.
-/
import Strips11.SingleGoal
import Strips11.DetEffect
import Strips11.Acyclic
import Strips11.FlipRank

namespace Strips11

namespace Witness

/-- A rank for `chainTask2`: the chain `v₀ = 1 → v₁ = 0 → v₀ = 0` descends. -/
def chainRank2 : Lit (Fin 2) → ℕ
  | ⟨0, true⟩ => 2
  | ⟨1, false⟩ => 1
  | _ => 0

/-- **`IsRank` is satisfiable**: the acyclic class theorem is not vacuous. -/
theorem chainTask2_isRank : IsRank chainTask2 chainRank2 := by
  intro a ha
  simp only [chainTask2, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · decide
  · decide

/-- The rank is bounded by `2n = 4`, so the `2n²` class theorem applies to it. -/
theorem chainTask2_rank_lt (l : Lit (Fin 2)) : chainRank2 l < 2 * 2 := by
  match l with
  | ⟨0, true⟩ => decide
  | ⟨1, false⟩ => decide
  | ⟨0, false⟩ => decide
  | ⟨1, true⟩ => decide

/-- The ranked-class bound `2n²` applied to a task whose shortest plan is positive. -/
theorem chainTask2_plan_le_two_n_sq :
    ∃ π : List (Action (Fin 2)), chainTask2.Solves π ∧ π.length ≤ 2 * 2 ^ 2 :=
  exists_plan_length_le_two_n_sq chainTask2 chainRank2 chainTask2_isRank chainTask2_rank_lt
    ⟨_, chainTask2_solves⟩

/-- **`EffectsDetermined` is satisfiable**: the determined-effects class is not vacuous. -/
theorem chainTask2_effectsDetermined : DetEffect.EffectsDetermined chainTask2 := by
  intro a ha b hb hvar
  simp only [chainTask2, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- The determined-effects bound `n` is **attained** by `chainTask2`: `minLen = 2 = n`. -/
theorem chainTask2_detEffect_bound :
    minLen chainTask2 ≤ 2 ∧ minLen chainTask2 = 2 :=
  ⟨DetEffect.minLen_le_card chainTask2_effectsDetermined ⟨_, chainTask2_solves⟩,
   chainTask2_minLen⟩

/-- `chainTask2` is also copy-ranked (every action relocates), so the copy-rank class
(`FlipRank.exists_plan_length_le_of_copyRank`) is witnessed by a task of positive length. -/
theorem chainTask2_copyRank :
    ∀ a ∈ chainTask2.acts, a.pre.var ≠ a.eff.var → chainRank2 a.eff < chainRank2 a.pre :=
  copyRank_of_isRank chainTask2_isRank

#print axioms chainTask2_isRank
#print axioms chainTask2_rank_lt
#print axioms chainTask2_plan_le_two_n_sq
#print axioms chainTask2_effectsDetermined
#print axioms chainTask2_detEffect_bound
#print axioms chainTask2_copyRank

/-! ### A one-variable flip: self-flip class and total goal -/

/-- One variable, initial `true`, goal `v₀ = false`, one action flipping it. -/
def flipTask : Task (Fin 1) where
  init := fun _ => true
  goal := {(⟨0, false⟩ : Lit (Fin 1))}
  acts := {⟨(⟨0, true⟩ : Lit (Fin 1)), (⟨0, false⟩ : Lit (Fin 1))⟩}

theorem flipTask_selfFlip : ∀ a ∈ flipTask.acts, a.pre.var = a.eff.var := by
  intro a ha
  simp only [flipTask, Finset.mem_singleton] at ha
  rw [ha]

theorem flipTask_solves : flipTask.Solves [⟨(⟨0, true⟩ : Lit (Fin 1)), (⟨0, false⟩ : Lit (Fin 1))⟩] := by
  refine ⟨⟨by decide, by decide, trivial⟩, ?_⟩
  intro l hl
  have h : flipTask.goal = ({(⟨0, false⟩ : Lit (Fin 1))} : Finset (Lit (Fin 1))) := rfl
  rw [h] at hl
  have hl' : l = (⟨0, false⟩ : Lit (Fin 1)) := Finset.mem_singleton.1 hl
  subst hl'
  decide

/-- **The self-flip class bound `n` is attained at `n = 1`**: `minLen = 1 = n`, and the goal is
total (`|G| = n = 1`), so the class theorems for self-flips and for total goals both have teeth. -/
theorem flipTask_minLen : minLen flipTask = 1 := by
  have hsol : flipTask.Solvable := ⟨_, flipTask_solves⟩
  have hle : minLen flipTask ≤ 1 := by
    have := minLen_le flipTask_solves
    simpa using this
  have h0 : Bellman.bd 0 flipTask = false := by decide
  have hgt := (Bellman.bd_false_iff 0 flipTask).1 h0
  have hmin : ¬ (minLen flipTask ≤ 0) := fun h => hgt ⟨hsol, h⟩
  omega

/-- The self-flip bound `minLen ≤ n` applied to a task with a positive shortest plan. -/
theorem flipTask_le_card : minLen flipTask ≤ 1 :=
  minLen_le_card_of_selfFlip flipTask flipTask_selfFlip ⟨_, flipTask_solves⟩

#print axioms flipTask_selfFlip
#print axioms flipTask_minLen
#print axioms flipTask_le_card


end Witness

end Strips11
