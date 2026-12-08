/-
  **`2n` IS ATTAINED at `n = 6`** — a machine-checked companion to `P2nRefute` (swarm `smw9u7ohw`,
  member m1, direction 1).

  `P2nRefute` shows the bound `max_v wcnt ≤ 2n` is FALSE, smallest witness `n = 7` (a shortest plan
  writes one variable `15 > 14` times).  This file closes the other side of the same question at `n = 6`:

      two_n_attained_at_six :  ∃ T : Task (Fin 6), ∃ π v,  T.Solves π ∧ π.length = minLen T
                                                        ∧ wcnt π v = 2 * 6 = 12 .

  So `2n` is ATTAINED at `n = 6` and EXCEEDED at `n = 7`: the constant `2` in `P2n` is exactly sharp
  at `n = 6` and fails at `n = 7`, with margin `1`.  Nothing in the record had a `12` at `n = 6`: the
  largest `max_v wcnt` there was `10` (`Path6`, `FlipProfile`'s table), so `2n` was not known to be
  attained even at the last size where it holds.

  THE INSTANCE (found by exact annealing over the full task space — a task is a guard structure
  `B : Lit → Cfg`, one subcube per literal, by `BlockDict.exists_task_digraph`; the evaluation was
  BFS + DP over the whole shortest-path DAG, so `wcnt` is the maximum over ALL shortest plans, not of
  one BFS tree — `mxprof.c` / `verify.py` in the same directory, COMPUTATION):

      n = 6, 23 actions, init `0^6`, the total goal `x = (0,0,0,1,1,1)`,
      minLen = 31, and the shortest plan `planL` has write vector (12, 4, 2, 3, 5, 5),
      summing to 31 = |planL| as it must.

  `psi` is the distance potential `31 - dist(init, ·)` (truncated at `0`), so `minLen_ge` is
  `HamCrit.minLen_ge_of_potential` and `minLen_le` is `Witness.minLen_le`; `psi_step` is a `decide`
  over all 23 actions and all 64 states.

  WHAT IS NOT CLAIMED.  This is a lower bound at `n = 6` (`max_v wcnt ≥ 12`), not the exact class
  maximum: the exact value at `n = 6` is in `[12, 20]`, the upper end from `wcnt ≤ (|π|+1)/2`
  (`FlipProfile.two_mul_wcnt_le`) with `|π| ≤ 39`.  `n = 5` and `n = 6` are settled for `P2n` only in
  the sense that no task exceeding `2n` was found there (≈ 4·10⁸ exact task evaluations of the
  annealer); no exhaustive count over all tasks at `n = 6` is possible — the space is
  `(3^6 + 1)^12 ≈ 10^34`.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
-/
import Strips11.HamCriterion
import Strips11.FlipProfile

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace N6Attains

open Witness

local instance : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The 23 actions (one precondition literal, one effect literal, as the type demands). -/
def actL : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨5, true⟩⟩,
  ⟨⟨0, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, false⟩⟩,
  ⟨⟨1, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨5, true⟩, ⟨5, true⟩⟩
  ]

/-- The total goal `(0,0,0,1,1,1)`. -/
def goalL : List (Lit (Fin 6)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩]

/-- The task. -/
def T : Task (Fin 6) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-- The shortest plan, 31 actions. -/
def planL : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩
  ]

/-! ### §1  The plan is legal and shortest -/

theorem planL_solves : T.Solves planL := by decide

theorem planL_length : planL.length = 31 := by decide

/-- The potential, indexed by the state's binary code. -/
def psiH (i : ℕ) : ℕ :=
  match i with
  | 0 => 31
  | 1 => 30
  | 2 => 8
  | 3 => 7
  | 4 => 18
  | 5 => 17
  | 6 => 9
  | 7 => 8
  | 8 => 28
  | 9 => 29
  | 10 => 27
  | 11 => 28
  | 12 => 19
  | 13 => 18
  | 14 => 20
  | 15 => 19
  | 16 => 4
  | 17 => 29
  | 18 => 5
  | 19 => 6
  | 20 => 15
  | 21 => 16
  | 22 => 10
  | 23 => 11
  | 24 => 0
  | 25 => 28
  | 26 => 26
  | 27 => 27
  | 28 => 16
  | 29 => 17
  | 30 => 21
  | 31 => 22
  | 32 => 30
  | 33 => 0
  | 34 => 29
  | 35 => 0
  | 36 => 29
  | 37 => 0
  | 38 => 28
  | 39 => 0
  | 40 => 27
  | 41 => 0
  | 42 => 26
  | 43 => 0
  | 44 => 26
  | 45 => 0
  | 46 => 25
  | 47 => 0
  | 48 => 3
  | 49 => 2
  | 50 => 4
  | 51 => 3
  | 52 => 14
  | 53 => 13
  | 54 => 13
  | 55 => 12
  | 56 => 0
  | 57 => 1
  | 58 => 25
  | 59 => 24
  | 60 => 15
  | 61 => 14
  | 62 => 24
  | 63 => 23
  | _ => 0

/-- The potential of a state: `31 - dist (T.init, ·)`, truncated at `0`. -/
def psi (s : State (Fin 6)) : ℕ := psiH (∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0)

theorem psi_init : psi T.init = 31 := by decide

theorem psi_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → psi s = 0 := by decide

theorem psi_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    psi s ≤ 1 + psi (step s a) := by decide

theorem minLen_ge : 31 ≤ minLen T := by
  have h := HamCrit.minLen_ge_of_potential (T := T) psi psi_goal
    (fun s a ha => psi_step s a (by simpa [T] using ha)) ⟨_, planL_solves⟩
  rwa [psi_init] at h

theorem minLen_le : minLen T ≤ 31 := by
  have h := Witness.minLen_le planL_solves
  rwa [planL_length] at h

theorem minLen_eq : minLen T = 31 := le_antisymm minLen_le minLen_ge

/-! ### §2  The profile -/

/-- **Variable 0 is written 12 times** on the shortest plan. -/
theorem wcnt_plan : M2Delta.wcnt planL ⟨0, by norm_num⟩ = 12 := by decide

/-- **`2n` is attained at `n = 6`.** -/
theorem two_n_attained_at_six :
    ∃ (T : Task (Fin 6)) (π : List (Action (Fin 6))) (v : Fin 6),
      T.Solves π ∧ π.length = minLen T ∧ M2Delta.wcnt π v = 2 * 6 :=
  ⟨T, planL, ⟨0, by norm_num⟩, planL_solves, by rw [planL_length, minLen_eq], wcnt_plan⟩

/-- The same, with the profile written out: the write vector of `planL` sums to its length. -/
theorem write_vector :
    M2Delta.wcnt planL ⟨0, by norm_num⟩ = 12 ∧ M2Delta.wcnt planL ⟨1, by norm_num⟩ = 4 ∧
    M2Delta.wcnt planL ⟨2, by norm_num⟩ = 2 ∧ M2Delta.wcnt planL ⟨3, by norm_num⟩ = 3 ∧
    M2Delta.wcnt planL ⟨4, by norm_num⟩ = 5 ∧ M2Delta.wcnt planL ⟨5, by norm_num⟩ = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### §3  Audit -/

#print axioms planL_solves
#print axioms psi_init
#print axioms psi_goal
#print axioms psi_step
#print axioms minLen_ge
#print axioms minLen_le
#print axioms minLen_eq
#print axioms wcnt_plan
#print axioms two_n_attained_at_six
#print axioms write_vector

end N6Attains
end Strips11
