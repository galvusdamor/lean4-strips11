/-
  **M7: the ACTION-MULTIPLICITY route to `P4n` is DEAD — machine-checked.**

  The natural route `wcnt π v <= (number of actions writing v) * max_a uses(a) π` needs an
  a-priori bound on how often one action is used in a shortest plan; with `4(n-1)` actions
  writing `v` (guard variable, guard bit, effect bit), `uses(a) <= 2` would give `wcnt π v <= 4n`
  -- exactly `P4n`.  This file kills that route at the smallest certified instance.

  `T` is `M3Eng7.T` (the engine task at `n = 7`, `minLen T = 38`, `M3Eng7.T_minLen`), and
  `M3Eng7.plan` is a CERTIFIED SHORTEST plan of it.  In that plan the single action
  `⟨⟨3,true⟩,⟨4,false⟩⟩` occurs FIVE times, and five steps write variable `4` with the same
  precondition literal `⟨3,true⟩`.  So no bound of the form "each action at most `k` times in a
  shortest plan" holds for `k <= 4`, and `wcnt π 4 = 15` at `n = 7` is produced by re-using the
  same four actions writing `4`, not by having many of them.

  Independent computation (my own BFS + geodesic-DAG DP, `.ultramath/smwca1w0a/m7/eng.py`,
  `mult.py`): on the engine family at `n = 6..12` the maximum over ALL shortest plans of
  `max_a uses(a)` is `4,5,7,8,10,11,13`, i.e. Theta(n) — the multiplicity is not bounded at all.

  Axioms: `propext, Classical.choice, Quot.sound`; no `sorry`, no `native_decide`; the `decide`s
  are over the concrete task `M3Eng7.T` and its concrete certified plan `M3Eng7.plan`.
-/
import Strips11.M3Eng7

set_option maxRecDepth 1000000

namespace Strips11
namespace M7Mult

open Strips11.M3Eng7
open Strips11.Witness

/-- The action of `M3Eng7.T` that its certified shortest plan re-uses most often. -/
def a3 : Action (Fin 7) := ⟨⟨3, true⟩, ⟨4, false⟩⟩

/-- The certified shortest plan of `M3Eng7.T` uses the single action `a3` exactly five times. -/
theorem plan_uses_a3_five : (plan.filter (fun b => b = a3)).length = 5 := by decide

/-- **The multiplicity negative.**  `M3Eng7.T` is solvable, `minLen T = 38`, and it has a
shortest plan in which one action occurs five times.  Hence "every action occurs at most `k`
times in a shortest plan" is false for every `k <= 4`, and the route
`wcnt π v <= 4(n-1) * max_a uses(a)` cannot be closed by a multiplicity bound `<= 4`. -/
theorem exists_shortest_plan_action_mult_five :
    ∃ π : List (Action (Fin 7)), T.Solves π ∧ π.length = minLen T ∧
      5 ≤ (π.filter (fun b => b = a3)).length := by
  refine ⟨plan, plan_solves, ?_, ?_⟩
  · rw [plan_len, T_minLen]
  · rw [plan_uses_a3_five]

/-- The same conclusion in the form in which the route would use it: five steps write variable
`4` with the SAME precondition literal `⟨3,true⟩`, so a per-precondition-literal count must
allow `>= 5` at `n = 7` (and `>= 13` at `n = 12`, by computation). -/
theorem plan_same_guard_literal_five :
    5 ≤ (plan.filter (fun b => b.pre = (⟨3, true⟩ : Lit (Fin 7)) ∧ b.eff.var = (4 : Fin 7))).length := by
  decide

/-- Consequently the per-action pigeonhole is vacuous here: `wcnt π 4 = 15` is carried by four
actions, so `max_a uses(a) >= 4` on every plan realising the profile maximum, while `4n = 28`. -/
theorem plan_mult_and_wcnt : (plan.filter (fun b => b = a3)).length = 5 ∧
    M2Delta.wcnt plan (4 : Fin 7) = 15 := by
  exact ⟨plan_uses_a3_five, plan_writes_15⟩

end M7Mult
end Strips11

#print axioms Strips11.M7Mult.plan_uses_a3_five
#print axioms Strips11.M7Mult.exists_shortest_plan_action_mult_five
#print axioms Strips11.M7Mult.plan_same_guard_literal_five
#print axioms Strips11.M7Mult.plan_mult_and_wcnt
