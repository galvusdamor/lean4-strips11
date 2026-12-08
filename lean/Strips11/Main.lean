/-
Summary of the witness development for STRIPS-1-1.

What is proved here, unconditionally:

* `solvable_iff_tgRun` and `exists_plan_le_iff_exists_run_le`: plan existence for
  STRIPS-1-1 is exactly reachability in the token game, with equal shortest lengths
  (Theorem A of the notes).  Everything combinatorial can therefore be done on the token
  game.
* `verify_spec` and `verify_cost`: the "guess a plan and check it" verifier is correct and
  runs in time linear in the plan.
* `inNP_of_polyPlans`: if some polynomial bounds the shortest plan length of every solvable
  task (the small-solution hypothesis), then plan existence for STRIPS-1-1 is in NP.
* `exists_plan_length_le_two_n_sq`: an unconditional polynomial class.  If some rank function
  strictly decreases along every action and stays below `2n`, then every solvable task has a
  plan of length at most `2n²`.  (Acyclic literal digraphs are exactly the tasks admitting
  such a rank.)

The residual of the four swarm sessions (deleting one goal literal shortens a shortest plan by at
most `C * n`) is also formalised, together with the deletion-chain proof that it implies the
small-solution hypothesis and NP membership.  Its first form, `Witness.GR C`, is **unsatisfiable**
(`Increment.not_GR`: a solvable task with empty goal has no goal literal to delete), so the theorems
that carry it (`Witness.minLen_le_of_GR`, `Witness.polyPlans_of_GR`, `Witness.inNP_of_GR`) are
vacuous and are kept only as the skeleton of the proof.  The live statement is the non-empty-goal
form `Increment.GRne C`, with `Increment.minLen_le_of_GRne`, `Increment.polyPlans_of_GRne` and
`Increment.inNP_of_GRne`: **a proof of `GRne C` for any `C` gives NP membership.**  The same repair
applies to the trap dichotomy: `Witness.Dichotomy` is unsatisfiable (`Increment.not_Dichotomy`) and
the live statement is `Increment.DichotomyOn Realises`, whose arithmetic consequence is
`Increment.dichotomy_product_bound_on`.

What is not decided here: whether the small-solution hypothesis holds.  The remaining
question is exactly `Witness.PolyPlans` below.  `not_polyPlans_of_not_inNP` records the
contrapositive: a proof that the problem is not in NP would refute the hypothesis.
-/
import Strips11.Acyclic
import Strips11.Bellman
import Strips11.Refute
import Strips11.Acyclic
import Strips11.Dichotomy
import Strips11.Hamming
import Strips11.Phi
import Strips11.Sens
import Strips11.Bounds
import Strips11.HoleBound
import Strips11.Residual

namespace Strips11

namespace Witness

/-- The trichotomy of witnesses: either short plans exist, or (at least) small
certificates do, or neither.  The first implies the second (`inNP_of_polyPlans`); the
third is the negation of the second. -/
theorem trichotomy : PolyPlans ∨ ¬ PolyPlans := Classical.em _

/-- If plan existence is not in NP, the small-solution hypothesis is false. -/
theorem not_polyPlans_of_not_inNP (h : ¬ InNP (fun n => {T : Task (Fin n) | T.Solvable})) :
    ¬ PolyPlans := fun hp => h (inNP_of_polyPlans hp)

end Witness

/-! ### Axiom check for the main results -/

#print axioms solvable_iff_tgRun
#print axioms solves_of_tgRun
#print axioms exists_plan_le_iff_exists_run_le
#print axioms Witness.verify_spec
#print axioms Witness.verify_cost
#print axioms Witness.inNP_of_polyPlans
#print axioms Witness.tgRun_length_le_pot
#print axioms Witness.exists_plan_length_le_two_n_sq
#print axioms Witness.minLen_spec
#print axioms Witness.minLen_le_of_GR
#print axioms Witness.polyPlans_of_GR
#print axioms Witness.inNP_of_GR
#print axioms Witness.dichotomy_product_bound
#print axioms Bounds.minLen_le_pow_goal_card
#print axioms Bounds.inNP_of_GRrep
#print axioms Witness.inNP_of_holeBound
#print axioms Witness.phi_step_le_succ
#print axioms Witness.phi_identity
#print axioms Witness.fixes_eq
#print axioms Witness.valid_append
#print axioms Witness.exists_solve_of_repair
#print axioms Witness.minLen_le_of_repair
#print axioms Witness.minLen_le_repair_card
#print axioms Witness.phi_le_minLen
#print axioms Witness.polyPlans_of_repairBound
#print axioms Witness.inNP_of_repairBound
#print axioms Increment.not_GR
#print axioms Increment.minLen_le_of_GRne
#print axioms Increment.polyPlans_of_GRne
#print axioms Increment.inNP_of_GRne
#print axioms Increment.minLen_fullTask_le_of_GRU
#print axioms Increment.exists_plan_le_card
#print axioms Increment.not_Dichotomy
#print axioms Increment.dichotomy_product_bound_on
#print axioms Increment.exTask_solves
#print axioms Increment.exTask_not_rankable
#print axioms Increment.exTask_minLen
#print axioms Increment.not_GRne_zero
#print axioms Increment.solves_of_supplyCert
#print axioms Increment.supTask_solves
#print axioms Increment.supTask_not_rankable
#print axioms Increment.supplyCert_of_spawnCert
#print axioms Witness.Sens.minLen_goalSet_le
#print axioms Witness.Sens.minLen_erase_goal
#print axioms Witness.Sens.increment_eq
#print axioms Witness.Sens.exists_erase_minLen_le_succ_of_total
#print axioms Witness.Sens.exists_restrictTask_le_succ_of_total

#print axioms Refute.not_GR_one
#print axioms Refute.not_GRne
#print axioms Refute.not_GRU
#print axioms Refute.not_linear_bound_two
#print axioms Refute.sum_deletions_lt
#print axioms Bellman.exists_minLen_eq_one_add
#print axioms Bellman.minLenE_le_succ_iff
#print axioms Bellman.bd_iff
#print axioms Bellman.minLen_eq_of_bd

end Strips11
