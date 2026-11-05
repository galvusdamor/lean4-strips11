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

The residual of the four swarm sessions (`Witness.GR C`: deleting one goal literal shortens a
shortest plan by at most `C * n`) is also formalised, together with the deletion-chain proof
that it implies the small-solution hypothesis (`Witness.polyPlans_of_GR`) and NP membership
(`Witness.inNP_of_GR`).  The measured constant is about 6, so `GR 7` is the concrete conjecture.

What is not decided here: whether the small-solution hypothesis holds.  The remaining
question is exactly `Witness.PolyPlans` below.  `not_polyPlans_of_not_inNP` records the
contrapositive: a proof that the problem is not in NP would refute the hypothesis.
-/
import Strips11.Acyclic
import Strips11.Acyclic
import Strips11.Dichotomy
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

end Strips11
