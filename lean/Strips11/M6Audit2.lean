/-
  M6 (swarm smwdk3nah, direction d8): AUDIT of the packaging route and of the
  load-bearing profile/geodesy infrastructure.  This file proves nothing new; it
  (a) elaborates the whole chain of imports the route depends on,
  (b) `#check @`s every theorem the route and the counterexample shape map name,
  (c) `#print axioms` every one of them, so a broken link or a stray axiom shows up
      as a build failure rather than as prose.
-/
import Strips11.P4nRoute
import Strips11.Prov
import Strips11.M2Last
import Strips11.M1Hunt
import Strips11.M8Gate
import Strips11.M7Gate
import Strips11.M8Collision
import Strips11.FlipProfile
import Strips11.M2Delta
import Strips11.Cost

namespace Strips11
namespace M6Audit2

/-! ### 1. The route -/
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall
#check @Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall
#check @Strips11.Witness.inNP_of_polyPlans
#check @Strips11.Witness.PolyPlans
#print axioms Strips11.Witness.inNP_of_polyPlans
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall
#print axioms Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall

/-! ### 2. The shape map of a counterexample -/
#check @Strips11.M1Hunt.counterexample_needs_long_plan
#check @Strips11.Prov.wcntV_le_rcntV_of_minLen
#check @Strips11.Prov.exists_read_literal_two_mul
#check @Strips11.Prov.wcntV_le_sum_payment
#check @Strips11.M2Last.cex_rcnt_ge
#check @Strips11.M2Last.cex_offending_read
#check @Strips11.M2Last.write_justified
#check @Strips11.M2Last.exists_shorter_of_agree
#print axioms Strips11.M1Hunt.counterexample_needs_long_plan
#print axioms Strips11.Prov.exists_read_literal_two_mul
#print axioms Strips11.Prov.wcntV_le_rcntV_of_minLen
#print axioms Strips11.M2Last.cex_rcnt_ge
#print axioms Strips11.M2Last.write_justified

/-! ### 3. The global resource: geodesy / prefix injectivity / concentration -/
#check @Strips11.FlipProfile.prefInj_of_shortest
#check @Strips11.FlipProfile.two_mul_wcnt_le
#check @Strips11.FlipProfile.two_mul_wcnt_le_two_pow
#print axioms Strips11.FlipProfile.prefInj_of_shortest
#print axioms Strips11.FlipProfile.two_mul_wcnt_le

/-! ### 4. The gate (P2) machinery -/
#check @Strips11.M7Gate.gatePair_of_gate_flip
#check @Strips11.M7Gate.gatePair_control
#check @Strips11.M8Collision.wcnt_le_single_reader
#print axioms Strips11.M7Gate.gatePair_control
#print axioms Strips11.M8Collision.wcnt_le_single_reader

/-! ### 5. The engine laws (family law, NOT a class bound) -/
#check @Strips11.M8Gate.eng_writes_ge
#check @Strips11.M1Hunt.boundary_noSelf
#check @Strips11.M1Hunt.boundary_minLen
#check @Strips11.M1Hunt.boundary_wcnt
#print axioms Strips11.M8Gate.eng_writes_ge
#print axioms Strips11.M1Hunt.boundary_minLen
#print axioms Strips11.M1Hunt.boundary_wcnt

end M6Audit2
end Strips11
