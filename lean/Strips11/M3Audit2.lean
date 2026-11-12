/-
  m3 audit module: re-checks the headline declarations the swarm brief relies on.
  Build (from repo root): LEAN_PATH="lean:$LEAN_PATH" lean .ultramath/smwdk3nah/m3/Audit.lean
-/
import Strips11.P4nRoute
import Strips11.Prov
import Strips11.M2Last
import Strips11.M7Gate
import Strips11.M8Collision
import Strips11.M3Rep
import Strips11.M4Profile
import Strips11.M1Hunt
import Strips11.M8Gate
import Strips11.M4Rung
import Strips11.M6SelfFree

namespace Strips11
namespace M3Audit2

-- packaging (the brief's claim: any constant closes the question)
#check @P4nRoute.polyPlans_of_noSelf_forall_const
#check @P4nRoute.polyPlans_of_noSelf_forall
#check @P4nRoute.exists_shortest_profile_of_noSelf_forall
#check @FlipProfile.polyPlans_iff_profile
#check @M4Rung.wcnt_le_four_mul_of_le_five
#check @M6SelfFree.profile_selfFree
#check @Witness.inNP_of_polyPlans
-- payment laws
#check @Prov.wcntV_le_rcntV_of_minLen
#check @Prov.exists_read_literal_two_mul
#check @Prov.wcntV_le_sum_payment
#check @Prov.local_laws_admit_counterexample_shape
-- splicing / counterexample side
#check @M2Last.exists_shorter_of_agree
#check @M2Last.write_justified
#check @M2Last.cex_rcnt_ge
#check @M2Last.cex_offending_read
-- P2 / gate structure
#check @M7Gate.gatePair_control
#check @M7Gate.gatePair_of_gate_flip
#check @M8Collision.pre_eq_of_same_reader
#check @M8Collision.wcnt_le_single_reader
#check @M8Collision.same_reader_needs_reader_write
-- range reduction and profile currency
#check @M3Rep.two_mul_card_projKeys_ge
#check @M3Rep.profile_four_n_of_minLen
#check @M3Rep.minLen_le_of_repeats
#check @M4Profile.wcnt_add_card_projKeys_le
#check @M4Profile.wcnt_le_length_sub_card
#check @FlipProfile.prefInj_of_shortest
#check @FlipProfile.two_mul_wcnt_le
-- boundary / shape map
#check @M1Hunt.counterexample_needs_long_plan
#check @M1Hunt.boundary_hypothesis_false
-- engine family law (both ends)
#check @M8Gate.eng_writes_ge
#check @M8Gate.eng_writes_eq_plan

-- axiom audit of the crux declarations
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#print axioms Strips11.Prov.wcntV_le_rcntV_of_minLen
#print axioms Strips11.Prov.exists_read_literal_two_mul
#print axioms Strips11.M2Last.exists_shorter_of_agree
#print axioms Strips11.M2Last.write_justified
#print axioms Strips11.M7Gate.gatePair_of_gate_flip
#print axioms Strips11.M8Collision.wcnt_le_single_reader
#print axioms Strips11.M3Rep.profile_four_n_of_minLen
#print axioms Strips11.M1Hunt.counterexample_needs_long_plan
#print axioms Strips11.M8Gate.eng_writes_ge
#print axioms Strips11.FlipProfile.prefInj_of_shortest
#print axioms Strips11.FlipProfile.polyPlans_iff_profile

end M3Audit2
end Strips11
