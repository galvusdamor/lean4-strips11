/-
The audit of the whole development.  **Generated** by `tools/gen_audit.py`;
do not edit by hand, and do not add a theorem to the tree without re-running it
(`check.sh` fails if this file is out of date).

Part 1 prints, for every theorem of `Strips11`, the axioms it depends on.
Part 2 prints the kernel signature (`#check @`) of every headline theorem,
i.e. of every theorem whose docstring opens with a bold sentence, and of the
definitions and equivalences that state the question.
Part 3 records the vocabulary of the question.
Part 4 prints the direct development-dependencies of every theorem.
-/
import Strips11.Union
import Lean.Util.FoldConsts

/-! ### Part 1: axioms of every theorem -/


-- A7Ladder.lean
#print axioms Strips11.A7Cert2.encv_lt
#print axioms Strips11.A7Cert2.rho_init
#print axioms Strips11.A7Cert2.rho_goal
#print axioms Strips11.A7Cert2.rho_step
#print axioms Strips11.A7Cert2.length_lower_aux
#print axioms Strips11.A7Cert2.plan_solves
#print axioms Strips11.A7Cert2.plan_len
#print axioms Strips11.A7Cert2.T_solvable
#print axioms Strips11.A7Cert2.T_minLen_le
#print axioms Strips11.A7Cert2.T_minLen_ge
#print axioms Strips11.A7Cert2.T_minLen
#print axioms Strips11.A7Cert2.T_acts_card
#print axioms Strips11.A7Cert2.T_goal_card
#print axioms Strips11.A7Cert2.actOnePerEff
#print axioms Strips11.A7Cert2.goal_state_is_2
#print axioms Strips11.A7Cert3.encv_lt
#print axioms Strips11.A7Cert3.rho_init
#print axioms Strips11.A7Cert3.rho_goal
#print axioms Strips11.A7Cert3.rho_step
#print axioms Strips11.A7Cert3.length_lower_aux
#print axioms Strips11.A7Cert3.plan_solves
#print axioms Strips11.A7Cert3.plan_len
#print axioms Strips11.A7Cert3.T_solvable
#print axioms Strips11.A7Cert3.T_minLen_le
#print axioms Strips11.A7Cert3.T_minLen_ge
#print axioms Strips11.A7Cert3.T_minLen
#print axioms Strips11.A7Cert3.T_acts_card
#print axioms Strips11.A7Cert3.T_goal_card
#print axioms Strips11.A7Cert3.actOnePerEff
#print axioms Strips11.A7Cert3.goal_state_is_6
#print axioms Strips11.A7Cert4.encv_lt
#print axioms Strips11.A7Cert4.rho_init
#print axioms Strips11.A7Cert4.rho_goal
#print axioms Strips11.A7Cert4.rho_step
#print axioms Strips11.A7Cert4.length_lower_aux
#print axioms Strips11.A7Cert4.plan_solves
#print axioms Strips11.A7Cert4.plan_len
#print axioms Strips11.A7Cert4.T_solvable
#print axioms Strips11.A7Cert4.T_minLen_le
#print axioms Strips11.A7Cert4.T_minLen_ge
#print axioms Strips11.A7Cert4.T_minLen
#print axioms Strips11.A7Cert4.T_acts_card
#print axioms Strips11.A7Cert4.T_goal_card
#print axioms Strips11.A7Cert4.actOnePerEff
#print axioms Strips11.A7Cert4.goal_state_is_10
#print axioms Strips11.A7Cert5.encv_lt
#print axioms Strips11.A7Cert5.rho_init
#print axioms Strips11.A7Cert5.rho_goal
#print axioms Strips11.A7Cert5.rho_step
#print axioms Strips11.A7Cert5.length_lower_aux
#print axioms Strips11.A7Cert5.plan_solves
#print axioms Strips11.A7Cert5.plan_len
#print axioms Strips11.A7Cert5.T_solvable
#print axioms Strips11.A7Cert5.T_minLen_le
#print axioms Strips11.A7Cert5.T_minLen_ge
#print axioms Strips11.A7Cert5.T_minLen
#print axioms Strips11.A7Cert5.T_acts_card
#print axioms Strips11.A7Cert5.T_goal_card
#print axioms Strips11.A7Cert5.actOnePerEff
#print axioms Strips11.A7Cert5.goal_state_is_18
#print axioms Strips11.A7Cert6.encv_lt
#print axioms Strips11.A7Cert6.rho_init
#print axioms Strips11.A7Cert6.rho_goal
#print axioms Strips11.A7Cert6.rho_step
#print axioms Strips11.A7Cert6.length_lower_aux
#print axioms Strips11.A7Cert6.plan_solves
#print axioms Strips11.A7Cert6.plan_len
#print axioms Strips11.A7Cert6.T_solvable
#print axioms Strips11.A7Cert6.T_minLen_le
#print axioms Strips11.A7Cert6.T_minLen_ge
#print axioms Strips11.A7Cert6.T_minLen
#print axioms Strips11.A7Cert6.T_acts_card
#print axioms Strips11.A7Cert6.T_goal_card
#print axioms Strips11.A7Cert6.actOnePerEff
#print axioms Strips11.A7Cert6.goal_state_is_13
#print axioms Strips11.A7Cert7.encv_lt
#print axioms Strips11.A7Cert7.rho_init
#print axioms Strips11.A7Cert7.rho_goal
#print axioms Strips11.A7Cert7.rho_step
#print axioms Strips11.A7Cert7.length_lower_aux
#print axioms Strips11.A7Cert7.plan_solves
#print axioms Strips11.A7Cert7.plan_len
#print axioms Strips11.A7Cert7.T_solvable
#print axioms Strips11.A7Cert7.T_minLen_le
#print axioms Strips11.A7Cert7.T_minLen_ge
#print axioms Strips11.A7Cert7.T_minLen
#print axioms Strips11.A7Cert7.T_acts_card
#print axioms Strips11.A7Cert7.T_goal_card
#print axioms Strips11.A7Cert7.actOnePerEff
#print axioms Strips11.A7Cert7.goal_state_is_56
#print axioms Strips11.A7Ladder.ladder
#print axioms Strips11.A7Ladder.onePerEff

-- ACRefute.lean
#print axioms Strips11.M5Refute.plan4_length
#print axioms Strips11.M5Refute.plan4_valid
#print axioms Strips11.M5Refute.plan4_solves
#print axioms Strips11.M5Refute.minLen_T4_le
#print axioms Strips11.M5Refute.not_solves_nil
#print axioms Strips11.M5Refute.no_one_step
#print axioms Strips11.M5Refute.minLen_T4_ge
#print axioms Strips11.M5Refute.minLen_T4
#print axioms Strips11.M5Refute.e01
#print axioms Strips11.M5Refute.e12
#print axioms Strips11.M5Refute.e23
#print axioms Strips11.M5Refute.e30
#print axioms Strips11.M5Refute.every_var_on_cycle
#print axioms Strips11.M5Refute.preAt_plan4_one
#print axioms Strips11.M5Refute.wvar_i0
#print axioms Strips11.M5Refute.justR_i0
#print axioms Strips11.M5Refute.justR_i1
#print axioms Strips11.M5Refute.lev_i0
#print axioms Strips11.M5Refute.lev_i1
#print axioms Strips11.M5Refute.laps_plan4
#print axioms Strips11.M5Refute.ac_tradeoff_false
#print axioms Strips11.M5Refute.ac_rhs_is_zero
#print axioms Strips11.M5Refute.sharp_bound_of_write_bound

-- ACSplit.lean
#print axioms Strips11.ACSplit.wcount_compl
#print axioms Strips11.ACSplit.mem_of_reach_closed
#print axioms Strips11.ACSplit.justR_edge
#print axioms Strips11.ACSplit.rIter_edge
#print axioms Strips11.ACSplit.rIter_some_of_le
#print axioms Strips11.ACSplit.rIter_reach
#print axioms Strips11.ACSplit.cyc_of_rIter_eq
#print axioms Strips11.ACSplit.chainAt_var_eq
#print axioms Strips11.ACSplit.chainVars_eq
#print axioms Strips11.ACSplit.cyc_of_chainAt_eq
#print axioms Strips11.ACSplit.chainVars_nodup_of_acyc
#print axioms Strips11.ACSplit.laps_eq_zero_of_acyc
#print axioms Strips11.ACSplit.lev_le_nA
#print axioms Strips11.ACSplit.si_zero
#print axioms Strips11.ACSplit.si_succ
#print axioms Strips11.ACSplit.si_succ_eq_bind
#print axioms Strips11.ACSplit.si_mem
#print axioms Strips11.ACSplit.si_rank
#print axioms Strips11.ACSplit.orb_of_none
#print axioms Strips11.ACSplit.range_succ_eq_insert
#print axioms Strips11.ACSplit.zero_not_mem_image_succ
#print axioms Strips11.ACSplit.orb_of_some
#print axioms Strips11.ACSplit.si_add
#print axioms Strips11.ACSplit.mem_wsteps
#print axioms Strips11.ACSplit.card_last_le_one
#print axioms Strips11.ACSplit.card_repeats_le
#print axioms Strips11.ACSplit.writes_le_succ
#print axioms Strips11.ACSplit.writes_le_one
#print axioms Strips11.ACSplit.writes_le_orb
#print axioms Strips11.ACSplit.card_orbPairs
#print axioms Strips11.ACSplit.fst_orbPairs
#print axioms Strips11.ACSplit.snd_orbPairs
#print axioms Strips11.ACSplit.pairMap_spec
#print axioms Strips11.ACSplit.anc_of_mem_orbPairs
#print axioms Strips11.ACSplit.pairMap_snd_mem
#print axioms Strips11.ACSplit.pairMap_neq
#print axioms Strips11.ACSplit.si_step_ne
#print axioms Strips11.ACSplit.si_unique_step
#print axioms Strips11.ACSplit.pairMap_injOn
#print axioms Strips11.ACSplit.pairMap_mem_offDiag
#print axioms Strips11.ACSplit.anc_antisymm
#print axioms Strips11.ACSplit.two_mul_card_orbPairs_le
#print axioms Strips11.ACSplit.wcount_eq_sum_wsteps
#print axioms Strips11.ACSplit.cap_functional
#print axioms Strips11.ACSplit.validB_iff
#print axioms Strips11.ACSplit.solvesB_iff
#print axioms Strips11.ACSplit.not_solvesB
#print axioms Strips11.ACSplit.tcyc_of_two
#print axioms Strips11.ACSplit.mem_of_treach_closed
#print axioms Strips11.ACSplit.Witness5.plan_solvesB
#print axioms Strips11.ACSplit.Witness5.T_solves
#print axioms Strips11.ACSplit.Witness5.T_no_short
#print axioms Strips11.ACSplit.Witness5.T_minLen_ge
#print axioms Strips11.ACSplit.Witness5.T_minLen
#print axioms Strips11.ACSplit.Witness5.T_cyc1
#print axioms Strips11.ACSplit.Witness5.T_cyc2
#print axioms Strips11.ACSplit.Witness5.T_cyc3
#print axioms Strips11.ACSplit.Witness5.T_cyc4
#print axioms Strips11.ACSplit.Witness5.T_edge_out0
#print axioms Strips11.ACSplit.Witness5.T_edge_closed12
#print axioms Strips11.ACSplit.Witness5.T_acyc0
#print axioms Strips11.ACSplit.Witness5.A1_spec
#print axioms Strips11.ACSplit.Witness5.plan_wcount
#print axioms Strips11.ACSplit.Witness5.A1_card
#print axioms Strips11.ACSplit.Witness5.cap_taskBased_false
#print axioms Strips11.ACSplit.Witness6.plan_solvesB
#print axioms Strips11.ACSplit.Witness6.T_solves
#print axioms Strips11.ACSplit.Witness6.edge_1_2
#print axioms Strips11.ACSplit.Witness6.edge_2_1
#print axioms Strips11.ACSplit.Witness6.edge_4_5
#print axioms Strips11.ACSplit.Witness6.edge_5_4
#print axioms Strips11.ACSplit.Witness6.edge_0_5
#print axioms Strips11.ACSplit.Witness6.edge_4_0
#print axioms Strips11.ACSplit.Witness6.edge_3_2
#print axioms Strips11.ACSplit.Witness6.closed_12
#print axioms Strips11.ACSplit.Witness6.closed_123
#print axioms Strips11.ACSplit.Witness6.plan_cyc_1
#print axioms Strips11.ACSplit.Witness6.plan_cyc_2
#print axioms Strips11.ACSplit.Witness6.plan_cyc_4
#print axioms Strips11.ACSplit.Witness6.plan_cyc_5
#print axioms Strips11.ACSplit.Witness6.plan_cyc_0
#print axioms Strips11.ACSplit.Witness6.plan_acyc_3
#print axioms Strips11.ACSplit.Witness6.plan_f1
#print axioms Strips11.ACSplit.Witness6.plan_wcount
#print axioms Strips11.ACSplit.Witness6.A1_card
#print axioms Strips11.ACSplit.Witness6.cap_planBased_false

-- ACap.lean
#print axioms Strips11.ACap.mem_effVars
#print axioms Strips11.ACap.mem_acts_of_valid
#print axioms Strips11.ACap.step_action_mem
#print axioms Strips11.ACap.one_le_rho_wvar
#print axioms Strips11.ACap.mem_written
#print axioms Strips11.ACap.rho_lt_justR
#print axioms Strips11.ACap.rho_add_le_rIter
#print axioms Strips11.ACap.card_level_le_terminals_rank
#print axioms Strips11.ACap.length_le_sum_rho
#print axioms Strips11.ACap.minLen_le_sum_rank
#print axioms Strips11.ACap.dep_single
#print axioms Strips11.ACap.depReach_trans
#print axioms Strips11.ACap.depReach_refl
#print axioms Strips11.ACap.rhoStar_def
#print axioms Strips11.ACap.dep_no_cycle
#print axioms Strips11.ACap.rhoStar_ranked
#print axioms Strips11.ACap.ranked_of_acyclicD
#print axioms Strips11.ACap.dep_rank_lt
#print axioms Strips11.ACap.acyclicD_of_ranked
#print axioms Strips11.ACap.sum_rhoStar_le
#print axioms Strips11.ACap.exists_not_mem_effVars
#print axioms Strips11.ACap.card_effVars_le_pred
#print axioms Strips11.ACap.minLen_le_tri_of_acyclic
#print axioms Strips11.ACap.minLen_le_tri_of_acyclic'
#print axioms Strips11.ACap.minLen_le_pred_mul_of_acyclic

-- Abelian.lean
#print axioms Strips11.L6.not_commuting
#print axioms Strips11.L6.not_commuting_witness
#print axioms Strips11.L6.firing_can_disable
#print axioms Strips11.L6.gapTask_short
#print axioms Strips11.L6.gapTask_long
#print axioms Strips11.L6.length_not_determined
#print axioms Strips11.L6.deadTask_left
#print axioms Strips11.L6.deadTask_right
#print axioms Strips11.L6.dead_state_not_unique
#print axioms Strips11.L6.odTask_left
#print axioms Strips11.L6.odTask_right
#print axioms Strips11.L6.odometer_fails
#print axioms Strips11.L6.sat_step_iff
#print axioms Strips11.L6.goal_subset_effs
#print axioms Strips11.L6.card_unsat_le_length
#print axioms Strips11.L6.path6_relaxation_gap
#print axioms Strips11.L6.sum_flips
#print axioms Strips11.L6.odT_A
#print axioms Strips11.L6.odT_B
#print axioms Strips11.L6.odometer_fails_total

-- AcycBridge.lean
#print axioms Strips11.M8Acyc.exists_rank_of_causalOrder
#print axioms Strips11.M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder
#print axioms Strips11.M8Acyc.exists_plan_length_le_two_n_sq_of_injective_order

-- AcycCalib.lean
#print axioms Strips11.M1Acyc.actsN_forward
#print axioms Strips11.M1Acyc.depN_forward
#print axioms Strips11.M1Acyc.TN_causalOrder
#print axioms Strips11.M1Acyc.planN_valid
#print axioms Strips11.M1Acyc.planN_run
#print axioms Strips11.M1Acyc.planN_length
#print axioms Strips11.M1Acyc.planN_solves
#print axioms Strips11.M1Acyc.planN_writes
#print axioms Strips11.M1Acyc.planN_profile
#print axioms Strips11.M1Acyc.phi_init
#print axioms Strips11.M1Acyc.phi_tgt
#print axioms Strips11.M1Acyc.phi_lipschitz
#print axioms Strips11.M1Acyc.potential_le_length
#print axioms Strips11.M1Acyc.phi_le_length
#print axioms Strips11.M1Acyc.run_eq_tgt_of_solves
#print axioms Strips11.M1Acyc.minLenN_le
#print axioms Strips11.M1Acyc.minLenN_ge
#print axioms Strips11.M1Acyc.minLenN
#print axioms Strips11.M1Acyc.tri_attained
#print axioms Strips11.M1Acyc.two_n_sq_bound
#print axioms Strips11.M1Acyc.minLen_partial_goal
#print axioms Strips11.M1Acyc.phiP_init
#print axioms Strips11.M1Acyc.phiP_goal
#print axioms Strips11.M1Acyc.phiP_lipschitz
#print axioms Strips11.M1Acyc.minLen_partial_le
#print axioms Strips11.M1Acyc.minLen_partial_ge
#print axioms Strips11.M1Acyc.minLen_partial

-- Acyclic.lean
#print axioms Strips11.Witness.pot_update
#print axioms Strips11.Witness.pot_set_le
#print axioms Strips11.Witness.pot_set_eq
#print axioms Strips11.Witness.pot_clear_eq
#print axioms Strips11.Witness.pot_move_free
#print axioms Strips11.Witness.pot_move_same
#print axioms Strips11.Witness.pot_tgStep
#print axioms Strips11.Witness.tgRun_length_le_pot
#print axioms Strips11.Witness.pot_le
#print axioms Strips11.Witness.exists_plan_length_le_of_rank
#print axioms Strips11.Witness.exists_plan_length_le_two_n_sq

-- Barrier.lean
#print axioms Strips11.M4B.shaped2_up
#print axioms Strips11.M4B.shaped2_dn
#print axioms Strips11.M4B.shaped2_seedUp
#print axioms Strips11.M4B.shaped2_seedDn
#print axioms Strips11.M4B.shaped2_jumpUp
#print axioms Strips11.M4B.shaped2_jumpDn
#print axioms Strips11.M4B.allShaped2_upChain
#print axioms Strips11.M4B.allShaped2_dnChain
#print axioms Strips11.M4B.allShaped2_roundA0
#print axioms Strips11.M4B.allShaped2_roundB0
#print axioms Strips11.M4B.allShaped2_roundAj
#print axioms Strips11.M4B.allShaped2_roundBj
#print axioms Strips11.M4B.allShaped2_roundBj'
#print axioms Strips11.M4B.allShaped2_stages
#print axioms Strips11.M4B.allShaped2_plan
#print axioms Strips11.M4B.shaped2_of_mem_acts
#print axioms Strips11.M4B.zero_write_guard2
#print axioms Strips11.M4B.last_one_only
#print axioms Strips11.M4B.last_no_zero
#print axioms Strips11.M4B.pre_init
#print axioms Strips11.M4B.pre_step_true_lt
#print axioms Strips11.M4B.pre_step_true_eq
#print axioms Strips11.M4B.pre_step_false_ge
#print axioms Strips11.M4B.pre_step_false_eq
#print axioms Strips11.M4B.step_pre
#print axioms Strips11.M4B.last_stable
#print axioms Strips11.M4B.reach_pre
#print axioms Strips11.M4B.first_all_ones
#print axioms Strips11.M4B.goal_last
#print axioms Strips11.M4B.zeros_last
#print axioms Strips11.M4B.ones_append
#print axioms Strips11.M4B.ones_pos_of_run_true
#print axioms Strips11.M4B.exists_all_ones
#print axioms Strips11.M4B.valid_append_left
#print axioms Strips11.M4B.sum_ones_ge
#print axioms Strips11.M4B.minLen_ge_self

-- Basic.lean
#print axioms Strips11.Lit.twin_var
#print axioms Strips11.Lit.twin_val
#print axioms Strips11.Lit.twin_twin
#print axioms Strips11.Lit.twin_inj
#print axioms Strips11.Lit.twin_ne
#print axioms Strips11.Lit.ne_twin
#print axioms Strips11.State.set_same
#print axioms Strips11.State.set_other
#print axioms Strips11.State.sat_set
#print axioms Strips11.State.set_eq_self
#print axioms Strips11.Task.goal_consistent
#print axioms Strips11.Task.zero_plan_of_goal

-- Bellman.lean
#print axioms Strips11.Bellman.validB_iff
#print axioms Strips11.Bellman.advance_init
#print axioms Strips11.Bellman.advance_goal
#print axioms Strips11.Bellman.advance_acts
#print axioms Strips11.Bellman.advance_valid_iff
#print axioms Strips11.Bellman.solves_cons_iff
#print axioms Strips11.Bellman.solves_cons_of_advance
#print axioms Strips11.Bellman.solves_nil_iff
#print axioms Strips11.Bellman.minLen_eq_zero_iff
#print axioms Strips11.Bellman.minLen_le_zero_iff
#print axioms Strips11.Bellman.minLen_pos_iff
#print axioms Strips11.Bellman.minLen_le_one_add
#print axioms Strips11.Bellman.exists_minLen_eq_one_add
#print axioms Strips11.Bellman.minLen_eq_one_add_min
#print axioms Strips11.Bellman.minLen_le_succ_iff
#print axioms Strips11.Bellman.minLenE_coe_of_solvable
#print axioms Strips11.Bellman.minLenE_eq_top_iff
#print axioms Strips11.Bellman.minLenE_le_coe_iff
#print axioms Strips11.Bellman.minLenE_le_zero_iff
#print axioms Strips11.Bellman.minLenE_le_succ_iff
#print axioms Strips11.Bellman.bd_iff
#print axioms Strips11.Bellman.bd_iff_minLen
#print axioms Strips11.Bellman.bd_false_iff
#print axioms Strips11.Bellman.minLen_eq_of_bd
#print axioms Strips11.Bellman.valid_mono
#print axioms Strips11.Bellman.minLen_withActs_le
#print axioms Strips11.Bellman.demo_solvable
#print axioms Strips11.Bellman.demo_minLen

-- BeyondRing.lean
#print axioms Strips11.M5d.acts_eq
#print axioms Strips11.M5d.encv_lt
#print axioms Strips11.M5d.rho_init
#print axioms Strips11.M5d.rho_goal
#print axioms Strips11.M5d.rho_step
#print axioms Strips11.M5d.length_lower_aux
#print axioms Strips11.M5d.plan_valid
#print axioms Strips11.M5d.plan_goal
#print axioms Strips11.M5d.plan_solves
#print axioms Strips11.M5d.plan_len
#print axioms Strips11.M5d.T_solvable
#print axioms Strips11.M5d.T_minLen_le
#print axioms Strips11.M5d.T_minLen_ge
#print axioms Strips11.M5d.T_minLen
#print axioms Strips11.M5d.ringG_minLen
#print axioms Strips11.M5d.two_mul
#print axioms Strips11.M5d.gate_hypothesis_fails
#print axioms Strips11.M5d.law_value
#print axioms Strips11.M5c.acts_eq
#print axioms Strips11.M5c.encv_lt
#print axioms Strips11.M5c.rho_init
#print axioms Strips11.M5c.rho_goal
#print axioms Strips11.M5c.rho_step
#print axioms Strips11.M5c.length_lower_aux
#print axioms Strips11.M5c.plan_valid
#print axioms Strips11.M5c.plan_goal
#print axioms Strips11.M5c.plan_solves
#print axioms Strips11.M5c.plan_len
#print axioms Strips11.M5c.T_solvable
#print axioms Strips11.M5c.T_minLen_le
#print axioms Strips11.M5c.T_minLen_ge
#print axioms Strips11.M5c.T_minLen
#print axioms Strips11.M5c.ringG_minLen
#print axioms Strips11.M5c.two_mul
#print axioms Strips11.M5c.gate_hypothesis_fails
#print axioms Strips11.M5c.law_value
#print axioms Strips11.M5a.acts_eq
#print axioms Strips11.M5a.encv_lt
#print axioms Strips11.M5a.rho_init
#print axioms Strips11.M5a.rho_goal
#print axioms Strips11.M5a.rho_step
#print axioms Strips11.M5a.length_lower_aux
#print axioms Strips11.M5a.plan_valid
#print axioms Strips11.M5a.plan_goal
#print axioms Strips11.M5a.plan_solves
#print axioms Strips11.M5a.plan_len
#print axioms Strips11.M5a.T_solvable
#print axioms Strips11.M5a.T_minLen_le
#print axioms Strips11.M5a.T_minLen_ge
#print axioms Strips11.M5a.T_minLen
#print axioms Strips11.M5a.ringG_minLen
#print axioms Strips11.M5a.two_mul
#print axioms Strips11.M5a.gate_hypothesis_fails
#print axioms Strips11.M5a.law_value
#print axioms Strips11.M5b.acts_eq
#print axioms Strips11.M5b.encv_lt
#print axioms Strips11.M5b.rho_init
#print axioms Strips11.M5b.rho_goal
#print axioms Strips11.M5b.rho_step
#print axioms Strips11.M5b.length_lower_aux
#print axioms Strips11.M5b.plan_valid
#print axioms Strips11.M5b.plan_goal
#print axioms Strips11.M5b.plan_solves
#print axioms Strips11.M5b.plan_len
#print axioms Strips11.M5b.T_solvable
#print axioms Strips11.M5b.T_minLen_le
#print axioms Strips11.M5b.T_minLen_ge
#print axioms Strips11.M5b.T_minLen
#print axioms Strips11.M5b.ringG_minLen
#print axioms Strips11.M5b.two_mul
#print axioms Strips11.M5b.gate_hypothesis_fails
#print axioms Strips11.M5b.law_value
#print axioms Strips11.not_class_law_free_four
#print axioms Strips11.not_class_law_free_five
#print axioms Strips11.not_class_law_free_six
#print axioms Strips11.not_class_law_free_seven

-- BidirRich.lean
#print axioms Strips11.BidirRich.set_set
#print axioms Strips11.BidirRich.card_halves
#print axioms Strips11.BidirRich.two_mul_card
#print axioms Strips11.BidirRich.card_coord
#print axioms Strips11.BidirRich.card_two
#print axioms Strips11.BidirRich.card_three
#print axioms Strips11.BidirRich.posn_step_le
#print axioms Strips11.BidirRich.posn_pair_consec
#print axioms Strips11.BidirRich.state_eq_of_posn_eq
#print axioms Strips11.BidirRich.pair_aligned
#print axioms Strips11.BidirRich.pair_crossed_false
#print axioms Strips11.BidirRich.no_rich_enum
#print axioms Strips11.BidirRich.not_rich_of_minLen_top
#print axioms Strips11.BidirRich.minLen_le_of_rich
#print axioms Strips11.BidirRich.rich_count_contradiction
#print axioms Strips11.BidirRich.N4_rich_and_extremal

-- Bipolar.lean
#print axioms Strips11.Bip.run_take_apply_of_no_write
#print axioms Strips11.Bip.stretch_bound
#print axioms Strips11.Bip.two_le_filter_of_block
#print axioms Strips11.Bip.filtered_le_card
#print axioms Strips11.Bip.distinct_of_shortest
#print axioms Strips11.Bip.inj_nat_of_inj_fin
#print axioms Strips11.Bip.count_aux
#print axioms Strips11.Bip.writes_le_one_of_unipolar
#print axioms Strips11.Bip.minLen_succ_le_of_sets
#print axioms Strips11.Bip.mem_unipolarSet_iff
#print axioms Strips11.Bip.mem_bipolarSet_iff
#print axioms Strips11.Bip.mem_unipolar_union
#print axioms Strips11.Bip.card_unipolar_add_bipolar
#print axioms Strips11.Bip.minLen_succ_le
#print axioms Strips11.Bip.minLen_le_pow_bipolar
#print axioms Strips11.Bip.minLen_le_of_no_bipolar
#print axioms Strips11.Bip.minLen_le_quadratic_of_few_bipolar
#print axioms Strips11.Bip.chainTask_unipolar
#print axioms Strips11.Bip.bipolarSet_chainTask
#print axioms Strips11.Bip.bound_sharp_at_zero

-- BlockDict.lean
#print axioms Strips11.BlockDict.mem_preLit
#print axioms Strips11.BlockDict.preLit_mem_of_mem_acts
#print axioms Strips11.BlockDict.exists_act_of_mem_preLit
#print axioms Strips11.BlockDict.mem_acts_iff_preLit
#print axioms Strips11.BlockDict.mem_acts_ofPre
#print axioms Strips11.BlockDict.preLit_ofPre
#print axioms Strips11.BlockDict.task_mk_ext
#print axioms Strips11.BlockDict.ofPre_preLit
#print axioms Strips11.BlockDict.ext_preLit
#print axioms Strips11.BlockDict.enabled_iff_acts
#print axioms Strips11.BlockDict.not_enabled_iff_blocked
#print axioms Strips11.BlockDict.mem_blockLits
#print axioms Strips11.BlockDict.blocked_iff_lits
#print axioms Strips11.BlockDict.mem_src0
#print axioms Strips11.BlockDict.mem_src1
#print axioms Strips11.BlockDict.blocked_iff_vars
#print axioms Strips11.BlockDict.exists_blocked_iff_disjoint
#print axioms Strips11.BlockDict.agrees_blockCfg_iff
#print axioms Strips11.BlockDict.blocked_mem_sub
#print axioms Strips11.BlockDict.exists_cfg_of_blocked
#print axioms Strips11.BlockDict.agrees_iff_cfgLits
#print axioms Strips11.BlockDict.exists_task_blocking
#print axioms Strips11.BlockDict.exists_task_digraph
#print axioms Strips11.BlockDict.togStep_def
#print axioms Strips11.BlockDict.step_eq_togStep
#print axioms Strips11.BlockDict.togRun_append
#print axioms Strips11.BlockDict.togValid_append
#print axioms Strips11.BlockDict.exists_plan_of_tog
#print axioms Strips11.BlockDict.tog_of_plan
#print axioms Strips11.BlockDict.solvable_iff_exists_tog
#print axioms Strips11.BlockDict.minLen_le_of_tog
#print axioms Strips11.BlockDict.exists_tog_of_minLen
#print axioms Strips11.BlockDict.minLen_isLeast_tog
#print axioms Strips11.BlockDict.togValid_prefix
#print axioms Strips11.BlockDict.exists_tog_le_two_pow_sub_one
#print axioms Strips11.BlockDict.edge_iff_acts
#print axioms Strips11.BlockDict.reach_iff_exists_tog
#print axioms Strips11.BlockDict.togValid_mono
#print axioms Strips11.BlockDict.preLit_subset_iff_acts_subset
#print axioms Strips11.BlockDict.minLen_le_of_preLit_subset

-- BlockEven.lean
#print axioms Strips11.BlockEven.xt_of_lt
#print axioms Strips11.BlockEven.xt_pre
#print axioms Strips11.BlockEven.xt_step_same
#print axioms Strips11.BlockEven.xt_step_ne
#print axioms Strips11.BlockEven.xt_run_value
#print axioms Strips11.BlockEven.xt_run_const
#print axioms Strips11.BlockEven.exists_write_of_ne
#print axioms Strips11.BlockEven.exists_true_write
#print axioms Strips11.BlockEven.exists_false_write
#print axioms Strips11.BlockEven.xt_step_other
#print axioms Strips11.BlockEven.valid_append
#print axioms Strips11.BlockEven.one_guard_cases
#print axioms Strips11.BlockEven.zero_guard_cases
#print axioms Strips11.BlockEven.one_at_m_guard
#print axioms Strips11.BlockEven.zero_at_m2_guard
#print axioms Strips11.BlockEven.zero_at_m1_guard
#print axioms Strips11.BlockEven.one_at_m1_guard
#print axioms Strips11.BlockEven.exists_first
#print axioms Strips11.BlockEven.append_of_mem
#print axioms Strips11.BlockEven.run_cons_split
#print axioms Strips11.BlockEven.run_split
#print axioms Strips11.BlockEven.valid_take
#print axioms Strips11.BlockEven.core
#print axioms Strips11.BlockEven.exists_last
#print axioms Strips11.BlockEven.exists_write_end_value
#print axioms Strips11.BlockEven.no_write_of_end
#print axioms Strips11.BlockEven.block_even_general
#print axioms Strips11.BlockEven.block_even
#print axioms Strips11.BlockEven.last_one_write_even
#print axioms Strips11.BlockEven.last_zero_m1_after_writes_m
#print axioms Strips11.BlockEven.last_zero_m1_guard_general

-- Bounds.lean
#print axioms Strips11.Bounds.mem_supp
#print axioms Strips11.Bounds.holds_ne
#print axioms Strips11.Bounds.supp_set
#print axioms Strips11.Bounds.supp_clear
#print axioms Strips11.Bounds.supp_set_of_mem
#print axioms Strips11.Bounds.tcount_set_free
#print axioms Strips11.Bounds.tcount_set_of_mem
#print axioms Strips11.Bounds.tcount_clear_of_mem
#print axioms Strips11.Bounds.tcount_clear_of_eq_none
#print axioms Strips11.Bounds.tcount_step
#print axioms Strips11.Bounds.tcount_run
#print axioms Strips11.Bounds.tcount_regress_le
#print axioms Strips11.Bounds.stepRel_of_tgStep
#print axioms Strips11.Bounds.exists_run_of_chain
#print axioms Strips11.Bounds.exists_repeat
#print axioms Strips11.Bounds.isChain_splice
#print axioms Strips11.Bounds.exists_chain_of_run
#print axioms Strips11.Bounds.exists_nodup_chain
#print axioms Strips11.Bounds.enc_apply_of_lt
#print axioms Strips11.Bounds.exists_enc_index
#print axioms Strips11.Bounds.enc_ne_of_not_mem
#print axioms Strips11.Bounds.enc_injective
#print axioms Strips11.Bounds.card_cfg_le
#print axioms Strips11.Bounds.supp_goalCfg
#print axioms Strips11.Bounds.tcount_goalCfg
#print axioms Strips11.Bounds.tcount_chain_le_last
#print axioms Strips11.Bounds.minLen_le_pow_goal_card
#print axioms Strips11.Bounds.run_append
#print axioms Strips11.Bounds.valid_append
#print axioms Strips11.Bounds.minLen_le_two_pow
#print axioms Strips11.Bounds.minLen_le_two_n_add_one
#print axioms Strips11.Bounds.exists_poly_of_goal_card_le
#print axioms Strips11.Bounds.inNP_of_goal_card_le
#print axioms Strips11.Bounds.plan_length_eq_sum_writes
#print axioms Strips11.Bounds.writes_le_length
#print axioms Strips11.Bounds.exists_writes_mul_ge
#print axioms Strips11.Bounds.minLen_eq_zero_iff
#print axioms Strips11.Bounds.exists_shorter_of_run_eq
#print axioms Strips11.Bounds.shortest_plan_no_noop
#print axioms Strips11.Bounds.valid_restrictTask_iff
#print axioms Strips11.Bounds.minLen_le_of_repair
#print axioms Strips11.Bounds.minLen_le_succ_of_usable_producer
#print axioms Strips11.Bounds.minLen_le_of_GRrep
#print axioms Strips11.Bounds.polyPlans_of_GRrep
#print axioms Strips11.Bounds.inNP_of_GRrep

-- C1Refute.lean
#print axioms Strips11.C1Refute.encv_lt
#print axioms Strips11.C1Refute.rho_init
#print axioms Strips11.C1Refute.rho_goal
#print axioms Strips11.C1Refute.rho_step
#print axioms Strips11.C1Refute.length_lower_aux
#print axioms Strips11.C1Refute.plan_valid
#print axioms Strips11.C1Refute.plan_goal
#print axioms Strips11.C1Refute.plan_solves
#print axioms Strips11.C1Refute.plan_len
#print axioms Strips11.C1Refute.T_solvable
#print axioms Strips11.C1Refute.T_minLen_le
#print axioms Strips11.C1Refute.T_minLen_ge
#print axioms Strips11.C1Refute.T_minLen
#print axioms Strips11.C1Refute.plan_shortest
#print axioms Strips11.C1Refute.closedTrack_edges
#print axioms Strips11.C1Refute.closedTrack_reads
#print axioms Strips11.C1Refute.closedTrack_T
#print axioms Strips11.C1Refute.plan_wcnt
#print axioms Strips11.C1Refute.plan_wcnt_two
#print axioms Strips11.C1Refute.c1_false

-- Canonical.lean
#print axioms Strips11.Witness.extState_allFalse
#print axioms Strips11.Witness.isPoly_shift
#print axioms Strips11.Witness.noFlipZeroTotalBound_of_polyPlans
#print axioms Strips11.Witness.polyPlans_of_noFlipZeroTotalBound
#print axioms Strips11.Witness.polyPlans_iff_noFlipZeroTotalBound
#print axioms Strips11.Witness.relocCount_eq_length_canonical
#print axioms Strips11.Witness.canonicalRelocBound_of_polyReloc
#print axioms Strips11.Witness.polyReloc_of_canonicalRelocBound
#print axioms Strips11.Witness.polyReloc_iff_canonicalRelocBound

-- Cert.lean
#print axioms Strips11.Cert.run_append
#print axioms Strips11.Cert.valid_append
#print axioms Strips11.Cert.valid_singleton
#print axioms Strips11.Cert.reach_init
#print axioms Strips11.Cert.reach_step
#print axioms Strips11.Cert.closed_contains_run
#print axioms Strips11.Cert.closed_contains_reach
#print axioms Strips11.Cert.closed_sound
#print axioms Strips11.Cert.mem_blockActs
#print axioms Strips11.Cert.hasFalse_init
#print axioms Strips11.Cert.hasFalse_step
#print axioms Strips11.Cert.allTrue_not_hasFalse
#print axioms Strips11.Cert.blockTask_unsolvable
#print axioms Strips11.Cert.reach_of_finset_len
#print axioms Strips11.Cert.reach_of_finset
#print axioms Strips11.Cert.blockTask_reach
#print axioms Strips11.Cert.step_ne_allTrue
#print axioms Strips11.Cert.closed_erase_allTrue
#print axioms Strips11.Cert.card_erase_allTrue
#print axioms Strips11.Cert.blockTask_certificate_size
#print axioms Strips11.Cert.blockTask_no_small_certificate
#print axioms Strips11.Cert.card_goal_blockTask
#print axioms Strips11.Cert.card_lit_fin
#print axioms Strips11.Cert.card_action_fin
#print axioms Strips11.Cert.card_blockActs_le
#print axioms Strips11.Cert.exists_other
#print axioms Strips11.Cert.producible_not_sufficient
#print axioms Strips11.Cert.barrier_sound
#print axioms Strips11.Cert.barrier_blockTask
#print axioms Strips11.Cert.certificate_formats_separated
#print axioms Strips11.Cert.trueCount_step_le
#print axioms Strips11.Cert.trueCount_run_le
#print axioms Strips11.Cert.valid_congr_acts
#print axioms Strips11.Cert.reach_blockTaskP_iff
#print axioms Strips11.Cert.blockTaskP_plan
#print axioms Strips11.Cert.blockTaskP_plan_length
#print axioms Strips11.Cert.plan_shorter_than_reachability

-- Cert6Two.lean
#print axioms Strips11.Cert6Two.encv_lt
#print axioms Strips11.Cert6Two.rho_init
#print axioms Strips11.Cert6Two.rho_goal
#print axioms Strips11.Cert6Two.rho_step
#print axioms Strips11.Cert6Two.length_lower_aux
#print axioms Strips11.Cert6Two.plan_solves
#print axioms Strips11.Cert6Two.plan_len
#print axioms Strips11.Cert6Two.T_solvable
#print axioms Strips11.Cert6Two.T_minLen_le
#print axioms Strips11.Cert6Two.T_minLen_ge
#print axioms Strips11.Cert6Two.T_minLen
#print axioms Strips11.Cert6Two.T_goal_card
#print axioms Strips11.Cert6Two.T_n
#print axioms Strips11.Cert6Two.T_gt_half_square
#print axioms Strips11.Cert6Two.T_gt_three_n
#print axioms Strips11.Cert6Two.refute_two_goal_linear
#print axioms Strips11.Cert6Two.refute_two_goal_half_square

-- Cert8Two.lean
#print axioms Strips11.Cert8Two.encv_lt
#print axioms Strips11.Cert8Two.rho_init
#print axioms Strips11.Cert8Two.rho_goal
#print axioms Strips11.Cert8Two.rho_step
#print axioms Strips11.Cert8Two.length_lower_aux
#print axioms Strips11.Cert8Two.plan_solves
#print axioms Strips11.Cert8Two.plan_len
#print axioms Strips11.Cert8Two.T_solvable
#print axioms Strips11.Cert8Two.T_minLen_le
#print axioms Strips11.Cert8Two.T_minLen_ge
#print axioms Strips11.Cert8Two.T_minLen
#print axioms Strips11.Cert8Two.T_goal_card
#print axioms Strips11.Cert8Two.T_n
#print axioms Strips11.Cert8Two.T_gt_three_n
#print axioms Strips11.Cert8Two.refute_two_goal_linear

-- Cert8b.lean
#print axioms Strips11.Cert8b.encv_lt
#print axioms Strips11.Cert8b.rho_init
#print axioms Strips11.Cert8b.rho_goal
#print axioms Strips11.Cert8b.rho_step
#print axioms Strips11.Cert8b.length_lower_aux
#print axioms Strips11.Cert8b.plan_solves
#print axioms Strips11.Cert8b.plan_len
#print axioms Strips11.Cert8b.T_solvable
#print axioms Strips11.Cert8b.T_minLen_le
#print axioms Strips11.Cert8b.T_minLen_ge
#print axioms Strips11.Cert8b.T_minLen
#print axioms Strips11.Cert8b.T_goal_card

-- Cert8bOneClass.lean
#print axioms Strips11.Cert8bOC.dep_0_6
#print axioms Strips11.Cert8bOC.dep_0_3
#print axioms Strips11.Cert8bOC.dep_1_2
#print axioms Strips11.Cert8bOC.dep_2_0
#print axioms Strips11.Cert8bOC.dep_3_1
#print axioms Strips11.Cert8bOC.dep_3_4
#print axioms Strips11.Cert8bOC.dep_3_7
#print axioms Strips11.Cert8bOC.dep_4_2
#print axioms Strips11.Cert8bOC.dep_4_5
#print axioms Strips11.Cert8bOC.dep_5_4
#print axioms Strips11.Cert8bOC.dep_6_2
#print axioms Strips11.Cert8bOC.dep_7_0
#print axioms Strips11.Cert8bOC.to_zero
#print axioms Strips11.Cert8bOC.from_zero
#print axioms Strips11.Cert8bOC.T_oneClass

-- CertChain.lean
#print axioms Strips11.M1Cert.valid_of_applies
#print axioms Strips11.M1Cert.applies_of_valid
#print axioms Strips11.M1Cert.cert_sound
#print axioms Strips11.M1Cert.cert_complete
#print axioms Strips11.M1Cert.solve_of_cert
#print axioms Strips11.M1Cert.cert_of_solve
#print axioms Strips11.M1Cert.minLen_le_certMinLen
#print axioms Strips11.M1Cert.certMinLen_le_minLen
#print axioms Strips11.M1Cert.minLen_eq_certMinLen
#print axioms Strips11.M1Cert.polyCert_iff_polyPlans

-- ChainAny.lean
#print axioms Strips11.M6Any.chain_of_shortest
#print axioms Strips11.M6Any.length_le_of_shortest_cheap
#print axioms Strips11.M6Any.minLen_le_of_exists_cheap
#print axioms Strips11.M6Any.minLen_le_n_mul_succ_of_exists_two
#print axioms Strips11.M6Any.minLen_le_n_mul_succ_of_all_two

-- ChainClass.lean
#print axioms Strips11.ChainClass.reach_all_of_chain
#print axioms Strips11.ChainClass.oneClass_of_chain

-- ChainCount.lean
#print axioms Strips11.ChainCount.dif_le_one
#print axioms Strips11.ChainCount.dif_of_eq
#print axioms Strips11.ChainCount.dif_of_ne
#print axioms Strips11.ChainCount.chg_zero
#print axioms Strips11.ChainCount.wcv_zero
#print axioms Strips11.ChainCount.chg_le_wcv
#print axioms Strips11.ChainCount.sum_indicator_le_one
#print axioms Strips11.ChainCount.sum_wcv_le_length
#print axioms Strips11.ChainCount.step_key
#print axioms Strips11.ChainCount.pair_aux
#print axioms Strips11.ChainCount.count_pair
#print axioms Strips11.ChainCount.chain_bound
#print axioms Strips11.ChainCount.ringT_copy_chain
#print axioms Strips11.ChainCount.ringT_lower_any
#print axioms Strips11.ChainCount.ringT_minLen_second
#print axioms Strips11.ChainCount.ringT_lower_second
#print axioms Strips11.ChainCount.minLen_chain_lower
#print axioms Strips11.ChainCount.chain_one_class
#print axioms Strips11.ChainCount.chain_edges_le
#print axioms Strips11.ChainCount.cap_arith
#print axioms Strips11.ChainCount.chain_bound_cap
#print axioms Strips11.ChainCount.chain_method_ceiling
#print axioms Strips11.ChainCount.no_chain_certifies_P8
#print axioms Strips11.ChainCount.no_chain_certifies_closedTrack8
#print axioms Strips11.ChainCount.ringT_goal_alternates
#print axioms Strips11.ChainCount.ringT_lower_third
#print axioms Strips11.ChainCount.ringT_one_class
#print axioms Strips11.ChainCount.Weaken.T3_init_agrees
#print axioms Strips11.ChainCount.Weaken.T3_valid
#print axioms Strips11.ChainCount.Weaken.T3_solves
#print axioms Strips11.ChainCount.Weaken.T3_violates
#print axioms Strips11.ChainCount.Weaken.a5_not_copy

-- ChainFamily.lean
#print axioms Strips11.Witness.nxt_val_of_ne
#print axioms Strips11.Witness.nxt_val_of_eq
#print axioms Strips11.Witness.mem_chainTask_acts
#print axioms Strips11.Witness.chainAct_apply
#print axioms Strips11.Witness.lit_false_eq
#print axioms Strips11.Witness.chainTask_seed
#print axioms Strips11.Witness.chainTask_reach_aux
#print axioms Strips11.Witness.chainTask_reach_goal
#print axioms Strips11.Witness.chainTask_solvable
#print axioms Strips11.Witness.chainRho_true
#print axioms Strips11.Witness.chainRho_goal
#print axioms Strips11.Witness.chainRho_false
#print axioms Strips11.Witness.chainRho_init
#print axioms Strips11.Witness.chainRho_step
#print axioms Strips11.Witness.chainTask_minLen
#print axioms Strips11.Witness.chainTask_effectsDetermined
#print axioms Strips11.Witness.chainTask_detEffect

-- ChainNoWaste.lean
#print axioms Strips11.M8Chain.agreeOff_refl
#print axioms Strips11.M8Chain.agreeOff_symm
#print axioms Strips11.M8Chain.agreeOff_step
#print axioms Strips11.M8Chain.step_congr
#print axioms Strips11.M8Chain.agreeOff_run
#print axioms Strips11.M8Chain.noReadIn_append
#print axioms Strips11.M8Chain.noWriteIn_append
#print axioms Strips11.M8Chain.valid_of_agree
#print axioms Strips11.M8Chain.valid_shift
#print axioms Strips11.M8Chain.run_shift
#print axioms Strips11.M8Chain.exists_split_first
#print axioms Strips11.M8Chain.run_apply_of_nowrite
#print axioms Strips11.M8Chain.exists_shorter_of_gap
#print axioms Strips11.M8Chain.noWriteIn_left
#print axioms Strips11.M8Chain.noReadIn_left
#print axioms Strips11.M8Chain.exists_shorter_of_notgoallit
#print axioms Strips11.M8Chain.nowaste
#print axioms Strips11.M8Chain.take_append_getElem_drop
#print axioms Strips11.M8Chain.nowaste_at
#print axioms Strips11.M8Chain.no_later_write_of_unread

-- ChainProfile.lean
#print axioms Strips11.M7Profile.succ_ne
#print axioms Strips11.M7Profile.succ_pre
#print axioms Strips11.M7Profile.succ_inj
#print axioms Strips11.M7Profile.pre_eq_iff_eff_eq_succ
#print axioms Strips11.M7Profile.exists_shortest_chain
#print axioms Strips11.M7Profile.mod_add_dist
#print axioms Strips11.M7Profile.succ_iterate_val
#print axioms Strips11.M7Profile.exists_iterate_eq
#print axioms Strips11.M7Profile.wcnt_iterate
#print axioms Strips11.M7Profile.length_le_of_wcnt_le
#print axioms Strips11.M7Profile.exists_plan_le_sq_add_of_wcnt_two

-- Charge.lean
#print axioms Strips11.M8Charge.edge_on_cycle
#print axioms Strips11.M8Charge.traversal_count_eq_length
#print axioms Strips11.M8Charge.same_action_needs_effect_write
#print axioms Strips11.M8Charge.G4.dep_0_1
#print axioms Strips11.M8Charge.G4.dep_1_2
#print axioms Strips11.M8Charge.G4.dep_2_3
#print axioms Strips11.M8Charge.G4.dep_3_4
#print axioms Strips11.M8Charge.G4.dep_4_0
#print axioms Strips11.M8Charge.G4.tg_1_0
#print axioms Strips11.M8Charge.G4.tg_2_1
#print axioms Strips11.M8Charge.G4.tg_3_2
#print axioms Strips11.M8Charge.G4.tg_4_3
#print axioms Strips11.M8Charge.G4.tg_0_4
#print axioms Strips11.M8Charge.G4.rho_goal
#print axioms Strips11.M8Charge.G4.gtList_complete
#print axioms Strips11.M8Charge.G4.gtList_edges
#print axioms Strips11.M8Charge.G4.strongDep_gateT4
#print axioms Strips11.M8Charge.G4.rho_step_aux
#print axioms Strips11.M8Charge.G4.rho_step
#print axioms Strips11.M8Charge.G4.length_lower_aux
#print axioms Strips11.M8Charge.G4.planL_solves
#print axioms Strips11.M8Charge.G4.planL_length
#print axioms Strips11.M8Charge.G4.rho_init
#print axioms Strips11.M8Charge.G4.minLen_ge
#print axioms Strips11.M8Charge.G4.minLen_le
#print axioms Strips11.M8Charge.G4.minLen_eq
#print axioms Strips11.M8Charge.G4.gate_positions
#print axioms Strips11.M8Charge.G4.middle_step_writes_one
#print axioms Strips11.M8Charge.G4.gate_guard_holds_both
#print axioms Strips11.M8Charge.G4.gate_traversals_write_both
#print axioms Strips11.M8Charge.G6.dep_0_1
#print axioms Strips11.M8Charge.G6.dep_1_2
#print axioms Strips11.M8Charge.G6.dep_2_3
#print axioms Strips11.M8Charge.G6.dep_3_4
#print axioms Strips11.M8Charge.G6.dep_4_5
#print axioms Strips11.M8Charge.G6.dep_5_6
#print axioms Strips11.M8Charge.G6.dep_6_0
#print axioms Strips11.M8Charge.G6.tg_1_0
#print axioms Strips11.M8Charge.G6.tg_2_1
#print axioms Strips11.M8Charge.G6.tg_3_2
#print axioms Strips11.M8Charge.G6.tg_4_3
#print axioms Strips11.M8Charge.G6.tg_5_4
#print axioms Strips11.M8Charge.G6.tg_6_5
#print axioms Strips11.M8Charge.G6.tg_0_6
#print axioms Strips11.M8Charge.G6.rho_goal
#print axioms Strips11.M8Charge.G6.gtList_complete
#print axioms Strips11.M8Charge.G6.gtList_edges
#print axioms Strips11.M8Charge.G6.strongDep_gateT6
#print axioms Strips11.M8Charge.G6.rho_step_aux
#print axioms Strips11.M8Charge.G6.rho_step
#print axioms Strips11.M8Charge.G6.length_lower_aux
#print axioms Strips11.M8Charge.G6.planL_solves
#print axioms Strips11.M8Charge.G6.planL_length
#print axioms Strips11.M8Charge.G6.rho_init
#print axioms Strips11.M8Charge.G6.minLen_ge
#print axioms Strips11.M8Charge.G6.minLen_le
#print axioms Strips11.M8Charge.G6.minLen_eq
#print axioms Strips11.M8Charge.G6.gate_positions
#print axioms Strips11.M8Charge.G6.no_repreparation
#print axioms Strips11.M8Charge.P6.planL_solves
#print axioms Strips11.M8Charge.P6.planL_length
#print axioms Strips11.M8Charge.P6.planL_shortest
#print axioms Strips11.M8Charge.P6.writes_two_eq_ten
#print axioms Strips11.M8Charge.P6.mult_four_two

-- Chip.lean
#print axioms Strips11.M4Chip.prv_val
#print axioms Strips11.M4Chip.nxt_inj
#print axioms Strips11.M4Chip.nxt_ne_self
#print axioms Strips11.M4Chip.nxt_prv
#print axioms Strips11.M4Chip.prv_nxt
#print axioms Strips11.M4Chip.prv_ne_self
#print axioms Strips11.M4Chip.nxt_eq_iff
#print axioms Strips11.M4Chip.prv_eq_iff
#print axioms Strips11.M4Chip.state_set_apply
#print axioms Strips11.M4Chip.not_xor3
#print axioms Strips11.M4Chip.xor_not3
#print axioms Strips11.M4Chip.togRun_nil
#print axioms Strips11.M4Chip.togRun_cons
#print axioms Strips11.M4Chip.togRun_append
#print axioms Strips11.M4Chip.togValid_append
#print axioms Strips11.M4Chip.togValid_of_append
#print axioms Strips11.M4Chip.chipRun_nil
#print axioms Strips11.M4Chip.chipRun_cons
#print axioms Strips11.M4Chip.chipRun_append
#print axioms Strips11.M4Chip.chipValid_append
#print axioms Strips11.M4Chip.chipValid_of_append
#print axioms Strips11.M4Chip.defect_togStep
#print axioms Strips11.M4Chip.chipStep_apply
#print axioms Strips11.M4Chip.chipStep_defect
#print axioms Strips11.M4Chip.chip_valid_iff_toggle
#print axioms Strips11.M4Chip.chipRun_defect
#print axioms Strips11.M4Chip.chip_shortest_iff_toggle
#print axioms Strips11.M4Chip.defect_neg
#print axioms Strips11.M4Chip.neg_ne
#print axioms Strips11.M4Chip.writesB_eq
#print axioms Strips11.M4Chip.wcnt_eq_kcount
#print axioms Strips11.M4Chip.noOpFree_head
#print axioms Strips11.M4Chip.noOpFree_tail
#print axioms Strips11.M4Chip.set_congr
#print axioms Strips11.M4Chip.xor_eq_split
#print axioms Strips11.M4Chip.step_eq_togStep
#print axioms Strips11.M4Chip.bij_plan_chip
#print axioms Strips11.M4Chip.mkAct_mem
#print axioms Strips11.M4Chip.mkAct_pre
#print axioms Strips11.M4Chip.mkActs_spec
#print axioms Strips11.M4Chip.chip_seq_two_way
#print axioms Strips11.M4Chip.bij_shortest_plan_chip
#print axioms Strips11.M4Chip.chipCycle_iff_toggle
#print axioms Strips11.M4Chip.chipCycle_set
#print axioms Strips11.M4Chip.xor_cross
#print axioms Strips11.M4Chip.xor_eq_false_iff
#print axioms Strips11.M4Chip.xor_eq_true_iff
#print axioms Strips11.M4Chip.bool_const_of_nxt
#print axioms Strips11.M4Chip.defect_eq_iff
#print axioms Strips11.Gauge2.neg_z2
#print axioms Strips11.Gauge2.z2_ne_o2
#print axioms Strips11.Gauge2.same_chip_config
#print axioms Strips11.Gauge2.chip_empty
#print axioms Strips11.Gauge2.gauge_obstruction

-- ChipCover.lean
#print axioms Strips11.ChipCycle.defect_togStep
#print axioms Strips11.ChipCycle.defect_togStep_eq_or
#print axioms Strips11.ChipCycle.Awit_eq
#print axioms Strips11.ChipCycle.Bwit_eq
#print axioms Strips11.ChipCycle.chip_wit_short
#print axioms Strips11.ChipCycle.chip_wit_not_zero
#print axioms Strips11.ChipCycle.tog_wit_not_one
#print axioms Strips11.ChipCycle.tog_wit_two
#print axioms Strips11.ChipCycle.recoding_not_exact
#print axioms Strips11.ChipCycle.chip_minLen_one
#print axioms Strips11.ChipCycle.toggle_minLen_ge_two
#print axioms Strips11.defect_not
#print axioms Strips11.defectSet_not

-- ChipCycle.lean
#print axioms Strips11.ChipCycle.nxt_val
#print axioms Strips11.ChipCycle.nxt_ne
#print axioms Strips11.ChipCycle.nxt_val_of_lt
#print axioms Strips11.ChipCycle.nxt_val_of_last
#print axioms Strips11.ChipCycle.Phi_erase
#print axioms Strips11.ChipCycle.Phi_step
#print axioms Strips11.ChipCycle.map_sum_add
#print axioms Strips11.ChipCycle.Phi_telescope
#print axioms Strips11.ChipCycle.st_nil
#print axioms Strips11.ChipCycle.map_congr_pt
#print axioms Strips11.ChipCycle.map_sum_mul_left
#print axioms Strips11.ChipCycle.sum_map_ite_mul
#print axioms Strips11.ChipCycle.st_snd_sub
#print axioms Strips11.ChipCycle.dPhi_Ind
#print axioms Strips11.ChipCycle.Ind_diff
#print axioms Strips11.ChipCycle.ind_last
#print axioms Strips11.ChipCycle.annT_step
#print axioms Strips11.ChipCycle.annT_last
#print axioms Strips11.ChipCycle.card_step
#print axioms Strips11.ChipCycle.card_ann
#print axioms Strips11.ChipCycle.key_identity

-- ChipExact.lean
#print axioms Strips11.M6Exact.bitZ_true
#print axioms Strips11.M6Exact.bitZ_false
#print axioms Strips11.M6Exact.bitZ_nonneg
#print axioms Strips11.M6Exact.bitZ_le_one
#print axioms Strips11.M6Exact.bitZ_not
#print axioms Strips11.M6Exact.bitZ_eq_one_iff
#print axioms Strips11.M6Exact.bitZ_eq_zero_iff
#print axioms Strips11.M6Exact.bitZ_eq
#print axioms Strips11.M6Exact.annZ_nonneg
#print axioms Strips11.M6Exact.annZ_eq
#print axioms Strips11.M6Exact.kcount_nil
#print axioms Strips11.M6Exact.kcount_single
#print axioms Strips11.M6Exact.kcount_single_Z
#print axioms Strips11.M6Exact.kcount_cons
#print axioms Strips11.M6Exact.kcount_append
#print axioms Strips11.M6Exact.kcount_single_prv_Z
#print axioms Strips11.M6Exact.kcount_cons_Z
#print axioms Strips11.M6Exact.kcount_cons_prv_Z
#print axioms Strips11.M6Exact.xcount_nil
#print axioms Strips11.M6Exact.xcount_cons
#print axioms Strips11.M6Exact.xcount_cons_Z
#print axioms Strips11.M6Exact.xcount_append
#print axioms Strips11.M6Exact.balance_step
#print axioms Strips11.M6Exact.bitZ_chipRun_eq
#print axioms Strips11.M6Exact.balance_law
#print axioms Strips11.M6Exact.sum_prv
#print axioms Strips11.M6Exact.sum_nxt
#print axioms Strips11.M6Exact.sum_singZ
#print axioms Strips11.M6Exact.sum_kcount
#print axioms Strips11.M6Exact.pot_zero
#print axioms Strips11.M6Exact.pot_succ
#print axioms Strips11.M6Exact.prv_succ
#print axioms Strips11.M6Exact.prv_zero
#print axioms Strips11.M6Exact.sum_shift_dx
#print axioms Strips11.M6Exact.pot_diff
#print axioms Strips11.M6Exact.minv_le
#print axioms Strips11.M6Exact.le_minv
#print axioms Strips11.M6Exact.eq_const_of_prv_step
#print axioms Strips11.M6Exact.length_ge_pot
#print axioms Strips11.M6Exact.cw_lt
#print axioms Strips11.M6Exact.add_mod_mod
#print axioms Strips11.M6Exact.siteOf_zero
#print axioms Strips11.M6Exact.nxt_siteOf
#print axioms Strips11.M6Exact.siteOf_cw
#print axioms Strips11.M6Exact.siteOf_inj
#print axioms Strips11.M6Exact.cw_siteOf
#print axioms Strips11.M6Exact.prv_siteOf
#print axioms Strips11.M6Exact.sum_diff_zero
#print axioms Strips11.M6Exact.exists_good_move
#print axioms Strips11.M6Exact.annN_zero
#print axioms Strips11.M6Exact.xcount_cons_N
#print axioms Strips11.M6Exact.xcount_cons_cast
#print axioms Strips11.M6Exact.annN_casts_annZ
#print axioms Strips11.M6Exact.flow_realisable
#print axioms Strips11.M6Exact.exists_play_of_profile
#print axioms Strips11.M6Exact.chip_exact_distance
#print axioms Strips11.M6Exact.xcount_admissible
#print axioms Strips11.M6Exact.chip_minLen_eq

-- ClassMax.lean
#print axioms Strips11.ClassMax.minLen_le_two_pow_sub_one
#print axioms Strips11.ClassMax.N2.encv_lt
#print axioms Strips11.ClassMax.N2.rho_init
#print axioms Strips11.ClassMax.N2.rho_goal
#print axioms Strips11.ClassMax.N2.rho_step
#print axioms Strips11.ClassMax.N2.length_lower_aux
#print axioms Strips11.ClassMax.N2.plan_len
#print axioms Strips11.ClassMax.N2.plan_valid
#print axioms Strips11.ClassMax.N2.plan_goal
#print axioms Strips11.ClassMax.N2.plan_solves
#print axioms Strips11.ClassMax.N2.T_solvable
#print axioms Strips11.ClassMax.N2.T_minLen_le
#print axioms Strips11.ClassMax.N2.T_minLen_ge
#print axioms Strips11.ClassMax.N2.T_minLen
#print axioms Strips11.ClassMax.N3.encv_lt
#print axioms Strips11.ClassMax.N3.rho_init
#print axioms Strips11.ClassMax.N3.rho_goal
#print axioms Strips11.ClassMax.N3.rho_step
#print axioms Strips11.ClassMax.N3.length_lower_aux
#print axioms Strips11.ClassMax.N3.plan_len
#print axioms Strips11.ClassMax.N3.plan_valid
#print axioms Strips11.ClassMax.N3.plan_goal
#print axioms Strips11.ClassMax.N3.plan_solves
#print axioms Strips11.ClassMax.N3.T_solvable
#print axioms Strips11.ClassMax.N3.T_minLen_le
#print axioms Strips11.ClassMax.N3.T_minLen_ge
#print axioms Strips11.ClassMax.N3.T_minLen
#print axioms Strips11.ClassMax.N4.encv_lt
#print axioms Strips11.ClassMax.N4.rho_init
#print axioms Strips11.ClassMax.N4.rho_goal
#print axioms Strips11.ClassMax.N4.rho_step
#print axioms Strips11.ClassMax.N4.length_lower_aux
#print axioms Strips11.ClassMax.N4.plan_len
#print axioms Strips11.ClassMax.N4.plan_valid
#print axioms Strips11.ClassMax.N4.plan_goal
#print axioms Strips11.ClassMax.N4.plan_solves
#print axioms Strips11.ClassMax.N4.T_solvable
#print axioms Strips11.ClassMax.N4.T_minLen_le
#print axioms Strips11.ClassMax.N4.T_minLen_ge
#print axioms Strips11.ClassMax.N4.T_minLen
#print axioms Strips11.ClassMax.N5.encv_lt
#print axioms Strips11.ClassMax.N5.rho_init
#print axioms Strips11.ClassMax.N5.rho_goal
#print axioms Strips11.ClassMax.N5.rho_step
#print axioms Strips11.ClassMax.N5.length_lower_aux
#print axioms Strips11.ClassMax.N5.plan_len
#print axioms Strips11.ClassMax.N5.plan_valid
#print axioms Strips11.ClassMax.N5.plan_goal
#print axioms Strips11.ClassMax.N5.plan_solves
#print axioms Strips11.ClassMax.N5.T_solvable
#print axioms Strips11.ClassMax.N5.T_minLen_le
#print axioms Strips11.ClassMax.N5.T_minLen_ge
#print axioms Strips11.ClassMax.N5.T_minLen
#print axioms Strips11.ClassMax.classMax_two_upper
#print axioms Strips11.ClassMax.classMax_two
#print axioms Strips11.ClassMax.classMax_three_upper
#print axioms Strips11.ClassMax.classMax_three
#print axioms Strips11.ClassMax.classMax_four_upper
#print axioms Strips11.ClassMax.classMax_four
#print axioms Strips11.ClassMax.n5_record
#print axioms Strips11.ClassMax.n5_upper
#print axioms Strips11.ClassMax.N4.dep01
#print axioms Strips11.ClassMax.N4.dep02
#print axioms Strips11.ClassMax.N4.dep10
#print axioms Strips11.ClassMax.N4.dep13
#print axioms Strips11.ClassMax.N4.dep20
#print axioms Strips11.ClassMax.N4.dep23
#print axioms Strips11.ClassMax.N4.dep30
#print axioms Strips11.ClassMax.N4.r01
#print axioms Strips11.ClassMax.N4.r02
#print axioms Strips11.ClassMax.N4.r10
#print axioms Strips11.ClassMax.N4.r13
#print axioms Strips11.ClassMax.N4.r20
#print axioms Strips11.ClassMax.N4.r23
#print axioms Strips11.ClassMax.N4.r30
#print axioms Strips11.ClassMax.N4.r03
#print axioms Strips11.ClassMax.N4.r12
#print axioms Strips11.ClassMax.N4.r21
#print axioms Strips11.ClassMax.N4.r31
#print axioms Strips11.ClassMax.N4.r32
#print axioms Strips11.ClassMax.N4.oneClass

-- ClassWitness.lean
#print axioms Strips11.Witness.chainTask2_isRank
#print axioms Strips11.Witness.chainTask2_rank_lt
#print axioms Strips11.Witness.chainTask2_plan_le_two_n_sq
#print axioms Strips11.Witness.chainTask2_effectsDetermined
#print axioms Strips11.Witness.chainTask2_detEffect_bound
#print axioms Strips11.Witness.chainTask2_copyRank
#print axioms Strips11.Witness.flipTask_selfFlip
#print axioms Strips11.Witness.flipTask_solves
#print axioms Strips11.Witness.flipTask_minLen
#print axioms Strips11.Witness.flipTask_le_card

-- CloCert10.lean
#print axioms Strips11.CloCert10.encv_lt
#print axioms Strips11.CloCert10.rho_init
#print axioms Strips11.CloCert10.rho_goal
#print axioms Strips11.CloCert10.rho_step_0
#print axioms Strips11.CloCert10.rho_step_1
#print axioms Strips11.CloCert10.rho_step_2
#print axioms Strips11.CloCert10.rho_step_3
#print axioms Strips11.CloCert10.rho_step_4
#print axioms Strips11.CloCert10.rho_step_5
#print axioms Strips11.CloCert10.rho_step_6
#print axioms Strips11.CloCert10.rho_step_7
#print axioms Strips11.CloCert10.rho_step_8
#print axioms Strips11.CloCert10.rho_step_9
#print axioms Strips11.CloCert10.rho_step_10
#print axioms Strips11.CloCert10.rho_step_11
#print axioms Strips11.CloCert10.rho_step_12
#print axioms Strips11.CloCert10.rho_step_13
#print axioms Strips11.CloCert10.rho_step_14
#print axioms Strips11.CloCert10.rho_step_15
#print axioms Strips11.CloCert10.rho_step_16
#print axioms Strips11.CloCert10.rho_step_17
#print axioms Strips11.CloCert10.rho_step_18
#print axioms Strips11.CloCert10.rho_step_19
#print axioms Strips11.CloCert10.rho_step_20
#print axioms Strips11.CloCert10.rho_step_21
#print axioms Strips11.CloCert10.rho_step_22
#print axioms Strips11.CloCert10.rho_step_23
#print axioms Strips11.CloCert10.mem_actL
#print axioms Strips11.CloCert10.rho_step
#print axioms Strips11.CloCert10.length_lower_aux
#print axioms Strips11.CloCert10.plan_solves
#print axioms Strips11.CloCert10.plan_len
#print axioms Strips11.CloCert10.T_solvable
#print axioms Strips11.CloCert10.T_minLen_le
#print axioms Strips11.CloCert10.T_minLen_ge
#print axioms Strips11.CloCert10.T_minLen
#print axioms Strips11.CloCert10.T_goal_card

-- Closed14.lean
#print axioms Strips11.Closed14.encv_lt
#print axioms Strips11.Closed14.rho_init
#print axioms Strips11.Closed14.rho_goal
#print axioms Strips11.Closed14.rho_step
#print axioms Strips11.Closed14.length_lower_aux
#print axioms Strips11.Closed14.plan_valid
#print axioms Strips11.Closed14.plan_goal
#print axioms Strips11.Closed14.plan_solves
#print axioms Strips11.Closed14.plan_len
#print axioms Strips11.Closed14.T_solvable
#print axioms Strips11.Closed14.T_minLen_le
#print axioms Strips11.Closed14.T_minLen_ge
#print axioms Strips11.Closed14.T_minLen
#print axioms Strips11.Closed14.closedTrack
#print axioms Strips11.Closed14.dep01
#print axioms Strips11.Closed14.dep12
#print axioms Strips11.Closed14.dep23
#print axioms Strips11.Closed14.dep30
#print axioms Strips11.Closed14.r01
#print axioms Strips11.Closed14.r12
#print axioms Strips11.Closed14.r23
#print axioms Strips11.Closed14.r30
#print axioms Strips11.Closed14.r02
#print axioms Strips11.Closed14.r13
#print axioms Strips11.Closed14.r20
#print axioms Strips11.Closed14.r31
#print axioms Strips11.Closed14.r03
#print axioms Strips11.Closed14.r10
#print axioms Strips11.Closed14.r21
#print axioms Strips11.Closed14.r32
#print axioms Strips11.Closed14.oneClass
#print axioms Strips11.Closed14.record

-- ClosedChain.lean
#print axioms Strips11.ClosedChain.dep_chainStep
#print axioms Strips11.ClosedChain.chainStep_succ_val
#print axioms Strips11.ClosedChain.mod_succ_mod
#print axioms Strips11.ClosedChain.chainStep_val
#print axioms Strips11.ClosedChain.wvar_chainStep_eq_add
#print axioms Strips11.ClosedChain.mem_chainVars_of_le
#print axioms Strips11.ClosedChain.chainVars_dedup_eq
#print axioms Strips11.ClosedChain.lev_eq_n_add_laps
#print axioms Strips11.ClosedChain.forall_of_range_imp_lt
#print axioms Strips11.ClosedChain.justR_eq_some_of_first
#print axioms Strips11.ClosedChain.N4W.closedTrackN4
#print axioms Strips11.ClosedChain.N4W.plan_is_shortest
#print axioms Strips11.ClosedChain.N4W.j01
#print axioms Strips11.ClosedChain.N4W.j12
#print axioms Strips11.ClosedChain.N4W.j23
#print axioms Strips11.ClosedChain.N4W.j34
#print axioms Strips11.ClosedChain.N4W.j45
#print axioms Strips11.ClosedChain.N4W.j59
#print axioms Strips11.ClosedChain.N4W.j9none
#print axioms Strips11.ClosedChain.N4W.lev_i9
#print axioms Strips11.ClosedChain.N4W.lev_i0
#print axioms Strips11.ClosedChain.N4W.shortest_plan_with_deep_chain
#print axioms Strips11.ClosedChain.N4W.n4_depth_lower
#print axioms Strips11.ClosedChain.N4W.laps_i0

-- Condensation.lean
#print axioms Strips11.M6.arc_def
#print axioms Strips11.M6.reach_single
#print axioms Strips11.M6.reach_refl
#print axioms Strips11.M6.reach_trans
#print axioms Strips11.M6.fresh_notin
#print axioms Strips11.M6.nxtMove_cases
#print axioms Strips11.M6.nxtSplit_cases
#print axioms Strips11.M6.distinct_nxtMove
#print axioms Strips11.M6.distinct_nxtSplit
#print axioms Strips11.M6.distinct_nxt
#print axioms Strips11.M6.distinct_lfinal
#print axioms Strips11.M6.step_tok
#print axioms Strips11.M6.run_mono
#print axioms Strips11.M6.lfinal_append
#print axioms Strips11.M6.runOk_append
#print axioms Strips11.M6.repeated_literal_confined

-- Consume.lean
#print axioms Strips11.Consume.noRead_of_justR_none
#print axioms Strips11.Consume.terminal_effect_mem_goal
#print axioms Strips11.Consume.card_terms_le_goal
#print axioms Strips11.Consume.length_le_goal_mul_depth
#print axioms Strips11.Consume.minLen_le_goal_mul_justDepth
#print axioms Strips11.Consume.length_le_goal_mul_n_add
#print axioms Strips11.Consume.mem_goalVars
#print axioms Strips11.Consume.goalVars_card_le
#print axioms Strips11.Consume.wvar_injOn_terms
#print axioms Strips11.Consume.length_le_sum_rho_goal
#print axioms Strips11.Consume.minLen_le_sum_rank_goal
#print axioms Strips11.Consume.rhoStar_le_effVars_card
#print axioms Strips11.Consume.minLen_le_goal_mul_effVars_of_acyclic
#print axioms Strips11.Consume.minLen_le_of_depthBound
#print axioms Strips11.Consume.not_depthBound_one
#print axioms Strips11.Consume.not_depthBound_of_superquadratic
#print axioms Strips11.Consume.sum_card_filter_le
#print axioms Strips11.Consume.two_mul_minLen_le_sharp_of_acyclic
#print axioms Strips11.Consume.arith_goalcap
#print axioms Strips11.Consume.two_mul_minLen_add_sharp_of_acyclic
#print axioms Strips11.Consume.goalVars_eq_of_tri

-- Copy6.lean
#print axioms Strips11.M4Copy6.encv_lt
#print axioms Strips11.M4Copy6.rho_init
#print axioms Strips11.M4Copy6.rho_goal
#print axioms Strips11.M4Copy6.rho_step
#print axioms Strips11.M4Copy6.length_lower_aux
#print axioms Strips11.M4Copy6.plan_valid
#print axioms Strips11.M4Copy6.plan_goal
#print axioms Strips11.M4Copy6.plan_solves
#print axioms Strips11.M4Copy6.plan_len
#print axioms Strips11.M4Copy6.T_solvable
#print axioms Strips11.M4Copy6.T_minLen_le
#print axioms Strips11.M4Copy6.T_minLen_ge
#print axioms Strips11.M4Copy6.T_minLen
#print axioms Strips11.M4Copy6.no_negation
#print axioms Strips11.M4Copy6.no_flip
#print axioms Strips11.M4Copy6.d01
#print axioms Strips11.M4Copy6.d02
#print axioms Strips11.M4Copy6.d10
#print axioms Strips11.M4Copy6.d23
#print axioms Strips11.M4Copy6.d34
#print axioms Strips11.M4Copy6.d45
#print axioms Strips11.M4Copy6.d50
#print axioms Strips11.M4Copy6.reach_to_zero
#print axioms Strips11.M4Copy6.reach_from_zero
#print axioms Strips11.M4Copy6.one_class
#print axioms Strips11.M4Copy6.oneClass_T
#print axioms Strips11.M4Copy6.not_ranked
#print axioms Strips11.M4Copy6.main

-- Copy6OC.lean
#print axioms Strips11.Copy6OC.mem_of_mem_actL
#print axioms Strips11.Copy6OC.dep_01
#print axioms Strips11.Copy6OC.dep_02
#print axioms Strips11.Copy6OC.dep_10
#print axioms Strips11.Copy6OC.dep_23
#print axioms Strips11.Copy6OC.dep_34
#print axioms Strips11.Copy6OC.dep_45
#print axioms Strips11.Copy6OC.dep_50
#print axioms Strips11.Copy6OC.reach_zero
#print axioms Strips11.Copy6OC.reach_of_zero
#print axioms Strips11.Copy6OC.oneClass_copy6

-- CopyCore.lean
#print axioms Strips11.CopyCore.crk_le
#print axioms Strips11.CopyCore.crk_core
#print axioms Strips11.CopyCore.crk_out
#print axioms Strips11.CopyCore.nSB_spec
#print axioms Strips11.CopyCore.pot_step
#print axioms Strips11.CopyCore.tgRun_pot
#print axioms Strips11.CopyCore.filter_len_congr
#print axioms Strips11.CopyCore.countP_eq_filter_length
#print axioms Strips11.CopyCore.filter_sdiff
#print axioms Strips11.CopyCore.exists_plan_length_le_of_copyCore
#print axioms Strips11.CopyCore.minLen_le_of_copyCore
#print axioms Strips11.CopyCore.exists_plan_length_le_of_varRank
#print axioms Strips11.CopyCore.minLen_le_cubic_of_core
#print axioms Strips11.CopyCore.exTask_acts
#print axioms Strips11.CopyCore.exTask_solves
#print axioms Strips11.CopyCore.exTask_solvable
#print axioms Strips11.CopyCore.exTask_core
#print axioms Strips11.CopyCore.exTask_flips
#print axioms Strips11.CopyCore.exTask_rank
#print axioms Strips11.CopyCore.exTask_bound
#print axioms Strips11.CopyCore.exTask_not_copyRank

-- CoreComm.lean
#print axioms Strips11.M13Core.set_comm
#print axioms Strips11.M13Core.step_comm
#print axioms Strips11.M13Core.sat_step_other
#print axioms Strips11.M13Core.indep_symm
#print axioms Strips11.M13Core.run_swap
#print axioms Strips11.M13Core.valid_swap
#print axioms Strips11.M13Core.solves_swap

-- CoreRank.lean
#print axioms Strips11.CoreRank.valid_mono_acts
#print axioms Strips11.CoreRank.mem_Bset
#print axioms Strips11.CoreRank.mem_coreTask
#print axioms Strips11.CoreRank.mem_brTask
#print axioms Strips11.CoreRank.brTask_acts_subset
#print axioms Strips11.CoreRank.rho_mem
#print axioms Strips11.CoreRank.rho_not_mem
#print axioms Strips11.CoreRank.rhoStar_lt
#print axioms Strips11.CoreRank.ranked_brTask
#print axioms Strips11.CoreRank.valid_brTask_of
#print axioms Strips11.CoreRank.minLen_le_sum_rho_acts
#print axioms Strips11.CoreRank.minLen_le_sum_rho_br
#print axioms Strips11.CoreRank.shiftT_acts
#print axioms Strips11.CoreRank.shiftT_goal
#print axioms Strips11.CoreRank.shiftT_init
#print axioms Strips11.CoreRank.shiftT_acts_sub
#print axioms Strips11.CoreRank.shiftT_acts_sup
#print axioms Strips11.CoreRank.shiftT_valid
#print axioms Strips11.CoreRank.solvesFrom_iff
#print axioms Strips11.CoreRank.minLen_shift_mono
#print axioms Strips11.CoreRank.shiftT_solvable_mono
#print axioms Strips11.CoreRank.preT_acts
#print axioms Strips11.CoreRank.preT_init
#print axioms Strips11.CoreRank.preT_acts_sub
#print axioms Strips11.CoreRank.preT_acts_sup
#print axioms Strips11.CoreRank.preT_valid
#print axioms Strips11.CoreRank.run_eq_of_preT_solves
#print axioms Strips11.CoreRank.prefix_le
#print axioms Strips11.CoreRank.suffix_short
#print axioms Strips11.CoreRank.main_aux
#print axioms Strips11.CoreRank.minLen_le_of_unipolar_core
#print axioms Strips11.CoreRank.minLen_le_cubic
#print axioms Strips11.CoreRank.minLen_le_of_one_unipolar
#print axioms Strips11.CoreRank.minLen_le_quadratic_of_one_unipolar
#print axioms Strips11.CoreRank.exA1_def
#print axioms Strips11.CoreRank.exT_unipolar
#print axioms Strips11.CoreRank.exT_core_ranked
#print axioms Strips11.CoreRank.exT_core_acyclic
#print axioms Strips11.CoreRank.exT_cyclic
#print axioms Strips11.CoreRank.exT_solvable
#print axioms Strips11.CoreRank.exT_minLen_le

-- Cost.lean
#print axioms Strips11.Witness.IsPoly.const
#print axioms Strips11.Witness.IsPoly.add
#print axioms Strips11.Witness.IsPoly.mul_linear
#print axioms Strips11.Witness.polyPlans_iff_polyRuns
#print axioms Strips11.Witness.goal_card_le
#print axioms Strips11.Witness.verifyFrom_spec
#print axioms Strips11.Witness.verify_spec
#print axioms Strips11.Witness.verifyFrom_cost
#print axioms Strips11.Witness.verify_cost
#print axioms Strips11.Witness.inNP_of_polyPlans

-- CountA3.lean
#print axioms Strips11.A3Count.fresh_gt
#print axioms Strips11.A3Count.fresh_not_mem_labels
#print axioms Strips11.A3Count.nsplit_nil
#print axioms Strips11.A3Count.nsplit_cons_true
#print axioms Strips11.A3Count.nsplit_cons_false
#print axioms Strips11.A3Count.nsplit_le_length
#print axioms Strips11.A3Count.labels_lfinal_card_ge
#print axioms Strips11.A3Count.pairs_lfinal_subset_pairsAll
#print axioms Strips11.A3Count.nsplit_add_labels_le_pairsAll
#print axioms Strips11.A3Count.length_add_labels_le_pairsAll_add_moves
#print axioms Strips11.A3Count.length_le_pairsAll_of_nsplit
#print axioms Strips11.A3Count.holds_of_pre
#print axioms Strips11.A3Count.nxtMove_inj
#print axioms Strips11.A3Count.nxtSplit_inj
#print axioms Strips11.A3Count.nxt_inj
#print axioms Strips11.A3Count.step_determined
#print axioms Strips11.A3Count.lfinal_determines_start
#print axioms Strips11.A3Count.pairsAll_unique
#print axioms Strips11.A3Count.polyPlans_of_excess_poly
#print axioms Strips11.A3Count.polyPlans_of_polyExc'
#print axioms Strips11.A3Count.polyPlans_of_poly_moves

-- DelFirst.lean
#print axioms Strips11.M4Del.kcount_cons
#print axioms Strips11.M4Del.kcount_nil
#print axioms Strips11.M4Del.kcount_append
#print axioms Strips11.M4Del.kcount_eq_zero_iff
#print axioms Strips11.M4Del.kcount_pos_iff
#print axioms Strips11.M4Del.chipStep_frame
#print axioms Strips11.M4Del.chipRun_frame
#print axioms Strips11.M4Del.chipStep_self
#print axioms Strips11.M4Del.chipRun_not_mem_of_false
#print axioms Strips11.M4Del.chip_kcount_le_one
#print axioms Strips11.M4Del.tog_kcount_le_one
#print axioms Strips11.M4Del.togValid_get
#print axioms Strips11.M4Del.exists_split_first
#print axioms Strips11.M4Del.prv_mem_take
#print axioms Strips11.M4Del.delAux_nil
#print axioms Strips11.M4Del.delAux_singleton
#print axioms Strips11.M4Del.delAux_cons
#print axioms Strips11.M4Del.delAux_append
#print axioms Strips11.M4Del.delFirst_append_singleton
#print axioms Strips11.M4Del.kcount_singleton
#print axioms Strips11.M4Del.count_arith
#print axioms Strips11.M4Del.kcount_delFirst
#print axioms Strips11.M4Del.length_delFirst
#print axioms Strips11.M4Del.mod_two_add_one_of_odd
#print axioms Strips11.M4Del.mod_two_add_one_of_even
#print axioms Strips11.M4Del.mod_two_add_one_of_ne
#print axioms Strips11.M4Del.mod_two_sub_one_of_odd
#print axioms Strips11.M4Del.mod_two_sub_one_of_ne
#print axioms Strips11.M4Del.togRun_count
#print axioms Strips11.M4Del.togRun_delFirst
#print axioms Strips11.M4Del.gauge_eq_xor
#print axioms Strips11.M4Del.defect_gauge
#print axioms Strips11.M4Del.togRun_delFirst_fun
#print axioms Strips11.M4Del.togValid_delFirst
#print axioms Strips11.M4Del.togRun_delFirst_two
#print axioms Strips11.M4Del.tog_all_two_short
#print axioms Strips11.M4Del.tog_exists_kcount_le_one
#print axioms Strips11.M4Del.run_eq_togRun
#print axioms Strips11.M4Del.minLen_le_of_bij

-- DemandAlt.lean
#print axioms Strips11.DemandAlt.alt_cons_cons
#print axioms Strips11.DemandAlt.alt_cons_le
#print axioms Strips11.DemandAlt.alt_le_cons
#print axioms Strips11.DemandAlt.alt_cons_le_ins
#print axioms Strips11.DemandAlt.alt_sublist
#print axioms Strips11.DemandAlt.rdSeq_cons
#print axioms Strips11.DemandAlt.DW.tail
#print axioms Strips11.DemandAlt.split_first_write
#print axioms Strips11.DemandAlt.head_rdSeq
#print axioms Strips11.DemandAlt.wcnt_cons
#print axioms Strips11.DemandAlt.wcnt_le_alt_aux
#print axioms Strips11.DemandAlt.noIdle_of_noop
#print axioms Strips11.DemandAlt.dw_of_shortest
#print axioms Strips11.DemandAlt.wcnt_le_alt_reads

-- Dense.lean
#print axioms Strips11.Dense.pi_len
#print axioms Strips11.Dense.ix_val
#print axioms Strips11.Dense.valid
#print axioms Strips11.Dense.j0
#print axioms Strips11.Dense.j1
#print axioms Strips11.Dense.j2
#print axioms Strips11.Dense.j3
#print axioms Strips11.Dense.j4
#print axioms Strips11.Dense.j5
#print axioms Strips11.Dense.j6
#print axioms Strips11.Dense.j7
#print axioms Strips11.Dense.j8
#print axioms Strips11.Dense.j9
#print axioms Strips11.Dense.j10
#print axioms Strips11.Dense.j11
#print axioms Strips11.Dense.j12
#print axioms Strips11.Dense.j13
#print axioms Strips11.Dense.j14
#print axioms Strips11.Dense.j15
#print axioms Strips11.Dense.j16
#print axioms Strips11.Dense.j17
#print axioms Strips11.Dense.j18
#print axioms Strips11.Dense.j19
#print axioms Strips11.Dense.j20
#print axioms Strips11.Dense.j21
#print axioms Strips11.Dense.j22
#print axioms Strips11.Dense.j23
#print axioms Strips11.Dense.j24
#print axioms Strips11.Dense.j25
#print axioms Strips11.Dense.j26
#print axioms Strips11.Dense.j27
#print axioms Strips11.Dense.j28
#print axioms Strips11.Dense.j29
#print axioms Strips11.Dense.j30
#print axioms Strips11.Dense.j31
#print axioms Strips11.Dense.j32
#print axioms Strips11.Dense.j33
#print axioms Strips11.Dense.j34
#print axioms Strips11.Dense.j35
#print axioms Strips11.Dense.j36
#print axioms Strips11.Dense.j37
#print axioms Strips11.Dense.j38
#print axioms Strips11.Dense.j39
#print axioms Strips11.Dense.j40
#print axioms Strips11.Dense.j41
#print axioms Strips11.Dense.j42
#print axioms Strips11.Dense.j43
#print axioms Strips11.Dense.j44
#print axioms Strips11.Dense.j45
#print axioms Strips11.Dense.j46
#print axioms Strips11.Dense.j47
#print axioms Strips11.Dense.jlast
#print axioms Strips11.Dense.lev_last
#print axioms Strips11.Dense.lev_zero
#print axioms Strips11.Dense.depth_ge
#print axioms Strips11.Dense.not_intraClassBound

-- Descent.lean
#print axioms Strips11.M5Descent.zeros_append
#print axioms Strips11.M5Descent.sum_zeros_cons
#print axioms Strips11.M5Descent.inv_gen
#print axioms Strips11.M5Descent.zeros_ge_of_all_ones
#print axioms Strips11.M5Descent.dist_from_all_ones_ge
#print axioms Strips11.M5Descent.descent_bound

-- DetEffect.lean
#print axioms Strips11.DetEffect.noOpFree_of_shortest
#print axioms Strips11.DetEffect.val_ne_of_block
#print axioms Strips11.DetEffect.exists_two_cons
#print axioms Strips11.DetEffect.writes_card_le_one
#print axioms Strips11.DetEffect.length_le_card
#print axioms Strips11.DetEffect.minLen_le_card

-- Dichotomy.lean
#print axioms Strips11.Witness.dichotomy_product_bound

-- Distance.lean
#print axioms Strips11.Witness.flipAt_same
#print axioms Strips11.Witness.flipAt_other
#print axioms Strips11.Witness.flipAt_flipAt
#print axioms Strips11.Witness.set_of_eq
#print axioms Strips11.Witness.valid_padTask
#print axioms Strips11.Witness.solves_padTask
#print axioms Strips11.Witness.legal_step
#print axioms Strips11.Witness.dp_le_succ_of_legal
#print axioms Strips11.Witness.exists_legal_of_dp_pos

-- Elim.lean
#print axioms Strips11.Elim.valid_of_acts_subset
#print axioms Strips11.Elim.mem_acts_of_valid
#print axioms Strips11.Elim.eraseLit_acts
#print axioms Strips11.Elim.eraseLit_init
#print axioms Strips11.Elim.eraseLit_goal_subset
#print axioms Strips11.Elim.valid_eraseLit_iff
#print axioms Strips11.Elim.solves_eraseLit
#print axioms Strips11.Elim.minLen_eraseLit_le
#print axioms Strips11.Elim.step_ne
#print axioms Strips11.Elim.run_no_write
#print axioms Strips11.Elim.solves_of_solves_eraseLit_of_frozen
#print axioms Strips11.Elim.minLen_eraseLit_of_frozen
#print axioms Strips11.Elim.dropWriters_acts
#print axioms Strips11.Elim.dropWriters_subset
#print axioms Strips11.Elim.dropWriters_init
#print axioms Strips11.Elim.dropWriters_goal
#print axioms Strips11.Elim.step_agree
#print axioms Strips11.Elim.run_agree
#print axioms Strips11.Elim.valid_congr
#print axioms Strips11.Elim.filter_valid_run
#print axioms Strips11.Elim.solves_of_solves_dropWriters
#print axioms Strips11.Elim.minLen_dropWriters_of_unread
#print axioms Strips11.Elim.run_append_singleton
#print axioms Strips11.Elim.eraseGoalsVar_acts
#print axioms Strips11.Elim.eraseGoalsVar_subset
#print axioms Strips11.Elim.valid_eraseGoalsVar_iff
#print axioms Strips11.Elim.solves_eraseGoalsVar_of_last
#print axioms Strips11.Elim.minLen_eraseGoalsVar_add_one_le
#print axioms Strips11.Elim.last_step_var_has_goal
#print axioms Strips11.Elim.wTask_solves
#print axioms Strips11.Elim.minLen_wTask
#print axioms Strips11.Elim.minLen_wTask_erase
#print axioms Strips11.Elim.hfreeze_indispensable
#print axioms Strips11.Elim.twoGoal_marginal_ge
#print axioms Strips11.Elim.dropVar_acts
#print axioms Strips11.Elim.dropVar_init
#print axioms Strips11.Elim.dropVar_goal
#print axioms Strips11.Elim.dropVar_wTask_acts
#print axioms Strips11.Elim.dropVar_wTask_not_solvable
#print axioms Strips11.Elim.no_variable_elimination
#print axioms Strips11.Elim.twoGoal6_all_read_written
#print axioms Strips11.Elim.elim_none_twoGoal6
#print axioms Strips11.Elim.sum_writes_eq_length
#print axioms Strips11.Elim.sum_reads_eq_length
#print axioms Strips11.Elim.no_bounded_deletion_increment
#print axioms Strips11.Elim.elim_class_excludes_all_read_written
#print axioms Strips11.Elim.backchain_acts
#print axioms Strips11.Elim.backchain_init
#print axioms Strips11.Elim.mem_backchain_goal
#print axioms Strips11.Elim.valid_backchain_iff
#print axioms Strips11.Elim.minLen_le_succ_of_backchain
#print axioms Strips11.Elim.minLen_wTask_keep0
#print axioms Strips11.Elim.minLen_wTask_keep1
#print axioms Strips11.Elim.goals_do_not_add_up

-- EngCert10.lean
#print axioms Strips11.EngCert10.encv_lt
#print axioms Strips11.EngCert10.rho_init
#print axioms Strips11.EngCert10.rho_goal
#print axioms Strips11.EngCert10.rho_step_0
#print axioms Strips11.EngCert10.rho_step_1
#print axioms Strips11.EngCert10.rho_step_2
#print axioms Strips11.EngCert10.rho_step_3
#print axioms Strips11.EngCert10.rho_step_4
#print axioms Strips11.EngCert10.rho_step_5
#print axioms Strips11.EngCert10.rho_step_6
#print axioms Strips11.EngCert10.rho_step_7
#print axioms Strips11.EngCert10.rho_step_8
#print axioms Strips11.EngCert10.rho_step_9
#print axioms Strips11.EngCert10.rho_step_10
#print axioms Strips11.EngCert10.rho_step_11
#print axioms Strips11.EngCert10.rho_step_12
#print axioms Strips11.EngCert10.rho_step_13
#print axioms Strips11.EngCert10.rho_step_14
#print axioms Strips11.EngCert10.rho_step_15
#print axioms Strips11.EngCert10.rho_step_16
#print axioms Strips11.EngCert10.rho_step_17
#print axioms Strips11.EngCert10.rho_step_18
#print axioms Strips11.EngCert10.rho_step_19
#print axioms Strips11.EngCert10.rho_step_20
#print axioms Strips11.EngCert10.rho_step_21
#print axioms Strips11.EngCert10.mem_actL
#print axioms Strips11.EngCert10.rho_step
#print axioms Strips11.EngCert10.length_lower_aux
#print axioms Strips11.EngCert10.plan_solves
#print axioms Strips11.EngCert10.plan_len
#print axioms Strips11.EngCert10.T_solvable
#print axioms Strips11.EngCert10.T_minLen_le
#print axioms Strips11.EngCert10.T_minLen_ge
#print axioms Strips11.EngCert10.T_minLen
#print axioms Strips11.EngCert10.T_goal_card

-- EngCert11.lean
#print axioms Strips11.EngCert11.encv_lt
#print axioms Strips11.EngCert11.rho_init
#print axioms Strips11.EngCert11.rho_goal
#print axioms Strips11.EngCert11.rho_step_0
#print axioms Strips11.EngCert11.rho_step_1
#print axioms Strips11.EngCert11.rho_step_2
#print axioms Strips11.EngCert11.rho_step_3
#print axioms Strips11.EngCert11.rho_step_4
#print axioms Strips11.EngCert11.rho_step_5
#print axioms Strips11.EngCert11.rho_step_6
#print axioms Strips11.EngCert11.rho_step_7
#print axioms Strips11.EngCert11.rho_step_8
#print axioms Strips11.EngCert11.rho_step_9
#print axioms Strips11.EngCert11.rho_step_10
#print axioms Strips11.EngCert11.rho_step_11
#print axioms Strips11.EngCert11.rho_step_12
#print axioms Strips11.EngCert11.rho_step_13
#print axioms Strips11.EngCert11.rho_step_14
#print axioms Strips11.EngCert11.rho_step_15
#print axioms Strips11.EngCert11.rho_step_16
#print axioms Strips11.EngCert11.rho_step_17
#print axioms Strips11.EngCert11.rho_step_18
#print axioms Strips11.EngCert11.rho_step_19
#print axioms Strips11.EngCert11.rho_step_20
#print axioms Strips11.EngCert11.rho_step_21
#print axioms Strips11.EngCert11.rho_step_22
#print axioms Strips11.EngCert11.rho_step_23
#print axioms Strips11.EngCert11.mem_actL
#print axioms Strips11.EngCert11.rho_step
#print axioms Strips11.EngCert11.length_lower_aux
#print axioms Strips11.EngCert11.plan_solves
#print axioms Strips11.EngCert11.plan_len
#print axioms Strips11.EngCert11.T_solvable
#print axioms Strips11.EngCert11.T_minLen_le
#print axioms Strips11.EngCert11.T_minLen_ge
#print axioms Strips11.EngCert11.T_minLen
#print axioms Strips11.EngCert11.T_goal_card
#print axioms Strips11.EngCert11.not_bound_half_sq_add_three

-- EngCert12.lean
#print axioms Strips11.EngCert12.encv_lt
#print axioms Strips11.EngCert12.rho_init
#print axioms Strips11.EngCert12.rho_goal
#print axioms Strips11.EngCert12.rho_step_0
#print axioms Strips11.EngCert12.rho_step_1
#print axioms Strips11.EngCert12.rho_step_2
#print axioms Strips11.EngCert12.rho_step_3
#print axioms Strips11.EngCert12.rho_step_4
#print axioms Strips11.EngCert12.rho_step_5
#print axioms Strips11.EngCert12.rho_step_6
#print axioms Strips11.EngCert12.rho_step_7
#print axioms Strips11.EngCert12.rho_step_8
#print axioms Strips11.EngCert12.rho_step_9
#print axioms Strips11.EngCert12.rho_step_10
#print axioms Strips11.EngCert12.rho_step_11
#print axioms Strips11.EngCert12.rho_step_12
#print axioms Strips11.EngCert12.rho_step_13
#print axioms Strips11.EngCert12.rho_step_14
#print axioms Strips11.EngCert12.rho_step_15
#print axioms Strips11.EngCert12.rho_step_16
#print axioms Strips11.EngCert12.rho_step_17
#print axioms Strips11.EngCert12.rho_step_18
#print axioms Strips11.EngCert12.rho_step_19
#print axioms Strips11.EngCert12.rho_step_20
#print axioms Strips11.EngCert12.rho_step_21
#print axioms Strips11.EngCert12.rho_step_22
#print axioms Strips11.EngCert12.rho_step_23
#print axioms Strips11.EngCert12.rho_step_24
#print axioms Strips11.EngCert12.rho_step_25
#print axioms Strips11.EngCert12.mem_actL
#print axioms Strips11.EngCert12.rho_step
#print axioms Strips11.EngCert12.length_lower_aux
#print axioms Strips11.EngCert12.plan_solves
#print axioms Strips11.EngCert12.plan_len
#print axioms Strips11.EngCert12.T_solvable
#print axioms Strips11.EngCert12.T_minLen_le
#print axioms Strips11.EngCert12.T_minLen_ge
#print axioms Strips11.EngCert12.T_minLen
#print axioms Strips11.EngCert12.T_goal_card

-- EngCert9.lean
#print axioms Strips11.EngCert9.encv_lt
#print axioms Strips11.EngCert9.rho_init
#print axioms Strips11.EngCert9.rho_goal
#print axioms Strips11.EngCert9.rho_step
#print axioms Strips11.EngCert9.length_lower_aux
#print axioms Strips11.EngCert9.plan_solves
#print axioms Strips11.EngCert9.plan_len
#print axioms Strips11.EngCert9.T_solvable
#print axioms Strips11.EngCert9.T_minLen_le
#print axioms Strips11.EngCert9.T_minLen_ge
#print axioms Strips11.EngCert9.T_minLen
#print axioms Strips11.EngCert9.T_goal_card

-- Engine7.lean
#print axioms Strips11.M1A3Engine.run2
#print axioms Strips11.M1A3Engine.start2
#print axioms Strips11.M1A3Engine.goal2_reached
#print axioms Strips11.M1A3Engine.len2
#print axioms Strips11.M1A3Engine.pairs2
#print axioms Strips11.M1A3Engine.excess2
#print axioms Strips11.M1A3Engine.E2_polyExc_six
#print axioms Strips11.M1A3Engine.E2_solves
#print axioms Strips11.M1A3Engine.E2_excess_le_six_n

-- EngineFamily.lean
#print axioms Strips11.M10Engine.W0_ok
#print axioms Strips11.M10Engine.W0_run
#print axioms Strips11.M10Engine.H1_ok
#print axioms Strips11.M10Engine.H1_run
#print axioms Strips11.M10Engine.H2_ok
#print axioms Strips11.M10Engine.H2_run
#print axioms Strips11.M10Engine.hubMid_three
#print axioms Strips11.M10Engine.hubAll_zero
#print axioms Strips11.M10Engine.memW0
#print axioms Strips11.M10Engine.memH1
#print axioms Strips11.M10Engine.memH2
#print axioms Strips11.M10Engine.W0_len
#print axioms Strips11.M10Engine.H1_len
#print axioms Strips11.M10Engine.H2_len
#print axioms Strips11.M10Engine.toSt2_inl
#print axioms Strips11.M10Engine.toSt2_inr
#print axioms Strips11.M10Engine.toSt2_sat_hb
#print axioms Strips11.M10Engine.toSt2_sat_tb
#print axioms Strips11.M10Engine.step2_hAct
#print axioms Strips11.M10Engine.setAt_same
#print axioms Strips11.M10Engine.setAt_of_ne
#print axioms Strips11.M10Engine.step2_tAct
#print axioms Strips11.M10Engine.step2_htAct
#print axioms Strips11.M10Engine.mem_acts_hub
#print axioms Strips11.M10Engine.mem_acts_emitP
#print axioms Strips11.M10Engine.mem_acts_emitM
#print axioms Strips11.M10Engine.mem_trackActs
#print axioms Strips11.M10Engine.mem_acts_track
#print axioms Strips11.M10Engine.mem_acts_track'
#print axioms Strips11.M10Engine.run_cons
#print axioms Strips11.M10Engine.run_append
#print axioms Strips11.M10Engine.valid_append
#print axioms Strips11.M10Engine.hubrun_valid
#print axioms Strips11.M10Engine.emitP_valid
#print axioms Strips11.M10Engine.emitM_valid
#print axioms Strips11.M10Engine.shiftW_len
#print axioms Strips11.M10Engine.valid_append'
#print axioms Strips11.M10Engine.shiftW_valid
#print axioms Strips11.M10Engine.hubK_zero
#print axioms Strips11.M10Engine.hubK_pos
#print axioms Strips11.M10Engine.patB0_even
#print axioms Strips11.M10Engine.patB0_odd
#print axioms Strips11.M10Engine.update_copy_Tn
#print axioms Strips11.M10Engine.Tn_zero
#print axioms Strips11.M10Engine.Tn_succ_self
#print axioms Strips11.M10Engine.hag_Tn
#print axioms Strips11.M10Engine.setAt_Tn0
#print axioms Strips11.M10Engine.block1_run
#print axioms Strips11.M10Engine.blockEven_run
#print axioms Strips11.M10Engine.blockOdd_run
#print axioms Strips11.M10Engine.blockAt_run
#print axioms Strips11.M10Engine.planFrom_run
#print axioms Strips11.M10Engine.init_eq
#print axioms Strips11.M10Engine.plan_valid
#print axioms Strips11.M10Engine.plan_final
#print axioms Strips11.M10Engine.plan_goal
#print axioms Strips11.M10Engine.engine_solves
#print axioms Strips11.M10Engine.block1_len
#print axioms Strips11.M10Engine.blockEven_len
#print axioms Strips11.M10Engine.blockOdd_len
#print axioms Strips11.M10Engine.blockAt_len
#print axioms Strips11.M10Engine.planFrom_len
#print axioms Strips11.M10Engine.blen_step
#print axioms Strips11.M10Engine.blen_pair
#print axioms Strips11.M10Engine.blen_odd
#print axioms Strips11.M10Engine.blen_even
#print axioms Strips11.M10Engine.plan_len
#print axioms Strips11.M10Engine.engine_len_even
#print axioms Strips11.M10Engine.engine_len_odd
#print axioms Strips11.M10Engine.engine_n_even
#print axioms Strips11.M10Engine.engine_n_odd
#print axioms Strips11.M10Engine.engine_headline

-- ExcDecomp.lean
#print axioms Strips11.M2Exc.stepTok_false
#print axioms Strips11.M2Exc.stepTok_true
#print axioms Strips11.M2Exc.pairsAll_cons
#print axioms Strips11.M2Exc.stepToks_cons
#print axioms Strips11.M2Exc.moveToks_cons
#print axioms Strips11.M2Exc.stepPairs_cons
#print axioms Strips11.M2Exc.stepToks_length
#print axioms Strips11.M2Exc.stepVars_length
#print axioms Strips11.M2Exc.zip_length
#print axioms Strips11.M2Exc.stepTok_incidence
#print axioms Strips11.M2Exc.pairs_nxtMove_subset
#print axioms Strips11.M2Exc.pairs_nxtSplit_subset
#print axioms Strips11.M2Exc.pairs_nxt_subset
#print axioms Strips11.M2Exc.pairs_subset_pairsAll
#print axioms Strips11.M2Exc.pairsAll_subset
#print axioms Strips11.M2Exc.stepPairs_subset_pairsAll
#print axioms Strips11.M2Exc.pairsAll_eq
#print axioms Strips11.M2Exc.stepTok_mem_stepPairs
#print axioms Strips11.M2Exc.stepToks_toFinset_subset
#print axioms Strips11.M2Exc.mem_moveToks_imp
#print axioms Strips11.M2Exc.moveToks_toFinset_subset
#print axioms Strips11.M2Exc.sum_count_eq_length
#print axioms Strips11.M2Exc.sum_dcount
#print axioms Strips11.M2Exc.moves_add_splits
#print axioms Strips11.M2Exc.moveToks_length
#print axioms Strips11.M2Exc.excess_decomp
#print axioms Strips11.M2Exc.excess_eq_repeats_sub
#print axioms Strips11.M2Exc.excess_le_repeats
#print axioms Strips11.M2Exc.repeats_le_excess_add
#print axioms Strips11.M2Exc.repeats_le_excess_add_card
#print axioms Strips11.M2Exc.polyPlans_of_repeatBound
#print axioms Strips11.M2Exc.repeatBound_of_polyPlans
#print axioms Strips11.M2Exc.polyPlans_iff_repeatBound
#print axioms Strips11.M2Exc.polyPlans_iff_excessPoly_reference
#print axioms Strips11.M2Exc.engine7_stepPairs
#print axioms Strips11.M2Exc.engine7_start_unrepeated
#print axioms Strips11.M2Exc.engine7_splits
#print axioms Strips11.M2Exc.engine7_moves_token2
#print axioms Strips11.M2Exc.engine7_dvars_token2
#print axioms Strips11.M2Exc.engine7_identity

-- ExcLower.lean
#print axioms Strips11.M1Exc.pairs_fun
#print axioms Strips11.M1Exc.pairs_card_le_goal
#print axioms Strips11.M1Exc.pairsAll_card_le_mul_goal_card
#print axioms Strips11.M1Exc.minLen_le_mul_goal_card_add_excess
#print axioms Strips11.M1Exc.Path6_excess_ge_nine

-- Excess8.lean
#print axioms Strips11.Excess8.encv_lt
#print axioms Strips11.Excess8.rho_init
#print axioms Strips11.Excess8.rho_goal
#print axioms Strips11.Excess8.rho_step
#print axioms Strips11.Excess8.length_lower_aux
#print axioms Strips11.Excess8.plan_solves
#print axioms Strips11.Excess8.plan_len
#print axioms Strips11.Excess8.T_solvable
#print axioms Strips11.Excess8.T_minLen_le
#print axioms Strips11.Excess8.T_minLen_ge
#print axioms Strips11.Excess8.T_minLen
#print axioms Strips11.Excess8.T_goal_card
#print axioms Strips11.Excess8.run_ok
#print axioms Strips11.Excess8.pair_nodup
#print axioms Strips11.Excess8.pair_len
#print axioms Strips11.Excess8.excess_arith
#print axioms Strips11.Excess8.excess_summary

-- ExcessLocal.lean
#print axioms Strips11.M13.fresh_gt
#print axioms Strips11.M13.fresh_not_mem_labels
#print axioms Strips11.M13.fresh_pair_not_mem_pairs
#print axioms Strips11.M13.pairs_nxtMove_subset
#print axioms Strips11.M13.pairs_nxtSplit
#print axioms Strips11.M13.exists_cand
#print axioms Strips11.M13.card_union_self_add
#print axioms Strips11.M13.label_mem_of_mem_pairs
#print axioms Strips11.M13.pairs_subset_pairsAll
#print axioms Strips11.M13.countMoves_cons_true
#print axioms Strips11.M13.countMoves_cons_false
#print axioms Strips11.M13.acc_spec
#print axioms Strips11.M13.acc_pairs_eq
#print axioms Strips11.M13.excess_identity
#print axioms Strips11.M13.excess_le_moves
#print axioms Strips11.M13.split_only_no_excess
#print axioms Strips11.M13.polyExc_iff_repeat

-- Final2.lean
#print axioms Strips11.Final2.chainPos_spec
#print axioms Strips11.Final2.chainVars_eq_map
#print axioms Strips11.Final2.chainPos_inj
#print axioms Strips11.Final2.dep_cycle_of_repeat
#print axioms Strips11.Final2.mem_cyclicSet
#print axioms Strips11.Final2.cycPos_add_acycPos
#print axioms Strips11.Final2.lev_le_n_add_cycPos
#print axioms Strips11.Final2.laps_le_cycPos
#print axioms Strips11.Final2.lev_le_n_add_cycWrites
#print axioms Strips11.Final2.lev_le_n_of_acyclicD'
#print axioms Strips11.Final2.isPoly_form
#print axioms Strips11.Final2.wcnt_le_small
#print axioms Strips11.Final2.polyPlans_of_cyclic_bound
#print axioms Strips11.Final2.polyPlans_of_sum_laps_poly
#print axioms Strips11.Final2.isPoly_form_add
#print axioms Strips11.Final2.justDepth_le_minLen
#print axioms Strips11.Final2.minLen_le_one
#print axioms Strips11.Final2.minLen_le_n_of_le_one
#print axioms Strips11.Final2.polyPlans_of_laps_poly
#print axioms Strips11.Final2.polyPlans_of_cycWrites_bound

-- FirstLast.lean
#print axioms Strips11.FirstLast.wbelow_lt
#print axioms Strips11.FirstLast.wabove_lt
#print axioms Strips11.FirstLast.card_lowrank
#print axioms Strips11.FirstLast.card_rank_lt
#print axioms Strips11.FirstLast.countP_eq_card_fin
#print axioms Strips11.FirstLast.wcnt_eq_card
#print axioms Strips11.FirstLast.length_eq_sum_wcnt
#print axioms Strips11.FirstLast.wcnt_le_of_FL
#print axioms Strips11.FirstLast.length_le_of_FL
#print axioms Strips11.FirstLast.polyPlans_of_firstLast

-- FlipOC.lean
#print axioms Strips11.FlipOC.oneClass_flipT

-- FlipProfile.lean
#print axioms Strips11.FlipProfile.prefInj_of_shortest
#print axioms Strips11.FlipProfile.prefInj_tail
#print axioms Strips11.FlipProfile.ne_of_ne_of_agree_off
#print axioms Strips11.FlipProfile.cancel_of_step_ne
#print axioms Strips11.FlipProfile.head_not_write
#print axioms Strips11.FlipProfile.two_mul_wcnt_le
#print axioms Strips11.FlipProfile.two_mul_wcnt_le_two_pow
#print axioms Strips11.FlipProfile.wcnt_le_two_pow_sub_one
#print axioms Strips11.FlipProfile.wcnt_eq_imp_hamiltonian
#print axioms Strips11.FlipProfile.minLen_eq_two_pow_sub_one_of_wcnt
#print axioms Strips11.FlipProfile.wcnt_le_two_pow_sub_one_sub_one
#print axioms Strips11.FlipProfile.exists_wcnt_ge
#print axioms Strips11.FlipProfile.profile_sandwich
#print axioms Strips11.FlipProfile.length_le_mul_of_wcnt_le
#print axioms Strips11.FlipProfile.minLen_le_mul_of_profile
#print axioms Strips11.FlipProfile.minLen_le_sq_of_profile
#print axioms Strips11.FlipProfile.profile_imp_length
#print axioms Strips11.FlipProfile.length_imp_profile
#print axioms Strips11.FlipProfile.isPoly_mul_id
#print axioms Strips11.FlipProfile.polyPlans_iff_profile
#print axioms Strips11.FlipProfile.N2_attains
#print axioms Strips11.FlipProfile.N3_profile_not_attains
#print axioms Strips11.FlipProfile.N4_profile
#print axioms Strips11.FlipProfile.two_pow_sub_one_lt_two_pow
#print axioms Strips11.FlipProfile.Path6_profile
#print axioms Strips11.FlipProfile.Path7_profile

-- FlipRank.lean
#print axioms Strips11.Witness.isFlipB_eq
#print axioms Strips11.Witness.flip_reloc_compl
#print axioms Strips11.Witness.countP_flip_add_reloc
#print axioms Strips11.Witness.countP_add_countP_not
#print axioms Strips11.Witness.flips_le_of_plan
#print axioms Strips11.Witness.regressAll_countP_flip
#print axioms Strips11.Witness.pot_move_same_le
#print axioms Strips11.Witness.pot_tgStep_flip
#print axioms Strips11.Witness.tgRun_length_le_pot_flip
#print axioms Strips11.Witness.exists_plan_length_le_of_copyRank
#print axioms Strips11.Witness.exists_plan_length_le_four_n_sq
#print axioms Strips11.Witness.copyRank_of_isRank
#print axioms Strips11.Witness.copyRank_of_selfFlip
#print axioms Strips11.Witness.flipPairTask_not_rankable
#print axioms Strips11.Witness.flipPairTask_solves
#print axioms Strips11.Witness.flipPairTask_copyRank

-- FlipTrack.lean
#print axioms Strips11.M12Flip.fl_mem
#print axioms Strips11.M12Flip.gw_mem_f
#print axioms Strips11.M12Flip.gcopy_mem_f
#print axioms Strips11.M12Flip.cp_mem_f
#print axioms Strips11.M12Flip.mem_facts_cases
#print axioms Strips11.M12Flip.writer_one
#print axioms Strips11.M12Flip.writer_k
#print axioms Strips11.M12Flip.wc_chain
#print axioms Strips11.M12Flip.wc_chain_desc

-- FloorSharp.lean
#print axioms Strips11.M2Sharp.closedTrack
#print axioms Strips11.M2Sharp.plan_valid
#print axioms Strips11.M2Sharp.plan_goal
#print axioms Strips11.M2Sharp.plan_solves
#print axioms Strips11.M2Sharp.plan_len
#print axioms Strips11.M2Sharp.plan_wcnt
#print axioms Strips11.M2Sharp.plan_displaced
#print axioms Strips11.M2Sharp.nfB_spec
#print axioms Strips11.M2Sharp.plan_noopfree
#print axioms Strips11.M2Sharp.floor_sharp
#print axioms Strips11.M2Sharp.no_uniform_slack
#print axioms Strips11.M2Sharp.short_valid
#print axioms Strips11.M2Sharp.short_goal
#print axioms Strips11.M2Sharp.short_solves
#print axioms Strips11.M2Sharp.short_len
#print axioms Strips11.M2Sharp.minLen_le_three
#print axioms Strips11.M2Sharp.short_wcnt_zero
#print axioms Strips11.M2Sharp.plan_wcnt_explicit
#print axioms Strips11.M2Sharp.sharp_not_shortest

-- ForcedAlt.lean
#print axioms Strips11.ForcedAlt.bool3
#print axioms Strips11.ForcedAlt.run_take_x
#print axioms Strips11.ForcedAlt.run_take_x'
#print axioms Strips11.ForcedAlt.noop_at
#print axioms Strips11.ForcedAlt.xfacts
#print axioms Strips11.ForcedAlt.mem_Al
#print axioms Strips11.ForcedAlt.Al_succ_of_not
#print axioms Strips11.ForcedAlt.Al_succ_of_A
#print axioms Strips11.ForcedAlt.Al_end
#print axioms Strips11.ForcedAlt.wx_A
#print axioms Strips11.ForcedAlt.indep
#print axioms Strips11.ForcedAlt.Al_indep
#print axioms Strips11.ForcedAlt.Al_nox
#print axioms Strips11.ForcedAlt.wx_cases
#print axioms Strips11.ForcedAlt.pass1
#print axioms Strips11.ForcedAlt.pass2
#print axioms Strips11.ForcedAlt.len_le
#print axioms Strips11.ForcedAlt.len_lt
#print axioms Strips11.ForcedAlt.exists_shorter
#print axioms Strips11.ForcedAlt.forced_alt

-- FormDict.lean
#print axioms Strips11.Witness.polyReloc_of_relocGoalBound
#print axioms Strips11.Witness.holeBound_one_of_relocGoalBound
#print axioms Strips11.Witness.polyPlans_of_relocGoalBound
#print axioms Strips11.Witness.inNP_of_relocGoalBound
#print axioms Strips11.Witness.holeBound_one_of_relocHoleSq
#print axioms Strips11.Witness.polyPlans_of_relocHoleSq
#print axioms Strips11.Witness.inNP_of_relocHoleSq
#print axioms Strips11.Witness.T8_relocHoleSq_witness
#print axioms Strips11.Witness.threeForms
#print axioms Strips11.Witness.polyPlans_of_partialGoalBound'
#print axioms Strips11.Witness.polyPlans_of_reachBound'
#print axioms Strips11.Witness.no_quadratic_bound_below
#print axioms Strips11.Witness.le_of_holeBound
#print axioms Strips11.Witness.not_holeBound_of_mul_lt
#print axioms Strips11.Witness.constant_window
#print axioms Strips11.Witness.T8_reloc_nG
#print axioms Strips11.Witness.open_target

-- GRneAlias.lean
#print axioms Strips11.grne_negative_iff_increment
#print axioms Strips11.holeGRne_iff_increment
#print axioms Strips11.grpoly_iff_increment
#print axioms Strips11.grne_of_grpoly_of_le
#print axioms Strips11.grne_forms

-- Gap.lean
#print axioms Strips11.M4Gap.lit_congr
#print axioms Strips11.M4Gap.gateT_depCut
#print axioms Strips11.M4Gap.P_depCut
#print axioms Strips11.M4Gap.gateT_step
#print axioms Strips11.M4Gap.gateT_chain
#print axioms Strips11.M4Gap.gateT_not_posRanked
#print axioms Strips11.M4Gap.P_step
#print axioms Strips11.M4Gap.P_chain
#print axioms Strips11.M4Gap.P_not_posRanked
#print axioms Strips11.M4Gap.Pcut_posRanked
#print axioms Strips11.M4Gap.gateTcut_posRanked

-- GateExact.lean
#print axioms Strips11.M5Gate.f1_val
#print axioms Strips11.M5Gate.f0_ne_f1
#print axioms Strips11.M5Gate.copy01
#print axioms Strips11.M5Gate.wc01_aux
#print axioms Strips11.M5Gate.wc_chain
#print axioms Strips11.M5Gate.wc_chain_desc
#print axioms Strips11.M5Gate.wc_f1_ge
#print axioms Strips11.M5Gate.wc_f0_ge
#print axioms Strips11.M5Gate.gateT_lower_core
#print axioms Strips11.M5Gate.alt_parity
#print axioms Strips11.M5Gate.planOdd_valid
#print axioms Strips11.M5Gate.planOdd_run
#print axioms Strips11.M5Gate.planOdd_solves
#print axioms Strips11.M5Gate.planm_two_len
#print axioms Strips11.M5Gate.planm_two_len_L
#print axioms Strips11.M5Gate.desc_len_L
#print axioms Strips11.M5Gate.planOdd_two_len
#print axioms Strips11.M5Gate.plan_two_len
#print axioms Strips11.M5Gate.gateT_minLen_even
#print axioms Strips11.M5Gate.gateT_minLen_odd
#print axioms Strips11.M5Gate.gateT_minLen_exact
#print axioms Strips11.M5Gate.gateT_minLen_exact'
#print axioms Strips11.M5Gate.gateT_ceiling_gap
#print axioms Strips11.M5Gate.gateT_closed_track_attains

-- GateFree.lean
#print axioms Strips11.M5Gate.rcnt_nil
#print axioms Strips11.M5Gate.wcnt_nil'
#print axioms Strips11.M5Gate.rcnt_cons'
#print axioms Strips11.M5Gate.wcnt_cons''
#print axioms Strips11.M5Gate.BadPair.append_left
#print axioms Strips11.M5Gate.wcnt_rcnt_aux
#print axioms Strips11.M5Gate.wcnt_le_rcnt
#print axioms Strips11.M5Gate.agreeOff_step
#print axioms Strips11.M5Gate.trunc
#print axioms Strips11.M5Gate.skip
#print axioms Strips11.M5Gate.run_mid
#print axioms Strips11.M5Gate.run_mid_cons
#print axioms Strips11.M5Gate.exists_shorter_plan
#print axioms Strips11.M5Gate.noBadPair_of_minLen
#print axioms Strips11.M5Gate.mem_acts_of_valid
#print axioms Strips11.M5Gate.rcnt_eq_sum
#print axioms Strips11.M5Gate.wcnt_le_succ_sum_fiber
#print axioms Strips11.M5Gate.gdep_nonempty
#print axioms Strips11.M5Gate.gdep_spec
#print axioms Strips11.M5Gate.gdep_le_of
#print axioms Strips11.M5Gate.gdep_le
#print axioms Strips11.M5Gate.gdep_min
#print axioms Strips11.M5Gate.gdep_eq_zero
#print axioms Strips11.M5Gate.gdep_pos
#print axioms Strips11.M5Gate.isCyclePoint_step
#print axioms Strips11.M5Gate.not_isCyclePoint_of_step
#print axioms Strips11.M5Gate.gdep_step
#print axioms Strips11.M5Gate.fiber_sum
#print axioms Strips11.M5Gate.mem_Tr
#print axioms Strips11.M5Gate.step_mem_Tr
#print axioms Strips11.M5Gate.fiber_sum_apply
#print axioms Strips11.M5Gate.sum_transient_le
#print axioms Strips11.M5Gate.mem_Cyc
#print axioms Strips11.M5Gate.sum_cycle_le
#print axioms Strips11.M5Gate.minLen_le_sq_add_cycle_writes_noGate
#print axioms Strips11.M5Gate.isCyclePoint_of_injective
#print axioms Strips11.M5Gate.minLen_le_mul_add_of_injective
#print axioms Strips11.M5Gate.mem_gapActs
#print axioms Strips11.M5Gate.gapT_srcMap
#print axioms Strips11.M5Gate.gapT_noSelf
#print axioms Strips11.M5Gate.piGap_valid
#print axioms Strips11.M5Gate.piGap_noIdle
#print axioms Strips11.M5Gate.piGap_not_solves
#print axioms Strips11.M5Gate.sigmaGap_solves
#print axioms Strips11.M5Gate.piGap_length
#print axioms Strips11.M5Gate.piGap_badPair
#print axioms Strips11.M5Gate.ledger_gap

-- GateLower.lean
#print axioms Strips11.M4GateLow.f0_val
#print axioms Strips11.M4GateLow.fL_val
#print axioms Strips11.M4GateLow.fk_val
#print axioms Strips11.M4GateLow.fk_fL
#print axioms Strips11.M4GateLow.fk_f0
#print axioms Strips11.M4GateLow.step_eff_apply
#print axioms Strips11.M4GateLow.step_apply_ne
#print axioms Strips11.M4GateLow.step_cp_f0
#print axioms Strips11.M4GateLow.run_const
#print axioms Strips11.M4GateLow.shape_init
#print axioms Strips11.M4GateLow.zsh_cp_true
#print axioms Strips11.M4GateLow.zsh_cp_false
#print axioms Strips11.M4GateLow.zsh_cp_gate_false
#print axioms Strips11.M4GateLow.zsh_cp_gate_true
#print axioms Strips11.M4GateLow.zsh_gate
#print axioms Strips11.M4GateLow.zsh_gcopy
#print axioms Strips11.M4GateLow.shape_step
#print axioms Strips11.M4GateLow.shape_run
#print axioms Strips11.M4GateLow.alt_two
#print axioms Strips11.M4GateLow.gtgt_of_ne
#print axioms Strips11.M4GateLow.gtgt_two
#print axioms Strips11.M4GateLow.gtgt_succ
#print axioms Strips11.M4GateLow.gtgt_last
#print axioms Strips11.M4GateLow.goal_not_shape
#print axioms Strips11.M4GateLow.wc_pos_of_mem
#print axioms Strips11.M4GateLow.run_const_of_wc_le_one
#print axioms Strips11.M4GateLow.wc_last_ge_two
#print axioms Strips11.M4GateLow.two_mul_sum_range_pred
#print axioms Strips11.M4GateLow.two_mul_sum_fin
#print axioms Strips11.M4GateLow.gateT_minLen_ge
#print axioms Strips11.M4GateLow.gateT_minLen_bracket
#print axioms Strips11.M4GateLow.gateT_minLen_ge_tri

-- GatePos.lean
#print axioms Strips11.M2Gate.gatePos_iff
#print axioms Strips11.M2Gate.gateSet_of_noGate
#print axioms Strips11.M2Gate.gatePos_of_noGate
#print axioms Strips11.M2Gate.idle_of_eq
#print axioms Strips11.M2Gate.wcnt_le_source_of_notMem
#print axioms Strips11.M2Gate.wcnt_le_iterate_of_notMem
#print axioms Strips11.M2Gate.cycleDepth_le
#print axioms Strips11.M2Gate.isCyclePoint_cycleDepth
#print axioms Strips11.M2Gate.not_isCyclePoint_of_lt_cycleDepth
#print axioms Strips11.M2Gate.wcnt_le_source_add_excess
#print axioms Strips11.M2Gate.excess_eq_zero
#print axioms Strips11.M2Gate.wcnt_le_iterate_add_excess
#print axioms Strips11.M2Gate.minLen_le_sq_add_cycle_writes_add_excess
#print axioms Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gateSet
#print axioms Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gatePos
#print axioms Strips11.M2Gate.RingInstance.exists_writeFrom
#print axioms Strips11.M2Gate.RingInstance.writeFrom_pre_val_pos
#print axioms Strips11.M2Gate.RingInstance.writeFrom_gate
#print axioms Strips11.M2Gate.RingInstance.gate_pair_both
#print axioms Strips11.M2Gate.RingInstance.gatePos_ringT
#print axioms Strips11.M2Gate.RingInstance.srcMap_ringT
#print axioms Strips11.M2Gate.RingInstance.predV_iterate_zero
#print axioms Strips11.M2Gate.RingInstance.isCyclePoint_predV_zero
#print axioms Strips11.M2Gate.RingInstance.wcnt_append
#print axioms Strips11.M2Gate.RingInstance.wcnt_append_singleton
#print axioms Strips11.M2Gate.RingInstance.wcnt_wave
#print axioms Strips11.M2Gate.RingInstance.wcnt_fullPlan
#print axioms Strips11.M2Gate.RingInstance.noIdle_of_forall_eff
#print axioms Strips11.M2Gate.RingInstance.noIdle_of_shortest
#print axioms Strips11.M2Gate.RingInstance.wcnt_fullPlan_le
#print axioms Strips11.M2Gate.RingInstance.fullPlan_len_eq_minLen
#print axioms Strips11.M2Gate.RingInstance.ringT_in_class
#print axioms Strips11.M2Gate.RingInstance.minLen_ringT_le_sq_add
#print axioms Strips11.M2Gate.RingInstance.wcnt_fullPlan_zero
#print axioms Strips11.M2Gate.RingInstance.wcnt_fullPlan_last
#print axioms Strips11.M2Gate.RingInstance.predV_zero
#print axioms Strips11.M2Gate.RingInstance.excess_gate_ringT
#print axioms Strips11.M2Gate.RingInstance.ringT_reFeed_fails_shortest

-- GateScope.lean
#print axioms Strips11.GateScope.minLen_le_mul_of_wcnt_le
#print axioms Strips11.GateScope.all_cycle_mechanism_is_trivial
#print axioms Strips11.GateScope.gateFree_conclusion_of_all_cycle

-- GateTrack.lean
#print axioms Strips11.M4Gate.alt_zero
#print axioms Strips11.M4Gate.alt_succ
#print axioms Strips11.M4Gate.not_alt_eq
#print axioms Strips11.M4Gate.cp_mem
#print axioms Strips11.M4Gate.gw_mem
#print axioms Strips11.M4Gate.gcopy_mem
#print axioms Strips11.M4Gate.ginit_zero
#print axioms Strips11.M4Gate.ginit_pos
#print axioms Strips11.M4Gate.mem_ggoal
#print axioms Strips11.M4Gate.sat_ggoal
#print axioms Strips11.M4Gate.sweep_len
#print axioms Strips11.M4Gate.sweep_run
#print axioms Strips11.M4Gate.gw_step
#print axioms Strips11.M4Gate.gcopy_step
#print axioms Strips11.M4Gate.rnd_len
#print axioms Strips11.M4Gate.rnd_run
#print axioms Strips11.M4Gate.inv_zero_at
#print axioms Strips11.M4Gate.inv_last
#print axioms Strips11.M4Gate.inv_at_last
#print axioms Strips11.M4Gate.planm_run
#print axioms Strips11.M4Gate.planm_run_last
#print axioms Strips11.M4Gate.desc_len
#print axioms Strips11.M4Gate.desc_run
#print axioms Strips11.M4Gate.desc_final
#print axioms Strips11.M4Gate.plan_solves
#print axioms Strips11.M4Gate.tri_succ
#print axioms Strips11.M4Gate.mul_pred_add
#print axioms Strips11.M4Gate.two_mul_tri
#print axioms Strips11.M4Gate.planm_len
#print axioms Strips11.M4Gate.plan_len
#print axioms Strips11.M4Gate.gateT_minLen_le
#print axioms Strips11.M4Gate.gateT_solvable
#print axioms Strips11.M4Gate.gateT_closedTrack
#print axioms Strips11.M4Gate.mem_effVars_all
#print axioms Strips11.M4Gate.dep_step
#print axioms Strips11.M4Gate.dep_gate
#print axioms Strips11.M4Gate.depReach_up
#print axioms Strips11.M4Gate.depReach_last
#print axioms Strips11.M4Gate.depReach_zero
#print axioms Strips11.M4Gate.depReach_of_zero
#print axioms Strips11.M4Gate.depReach_of_zero'
#print axioms Strips11.M4Gate.gateT_oneClass
#print axioms Strips11.M4Gate.rank_up
#print axioms Strips11.M4Gate.gateT_not_ranked
#print axioms Strips11.M4Gate.gateT_record

-- Gating.lean
#print axioms Strips11.M3Arc.reserv_of_eq
#print axioms Strips11.M3Arc.reserv_of_ne
#print axioms Strips11.M3Arc.reserv_eff
#print axioms Strips11.M3Arc.reserv_idem
#print axioms Strips11.M3Arc.reserv_mem
#print axioms Strips11.M3Arc.reserv_valid
#print axioms Strips11.M3Arc.run_gate_left
#print axioms Strips11.M3Arc.run_gate_right
#print axioms Strips11.M3Arc.no_block_of_gate
#print axioms Strips11.M3Arc.wcnt_le_two_of_gating
#print axioms Strips11.M3Arc.minLen_le_mul_of_gating
#print axioms Strips11.M3Arc.minLen_le_sq_add
#print axioms Strips11.M3Arc.succ_iterate_n
#print axioms Strips11.M3Arc.succ_iterate_gap
#print axioms Strips11.M3Arc.gap_pos
#print axioms Strips11.M3Arc.gap_le
#print axioms Strips11.M3Arc.iterate_eq_self
#print axioms Strips11.M3Arc.chain_iterate
#print axioms Strips11.M3Arc.iterate_inj
#print axioms Strips11.M3Arc.sum_range_succ_iterate
#print axioms Strips11.M3Arc.gauss_id
#print axioms Strips11.M3Arc.gauss_up
#print axioms Strips11.M3Arc.sum_range_peel
#print axioms Strips11.M3Arc.two_block_arith
#print axioms Strips11.M3Arc.two_gate_sum
#print axioms Strips11.M3Arc.minLen_le_two_gate
#print axioms Strips11.M3Arc.sharp6_gate0
#print axioms Strips11.M3Arc.sharp6_gate1
#print axioms Strips11.M3Arc.sharp6_bound

-- GatingG.lean
#print axioms Strips11.M3G.sum_Icc_self_mul_two
#print axioms Strips11.M3G.two_mul_sum_rank
#print axioms Strips11.M3G.iterate_zero_eq
#print axioms Strips11.M3G.iterate_eq_self_lt
#print axioms Strips11.M3G.gap_eq_of_succ_iterate
#print axioms Strips11.M3G.gap_inj
#print axioms Strips11.M3G.dg_exists
#print axioms Strips11.M3G.dg_pos
#print axioms Strips11.M3G.dg_mem
#print axioms Strips11.M3G.dg_min
#print axioms Strips11.M3G.dg_le_gap
#print axioms Strips11.M3G.wcnt_le_add_dg
#print axioms Strips11.M3G.dg_le_rank
#print axioms Strips11.M3G.two_mul_sum_dg_le
#print axioms Strips11.M3G.sum_wcnt_le_of_cheap
#print axioms Strips11.M3G.sum_wcnt_le
#print axioms Strips11.M3G.minLen_le_of_gates
#print axioms Strips11.M3G.minLen_le_of_cheap_at
#print axioms Strips11.M3G.minLen_le_one_gate
#print axioms Strips11.M3G.half_mono
#print axioms Strips11.M3G.minLen_le_of_card_gates
#print axioms Strips11.M3G.arith_two_gate
#print axioms Strips11.M3G.minLen_le_two_gate_of_pair
#print axioms Strips11.M3G.one_gate_sum
#print axioms Strips11.M3G.length_le_sharp_via_rank
#print axioms Strips11.M3G.minLen_le_one_gate'
#print axioms Strips11.M3G.sharp6_attains_G_bound
#print axioms Strips11.M3G.check_one_gate_values
#print axioms Strips11.M3G.check_two_gate_values
#print axioms Strips11.M3G.check_G_strictly_decreasing
#print axioms Strips11.M3G.sharp6_G_law_applies
#print axioms Strips11.M3G.sharp6_via_two_gate_law
#print axioms Strips11.M3G.one_gate_law_tight_four
#print axioms Strips11.M3G.one_gate_law_tight_six
#print axioms Strips11.M3G.one_gate_law_tight_eight
#print axioms Strips11.M3G.one_gate_law_sharp_four
#print axioms Strips11.M3G.one_gate_law_sharp_six
#print axioms Strips11.M3G.one_gate_law_sharp_eight
#print axioms Strips11.M3G.one_gate_law_values

-- Gauge.lean
#print axioms Strips11.flipState_apply
#print axioms Strips11.flipState_involutive
#print axioms Strips11.flipLit_var
#print axioms Strips11.flipLit_val
#print axioms Strips11.flipLit_involutive
#print axioms Strips11.flipLit_injective
#print axioms Strips11.flipLit_twin
#print axioms Strips11.flipState_sat
#print axioms Strips11.flipState_set
#print axioms Strips11.flipAction_pre
#print axioms Strips11.flipAction_eff
#print axioms Strips11.flipAction_involutive
#print axioms Strips11.flipAction_injective
#print axioms Strips11.flipState_step
#print axioms Strips11.flipState_run
#print axioms Strips11.gauge_init
#print axioms Strips11.gauge_goal
#print axioms Strips11.gauge_acts
#print axioms Strips11.mem_gauge_acts
#print axioms Strips11.gauge_acts_rev
#print axioms Strips11.valid_map
#print axioms Strips11.solves_map
#print axioms Strips11.gauge_involutive
#print axioms Strips11.solvable_iff
#print axioms Strips11.minLen_gauge
#print axioms Strips11.exists_gauge_init_false
#print axioms Strips11.gauge_goal_card
#print axioms Strips11.gauge_acts_card
#print axioms Strips11.minLen_le_of_init_false
#print axioms Strips11.polyPlans_of_init_false
#print axioms Strips11.solves_of_acts_subset
#print axioms Strips11.minLen_acts_mono

-- Grne2.lean
#print axioms Strips11.Grne2.encv_lt
#print axioms Strips11.Grne2.rho_init
#print axioms Strips11.Grne2.rho_goal
#print axioms Strips11.Grne2.rho_step
#print axioms Strips11.Grne2.E7_reloc_lower
#print axioms Strips11.Grne2.plan30_solves
#print axioms Strips11.Grne2.plan30_len
#print axioms Strips11.Grne2.E7_solvable
#print axioms Strips11.Grne2.E7_minLen_le
#print axioms Strips11.Grne2.E7_minLen_ge
#print axioms Strips11.Grne2.E7_minLen
#print axioms Strips11.Grne2.E7_goal_card
#print axioms Strips11.Grne2.E7_goal_nonempty
#print axioms Strips11.Grne2.p20_len
#print axioms Strips11.Grne2.p31_len
#print axioms Strips11.Grne2.p50_len
#print axioms Strips11.Grne2.p61_len
#print axioms Strips11.Grne2.p20_solves
#print axioms Strips11.Grne2.p31_solves
#print axioms Strips11.Grne2.p50_solves
#print axioms Strips11.Grne2.p61_solves
#print axioms Strips11.Grne2.E7_sub_le
#print axioms Strips11.Grne2.E7_every_deletion_expensive
#print axioms Strips11.Grne2.not_GRne_two
#print axioms Strips11.Grne2.not_GRne_two'
#print axioms Strips11.Grne2.E7_increment_profile

-- GuardDet.lean
#print axioms Strips11.GuardDet.guard_unique
#print axioms Strips11.GuardDet.valid_at
#print axioms Strips11.GuardDet.exists_append_cons_of_mem
#print axioms Strips11.GuardDet.exists_three_cons
#print axioms Strips11.GuardDet.no_block_of_guard
#print axioms Strips11.GuardDet.writes_card_le_two
#print axioms Strips11.GuardDet.length_le_two_mul
#print axioms Strips11.GuardDet.minLen_le_two_mul
#print axioms Strips11.GuardDet.exTask_mem1
#print axioms Strips11.GuardDet.exTask_preDetermined
#print axioms Strips11.GuardDet.exTask_not_effectsDetermined
#print axioms Strips11.GuardDet.exTask_solves
#print axioms Strips11.GuardDet.exTask_minLen

-- HLegs.lean
#print axioms Strips11.M4H.sufZero_eq_Src
#print axioms Strips11.M4H.zState_eq_Tgt
#print axioms Strips11.M4H.cut_sufZero
#print axioms Strips11.M4H.h2_legs
#print axioms Strips11.M4H.h12
#print axioms Strips11.M4H.hlegs
#print axioms Strips11.M4H.cut_legs12
#print axioms Strips11.M4H.zst_eq_zState
#print axioms Strips11.M4H.hlegs_shift
#print axioms Strips11.M4H.tail_bound_step12
#print axioms Strips11.M4H.two_goal_law_of_leg3
#print axioms Strips11.M4H.tail_law_of_leg3

-- HamCriterion.lean
#print axioms Strips11.HamCrit.zeroIdx_val
#print axioms Strips11.HamCrit.topIdx_val
#print axioms Strips11.HamCrit.enum_congr
#print axioms Strips11.HamCrit.posn_spec
#print axioms Strips11.HamCrit.posn_s
#print axioms Strips11.HamCrit.rank_s
#print axioms Strips11.HamCrit.rank_init
#print axioms Strips11.HamCrit.rank_top
#print axioms Strips11.HamCrit.rank_step_le
#print axioms Strips11.HamCrit.rank_run_le
#print axioms Strips11.HamCrit.minLen_le_of_step_plan
#print axioms Strips11.HamCrit.valid_congr_acts
#print axioms Strips11.HamCrit.dist_ge_of_shortest
#print axioms Strips11.HamCrit.st_of_lt
#print axioms Strips11.HamCrit.st_zero
#print axioms Strips11.HamCrit.st_top
#print axioms Strips11.HamCrit.solvable_fullTaskOf
#print axioms Strips11.HamCrit.minLen_fullTaskOf_le
#print axioms Strips11.HamCrit.minLen_fullTaskOf_ge
#print axioms Strips11.HamCrit.minLen_fullTaskOf_eq
#print axioms Strips11.HamCrit.exists_geodesicEnum_of_minLen_top
#print axioms Strips11.HamCrit.exists_minLen_top_iff
#print axioms Strips11.HamCrit.solvable_of_minLen_top
#print axioms Strips11.HamCrit.exists_geodesicEnum_of_minLen_top'
#print axioms Strips11.HamCrit.exists_geodesicEnum_four
#print axioms Strips11.HamCrit.exists_geodesicEnum_three
#print axioms Strips11.HamCrit.exists_geodesicEnum_two
#print axioms Strips11.HamCrit.minLen_ge_of_potential
#print axioms Strips11.HamCrit.rank_lt
#print axioms Strips11.HamCrit.rank_potential
#print axioms Strips11.HamCrit.minLen_fullTaskOf_ge_via_potential
#print axioms Strips11.HamCrit.minLen_taskOf_eq
#print axioms Strips11.HamCrit.minLen_ne_top_of_no_geodesicEnum
#print axioms Strips11.HamCrit.steps_of_hamPath
#print axioms Strips11.HamCrit.noShortcut_of_datum
#print axioms Strips11.HamCrit.minLen_fullTaskOf_image_eq
#print axioms Strips11.HamCrit.exists_geodesicDatum_of_minLen_top
#print axioms Strips11.HamCrit.minLen_ne_top_of_no_geodesicDatum
#print axioms Strips11.HamCrit.minLen_ne_top_of_no_geodesicDatum_zero

-- Hamming.lean
#print axioms Strips11.Increment.not_GR
#print axioms Strips11.Increment.minLen_le_of_GRne
#print axioms Strips11.Increment.polyPlans_of_GRne
#print axioms Strips11.Increment.inNP_of_GRne
#print axioms Strips11.Increment.GRne_of_GRU
#print axioms Strips11.Increment.mem_fullGoal
#print axioms Strips11.Increment.fullGoal_sat_iff
#print axioms Strips11.Increment.solves_fullTask_iff
#print axioms Strips11.Increment.minLen_restrict_fullTask_eq_zero
#print axioms Strips11.Increment.dist_eq_increment
#print axioms Strips11.Increment.minLen_fullTask_le_of_GRU
#print axioms Strips11.Increment.dist_le_of_GRU
#print axioms Strips11.Increment.not_GRU_of_dist_gt
#print axioms Strips11.Increment.minLen_le_of_singleton_goal
#print axioms Strips11.Increment.valid_of_noBreak
#print axioms Strips11.Increment.run_sat_iff
#print axioms Strips11.Increment.eq_of_mem_goal
#print axioms Strips11.Increment.goal_of_spawnCert
#print axioms Strips11.Increment.solves_of_spawnCert
#print axioms Strips11.Increment.length_le_card_of_nodup
#print axioms Strips11.Increment.exists_plan_le_card
#print axioms Strips11.Increment.solvable_of_spawnCert
#print axioms Strips11.Increment.not_Dichotomy
#print axioms Strips11.Increment.dichotomy_product_bound_on
#print axioms Strips11.Increment.dichotomyOn_nonvacuous
#print axioms Strips11.Increment.exTask_spawnCert
#print axioms Strips11.Increment.exTask_cons
#print axioms Strips11.Increment.exTask_solves
#print axioms Strips11.Increment.exTask_not_rankable
#print axioms Strips11.Increment.exTask_minLen
#print axioms Strips11.Increment.not_GRne_zero
#print axioms Strips11.Increment.applyW_bot
#print axioms Strips11.Increment.applyW_set
#print axioms Strips11.Increment.valid_of_preOk
#print axioms Strips11.Increment.solves_of_supplyCert
#print axioms Strips11.Increment.exists_plan_le_card_of_supplyCert
#print axioms Strips11.Increment.supTask_cons
#print axioms Strips11.Increment.supTask_supplyCert
#print axioms Strips11.Increment.supTask_solves
#print axioms Strips11.Increment.supTask_not_rankable
#print axioms Strips11.Increment.preOk_of_noBreak
#print axioms Strips11.Increment.supplyCert_of_spawnCert

-- Hole6.lean
#print axioms Strips11.HoleSix.rho6_init
#print axioms Strips11.HoleSix.rho6_goal
#print axioms Strips11.HoleSix.rho6_step
#print axioms Strips11.HoleSix.T6_reloc_lower
#print axioms Strips11.HoleSix.plan51_solves6
#print axioms Strips11.HoleSix.T6_solvable
#print axioms Strips11.HoleSix.T6_goal_card
#print axioms Strips11.HoleSix.T6_violates
#print axioms Strips11.HoleSix.not_reloc_le_n_mul_goalCard
#print axioms Strips11.HoleSix.T6_minLen
#print axioms Strips11.HoleSix.flat_profile
#print axioms Strips11.HoleSix.no_len_le_n_mul_goalCard
#print axioms Strips11.HoleSix.T6_hasRelCycle
#print axioms Strips11.HoleSix.T6_not_rankable
#print axioms Strips11.HoleSix.T6_reloc_le_sq

-- Hole8.lean
#print axioms Strips11.Hole8.encv_lt
#print axioms Strips11.Hole8.rho_init
#print axioms Strips11.Hole8.rho_goal
#print axioms Strips11.Hole8.rho_step
#print axioms Strips11.Hole8.T8_reloc_lower
#print axioms Strips11.Hole8.plan51_solves
#print axioms Strips11.Hole8.plan51_len
#print axioms Strips11.Hole8.T8_solvable
#print axioms Strips11.Hole8.T8_minLen_le
#print axioms Strips11.Hole8.T8_minLen_ge
#print axioms Strips11.Hole8.T8_minLen
#print axioms Strips11.Hole8.T8_goal_card
#print axioms Strips11.Hole8.T8_sharp
#print axioms Strips11.Hole8.T8_reloc_sharp

-- HoleBound.lean
#print axioms Strips11.Witness.run_concat_last
#print axioms Strips11.Witness.valid_concat_last
#print axioms Strips11.Witness.valid_restrictTask
#print axioms Strips11.Witness.eq_set_of_agree
#print axioms Strips11.Witness.set_congr_of_agree
#print axioms Strips11.Witness.lit_eq_of_var_val
#print axioms Strips11.Witness.goal_var_surj
#print axioms Strips11.Witness.eq_of_total_goal_sat
#print axioms Strips11.Witness.minLen_le_succ_of_total_goal
#print axioms Strips11.Witness.minLen_le_of_HoleGRne
#print axioms Strips11.Witness.holeBound_of_HoleGRne
#print axioms Strips11.Witness.minLen_le_of_holeBound
#print axioms Strips11.Witness.polyPlans_of_holeBound
#print axioms Strips11.Witness.inNP_of_holeBound
#print axioms Strips11.Witness.writesTo_self
#print axioms Strips11.Witness.reachSet_zero
#print axioms Strips11.Witness.reachSet_succ
#print axioms Strips11.Witness.reachSet_mono
#print axioms Strips11.Witness.reachSet_mono_le
#print axioms Strips11.Witness.writesTo_step
#print axioms Strips11.Witness.clo_mono
#print axioms Strips11.Witness.lit_eq_of_sat_set
#print axioms Strips11.Witness.plan_of_reach
#print axioms Strips11.Witness.reach_of_plan
#print axioms Strips11.Witness.card_lit
#print axioms Strips11.Witness.reachSet_card_le
#print axioms Strips11.Witness.reachSet_stabilises
#print axioms Strips11.Witness.reachSet_le_two_n
#print axioms Strips11.Witness.minLen_le_two_n_of_goal_card_le_one

-- HubCert.lean
#print axioms Strips11.HubCert.rw_init
#print axioms Strips11.HubCert.rw_goal
#print axioms Strips11.HubCert.rw_step
#print axioms Strips11.HubCert.wlength_lower_aux
#print axioms Strips11.HubCert.hub_forced
#print axioms Strips11.HubCert.hub_forced_attained
#print axioms Strips11.HubCert.track_le_ten

-- IdealDelete.lean
#print axioms Strips11.IdealDelete.ideal_below
#print axioms Strips11.IdealDelete.ideal_compl_above
#print axioms Strips11.IdealDelete.below_sub_compl_above
#print axioms Strips11.IdealDelete.rcnt_zero
#print axioms Strips11.IdealDelete.rcnt_succ_of_not
#print axioms Strips11.IdealDelete.rcnt_succ_of_yes
#print axioms Strips11.IdealDelete.rcnt_len_eq
#print axioms Strips11.IdealDelete.rcnt_even_of_kept
#print axioms Strips11.IdealDelete.step_kept
#print axioms Strips11.IdealDelete.step_del
#print axioms Strips11.IdealDelete.ideal_delete_valid
#print axioms Strips11.IdealDelete.ideal_odd

-- IdealOpt.lean
#print axioms Strips11.IdealOpt.mem_delIdx
#print axioms Strips11.IdealOpt.run_noWrite
#print axioms Strips11.IdealOpt.step_comm
#print axioms Strips11.IdealOpt.run_step_comm
#print axioms Strips11.IdealOpt.indep
#print axioms Strips11.IdealOpt.kept_indep
#print axioms Strips11.IdealOpt.projI_valid
#print axioms Strips11.IdealOpt.projR_valid
#print axioms Strips11.IdealOpt.delIdx_length_add
#print axioms Strips11.IdealOpt.projI_length_add
#print axioms Strips11.IdealOpt.ideal_opt
#print axioms Strips11.IdealOpt.ideal_opt_cor

-- Interface.lean
#print axioms Strips11.Interface.agree_refl
#print axioms Strips11.Interface.Agree.symm
#print axioms Strips11.Interface.Agree.trans
#print axioms Strips11.Interface.sat_congr
#print axioms Strips11.Interface.agree_step_self
#print axioms Strips11.Interface.agree_step_in
#print axioms Strips11.Interface.agree_step_out
#print axioms Strips11.Interface.agree_run_of_noWrite
#print axioms Strips11.Interface.agree_run_nil
#print axioms Strips11.Interface.agree_run
#print axioms Strips11.Interface.valid_of_agree
#print axioms Strips11.Interface.agree_run_filter
#print axioms Strips11.Interface.mem_sub_acts
#print axioms Strips11.Interface.mem_sub_goal
#print axioms Strips11.Interface.sub_acts_subset
#print axioms Strips11.Interface.sub_init
#print axioms Strips11.Interface.valid_mono
#print axioms Strips11.Interface.valid_sub
#print axioms Strips11.Interface.valid_filter
#print axioms Strips11.Interface.length_filter_add
#print axioms Strips11.Interface.filter_solves_sub
#print axioms Strips11.Interface.minLen_le_add_of_plans
#print axioms Strips11.Interface.le_minLen_add
#print axioms Strips11.Interface.minLen_add_of_readOnly
#print axioms Strips11.NoTruth.step_allFalse
#print axioms Strips11.NoTruth.run_allFalse
#print axioms Strips11.NoTruth.not_solvable_of_needsTrue
#print axioms Strips11.NoTruth.not_solvable_of_fixed
#print axioms Strips11.NoTruth.laneTask_not_solvable

-- Inv.lean
#print axioms Strips11.M3Inv.bool_absurd
#print axioms Strips11.M3Inv.shaped2_up
#print axioms Strips11.M3Inv.shaped2_dn
#print axioms Strips11.M3Inv.shaped2_seedUp
#print axioms Strips11.M3Inv.shaped2_seedDn
#print axioms Strips11.M3Inv.shaped2_jumpUp
#print axioms Strips11.M3Inv.shaped2_jumpDn
#print axioms Strips11.M3Inv.allShaped2_upChain
#print axioms Strips11.M3Inv.allShaped2_dnChain
#print axioms Strips11.M3Inv.allShaped2_roundA0
#print axioms Strips11.M3Inv.allShaped2_roundB0
#print axioms Strips11.M3Inv.allShaped2_roundAj
#print axioms Strips11.M3Inv.allShaped2_roundBj
#print axioms Strips11.M3Inv.allShaped2_roundBj'
#print axioms Strips11.M3Inv.allShaped2_stages
#print axioms Strips11.M3Inv.allShaped2_plan
#print axioms Strips11.M3Inv.shaped2_of_mem_acts
#print axioms Strips11.M3Inv.step_val
#print axioms Strips11.M3Inv.pref_iff
#print axioms Strips11.M3Inv.good_step
#print axioms Strips11.M3Inv.inv_valid
#print axioms Strips11.M3Inv.init_pref
#print axioms Strips11.M3Inv.solves_last
#print axioms Strips11.M3Inv.ones_pos_of
#print axioms Strips11.M3Inv.ones_append
#print axioms Strips11.M3Inv.ones_last
#print axioms Strips11.M3Inv.pass_full_aux
#print axioms Strips11.M3Inv.passes_full
#print axioms Strips11.M3Inv.ones_every
#print axioms Strips11.M3Inv.minLen_ge_n

-- IvCross.lean
#print axioms Strips11.M1Iv.tgt_zero
#print axioms Strips11.M1Iv.src_last
#print axioms Strips11.M1Iv.src_not_last
#print axioms Strips11.M1Iv.iv_last
#print axioms Strips11.M1Iv.iv_start
#print axioms Strips11.M1Iv.eq_tgt
#print axioms Strips11.M1Iv.goal_not_iv
#print axioms Strips11.M1Iv.iv_set_zero
#print axioms Strips11.M1Iv.iv_set_last
#print axioms Strips11.M1Iv.iv_set_true_le
#print axioms Strips11.M1Iv.iv_set_true_eq
#print axioms Strips11.M1Iv.iv_set_false_eq
#print axioms Strips11.M1Iv.iv_set_false_gt
#print axioms Strips11.M1Iv.iv_step
#print axioms Strips11.M1Iv.tgt_at
#print axioms Strips11.M1Iv.iv_tgt_q
#print axioms Strips11.M1Iv.iv_main
#print axioms Strips11.M1Iv.leg2_crossing
#print axioms Strips11.M1Iv.leg2_length
#print axioms Strips11.M1Iv.valid_srcTask_iff
#print axioms Strips11.M1Iv.minLen_src_ge
#print axioms Strips11.M1Iv.suf0_true_iff
#print axioms Strips11.M1Iv.suf0_eq_src
#print axioms Strips11.M1Iv.minLen_three_ge
#print axioms Strips11.M1Iv.valid_tgtTask_iff
#print axioms Strips11.M1Iv.minLen_three_leg
#print axioms Strips11.M1Iv.three_leg_exact

-- Justify.lean
#print axioms Strips11.Justify.eq_take_getElem_take_getElem_drop
#print axioms Strips11.Justify.exists_index_of_mem_take_drop
#print axioms Strips11.Justify.effAt_getElem
#print axioms Strips11.Justify.preAt_getElem
#print axioms Strips11.Justify.lt_length_of_effAt
#print axioms Strips11.Justify.lt_length_of_preAt
#print axioms Strips11.Justify.nxt_le
#print axioms Strips11.Justify.nxt_lt_iff
#print axioms Strips11.Justify.nxt_spec
#print axioms Strips11.Justify.nxt_min
#print axioms Strips11.Justify.nxt_le_of
#print axioms Strips11.Justify.nxt_le_of_eff
#print axioms Strips11.Justify.nxt_gt
#print axioms Strips11.Justify.exists_read_between
#print axioms Strips11.Justify.justR_spec
#print axioms Strips11.Justify.justR_isSome
#print axioms Strips11.Justify.justR_inj
#print axioms Strips11.Justify.rIter_zero
#print axioms Strips11.Justify.rIter_succ
#print axioms Strips11.Justify.rIter_one
#print axioms Strips11.Justify.rIter_add
#print axioms Strips11.Justify.rIter_add_one
#print axioms Strips11.Justify.rIter_le
#print axioms Strips11.Justify.exists_rIter_none
#print axioms Strips11.Justify.lev_spec
#print axioms Strips11.Justify.lev_min
#print axioms Strips11.Justify.lev_pos
#print axioms Strips11.Justify.lev_succ
#print axioms Strips11.Justify.exists_term_iter
#print axioms Strips11.Justify.rIter_inj
#print axioms Strips11.Justify.card_level_le_terms
#print axioms Strips11.Justify.card_eq_sum_lev
#print axioms Strips11.Justify.card_terms_le
#print axioms Strips11.Justify.card_written_le
#print axioms Strips11.Justify.card_terms_le_written
#print axioms Strips11.Justify.lev_le_length
#print axioms Strips11.Justify.lev_le_depth
#print axioms Strips11.Justify.depth_le_length
#print axioms Strips11.Justify.one_le_depth
#print axioms Strips11.Justify.length_le_n_mul_depth
#print axioms Strips11.Justify.length_le_written_mul_depth
#print axioms Strips11.Justify.exists_shortest_justified
#print axioms Strips11.Justify.exists_justified_depth
#print axioms Strips11.Justify.justDepth_spec
#print axioms Strips11.Justify.minLen_le_n_mul_justDepth
#print axioms Strips11.Justify.polyDepth_of_depthBound
#print axioms Strips11.Justify.polyPlans_of_polyDepth
#print axioms Strips11.Justify.polyPlans_of_depthBound
#print axioms Strips11.Justify.inNP_of_depthBound
#print axioms Strips11.Justify.justR_wvar_ne
#print axioms Strips11.Justify.chainVars_length
#print axioms Strips11.Justify.dedup_chainVars_le
#print axioms Strips11.Justify.lev_eq_distinct_add_laps
#print axioms Strips11.Justify.lev_le_n_add_laps
#print axioms Strips11.Justify.depth_le_n_add
#print axioms Strips11.Justify.justDepth_le_depth
#print axioms Strips11.Justify.polyPlans_of_lapBound

-- KFlip.lean
#print axioms Strips11.M2K.cpA_pre_var
#print axioms Strips11.M2K.cpA_pre_val
#print axioms Strips11.M2K.cpA_eff_var
#print axioms Strips11.M2K.cpA_eff_val
#print axioms Strips11.M2K.flA_pre_var
#print axioms Strips11.M2K.flA_pre_val
#print axioms Strips11.M2K.flA_eff_var
#print axioms Strips11.M2K.flA_eff_val
#print axioms Strips11.M2K.gAd_pre_val
#print axioms Strips11.M2K.gAd_pre_var
#print axioms Strips11.M2K.gAd_eff_var
#print axioms Strips11.M2K.gAd_eff_val
#print axioms Strips11.M2K.gBd_pre_val
#print axioms Strips11.M2K.gBd_pre_var
#print axioms Strips11.M2K.gBd_eff_var
#print axioms Strips11.M2K.gBd_eff_val
#print axioms Strips11.M2K.ifst_val
#print axioms Strips11.M2K.jtop_val
#print axioms Strips11.M2K.ifst_ne_jtop
#print axioms Strips11.M2K.pos_ext
#print axioms Strips11.M2K.step_eff_val
#print axioms Strips11.M2K.step_ne
#print axioms Strips11.M2K.run_append_one
#print axioms Strips11.M2K.ev_invol
#print axioms Strips11.M2K.sg_succ
#print axioms Strips11.M2K.tr_zero
#print axioms Strips11.M2K.tr_invol
#print axioms Strips11.M2K.tr_succ
#print axioms Strips11.M2K.tr_neutral_or
#print axioms Strips11.M2K.aim_top
#print axioms Strips11.M2K.aim_low
#print axioms Strips11.M2K.aim_spec
#print axioms Strips11.M2K.tr_vj
#print axioms Strips11.M2K.actAt_pre_var
#print axioms Strips11.M2K.actAt_pre_val
#print axioms Strips11.M2K.actAt_eff_var
#print axioms Strips11.M2K.actAt_eff_val
#print axioms Strips11.M2K.actAt_mem
#print axioms Strips11.M2K.ev_tr
#print axioms Strips11.M2K.upA_succ
#print axioms Strips11.M2K.length_upA
#print axioms Strips11.M2K.run_upA
#print axioms Strips11.M2K.valid_upA
#print axioms Strips11.M2K.length_blk
#print axioms Strips11.M2K.run_blk
#print axioms Strips11.M2K.valid_blk
#print axioms Strips11.M2K.fillA_irrel
#print axioms Strips11.M2K.arith_fill
#print axioms Strips11.M2K.length_fillA
#print axioms Strips11.M2K.run_fillA
#print axioms Strips11.M2K.valid_fillA
#print axioms Strips11.M2K.downA_succ
#print axioms Strips11.M2K.length_downA
#print axioms Strips11.M2K.actAt_pre_aim
#print axioms Strips11.M2K.actAt_eff_goal
#print axioms Strips11.M2K.run_downA
#print axioms Strips11.M2K.valid_downA
#print axioms Strips11.M2K.gateAct_mem
#print axioms Strips11.M2K.gateAct_pre
#print axioms Strips11.M2K.gateAct_eff
#print axioms Strips11.M2K.cmpA_mem
#print axioms Strips11.M2K.cmpA_pre
#print axioms Strips11.M2K.cmpA_eff
#print axioms Strips11.M2K.gAd_pre_sat
#print axioms Strips11.M2K.gBd_pre_sat
#print axioms Strips11.M2K.edge_pre
#print axioms Strips11.M2K.edge_eff
#print axioms Strips11.M2K.length_sweepTop
#print axioms Strips11.M2K.run_sweepTop
#print axioms Strips11.M2K.valid_sweepTop
#print axioms Strips11.M2K.length_sweepEdge
#print axioms Strips11.M2K.run_sweepEdge
#print axioms Strips11.M2K.valid_sweepEdge
#print axioms Strips11.M2K.rho_succ
#print axioms Strips11.M2K.rho_top
#print axioms Strips11.M2K.ev_not
#print axioms Strips11.M2K.trapped_top
#print axioms Strips11.M2K.trapped_state_set
#print axioms Strips11.M2K.trapped_edges_step
#print axioms Strips11.M2K.trapped_gBd_step
#print axioms Strips11.M2K.trapped_step
#print axioms Strips11.M2K.trapped_run
#print axioms Strips11.M2K.all_bad_trivial
#print axioms Strips11.M2K.boot_cases
#print axioms Strips11.M2K.plan_of_false
#print axioms Strips11.M2K.arith_two
#print axioms Strips11.M2K.arith_main
#print axioms Strips11.M2K.two_mul_minLen_le
#print axioms Strips11.M2K.gateT_mem_KFlip
#print axioms Strips11.M2K.gateT_bound'
#print axioms Strips11.M2K.flipT_mem_KFlip

-- KShape.lean
#print axioms Strips11.KShape.tri_double
#print axioms Strips11.KShape.T_solvable
#print axioms Strips11.KShape.T_goal_nonempty
#print axioms Strips11.KShape.restrict_T_card
#print axioms Strips11.KShape.restrict_T_minLen_le
#print axioms Strips11.KShape.deletion_increment
#print axioms Strips11.KShape.marginal_ratio
#print axioms Strips11.KShape.no_linear_goal_cost
#print axioms Strips11.KShape.not_GRne
#print axioms Strips11.KShape.not_HoleGRne
#print axioms Strips11.KShape.not_GRne'
#print axioms Strips11.KShape.exists_goal_card_eq_tri
#print axioms Strips11.KShape.shape
#print axioms Strips11.KShape.justDepth_quadratic
#print axioms Strips11.KShape.lap_quadratic
#print axioms Strips11.KShape.T_helper_last
#print axioms Strips11.KShape.not_GRpoly_of_lt_tri
#print axioms Strips11.KShape.isPoly_mul_self
#print axioms Strips11.KShape.polyPlans_of_GRpoly
#print axioms Strips11.KShape.shape_sandwich
#print axioms Strips11.KShape.not_GRU
#print axioms Strips11.KShape.not_GRpolyU
#print axioms Strips11.KShape.not_exists_GRne
#print axioms Strips11.KShape.isPoly_tri
#print axioms Strips11.KShape.polyPlans_of_GRpoly_tri
#print axioms Strips11.KShape.holeBoundPoly_quadratic
#print axioms Strips11.KShape.holeBound_const
#print axioms Strips11.KShape.level_bound_iff
#print axioms Strips11.KShape.exists_free_deletion
#print axioms Strips11.KShape.one_literal_carries_all

-- Kernel.lean
#print axioms Strips11.M1Kernel.writes_le_one_of_unread
#print axioms Strips11.M1Kernel.mem_readSet_iff
#print axioms Strips11.M1Kernel.not_mem_readSet_iff
#print axioms Strips11.M1Kernel.kernelSet_subset_bipolar
#print axioms Strips11.M1Kernel.kernelSet_subset_read
#print axioms Strips11.M1Kernel.minLen_succ_le_of_writeBound
#print axioms Strips11.M1Kernel.minLen_succ_le_kernel
#print axioms Strips11.M1Kernel.kernelSet_card_le
#print axioms Strips11.M1Kernel.minLen_le_pow_kernel
#print axioms Strips11.M1Kernel.minLen_le_pow_bipolar_of_kernel
#print axioms Strips11.M1Kernel.minLen_le_quadratic_of_few_read
#print axioms Strips11.M1Kernel.writes_le_one_of_notMem_kernel
#print axioms Strips11.M1Kernel.mem_kernel_of_two_le_writes
#print axioms Strips11.M1Kernel.exTask_solvable
#print axioms Strips11.M1Kernel.exTask_readSet
#print axioms Strips11.M1Kernel.exTask_bipolarSet
#print axioms Strips11.M1Kernel.exTask_kernelSet
#print axioms Strips11.M1Kernel.exTask_kernel_card
#print axioms Strips11.M1Kernel.exTask_bipolar_card

-- KernelCascade.lean
#print axioms Strips11.M7K.AL_le_one
#print axioms Strips11.M7K.AL_of_eq
#print axioms Strips11.M7K.AL_of_ne
#print axioms Strips11.M7K.step_AL
#print axioms Strips11.M7K.kernel_aux
#print axioms Strips11.M7K.kernel_cascade
#print axioms Strips11.M7K.cascade_id
#print axioms Strips11.M7K.bne_neg
#print axioms Strips11.M7K.FR_lic
#print axioms Strips11.M7K.FR_init_aligned
#print axioms Strips11.M7K.FR_mem_goal
#print axioms Strips11.M7K.FR_lower
#print axioms Strips11.M7K.FR_exact
#print axioms Strips11.M7K.level_law
#print axioms Strips11.M7K.chain_length_le
#print axioms Strips11.M7K.copy_ring_level

-- L4Energy.lean
#print axioms Strips11.M5L4.eff_valid
#print axioms Strips11.M5L4.eff_length_le
#print axioms Strips11.M5L4.exists_eff_of_valid
#print axioms Strips11.M5L4.exists_plan_length_le_of_descends
#print axioms Strips11.M5L4.cycState_sat
#print axioms Strips11.M5L4.cycState_sat'
#print axioms Strips11.M5L4.cycState_eff
#print axioms Strips11.M5L4.cyc_step
#print axioms Strips11.M5L4.cyc_ne
#print axioms Strips11.M5L4.not_descends_of_conflict
#print axioms Strips11.M5L4.run_append
#print axioms Strips11.M5L4.valid_append
#print axioms Strips11.M5L4.reachable_step
#print axioms Strips11.M5L4.cycState_sat_step
#print axioms Strips11.M5L4.not_descendsReach_of_conflict
#print axioms Strips11.M5L4.p6a_mem
#print axioms Strips11.M5L4.p6b_mem
#print axioms Strips11.M5L4.path6_not_descends
#print axioms Strips11.M5L4.p6_cycState_reachable
#print axioms Strips11.M5L4.path6_not_descends_reachable
#print axioms Strips11.M5L4.p6_init_two_cycle
#print axioms Strips11.M5L4.p6_long_runs

-- Laps.lean
#print axioms Strips11.M4Laps.LConf.nxt_false
#print axioms Strips11.M4Laps.LConf.nxt_true
#print axioms Strips11.M4Laps.LConf.val_eq_none
#print axioms Strips11.M4Laps.LConf.nxtMove_of_some
#print axioms Strips11.M4Laps.LConf.nxtSplit_of_some
#print axioms Strips11.M4Laps.LConf.nxtMove_apply
#print axioms Strips11.M4Laps.LConf.nxtSplit_apply
#print axioms Strips11.M4Laps.has_some_of_holds
#print axioms Strips11.M4Laps.nxtMove_val
#print axioms Strips11.M4Laps.nxtSplit_val
#print axioms Strips11.M4Laps.stepOk_toStep
#print axioms Strips11.M4Laps.runOk_toRun
#print axioms Strips11.M4Laps.mem_pairs
#print axioms Strips11.M4Laps.mem_labels
#print axioms Strips11.M4Laps.labels_nxtMove
#print axioms Strips11.M4Laps.labels_nxtSplit
#print axioms Strips11.M4Laps.labels_step
#print axioms Strips11.M4Laps.labels_mono
#print axioms Strips11.M4Laps.pairsAll_subset
#print axioms Strips11.M4Laps.pairs_card_le
#print axioms Strips11.M4Laps.labels_card_le
#print axioms Strips11.M4Laps.pairsAll_card_le
#print axioms Strips11.M4Laps.ofCfg_val
#print axioms Strips11.M4Laps.exists_labelled_step
#print axioms Strips11.M4Laps.exists_labelled_run
#print axioms Strips11.M4Laps.polyPlans_of_polyExc
#print axioms Strips11.M4Laps.inNP_of_polyExc

-- LapsAppend.lean
#print axioms Strips11.M3Append.lfinal_append
#print axioms Strips11.M3Append.pairsAll_append
#print axioms Strips11.M3Append.pairs_lfinal_subset_pairsAll
#print axioms Strips11.M3Append.runOk_append
#print axioms Strips11.M3Append.pairs_nxtSplit_card
#print axioms Strips11.M3Append.exists_some_pair
#print axioms Strips11.M3Append.pairs_nxtMove_eq
#print axioms Strips11.M3Append.pairs_nxtMove_card
#print axioms Strips11.M3Append.pairs_card_step
#print axioms Strips11.M3Append.pairs_card_mono
#print axioms Strips11.M3Append.pairsAll_append_card_le
#print axioms Strips11.M3Append.excess_append_ge

-- LastOrder.lean
#print axioms Strips11.LastOrder.step_of_ne
#print axioms Strips11.LastOrder.run_no_write
#print axioms Strips11.LastOrder.exists_last_write
#print axioms Strips11.LastOrder.post_unique
#print axioms Strips11.LastOrder.pre_len_unique
#print axioms Strips11.LastOrder.append_last_decomp
#print axioms Strips11.LastOrder.lastWrite_pre_len_eq
#print axioms Strips11.LastOrder.dep_later
#print axioms Strips11.LastOrder.lwRank_eq
#print axioms Strips11.LastOrder.lwRank_le
#print axioms Strips11.LastOrder.dep_rank_lt
#print axioms Strips11.LastOrder.no_dep_cycle
#print axioms Strips11.LastOrder.no_neg_total_rel
#print axioms Strips11.LastOrder.no_neg_total
#print axioms Strips11.LastOrder.exists_nonneg_last_write
#print axioms Strips11.LastOrder.posTask_solves
#print axioms Strips11.LastOrder.minLen_posTask
#print axioms Strips11.LastOrder.positive_does_not_point_backward
#print axioms Strips11.LastOrder.run_cons
#print axioms Strips11.LastOrder.gState_empty
#print axioms Strips11.LastOrder.step_gState
#print axioms Strips11.LastOrder.exists_plan_from_gState
#print axioms Strips11.LastOrder.exists_plan_card_of_schedule
#print axioms Strips11.LastOrder.minLen_le_of_schedule
#print axioms Strips11.LastOrder.cycTask_goal
#print axioms Strips11.LastOrder.cycTask_prod
#print axioms Strips11.LastOrder.minLen_cycTask
#print axioms Strips11.LastOrder.minLen_cycTask_le

-- LastStep.lean
#print axioms Strips11.LastStep.run_concat
#print axioms Strips11.LastStep.valid_concat
#print axioms Strips11.LastStep.exists_append_singleton
#print axioms Strips11.LastStep.val_eq_not_of_ne
#print axioms Strips11.LastStep.sat_twin_of_not_sat
#print axioms Strips11.LastStep.lit_eq_of_var_val
#print axioms Strips11.LastStep.last_eff_mem_goal
#print axioms Strips11.LastStep.last_pre_ne_eff
#print axioms Strips11.LastStep.last_pre_trichotomy
#print axioms Strips11.LastStep.minLen_le_succ_of_flip
#print axioms Strips11.LastStep.increment_le_one_or_helper
#print axioms Strips11.LastStep.exists_increment_le_one_of_no_helper
#print axioms Strips11.LastStep.valid_of_acts_eq
#print axioms Strips11.LastStep.polyPlans_iff_totalGoal
#print axioms Strips11.LastStep.exists_sibling_of_card
#print axioms Strips11.LastStep.minLen_le_of_goalCard_pred_bound
#print axioms Strips11.LastStep.holeBound_of_goalCard_pred
#print axioms Strips11.LastStep.minLen_le_of_totalGoal_bound

-- LevMech.lean
#print axioms Strips11.LevMech.levCard_le_mult
#print axioms Strips11.LevMech.one_le_levCard_self
#print axioms Strips11.LevMech.one_le_levMult
#print axioms Strips11.LevMech.level_card_eq_sum_levCard
#print axioms Strips11.LevMech.length_le_depth_mul_mult
#print axioms Strips11.LevMech.posCnt_le_depth_mul_mult
#print axioms Strips11.LevMech.exists_shortest_length_le
#print axioms Strips11.LevMech.levels_gt_of_sq_lt_minLen
#print axioms Strips11.LevMech.path6_levels
#print axioms Strips11.LevMech.path6_levels_ge_seven
#print axioms Strips11.LevMech.not_levelBound_one
#print axioms Strips11.LevMech.polyPlans_of_levelBound
#print axioms Strips11.LevMech.minLen_le_justDepth_mul_of_mult
#print axioms Strips11.LevMech.minLen_le_sq_of_bounds
#print axioms Strips11.LevMech.levelBound_of_depthBound
#print axioms Strips11.LevMech.wcnt_eq_sum_positions
#print axioms Strips11.LevMech.wcnt_eq_posCnt
#print axioms Strips11.LevMech.wcnt_le_depth_mul_mult
#print axioms Strips11.LevMech.length_le_n_mul_depth_mul_mult
#print axioms Strips11.LevMech.levMult_le_wcnt

-- LexPot.lean
#print axioms Strips11.LexPot.lexLt_irrefl
#print axioms Strips11.LexPot.lexLt_trans
#print axioms Strips11.LexPot.lexLt_asymm
#print axioms Strips11.LexPot.desc_singleton
#print axioms Strips11.LexPot.desc_head_lt
#print axioms Strips11.LexPot.desc_nodup
#print axioms Strips11.LexPot.nodup_box_bound
#print axioms Strips11.LexPot.potL_head
#print axioms Strips11.LexPot.potL_ne_nil
#print axioms Strips11.LexPot.potL_length
#print axioms Strips11.LexPot.potL_mem
#print axioms Strips11.LexPot.potL_desc
#print axioms Strips11.LexPot.lex_run_bound
#print axioms Strips11.LexPot.lex_minLen_bound
#print axioms Strips11.LexPot.not_descends_of_cycle
#print axioms Strips11.LexPot.not_descends_of_same_pre
#print axioms Strips11.LexPot.st_zero
#print axioms Strips11.LexPot.st_pre
#print axioms Strips11.LexPot.st_step
#print axioms Strips11.LexPot.reachable_st
#print axioms Strips11.LexPot.step_allFalse
#print axioms Strips11.LexPot.step_unit
#print axioms Strips11.LexPot.unit_ne_st
#print axioms Strips11.LexPot.gateT_effective_cycle
#print axioms Strips11.LexPot.gateT_no_potential
#print axioms Strips11.LexPot.gateT_no_lex_potential
#print axioms Strips11.LexPot.eff_append
#print axioms Strips11.LexPot.run_cycle
#print axioms Strips11.LexPot.eff_cycle
#print axioms Strips11.LexPot.gateT_long_runs
#print axioms Strips11.LexPot.gateT_not_descendsReach
#print axioms Strips11.LexPot.descends_to_reach
#print axioms Strips11.LexPot.gateT_not_descends
#print axioms Strips11.LexPot.lex_minLen_bound_one

-- LitPotential.lean
#print axioms Strips11.Witness.le_psi
#print axioms Strips11.Witness.psi_init
#print axioms Strips11.Witness.psi_step
#print axioms Strips11.Witness.psi_run_le
#print axioms Strips11.Witness.litPotential_le_length

-- Locks.lean
#print axioms Strips11.M3Lock.lit_eq_of
#print axioms Strips11.M3Lock.nxt_false_val
#print axioms Strips11.M3Lock.nxt_true_val
#print axioms Strips11.M3Lock.pre_eq_of_holds
#print axioms Strips11.M3Lock.established_only_by_own_eff
#print axioms Strips11.M3Lock.broken_only_by_own_pre
#print axioms Strips11.M3Lock.frozen_step
#print axioms Strips11.M3Lock.frozen_step_label
#print axioms Strips11.M3Lock.frozen_run
#print axioms Strips11.M3Lock.frozen_run_label
#print axioms Strips11.M3Lock.frozen_no_consumption
#print axioms Strips11.M3Lock.frozen_no_writer
#print axioms Strips11.M3Lock.holds_nxt_eff
#print axioms Strips11.M3Lock.step_potential
#print axioms Strips11.M3Lock.step_pre_of_destroy
#print axioms Strips11.M3Lock.countC_le_countW_add
#print axioms Strips11.M3Lock.countC_le_countW
#print axioms Strips11.M3Lock.countC_lt_countW
#print axioms Strips11.M3Lock.countC_le_countP
#print axioms Strips11.M3Lock.frozen_countC
#print axioms Strips11.M3Lock.frozen_countW_zero
#print axioms Strips11.M3Lock.frozen_countW_le_one
#print axioms Strips11.M3Lock.frozen_one_writer
#print axioms Strips11.M3Lock.pinned_label
#print axioms Strips11.M3Lock.pinned_run
#print axioms Strips11.M3Lock.full_only_flips
#print axioms Strips11.M3Lock.full_preserved
#print axioms Strips11.M3Lock.uniqueProducer_of_filter
#print axioms Strips11.M3Lock.uniqueConsumer_of_filter
#print axioms Strips11.M3Lock.countW_eq_countA_of_uniqueProducer
#print axioms Strips11.M3Lock.consumption_forces_rebuild
#print axioms Strips11.M3Lock.countP_le_countA_of_uniqueConsumer
#print axioms Strips11.M3Lock.consumption_le_consumer
#print axioms Strips11.M3Lock.engine1_producer_plus
#print axioms Strips11.M3Lock.engine1_consumer_plus
#print axioms Strips11.M3Lock.engine1_producer_minus
#print axioms Strips11.M3Lock.engine1_consumer_minus
#print axioms Strips11.M3Lock.engine1_rebuild_plus
#print axioms Strips11.M3Lock.engine1_rebuild_minus

-- M10Cert.lean
#print axioms Strips11.M10Cert.encv_lt
#print axioms Strips11.M10Cert.rho_init
#print axioms Strips11.M10Cert.rho_goal
#print axioms Strips11.M10Cert.rho_step_0
#print axioms Strips11.M10Cert.rho_step_1
#print axioms Strips11.M10Cert.rho_step_2
#print axioms Strips11.M10Cert.rho_step_3
#print axioms Strips11.M10Cert.rho_step_4
#print axioms Strips11.M10Cert.rho_step_5
#print axioms Strips11.M10Cert.rho_step_6
#print axioms Strips11.M10Cert.rho_step_7
#print axioms Strips11.M10Cert.rho_step_8
#print axioms Strips11.M10Cert.rho_step_9
#print axioms Strips11.M10Cert.rho_step_10
#print axioms Strips11.M10Cert.rho_step_11
#print axioms Strips11.M10Cert.rho_step_12
#print axioms Strips11.M10Cert.rho_step_13
#print axioms Strips11.M10Cert.rho_step_14
#print axioms Strips11.M10Cert.rho_step_15
#print axioms Strips11.M10Cert.rho_step_16
#print axioms Strips11.M10Cert.rho_step_17
#print axioms Strips11.M10Cert.rho_step_18
#print axioms Strips11.M10Cert.rho_step_19
#print axioms Strips11.M10Cert.rho_step_20
#print axioms Strips11.M10Cert.rho_step_21
#print axioms Strips11.M10Cert.rho_step_22
#print axioms Strips11.M10Cert.rho_step_23
#print axioms Strips11.M10Cert.rho_step_24
#print axioms Strips11.M10Cert.rho_step_25
#print axioms Strips11.M10Cert.rho_step_26
#print axioms Strips11.M10Cert.rho_step_27
#print axioms Strips11.M10Cert.rho_step_28
#print axioms Strips11.M10Cert.rho_step_29
#print axioms Strips11.M10Cert.rho_step_30
#print axioms Strips11.M10Cert.rho_step_31
#print axioms Strips11.M10Cert.rho_step_32
#print axioms Strips11.M10Cert.rho_step_33
#print axioms Strips11.M10Cert.rho_step_34
#print axioms Strips11.M10Cert.rho_step_35
#print axioms Strips11.M10Cert.rho_step_36
#print axioms Strips11.M10Cert.rho_step_37
#print axioms Strips11.M10Cert.rho_step_38
#print axioms Strips11.M10Cert.mem_actL
#print axioms Strips11.M10Cert.rho_step
#print axioms Strips11.M10Cert.length_lower_aux
#print axioms Strips11.M10Cert.plan_solves
#print axioms Strips11.M10Cert.plan_len
#print axioms Strips11.M10Cert.T_solvable
#print axioms Strips11.M10Cert.T_minLen_le
#print axioms Strips11.M10Cert.T_minLen_ge
#print axioms Strips11.M10Cert.T_minLen
#print axioms Strips11.M10Cert.T_goal_card
#print axioms Strips11.M10Cert.edge_0_7
#print axioms Strips11.M10Cert.edge_1_5
#print axioms Strips11.M10Cert.edge_1_7
#print axioms Strips11.M10Cert.edge_2_0
#print axioms Strips11.M10Cert.edge_3_8
#print axioms Strips11.M10Cert.edge_4_3
#print axioms Strips11.M10Cert.edge_4_5
#print axioms Strips11.M10Cert.edge_5_1
#print axioms Strips11.M10Cert.edge_5_4
#print axioms Strips11.M10Cert.edge_6_9
#print axioms Strips11.M10Cert.edge_7_0
#print axioms Strips11.M10Cert.edge_7_1
#print axioms Strips11.M10Cert.edge_8_6
#print axioms Strips11.M10Cert.edge_9_2
#print axioms Strips11.M10Cert.reach_to_root
#print axioms Strips11.M10Cert.reach_from_root
#print axioms Strips11.M10Cert.T_oneClass
#print axioms Strips11.M10Cert.runBound_at

-- M10Cycle.lean
#print axioms Strips11.M10Cycle.acts_of_valid
#print axioms Strips11.M10Cycle.dep'_of_justR
#print axioms Strips11.M10Cycle.transGen_of_rIter
#print axioms Strips11.M10Cycle.eq_of_same_term_of_noCycle
#print axioms Strips11.M10Cycle.wcnt_le_n_of_noCycle
#print axioms Strips11.M10Cycle.exists_dep_cycle_of_n_lt
#print axioms Strips11.M10Cycle.wcnt_le_n_of_acyclicD'_recovered
#print axioms Strips11.M10Cycle.exists_shortest_profile_at_of_noCycle

-- M10Girth.lean
#print axioms Strips11.M10Girth.wvar_rIter_succ_ne
#print axioms Strips11.M10Girth.card_le_half_of_no_adjacent
#print axioms Strips11.M10Girth.count_chainVars_le_half
#print axioms Strips11.M10Girth.alt_length
#print axioms Strips11.M10Girth.alt_count
#print axioms Strips11.M10Girth.fiber_card_le_half_lev
#print axioms Strips11.M10Girth.wcnt_le_terms_add_sum_min
#print axioms Strips11.M10Girth.polyPlans_of_sum_min
#print axioms Strips11.M10Girth.sum_min_le_sum_laps
#print axioms Strips11.M10Girth.half_bound_sharp
#print axioms Strips11.M10Girth.depV_iff_dep'
#print axioms Strips11.M10Girth.acts_cases
#print axioms Strips11.M10Girth.acts_pre_track
#print axioms Strips11.M10Girth.depV_hub_hub_iff
#print axioms Strips11.M10Girth.depV_track_to_hub_false
#print axioms Strips11.M10Girth.transGen_track
#print axioms Strips11.M10Girth.cycle_vertex_is_hub
#print axioms Strips11.M10Girth.cycle_vertex_card_le_five
#print axioms Strips11.M10Girth.depV_two_cycle
#print axioms Strips11.M10Girth.min_cycle_length_is_two
#print axioms Strips11.M10Girth.no_constant_cycle_length_profile_bound
#print axioms Strips11.M10Girth.no_constant_scc_size_profile_bound

-- M10Tent.lean
#print axioms Strips11.M10Tent.bw_sum
#print axioms Strips11.M10Tent.tent_sum_two_mul
#print axioms Strips11.M10Tent.tent_sum
#print axioms Strips11.M10Tent.tail_ge_of_tent
#print axioms Strips11.M10Tent.minLen_T_eq_tri_of_tent
#print axioms Strips11.M10Tent.noIdle_nil
#print axioms Strips11.M10Tent.exists_shorter_of_idle
#print axioms Strips11.M10Tent.noIdle_of_shortest
#print axioms Strips11.M10Tent.step_eq_self_of_eq
#print axioms Strips11.M10Tent.pre_eq_not
#print axioms Strips11.M10Tent.alt_aux
#print axioms Strips11.M10Tent.zeros_le_ones_succ
#print axioms Strips11.M10Tent.tail_ge_of_zero_counts

-- M11Ring.lean
#print axioms Strips11.M11Ring.plen_le
#print axioms Strips11.M11Ring.plen_spec
#print axioms Strips11.M11Ring.plen_eq_minLen
#print axioms Strips11.M11Ring.trk_init
#print axioms Strips11.M11Ring.trk_set_inr
#print axioms Strips11.M11Ring.trk_set_inl
#print axioms Strips11.M11Ring.altT_ne
#print axioms Strips11.M11Ring.two_dvd_mul_pred
#print axioms Strips11.M11Ring.phi_goal
#print axioms Strips11.M11Ring.hubA_iff
#print axioms Strips11.M11Ring.trk_step_of_hubA
#print axioms Strips11.M11Ring.step_le
#print axioms Strips11.M11Ring.filter_len_add
#print axioms Strips11.M11Ring.filter_len_cons
#print axioms Strips11.M11Ring.filter_len_cons_pos
#print axioms Strips11.M11Ring.filter_len_cons_neg
#print axioms Strips11.M11Ring.phi_run_le
#print axioms Strips11.M11Ring.hubOf_step
#print axioms Strips11.M11Ring.hubOf_run
#print axioms Strips11.M11Ring.hdist_none
#print axioms Strips11.M11Ring.hdist_all
#print axioms Strips11.M11Ring.hnext_hAct
#print axioms Strips11.M11Ring.hdist_stepH
#print axioms Strips11.M11Ring.hubA_mem
#print axioms Strips11.M11Ring.hdist_run_le
#print axioms Strips11.M11Ring.mem_goal_hub
#print axioms Strips11.M11Ring.mem_goal_track
#print axioms Strips11.M11Ring.goal_hub
#print axioms Strips11.M11Ring.goal_track
#print axioms Strips11.M11Ring.ring_plan_length_ge
#print axioms Strips11.M11Ring.ring_minLen_ge
#print axioms Strips11.M11Ring.ring_no_linear_bound
#print axioms Strips11.M11Ring.copy_mem
#print axioms Strips11.M11Ring.dedge_copy
#print axioms Strips11.M11Ring.dedge_hub
#print axioms Strips11.M11Ring.nxt_last
#print axioms Strips11.M11Ring.dedge_wrap
#print axioms Strips11.M11Ring.refl_up
#print axioms Strips11.M11Ring.transGen_of_step
#print axioms Strips11.M11Ring.every_var_on_cycle
#print axioms Strips11.M11Ring.plan9_length
#print axioms Strips11.M11Ring.plan9_solves
#print axioms Strips11.M11Ring.ring4_solvable
#print axioms Strips11.M11Ring.ring4_minLen

-- M11Sum.lean
#print axioms Strips11.M11Sum.exists_rIter_of_lt
#print axioms Strips11.M11Sum.cvar_eq
#print axioms Strips11.M11Sum.chainVars_eq_ofFn
#print axioms Strips11.M11Sum.rIter_succ_shift
#print axioms Strips11.M11Sum.chainVars_succ
#print axioms Strips11.M11Sum.dedup_cons_length
#print axioms Strips11.M11Sum.laps_succ
#print axioms Strips11.M11Sum.laps_antitone
#print axioms Strips11.M11Sum.laps_le_lev
#print axioms Strips11.M11Sum.laps_eq_zero_iff
#print axioms Strips11.M11Sum.transGen_of_chain_repeat
#print axioms Strips11.M11Sum.wcnt_le_card_add_sum_laps
#print axioms Strips11.M11Sum.card_le_terms
#print axioms Strips11.M11Sum.wcnt_le_terms_add_sum_laps_recovered
#print axioms Strips11.M11Sum.polyPlans_of_sum_laps_chain_count
#print axioms Strips11.M11Sum.polyPlans_of_sum_laps_recovered
#print axioms Strips11.M11Sum.polyPlans_of_sumLapsPoly
#print axioms Strips11.M11Sum.exists_deepest
#print axioms Strips11.M11Sum.exists_deepest_set
#print axioms Strips11.M11Sum.sumlaps_le_card_mul_length
#print axioms Strips11.M11Sum.exists_sumLapsPoly_of_polyPlans

-- M13.lean
#print axioms Strips11.M13.step_ne_self_of_prefInj
#print axioms Strips11.M13.eff_val_eq_not
#print axioms Strips11.M13.noIdle_of_prefInj
#print axioms Strips11.M13.run_eq_parity
#print axioms Strips11.M13.run_eq_self_of_forall_even
#print axioms Strips11.M13.no_even_window
#print axioms Strips11.M13.mem_acts_of_valid
#print axioms Strips11.M13.sum_acnt_eq_length
#print axioms Strips11.M13.acts_card_le
#print axioms Strips11.M13.polyPlans_of_noSelf_mult_const
#print axioms Strips11.M13.acnt_le_wcnt
#print axioms Strips11.M13.mult_bound_of_wcnt_bound
#print axioms Strips11.M13.polyPlans_of_multBound
#print axioms Strips11.M13.MultBound_of_wcnt
#print axioms Strips11.M13.MultBound_of_wcntV
#print axioms Strips11.M13.MultBound_of_length
#print axioms Strips11.M13.minLen_le_of_multBound
#print axioms Strips11.M13.mult_bound_single_goal
#print axioms Strips11.M13.mult_bound_of_le_five
#print axioms Strips11.M13.polyPlans_of_sum_laps_quadratic
#print axioms Strips11.M13.AvgMultBound_of_multBound
#print axioms Strips11.M13.polyPlans_of_avgMultBound
#print axioms Strips11.M13.mult_bound_of_noCycle
#print axioms Strips11.M13.polyPlans_of_sum_laps_poly

-- M14Lap.lean
#print axioms Strips11.M14Lap.laps_ge_lev_sub_card
#print axioms Strips11.M14Lap.exists_chain_laps_ge
#print axioms Strips11.M14Lap.Eng9R.noSelfT
#print axioms Strips11.M14Lap.Eng9R.plan_solves
#print axioms Strips11.M14Lap.Eng9R.plan_shortest
#print axioms Strips11.M14Lap.Eng9R.wcnt_four
#print axioms Strips11.M14Lap.Eng9R.cp_lt
#print axioms Strips11.M14Lap.Eng9R.mono
#print axioms Strips11.M14Lap.Eng9R.preAt_P
#print axioms Strips11.M14Lap.Eng9R.j0
#print axioms Strips11.M14Lap.Eng9R.j1
#print axioms Strips11.M14Lap.Eng9R.j2
#print axioms Strips11.M14Lap.Eng9R.j3
#print axioms Strips11.M14Lap.Eng9R.j4
#print axioms Strips11.M14Lap.Eng9R.j5
#print axioms Strips11.M14Lap.Eng9R.j6
#print axioms Strips11.M14Lap.Eng9R.j7
#print axioms Strips11.M14Lap.Eng9R.j8
#print axioms Strips11.M14Lap.Eng9R.j9
#print axioms Strips11.M14Lap.Eng9R.j10
#print axioms Strips11.M14Lap.Eng9R.j11
#print axioms Strips11.M14Lap.Eng9R.j12
#print axioms Strips11.M14Lap.Eng9R.j13
#print axioms Strips11.M14Lap.Eng9R.j14
#print axioms Strips11.M14Lap.Eng9R.j15
#print axioms Strips11.M14Lap.Eng9R.j16
#print axioms Strips11.M14Lap.Eng9R.j17
#print axioms Strips11.M14Lap.Eng9R.j18
#print axioms Strips11.M14Lap.Eng9R.j19
#print axioms Strips11.M14Lap.Eng9R.j20
#print axioms Strips11.M14Lap.Eng9R.j21
#print axioms Strips11.M14Lap.Eng9R.jstep
#print axioms Strips11.M14Lap.Eng9R.jlast
#print axioms Strips11.M14Lap.Eng9R.rIter_gen
#print axioms Strips11.M14Lap.Eng9R.rIt_none
#print axioms Strips11.M14Lap.Eng9R.lev_P0
#print axioms Strips11.M14Lap.Eng9R.wvar_mem
#print axioms Strips11.M14Lap.Eng9R.chainAt_val
#print axioms Strips11.M14Lap.Eng9R.chainVars_sub
#print axioms Strips11.M14Lap.Eng9R.mem_1
#print axioms Strips11.M14Lap.Eng9R.mem_2
#print axioms Strips11.M14Lap.Eng9R.mem_4
#print axioms Strips11.M14Lap.Eng9R.dedup_ge
#print axioms Strips11.M14Lap.Eng9R.laps_P0
#print axioms Strips11.M14Lap.Eng9R.laps_eq_wcnt_sub
#print axioms Strips11.M14Lap.Eng10R.noSelfT
#print axioms Strips11.M14Lap.Eng10R.plan_solves
#print axioms Strips11.M14Lap.Eng10R.plan_shortest
#print axioms Strips11.M14Lap.Eng10R.wcnt_four
#print axioms Strips11.M14Lap.Eng10R.cp_lt
#print axioms Strips11.M14Lap.Eng10R.mono
#print axioms Strips11.M14Lap.Eng10R.preAt_P
#print axioms Strips11.M14Lap.Eng10R.j0
#print axioms Strips11.M14Lap.Eng10R.j1
#print axioms Strips11.M14Lap.Eng10R.j2
#print axioms Strips11.M14Lap.Eng10R.j3
#print axioms Strips11.M14Lap.Eng10R.j4
#print axioms Strips11.M14Lap.Eng10R.j5
#print axioms Strips11.M14Lap.Eng10R.j6
#print axioms Strips11.M14Lap.Eng10R.j7
#print axioms Strips11.M14Lap.Eng10R.j8
#print axioms Strips11.M14Lap.Eng10R.j9
#print axioms Strips11.M14Lap.Eng10R.j10
#print axioms Strips11.M14Lap.Eng10R.j11
#print axioms Strips11.M14Lap.Eng10R.j12
#print axioms Strips11.M14Lap.Eng10R.j13
#print axioms Strips11.M14Lap.Eng10R.j14
#print axioms Strips11.M14Lap.Eng10R.j15
#print axioms Strips11.M14Lap.Eng10R.j16
#print axioms Strips11.M14Lap.Eng10R.j17
#print axioms Strips11.M14Lap.Eng10R.j18
#print axioms Strips11.M14Lap.Eng10R.j19
#print axioms Strips11.M14Lap.Eng10R.j20
#print axioms Strips11.M14Lap.Eng10R.j21
#print axioms Strips11.M14Lap.Eng10R.j22
#print axioms Strips11.M14Lap.Eng10R.j23
#print axioms Strips11.M14Lap.Eng10R.j24
#print axioms Strips11.M14Lap.Eng10R.j25
#print axioms Strips11.M14Lap.Eng10R.jstep
#print axioms Strips11.M14Lap.Eng10R.jlast
#print axioms Strips11.M14Lap.Eng10R.rIter_gen
#print axioms Strips11.M14Lap.Eng10R.rIt_none
#print axioms Strips11.M14Lap.Eng10R.lev_P0
#print axioms Strips11.M14Lap.Eng10R.wvar_mem
#print axioms Strips11.M14Lap.Eng10R.chainAt_val
#print axioms Strips11.M14Lap.Eng10R.chainVars_sub
#print axioms Strips11.M14Lap.Eng10R.mem_1
#print axioms Strips11.M14Lap.Eng10R.mem_2
#print axioms Strips11.M14Lap.Eng10R.mem_4
#print axioms Strips11.M14Lap.Eng10R.dedup_ge
#print axioms Strips11.M14Lap.Eng10R.laps_P0
#print axioms Strips11.M14Lap.Eng10R.laps_eq_wcnt_sub
#print axioms Strips11.M14Lap.Eng11R.noSelfT
#print axioms Strips11.M14Lap.Eng11R.plan_solves
#print axioms Strips11.M14Lap.Eng11R.plan_shortest
#print axioms Strips11.M14Lap.Eng11R.wcnt_four
#print axioms Strips11.M14Lap.Eng11R.cp_lt
#print axioms Strips11.M14Lap.Eng11R.mono
#print axioms Strips11.M14Lap.Eng11R.preAt_P
#print axioms Strips11.M14Lap.Eng11R.j0
#print axioms Strips11.M14Lap.Eng11R.j1
#print axioms Strips11.M14Lap.Eng11R.j2
#print axioms Strips11.M14Lap.Eng11R.j3
#print axioms Strips11.M14Lap.Eng11R.j4
#print axioms Strips11.M14Lap.Eng11R.j5
#print axioms Strips11.M14Lap.Eng11R.j6
#print axioms Strips11.M14Lap.Eng11R.j7
#print axioms Strips11.M14Lap.Eng11R.j8
#print axioms Strips11.M14Lap.Eng11R.j9
#print axioms Strips11.M14Lap.Eng11R.j10
#print axioms Strips11.M14Lap.Eng11R.j11
#print axioms Strips11.M14Lap.Eng11R.j12
#print axioms Strips11.M14Lap.Eng11R.j13
#print axioms Strips11.M14Lap.Eng11R.j14
#print axioms Strips11.M14Lap.Eng11R.j15
#print axioms Strips11.M14Lap.Eng11R.j16
#print axioms Strips11.M14Lap.Eng11R.j17
#print axioms Strips11.M14Lap.Eng11R.j18
#print axioms Strips11.M14Lap.Eng11R.j19
#print axioms Strips11.M14Lap.Eng11R.j20
#print axioms Strips11.M14Lap.Eng11R.j21
#print axioms Strips11.M14Lap.Eng11R.j22
#print axioms Strips11.M14Lap.Eng11R.j23
#print axioms Strips11.M14Lap.Eng11R.j24
#print axioms Strips11.M14Lap.Eng11R.j25
#print axioms Strips11.M14Lap.Eng11R.j26
#print axioms Strips11.M14Lap.Eng11R.j27
#print axioms Strips11.M14Lap.Eng11R.j28
#print axioms Strips11.M14Lap.Eng11R.j29
#print axioms Strips11.M14Lap.Eng11R.jstep
#print axioms Strips11.M14Lap.Eng11R.jlast
#print axioms Strips11.M14Lap.Eng11R.rIter_gen
#print axioms Strips11.M14Lap.Eng11R.rIt_none
#print axioms Strips11.M14Lap.Eng11R.lev_P0
#print axioms Strips11.M14Lap.Eng11R.wvar_mem
#print axioms Strips11.M14Lap.Eng11R.chainAt_val
#print axioms Strips11.M14Lap.Eng11R.chainVars_sub
#print axioms Strips11.M14Lap.Eng11R.mem_1
#print axioms Strips11.M14Lap.Eng11R.mem_2
#print axioms Strips11.M14Lap.Eng11R.mem_4
#print axioms Strips11.M14Lap.Eng11R.dedup_ge
#print axioms Strips11.M14Lap.Eng11R.laps_P0
#print axioms Strips11.M14Lap.Eng11R.laps_eq_wcnt_sub
#print axioms Strips11.M14Lap.Eng12R.noSelfT
#print axioms Strips11.M14Lap.Eng12R.plan_solves
#print axioms Strips11.M14Lap.Eng12R.plan_shortest
#print axioms Strips11.M14Lap.Eng12R.wcnt_four
#print axioms Strips11.M14Lap.Eng12R.cp_lt
#print axioms Strips11.M14Lap.Eng12R.mono
#print axioms Strips11.M14Lap.Eng12R.preAt_P
#print axioms Strips11.M14Lap.Eng12R.j0
#print axioms Strips11.M14Lap.Eng12R.j1
#print axioms Strips11.M14Lap.Eng12R.j2
#print axioms Strips11.M14Lap.Eng12R.j3
#print axioms Strips11.M14Lap.Eng12R.j4
#print axioms Strips11.M14Lap.Eng12R.j5
#print axioms Strips11.M14Lap.Eng12R.j6
#print axioms Strips11.M14Lap.Eng12R.j7
#print axioms Strips11.M14Lap.Eng12R.j8
#print axioms Strips11.M14Lap.Eng12R.j9
#print axioms Strips11.M14Lap.Eng12R.j10
#print axioms Strips11.M14Lap.Eng12R.j11
#print axioms Strips11.M14Lap.Eng12R.j12
#print axioms Strips11.M14Lap.Eng12R.j13
#print axioms Strips11.M14Lap.Eng12R.j14
#print axioms Strips11.M14Lap.Eng12R.j15
#print axioms Strips11.M14Lap.Eng12R.j16
#print axioms Strips11.M14Lap.Eng12R.j17
#print axioms Strips11.M14Lap.Eng12R.j18
#print axioms Strips11.M14Lap.Eng12R.j19
#print axioms Strips11.M14Lap.Eng12R.j20
#print axioms Strips11.M14Lap.Eng12R.j21
#print axioms Strips11.M14Lap.Eng12R.j22
#print axioms Strips11.M14Lap.Eng12R.j23
#print axioms Strips11.M14Lap.Eng12R.j24
#print axioms Strips11.M14Lap.Eng12R.j25
#print axioms Strips11.M14Lap.Eng12R.j26
#print axioms Strips11.M14Lap.Eng12R.j27
#print axioms Strips11.M14Lap.Eng12R.j28
#print axioms Strips11.M14Lap.Eng12R.j29
#print axioms Strips11.M14Lap.Eng12R.j30
#print axioms Strips11.M14Lap.Eng12R.j31
#print axioms Strips11.M14Lap.Eng12R.j32
#print axioms Strips11.M14Lap.Eng12R.j33
#print axioms Strips11.M14Lap.Eng12R.jstep
#print axioms Strips11.M14Lap.Eng12R.jlast
#print axioms Strips11.M14Lap.Eng12R.rIter_gen
#print axioms Strips11.M14Lap.Eng12R.rIt_none
#print axioms Strips11.M14Lap.Eng12R.lev_P0
#print axioms Strips11.M14Lap.Eng12R.wvar_mem
#print axioms Strips11.M14Lap.Eng12R.chainAt_val
#print axioms Strips11.M14Lap.Eng12R.chainVars_sub
#print axioms Strips11.M14Lap.Eng12R.mem_1
#print axioms Strips11.M14Lap.Eng12R.mem_2
#print axioms Strips11.M14Lap.Eng12R.mem_4
#print axioms Strips11.M14Lap.Eng12R.dedup_ge
#print axioms Strips11.M14Lap.Eng12R.laps_P0
#print axioms Strips11.M14Lap.Eng12R.laps_eq_wcnt_sub
#print axioms Strips11.M14Lap.lapBound_false
#print axioms Strips11.M14Lap.lapBound_false_eleven
#print axioms Strips11.M14Lap.lapBound_false_nine
#print axioms Strips11.M14Lap.exists_shortest_plan_with_28_laps
#print axioms Strips11.M14Lap.exists_shortest_plan_with_32_laps
#print axioms Strips11.M14Lap.chain_length_eq_profile
#print axioms Strips11.M14Lap.reduction_is_sound_and_uninstantiable

-- M14Split.lean
#print axioms Strips11.M14Split.step_self
#print axioms Strips11.M14Split.run_off
#print axioms Strips11.M14Split.stepAt_val
#print axioms Strips11.M14Split.chainVars_eq_ofFn
#print axioms Strips11.M14Split.stepAt_inj
#print axioms Strips11.M14Split.stepAt_justR
#print axioms Strips11.M14Split.stepAt_pre
#print axioms Strips11.M14Split.shift_eq
#print axioms Strips11.M14Split.succSet_card_le_rcnt
#print axioms Strips11.M14Split.count_chainVars_le_rcnt
#print axioms Strips11.M14Split.sum_count_chainVars
#print axioms Strips11.M14Split.laps_le_sum_rcnt
#print axioms Strips11.M14Split.lev_le_add_sum_rcnt
#print axioms Strips11.M14Split.depth_le_of_read_bound
#print axioms Strips11.M14Split.minLen_le_of_read_bound
#print axioms Strips11.M14Split.polyPlans_of_readBound
#print axioms Strips11.M14Split.laps_le_mul_of_read_bound
#print axioms Strips11.M14Split.wcnt_le_n_add_sum_rcnt
#print axioms Strips11.M14Split.wcnt_le_n_add_sum_laps
#print axioms Strips11.M14Split.sum_rcnt_eq_length
#print axioms Strips11.M14Split.rcnt_le_length
#print axioms Strips11.M14Split.engine10_rcnt_four
#print axioms Strips11.M14Split.engine10_rcnt_four_eq
#print axioms Strips11.M14Split.rIter_stepAt
#print axioms Strips11.M14Split.chain_repeat_on_dep_cycle
#print axioms Strips11.M14Split.laps_eq_zero_of_forall_noCycle
#print axioms Strips11.M14Split.engine_read_load_family
#print axioms Strips11.M14Split.engine_write_load_family
#print axioms Strips11.M14Split.fiber_card_le_count
#print axioms Strips11.M14Split.wcnt_le_sum_chaincount
#print axioms Strips11.M14Split.polyPlans_of_sum_chaincount
#print axioms Strips11.M14Split.sum_chaincount_le_succ_of_sum_laps

-- M16Fiber.lean
#print axioms Strips11.M16Fiber.fiber_card_le_laps
#print axioms Strips11.M16Fiber.wcnt_le_terms_add_sum_laps
#print axioms Strips11.M16Fiber.justified_of_shortest
#print axioms Strips11.M16Fiber.polyPlans_of_sum_laps

-- M16Lap.lean
#print axioms Strips11.M16Lap.T6_noSelf
#print axioms Strips11.M16Lap.plan_solves
#print axioms Strips11.M16Lap.plan_len
#print axioms Strips11.M16Lap.encv_lt
#print axioms Strips11.M16Lap.rho_init
#print axioms Strips11.M16Lap.rho_goal
#print axioms Strips11.M16Lap.rho_step
#print axioms Strips11.M16Lap.length_lower_aux
#print axioms Strips11.M16Lap.minLen_ge
#print axioms Strips11.M16Lap.minLen_le
#print axioms Strips11.M16Lap.minLen_eq
#print axioms Strips11.M16Lap.plan_shortest
#print axioms Strips11.M16Lap.nxt_eq_of
#print axioms Strips11.M16Lap.nxt_eq_length_of
#print axioms Strips11.M16Lap.justR_eq_some_of
#print axioms Strips11.M16Lap.justR_eq_none_of
#print axioms Strips11.M16Lap.nxt_0
#print axioms Strips11.M16Lap.nxt_1
#print axioms Strips11.M16Lap.nxt_4
#print axioms Strips11.M16Lap.nxt_6
#print axioms Strips11.M16Lap.nxt_9
#print axioms Strips11.M16Lap.nxt_11
#print axioms Strips11.M16Lap.nxt_14
#print axioms Strips11.M16Lap.justR_0
#print axioms Strips11.M16Lap.justR_1
#print axioms Strips11.M16Lap.justR_4
#print axioms Strips11.M16Lap.justR_6
#print axioms Strips11.M16Lap.justR_9
#print axioms Strips11.M16Lap.justR_11
#print axioms Strips11.M16Lap.justR_14
#print axioms Strips11.M16Lap.lev_eq_one_of
#print axioms Strips11.M16Lap.lev_14
#print axioms Strips11.M16Lap.lev_11
#print axioms Strips11.M16Lap.lev_9
#print axioms Strips11.M16Lap.lev_6
#print axioms Strips11.M16Lap.lev_4
#print axioms Strips11.M16Lap.lev_1
#print axioms Strips11.M16Lap.lev_0
#print axioms Strips11.M16Lap.rIter_0
#print axioms Strips11.M16Lap.rIter_1
#print axioms Strips11.M16Lap.rIter_2
#print axioms Strips11.M16Lap.rIter_3
#print axioms Strips11.M16Lap.rIter_4
#print axioms Strips11.M16Lap.rIter_5
#print axioms Strips11.M16Lap.rIter_6
#print axioms Strips11.M16Lap.rIter_7
#print axioms Strips11.M16Lap.chainVars_plan
#print axioms Strips11.M16Lap.laps_exact
#print axioms Strips11.M16Lap.lap_four
#print axioms Strips11.M16Lap.not_forall_laps_le_three

-- M16P2.lean
#print axioms Strips11.M16P2.step_val
#print axioms Strips11.M16P2.step_other
#print axioms Strips11.M16P2.step_congr_off
#print axioms Strips11.M16P2.step_subcube
#print axioms Strips11.M16P2.step_idem
#print axioms Strips11.M16P2.step_ne_iff
#print axioms Strips11.M16P2.enabled_congr
#print axioms Strips11.M16P2.step_eq_set
#print axioms Strips11.M16P2.step_collapse
#print axioms Strips11.M16P2.crossState_pre_a
#print axioms Strips11.M16P2.crossState_pre_b
#print axioms Strips11.M16P2.crossState_eff
#print axioms Strips11.M16P2.crossing_guards_two_cycle
#print axioms Strips11.M16P2.crossing_guards_not_acyclic
#print axioms Strips11.M16P2.take_cons_drop
#print axioms Strips11.M16P2.guard_at
#print axioms Strips11.M16P2.effect_at
#print axioms Strips11.M16P2.value_const
#print axioms Strips11.M16P2.sat_const
#print axioms Strips11.M16P2.eq_not_of_ne
#print axioms Strips11.M16P2.value_succ
#print axioms Strips11.M16P2.value_succ_off
#print axioms Strips11.M16P2.occur_sep_eff
#print axioms Strips11.M16P2.occur_sep_off
#print axioms Strips11.M16P2.ham_symm
#print axioms Strips11.M16P2.ham_triangle
#print axioms Strips11.M16P2.ham_step_le
#print axioms Strips11.M16P2.ham_le_length
#print axioms Strips11.M16P2.noOpFree_tail
#print axioms Strips11.M16P2.noOpFree_head
#print axioms Strips11.M16P2.eq_iff_not_eq_of_ne
#print axioms Strips11.M16P2.mod_two_succ_eq_zero
#print axioms Strips11.M16P2.wcnt_mod_two
#print axioms Strips11.M16P2.ham_eq_sum_mod
#print axioms Strips11.M16P2.length_eq_ham_add_two_waste
#print axioms Strips11.M16P2.wcnt_le_others_add_one
#print axioms Strips11.M16P2.two_mul_wcnt_le_ham_waste
#print axioms Strips11.M16P2.two_mul_wcnt_le_ham_waste_of_shortest
#print axioms Strips11.M16P2.ham_le_segment
#print axioms Strips11.M16P2.window_two_var
#print axioms Strips11.M16P2.face_corner_two
#print axioms Strips11.M16P2.polyPlans_of_waste

-- M1Class.lean
#print axioms Strips11.M1Class.hAct_eff
#print axioms Strips11.M1Class.hAct_pre
#print axioms Strips11.M1Class.emitP_eff
#print axioms Strips11.M1Class.emitP_pre
#print axioms Strips11.M1Class.emitM_eff
#print axioms Strips11.M1Class.emitM_pre
#print axioms Strips11.M1Class.classify
#print axioms Strips11.M1Class.shift_spec
#print axioms Strips11.M1Class.emit_spec
#print axioms Strips11.M1Class.hAct_track
#print axioms Strips11.M1Class.emitP_track

-- M1Cyclic.lean
#print axioms Strips11.M1Cyclic.sum_count_eq_length
#print axioms Strips11.M1Cyclic.card_count_pos_eq_dedup
#print axioms Strips11.M1Cyclic.laps_eq_sum_count_sub
#print axioms Strips11.M1Cyclic.chainVars_eq
#print axioms Strips11.M1Cyclic.chainStep_spec
#print axioms Strips11.M1Cyclic.chainStep_zero
#print axioms Strips11.M1Cyclic.termOf_rIter
#print axioms Strips11.M1Cyclic.dep_cycle_of_count_two
#print axioms Strips11.M1Cyclic.sum_count_le_wcnt
#print axioms Strips11.M1Cyclic.sum_cyclic_wcnt_eq_card
#print axioms Strips11.M1Cyclic.sum_laps_le_cyclic_steps
#print axioms Strips11.M1Cyclic.exists_max_lev
#print axioms Strips11.M1Cyclic.exists_deepest_cover
#print axioms Strips11.M1Cyclic.wcnt_le_terms_add_cyclic_steps
#print axioms Strips11.M1Cyclic.polyPlans_of_cyclic_steps_bound
#print axioms Strips11.M1Cyclic.cyclicSteps_implies_sumLaps
#print axioms Strips11.M1Cyclic.sumLaps_implies_profile
#print axioms Strips11.M1Cyclic.sumLaps_implies_polyPlans
#print axioms Strips11.M1Cyclic.profile_implies_polyPlans
#print axioms Strips11.M1Cyclic.cyclicSteps_implies_polyPlans
#print axioms Strips11.M1Cyclic.polyPlans_of_cyclic_wcnt_bound
#print axioms Strips11.M1Cyclic.depthBound_implies_polyPlans
#print axioms Strips11.M1Cyclic.laps_le_cyclic_steps
#print axioms Strips11.M1Cyclic.sum_laps_eq_sum_cyclic_excess
#print axioms Strips11.M1Cyclic.sum_laps_add_incidences_le_cyclic_wcnt
#print axioms Strips11.M1Cyclic.lev_le_n_add_cyclic_steps
#print axioms Strips11.M1Cyclic.depth_le_n_add_cyclic_steps
#print axioms Strips11.M1Cyclic.cyclic_steps_eq_zero_of_noCycle
#print axioms Strips11.M1Cyclic.sum_laps_eq_zero_of_noCycle
#print axioms Strips11.M1Cyclic.sumLapsProp_of_acyclicD'
#print axioms Strips11.M1Cyclic.polyPlans_of_poly_wcnt
#print axioms Strips11.M1Cyclic.polyPlans_of_poly_wcnt_noSelf
#print axioms Strips11.M1Cyclic.polyPlans_of_constructed_profile
#print axioms Strips11.M1Cyclic.sum_count_le_card_add_cyclic_wcnt

-- M1Gate.lean
#print axioms Strips11.M1Gate.hseq_nil
#print axioms Strips11.M1Gate.hseq_cons
#print axioms Strips11.M1Gate.hseq_length
#print axioms Strips11.M1Gate.gfold_nil
#print axioms Strips11.M1Gate.gfold_cons
#print axioms Strips11.M1Gate.gfold_append
#print axioms Strips11.M1Gate.phGo_eq_gfold
#print axioms Strips11.M1Gate.flip_le_one
#print axioms Strips11.M1Gate.flip_eq
#print axioms Strips11.M1Gate.mod2_a
#print axioms Strips11.M1Gate.mod2_b
#print axioms Strips11.M1Gate.advM_zero
#print axioms Strips11.M1Gate.advM_succ
#print axioms Strips11.M1Gate.advM_le
#print axioms Strips11.M1Gate.advM_lt
#print axioms Strips11.M1Gate.advM_lt'
#print axioms Strips11.M1Gate.advM_not_gate
#print axioms Strips11.M1Gate.advM_s_le
#print axioms Strips11.M1Gate.OKq_init
#print axioms Strips11.M1Gate.advM_phase
#print axioms Strips11.M1Gate.advM_OKq
#print axioms Strips11.M1Gate.gfold_OKq
#print axioms Strips11.M1Gate.gfold_m_le'
#print axioms Strips11.M1Gate.gfold_m_le
#print axioms Strips11.M1Gate.take_succ_get
#print axioms Strips11.M1Gate.gfold_succ_take
#print axioms Strips11.M1Gate.take_take'
#print axioms Strips11.M1Gate.gfold_m_mono
#print axioms Strips11.M1Gate.advM_stuck
#print axioms Strips11.M1Gate.clear_here
#print axioms Strips11.M1Gate.gfold_clears
#print axioms Strips11.M1Gate.hubOf_hAct
#print axioms Strips11.M1Gate.hubOf_emitP
#print axioms Strips11.M1Gate.hubOf_emitM
#print axioms Strips11.M1Gate.hubOf_tAct
#print axioms Strips11.M1Gate.eq_hAct_of_hubOf
#print axioms Strips11.M1Gate.hubWord_nil
#print axioms Strips11.M1Gate.hubWord_cons_some
#print axioms Strips11.M1Gate.hubWord_cons_none
#print axioms Strips11.M1Gate.advM_idem
#print axioms Strips11.M1Gate.phGo_advM
#print axioms Strips11.M1Gate.pgo_phGo
#print axioms Strips11.M1Gate.zrun_append
#print axioms Strips11.M1Gate.zrun_append_sing
#print axioms Strips11.M1Gate.foldl_zstep_pair
#print axioms Strips11.M1Gate.zrun_gate
#print axioms Strips11.M1Gate.zrun_flip_ge_one
#print axioms Strips11.M1Gate.hasAlt_prepend
#print axioms Strips11.M1Gate.hasAlt_of_drop
#print axioms Strips11.M1Gate.hasAlt_le_zrun

-- M1Geo.lean
#print axioms Strips11.M1Geo.no_single_step_shortcut
#print axioms Strips11.M1Geo.no_single_step_shortcut'
#print axioms Strips11.M1Geo.run_const_of_nowrite
#print axioms Strips11.M1Geo.take_const
#print axioms Strips11.M1Geo.one_subcube_holds_all
#print axioms Strips11.M1Geo.sum_wcnt_eq_length
#print axioms Strips11.M1Geo.sum_blocks_eq_length_add
#print axioms Strips11.M1Geo.eng10pre_prefix
#print axioms Strips11.M1Geo.eng10pre_length
#print axioms Strips11.M1Geo.eng10pre_nowrite
#print axioms Strips11.M1Geo.engine10_wcnt_nine
#print axioms Strips11.M1Geo.eng10pre_wcnt_four
#print axioms Strips11.M1Geo.engine10_route_obstruction
#print axioms Strips11.M1Geo.engine10_noSelf
#print axioms Strips11.M1Geo.engine10_plan_shortest
#print axioms Strips11.M1Geo.payment_lp_unbounded
#print axioms Strips11.M1Geo.engine10_wcnt_four
#print axioms Strips11.M1Geo.engine10_profile
#print axioms Strips11.M1Geo.engine10_depSet_four
#print axioms Strips11.M1Geo.engine10_payment_tight
#print axioms Strips11.M1Geo.engine10_track_profile
#print axioms Strips11.M1Geo.engine10_depSet_five
#print axioms Strips11.M1Geo.engine10_track_tight

-- M1Hub.lean
#print axioms Strips11.M1Hub.Psi_free
#print axioms Strips11.M1Hub.Psi_g0
#print axioms Strips11.M1Hub.Psi_g1_zero
#print axioms Strips11.M1Hub.Psi_g1_pos
#print axioms Strips11.M1Hub.aT_none
#print axioms Strips11.M1Hub.aT_all
#print axioms Strips11.M1Hub.free_none
#print axioms Strips11.M1Hub.free_all
#print axioms Strips11.M1Hub.dead_all
#print axioms Strips11.M1Hub.flip_zero
#print axioms Strips11.M1Hub.flip_one
#print axioms Strips11.M1Hub.flip_le
#print axioms Strips11.M1Hub.a_step
#print axioms Strips11.M1Hub.b_step
#print axioms Strips11.M1Hub.free_b_step
#print axioms Strips11.M1Hub.nofree
#print axioms Strips11.M1Hub.gateP
#print axioms Strips11.M1Hub.gateM
#print axioms Strips11.M1Hub.dead_closed
#print axioms Strips11.M1Hub.div2_drop
#print axioms Strips11.M1Hub.Psi_disch
#print axioms Strips11.M1Hub.Psi_step
#print axioms Strips11.M1Hub.advM_correct
#print axioms Strips11.M1Hub.advM_snd_le
#print axioms Strips11.M1Hub.dead_stays
#print axioms Strips11.M1Hub.dead_not_goal
#print axioms Strips11.M1Hub.Psi_end
#print axioms Strips11.M1Hub.walk_lower
#print axioms Strips11.M1Hub.hub_lower

-- M1Hunt.lean
#print axioms Strips11.M1Hunt.counterexample_needs_long_plan
#print axioms Strips11.M1Hunt.boundary_noSelf
#print axioms Strips11.M1Hunt.boundary_minLen
#print axioms Strips11.M1Hunt.boundary_hypothesis_false
#print axioms Strips11.M1Hunt.boundary_plan_shortest
#print axioms Strips11.M1Hunt.boundary_wcnt
#print axioms Strips11.M1Hunt.boundary_wcnt_le

-- M1Lap.lean
#print axioms Strips11.M1Lap.lt_nxt_of
#print axioms Strips11.M1Lap.justR_eq_some_of
#print axioms Strips11.M1Lap.justR_eq_none_of
#print axioms Strips11.M1Lap.le_lev_of_rIter
#print axioms Strips11.M1Lap.le_laps_of_lev_ge
#print axioms Strips11.M1Lap.not_laps_le_of_lev
#print axioms Strips11.M1Lap.cIdx_length
#print axioms Strips11.M1Lap.cVar_length
#print axioms Strips11.M1Lap.wvar_c
#print axioms Strips11.M1Lap.cv_mem
#print axioms Strips11.M1Lap.hs_0
#print axioms Strips11.M1Lap.hs_1
#print axioms Strips11.M1Lap.hs_2
#print axioms Strips11.M1Lap.hs_3
#print axioms Strips11.M1Lap.hs_4
#print axioms Strips11.M1Lap.hs_5
#print axioms Strips11.M1Lap.hs_6
#print axioms Strips11.M1Lap.hs_7
#print axioms Strips11.M1Lap.hs_8
#print axioms Strips11.M1Lap.hs_9
#print axioms Strips11.M1Lap.hs_10
#print axioms Strips11.M1Lap.hs_11
#print axioms Strips11.M1Lap.hs_12
#print axioms Strips11.M1Lap.hs_13
#print axioms Strips11.M1Lap.hs_14
#print axioms Strips11.M1Lap.hs_15
#print axioms Strips11.M1Lap.hs_16
#print axioms Strips11.M1Lap.hs_17
#print axioms Strips11.M1Lap.hs_18
#print axioms Strips11.M1Lap.hs_19
#print axioms Strips11.M1Lap.hs_20
#print axioms Strips11.M1Lap.hs_21
#print axioms Strips11.M1Lap.hs_22
#print axioms Strips11.M1Lap.hs_23
#print axioms Strips11.M1Lap.hs_24
#print axioms Strips11.M1Lap.hs_25
#print axioms Strips11.M1Lap.hs_last
#print axioms Strips11.M1Lap.hs_all
#print axioms Strips11.M1Lap.r_0
#print axioms Strips11.M1Lap.r_1
#print axioms Strips11.M1Lap.r_2
#print axioms Strips11.M1Lap.r_3
#print axioms Strips11.M1Lap.r_4
#print axioms Strips11.M1Lap.r_5
#print axioms Strips11.M1Lap.r_6
#print axioms Strips11.M1Lap.r_7
#print axioms Strips11.M1Lap.r_8
#print axioms Strips11.M1Lap.r_9
#print axioms Strips11.M1Lap.r_10
#print axioms Strips11.M1Lap.r_11
#print axioms Strips11.M1Lap.r_12
#print axioms Strips11.M1Lap.r_13
#print axioms Strips11.M1Lap.r_14
#print axioms Strips11.M1Lap.r_15
#print axioms Strips11.M1Lap.r_16
#print axioms Strips11.M1Lap.r_17
#print axioms Strips11.M1Lap.r_18
#print axioms Strips11.M1Lap.r_19
#print axioms Strips11.M1Lap.r_20
#print axioms Strips11.M1Lap.r_21
#print axioms Strips11.M1Lap.r_22
#print axioms Strips11.M1Lap.r_23
#print axioms Strips11.M1Lap.r_24
#print axioms Strips11.M1Lap.r_25
#print axioms Strips11.M1Lap.r_26
#print axioms Strips11.M1Lap.iter
#print axioms Strips11.M1Lap.lev_ge
#print axioms Strips11.M1Lap.rIter_27
#print axioms Strips11.M1Lap.lev_eq
#print axioms Strips11.M1Lap.chainVars_get
#print axioms Strips11.M1Lap.chainVars_mem_iff
#print axioms Strips11.M1Lap.chainVars_toFinset
#print axioms Strips11.M1Lap.dedup_length
#print axioms Strips11.M1Lap.laps_eq_24
#print axioms Strips11.M1Lap.lap_bound_refuted_at_10
#print axioms Strips11.M1Lap.lap_counterexample
#print axioms Strips11.M1Lap.wcnt_eq_depth_at_engine
#print axioms Strips11.M1Lap.lap_route_vacuous_at_10
#print axioms Strips11.M1Lap.polyPlans_of_depthBound_route
#print axioms Strips11.M1Lap.polyPlans_of_lapBound_linear
#print axioms Strips11.M1Lap.laps_le_of_depth_le
#print axioms Strips11.M1Lap.polyDepth_of_polyPlans
#print axioms Strips11.M1Lap.polyPlans_of_lapBound

-- M1Plan.lean
#print axioms Strips11.M1Plan.costA_append
#print axioms Strips11.M1Plan.costA_W0
#print axioms Strips11.M1Plan.costA_H1
#print axioms Strips11.M1Plan.costA_H2
#print axioms Strips11.M1Plan.costA_emitP
#print axioms Strips11.M1Plan.costA_emitM
#print axioms Strips11.M1Plan.costA_shiftW
#print axioms Strips11.M1Plan.costA_blockAt
#print axioms Strips11.M1Plan.costP_succ
#print axioms Strips11.M1Plan.costA_planFrom
#print axioms Strips11.M1Plan.costP_closed
#print axioms Strips11.M1Plan.plan_cost

-- M2Delta.lean
#print axioms Strips11.M2Delta.wcnt_nil
#print axioms Strips11.M2Delta.wcnt_eq_zero_of_no_write
#print axioms Strips11.M2Delta.noIdle_append_left
#print axioms Strips11.M2Delta.srcMap_of_srcUniq
#print axioms Strips11.M2Delta.dep_eq_source
#print axioms Strips11.M2Delta.reach_eq_iterate
#print axioms Strips11.M2Delta.isDPath_reach
#print axioms Strips11.M2Delta.path_mem_orbit
#print axioms Strips11.M2Delta.path_unique_of_length
#print axioms Strips11.M2Delta.run_eq_of_forall_ne
#print axioms Strips11.M2Delta.between_writes_pre_eq
#print axioms Strips11.M2Delta.between_writes_idle
#print axioms Strips11.M2Delta.noIdle_append_right
#print axioms Strips11.M2Delta.wcnt_le_source
#print axioms Strips11.M2Delta.wcnt_le_iterate
#print axioms Strips11.M2Delta.RingObstruction.writeFrom_eff
#print axioms Strips11.M2Delta.RingObstruction.writeFrom_pre_var
#print axioms Strips11.M2Delta.RingObstruction.ringT_pre_eq
#print axioms Strips11.M2Delta.RingObstruction.srcUniq_ringT
#print axioms Strips11.M2Delta.RingObstruction.noSelf_ringT
#print axioms Strips11.M2Delta.RingObstruction.ringT_not_noGate
#print axioms Strips11.M2Delta.RingObstruction.ringT_gate_pair
#print axioms Strips11.M2Delta.RingObstruction.ringPlan2_valid
#print axioms Strips11.M2Delta.RingObstruction.ringPlan2_solves
#print axioms Strips11.M2Delta.RingObstruction.ringPlan2_length
#print axioms Strips11.M2Delta.RingObstruction.ringPlan2_wcnt_zero
#print axioms Strips11.M2Delta.RingObstruction.ringPlan2_wcnt_last
#print axioms Strips11.M2Delta.RingObstruction.ringT_reFeed_fails
#print axioms Strips11.M2Delta.wcnt_cons'
#print axioms Strips11.M2Delta.sum_wcnt
#print axioms Strips11.M2Delta.minLen_le_depth_add_cycle_writes
#print axioms Strips11.M2Delta.minLen_le_mul_add_of_cycle_writes
#print axioms Strips11.M2Delta.exists_cycle_iterate
#print axioms Strips11.M2Delta.minLen_le_sq_add_cycle_writes

-- M2Gap.lean
#print axioms Strips11.M2Gap.step_off_self
#print axioms Strips11.M2Gap.step_on_self
#print axioms Strips11.M2Gap.step_off
#print axioms Strips11.M2Gap.step_on
#print axioms Strips11.M2Gap.step_congr_off
#print axioms Strips11.M2Gap.run_congr_off
#print axioms Strips11.M2Gap.valid_of_agree_off
#print axioms Strips11.M2Gap.step_pair_eq
#print axioms Strips11.M2Gap.run_drop_pair
#print axioms Strips11.M2Gap.valid_drop_pair
#print axioms Strips11.M2Gap.exists_shorter_of_gap_unread
#print axioms Strips11.M2Gap.read_between_writes
#print axioms Strips11.M2Gap.interior_mem
#print axioms Strips11.M2Gap.interior_card_lower
#print axioms Strips11.M2Gap.short_gap_of_gap
#print axioms Strips11.M2Gap.exists_local_gap
#print axioms Strips11.M2Gap.list_decomp_two
#print axioms Strips11.M2Gap.decomp_of_gap
#print axioms Strips11.M2Gap.local_write_read_write

-- M2Half.lean
#print axioms Strips11.M2Half.zeros_nil
#print axioms Strips11.M2Half.zeros_append
#print axioms Strips11.M2Half.zeros_cons_of_true
#print axioms Strips11.M2Half.dd_edge
#print axioms Strips11.M2Half.dd_jump
#print axioms Strips11.M2Half.inv_aux
#print axioms Strips11.M2Half.exists_zeros_bound
#print axioms Strips11.M2Half.minLen_ge_double
#print axioms Strips11.M2Half.minLen_ge_three_halves
#print axioms Strips11.M2Half.minLen_two

-- M2Last.lean
#print axioms Strips11.M2Last.run_apply_of_not_writes
#print axioms Strips11.M2Last.run_apply_eq_of_writes
#print axioms Strips11.M2Last.valid_of_agree_on_reads
#print axioms Strips11.M2Last.run_take_succ
#print axioms Strips11.M2Last.exists_shorter_of_agree
#print axioms Strips11.M2Last.not_shortest_of_eq_states
#print axioms Strips11.M2Last.exists_shorter_of_write_unread_after
#print axioms Strips11.M2Last.write_justified
#print axioms Strips11.M2Last.write_read_after_of_not_goal
#print axioms Strips11.M2Last.last_step_writes_goal
#print axioms Strips11.M2Last.write_not_read_after_is_goal
#print axioms Strips11.M2Last.wcnt_le_one_of_unread
#print axioms Strips11.M2Last.last_step_not_nonGoal
#print axioms Strips11.M2Last.cex_rcnt_ge
#print axioms Strips11.M2Last.cex_offending_read

-- M2Norm.lean
#print axioms Strips11.M2Norm.xorS_invol
#print axioms Strips11.M2Norm.xorS_self
#print axioms Strips11.M2Norm.xlit_invol
#print axioms Strips11.M2Norm.sat_xlit
#print axioms Strips11.M2Norm.xact_invol
#print axioms Strips11.M2Norm.step_xact
#print axioms Strips11.M2Norm.xT_init
#print axioms Strips11.M2Norm.xT_goal
#print axioms Strips11.M2Norm.xT_acts
#print axioms Strips11.M2Norm.mem_acts_xT
#print axioms Strips11.M2Norm.xT_xT
#print axioms Strips11.M2Norm.run_map
#print axioms Strips11.M2Norm.valid_map
#print axioms Strips11.M2Norm.solves_map
#print axioms Strips11.M2Norm.solvable_xT
#print axioms Strips11.M2Norm.minLen_xT_le
#print axioms Strips11.M2Norm.minLen_xT
#print axioms Strips11.M2Norm.exists_init_zero
#print axioms Strips11.M2Norm.valid_congr
#print axioms Strips11.M2Norm.mem_totalGoal
#print axioms Strips11.M2Norm.totalGoal_card
#print axioms Strips11.M2Norm.exists_total_goal
#print axioms Strips11.M2Norm.exists_normal_form
#print axioms Strips11.M2Norm.classBound_of_normal_form
#print axioms Strips11.M2Norm.normal_goal_card

-- M2ReadCur.lean
#print axioms Strips11.M2ReadCur.sideOther_cons
#print axioms Strips11.M2ReadCur.sideOther_add_wcnt_le
#print axioms Strips11.M2ReadCur.sideOther_add_sideOther_add_wcnt
#print axioms Strips11.M2ReadCur.rcntV_le_sideOther
#print axioms Strips11.M2ReadCur.rcntV_add_wcnt_le_length
#print axioms Strips11.M2ReadCur.rcntV_le_length_sub_wcnt
#print axioms Strips11.M2ReadCur.rcnt_add_wcnt_le_length
#print axioms Strips11.M2ReadCur.valid_acts
#print axioms Strips11.M2ReadCur.noSelf_actions
#print axioms Strips11.M2ReadCur.rcnt_eq_rcntV_add
#print axioms Strips11.M2ReadCur.three_mul_wcnt_le_two_mul_length
#print axioms Strips11.M2ReadCur.two_mul_wcnt_le_via_reads
#print axioms Strips11.M2ReadCur.read_currency_dominated
#print axioms Strips11.M2ReadCur.sum_rcntV_eq_length
#print axioms Strips11.M2ReadCur.six_mul_le_length_of_wcnt

-- M2Swap.lean
#print axioms Strips11.M2Swap.run_swap_adj
#print axioms Strips11.M2Swap.run_swap_prefix
#print axioms Strips11.M2Swap.valid_swap_adj
#print axioms Strips11.M2Swap.solves_swap_prefix
#print axioms Strips11.M2Swap.wsumFrom_swap_lt
#print axioms Strips11.M2Swap.wsum_swap_lt
#print axioms Strips11.M2Swap.exists_noImp
#print axioms Strips11.M2Swap.prefInj_tail
#print axioms Strips11.M2Swap.adjDiff_of_prefInj
#print axioms Strips11.M2Swap.pairOk_of_noImp
#print axioms Strips11.M2Swap.head_ind_le
#print axioms Strips11.M2Swap.wcnt_le_cntPairs_aux
#print axioms Strips11.M2Swap.exists_wcnt_le_cntPairs

-- M2TwoGoal.lean
#print axioms Strips11.M2TwoGoal.mem_trueLits
#print axioms Strips11.M2TwoGoal.trueLits_card
#print axioms Strips11.M2TwoGoal.trueLits_injective
#print axioms Strips11.M2TwoGoal.card_cfg_le_finset
#print axioms Strips11.M2TwoGoal.card_finset_le_two
#print axioms Strips11.M2TwoGoal.card_lit
#print axioms Strips11.M2TwoGoal.card_cfg_le_two
#print axioms Strips11.M2TwoGoal.card_filter_univ_le
#print axioms Strips11.M2TwoGoal.minLen_le_card_cfg
#print axioms Strips11.M2TwoGoal.minLen_le_two_goal
#print axioms Strips11.M2TwoGoal.two_goal_beats_record
#print axioms Strips11.M2TwoGoal.two_goal_beats_top
#print axioms Strips11.M2TwoGoal.card_finset_le_card
#print axioms Strips11.M2TwoGoal.card_cfg_le_choose
#print axioms Strips11.M2TwoGoal.minLen_le_goal_card

-- M3Audit.lean
#print axioms Strips11.M3Audit.profile_four_n_of_le_five
#print axioms Strips11.M3Audit.p4n_of_le_five
#print axioms Strips11.M3Audit.exists_noSelf_ge_wcnt
#print axioms Strips11.M3Audit.noSelf_attains_twelve_at_six
#print axioms Strips11.M3Audit.exists_noSelf_shortest_at_five
#print axioms Strips11.M3Audit.wcnt_ge_of_sum_le
#print axioms Strips11.M3Audit.eight_top_balanced
#print axioms Strips11.M3Audit.eight_top_profile_forced
#print axioms Strips11.M3Audit.four_n_sub_thirteen_not_a_class_bound

-- M3Eng7.lean
#print axioms Strips11.M3Eng7.plan_solves
#print axioms Strips11.M3Eng7.plan_len
#print axioms Strips11.M3Eng7.T_solvable
#print axioms Strips11.M3Eng7.encv_lt
#print axioms Strips11.M3Eng7.rho_init
#print axioms Strips11.M3Eng7.rho_goal
#print axioms Strips11.M3Eng7.rho_step
#print axioms Strips11.M3Eng7.length_lower_aux
#print axioms Strips11.M3Eng7.T_minLen_ge
#print axioms Strips11.M3Eng7.T_minLen_le
#print axioms Strips11.M3Eng7.T_minLen
#print axioms Strips11.M3Eng7.plan_writes_15
#print axioms Strips11.M3Eng7.plan_writes_all
#print axioms Strips11.M3Eng7.P2n_fails_at_seven
#print axioms Strips11.M3Eng7.rhoW_init
#print axioms Strips11.M3Eng7.rhoW_goal
#print axioms Strips11.M3Eng7.rhoW_step
#print axioms Strips11.M3Eng7.writes_lower_aux
#print axioms Strips11.M3Eng7.T_writes_four_ge
#print axioms Strips11.M3Eng7.P2n_fails_every_plan_at_seven
#print axioms Strips11.M3Eng7.no_plan_below_two_n
#print axioms Strips11.M3Eng7.acts_engine
#print axioms Strips11.M3Eng7.goal_engine
#print axioms Strips11.M3Eng7.init_T
#print axioms Strips11.M3Eng7.init_eng

-- M3Gate9.lean
#print axioms Strips11.M3Gate9.encv_lt
#print axioms Strips11.M3Gate9.rho_init
#print axioms Strips11.M3Gate9.rho_goal
#print axioms Strips11.M3Gate9.rho_step
#print axioms Strips11.M3Gate9.length_lower_aux
#print axioms Strips11.M3Gate9.plan_solves
#print axioms Strips11.M3Gate9.plan_len
#print axioms Strips11.M3Gate9.TK_solvable
#print axioms Strips11.M3Gate9.TK_minLen_le
#print axioms Strips11.M3Gate9.TK_minLen_ge
#print axioms Strips11.M3Gate9.TK_minLen

-- M3Hunt.lean
#print axioms Strips11.M3Hunt.not_dep_of_sink
#print axioms Strips11.M3Hunt.depReach_of_sink
#print axioms Strips11.M3Hunt.not_oneClass_of_sink
#print axioms Strips11.M3Hunt.eng9_sink
#print axioms Strips11.M3Hunt.eng9_mem_eight
#print axioms Strips11.M3Hunt.eng9_mem_zero
#print axioms Strips11.M3Hunt.eng9_not_oneClass
#print axioms Strips11.M3Hunt.eng9_not_oneClass_minLen
#print axioms Strips11.M3Hunt.eng10_sink
#print axioms Strips11.M3Hunt.eng10_mem
#print axioms Strips11.M3Hunt.eng10_mem_zero
#print axioms Strips11.M3Hunt.eng10_not_oneClass
#print axioms Strips11.M3Hunt.eng11_sink
#print axioms Strips11.M3Hunt.eng11_mem
#print axioms Strips11.M3Hunt.eng11_mem_zero
#print axioms Strips11.M3Hunt.eng11_not_oneClass
#print axioms Strips11.M3Hunt.eng12_sink
#print axioms Strips11.M3Hunt.eng12_mem
#print axioms Strips11.M3Hunt.eng12_mem_zero
#print axioms Strips11.M3Hunt.eng12_not_oneClass
#print axioms Strips11.M3Hunt.ladder_outside_class

-- M3P2nFalse.lean
#print axioms Strips11.M3P2n.wcnt_eq_writesOf
#print axioms Strips11.M3P2n.record52_plan_profile
#print axioms Strips11.M3P2n.record52_plan_shortest
#print axioms Strips11.M3P2n.P2n_fails
#print axioms Strips11.M3P2n.not_P2n
#print axioms Strips11.M3P2n.P2n_fails_every_plan
#print axioms Strips11.M3P2n.profile_const_ge_three
#print axioms Strips11.M3P2n.profile_const_ge_three'
#print axioms Strips11.M3P2n.certified_profile_ladder

-- M3Rank.lean
#print axioms Strips11.M3T.step_apply
#print axioms Strips11.M3T.InF_reuse_true
#print axioms Strips11.M3T.InF_reuse_false
#print axioms Strips11.M3T.InF_step
#print axioms Strips11.M3T.InF_of_suf0
#print axioms Strips11.M3T.goal_not_InF
#print axioms Strips11.M3T.rho_top
#print axioms Strips11.M3T.rho_le
#print axioms Strips11.M3T.rho_step
#print axioms Strips11.M3T.rho_run
#print axioms Strips11.M3T.first_one_ge
#print axioms Strips11.M3T.InF_run
#print axioms Strips11.M3T.minLen_Tail_ge
#print axioms Strips11.M3T.minLen_T_ge_three

-- M3Rec9.lean
#print axioms Strips11.M3Rec9.encv_lt
#print axioms Strips11.M3Rec9.rho_init
#print axioms Strips11.M3Rec9.rho_goal
#print axioms Strips11.M3Rec9.rho_step
#print axioms Strips11.M3Rec9.length_lower_aux
#print axioms Strips11.M3Rec9.plan_solves
#print axioms Strips11.M3Rec9.plan_len
#print axioms Strips11.M3Rec9.T_solvable
#print axioms Strips11.M3Rec9.T_minLen_le
#print axioms Strips11.M3Rec9.T_minLen_ge
#print axioms Strips11.M3Rec9.T_minLen
#print axioms Strips11.M3Rec9.T_goal_card
#print axioms Strips11.M3Rec9.T_acts_card
#print axioms Strips11.M3Rec9.hdep_0_7
#print axioms Strips11.M3Rec9.hdep_1_8
#print axioms Strips11.M3Rec9.hdep_2_0
#print axioms Strips11.M3Rec9.hdep_2_1
#print axioms Strips11.M3Rec9.hdep_2_7
#print axioms Strips11.M3Rec9.hdep_3_5
#print axioms Strips11.M3Rec9.hdep_3_6
#print axioms Strips11.M3Rec9.hdep_4_0
#print axioms Strips11.M3Rec9.hdep_4_2
#print axioms Strips11.M3Rec9.hdep_4_6
#print axioms Strips11.M3Rec9.hdep_4_7
#print axioms Strips11.M3Rec9.hdep_5_3
#print axioms Strips11.M3Rec9.hdep_5_6
#print axioms Strips11.M3Rec9.hdep_6_4
#print axioms Strips11.M3Rec9.hdep_7_1
#print axioms Strips11.M3Rec9.hdep_7_2
#print axioms Strips11.M3Rec9.hdep_8_1
#print axioms Strips11.M3Rec9.hdep_8_3
#print axioms Strips11.M3Rec9.hdep_8_5
#print axioms Strips11.M3Rec9.chain_0_0
#print axioms Strips11.M3Rec9.chain_0_1
#print axioms Strips11.M3Rec9.chain_0_2
#print axioms Strips11.M3Rec9.chain_0_3
#print axioms Strips11.M3Rec9.chain_0_4
#print axioms Strips11.M3Rec9.chain_0_5
#print axioms Strips11.M3Rec9.chain_0_6
#print axioms Strips11.M3Rec9.chain_0_7
#print axioms Strips11.M3Rec9.chain_0_8
#print axioms Strips11.M3Rec9.chain_1_0
#print axioms Strips11.M3Rec9.chain_1_1
#print axioms Strips11.M3Rec9.chain_1_2
#print axioms Strips11.M3Rec9.chain_1_3
#print axioms Strips11.M3Rec9.chain_1_4
#print axioms Strips11.M3Rec9.chain_1_5
#print axioms Strips11.M3Rec9.chain_1_6
#print axioms Strips11.M3Rec9.chain_1_7
#print axioms Strips11.M3Rec9.chain_1_8
#print axioms Strips11.M3Rec9.chain_2_0
#print axioms Strips11.M3Rec9.chain_2_1
#print axioms Strips11.M3Rec9.chain_2_2
#print axioms Strips11.M3Rec9.chain_2_3
#print axioms Strips11.M3Rec9.chain_2_4
#print axioms Strips11.M3Rec9.chain_2_5
#print axioms Strips11.M3Rec9.chain_2_6
#print axioms Strips11.M3Rec9.chain_2_7
#print axioms Strips11.M3Rec9.chain_2_8
#print axioms Strips11.M3Rec9.chain_3_0
#print axioms Strips11.M3Rec9.chain_3_1
#print axioms Strips11.M3Rec9.chain_3_2
#print axioms Strips11.M3Rec9.chain_3_3
#print axioms Strips11.M3Rec9.chain_3_4
#print axioms Strips11.M3Rec9.chain_3_5
#print axioms Strips11.M3Rec9.chain_3_6
#print axioms Strips11.M3Rec9.chain_3_7
#print axioms Strips11.M3Rec9.chain_3_8
#print axioms Strips11.M3Rec9.chain_4_0
#print axioms Strips11.M3Rec9.chain_4_1
#print axioms Strips11.M3Rec9.chain_4_2
#print axioms Strips11.M3Rec9.chain_4_3
#print axioms Strips11.M3Rec9.chain_4_4
#print axioms Strips11.M3Rec9.chain_4_5
#print axioms Strips11.M3Rec9.chain_4_6
#print axioms Strips11.M3Rec9.chain_4_7
#print axioms Strips11.M3Rec9.chain_4_8
#print axioms Strips11.M3Rec9.chain_5_0
#print axioms Strips11.M3Rec9.chain_5_1
#print axioms Strips11.M3Rec9.chain_5_2
#print axioms Strips11.M3Rec9.chain_5_3
#print axioms Strips11.M3Rec9.chain_5_4
#print axioms Strips11.M3Rec9.chain_5_5
#print axioms Strips11.M3Rec9.chain_5_6
#print axioms Strips11.M3Rec9.chain_5_7
#print axioms Strips11.M3Rec9.chain_5_8
#print axioms Strips11.M3Rec9.chain_6_0
#print axioms Strips11.M3Rec9.chain_6_1
#print axioms Strips11.M3Rec9.chain_6_2
#print axioms Strips11.M3Rec9.chain_6_3
#print axioms Strips11.M3Rec9.chain_6_4
#print axioms Strips11.M3Rec9.chain_6_5
#print axioms Strips11.M3Rec9.chain_6_6
#print axioms Strips11.M3Rec9.chain_6_7
#print axioms Strips11.M3Rec9.chain_6_8
#print axioms Strips11.M3Rec9.chain_7_0
#print axioms Strips11.M3Rec9.chain_7_1
#print axioms Strips11.M3Rec9.chain_7_2
#print axioms Strips11.M3Rec9.chain_7_3
#print axioms Strips11.M3Rec9.chain_7_4
#print axioms Strips11.M3Rec9.chain_7_5
#print axioms Strips11.M3Rec9.chain_7_6
#print axioms Strips11.M3Rec9.chain_7_7
#print axioms Strips11.M3Rec9.chain_7_8
#print axioms Strips11.M3Rec9.chain_8_0
#print axioms Strips11.M3Rec9.chain_8_1
#print axioms Strips11.M3Rec9.chain_8_2
#print axioms Strips11.M3Rec9.chain_8_3
#print axioms Strips11.M3Rec9.chain_8_4
#print axioms Strips11.M3Rec9.chain_8_5
#print axioms Strips11.M3Rec9.chain_8_6
#print axioms Strips11.M3Rec9.chain_8_7
#print axioms Strips11.M3Rec9.chain_8_8
#print axioms Strips11.M3Rec9.reach_all
#print axioms Strips11.M3Rec9.T_oneClass

-- M3Rep.lean
#print axioms Strips11.M3Rep.key_run_take_mem_projKeys
#print axioms Strips11.M3Rep.two_mul_card_projKeys_ge
#print axioms Strips11.M3Rep.wcnt_le_card_projKeys
#print axioms Strips11.M3Rep.wcnt_le_min_card_repeats
#print axioms Strips11.M3Rep.doubled_le_card_projKeys
#print axioms Strips11.M3Rep.wcnt_le_doubled_le_card
#print axioms Strips11.M3Rep.two_mul_doubled_le
#print axioms Strips11.M3Rep.two_mul_wcnt_le_of_dual
#print axioms Strips11.M3Rep.min_card_repeats_pair
#print axioms Strips11.M3Rep.no_write_of_wcnt_zero
#print axioms Strips11.M3Rep.wcnt_eq_zero_of_card_eq
#print axioms Strips11.M3Rep.card_eq_of_wcnt_eq_zero
#print axioms Strips11.M3Rep.card_ge_half
#print axioms Strips11.M3Rep.card_gt_of_long
#print axioms Strips11.M3Rep.dual_collapses_of_long
#print axioms Strips11.M3Rep.wcnt_le_four_n_of_short
#print axioms Strips11.M3Rep.profile_four_n_of_minLen
#print axioms Strips11.M3Rep.minLen_le_of_repeats
#print axioms Strips11.M3Rep.minLen_le_four_n_sq
#print axioms Strips11.M3Rep.Path6_dual_values
#print axioms Strips11.M3Rep.N2_dual_tight
#print axioms Strips11.M3Rep.Path6_dual_gap
#print axioms Strips11.M3Rep.Path6_max_repeats
#print axioms Strips11.M3Rep.engine7_repeats_ge
#print axioms Strips11.M3Rep.engine7_repeat_attained
#print axioms Strips11.M3Rep.Record52_repeat_attained

-- M3Splice.lean
#print axioms Strips11.M3Splice.exists_shorter_of_agree_of_unwritten
#print axioms Strips11.M3Splice.exists_shorter_of_agree_recovered
#print axioms Strips11.M3Splice.exists_separator_of_shortest
#print axioms Strips11.M3Splice.proj_pair_needs_read_or_goal
#print axioms Strips11.M3Splice.not_written_of_not_read
#print axioms Strips11.M3Splice.exists_read_after_of_proj_agree
#print axioms Strips11.M3Splice.write_read_after_of_later_write

-- M3Zero.lean
#print axioms Strips11.M3Z.jump_key
#print axioms Strips11.M3Z.last_key
#print axioms Strips11.M3Z.dn_key
#print axioms Strips11.M3Z.zero_parent
#print axioms Strips11.M3Z.zero_height_aux
#print axioms Strips11.M3Z.zero_height
#print axioms Strips11.M3Z.valid_append_right
#print axioms Strips11.M3Z.minLen_ge_three_halves

-- M4AuditFindings.lean
#print axioms Strips11.M4Audit.lipT_srcAt
#print axioms Strips11.M4Audit.lipT_funSrc
#print axioms Strips11.M4Audit.lipT_valid
#print axioms Strips11.M4Audit.lipT_wcnt
#print axioms Strips11.M4Audit.srcAt_funSrc_noOpFree_necessary
#print axioms Strips11.M4Audit.not_gating_of_bijLicence
#print axioms Strips11.M4Audit.EffCycle.exists_pos_period
#print axioms Strips11.M4Audit.EffCycle.surjective_f
#print axioms Strips11.M4Audit.EffCycle.injective_f
#print axioms Strips11.M4Audit.EffCycle.period_le
#print axioms Strips11.M4Audit.EffCycle.period_ge
#print axioms Strips11.M4Audit.EffCycle.effMap_singleSCC_bij
#print axioms Strips11.M4Audit.EffCycle.effMap_singleSCC_iterate_n
#print axioms Strips11.M4Audit.EffCycle.effMap_singleSCC_conj
#print axioms Strips11.M4Audit.Levels.hjust_of_shortest
#print axioms Strips11.M4Audit.Levels.minLen_le_n_mul_depth_of_shortest
#print axioms Strips11.M4Audit.Levels.justDepth_le_depth_of_shortest
#print axioms Strips11.M4Audit.Levels.levels_gt_of_sq_lt_minLen_every
#print axioms Strips11.M4Audit.Levels.path6_every_shortest_ge_seven
#print axioms Strips11.M4Audit.Census.T5_no_dep_43
#print axioms Strips11.M4Audit.Census.T5_dep_census

-- M4Boundary.lean
#print axioms Strips11.M4Audit.Boundary.nxt_fin_one
#print axioms Strips11.M4Audit.Boundary.eff_val_step
#print axioms Strips11.M4Audit.Boundary.run_val
#print axioms Strips11.M4Audit.Boundary.minLen_le_one
#print axioms Strips11.M4Audit.Boundary.minLen_le_zero
#print axioms Strips11.M4Audit.Boundary.minLen_le_of_bij_all

-- M4Freeze.lean
#print axioms Strips11.M4Freeze.mem_support
#print axioms Strips11.M4Freeze.support_le
#print axioms Strips11.M4Freeze.window_length_le
#print axioms Strips11.M4Freeze.length_le_two_pow_support
#print axioms Strips11.M4Freeze.support_ge_of_length
#print axioms Strips11.M4Freeze.minLen_le_two_pow_support
#print axioms Strips11.M4Freeze.wcnt_le_two_pow_support
#print axioms Strips11.M4Freeze.four_step_three
#print axioms Strips11.M4Freeze.cex_needs_support
#print axioms Strips11.M4Freeze.wcnt_le_two_pow_pred
#print axioms Strips11.M4Freeze.profile_of_small_support
#print axioms Strips11.M4Freeze.prefInj_append_left
#print axioms Strips11.M4Freeze.prefInj_append_right
#print axioms Strips11.M4Freeze.window_segment
#print axioms Strips11.M4Freeze.window_support_ge

-- M4Lip.lean
#print axioms Strips11.M4Lip.step_other
#print axioms Strips11.M4Lip.step_own
#print axioms Strips11.M4Lip.inv2_step
#print axioms Strips11.M4Lip.inv2_run
#print axioms Strips11.M4Lip.wcnt_le_of_srcAt_funSrc
#print axioms Strips11.M4Lip.filter_length_mono
#print axioms Strips11.M4Lip.wcnt_le_of_tgtAt
#print axioms Strips11.M4Lip.lip_at_edge
#print axioms Strips11.M4Lip.srcAt_of_srcMap
#print axioms Strips11.M4Lip.wcnt_le_source_of_fun
#print axioms Strips11.M4Lip.srcAt_closedTrack
#print axioms Strips11.M4Lip.tgtAt_closedTrack
#print axioms Strips11.M4Lip.functional_iff_funSrc
#print axioms Strips11.M4Lip.two_gate_recovered
#print axioms Strips11.M4Lip.wcnt_le_iterate
#print axioms Strips11.M4Lip.step_of_arc_lip
#print axioms Strips11.M4Lip.sum_map_wcnt_of_nodup
#print axioms Strips11.M4Lip.minLen_le_of_srcMap_arc
#print axioms Strips11.M4Lip.length_le_of_cheap_arc
#print axioms Strips11.M4Lip.length_le_of_srcMap_arc
#print axioms Strips11.M4Lip.sharp6_counts
#print axioms Strips11.M4Lip.sharp6_funSrc_needed
#print axioms Strips11.M4Lip.P5_len
#print axioms Strips11.M4Lip.T5_minLen
#print axioms Strips11.M4Lip.P5_solves
#print axioms Strips11.M4Lip.P5_shortest
#print axioms Strips11.M4Lip.T5_counts
#print axioms Strips11.M4Lip.tn5_srcAt_needed
#print axioms Strips11.M4Lip.tn5_srcAt_census
#print axioms Strips11.M4Lip.tn5_last_edge_ok
#print axioms Strips11.M4Lip.tn_family_gap

-- M4Lit.lean
#print axioms Strips11.M4Lit.lit_eq_of
#print axioms Strips11.M4Lit.action_eq_of
#print axioms Strips11.M4Lit.wlit_var
#print axioms Strips11.M4Lit.rlit_var
#print axioms Strips11.M4Lit.action_det
#print axioms Strips11.M4Lit.pre_eq_eff_of_justR
#print axioms Strips11.M4Lit.litDep_of_justR
#print axioms Strips11.M4Lit.dep'_of_litDep
#print axioms Strips11.M4Lit.chainStep_spec
#print axioms Strips11.M4Lit.chainLits_length
#print axioms Strips11.M4Lit.chainLits_map_var
#print axioms Strips11.M4Lit.chainLitAt_succ_dep
#print axioms Strips11.M4Lit.chainLitAt_succ_var_ne
#print axioms Strips11.M4Lit.chainLitAt_succ_ne
#print axioms Strips11.M4Lit.nxt_wlit_twin
#print axioms Strips11.M4Lit.twin_written_between
#print axioms Strips11.M4Lit.twin_written_between_of_shortest
#print axioms Strips11.M4Lit.chainLitAt_inj_of_noTwin
#print axioms Strips11.M4Lit.effAt_chainStep
#print axioms Strips11.M4Lit.chainStep_lt
#print axioms Strips11.M4Lit.card_occ_le_twin
#print axioms Strips11.M4Lit.lit_eq_or_twin
#print axioms Strips11.M4Lit.occ_le_twin_of_singlePolarity
#print axioms Strips11.M4Lit.occ_le_offchain_twin

-- M4Profile.lean
#print axioms Strips11.M4Profile.key_self
#print axioms Strips11.M4Profile.key_of_ne
#print axioms Strips11.M4Profile.key_set_of_var
#print axioms Strips11.M4Profile.key_set
#print axioms Strips11.M4Profile.key_congr
#print axioms Strips11.M4Profile.key_step_self
#print axioms Strips11.M4Profile.projKeys_nil
#print axioms Strips11.M4Profile.projKeys_eq_of_key_eq
#print axioms Strips11.M4Profile.projKeys_cons_self
#print axioms Strips11.M4Profile.wcnt_add_card_projKeys_le
#print axioms Strips11.M4Profile.wcnt_le_length_sub_card
#print axioms Strips11.M4Profile.wcnt_le_repeats
#print axioms Strips11.M4Profile.card_projKeys_pos
#print axioms Strips11.M4Profile.shortest_two_bounds
#print axioms Strips11.M4Profile.repeats_imp_p2n
#print axioms Strips11.M4Profile.sat_step_iff
#print axioms Strips11.M4Profile.valid_iff_sat_start
#print axioms Strips11.M4Profile.run_apply_of_no_write
#print axioms Strips11.M4Profile.run_agree_off
#print axioms Strips11.M4Profile.run_agree_of_no_write_then
#print axioms Strips11.M4Profile.mem_of_mem_erase
#print axioms Strips11.M4Profile.solve_erase_write
#print axioms Strips11.M4Profile.wcnt_append
#print axioms Strips11.M4Profile.filter_eq_nil
#print axioms Strips11.M4Profile.filter_cons_self
#print axioms Strips11.M4Profile.wcnt_pos
#print axioms Strips11.M4Profile.exists_decomp_last_write
#print axioms Strips11.M4Profile.exists_two_writes_decomp
#print axioms Strips11.M4Profile.wcnt_le_one_of_shortest
#print axioms Strips11.M4Profile.minLen_le_of_noCross
#print axioms Strips11.M4Profile.copy2_noCross
#print axioms Strips11.M4Profile.copy2_solves
#print axioms Strips11.M4Profile.copy2_not_solves_nil
#print axioms Strips11.M4Profile.copy2_minLen
#print axioms Strips11.M4Profile.copy2_wcnt
#print axioms Strips11.M4Profile.copy2_bounds_attained
#print axioms Strips11.M4Profile.Path6_repeat_sharper
#print axioms Strips11.M4Profile.mix_of_noCross
#print axioms Strips11.M4Profile.mix_of_effectsDetermined
#print axioms Strips11.M4Profile.valid_of_agree_off
#print axioms Strips11.M4Profile.solve_erase_write_noRead
#print axioms Strips11.M4Profile.wcnt_le_one_of_shortest_mix
#print axioms Strips11.M4Profile.minLen_le_of_mix
#print axioms Strips11.M4Profile.flipBoth_mix
#print axioms Strips11.M4Profile.flipBoth_not_noCross
#print axioms Strips11.M4Profile.N2_repeat_tight

-- M4Rung.lean
#print axioms Strips11.M4Rung.two_pow_pred_le_four_mul
#print axioms Strips11.M4Rung.not_eight_mul_lt_two_pow
#print axioms Strips11.M4Rung.wcnt_le_four_mul_of_le_five
#print axioms Strips11.M4Rung.six_le_of_four_mul_lt_wcnt
#print axioms Strips11.M4Rung.eight_mul_succ_le_minLen_of_four_mul_lt_wcnt

-- M4Table.lean
#print axioms Strips11.M4Table.coreTask_empty
#print axioms Strips11.M4Table.eq_empty_of_all_not_unipolar
#print axioms Strips11.M4Table.class_collapses_of_all_bipolar
#print axioms Strips11.M4Table.not_class_of_all_bipolar
#print axioms Strips11.M4Table.gateT_dep_nxt
#print axioms Strips11.M4Table.gateT_not_acyclicD
#print axioms Strips11.M4Table.gateT_not_unipolar
#print axioms Strips11.M4Table.gateT_coreRank_excluded
#print axioms Strips11.M4Table.ringT_dep_nxt
#print axioms Strips11.M4Table.ringT_not_acyclicD
#print axioms Strips11.M4Table.gateOne_eff
#print axioms Strips11.M4Table.gateZero_eff
#print axioms Strips11.M4Table.writeFrom_zero_true
#print axioms Strips11.M4Table.writeFrom_zero_false
#print axioms Strips11.M4Table.ringT_not_unipolar
#print axioms Strips11.M4Table.ringT_coreRank_excluded
#print axioms Strips11.M4Table.flipT_dep_nxt
#print axioms Strips11.M4Table.flipT_not_acyclicD
#print axioms Strips11.M4Table.flipT_not_unipolar
#print axioms Strips11.M4Table.flipT_coreRank_excluded
#print axioms Strips11.M4Table.Pn_mem_wAct
#print axioms Strips11.M4Table.Pn_mem_aOP
#print axioms Strips11.M4Table.Pn_not_unipolar
#print axioms Strips11.M4Table.Pn_mem_kAct
#print axioms Strips11.M4Table.Pn_not_acyclicD
#print axioms Strips11.M4Table.Pn_coreRank_excluded
#print axioms Strips11.M4Table.up_eff_true
#print axioms Strips11.M4Table.dn_eff_var
#print axioms Strips11.M4Table.upChain_eff_true
#print axioms Strips11.M4Table.dnChain_eff_var_le
#print axioms Strips11.M4Table.good_seedUp
#print axioms Strips11.M4Table.good_up
#print axioms Strips11.M4Table.good_jumpUp
#print axioms Strips11.M4Table.good_seedDn
#print axioms Strips11.M4Table.good_jumpDn
#print axioms Strips11.M4Table.good_upChain
#print axioms Strips11.M4Table.good_dnChain
#print axioms Strips11.M4Table.good_roundA0
#print axioms Strips11.M4Table.good_roundB0
#print axioms Strips11.M4Table.good_roundAj
#print axioms Strips11.M4Table.good_roundBj
#print axioms Strips11.M4Table.good_roundBj'
#print axioms Strips11.M4Table.good_stages
#print axioms Strips11.M4Table.plan_good
#print axioms Strips11.M4Table.T_unipolar_last

-- M5Assembly.lean
#print axioms Strips11.M5Assembly.polyPlans_of_depthBound_four
#print axioms Strips11.M5Assembly.polyPlans_of_depthBound_any
#print axioms Strips11.M5Assembly.polyPlans_of_profile
#print axioms Strips11.M5Assembly.polyPlans_of_sum_laps_route
#print axioms Strips11.M5Assembly.polyPlans_of_sum_laps_cyclic
#print axioms Strips11.M5Assembly.wcnt_le_terms_add_fiber_budget
#print axioms Strips11.M5Assembly.polyPlans_of_fiber_budget
#print axioms Strips11.M5Assembly.rIter_get_eq
#print axioms Strips11.M5Assembly.chainVal_spec
#print axioms Strips11.M5Assembly.chainVars_nodup_of_acyclicD'
#print axioms Strips11.M5Assembly.laps_eq_zero_of_acyclicD'
#print axioms Strips11.M5Assembly.sum_laps_eq_zero_of_acyclicD'
#print axioms Strips11.M5Assembly.fiber_card_le_one_of_noCycle
#print axioms Strips11.M5Assembly.fiber_budget_zero_of_acyclicD'
#print axioms Strips11.M5Assembly.wcnt_le_terms_of_acyclicD'
#print axioms Strips11.M5Assembly.chainVars_eq_ofFn
#print axioms Strips11.M5Assembly.chainVar_inj_of_noCycle
#print axioms Strips11.M5Assembly.count_chainVars_le_one_of_noCycle
#print axioms Strips11.M5Assembly.laps_le_cycPos
#print axioms Strips11.M5Assembly.sum_laps_le_cycPos
#print axioms Strips11.M5Assembly.chainVar_eq_wvar_chainStep
#print axioms Strips11.M5Assembly.lev_le_card_acts_of_injective
#print axioms Strips11.M5Assembly.champion_chain_labels_repeat
#print axioms Strips11.M5Assembly.lev_le_n_add_cycPos
#print axioms Strips11.M5Assembly.depth_le_n_add_sup_cycPos
#print axioms Strips11.M5Assembly.polyPlans_of_cycPos_linear
#print axioms Strips11.M5Assembly.polyPlans_of_budget_cyclic

-- M5Cert.lean
#print axioms Strips11.M5Cert.encv_lt
#print axioms Strips11.M5Cert.rho_init
#print axioms Strips11.M5Cert.rho_goal
#print axioms Strips11.M5Cert.rho_step_0
#print axioms Strips11.M5Cert.rho_step_1
#print axioms Strips11.M5Cert.rho_step_2
#print axioms Strips11.M5Cert.rho_step_3
#print axioms Strips11.M5Cert.rho_step_4
#print axioms Strips11.M5Cert.rho_step_5
#print axioms Strips11.M5Cert.rho_step_6
#print axioms Strips11.M5Cert.rho_step_7
#print axioms Strips11.M5Cert.rho_step_8
#print axioms Strips11.M5Cert.rho_step_9
#print axioms Strips11.M5Cert.rho_step_10
#print axioms Strips11.M5Cert.rho_step_11
#print axioms Strips11.M5Cert.rho_step_12
#print axioms Strips11.M5Cert.rho_step_13
#print axioms Strips11.M5Cert.rho_step_14
#print axioms Strips11.M5Cert.rho_step_15
#print axioms Strips11.M5Cert.rho_step_16
#print axioms Strips11.M5Cert.rho_step_17
#print axioms Strips11.M5Cert.rho_step_18
#print axioms Strips11.M5Cert.rho_step_19
#print axioms Strips11.M5Cert.rho_step_20
#print axioms Strips11.M5Cert.mem_actL
#print axioms Strips11.M5Cert.rho_step
#print axioms Strips11.M5Cert.length_lower_aux
#print axioms Strips11.M5Cert.plan_solves
#print axioms Strips11.M5Cert.plan_len
#print axioms Strips11.M5Cert.T_solvable
#print axioms Strips11.M5Cert.T_minLen_le
#print axioms Strips11.M5Cert.T_minLen_ge
#print axioms Strips11.M5Cert.T_minLen
#print axioms Strips11.M5Cert.T_goal_card
#print axioms Strips11.M5Cert.edge_0_1
#print axioms Strips11.M5Cert.edge_0_2
#print axioms Strips11.M5Cert.edge_0_3
#print axioms Strips11.M5Cert.edge_1_0
#print axioms Strips11.M5Cert.edge_1_4
#print axioms Strips11.M5Cert.edge_2_3
#print axioms Strips11.M5Cert.edge_3_0
#print axioms Strips11.M5Cert.edge_4_1
#print axioms Strips11.M5Cert.reach_to_root
#print axioms Strips11.M5Cert.reach_from_root
#print axioms Strips11.M5Cert.T_oneClass
#print axioms Strips11.M5Cert.runBound_at

-- M5Exact.lean
#print axioms Strips11.M5Exact.wt_nonneg
#print axioms Strips11.M5Exact.wt_le
#print axioms Strips11.M5Exact.sum_dx
#print axioms Strips11.M5Exact.sum_x_eq_iff
#print axioms Strips11.M5Exact.mem_admF
#print axioms Strips11.M5Exact.admF_nonempty
#print axioms Strips11.M5Exact.exists_shortest_play
#print axioms Strips11.M5Exact.chipLen_mem
#print axioms Strips11.M5Exact.chipLen_min
#print axioms Strips11.M5Exact.chipLen_eq_min_pval
#print axioms Strips11.M5Exact.kcount_eq_pot_add
#print axioms Strips11.M5Exact.exists_unused_site_of_shortest
#print axioms Strips11.M5Exact.reachable_iff
#print axioms Strips11.M5Exact.chipCycle_true
#print axioms Strips11.M5Exact.chipCycle_zero
#print axioms Strips11.M5Exact.toggle_unused_site_of_goal
#print axioms Strips11.M5Exact.bitZ_decide
#print axioms Strips11.M5Exact.wt_halfA
#print axioms Strips11.M5Exact.wt_halfB
#print axioms Strips11.M5Exact.sum_range_idZ
#print axioms Strips11.M5Exact.reachable_half
#print axioms Strips11.M5Exact.sq_le_chipLen_half
#print axioms Strips11.M5Exact.zero_dx
#print axioms Strips11.M5Exact.cval
#print axioms Strips11.M5Exact.hhalf_step
#print axioms Strips11.M5Exact.pot_half
#print axioms Strips11.M5Exact.sum_hhalf
#print axioms Strips11.M5Exact.minv_hhalf
#print axioms Strips11.M5Exact.pval_zero_half
#print axioms Strips11.M5Exact.chipLen_half_exact

-- M5Mult.lean
#print axioms Strips11.M5Mult.valid_acts_mem
#print axioms Strips11.M5Mult.wcnt_as_countP
#print axioms Strips11.M5Mult.wcnt_le_card_mul
#print axioms Strips11.M5Mult.writers_card_le
#print axioms Strips11.M5Mult.plan_writers_card_le
#print axioms Strips11.M5Mult.unit_multiplicity_route
#print axioms Strips11.M5Mult.exists_repeat_of_wcnt_gt
#print axioms Strips11.M5Mult.two_n_mul_exceeds
#print axioms Strips11.M5Mult.engine_writers_filter
#print axioms Strips11.M5Mult.engine_writers_card
#print axioms Strips11.M5Mult.engine7_some_action_four

-- M5Pad.lean
#print axioms Strips11.M5Pad.step_eq_self_of_sterile
#print axioms Strips11.M5Pad.sterileFree_append
#print axioms Strips11.M5Pad.sterileFree_prune
#print axioms Strips11.M5Pad.prune_eq_self
#print axioms Strips11.M5Pad.prune_idem
#print axioms Strips11.M5Pad.prune_length_le
#print axioms Strips11.M5Pad.prune_run
#print axioms Strips11.M5Pad.prune_valid
#print axioms Strips11.M5Pad.exists_shortest_sterileFree
#print axioms Strips11.M5Pad.mem_upChain
#print axioms Strips11.M5Pad.up_mem_acts
#print axioms Strips11.M5Pad.seedDn_mem_acts
#print axioms Strips11.M5Pad.pumpPair_length
#print axioms Strips11.M5Pad.pumpPair_run
#print axioms Strips11.M5Pad.pumpPair_validP
#print axioms Strips11.M5Pad.pumpPair_sterileFree
#print axioms Strips11.M5Pad.pumpPair_mem
#print axioms Strips11.M5Pad.pumpIter_zero
#print axioms Strips11.M5Pad.pumpIter_succ
#print axioms Strips11.M5Pad.pumpIter_run
#print axioms Strips11.M5Pad.pumpIter_validP
#print axioms Strips11.M5Pad.pumpIter_mem
#print axioms Strips11.M5Pad.pumpIter_length
#print axioms Strips11.M5Pad.pumpIter_sterileFree
#print axioms Strips11.M5Pad.pumpIter_not_pruned
#print axioms Strips11.M5Pad.pumpIter_solves
#print axioms Strips11.M5Pad.pumpIter_len_add
#print axioms Strips11.M5Pad.zeros_append
#print axioms Strips11.M5Pad.ones_append
#print axioms Strips11.M5Pad.pumpPair_zeros
#print axioms Strips11.M5Pad.pumpPair_ones
#print axioms Strips11.M5Pad.pumpIter_zeros
#print axioms Strips11.M5Pad.pumpIter_ones
#print axioms Strips11.M5Pad.padding_survives

-- M5Refeed.lean
#print axioms Strips11.M5Refeed.mem_srcSet
#print axioms Strips11.M5Refeed.mem_depSet
#print axioms Strips11.M5Refeed.eff_mem_depSet
#print axioms Strips11.M5Refeed.not_mem_srcSet_self
#print axioms Strips11.M5Refeed.rcnt_le_sum_wcnt_dep
#print axioms Strips11.M5Refeed.wcnt_le_one_add_sum_dep
#print axioms Strips11.M5Refeed.wcnt_le_one_of_no_dep
#print axioms Strips11.M5Refeed.rcnt_le_sum_srcSet_add_other
#print axioms Strips11.M5Refeed.wcnt_le_srcSet_add_other
#print axioms Strips11.M5Refeed.wcnt_le_one_of_source_cold
#print axioms Strips11.M5Refeed.binary_charge
#print axioms Strips11.M5Refeed.plan4_length
#print axioms Strips11.M5Refeed.plan4_valid
#print axioms Strips11.M5Refeed.plan4_goal
#print axioms Strips11.M5Refeed.plan4_solves
#print axioms Strips11.M5Refeed.psi4_init
#print axioms Strips11.M5Refeed.psi4_goal
#print axioms Strips11.M5Refeed.psi4_step
#print axioms Strips11.M5Refeed.T4_solvable
#print axioms Strips11.M5Refeed.T4_minLen_ge
#print axioms Strips11.M5Refeed.T4_minLen_le
#print axioms Strips11.M5Refeed.T4_minLen
#print axioms Strips11.M5Refeed.T4_noSelf
#print axioms Strips11.M5Refeed.T4_noGate
#print axioms Strips11.M5Refeed.T4_wcnt
#print axioms Strips11.M5Refeed.T4_src
#print axioms Strips11.M5Refeed.T4_src_cold
#print axioms Strips11.M5Refeed.rankStep_false
#print axioms Strips11.M5Refeed.rankStep_not_a_theorem
#print axioms Strips11.M5Refeed.T4_slack_tight
#print axioms Strips11.M5Refeed.T4_dep_tight
#print axioms Strips11.M5Refeed.wcnt_ge_of_weighted_potential
#print axioms Strips11.M5Refeed.phiW4_init
#print axioms Strips11.M5Refeed.phiW4_goal
#print axioms Strips11.M5Refeed.phiW4_step
#print axioms Strips11.M5Refeed.T4_every_plan_two
#print axioms Strips11.M5Refeed.T4_cold_all
#print axioms Strips11.M5Refeed.rankStep_false_every

-- M5Stay.lean
#print axioms Strips11.M5Stay.noIdle_alternates
#print axioms Strips11.M5Stay.wcntV_balanced
#print axioms Strips11.M5Stay.wcntV_balanced_of_shortest
#print axioms Strips11.M5Stay.cex_both_written
#print axioms Strips11.M5Stay.cex_both_read
#print axioms Strips11.M5Stay.both_written_half
#print axioms Strips11.M5Stay.both_read_half
#print axioms Strips11.M5Stay.proj_visit_two
#print axioms Strips11.M5Stay.proj_write_inj
#print axioms Strips11.M5Stay.exists_ne_of_two_writes
#print axioms Strips11.M5Stay.polyPlans_of_any_const

-- M6Audit.lean
#print axioms Strips11.M6Audit.hot_of_top
#print axioms Strips11.M6Audit.no_uniform_of_top
#print axioms Strips11.M6Audit.eighteen_add_one
#print axioms Strips11.M6Audit.seven_add_one
#print axioms Strips11.M6Audit.four_sq_add_one
#print axioms Strips11.M6Audit.no_seven_flip_hamiltonian
#print axioms Strips11.M6Audit.no_eighteen_flip_hamiltonian
#print axioms Strips11.M6Audit.flip_bound_iff
#print axioms Strips11.M6Audit.no_top_of_flip_bound
#print axioms Strips11.M6Audit.uniform_bound_necessary
#print axioms Strips11.M6Audit.top_at_four
#print axioms Strips11.M6Audit.bound_at_four_ge
#print axioms Strips11.M6Audit.p4n_excludes_top
#print axioms Strips11.M6Audit.p4n_refutes_attainment
#print axioms Strips11.M6Audit.one_goal_no_gain
#print axioms Strips11.M6Audit.zero_goal_no_gain
#print axioms Strips11.M6Audit.two_goal_gain_strict
#print axioms Strips11.M6Audit.forall_form_imp_exists_form
#print axioms Strips11.M6Audit.p2n_exists_form_false
#print axioms Strips11.M6Audit.p2n_exists_form_was_the_live_one

-- M6Boundary.lean
#print axioms Strips11.M6Boundary.mem_LReach
#print axioms Strips11.M6Boundary.card_lit_le
#print axioms Strips11.M6Boundary.lrank_le
#print axioms Strips11.M6Boundary.LReach_mono
#print axioms Strips11.M6Boundary.lrank_arc_le
#print axioms Strips11.M6Boundary.lrank_arc_lt
#print axioms Strips11.M6Boundary.boundary_strict
#print axioms Strips11.M6Boundary.lit_mk
#print axioms Strips11.M6Boundary.term_some
#print axioms Strips11.M6Boundary.term_none
#print axioms Strips11.M6Boundary.term_congr
#print axioms Strips11.M6Boundary.term_le
#print axioms Strips11.M6Boundary.Phi_univ
#print axioms Strips11.M6Boundary.Phi_le
#print axioms Strips11.M6Boundary.Phi_nxtMove
#print axioms Strips11.M6Boundary.Phi_nxtSplit
#print axioms Strips11.M6Boundary.bcnt_le_Phi
#print axioms Strips11.M6Boundary.fresh_not_mem
#print axioms Strips11.M6Boundary.labels_nxt_false
#print axioms Strips11.M6Boundary.labels_nxt_true
#print axioms Strips11.M6Boundary.labels_lfinal
#print axioms Strips11.M6Boundary.ssum_le
#print axioms Strips11.M6Boundary.boundary_count
#print axioms Strips11.M6Boundary.acts_of_runOk
#print axioms Strips11.M6Boundary.boundary_of_not_sameClass
#print axioms Strips11.M6Boundary.boundary_of_acyclic
#print axioms Strips11.M6Boundary.bcnt_eq_length
#print axioms Strips11.M6Boundary.length_le_of_acyclic_literal
#print axioms Strips11.M6Boundary.reflTransGen_eq_of_no_arc
#print axioms Strips11.M6Boundary.exTask_boundary

-- M6Geo.lean
#print axioms Strips11.M6Geo.valid_drop
#print axioms Strips11.M6Geo.run_take_drop
#print axioms Strips11.M6Geo.minLen_le_of_segment
#print axioms Strips11.M6Geo.segment_length_le
#print axioms Strips11.M6Geo.prefInj_segment
#print axioms Strips11.M6Geo.segment_two_mul_wcnt_le

-- M6Hole.lean
#print axioms Strips11.M6Hole.wcnt_append
#print axioms Strips11.M6Hole.rcnt_append
#print axioms Strips11.M6Hole.rcnt_pos_of_mem
#print axioms Strips11.M6Hole.solves_drop_hole_write
#print axioms Strips11.M6Hole.exists_shorter_of_unread_hole_write
#print axioms Strips11.M6Hole.exists_read_after_write
#print axioms Strips11.M6Hole.exists_split_first_write
#print axioms Strips11.M6Hole.wcnt_le_rcnt_aux
#print axioms Strips11.M6Hole.rcnt_eq_zero_of_no_read
#print axioms Strips11.M6Hole.wcnt_le_rcnt_of_hole
#print axioms Strips11.M6Hole.wcnt_eq_zero_of_hole_of_no_read
#print axioms Strips11.M6Hole.wcnt_le_rcnt_add_indicator
#print axioms Strips11.M6Hole.read_val_in_block
#print axioms Strips11.M6Hole.wcntV_eq_zero_of_no_write
#print axioms Strips11.M6Hole.wcntV_append
#print axioms Strips11.M6Hole.rcntV_append
#print axioms Strips11.M6Hole.rcntV_pos_of_mem
#print axioms Strips11.M6Hole.wcntV_le_rcntV_core
#print axioms Strips11.M6Hole.tailReadV_of_hole
#print axioms Strips11.M6Hole.tailReadV_of_goal_other
#print axioms Strips11.M6Hole.wcntV_le_rcntV_of_not_goal
#print axioms Strips11.M6Hole.wcntV_le_rcntV_of_hole

-- M6Rig.lean
#print axioms Strips11.M6Rig.cshaped_up
#print axioms Strips11.M6Rig.cshaped_dn
#print axioms Strips11.M6Rig.cshaped_seedUp
#print axioms Strips11.M6Rig.cshaped_seedDn
#print axioms Strips11.M6Rig.cshaped_jumpUp
#print axioms Strips11.M6Rig.cshaped_jumpDn
#print axioms Strips11.M6Rig.cshaped_upChain
#print axioms Strips11.M6Rig.cshaped_dnChain
#print axioms Strips11.M6Rig.cshaped_roundA0
#print axioms Strips11.M6Rig.cshaped_roundB0
#print axioms Strips11.M6Rig.cshaped_roundAj
#print axioms Strips11.M6Rig.cshaped_roundBj
#print axioms Strips11.M6Rig.cshaped_roundBj'
#print axioms Strips11.M6Rig.cshaped_stages
#print axioms Strips11.M6Rig.cshaped_plan
#print axioms Strips11.M6Rig.cshaped_acts
#print axioms Strips11.M6Rig.prefK_init
#print axioms Strips11.M6Rig.prefK_inc
#print axioms Strips11.M6Rig.prefK_dec
#print axioms Strips11.M6Rig.prefK_noop
#print axioms Strips11.M6Rig.pref_step
#print axioms Strips11.M6Rig.validP_of_valid
#print axioms Strips11.M6Rig.valid_mem
#print axioms Strips11.M6Rig.pref_run
#print axioms Strips11.M6Rig.top_write_forced
#print axioms Strips11.M6Rig.ones_pos_of_mem
#print axioms Strips11.M6Rig.ones_last_ge_one
#print axioms Strips11.M6Rig.decomp_top
#print axioms Strips11.M6Rig.prefix_len_ge
#print axioms Strips11.M6Rig.minLen_ge_n

-- M6SelfFree.lean
#print axioms Strips11.M6SelfFree.realTog_iff
#print axioms Strips11.M6SelfFree.sat_twin_of_not_sat
#print axioms Strips11.M6SelfFree.val_eq_not_of_not_sat
#print axioms Strips11.M6SelfFree.enabled_ofPre_iff
#print axioms Strips11.M6SelfFree.exists_sat_pair
#print axioms Strips11.M6SelfFree.alt_ne
#print axioms Strips11.M6SelfFree.sfTask_init
#print axioms Strips11.M6SelfFree.sfTask_goal
#print axioms Strips11.M6SelfFree.preLit_sfTask
#print axioms Strips11.M6SelfFree.noSelf_sfTask
#print axioms Strips11.M6SelfFree.enabled_sfTask_iff
#print axioms Strips11.M6SelfFree.realTog_sfTask_iff
#print axioms Strips11.M6SelfFree.run_cons
#print axioms Strips11.M6SelfFree.transfer
#print axioms Strips11.M6SelfFree.solvable_of_transfer
#print axioms Strips11.M6SelfFree.minLen_le_of_transfer
#print axioms Strips11.M6SelfFree.minLen_eq_of_realTog
#print axioms Strips11.M6SelfFree.solvable_sfTask
#print axioms Strips11.M6SelfFree.solvable_sfTask_iff
#print axioms Strips11.M6SelfFree.minLen_sfTask
#print axioms Strips11.M6SelfFree.exists_noSelf_minLen_eq
#print axioms Strips11.M6SelfFree.classMax_selfFree
#print axioms Strips11.M6SelfFree.exists_noSelf_wcnt
#print axioms Strips11.M6SelfFree.noSelf_src_vars
#print axioms Strips11.M6SelfFree.wcnt_congr
#print axioms Strips11.M6SelfFree.exists_noSelf_wcnt_eq
#print axioms Strips11.M6SelfFree.exists_noSelf_task_blocking
#print axioms Strips11.M6SelfFree.exists_noSelf_task_src
#print axioms Strips11.M6SelfFree.profile_selfFree
#print axioms Strips11.M6SelfFree.valid_iff_of_acts
#print axioms Strips11.M6SelfFree.minLen_le_of_goal_superset
#print axioms Strips11.M6SelfFree.exists_totalGoal_minLen_ge
#print axioms Strips11.M6SelfFree.cx_zero
#print axioms Strips11.M6SelfFree.cx_cx
#print axioms Strips11.M6SelfFree.cxLit_cxLit
#print axioms Strips11.M6SelfFree.cxAct_cxAct
#print axioms Strips11.M6SelfFree.sat_cxLit
#print axioms Strips11.M6SelfFree.cx_set
#print axioms Strips11.M6SelfFree.cx_run
#print axioms Strips11.M6SelfFree.mem_acts_cxTask
#print axioms Strips11.M6SelfFree.valid_cxTask
#print axioms Strips11.M6SelfFree.solves_cxTask
#print axioms Strips11.M6SelfFree.cxTask_cxTask
#print axioms Strips11.M6SelfFree.solvable_cxTask_iff
#print axioms Strips11.M6SelfFree.minLen_cxTask
#print axioms Strips11.M6SelfFree.classMax_at_zero
#print axioms Strips11.M6SelfFree.noSelf_one_acts_eq_empty

-- M7Cert.lean
#print axioms Strips11.M7Cert.encv_lt
#print axioms Strips11.M7Cert.rho_init
#print axioms Strips11.M7Cert.rho_goal
#print axioms Strips11.M7Cert.rho_step_0
#print axioms Strips11.M7Cert.rho_step_1
#print axioms Strips11.M7Cert.rho_step_2
#print axioms Strips11.M7Cert.rho_step_3
#print axioms Strips11.M7Cert.rho_step_4
#print axioms Strips11.M7Cert.rho_step_5
#print axioms Strips11.M7Cert.rho_step_6
#print axioms Strips11.M7Cert.rho_step_7
#print axioms Strips11.M7Cert.rho_step_8
#print axioms Strips11.M7Cert.rho_step_9
#print axioms Strips11.M7Cert.rho_step_10
#print axioms Strips11.M7Cert.rho_step_11
#print axioms Strips11.M7Cert.rho_step_12
#print axioms Strips11.M7Cert.rho_step_13
#print axioms Strips11.M7Cert.rho_step_14
#print axioms Strips11.M7Cert.rho_step_15
#print axioms Strips11.M7Cert.rho_step_16
#print axioms Strips11.M7Cert.rho_step_17
#print axioms Strips11.M7Cert.rho_step_18
#print axioms Strips11.M7Cert.rho_step_19
#print axioms Strips11.M7Cert.rho_step_20
#print axioms Strips11.M7Cert.rho_step_21
#print axioms Strips11.M7Cert.rho_step_22
#print axioms Strips11.M7Cert.rho_step_23
#print axioms Strips11.M7Cert.rho_step_24
#print axioms Strips11.M7Cert.rho_step_25
#print axioms Strips11.M7Cert.rho_step_26
#print axioms Strips11.M7Cert.rho_step_27
#print axioms Strips11.M7Cert.rho_step_28
#print axioms Strips11.M7Cert.rho_step_29
#print axioms Strips11.M7Cert.rho_step_30
#print axioms Strips11.M7Cert.rho_step_31
#print axioms Strips11.M7Cert.rho_step_32
#print axioms Strips11.M7Cert.rho_step_33
#print axioms Strips11.M7Cert.mem_actL
#print axioms Strips11.M7Cert.rho_step
#print axioms Strips11.M7Cert.length_lower_aux
#print axioms Strips11.M7Cert.plan_solves
#print axioms Strips11.M7Cert.plan_len
#print axioms Strips11.M7Cert.T_solvable
#print axioms Strips11.M7Cert.T_minLen_le
#print axioms Strips11.M7Cert.T_minLen_ge
#print axioms Strips11.M7Cert.T_minLen
#print axioms Strips11.M7Cert.T_goal_card
#print axioms Strips11.M7Cert.edge_0_1
#print axioms Strips11.M7Cert.edge_0_4
#print axioms Strips11.M7Cert.edge_0_6
#print axioms Strips11.M7Cert.edge_1_0
#print axioms Strips11.M7Cert.edge_1_5
#print axioms Strips11.M7Cert.edge_2_0
#print axioms Strips11.M7Cert.edge_3_1
#print axioms Strips11.M7Cert.edge_4_0
#print axioms Strips11.M7Cert.edge_4_3
#print axioms Strips11.M7Cert.edge_5_6
#print axioms Strips11.M7Cert.edge_6_0
#print axioms Strips11.M7Cert.edge_6_2
#print axioms Strips11.M7Cert.reach_to_root
#print axioms Strips11.M7Cert.reach_from_root
#print axioms Strips11.M7Cert.T_oneClass
#print axioms Strips11.M7Cert.runBound_at

-- M7Chain.lean
#print axioms Strips11.M7Chain.countP_eq_sum_fin
#print axioms Strips11.M7Chain.wcnt_eq_card
#print axioms Strips11.M7Chain.count_le_one_add_len_sub_dedup
#print axioms Strips11.M7Chain.Option.get_eq
#print axioms Strips11.M7Chain.lev_rIter
#print axioms Strips11.M7Chain.termOf_spec
#print axioms Strips11.M7Chain.termOf_isTerm
#print axioms Strips11.M7Chain.ancestor_of_le
#print axioms Strips11.M7Chain.ancestor_comparable
#print axioms Strips11.M7Chain.count_chainVars_le_laps
#print axioms Strips11.M7Chain.eq_of_same_term
#print axioms Strips11.M7Chain.wcnt_le_terms_of_nodup
#print axioms Strips11.M7Chain.wcnt_le_n_of_acyclicD'
#print axioms Strips11.M7Chain.exists_shortest_profile_of_acyclicD'
#print axioms Strips11.M7Chain.dep'_iff_of_noSelf
#print axioms Strips11.M7Chain.count_ofFn_eq_card
#print axioms Strips11.M7Chain.eq_of_same_term_lev
#print axioms Strips11.M7Chain.rIter_self_of_le
#print axioms Strips11.M7Chain.fiber_card_le
#print axioms Strips11.M7Chain.wcnt_le_terms_mul_succ_laps
#print axioms Strips11.M7Chain.wcnt_le_mul_of_laps

-- M7Gate.lean
#print axioms Strips11.M7Gate.lit_eq_of_var_val
#print axioms Strips11.M7Gate.action_eq_of_pre_eff
#print axioms Strips11.M7Gate.gatePair_control
#print axioms Strips11.M7Gate.gatePair_of_gate_flip
#print axioms Strips11.M7Gate.T4.encv_lt
#print axioms Strips11.M7Gate.T4.rho_init
#print axioms Strips11.M7Gate.T4.rho_goal
#print axioms Strips11.M7Gate.T4.rho_step
#print axioms Strips11.M7Gate.T4.length_lower_aux
#print axioms Strips11.M7Gate.T4.plan_len
#print axioms Strips11.M7Gate.T4.plan_valid
#print axioms Strips11.M7Gate.T4.plan_goal
#print axioms Strips11.M7Gate.T4.plan_solves
#print axioms Strips11.M7Gate.T4.T_solvable
#print axioms Strips11.M7Gate.T4.T_minLen_le
#print axioms Strips11.M7Gate.T4.T_minLen_ge
#print axioms Strips11.M7Gate.T4.T_minLen
#print axioms Strips11.M7Gate.T4.noSelf_T4
#print axioms Strips11.M7Gate.T4.singleReader_T4
#print axioms Strips11.M7Gate.T4.gatePair_T4
#print axioms Strips11.M7Gate.T4.not_gateFree_T4
#print axioms Strips11.M7Gate.T4.plan_wcnt_zero
#print axioms Strips11.M7Gate.T4.plan_wcnt_one
#print axioms Strips11.M7Gate.T4.plan_wcnt_two
#print axioms Strips11.M7Gate.T4.plan_wcnt_three
#print axioms Strips11.M7Gate.T4.single_reader_law_fails
#print axioms Strips11.M7Gate.T4.gateFree_hypothesis_necessary
#print axioms Strips11.M7Gate.T4.density_attained
#print axioms Strips11.M7Gate.T4.gate_free_necessary
#print axioms Strips11.M7Gate.T4.plan_v_writes_same_literal
#print axioms Strips11.M7Gate.T4.dep_law_tight
#print axioms Strips11.M7Gate.T7.encv_lt
#print axioms Strips11.M7Gate.T7.rho_init
#print axioms Strips11.M7Gate.T7.rho_goal
#print axioms Strips11.M7Gate.T7.rho_step
#print axioms Strips11.M7Gate.T7.length_lower_aux
#print axioms Strips11.M7Gate.T7.plan_len
#print axioms Strips11.M7Gate.T7.plan_valid
#print axioms Strips11.M7Gate.T7.plan_goal
#print axioms Strips11.M7Gate.T7.plan_solves
#print axioms Strips11.M7Gate.T7.T_solvable
#print axioms Strips11.M7Gate.T7.T_minLen_le
#print axioms Strips11.M7Gate.T7.T_minLen_ge
#print axioms Strips11.M7Gate.T7.T_minLen
#print axioms Strips11.M7Gate.T7.noSelf_T7
#print axioms Strips11.M7Gate.T7.singleReader_T7
#print axioms Strips11.M7Gate.T7.gatePair_T7
#print axioms Strips11.M7Gate.T7.plan_wcnt_zero
#print axioms Strips11.M7Gate.T7.plan_wcnt_one
#print axioms Strips11.M7Gate.T7.no_three_bound

-- M7Mult.lean
#print axioms Strips11.M7Mult.plan_uses_a3_five
#print axioms Strips11.M7Mult.exists_shortest_plan_action_mult_five
#print axioms Strips11.M7Mult.plan_same_guard_literal_five
#print axioms Strips11.M7Mult.plan_mult_and_wcnt

-- M7Order.lean
#print axioms Strips11.M7Order.min_add_one
#print axioms Strips11.M7Order.stair_step
#print axioms Strips11.M7Order.stair_even
#print axioms Strips11.M7Order.stair_odd
#print axioms Strips11.M7Order.stair_arith
#print axioms Strips11.M7Order.stair_closed
#print axioms Strips11.M7Order.stair_shift
#print axioms Strips11.M7Order.sum_F
#print axioms Strips11.M7Order.sum_G
#print axioms Strips11.M7Order.arith_even
#print axioms Strips11.M7Order.arith_odd
#print axioms Strips11.M7Order.arith_key
#print axioms Strips11.M7Order.count_total
#print axioms Strips11.M7Order.chain_arith
#print axioms Strips11.M7Order.chain_below_tri
#print axioms Strips11.M7Order.chain_succ_le_tri
#print axioms Strips11.M7Order.one_write_guard
#print axioms Strips11.M7Order.one_write_guard_even
#print axioms Strips11.M7Order.tri_le_minLen_of_counts
#print axioms Strips11.M7Order.minLen_eq_tri_of_counts

-- M7SumLaps.lean
#print axioms Strips11.M7SumLaps.fiber_card_le_count
#print axioms Strips11.M7SumLaps.wcnt_le_sum_counts
#print axioms Strips11.M7SumLaps.polyPlans_of_sum_counts
#print axioms Strips11.M7SumLaps.termOf_eq_of_common_chain
#print axioms Strips11.M7SumLaps.sum_counts_le_wcnt
#print axioms Strips11.M7SumLaps.wcnt_eq_sum_counts
#print axioms Strips11.M7SumLaps.wcnt_le_terms_add_sum_laps''
#print axioms Strips11.M7SumLaps.sum_lev_le_length
#print axioms Strips11.M7SumLaps.wcnt_le_sum_lev
#print axioms Strips11.M7SumLaps.count_le_succ_laps
#print axioms Strips11.M7SumLaps.sum_counts_le_card_add_sum_laps
#print axioms Strips11.M7SumLaps.card_le_of_justified
#print axioms Strips11.M7SumLaps.polyPlans_of_sum_laps'

-- M8Active.lean
#print axioms Strips11.M8Active.wrSet_nil
#print axioms Strips11.M8Active.wrSet_cons
#print axioms Strips11.M8Active.eff_mem_wrSet
#print axioms Strips11.M8Active.mem_wrSet_of_wcnt_pos
#print axioms Strips11.M8Active.exists_take_of_mem_projKeys
#print axioms Strips11.M8Active.key_congr_of_restrict
#print axioms Strips11.M8Active.run_take_eq_of_not_mem
#print axioms Strips11.M8Active.restrict_injOn
#print axioms Strips11.M8Active.card_projKeys_le_two_pow
#print axioms Strips11.M8Active.wcnt_le_two_pow_active
#print axioms Strips11.M8Active.wcnt_le_two_pow_active_of_shortest
#print axioms Strips11.M8Active.length_le_two_pow_active
#print axioms Strips11.M8Active.two_pow_active_of_big
#print axioms Strips11.M8Active.all_written_of_big
#print axioms Strips11.M8Active.six_all_written
#print axioms Strips11.M8Active.wcnt_append'
#print axioms Strips11.M8Active.run_take_append
#print axioms Strips11.M8Active.prefInj_append_right
#print axioms Strips11.M8Active.wrSet_subset
#print axioms Strips11.M8Active.segment_wcnt_le

-- M8Cert.lean
#print axioms Strips11.M8Cert.encv_lt
#print axioms Strips11.M8Cert.rho_init
#print axioms Strips11.M8Cert.rho_goal
#print axioms Strips11.M8Cert.rho_step_0
#print axioms Strips11.M8Cert.rho_step_1
#print axioms Strips11.M8Cert.rho_step_2
#print axioms Strips11.M8Cert.rho_step_3
#print axioms Strips11.M8Cert.rho_step_4
#print axioms Strips11.M8Cert.rho_step_5
#print axioms Strips11.M8Cert.rho_step_6
#print axioms Strips11.M8Cert.rho_step_7
#print axioms Strips11.M8Cert.rho_step_8
#print axioms Strips11.M8Cert.rho_step_9
#print axioms Strips11.M8Cert.rho_step_10
#print axioms Strips11.M8Cert.rho_step_11
#print axioms Strips11.M8Cert.rho_step_12
#print axioms Strips11.M8Cert.rho_step_13
#print axioms Strips11.M8Cert.rho_step_14
#print axioms Strips11.M8Cert.rho_step_15
#print axioms Strips11.M8Cert.rho_step_16
#print axioms Strips11.M8Cert.rho_step_17
#print axioms Strips11.M8Cert.rho_step_18
#print axioms Strips11.M8Cert.rho_step_19
#print axioms Strips11.M8Cert.rho_step_20
#print axioms Strips11.M8Cert.rho_step_21
#print axioms Strips11.M8Cert.rho_step_22
#print axioms Strips11.M8Cert.rho_step_23
#print axioms Strips11.M8Cert.rho_step_24
#print axioms Strips11.M8Cert.rho_step_25
#print axioms Strips11.M8Cert.rho_step_26
#print axioms Strips11.M8Cert.rho_step_27
#print axioms Strips11.M8Cert.rho_step_28
#print axioms Strips11.M8Cert.rho_step_29
#print axioms Strips11.M8Cert.rho_step_30
#print axioms Strips11.M8Cert.mem_actL
#print axioms Strips11.M8Cert.rho_step
#print axioms Strips11.M8Cert.length_lower_aux
#print axioms Strips11.M8Cert.plan_solves
#print axioms Strips11.M8Cert.plan_len
#print axioms Strips11.M8Cert.T_solvable
#print axioms Strips11.M8Cert.T_minLen_le
#print axioms Strips11.M8Cert.T_minLen_ge
#print axioms Strips11.M8Cert.T_minLen
#print axioms Strips11.M8Cert.T_goal_card
#print axioms Strips11.M8Cert.edge_0_4
#print axioms Strips11.M8Cert.edge_0_7
#print axioms Strips11.M8Cert.edge_1_2
#print axioms Strips11.M8Cert.edge_2_3
#print axioms Strips11.M8Cert.edge_3_7
#print axioms Strips11.M8Cert.edge_4_0
#print axioms Strips11.M8Cert.edge_4_3
#print axioms Strips11.M8Cert.edge_4_6
#print axioms Strips11.M8Cert.edge_5_1
#print axioms Strips11.M8Cert.edge_6_5
#print axioms Strips11.M8Cert.edge_7_0
#print axioms Strips11.M8Cert.reach_to_root
#print axioms Strips11.M8Cert.reach_from_root
#print axioms Strips11.M8Cert.T_oneClass
#print axioms Strips11.M8Cert.runBound_at

-- M8Collision.lean
#print axioms Strips11.M8Collision.pre_eq_of_same_reader
#print axioms Strips11.M8Collision.gate_pair_of_same_reader
#print axioms Strips11.M8Collision.mem_of_valid
#print axioms Strips11.M8Collision.same_reader_needs_reader_write
#print axioms Strips11.M8Collision.noIdle_of_shortest
#print axioms Strips11.M8Collision.wcnt_append_singleton
#print axioms Strips11.M8Collision.dangle_append
#print axioms Strips11.M8Collision.wcnt_le_single_reader_aux
#print axioms Strips11.M8Collision.wcnt_le_single_reader
#print axioms Strips11.M8Collision.wcnt_le_one_of_cold_single_reader
#print axioms Strips11.M8Collision.Eng9.noSelf
#print axioms Strips11.M8Collision.Eng9.plan_shortest
#print axioms Strips11.M8Collision.Eng9.plan_solves
#print axioms Strips11.M8Collision.Eng9.wcnt_four
#print axioms Strips11.M8Collision.Eng9.srcSet_four_card
#print axioms Strips11.M8Collision.Eng9.writers_four_card
#print axioms Strips11.M8Collision.Eng9.gateFree_at_four
#print axioms Strips11.M8Collision.Eng9.readers_noAdjDup
#print axioms Strips11.M8Collision.Eng9.reader_block_bound_false
#print axioms Strips11.M8Collision.Eng9.per_reader_false
#print axioms Strips11.M8Collision.Eng9.per_action_false
#print axioms Strips11.M8Collision.Eng9.exists_per_reader_violation
#print axioms Strips11.M8Collision.Eng10.noSelf
#print axioms Strips11.M8Collision.Eng10.plan_shortest
#print axioms Strips11.M8Collision.Eng10.plan_solves
#print axioms Strips11.M8Collision.Eng10.wcnt_four
#print axioms Strips11.M8Collision.Eng10.srcSet_four_card
#print axioms Strips11.M8Collision.Eng10.writers_four_card
#print axioms Strips11.M8Collision.Eng10.gateFree_at_four
#print axioms Strips11.M8Collision.Eng10.readers_noAdjDup
#print axioms Strips11.M8Collision.Eng10.reader_block_bound_false
#print axioms Strips11.M8Collision.Eng10.per_reader_false
#print axioms Strips11.M8Collision.Eng10.per_action_false
#print axioms Strips11.M8Collision.Eng10.exists_per_reader_violation
#print axioms Strips11.M8Collision.Eng11.noSelf
#print axioms Strips11.M8Collision.Eng11.plan_shortest
#print axioms Strips11.M8Collision.Eng11.plan_solves
#print axioms Strips11.M8Collision.Eng11.wcnt_four
#print axioms Strips11.M8Collision.Eng11.srcSet_four_card
#print axioms Strips11.M8Collision.Eng11.writers_four_card
#print axioms Strips11.M8Collision.Eng11.gateFree_at_four
#print axioms Strips11.M8Collision.Eng11.readers_noAdjDup
#print axioms Strips11.M8Collision.Eng11.reader_block_bound_false
#print axioms Strips11.M8Collision.Eng11.per_reader_false
#print axioms Strips11.M8Collision.Eng11.per_action_false
#print axioms Strips11.M8Collision.Eng11.exists_per_reader_violation

-- M8Concentration.lean
#print axioms Strips11.M8Conc.jump_blocked
#print axioms Strips11.M8Conc.jump_falsifies
#print axioms Strips11.M8Conc.departure_enabled
#print axioms Strips11.M8Conc.jump_not_sat
#print axioms Strips11.M8Conc.departure_jump_foreign
#print axioms Strips11.M8Conc.exists_foreign_preLit
#print axioms Strips11.M8Conc.departure_jump_differ
#print axioms Strips11.M8Conc.jumps_agree_on_guard
#print axioms Strips11.M8Conc.no_jump_of_self_guard
#print axioms Strips11.M8Conc.single_crossing_impossible

-- M8Gate.lean
#print axioms Strips11.M8Gate.setN_same
#print axioms Strips11.M8Gate.setN_of_ne
#print axioms Strips11.M8Gate.gidx_true
#print axioms Strips11.M8Gate.gidx_false
#print axioms Strips11.M8Gate.St.emit_hub
#print axioms Strips11.M8Gate.St.emit_tr
#print axioms Strips11.M8Gate.St.emit_prod
#print axioms Strips11.M8Gate.St.emit_evs
#print axioms Strips11.M8Gate.St.emit_evp
#print axioms Strips11.M8Gate.St.emit_evg
#print axioms Strips11.M8Gate.St.emit_hs
#print axioms Strips11.M8Gate.St.shift_hub
#print axioms Strips11.M8Gate.St.shift_tr
#print axioms Strips11.M8Gate.St.shift_prod
#print axioms Strips11.M8Gate.St.shift_evs
#print axioms Strips11.M8Gate.St.shift_evp
#print axioms Strips11.M8Gate.St.shift_evg
#print axioms Strips11.M8Gate.St.shift_hs
#print axioms Strips11.M8Gate.St.hmove_hub
#print axioms Strips11.M8Gate.St.hmove_tr
#print axioms Strips11.M8Gate.St.hmove_prod
#print axioms Strips11.M8Gate.St.hmove_evs
#print axioms Strips11.M8Gate.St.hmove_evp
#print axioms Strips11.M8Gate.St.hmove_evg
#print axioms Strips11.M8Gate.St.hmove_hs
#print axioms Strips11.M8Gate.St.cnt_emit
#print axioms Strips11.M8Gate.St.cnt_shift
#print axioms Strips11.M8Gate.St.cnt_hmove
#print axioms Strips11.M8Gate.St.pos_emit
#print axioms Strips11.M8Gate.St.pos_shift
#print axioms Strips11.M8Gate.St.pos_hmove
#print axioms Strips11.M8Gate.St.fstep_hub
#print axioms Strips11.M8Gate.St.fstep_inl
#print axioms Strips11.M8Gate.St.fstep_emit
#print axioms Strips11.M8Gate.St.fstep_shift
#print axioms Strips11.M8Gate.St.fstep_hub_none
#print axioms Strips11.M8Gate.St.fstep_sem
#print axioms Strips11.M8Gate.St.frun_sem
#print axioms Strips11.M8Gate.St.hub_frun
#print axioms Strips11.M8Gate.St.hs_frun
#print axioms Strips11.M8Gate.St.inv_init
#print axioms Strips11.M8Gate.St.getD_concat
#print axioms Strips11.M8Gate.St.evAt_emit_self
#print axioms Strips11.M8Gate.St.evAt_emit_other
#print axioms Strips11.M8Gate.St.prod_emit_zero
#print axioms Strips11.M8Gate.St.prod_emit_succ
#print axioms Strips11.M8Gate.St.hs_last_append
#print axioms Strips11.M8Gate.St.getD_append_mono
#print axioms Strips11.M8Gate.St.emit_evp_le
#print axioms Strips11.M8Gate.St.emit_evp_gt
#print axioms Strips11.M8Gate.St.emit_evg_eq
#print axioms Strips11.M8Gate.St.emit_evg_ne
#print axioms Strips11.M8Gate.St.hmove_evp_le
#print axioms Strips11.M8Gate.St.hmove_evp_gt
#print axioms Strips11.M8Gate.St.inv_emit
#print axioms Strips11.M8Gate.St.setN_anti
#print axioms Strips11.M8Gate.St.inv_shift
#print axioms Strips11.M8Gate.St.inv_hmove
#print axioms Strips11.M8Gate.St.valid_mem
#print axioms Strips11.M8Gate.St.inv_step
#print axioms Strips11.M8Gate.St.inv_frun
#print axioms Strips11.M8Gate.St.hOk_of_valid
#print axioms Strips11.M8Gate.St.hmem_hubWord
#print axioms Strips11.M8Gate.St.phGo_snd_le
#print axioms Strips11.M8Gate.St.mod2_succ_eq
#print axioms Strips11.M8Gate.St.mod2_succ_eq'
#print axioms Strips11.M8Gate.St.patB_gate
#print axioms Strips11.M8Gate.St.patB_last
#print axioms Strips11.M8Gate.St.patB_ne
#print axioms Strips11.M8Gate.St.patB_parity
#print axioms Strips11.M8Gate.St.prod_mono
#print axioms Strips11.M8Gate.St.slot_eq
#print axioms Strips11.M8Gate.St.sched_eq
#print axioms Strips11.M8Gate.St.evp_le_of_le
#print axioms Strips11.M8Gate.wcntE_cons
#print axioms Strips11.M8Gate.hcost_hubWord
#print axioms Strips11.M8Gate.hseq_cons_tail
#print axioms Strips11.M8Gate.eng_phGo_clears
#print axioms Strips11.M8Gate.eng_writes_ge
#print axioms Strips11.M8Gate.costA_eq_wcntE
#print axioms Strips11.M8Gate.eng_writes_eq_plan
#print axioms Strips11.M8Gate.eng_writes_ge_plan
#print axioms Strips11.M8Gate.wcntE_plan_one
#print axioms Strips11.M8Gate.wcntE_plan_two
#print axioms Strips11.M8Gate.wcntE_plan_three
#print axioms Strips11.M8Gate.wcntE_plan_four

-- M8RelocRefute.lean
#print axioms Strips11.M8.path6_datum
#print axioms Strips11.M8.not_relocConj
#print axioms Strips11.M8.not_relocQuadConj
#print axioms Strips11.M8.not_relocOneHole
#print axioms Strips11.M8.not_relocOneHoleSharp
#print axioms Strips11.M8.not_relocPartialConj
#print axioms Strips11.M8.relocOneHoleC_const_ge
#print axioms Strips11.M8.not_relocOneHoleC_one
#print axioms Strips11.M8.holeBound_const_ge_13_12
#print axioms Strips11.M8.relocBoundSharp_survives_path6
#print axioms Strips11.M8.not_reloc_quad_add
#print axioms Strips11.M8.not_reloc_goal_add
#print axioms Strips11.M8.relocBoundSharp_gap_path6
#print axioms Strips11.M8.oneHole_hypothesis_unsatisfiable
#print axioms Strips11.M8.relocConj_hypothesis_unsatisfiable
#print axioms Strips11.M8.oneHoleSharp_hypothesis_unsatisfiable
#print axioms Strips11.M8.window_is_empty
#print axioms Strips11.M8.relocGoalSharp_allows_path6

-- M9Cert.lean
#print axioms Strips11.M9Cert.encv_lt
#print axioms Strips11.M9Cert.rho_init
#print axioms Strips11.M9Cert.rho_goal
#print axioms Strips11.M9Cert.rho_step_0
#print axioms Strips11.M9Cert.rho_step_1
#print axioms Strips11.M9Cert.rho_step_2
#print axioms Strips11.M9Cert.rho_step_3
#print axioms Strips11.M9Cert.rho_step_4
#print axioms Strips11.M9Cert.rho_step_5
#print axioms Strips11.M9Cert.rho_step_6
#print axioms Strips11.M9Cert.rho_step_7
#print axioms Strips11.M9Cert.rho_step_8
#print axioms Strips11.M9Cert.rho_step_9
#print axioms Strips11.M9Cert.rho_step_10
#print axioms Strips11.M9Cert.rho_step_11
#print axioms Strips11.M9Cert.rho_step_12
#print axioms Strips11.M9Cert.rho_step_13
#print axioms Strips11.M9Cert.rho_step_14
#print axioms Strips11.M9Cert.rho_step_15
#print axioms Strips11.M9Cert.rho_step_16
#print axioms Strips11.M9Cert.rho_step_17
#print axioms Strips11.M9Cert.rho_step_18
#print axioms Strips11.M9Cert.rho_step_19
#print axioms Strips11.M9Cert.rho_step_20
#print axioms Strips11.M9Cert.rho_step_21
#print axioms Strips11.M9Cert.rho_step_22
#print axioms Strips11.M9Cert.rho_step_23
#print axioms Strips11.M9Cert.rho_step_24
#print axioms Strips11.M9Cert.rho_step_25
#print axioms Strips11.M9Cert.rho_step_26
#print axioms Strips11.M9Cert.rho_step_27
#print axioms Strips11.M9Cert.rho_step_28
#print axioms Strips11.M9Cert.rho_step_29
#print axioms Strips11.M9Cert.mem_actL
#print axioms Strips11.M9Cert.rho_step
#print axioms Strips11.M9Cert.length_lower_aux
#print axioms Strips11.M9Cert.plan_solves
#print axioms Strips11.M9Cert.plan_len
#print axioms Strips11.M9Cert.T_solvable
#print axioms Strips11.M9Cert.T_minLen_le
#print axioms Strips11.M9Cert.T_minLen_ge
#print axioms Strips11.M9Cert.T_minLen
#print axioms Strips11.M9Cert.T_goal_card
#print axioms Strips11.M9Cert.edge_0_4
#print axioms Strips11.M9Cert.edge_0_8
#print axioms Strips11.M9Cert.edge_1_7
#print axioms Strips11.M9Cert.edge_2_3
#print axioms Strips11.M9Cert.edge_2_8
#print axioms Strips11.M9Cert.edge_3_2
#print axioms Strips11.M9Cert.edge_4_1
#print axioms Strips11.M9Cert.edge_4_7
#print axioms Strips11.M9Cert.edge_5_6
#print axioms Strips11.M9Cert.edge_6_3
#print axioms Strips11.M9Cert.edge_7_5
#print axioms Strips11.M9Cert.edge_8_0
#print axioms Strips11.M9Cert.edge_8_2
#print axioms Strips11.M9Cert.reach_to_root
#print axioms Strips11.M9Cert.reach_from_root
#print axioms Strips11.M9Cert.T_oneClass
#print axioms Strips11.M9Cert.runBound_at

-- M9Laps.lean
#print axioms Strips11.M9Laps.nxt_eq_of
#print axioms Strips11.M9Laps.lt_nxt_of
#print axioms Strips11.M9Laps.justR_eq_of
#print axioms Strips11.M9Laps.Champion.jr0
#print axioms Strips11.M9Laps.Champion.jr1
#print axioms Strips11.M9Laps.Champion.jr2
#print axioms Strips11.M9Laps.Champion.jr3
#print axioms Strips11.M9Laps.Champion.jr4
#print axioms Strips11.M9Laps.Champion.jr5
#print axioms Strips11.M9Laps.Champion.jr6
#print axioms Strips11.M9Laps.Champion.jr7
#print axioms Strips11.M9Laps.Champion.jr8
#print axioms Strips11.M9Laps.Champion.jr9
#print axioms Strips11.M9Laps.Champion.jr10
#print axioms Strips11.M9Laps.Champion.jr11
#print axioms Strips11.M9Laps.Champion.jr12
#print axioms Strips11.M9Laps.Champion.jr13
#print axioms Strips11.M9Laps.Champion.jr14
#print axioms Strips11.M9Laps.Champion.jr15
#print axioms Strips11.M9Laps.Champion.jr16
#print axioms Strips11.M9Laps.Champion.jr17
#print axioms Strips11.M9Laps.Champion.jr18
#print axioms Strips11.M9Laps.Champion.jr19
#print axioms Strips11.M9Laps.Champion.jr20
#print axioms Strips11.M9Laps.Champion.jr21
#print axioms Strips11.M9Laps.Champion.jr22
#print axioms Strips11.M9Laps.Champion.jr23
#print axioms Strips11.M9Laps.Champion.jr24
#print axioms Strips11.M9Laps.Champion.jr25
#print axioms Strips11.M9Laps.Champion.lev_chain
#print axioms Strips11.M9Laps.Champion.lev_p0
#print axioms Strips11.M9Laps.Champion.champion_NoSelf
#print axioms Strips11.M9Laps.Champion.champion_plan_shortest
#print axioms Strips11.M9Laps.Champion.champion_laps
#print axioms Strips11.M9Laps.Champion.champion_not_constant_three
#print axioms Strips11.M9Laps.Champion.champion_summary
#print axioms Strips11.M9Laps.polyPlans_of_laps_linear
#print axioms Strips11.M9Laps.polyPlans_of_laps_linear'
#print axioms Strips11.M9Laps.laps_le_lev
#print axioms Strips11.M9Laps.lev_le_n_add_laps'
#print axioms Strips11.M9Laps.polyPlans_of_lev_linear
#print axioms Strips11.M9Laps.champion_laps_linear_scale
#print axioms Strips11.M9Laps.depthBound_four_suffices
#print axioms Strips11.M9Laps.depthBound_four_iff

-- Main.lean
#print axioms Strips11.Witness.trichotomy
#print axioms Strips11.Witness.not_polyPlans_of_not_inNP

-- Marginal.lean
#print axioms Strips11.Increment.GRpoly_of_GRpolyU
#print axioms Strips11.Increment.GRpoly_of_GRne
#print axioms Strips11.Increment.GRpolyU_of_GRU
#print axioms Strips11.Increment.minLen_le_of_GRpoly
#print axioms Strips11.Increment.goal_card_le_of_solvable
#print axioms Strips11.Increment.polyPlans_of_GRpoly
#print axioms Strips11.Increment.polyPlans_of_exists_GRpoly
#print axioms Strips11.Increment.inNP_of_GRpoly
#print axioms Strips11.Increment.GRpoly_of_polyPlans
#print axioms Strips11.Increment.polyPlans_iff_exists_GRpoly
#print axioms Strips11.Increment.not_polyPlans_iff
#print axioms Strips11.Increment.polyPlans_of_GRpolyU
#print axioms Strips11.Increment.polyPlans_iff_exists_GRpolyU
#print axioms Strips11.Increment.HoleBoundPoly_of_holeBound
#print axioms Strips11.Increment.HoleBoundPoly_of_GRpoly
#print axioms Strips11.Increment.minLen_le_succ_of_HoleBoundPoly
#print axioms Strips11.Increment.polyPlans_of_HoleBoundPoly
#print axioms Strips11.Increment.polyPlans_iff_exists_HoleBoundPoly
#print axioms Strips11.Increment.restrict_eq_goalSet
#print axioms Strips11.Increment.sat_twin_iff
#print axioms Strips11.Increment.minLen_restrict_eq_min_flip
#print axioms Strips11.Increment.increment_eq_flip
#print axioms Strips11.Increment.IsPoly.mul_id
#print axioms Strips11.Increment.exists_reloc_of_solvable
#print axioms Strips11.Increment.minReloc_spec
#print axioms Strips11.Increment.minReloc_le
#print axioms Strips11.Increment.minReloc_eq_zero_of_not_solvable
#print axioms Strips11.Increment.minReloc_restrict_le
#print axioms Strips11.Increment.minReloc_le_of_RelocMarg
#print axioms Strips11.Increment.polyReloc_of_RelocMarg
#print axioms Strips11.Increment.RelocMarg_of_polyReloc
#print axioms Strips11.Increment.polyReloc_iff_exists_RelocMarg
#print axioms Strips11.Increment.polyPlans_iff_exists_RelocMarg
#print axioms Strips11.Increment.inNP_of_RelocMarg

-- Mono.lean
#print axioms Strips11.M10Mono.mono_step
#print axioms Strips11.M10Mono.mono_run
#print axioms Strips11.M10Mono.minLen_eq_zero_of_mono
#print axioms Strips11.M10Mono.two_colours_of

-- N5Profile.lean
#print axioms Strips11.N5Profile.wcnt_plan
#print axioms Strips11.N5Profile.write_vector
#print axioms Strips11.N5Profile.two_n_sub_one_attained_at_five
#print axioms Strips11.N5Profile.n5_gap_one

-- N6Attains.lean
#print axioms Strips11.N6Attains.planL_solves
#print axioms Strips11.N6Attains.planL_length
#print axioms Strips11.N6Attains.psi_init
#print axioms Strips11.N6Attains.psi_goal
#print axioms Strips11.N6Attains.psi_step
#print axioms Strips11.N6Attains.minLen_ge
#print axioms Strips11.N6Attains.minLen_le
#print axioms Strips11.N6Attains.minLen_eq
#print axioms Strips11.N6Attains.wcnt_plan
#print axioms Strips11.N6Attains.two_n_attained_at_six
#print axioms Strips11.N6Attains.write_vector

-- Negative.lean
#print axioms Strips11.tokenCount_eq_sum
#print axioms Strips11.tokenCount_update
#print axioms Strips11.tokenCount_set_of_free
#print axioms Strips11.tokenCount_set_of_some
#print axioms Strips11.tokenCount_clear_of_some
#print axioms Strips11.tokenCount_clear_of_free
#print axioms Strips11.tokenCount_move
#print axioms Strips11.tokenCount_split
#print axioms Strips11.tokenCount_tgStep_le
#print axioms Strips11.tokenCount_le_of_tgRun
#print axioms Strips11.tokenCount_goalCfg
#print axioms Strips11.tokenCount_eq_goal_card_of_isGoal
#print axioms Strips11.tokenCount_le_goal_card
#print axioms Strips11.vacate_cfg
#print axioms Strips11.vacate_step
#print axioms Strips11.occupied_set_nonincreasing
#print axioms Strips11.occupied_set_nonincreasing_count_preserved
#print axioms Strips11.run_append_singleton'
#print axioms Strips11.valid_append_singleton'
#print axioms Strips11.sat_set_of_ne
#print axioms Strips11.valid_restrictTask_iff
#print axioms Strips11.minLen_le_succ_of_usable_producer
#print axioms Strips11.minLen_le_add_of_usable_producer
#print axioms Strips11.Witness.mem_succs
#print axioms Strips11.Witness.exists_append_singleton_of_length_eq
#print axioms Strips11.Witness.reach_spec
#print axioms Strips11.Witness.goalBool_spec
#print axioms Strips11.Witness.solvesWithin_spec
#print axioms Strips11.Witness.solvesWithin_mono
#print axioms Strips11.Witness.minLen_le_iff_exists
#print axioms Strips11.Witness.minLen_eq_of_solvesWithin
#print axioms Strips11.Witness.minLen_eq_zero_of_solvesWithin
#print axioms Strips11.minLen_grTask
#print axioms Strips11.minLen_grTask_del0
#print axioms Strips11.minLen_grTask_del1
#print axioms Strips11.grTask_solvable
#print axioms Strips11.not_GR_one
#print axioms Strips11.minLen_eng6Task
#print axioms Strips11.minLen_eng6Task_del0
#print axioms Strips11.minLen_eng6Task_del2
#print axioms Strips11.minLen_eng6Task_del5
#print axioms Strips11.eng6Task_solvable
#print axioms Strips11.not_GR_two
#print axioms Strips11.lit_eq_of_var_eq_of_val_eq
#print axioms Strips11.bool_eq_of_ne_of_ne
#print axioms Strips11.exists_increment_le_one_of_total
#print axioms Strips11.exists_increment_le_n_of_total
#print axioms Strips11.SplitsTo.exists
#print axioms Strips11.SplitsTo.tokenCount_eq_add
#print axioms Strips11.exists_splits_eq_goal_card_sub
#print axioms Strips11.exists_splits_le_goal_card
#print axioms Strips11.Witness.splitCount_spec
#print axioms Strips11.Witness.tokenCount_eq_add_splitCount
#print axioms Strips11.Witness.splitCount_eq_goal_card_sub
#print axioms Strips11.Witness.splitCount_le_goal_card
#print axioms Strips11.grGoal_nonempty
#print axioms Strips11.eng6Goal_nonempty
#print axioms Strips11.not_GRne_one
#print axioms Strips11.not_GRne_two

-- NetConfFree.lean
#print axioms Strips11.Net.killers_subset_postset
#print axioms Strips11.Net.cf_elim
#print axioms Strips11.Net.writes_lit_le_one
#print axioms Strips11.Net.reads_write_of_both
#print axioms Strips11.Net.step_erase_pair
#print axioms Strips11.Net.run_erase_pair
#print axioms Strips11.Net.writes_var_le_one
#print axioms Strips11.Net.minLen_le_of_confFree
#print axioms Strips11.Net.confFree_of_flip

-- NoFlip.lean
#print axioms Strips11.Witness.extLit_var
#print axioms Strips11.Witness.extLit_val
#print axioms Strips11.Witness.extLit_inj
#print axioms Strips11.Witness.extState_orig
#print axioms Strips11.Witness.extState_ext
#print axioms Strips11.Witness.extAction_pre_triv
#print axioms Strips11.Witness.extAction_eff_triv
#print axioms Strips11.Witness.extAction_pre_flip
#print axioms Strips11.Witness.extAction_eff_flip
#print axioms Strips11.Witness.extAction_pre_copy
#print axioms Strips11.Witness.extAction_eff_copy
#print axioms Strips11.Witness.extAction_not_self
#print axioms Strips11.Witness.extState_set
#print axioms Strips11.Witness.step_ext_of_sat
#print axioms Strips11.Witness.step_ext_noop
#print axioms Strips11.Witness.ext_sat_pre_triv
#print axioms Strips11.Witness.ext_sat_pre_copy
#print axioms Strips11.Witness.ext_sat_pre_of_sat
#print axioms Strips11.Witness.extTask_noFlip
#print axioms Strips11.Witness.valid_ext
#print axioms Strips11.Witness.run_ext
#print axioms Strips11.Witness.valid_mem_acts
#print axioms Strips11.Witness.solves_ext
#print axioms Strips11.Witness.exists_plan_of_ext_valid
#print axioms Strips11.Witness.solvable_iff_ext
#print axioms Strips11.Witness.minLen_ext
#print axioms Strips11.Witness.relocCount_eq_length_of_noFlip
#print axioms Strips11.Witness.minLen_le_of_noFlipReloc
#print axioms Strips11.Witness.minLen_le_of_noFlip
#print axioms Strips11.Witness.polyPlans_of_noFlip

-- NoFreeLap.lean
#print axioms Strips11.M5NoFreeLap.pi2_len
#print axioms Strips11.M5NoFreeLap.i0_val
#print axioms Strips11.M5NoFreeLap.i1_val
#print axioms Strips11.M5NoFreeLap.i2_val
#print axioms Strips11.M5NoFreeLap.valid2
#print axioms Strips11.M5NoFreeLap.goal2
#print axioms Strips11.M5NoFreeLap.solves2
#print axioms Strips11.M5NoFreeLap.bd_zero
#print axioms Strips11.M5NoFreeLap.bd_one
#print axioms Strips11.M5NoFreeLap.bd_two
#print axioms Strips11.M5NoFreeLap.bd_three
#print axioms Strips11.M5NoFreeLap.solvable2
#print axioms Strips11.M5NoFreeLap.minLen2
#print axioms Strips11.M5NoFreeLap.len2
#print axioms Strips11.M5NoFreeLap.noop2
#print axioms Strips11.M5NoFreeLap.nxt2_zero
#print axioms Strips11.M5NoFreeLap.nxt2_one
#print axioms Strips11.M5NoFreeLap.nxt2_two
#print axioms Strips11.M5NoFreeLap.justR_eq_some_of
#print axioms Strips11.M5NoFreeLap.justR_eq_none_of
#print axioms Strips11.M5NoFreeLap.justR2_zero
#print axioms Strips11.M5NoFreeLap.justR2_one_some
#print axioms Strips11.M5NoFreeLap.justR2_one_ne
#print axioms Strips11.M5NoFreeLap.rIter2_two
#print axioms Strips11.M5NoFreeLap.rIter2_two_ne
#print axioms Strips11.M5NoFreeLap.lev2_zero_ge
#print axioms Strips11.M5NoFreeLap.depth2_ge
#print axioms Strips11.M5NoFreeLap.justR2_two
#print axioms Strips11.M5NoFreeLap.lev2_one
#print axioms Strips11.M5NoFreeLap.lev2_two
#print axioms Strips11.M5NoFreeLap.lev2_zero
#print axioms Strips11.M5NoFreeLap.depth2
#print axioms Strips11.M5NoFreeLap.hjust2
#print axioms Strips11.M5NoFreeLap.laps2_zero_ge
#print axioms Strips11.M5NoFreeLap.no_free_lap_inequality_false
#print axioms Strips11.M5NoFreeLap.two_mul_depth_inequality_false

-- Normalize.lean
#print axioms Strips11.Witness.xor_xor_self
#print axioms Strips11.Witness.xor_right_inj
#print axioms Strips11.Witness.xor_self
#print axioms Strips11.Witness.compLit_compLit
#print axioms Strips11.Witness.compLit_inj
#print axioms Strips11.Witness.compState_compState
#print axioms Strips11.Witness.compState_sat
#print axioms Strips11.Witness.compState_sat_compAct_pre
#print axioms Strips11.Witness.compState_step
#print axioms Strips11.Witness.compState_run
#print axioms Strips11.Witness.compAct_inj
#print axioms Strips11.Witness.compTask_compTask
#print axioms Strips11.Witness.compTask_valid
#print axioms Strips11.Witness.compTask_solves
#print axioms Strips11.Witness.compTask_goal_card
#print axioms Strips11.Witness.compTask_solvable
#print axioms Strips11.Witness.compTask_minLen
#print axioms Strips11.Witness.compTask_self_init
#print axioms Strips11.Witness.exists_allFalse_minLen_eq
#print axioms Strips11.Witness.valid_congr_acts
#print axioms Strips11.Witness.polyPlans_of_zeroTotalBound
#print axioms Strips11.Witness.zeroTotalBound_of_polyPlans
#print axioms Strips11.Witness.polyPlans_iff_zeroTotalBound
#print axioms Strips11.Witness.card_fullGoal
#print axioms Strips11.Witness.polyPlans_of_reachBound
#print axioms Strips11.Witness.reachBound_of_polyPlans
#print axioms Strips11.Witness.polyPlans_iff_reachBound

-- Occ.lean
#print axioms Strips11.Witness.card_lit
#print axioms Strips11.Witness.card_action
#print axioms Strips11.Witness.occ_cons
#print axioms Strips11.Witness.occ_nil
#print axioms Strips11.Witness.occ_le_length
#print axioms Strips11.Witness.occ_le_occMax
#print axioms Strips11.Witness.occMax_le_length
#print axioms Strips11.Witness.sum_occ_eq_length
#print axioms Strips11.Witness.length_le_card_mul_occMax
#print axioms Strips11.Witness.length_le_four_mul
#print axioms Strips11.Witness.minLen_le_four_mul
#print axioms Strips11.Witness.isPoly_quad_mul
#print axioms Strips11.Witness.isPoly_quad_lin
#print axioms Strips11.Witness.isPoly_quad_cubic
#print axioms Strips11.Witness.polyPlans_of_polyOcc
#print axioms Strips11.Witness.polyOcc_of_polyPlans
#print axioms Strips11.Witness.polyPlans_iff_polyOcc
#print axioms Strips11.Witness.inNP_of_polyOcc
#print axioms Strips11.Witness.polyPlans_of_occBound
#print axioms Strips11.Witness.inNP_of_occBound
#print axioms Strips11.Witness.polyPlans_of_repeatCeiling
#print axioms Strips11.Witness.inNP_of_repeatCeiling
#print axioms Strips11.Witness.litCount_cons
#print axioms Strips11.Witness.occ_append
#print axioms Strips11.Witness.litCount_append
#print axioms Strips11.Witness.occ_single
#print axioms Strips11.Witness.litCount_single
#print axioms Strips11.Witness.run_append
#print axioms Strips11.Witness.run_single
#print axioms Strips11.Witness.stepwise_get
#print axioms Strips11.Witness.occ_le_one_add_litCount
#print axioms Strips11.Witness.valid_get
#print axioms Strips11.Witness.valid_of_noop
#print axioms Strips11.Witness.run_of_noop
#print axioms Strips11.Witness.effective_of_minLen
#print axioms Strips11.Witness.stepwise_of_valid
#print axioms Strips11.Witness.stepwise_of_minLen
#print axioms Strips11.Witness.occ_le_one_add_litCount_of_minLen

-- OneClassTwoGoal.lean
#print axioms Strips11.M7OC.up_mem_upChain
#print axioms Strips11.M7OC.dn_mem_dnChain
#print axioms Strips11.M7OC.up_mem_plan
#print axioms Strips11.M7OC.dn_mem_plan
#print axioms Strips11.M7OC.roundAj_one_sub_stages
#print axioms Strips11.M7OC.jumpUp_one_mem_plan
#print axioms Strips11.M7OC.dep_up
#print axioms Strips11.M7OC.dep_dn
#print axioms Strips11.M7OC.dep_jump
#print axioms Strips11.M7OC.depReach_up
#print axioms Strips11.M7OC.depReach_down
#print axioms Strips11.M7OC.T_oneClass
#print axioms Strips11.M7OC.T_certified
#print axioms Strips11.M7OC.T_certified_11

-- P2nRefute.lean
#print axioms Strips11.P2nRefute.encv_lt
#print axioms Strips11.P2nRefute.rho_init
#print axioms Strips11.P2nRefute.rho_goal
#print axioms Strips11.P2nRefute.rho_step
#print axioms Strips11.P2nRefute.length_lower_aux
#print axioms Strips11.P2nRefute.plan_solves
#print axioms Strips11.P2nRefute.plan_len
#print axioms Strips11.P2nRefute.T_solvable
#print axioms Strips11.P2nRefute.T_minLen_le
#print axioms Strips11.P2nRefute.T_minLen_ge
#print axioms Strips11.P2nRefute.T_minLen
#print axioms Strips11.P2nRefute.T_goal_card
#print axioms Strips11.P2nRefute.plan_wcnt_hot
#print axioms Strips11.P2nRefute.plan_wcnt_vector
#print axioms Strips11.P2nRefute.two_n_lt_wcnt
#print axioms Strips11.P2nRefute.c_init
#print axioms Strips11.P2nRefute.c_goal
#print axioms Strips11.P2nRefute.c_step
#print axioms Strips11.P2nRefute.wcnt_cons
#print axioms Strips11.P2nRefute.c_le
#print axioms Strips11.P2nRefute.every_shortest_plan_gt
#print axioms Strips11.P2nRefute.not_p2n_here
#print axioms Strips11.P2nRefute.p2n_false_solvable
#print axioms Strips11.P2nRefute.p2n_false
#print axioms Strips11.Rec6.encv_lt
#print axioms Strips11.Rec6.rho_init
#print axioms Strips11.Rec6.rho_goal
#print axioms Strips11.Rec6.rho_step
#print axioms Strips11.Rec6.length_lower_aux
#print axioms Strips11.Rec6.plan_solves
#print axioms Strips11.Rec6.plan_len
#print axioms Strips11.Rec6.T_solvable
#print axioms Strips11.Rec6.T_minLen_le
#print axioms Strips11.Rec6.T_minLen_ge
#print axioms Strips11.Rec6.T_minLen
#print axioms Strips11.Rec6.T_goal_card
#print axioms Strips11.Rec6.plan_wcnt_hot
#print axioms Strips11.Rec6.plan_wcnt_vector
#print axioms Strips11.Rec6.ten_lt_wcnt

-- P4nFinal.lean
#print axioms Strips11.P4nFinal.justified_of_shortest
#print axioms Strips11.P4nFinal.shortest_transfer
#print axioms Strips11.P4nFinal.polyPlans_of_noSelf_exists_const
#print axioms Strips11.P4nFinal.polyPlans_of_laps
#print axioms Strips11.P4nFinal.polyPlans_of_exists_laps

-- P4nRoute.lean
#print axioms Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall_const

-- PairAlt.lean
#print axioms Strips11.PairAlt.inTok_self
#print axioms Strips11.PairAlt.inTok_justL
#print axioms Strips11.PairAlt.chain_succ_le
#print axioms Strips11.PairAlt.exists_head_inTok
#print axioms Strips11.PairAlt.card_inTok_eq_tlev
#print axioms Strips11.PairAlt.delIdx_length_lt
#print axioms Strips11.PairAlt.valid_delIdx
#print axioms Strips11.PairAlt.nxt_eq_of_gap
#print axioms Strips11.PairAlt.f1_val_ne
#print axioms Strips11.PairAlt.not_dirty_read
#print axioms Strips11.PairAlt.f2_false
#print axioms Strips11.PairAlt.mem_Vis
#print axioms Strips11.PairAlt.gap_left_unique
#print axioms Strips11.PairAlt.gap_right_unique
#print axioms Strips11.PairAlt.gap_disjoint
#print axioms Strips11.PairAlt.exists_gap_of_lt
#print axioms Strips11.PairAlt.card_gapStarts_le
#print axioms Strips11.PairAlt.card_vis_le
#print axioms Strips11.PairAlt.reader_unique
#print axioms Strips11.PairAlt.split_isHead
#print axioms Strips11.PairAlt.splitSet_subset_heads
#print axioms Strips11.PairAlt.card_splitSet_le
#print axioms Strips11.PairAlt.sum_card_splitSet_le
#print axioms Strips11.PairAlt.card_finalSet_le
#print axioms Strips11.PairAlt.tlev_eq_sum_vis
#print axioms Strips11.PairAlt.tlev_le_of_pairAlt
#print axioms Strips11.PairAlt.polyPlans_of_pairAlt
#print axioms Strips11.PairAlt.polyPlans_of_pairAlt_poly

-- ParityFloor.lean
#print axioms Strips11.M3Floor.wcnt_eq_wcv
#print axioms Strips11.M3Floor.displaced_le
#print axioms Strips11.M3Floor.returned_add
#print axioms Strips11.M3Floor.displaced_eq_card
#print axioms Strips11.M3Floor.length_ge_four_n_sub
#print axioms Strips11.M3Floor.wcnt_two_of_shortest
#print axioms Strips11.M3Floor.minLen_le_sq_add_of_parity_gap
#print axioms Strips11.M3Floor.minLen_le_sq_add_of_short

-- ParityWaste.lean
#print axioms Strips11.ParityWaste.wcv_nil
#print axioms Strips11.ParityWaste.wcv_cons
#print axioms Strips11.ParityWaste.wcv_eq_filter
#print axioms Strips11.ParityWaste.noOpFree_tail
#print axioms Strips11.ParityWaste.ne_of_noOpFree_head
#print axioms Strips11.ParityWaste.bool_eq_not_of_ne
#print axioms Strips11.ParityWaste.eq_of_ne_not
#print axioms Strips11.ParityWaste.run_parity
#print axioms Strips11.ParityWaste.writes_odd_iff_displaced
#print axioms Strips11.ParityWaste.two_le_writes_of_return
#print axioms Strips11.ParityWaste.sum_mod_two
#print axioms Strips11.ParityWaste.displaced_eq_sum
#print axioms Strips11.ParityWaste.minLen_parity
#print axioms Strips11.ParityWaste.two_mul_touched_le
#print axioms Strips11.ParityWaste.minLen_parity_total

-- Path6.lean
#print axioms Strips11.Path6.encv_lt
#print axioms Strips11.Path6.rho_init
#print axioms Strips11.Path6.rho_goal
#print axioms Strips11.Path6.rho_step
#print axioms Strips11.Path6.length_lower_aux
#print axioms Strips11.Path6.plan_solves
#print axioms Strips11.Path6.plan_len
#print axioms Strips11.Path6.T_solvable
#print axioms Strips11.Path6.T_minLen_le
#print axioms Strips11.Path6.T_minLen_ge
#print axioms Strips11.Path6.T_minLen
#print axioms Strips11.Path6.T_goal_card
#print axioms Strips11.Path6.not_holeBound_one
#print axioms Strips11.Path6.holeBound_const_ge_two
#print axioms Strips11.Path6.rhoR_init
#print axioms Strips11.Path6.rhoR_goal
#print axioms Strips11.Path6.rhoR_step
#print axioms Strips11.Path6.T_minReloc
#print axioms Strips11.Path6.not_hasReloc_33
#print axioms Strips11.Path6.not_hasReloc_30

-- Path6Classes.lean
#print axioms Strips11.Path6.T_relEdge03
#print axioms Strips11.Path6.T_relEdge30
#print axioms Strips11.Path6.T_hasRelCycle
#print axioms Strips11.Path6.T_not_rankable

-- Path7.lean
#print axioms Strips11.Path7.encv_lt
#print axioms Strips11.Path7.rho_init
#print axioms Strips11.Path7.rho_goal
#print axioms Strips11.Path7.rho_step
#print axioms Strips11.Path7.length_lower_aux
#print axioms Strips11.Path7.plan_solves
#print axioms Strips11.Path7.plan_len
#print axioms Strips11.Path7.T_solvable
#print axioms Strips11.Path7.T_minLen_le
#print axioms Strips11.Path7.T_minLen_ge
#print axioms Strips11.Path7.T_minLen
#print axioms Strips11.Path7.T_goal_card
#print axioms Strips11.Path7.T_minLen_eq_n_sq

-- Path8.lean
#print axioms Strips11.Path8.encv_lt
#print axioms Strips11.Path8.rho_init
#print axioms Strips11.Path8.rho_goal
#print axioms Strips11.Path8.rho_step
#print axioms Strips11.Path8.length_lower_aux
#print axioms Strips11.Path8.plan_solves
#print axioms Strips11.Path8.plan_len
#print axioms Strips11.Path8.T_solvable
#print axioms Strips11.Path8.T_minLen_le
#print axioms Strips11.Path8.T_minLen_ge
#print axioms Strips11.Path8.T_minLen
#print axioms Strips11.Path8.T_goal_card

-- Payment.lean
#print axioms Strips11.Payment.length_eq_sum_wc
#print axioms Strips11.Payment.wc_le_length
#print axioms Strips11.Payment.rc_eq_sum_rwc
#print axioms Strips11.Payment.rwc_le_wc
#print axioms Strips11.Payment.rwc_eq_zero_of_not_mem_pnbrs
#print axioms Strips11.Payment.wc_le_succ_rc
#print axioms Strips11.Payment.wc_le_succ_sum_pnbrs
#print axioms Strips11.Payment.rc_le_sc_add_sub
#print axioms Strips11.Payment.two_mul_wc_le_length_add_sc
#print axioms Strips11.Payment.sc_eq_zero_of_not_mem_pnbrs
#print axioms Strips11.Payment.two_mul_wc_le_length
#print axioms Strips11.Payment.valid_mem
#print axioms Strips11.Payment.pnbrs_subset_nbrs
#print axioms Strips11.Payment.exists_shortest_payment
#print axioms Strips11.Payment.ClockT.setAct_pre
#print axioms Strips11.Payment.ClockT.setAct_eff
#print axioms Strips11.Payment.ClockT.tickAct_pre
#print axioms Strips11.Payment.ClockT.tickAct_eff
#print axioms Strips11.Payment.ClockT.tickAct_eff_var
#print axioms Strips11.Payment.ClockT.pval_of_even
#print axioms Strips11.Payment.ClockT.pval_of_odd
#print axioms Strips11.Payment.ClockT.pval_one
#print axioms Strips11.Payment.ClockT.xv_inj
#print axioms Strips11.Payment.ClockT.bus_ne_xv
#print axioms Strips11.Payment.ClockT.xv_ne_bus
#print axioms Strips11.Payment.ClockT.init_bus
#print axioms Strips11.Payment.ClockT.run_other
#print axioms Strips11.Payment.ClockT.exists_write_of_run_ne
#print axioms Strips11.Payment.ClockT.run_map_set_true
#print axioms Strips11.Payment.ClockT.batch
#print axioms Strips11.Payment.ClockT.eq_setAct_of_mem_acts
#print axioms Strips11.Payment.ClockT.valid_guard
#print axioms Strips11.Payment.ClockT.exists_write_xv
#print axioms Strips11.Payment.ClockT.exists_write_bus
#print axioms Strips11.Payment.ClockT.length_ge
#print axioms Strips11.Payment.ClockT.odd_pval
#print axioms Strips11.Payment.ClockT.even_pval
#print axioms Strips11.Payment.ClockT.two_mul_lt_div
#print axioms Strips11.Payment.ClockT.two_mul_succ_lt_div
#print axioms Strips11.Payment.ClockT.mem_odd_or_even
#print axioms Strips11.Payment.ClockT.plan_length
#print axioms Strips11.Payment.ClockT.plan_solves
#print axioms Strips11.Payment.ClockT.exists_short_plan
#print axioms Strips11.Payment.ClockT.every_plan_long
#print axioms Strips11.Payment.ClockT.minLen_clock

-- Peel.lean
#print axioms Strips11.Reverse.Cfg.set_eq_self
#print axioms Strips11.Reverse.Cfg.clear_eq_self
#print axioms Strips11.Reverse.Cfg.clear_set_same
#print axioms Strips11.Reverse.Cfg.clear_set_self
#print axioms Strips11.Reverse.hop_back
#print axioms Strips11.Reverse.hop_fwd
#print axioms Strips11.Reverse.tgStep_iff_revStep
#print axioms Strips11.Reverse.revRun_append
#print axioms Strips11.Reverse.tgRun_snoc
#print axioms Strips11.Reverse.revRun_reverse
#print axioms Strips11.Reverse.tgRun_reverse
#print axioms Strips11.Reverse.mem_tokens
#print axioms Strips11.Reverse.tokens_set
#print axioms Strips11.Reverse.tokens_clear
#print axioms Strips11.Reverse.tokens_move_card
#print axioms Strips11.Reverse.tokens_split_card
#print axioms Strips11.Reverse.tokens_card_tgStep
#print axioms Strips11.Reverse.tokens_card_tgStep_succ
#print axioms Strips11.Reverse.tokens_card_run_mono
#print axioms Strips11.Reverse.tokens_card_run_le
#print axioms Strips11.Reverse.tokens_card_revRun_le
#print axioms Strips11.Reverse.tokens_goalCfg
#print axioms Strips11.Reverse.tokens_card_goalCfg
#print axioms Strips11.Reverse.goal_consistent_of_lit
#print axioms Strips11.Reverse.eq_of_isGoal
#print axioms Strips11.Reverse.exists_plan_le_iff_exists_peel_le
#print axioms Strips11.Reverse.exists_plan_le_iff_exists_peel_from_goal
#print axioms Strips11.Reverse.exists_peel_of_minLen
#print axioms Strips11.Reverse.polyPlans_of_peelBound
#print axioms Strips11.Reverse.inNP_of_peelBound
#print axioms Strips11.Reverse.revStep_total
#print axioms Strips11.Reverse.tokens_reloc_card
#print axioms Strips11.Reverse.Peel.toRevRun
#print axioms Strips11.Reverse.Peel.length_eq
#print axioms Strips11.Reverse.Peel.card_add_delCount
#print axioms Strips11.Reverse.peel_length_eq
#print axioms Strips11.Reverse.exists_plan_le_of_peel
#print axioms Strips11.Reverse.lit_consistent_of_state
#print axioms Strips11.Reverse.plan_length_le_goal_card_of_no_reloc
#print axioms Strips11.Reverse.plan_bound_of_peelRelocBound
#print axioms Strips11.Reverse.polyPlans_of_peelRelocBound
#print axioms Strips11.Reverse.inNP_of_peelRelocBound
#print axioms Strips11.Reverse.valid_append
#print axioms Strips11.Reverse.run_append
#print axioms Strips11.Reverse.Peel.append
#print axioms Strips11.Reverse.agrees_reloc
#print axioms Strips11.Reverse.agrees_delete
#print axioms Strips11.Reverse.exists_peel_step
#print axioms Strips11.Reverse.exists_peel_of_plan
#print axioms Strips11.Reverse.polyPlans_of_peelRelocPoly
#print axioms Strips11.Reverse.peelRelocPoly_of_polyPlans
#print axioms Strips11.Reverse.polyPlans_iff_peelRelocPoly
#print axioms Strips11.Reverse.peelRelocPoly_of_peelRelocBound
#print axioms Strips11.Reverse.inNP_of_peelRelocPoly

-- Phantom.lean
#print axioms Strips11.M2Phantom.not_shortRunBound_of_oneClass
#print axioms Strips11.M2Phantom.not_shortRunBound_half
#print axioms Strips11.M2Phantom.not_shortRunBound_const
#print axioms Strips11.M2Phantom.p_four_ge_four
#print axioms Strips11.M2Phantom.p_six_ge_four
#print axioms Strips11.M2Phantom.p_six_ge_seven
#print axioms Strips11.M2Phantom.p_six_ge_seven'

-- Phi.lean
#print axioms Strips11.Witness.mem_wrong
#print axioms Strips11.Witness.phi_eq_zero_iff
#print axioms Strips11.Witness.phi_eq_zero_of_sat
#print axioms Strips11.Witness.sat_of_phi_eq_zero
#print axioms Strips11.Witness.phi_le_goal_card
#print axioms Strips11.Witness.sat_step_of_ne
#print axioms Strips11.Witness.card_filter_var_le_one
#print axioms Strips11.Witness.phi_step_le_succ
#print axioms Strips11.Witness.phi_le_step_succ
#print axioms Strips11.Witness.decr_add_incr_add_same
#print axioms Strips11.Witness.phi_step_balance
#print axioms Strips11.Witness.phiCounts_sum
#print axioms Strips11.Witness.phiCounts_balance
#print axioms Strips11.Witness.phi_identity
#print axioms Strips11.Witness.fixes_eq
#print axioms Strips11.Witness.phi_le_length
#print axioms Strips11.Witness.run_append
#print axioms Strips11.Witness.valid_append
#print axioms Strips11.Witness.reach_init
#print axioms Strips11.Witness.reach_after
#print axioms Strips11.Witness.exists_solve_of_repair
#print axioms Strips11.Witness.minLen_le_of_repair
#print axioms Strips11.Witness.repairBound_mono
#print axioms Strips11.Witness.minLen_le_repair_card
#print axioms Strips11.Witness.phi_le_minLen
#print axioms Strips11.Witness.cons_of_solvable
#print axioms Strips11.Witness.polyPlans_of_repairBound
#print axioms Strips11.Witness.inNP_of_repairBound
#print axioms Strips11.PhiExample.T2_cons
#print axioms Strips11.PhiExample.T2_phi
#print axioms Strips11.PhiExample.T2_solves
#print axioms Strips11.PhiExample.T2_minLen
#print axioms Strips11.PhiExample.T3_cons
#print axioms Strips11.PhiExample.T3_phi
#print axioms Strips11.PhiExample.T3_solves
#print axioms Strips11.PhiExample.T3_not_init
#print axioms Strips11.PhiExample.T3_no_one
#print axioms Strips11.PhiExample.T3_length_ge_two
#print axioms Strips11.PhiExample.T3_minLen

-- Pn6.lean
#print axioms Strips11.Pn6.encv_lt
#print axioms Strips11.Pn6.rhoT_init
#print axioms Strips11.Pn6.rhoT_goal
#print axioms Strips11.Pn6.rhoT_step
#print axioms Strips11.Pn6.TT_reloc_lower
#print axioms Strips11.Pn6.planT_solves
#print axioms Strips11.Pn6.planT_len
#print axioms Strips11.Pn6.TT_reloc_exact
#print axioms Strips11.Pn6.TT_ratio
#print axioms Strips11.Pn6.TT_goal_card
#print axioms Strips11.Pn6.rhoH_init
#print axioms Strips11.Pn6.rhoH_goal
#print axioms Strips11.Pn6.rhoH_step
#print axioms Strips11.Pn6.TH_reloc_lower
#print axioms Strips11.Pn6.planH_solves
#print axioms Strips11.Pn6.planH_len
#print axioms Strips11.Pn6.TH_goal_card
#print axioms Strips11.Pn6.TH_ratio

-- Pn7.lean
#print axioms Strips11.Pn7.encv_lt
#print axioms Strips11.Pn7.rho_init
#print axioms Strips11.Pn7.rho_goal
#print axioms Strips11.Pn7.rho_step
#print axioms Strips11.Pn7.P7_reloc_lower
#print axioms Strips11.Pn7.plan_solves
#print axioms Strips11.Pn7.plan_len
#print axioms Strips11.Pn7.P7_solvable
#print axioms Strips11.Pn7.P7_minLen_le
#print axioms Strips11.Pn7.P7_minLen_ge
#print axioms Strips11.Pn7.P7_minLen
#print axioms Strips11.Pn7.P7_goal_card
#print axioms Strips11.Pn7.P7_sharper_than_add57

-- Pn8.lean
#print axioms Strips11.Pn8.encv_lt
#print axioms Strips11.Pn8.rho_init
#print axioms Strips11.Pn8.rho_goal
#print axioms Strips11.Pn8.rho_step_list
#print axioms Strips11.Pn8.rho_step
#print axioms Strips11.Pn8.P8_reloc_lower
#print axioms Strips11.Pn8.plan_solves
#print axioms Strips11.Pn8.plan_len
#print axioms Strips11.Pn8.P8_solvable
#print axioms Strips11.Pn8.P8_minLen_le
#print axioms Strips11.Pn8.P8_minLen_ge
#print axioms Strips11.Pn8.P8_minLen
#print axioms Strips11.Pn8.P8_goal_card
#print axioms Strips11.Pn8.P8_exceeds_acyclic_cap
#print axioms Strips11.Pn8.P8_not_acyclic
#print axioms Strips11.Pn8.P8_not_ranked

-- Pn9.lean
#print axioms Strips11.Pn9.encv_lt
#print axioms Strips11.Pn9.rho_init
#print axioms Strips11.Pn9.rho_goal
#print axioms Strips11.Pn9.rho_step_list
#print axioms Strips11.Pn9.rho_step
#print axioms Strips11.Pn9.P9_reloc_lower
#print axioms Strips11.Pn9.plan_solves
#print axioms Strips11.Pn9.plan_len
#print axioms Strips11.Pn9.P9_solvable
#print axioms Strips11.Pn9.P9_minLen_le
#print axioms Strips11.Pn9.P9_minLen_ge
#print axioms Strips11.Pn9.P9_minLen
#print axioms Strips11.Pn9.P9_goal_card

-- Pn9OneClass.lean
#print axioms Strips11.M5Pn9.hdep_0_1
#print axioms Strips11.M5Pn9.hdep_1_2
#print axioms Strips11.M5Pn9.hdep_2_0
#print axioms Strips11.M5Pn9.hdep_2_3
#print axioms Strips11.M5Pn9.hdep_3_4
#print axioms Strips11.M5Pn9.hdep_4_5
#print axioms Strips11.M5Pn9.hdep_5_6
#print axioms Strips11.M5Pn9.hdep_6_7
#print axioms Strips11.M5Pn9.hdep_7_8
#print axioms Strips11.M5Pn9.hdep_8_0
#print axioms Strips11.M5Pn9.chain_0_0
#print axioms Strips11.M5Pn9.chain_0_1
#print axioms Strips11.M5Pn9.chain_0_2
#print axioms Strips11.M5Pn9.chain_0_3
#print axioms Strips11.M5Pn9.chain_0_4
#print axioms Strips11.M5Pn9.chain_0_5
#print axioms Strips11.M5Pn9.chain_0_6
#print axioms Strips11.M5Pn9.chain_0_7
#print axioms Strips11.M5Pn9.chain_0_8
#print axioms Strips11.M5Pn9.chain_1_0
#print axioms Strips11.M5Pn9.chain_1_1
#print axioms Strips11.M5Pn9.chain_1_2
#print axioms Strips11.M5Pn9.chain_1_3
#print axioms Strips11.M5Pn9.chain_1_4
#print axioms Strips11.M5Pn9.chain_1_5
#print axioms Strips11.M5Pn9.chain_1_6
#print axioms Strips11.M5Pn9.chain_1_7
#print axioms Strips11.M5Pn9.chain_1_8
#print axioms Strips11.M5Pn9.chain_2_0
#print axioms Strips11.M5Pn9.chain_2_1
#print axioms Strips11.M5Pn9.chain_2_2
#print axioms Strips11.M5Pn9.chain_2_3
#print axioms Strips11.M5Pn9.chain_2_4
#print axioms Strips11.M5Pn9.chain_2_5
#print axioms Strips11.M5Pn9.chain_2_6
#print axioms Strips11.M5Pn9.chain_2_7
#print axioms Strips11.M5Pn9.chain_2_8
#print axioms Strips11.M5Pn9.chain_3_0
#print axioms Strips11.M5Pn9.chain_3_1
#print axioms Strips11.M5Pn9.chain_3_2
#print axioms Strips11.M5Pn9.chain_3_3
#print axioms Strips11.M5Pn9.chain_3_4
#print axioms Strips11.M5Pn9.chain_3_5
#print axioms Strips11.M5Pn9.chain_3_6
#print axioms Strips11.M5Pn9.chain_3_7
#print axioms Strips11.M5Pn9.chain_3_8
#print axioms Strips11.M5Pn9.chain_4_0
#print axioms Strips11.M5Pn9.chain_4_1
#print axioms Strips11.M5Pn9.chain_4_2
#print axioms Strips11.M5Pn9.chain_4_3
#print axioms Strips11.M5Pn9.chain_4_4
#print axioms Strips11.M5Pn9.chain_4_5
#print axioms Strips11.M5Pn9.chain_4_6
#print axioms Strips11.M5Pn9.chain_4_7
#print axioms Strips11.M5Pn9.chain_4_8
#print axioms Strips11.M5Pn9.chain_5_0
#print axioms Strips11.M5Pn9.chain_5_1
#print axioms Strips11.M5Pn9.chain_5_2
#print axioms Strips11.M5Pn9.chain_5_3
#print axioms Strips11.M5Pn9.chain_5_4
#print axioms Strips11.M5Pn9.chain_5_5
#print axioms Strips11.M5Pn9.chain_5_6
#print axioms Strips11.M5Pn9.chain_5_7
#print axioms Strips11.M5Pn9.chain_5_8
#print axioms Strips11.M5Pn9.chain_6_0
#print axioms Strips11.M5Pn9.chain_6_1
#print axioms Strips11.M5Pn9.chain_6_2
#print axioms Strips11.M5Pn9.chain_6_3
#print axioms Strips11.M5Pn9.chain_6_4
#print axioms Strips11.M5Pn9.chain_6_5
#print axioms Strips11.M5Pn9.chain_6_6
#print axioms Strips11.M5Pn9.chain_6_7
#print axioms Strips11.M5Pn9.chain_6_8
#print axioms Strips11.M5Pn9.chain_7_0
#print axioms Strips11.M5Pn9.chain_7_1
#print axioms Strips11.M5Pn9.chain_7_2
#print axioms Strips11.M5Pn9.chain_7_3
#print axioms Strips11.M5Pn9.chain_7_4
#print axioms Strips11.M5Pn9.chain_7_5
#print axioms Strips11.M5Pn9.chain_7_6
#print axioms Strips11.M5Pn9.chain_7_7
#print axioms Strips11.M5Pn9.chain_7_8
#print axioms Strips11.M5Pn9.chain_8_0
#print axioms Strips11.M5Pn9.chain_8_1
#print axioms Strips11.M5Pn9.chain_8_2
#print axioms Strips11.M5Pn9.chain_8_3
#print axioms Strips11.M5Pn9.chain_8_4
#print axioms Strips11.M5Pn9.chain_8_5
#print axioms Strips11.M5Pn9.chain_8_6
#print axioms Strips11.M5Pn9.chain_8_7
#print axioms Strips11.M5Pn9.chain_8_8
#print axioms Strips11.M5Pn9.reach_all
#print axioms Strips11.M5Pn9.P9_oneClass
#print axioms Strips11.M5Pn9.nine_record_ge_56

-- PnAll.lean
#print axioms Strips11.PnAll.run_append
#print axioms Strips11.PnAll.Valid_append
#print axioms Strips11.PnAll.VRun.nil
#print axioms Strips11.PnAll.VRun.append
#print axioms Strips11.PnAll.mod_two_add_two
#print axioms Strips11.PnAll.mod_two_succ
#print axioms Strips11.PnAll.step_aOP
#print axioms Strips11.PnAll.step_wAct
#print axioms Strips11.PnAll.step_kAct
#print axioms Strips11.PnAll.setB_upd
#print axioms Strips11.PnAll.run_swp
#print axioms Strips11.PnAll.run_descR
#print axioms Strips11.PnAll.VRun_w
#print axioms Strips11.PnAll.VRun_k
#print axioms Strips11.PnAll.setB_full
#print axioms Strips11.PnAll.setB_final
#print axioms Strips11.PnAll.VRun_phase1
#print axioms Strips11.PnAll.setB_ladfin
#print axioms Strips11.PnAll.VRun_ladStep
#print axioms Strips11.PnAll.VRun_ladder
#print axioms Strips11.PnAll.mem_acts
#print axioms Strips11.PnAll.goal_sat
#print axioms Strips11.PnAll.swp_length
#print axioms Strips11.PnAll.descR_length
#print axioms Strips11.PnAll.ladStep_length
#print axioms Strips11.PnAll.phase1_length
#print axioms Strips11.PnAll.waveE_length
#print axioms Strips11.PnAll.waveO_length
#print axioms Strips11.PnAll.ladder_length
#print axioms Strips11.PnAll.ladlen_odd
#print axioms Strips11.PnAll.ladlen_even
#print axioms Strips11.PnAll.P_ladder_even
#print axioms Strips11.PnAll.P_ladder_odd
#print axioms Strips11.PnAll.P_ladder_length_odd
#print axioms Strips11.PnAll.even?_succ
#print axioms Strips11.PnAll.altF_shift
#print axioms Strips11.PnAll.altF_flip
#print axioms Strips11.PnAll.altF_self_neg
#print axioms Strips11.PnAll.altF_neg_shift
#print axioms Strips11.PnAll.vE_odd
#print axioms Strips11.PnAll.vO_even
#print axioms Strips11.PnAll.glF_even
#print axioms Strips11.PnAll.glF_odd
#print axioms Strips11.PnAll.glF_even_of_three
#print axioms Strips11.PnAll.glF_odd_of_four
#print axioms Strips11.PnAll.stA1_apply
#print axioms Strips11.PnAll.stA2_apply
#print axioms Strips11.PnAll.stB1_apply
#print axioms Strips11.PnAll.stB2_apply
#print axioms Strips11.PnAll.stA1_eq_vE
#print axioms Strips11.PnAll.stB1_eq_vE
#print axioms Strips11.PnAll.stA2_eq_vO
#print axioms Strips11.PnAll.stB2_eq_vO
#print axioms Strips11.PnAll.stA1_last
#print axioms Strips11.PnAll.stB1_last
#print axioms Strips11.PnAll.stA2_last
#print axioms Strips11.PnAll.stB2_last
#print axioms Strips11.PnAll.stC1_eq_glP
#print axioms Strips11.PnAll.stC2_eq_glP
#print axioms Strips11.PnAll.VRun_waveE
#print axioms Strips11.PnAll.VRun_waveO
#print axioms Strips11.PnAll.VRun_planE
#print axioms Strips11.PnAll.VRun_planO
#print axioms Strips11.PnAll.P_solves_even
#print axioms Strips11.PnAll.P_solves_odd
#print axioms Strips11.PnAll.planE_len
#print axioms Strips11.PnAll.planO_len
#print axioms Strips11.PnAll.minLen_even
#print axioms Strips11.PnAll.minLen_odd
#print axioms Strips11.PnAll.two_mul_minLen_even
#print axioms Strips11.PnAll.two_mul_minLen_odd
#print axioms Strips11.PnAll.two_mul_minLen_le_even
#print axioms Strips11.PnAll.two_mul_minLen_le_odd

-- PnCert10.lean
#print axioms Strips11.PnCert10.encv_lt
#print axioms Strips11.PnCert10.rho_init
#print axioms Strips11.PnCert10.rho_goal
#print axioms Strips11.PnCert10.rho_step_0
#print axioms Strips11.PnCert10.rho_step_1
#print axioms Strips11.PnCert10.rho_step_2
#print axioms Strips11.PnCert10.rho_step_3
#print axioms Strips11.PnCert10.rho_step_4
#print axioms Strips11.PnCert10.rho_step_5
#print axioms Strips11.PnCert10.rho_step_6
#print axioms Strips11.PnCert10.rho_step_7
#print axioms Strips11.PnCert10.rho_step_8
#print axioms Strips11.PnCert10.rho_step_9
#print axioms Strips11.PnCert10.rho_step_10
#print axioms Strips11.PnCert10.rho_step_11
#print axioms Strips11.PnCert10.rho_step_12
#print axioms Strips11.PnCert10.rho_step_13
#print axioms Strips11.PnCert10.rho_step_14
#print axioms Strips11.PnCert10.rho_step_15
#print axioms Strips11.PnCert10.rho_step_16
#print axioms Strips11.PnCert10.rho_step_17
#print axioms Strips11.PnCert10.rho_step_18
#print axioms Strips11.PnCert10.rho_step_19
#print axioms Strips11.PnCert10.rho_step_20
#print axioms Strips11.PnCert10.mem_actL
#print axioms Strips11.PnCert10.rho_step
#print axioms Strips11.PnCert10.length_lower_aux
#print axioms Strips11.PnCert10.plan_solves
#print axioms Strips11.PnCert10.plan_len
#print axioms Strips11.PnCert10.T_solvable
#print axioms Strips11.PnCert10.T_minLen_le
#print axioms Strips11.PnCert10.T_minLen_ge
#print axioms Strips11.PnCert10.T_minLen
#print axioms Strips11.PnCert10.T_goal_card

-- PnOneClass.lean
#print axioms Strips11.PnOC.aOP_true_mem
#print axioms Strips11.PnOC.dep_succ
#print axioms Strips11.PnOC.dep_twist
#print axioms Strips11.PnOC.reach_d
#print axioms Strips11.PnOC.reach_up
#print axioms Strips11.PnOC.reach_all
#print axioms Strips11.PnOC.oneClass_P

-- PolyClass.lean
#print axioms Strips11.M1Ring.ifst_val
#print axioms Strips11.M1Ring.jtop_val
#print axioms Strips11.M1Ring.ifst_ne_jtop
#print axioms Strips11.M1Ring.pos_ext
#print axioms Strips11.M1Ring.step_eff_val
#print axioms Strips11.M1Ring.step_ne
#print axioms Strips11.M1Ring.run_append_one
#print axioms Strips11.M1Ring.copyUp_zero
#print axioms Strips11.M1Ring.run_copyUp
#print axioms Strips11.M1Ring.valid_copyUp
#print axioms Strips11.M1Ring.length_copyUp
#print axioms Strips11.M1Ring.length_upCopies
#print axioms Strips11.M1Ring.run_upCopies
#print axioms Strips11.M1Ring.valid_upCopies
#print axioms Strips11.M1Ring.run_wr
#print axioms Strips11.M1Ring.valid_wr
#print axioms Strips11.M1Ring.length_wr
#print axioms Strips11.M1Ring.length_blocks
#print axioms Strips11.M1Ring.run_blocks
#print axioms Strips11.M1Ring.valid_blocks
#print axioms Strips11.M1Ring.length_passd
#print axioms Strips11.M1Ring.run_passd
#print axioms Strips11.M1Ring.valid_passd
#print axioms Strips11.M1Ring.shG_top
#print axioms Strips11.M1Ring.shG_of_le
#print axioms Strips11.M1Ring.shG_prev
#print axioms Strips11.M1Ring.shG_ifst
#print axioms Strips11.M1Ring.mainPlan_spec
#print axioms Strips11.M1Ring.run_of_all_true
#print axioms Strips11.M1Ring.arith_key
#print axioms Strips11.M1Ring.minLen_le_ringClass
#print axioms Strips11.M1Ring.gateT_mem_ringClass
#print axioms Strips11.M1Ring.gateT_goal_ok
#print axioms Strips11.M1Ring.gateT_bound

-- ProfBound.lean
#print axioms Strips11.ProfBound.wcnt_nil
#print axioms Strips11.ProfBound.wcnt_cons
#print axioms Strips11.ProfBound.wcnt_ge_of_pot
#print axioms Strips11.ProfBound.mw_goal
#print axioms Strips11.ProfBound.mw_step
#print axioms Strips11.ProfBound.mw_init
#print axioms Strips11.ProfBound.mw_init_eq
#print axioms Strips11.ProfBound.wcnt_ge_five
#print axioms Strips11.ProfBound.profile_lower_bound
#print axioms Strips11.ProfBound.no_constant_profile
#print axioms Strips11.ProfBound.no_shortest_plan_cheap
#print axioms Strips11.ProfBound.dreach_iff_depReach
#print axioms Strips11.ProfBound.singleDSCC_iff
#print axioms Strips11.ProfBound.dedge_intro
#print axioms Strips11.ProfBound.edge_1_0
#print axioms Strips11.ProfBound.edge_2_0
#print axioms Strips11.ProfBound.edge_3_0
#print axioms Strips11.ProfBound.edge_4_2
#print axioms Strips11.ProfBound.edge_5_0
#print axioms Strips11.ProfBound.edge_0_3
#print axioms Strips11.ProfBound.edge_3_1
#print axioms Strips11.ProfBound.edge_0_4
#print axioms Strips11.ProfBound.edge_3_5
#print axioms Strips11.ProfBound.dreach_of_edge
#print axioms Strips11.ProfBound.dreach_trans
#print axioms Strips11.ProfBound.reach_to_zero
#print axioms Strips11.ProfBound.reach_from_zero
#print axioms Strips11.ProfBound.singleDSCC_Path6
#print axioms Strips11.ProfBound.no_uniform_profile_constant
#print axioms Strips11.ProfBound.sum_wcnt
#print axioms Strips11.ProfBound.Path6_witness
#print axioms Strips11.ProfBound.noSelf_Path7
#print axioms Strips11.ProfBound.totalGoal_Path7
#print axioms Strips11.ProfBound.init_Path7
#print axioms Strips11.ProfBound.mw7_goal
#print axioms Strips11.ProfBound.mw7_step0
#print axioms Strips11.ProfBound.mw7_step1
#print axioms Strips11.ProfBound.mw7_step2
#print axioms Strips11.ProfBound.mw7_step3
#print axioms Strips11.ProfBound.mw7_step4
#print axioms Strips11.ProfBound.mw7_step5
#print axioms Strips11.ProfBound.mw7_step6
#print axioms Strips11.ProfBound.mw7_step
#print axioms Strips11.ProfBound.mw7_init
#print axioms Strips11.ProfBound.wcnt_ge_three_Path7
#print axioms Strips11.ProfBound.no_constant_two_canonical
#print axioms Strips11.ProfBound.no_uniform_profile_two_canonical
#print axioms Strips11.ProfBound.p7edge_intro
#print axioms Strips11.ProfBound.p7edge_0_1
#print axioms Strips11.ProfBound.p7edge_0_2
#print axioms Strips11.ProfBound.p7edge_1_3
#print axioms Strips11.ProfBound.p7edge_0_4
#print axioms Strips11.ProfBound.p7edge_0_5
#print axioms Strips11.ProfBound.p7edge_1_6
#print axioms Strips11.ProfBound.p7edge_1_5
#print axioms Strips11.ProfBound.p7edge_5_0
#print axioms Strips11.ProfBound.p7edge_2_4
#print axioms Strips11.ProfBound.p7edge_4_0
#print axioms Strips11.ProfBound.p7edge_3_4
#print axioms Strips11.ProfBound.p7edge_6_5
#print axioms Strips11.ProfBound.p7_to_zero
#print axioms Strips11.ProfBound.p7_from_zero
#print axioms Strips11.ProfBound.singleDSCC_Path7
#print axioms Strips11.ProfBound.no_uniform_profile_two_canonical_class

-- ProfileGen.lean
#print axioms Strips11.M9Gen.readsB_eq
#print axioms Strips11.M9Gen.rcnt_eq_countP
#print axioms Strips11.M9Gen.wcnt_le_rcnt_add_one
#print axioms Strips11.M9Gen.chain_of_single_eff
#print axioms Strips11.M9Gen.wcnt_iterate_fun
#print axioms Strips11.M9Gen.length_le_of_chain_fun
#print axioms Strips11.M9Gen.length_le_of_chain_fun_sharp
#print axioms Strips11.M9Gen.chain_of_effMap
#print axioms Strips11.M9Gen.minLen_le_of_effMap
#print axioms Strips11.M9Gen.closedTrack_effMap
#print axioms Strips11.M9Gen.chain_of_shortest_closedTrack
#print axioms Strips11.M9Gen.minLen_le_closedTrack
#print axioms Strips11.M9Gen.length_le_sharp_via_general
#print axioms Strips11.M9Gen.Strict.effMap
#print axioms Strips11.M9Gen.Strict.not_closedTrack
#print axioms Strips11.M9Gen.depReach_iterate
#print axioms Strips11.M9Gen.effMap_singleSCC_orbit
#print axioms Strips11.M9Gen.exists_wcnt_mul_le_length
#print axioms Strips11.M9Gen.length_ge_of_profile_floor
#print axioms Strips11.M9Gen.wcnt_le_one_add_sum
#print axioms Strips11.M9Gen.no_length_bound_from_balance

-- Prov.lean
#print axioms Strips11.Prov.wcntV_cons
#print axioms Strips11.Prov.rcntV_cons
#print axioms Strips11.Prov.acnt_cons
#print axioms Strips11.Prov.wcntV_nil
#print axioms Strips11.Prov.rcntV_nil
#print axioms Strips11.Prov.wcntV_add
#print axioms Strips11.Prov.rcntV_add
#print axioms Strips11.Prov.wcntV_le_wcnt
#print axioms Strips11.Prov.rcntV_le_rcnt
#print axioms Strips11.Prov.run_write_val
#print axioms Strips11.Prov.gap_read_val
#print axioms Strips11.Prov.gap_read_val_ne
#print axioms Strips11.Prov.count_le_wcntV
#print axioms Strips11.Prov.count_le_one_of_no_write
#print axioms Strips11.Prov.wcntV_le_rcntV_aux
#print axioms Strips11.Prov.wcntV_le_rcntV
#print axioms Strips11.Prov.wcntV_le_rcntV_of_minLen
#print axioms Strips11.Prov.wcntV_le_one_of_no_read
#print axioms Strips11.Prov.exists_read_literal_two_mul
#print axioms Strips11.Prov.acnt_filter_le
#print axioms Strips11.Prov.filter_length_eq_sum_acnt
#print axioms Strips11.Prov.rcntV_le_sum_payment
#print axioms Strips11.Prov.wcntV_le_sum_payment
#print axioms Strips11.Prov.local_laws_admit_counterexample_shape

-- Provenance.lean
#print axioms Strips11.M3P.shaped_up
#print axioms Strips11.M3P.shaped_dn
#print axioms Strips11.M3P.shaped_seedUp
#print axioms Strips11.M3P.shaped_seedDn
#print axioms Strips11.M3P.shaped_jumpUp
#print axioms Strips11.M3P.shaped_jumpDn
#print axioms Strips11.M3P.allShaped_nil
#print axioms Strips11.M3P.allShaped_upChain
#print axioms Strips11.M3P.allShaped_dnChain
#print axioms Strips11.M3P.allShaped_roundA0
#print axioms Strips11.M3P.allShaped_roundB0
#print axioms Strips11.M3P.allShaped_roundAj
#print axioms Strips11.M3P.allShaped_roundBj
#print axioms Strips11.M3P.allShaped_roundBj'
#print axioms Strips11.M3P.allShaped_stages
#print axioms Strips11.M3P.allShaped_plan
#print axioms Strips11.M3P.shaped_of_mem_acts
#print axioms Strips11.M3P.one_write_guard
#print axioms Strips11.M3P.zero_write_guard
#print axioms Strips11.M3P.no_zero_last
#print axioms Strips11.M3P.one_zero_self

-- Pump.lean
#print axioms Strips11.M11Pump.stepTok_eq
#print axioms Strips11.M11Pump.nxt_eff
#print axioms Strips11.M11Pump.pairs_nxt_subset
#print axioms Strips11.M11Pump.pairs_nxt_subset'
#print axioms Strips11.M11Pump.pairs_subset_pairsAll
#print axioms Strips11.M11Pump.stepPairsAux_subset_pairsAll
#print axioms Strips11.M11Pump.pairsAll_subset_pairs_union
#print axioms Strips11.M11Pump.card_stepPairsAux_cons
#print axioms Strips11.M11Pump.repCount_add_card
#print axioms Strips11.M11Pump.card_pairsAll_le
#print axioms Strips11.M11Pump.excess_le_repCount
#print axioms Strips11.M11Pump.repCount_le_excess_add_card
#print axioms Strips11.M11Pump.polyExc_of_repeatBound
#print axioms Strips11.M11Pump.repeatBound_of_polyExc
#print axioms Strips11.M11Pump.exists_polyExc_iff_exists_repeatBound
#print axioms Strips11.M11Pump.polyPlans_of_repeatBound
#print axioms Strips11.M11Pump.stepOk_congr
#print axioms Strips11.M11Pump.nxt_val_congr_of_stepOk
#print axioms Strips11.M11Pump.runOk_relabel
#print axioms Strips11.M11Pump.lfinal_val_congr
#print axioms Strips11.M11Pump.lfinal_append
#print axioms Strips11.M11Pump.runOk_append
#print axioms Strips11.M11Pump.runOk_append'
#print axioms Strips11.M11Pump.pump_splice
#print axioms Strips11.M11Pump.pairsAll_eq_union
#print axioms Strips11.M11Pump.excess_eq_repCount_sub
#print axioms Strips11.M11Pump.exists_noRepeat

-- QuadAll.lean
#print axioms Strips11.Quad.wpfx_le
#print axioms Strips11.Quad.wpfx_gt
#print axioms Strips11.Quad.lvl_self
#print axioms Strips11.Quad.lvl_up
#print axioms Strips11.Quad.lvl_zero_val
#print axioms Strips11.Quad.lvl_succ_val
#print axioms Strips11.Quad.lvl_step
#print axioms Strips11.Quad.lvl_init
#print axioms Strips11.Quad.fillUp_zero
#print axioms Strips11.Quad.fillUp_succ
#print axioms Strips11.Quad.fillUp_length
#print axioms Strips11.Quad.copyTo_pre
#print axioms Strips11.Quad.set_apply
#print axioms Strips11.Quad.wpfx_step
#print axioms Strips11.Quad.fillUp_run
#print axioms Strips11.Quad.lvl_phase
#print axioms Strips11.Quad.planDn_zero
#print axioms Strips11.Quad.planDn_succ
#print axioms Strips11.Quad.planDn_length
#print axioms Strips11.Quad.planDn_spec
#print axioms Strips11.Quad.lvl_zero_at
#print axioms Strips11.Quad.lvl_zero_sat
#print axioms Strips11.Quad.quad_plan_solves
#print axioms Strips11.Quad.quad_minLen_le_of
#print axioms Strips11.Quad.quad_minLen_le_even
#print axioms Strips11.Quad.quad_minLen_le_odd
#print axioms Strips11.Quad.quad_plan_solves_even
#print axioms Strips11.Quad.quad_plan_solves_odd
#print axioms Strips11.Quad.quadT_minLen_even
#print axioms Strips11.Quad.quadT_minLen_odd
#print axioms Strips11.Quad.quadT_two_mul_minLen_even
#print axioms Strips11.Quad.quadT_two_mul_minLen_odd
#print axioms Strips11.Quad.quadT_lt_acyclic_cap

-- QuadFamily.lean
#print axioms Strips11.Quad.pv_val
#print axioms Strips11.Quad.bterm_zero
#print axioms Strips11.Quad.bterm_le
#print axioms Strips11.Quad.bterm_congr
#print axioms Strips11.Quad.sum_one_split
#print axioms Strips11.Quad.sum_two_split
#print axioms Strips11.Quad.phi_set_zero_le
#print axioms Strips11.Quad.phi_copy_le
#print axioms Strips11.Quad.altVal_zero
#print axioms Strips11.Quad.altVal_succ
#print axioms Strips11.Quad.altVal_ne
#print axioms Strips11.Quad.step_le
#print axioms Strips11.Quad.phi_run_le
#print axioms Strips11.Quad.phi_const
#print axioms Strips11.Quad.two_mul_sum_fin
#print axioms Strips11.Quad.phi_goal_ge
#print axioms Strips11.Quad.quad_plan_length_ge
#print axioms Strips11.Quad.quad_minLen_ge
#print axioms Strips11.Quad.quadT_four_solvable
#print axioms Strips11.Quad.quad_no_linear_bound
#print axioms Strips11.Quad.copyTo_mem
#print axioms Strips11.Quad.flipTo_mem
#print axioms Strips11.Quad.run_append'
#print axioms Strips11.Quad.valid_append'
#print axioms Strips11.Quad.copies_spec
#print axioms Strips11.Quad.wave_spec
#print axioms Strips11.Quad.planDown_spec
#print axioms Strips11.Quad.quadPlan_solves
#print axioms Strips11.Quad.quad_solvable
#print axioms Strips11.Quad.copies_length
#print axioms Strips11.Quad.wave_length
#print axioms Strips11.Quad.planDown_length
#print axioms Strips11.Quad.quadPlan_length
#print axioms Strips11.Quad.quad_minLen_upper
#print axioms Strips11.Quad.quad_minLen_theta
#print axioms Strips11.Quad.quad_minLen_lower_bound
#print axioms Strips11.Quad.quad_minLen_lower_bound'

-- QuadLaw.lean
#print axioms Strips11.Quad.two_mul_tri
#print axioms Strips11.Quad.tri_succ
#print axioms Strips11.Quad.tri_step
#print axioms Strips11.Quad.tri_step2
#print axioms Strips11.Quad.tri_le_phi_iff
#print axioms Strips11.Quad.last_val
#print axioms Strips11.Quad.pred_val
#print axioms Strips11.Quad.pred_ne_last
#print axioms Strips11.Quad.pv_last
#print axioms Strips11.Quad.no_pv_last
#print axioms Strips11.Quad.bterm_last
#print axioms Strips11.Quad.phi_set_last
#print axioms Strips11.Quad.psi_def
#print axioms Strips11.Quad.mem_copyActs_iff
#print axioms Strips11.Quad.mem_zeroActs_iff
#print axioms Strips11.Quad.acts_last
#print axioms Strips11.Quad.copyTo_last_pre
#print axioms Strips11.Quad.copyTo_last_eff
#print axioms Strips11.Quad.psi_last_write
#print axioms Strips11.Quad.psi_step_le
#print axioms Strips11.Quad.psi_run_le
#print axioms Strips11.Quad.psi_init
#print axioms Strips11.Quad.goal_val
#print axioms Strips11.Quad.goal_bterm
#print axioms Strips11.Quad.goal_phi_split
#print axioms Strips11.Quad.altVal_add_two'
#print axioms Strips11.Quad.altVal_even
#print axioms Strips11.Quad.altVal_odd
#print axioms Strips11.Quad.psi_goal_ge_even
#print axioms Strips11.Quad.psi_goal_ge_odd
#print axioms Strips11.Quad.plan_length_ge_even
#print axioms Strips11.Quad.plan_length_ge_odd
#print axioms Strips11.Quad.quad_minLen_ge_even
#print axioms Strips11.Quad.quad_minLen_ge_odd
#print axioms Strips11.Quad.plan4_solves
#print axioms Strips11.Quad.plan5_solves
#print axioms Strips11.Quad.plan6_solves
#print axioms Strips11.Quad.plan7_solves
#print axioms Strips11.Quad.quad4_exact
#print axioms Strips11.Quad.quad5_exact
#print axioms Strips11.Quad.quad6_exact
#print axioms Strips11.Quad.quad7_exact

-- QuadWrites2.lean
#print axioms Strips11.M5Quad.rhoW_init
#print axioms Strips11.M5Quad.rhoW_goal
#print axioms Strips11.M5Quad.rhoW_step
#print axioms Strips11.M5Quad.writesOf_cons
#print axioms Strips11.M5Quad.writes_lower_aux
#print axioms Strips11.M5Quad.T_writes_four_ge
#print axioms Strips11.M5Quad.plan_writes_four
#print axioms Strips11.M5Quad.not_quadWrites_two
#print axioms Strips11.M5Quad.T_forced_nineteen
#print axioms Strips11.M5Quad.plan_writes_le_nineteen
#print axioms Strips11.M5Quad.T_minmax_writes
#print axioms Strips11.M5Quad.not_quadWrites_of_le
#print axioms Strips11.M5Quad.quadWrites_const_ge_three
#print axioms Strips11.M5Quad.planTot_solves
#print axioms Strips11.M5Quad.Ttot_goal_card
#print axioms Strips11.M5Quad.Ttot_solvable
#print axioms Strips11.M5Quad.writes_lower_tot_aux
#print axioms Strips11.M5Quad.rhoW_tot_init
#print axioms Strips11.M5Quad.Ttot_writes_four_ge
#print axioms Strips11.M5Quad.totalGoal_refutes_quadWrites_two

-- Quarter.lean
#print axioms Strips11.sum_min_two_mul
#print axioms Strips11.sum_min_two_mul_add_one
#print axioms Strips11.sum_range_min_le
#print axioms Strips11.mod_succ_mod_nat
#print axioms Strips11.succ_iter_val
#print axioms Strips11.le_add_of_iter
#print axioms Strips11.nxt_iter_n
#print axioms Strips11.le_add_of_prv_iter
#print axioms Strips11.nxt_iter_prv_iter
#print axioms Strips11.prv_iter_eq_of_nxt_iter
#print axioms Strips11.cdist_lt
#print axioms Strips11.add_mod_mod_right
#print axioms Strips11.nxt_cdist
#print axioms Strips11.prv_cdist
#print axioms Strips11.le_add_cdist
#print axioms Strips11.mod_add_cancel
#print axioms Strips11.mod_add_inv
#print axioms Strips11.sum_cdist_eq
#print axioms Strips11.sum_cdist_le
#print axioms Strips11.area_le
#print axioms Strips11.wt_eq_card
#print axioms Strips11.sdiff_filter
#print axioms Strips11.card_le_of_wt
#print axioms Strips11.exists_profile_le
#print axioms Strips11.chipLen_le_quarter
#print axioms Strips11.chipLen_half_exact_le
#print axioms Strips11.not_every_sheet_flip
#print axioms Strips11.wt_oddA
#print axioms Strips11.wt_oddB
#print axioms Strips11.reachable_odd
#print axioms Strips11.dx_odd_lt
#print axioms Strips11.dx_odd_eq
#print axioms Strips11.dx_odd_gt
#print axioms Strips11.pot_odd
#print axioms Strips11.sum_pot_odd
#print axioms Strips11.minv_pot_odd
#print axioms Strips11.chipLen_odd_exact

-- RankCeiling.lean
#print axioms Strips11.M7RC.brank_step
#print axioms Strips11.M7RC.brank_run
#print axioms Strips11.M7RC.le_off
#print axioms Strips11.M7RC.off_le
#print axioms Strips11.M7RC.brank_run_off
#print axioms Strips11.M7RC.rr_eq
#print axioms Strips11.M7RC.rr_zero
#print axioms Strips11.M7RC.rr_up
#print axioms Strips11.M7RC.rr_jump
#print axioms Strips11.M7RC.rr_seed
#print axioms Strips11.M7RC.rr_chain
#print axioms Strips11.M7RC.rr_le_succ
#print axioms Strips11.M7RC.stair_true
#print axioms Strips11.M7RC.stair_false
#print axioms Strips11.M7RC.stair_eq_St
#print axioms Strips11.M7RC.rr_le_off_stair
#print axioms Strips11.M7RC.stair_ceiling
#print axioms Strips11.M7RC.stair_ceiling_top
#print axioms Strips11.M7RC.m3_rho_brank
#print axioms Strips11.M7RC.m3_rho_off_top
#print axioms Strips11.M7RC.m3_rho_attains
#print axioms Strips11.M7RC.onesAbove_stair
#print axioms Strips11.M7RC.onesAbove_mono
#print axioms Strips11.M7RC.sigma_brank
#print axioms Strips11.M7RC.rr_dn
#print axioms Strips11.M7RC.rr_seedDn
#print axioms Strips11.M7RC.sigma_max
#print axioms Strips11.M7RC.sigma_off_allones
#print axioms Strips11.M7RC.passage_time
#print axioms Strips11.M7RC.passage_stair
#print axioms Strips11.M7RC.gain_le_target
#print axioms Strips11.M7RC.technique_max
#print axioms Strips11.M7RC.stair_gain_mono

-- Record52.lean
#print axioms Strips11.Record52.encv_lt
#print axioms Strips11.Record52.rho_init
#print axioms Strips11.Record52.rho_goal
#print axioms Strips11.Record52.rho_step
#print axioms Strips11.Record52.length_lower_aux
#print axioms Strips11.Record52.plan_solves
#print axioms Strips11.Record52.plan_len
#print axioms Strips11.Record52.T_solvable
#print axioms Strips11.Record52.T_minLen_le
#print axioms Strips11.Record52.T_minLen_ge
#print axioms Strips11.Record52.T_minLen
#print axioms Strips11.Record52.T_goal_card
#print axioms Strips11.Record52.exists_minLen_52
#print axioms Strips11.Record52.holeBound_const_ge_52

-- Refute.lean
#print axioms Strips11.Refute.rho_goal
#print axioms Strips11.Refute.rho_step
#print axioms Strips11.Refute.rho_init
#print axioms Strips11.Refute.rho_le_run
#print axioms Strips11.Refute.plan12_valid
#print axioms Strips11.Refute.plan12_goal
#print axioms Strips11.Refute.T_solvable
#print axioms Strips11.Refute.minLen_le_twelve
#print axioms Strips11.Refute.minLen_ge_twelve
#print axioms Strips11.Refute.minLen_T
#print axioms Strips11.Refute.minLen_restrict_zero
#print axioms Strips11.Refute.minLen_restrict_one
#print axioms Strips11.Refute.minLen_restrict_three
#print axioms Strips11.Refute.goal_mem_cases
#print axioms Strips11.Refute.goal_nonempty
#print axioms Strips11.Refute.no_cheap_literal
#print axioms Strips11.Refute.not_GR_one
#print axioms Strips11.Refute.not_GR_zero
#print axioms Strips11.Refute.not_GRne
#print axioms Strips11.Refute.not_GRU
#print axioms Strips11.Refute.not_linear_bound_two
#print axioms Strips11.Refute.sum_deletions_lt
#print axioms Strips11.Refute.deletion_increments

-- RefuteGoal.lean
#print axioms Strips11.RefuteGoal.encv_le
#print axioms Strips11.RefuteGoal.encv_lt
#print axioms Strips11.RefuteGoal.goal6_card
#print axioms Strips11.RefuteGoal.rho_init
#print axioms Strips11.RefuteGoal.rho_goal
#print axioms Strips11.RefuteGoal.rho_step
#print axioms Strips11.RefuteGoal.T6_reloc_lower
#print axioms Strips11.RefuteGoal.T6_solvable
#print axioms Strips11.RefuteGoal.not_reloc_le_n_mul_goalCard
#print axioms Strips11.RefuteGoal.not_relocGoalBound
#print axioms Strips11.RefuteGoal.not_len_le_n_mul_goalCard

-- RefuteHole.lean
#print axioms Strips11.Witness.not_relocHoleSq
#print axioms Strips11.Witness.not_totalGoalBound_sq
#print axioms Strips11.Witness.holeBound_const_ge_two
#print axioms Strips11.Witness.polyPlans_of_holeBoundExists
#print axioms Strips11.Witness.inNP_of_holeBoundExists
#print axioms Strips11.Witness.holeBoundExists_suffices
#print axioms Strips11.Witness.partialGoalBound_of_holeBoundExists

-- RegUnique.lean
#print axioms Strips11.M15.lfinal_append
#print axioms Strips11.M15.runOk_append
#print axioms Strips11.M15.runOk_singleton
#print axioms Strips11.M15.nSplit_nil
#print axioms Strips11.M15.nSplit_cons_true
#print axioms Strips11.M15.nSplit_cons_false
#print axioms Strips11.M15.run_unique
#print axioms Strips11.M15.no_decomposition_space
#print axioms Strips11.M15.excess_determined
#print axioms Strips11.M15.two_runs_same_start

-- Relax.lean
#print axioms Strips11.M4Relax.solves_of_tgRun_holds
#print axioms Strips11.M4Relax.polyExcSup_of_polyExc
#print axioms Strips11.M4Relax.polyPlans_of_polyExcSup
#print axioms Strips11.M4Relax.polyPlans_of_excessPolySup
#print axioms Strips11.M4Relax.excessPoly_of_polyExc
#print axioms Strips11.M4Relax.excessPoly_of_polyPlans
#print axioms Strips11.M4Relax.polyPlans_iff_excessPoly
#print axioms Strips11.M4Relax.excessPolySup_of_excessPoly
#print axioms Strips11.M4Relax.polyPlans_iff_excessPolySup
#print axioms Strips11.M4Relax.inNP_of_polyExcSup
#print axioms Strips11.M4Relax.isGoal_of_holds_of_total
#print axioms Strips11.M4Relax.polyExc_of_polyExcSup_total
#print axioms Strips11.M4Relax.polyExc_iff_polyExcSup_total
#print axioms Strips11.M4Relax.length_le_pairsAll_of_no_repeat

-- Reloc.lean
#print axioms Strips11.valid_cons
#print axioms Strips11.run_append
#print axioms Strips11.valid_append
#print axioms Strips11.valid_append_singleton
#print axioms Strips11.run_append_singleton
#print axioms Strips11.solves_of_append_singleton
#print axioms Strips11.step_eq_self_of_sat
#print axioms Strips11.valid_erase_noop
#print axioms Strips11.run_erase_noop
#print axioms Strips11.noOpFree_iff
#print axioms Strips11.isRelocB_eq
#print axioms Strips11.relocCount_append
#print axioms Strips11.relocCount_le_length
#print axioms Strips11.relocCount_cons_le
#print axioms Strips11.relocCount_erase_two
#print axioms Strips11.exists_min_noOpFree
#print axioms Strips11.agreeOff_symm
#print axioms Strips11.agreeOff_step
#print axioms Strips11.agreeOff_self_step
#print axioms Strips11.run_agreeOff
#print axioms Strips11.run_apply_of_no_write
#print axioms Strips11.valid_congr
#print axioms Strips11.valid_of_state_eq
#print axioms Strips11.run_append_assoc
#print axioms Strips11.prefix_run
#print axioms Strips11.Bool.eq_of_ne_of_ne
#print axioms Strips11.no_irrelevant_block
#print axioms Strips11.writesB_eq
#print axioms Strips11.vRelB_eq
#print axioms Strips11.relocReadB_eq
#print axioms Strips11.filter_eq_append_cons
#print axioms Strips11.no_pair_of_filter
#print axioms Strips11.filter_writes_vRelB
#print axioms Strips11.filter_notWrites_vRelB
#print axioms Strips11.filter_writes_le
#print axioms Strips11.writes_le_reloc_read
#print axioms Strips11.exists_vRel_between

-- RelocCollapse.lean
#print axioms Strips11.M1Reloc.step_eq_self_of_pre_eq_eff
#print axioms Strips11.M1Reloc.valid_mem_acts
#print axioms Strips11.M1Reloc.filter_valid_run
#print axioms Strips11.M1Reloc.solves_filter
#print axioms Strips11.M1Reloc.minLen_le_relocCount
#print axioms Strips11.M1Reloc.minLen_le_of_hasReloc
#print axioms Strips11.M1Reloc.hasReloc_iff
#print axioms Strips11.M1Reloc.not_hasReloc_of_lt_minLen
#print axioms Strips11.M1Reloc.twoGoal8b_triv
#print axioms Strips11.M1Reloc.twoGoal8b_minReloc
#print axioms Strips11.M1Reloc.not_relocGoalSharp
#print axioms Strips11.M1Reloc.not_relocGoal_add
#print axioms Strips11.M1Reloc.not_minLen_le_n_mul_goal_add
#print axioms Strips11.M1Reloc.twoGoal8b_datum
#print axioms Strips11.M1Reloc.shortPlan_solves
#print axioms Strips11.M1Reloc.shortPlan_reloc
#print axioms Strips11.M1Reloc.hasReloc_restrict_one
#print axioms Strips11.M1Reloc.hasReloc_restrict_two
#print axioms Strips11.M1Reloc.twoGoal8b_not_hasReloc
#print axioms Strips11.M1Reloc.not_relocGR
#print axioms Strips11.M1Reloc.relocGR_frontier
#print axioms Strips11.M1Reloc.path6_triv
#print axioms Strips11.M1Reloc.path6_hasReloc_iff

-- RelocCore.lean
#print axioms Strips11.RelocCore.hasReloc_mono
#print axioms Strips11.RelocCore.hasReloc_restrict
#print axioms Strips11.RelocCore.relocCount_singleton_le
#print axioms Strips11.RelocCore.eq_of_mem_goal
#print axioms Strips11.RelocCore.hasReloc_succ_of_usable
#print axioms Strips11.RelocCore.hasReloc_le_of_relocGR
#print axioms Strips11.RelocCore.polyReloc_of_relocGR
#print axioms Strips11.RelocCore.inNP_of_relocGR
#print axioms Strips11.RelocCore.relocGR_of_GRne
#print axioms Strips11.RelocCore.inNP_of_GRne
#print axioms Strips11.RelocCore.relocStep_of_totalGoal
#print axioms Strips11.RelocCore.isPoly_sq_add_one
#print axioms Strips11.RelocCore.polyReloc_of_relocQuadConj
#print axioms Strips11.RelocCore.relocQuadConj_of_relocConj
#print axioms Strips11.RelocCore.inNP_of_relocConj
#print axioms Strips11.RelocCore.hasReloc_of_goalCard_le_pred
#print axioms Strips11.RelocCore.relocQuadConj_of_oneHole
#print axioms Strips11.RelocCore.polyReloc_of_oneHole
#print axioms Strips11.RelocCore.inNP_of_oneHole
#print axioms Strips11.RelocCore.relocPartialConj_iff_oneHole
#print axioms Strips11.RelocCore.holeBound_two_of_oneHole
#print axioms Strips11.RelocCore.relocOneHole_of_sharp
#print axioms Strips11.RelocCore.inNP_of_oneHoleSharp
#print axioms Strips11.RelocCore.agreeOff_flipAt
#print axioms Strips11.RelocCore.agreeOff_step_all
#print axioms Strips11.RelocCore.agreeOff_run_all
#print axioms Strips11.RelocCore.valid_congr_all
#print axioms Strips11.RelocCore.hasReloc_flipAt_init
#print axioms Strips11.RelocCore.hasReloc_succ_of_flip
#print axioms Strips11.RelocCore.hasReloc_succ_of_stable
#print axioms Strips11.RelocCore.cons_of_solvable
#print axioms Strips11.RelocCore.hasReloc_succ_of_untrapped
#print axioms Strips11.RelocCore.relocGR_of_trapped_partial
#print axioms Strips11.RelocCore.relocGR_one_of_no_allTrapped
#print axioms Strips11.RelocCore.polyReloc_of_no_allTrapped
#print axioms Strips11.RelocCore.inNP_of_no_allTrapped

-- RelocCycle.lean
#print axioms Strips11.RelocCycle.relEdge_litEdge
#print axioms Strips11.RelocCycle.relEdge_var_ne
#print axioms Strips11.RelocCycle.mem_reach
#print axioms Strips11.RelocCycle.reach_self
#print axioms Strips11.RelocCycle.relEdge_lt
#print axioms Strips11.RelocCycle.rank_anti
#print axioms Strips11.RelocCycle.hasRelCycle_of_rank
#print axioms Strips11.RelocCycle.reach_subset_of_edge
#print axioms Strips11.RelocCycle.not_reach_of_no_cycle
#print axioms Strips11.RelocCycle.reach_ssubset
#print axioms Strips11.RelocCycle.rankOf_lt
#print axioms Strips11.RelocCycle.card_lit
#print axioms Strips11.RelocCycle.rankOf_le
#print axioms Strips11.RelocCycle.rankOf_lt_bound
#print axioms Strips11.RelocCycle.exists_rank_of_no_relCycle
#print axioms Strips11.RelocCycle.exists_rank_iff_no_relCycle
#print axioms Strips11.RelocCycle.exists_plan_length_le_of_no_relCycle
#print axioms Strips11.RelocCycle.relCycle_of_long
#print axioms Strips11.RelocCycle.no_relCycle_of_isRank
#print axioms Strips11.RelocCycle.no_relCycle_of_selfFlip

-- RelocNP.lean
#print axioms Strips11.Witness.isPoly_id
#print axioms Strips11.Witness.IsPoly.add_id
#print axioms Strips11.Witness.valid_imp_mem_acts
#print axioms Strips11.Witness.polyPlans_of_polyReloc
#print axioms Strips11.Witness.polyReloc_of_polyPlans
#print axioms Strips11.Witness.polyPlans_iff_polyReloc
#print axioms Strips11.Witness.inNP_of_polyReloc
#print axioms Strips11.Witness.minLen_le_card_of_selfFlip

-- RelocPot.lean
#print axioms Strips11.RelocPot.reloc_lower_bound_aux
#print axioms Strips11.RelocPot.reloc_lower_bound

-- RelocSum.lean
#print axioms Strips11.sum_countP_writesB
#print axioms Strips11.sum_countP_relocReadB
#print axioms Strips11.length_le_relocCount_add
#print axioms Strips11.exists_solve_length_le

-- RepairGood.lean
#print axioms Strips11.Witness.good_init
#print axioms Strips11.Witness.good_after
#print axioms Strips11.Witness.exists_solve_of_repairGood
#print axioms Strips11.Witness.minLen_le_of_repairGood
#print axioms Strips11.Witness.polyPlans_of_repairGood
#print axioms Strips11.Witness.inNP_of_repairGood
#print axioms Strips11.Witness.repairBoundGood_of_repairBound

-- RepairIff.lean
#print axioms Strips11.Witness.valid_init_irrel
#print axioms Strips11.Witness.solvable_reinit
#print axioms Strips11.Witness.phi_reinit
#print axioms Strips11.Witness.exists_phi_drop_prefix
#print axioms Strips11.Witness.repairBoundGood_of_planBound
#print axioms Strips11.Witness.polyRepairGood_of_polyPlans
#print axioms Strips11.Witness.polyPlans_of_polyRepairGood
#print axioms Strips11.Witness.polyRepairGood_iff_polyPlans
#print axioms Strips11.Witness.repairBoundGood_of_coReachBound
#print axioms Strips11.Witness.coReachBound_of_planBound
#print axioms Strips11.Witness.polyCoReachGood_of_polyPlans
#print axioms Strips11.Witness.polyPlans_of_polyCoReachGood
#print axioms Strips11.Witness.polyCoReachGood_iff_polyPlans
#print axioms Strips11.Witness.polyRepairGood_iff_polyCoReachGood
#print axioms Strips11.Witness.minLen_le_n_mul_of_repairBoundGood
#print axioms Strips11.Witness.minLen_le_of_polyRepairGood

-- ResetRank.lean
#print axioms Strips11.ResetRank.step_other'
#print axioms Strips11.ResetRank.step_same'
#print axioms Strips11.ResetRank.run_congr_one
#print axioms Strips11.ResetRank.run_filter_off
#print axioms Strips11.ResetRank.run_erase_mid
#print axioms Strips11.ResetRank.valid_erase_mid
#print axioms Strips11.ResetRank.run_ne_of_shortest
#print axioms Strips11.ResetRank.minLen_le_sum_rank_acts
#print axioms Strips11.ResetRank.prefix_le
#print axioms Strips11.ResetRank.main_aux
#print axioms Strips11.ResetRank.length_le_of_shortest_rank_off
#print axioms Strips11.ResetRank.minLen_le_of_rank_off
#print axioms Strips11.ResetRank.minLen_le_of_unipolar_core'
#print axioms Strips11.ResetRank.minLen_le_of_unipolar_core''
#print axioms Strips11.ResetRank.valid_congr_off
#print axioms Strips11.ResetRank.valid_filter_off
#print axioms Strips11.ResetRank.solvable_shift_brTask
#print axioms Strips11.ResetRank.minLen_le_of_ignorable
#print axioms Strips11.ResetRank.minLen_le_of_rank_off_empty
#print axioms Strips11.ResetRank.Ex.aA_eff
#print axioms Strips11.ResetRank.Ex.aB_eff
#print axioms Strips11.ResetRank.Ex.aA_reads_0
#print axioms Strips11.ResetRank.Ex.aA_writes_1
#print axioms Strips11.ResetRank.Ex.aB_reads_1
#print axioms Strips11.ResetRank.Ex.aB_writes_0
#print axioms Strips11.ResetRank.Ex.exT_mem_aA
#print axioms Strips11.ResetRank.Ex.exT_mem_aB
#print axioms Strips11.ResetRank.Ex.exT_mem_aC
#print axioms Strips11.ResetRank.Ex.exT_mem_aE
#print axioms Strips11.ResetRank.Ex.exT_mem_aF
#print axioms Strips11.ResetRank.Ex.exT_dep_0_1
#print axioms Strips11.ResetRank.Ex.exT_dep_1_0
#print axioms Strips11.ResetRank.Ex.exT_cyclic
#print axioms Strips11.ResetRank.Ex.exT_not_unipolar_0
#print axioms Strips11.ResetRank.Ex.exT_not_unipolar_1
#print axioms Strips11.ResetRank.Ex.exT_no_admissible_U
#print axioms Strips11.ResetRank.Ex.exT_solvable
#print axioms Strips11.ResetRank.Ex.exT_plan_one
#print axioms Strips11.ResetRank.Ex.exT_goal_off
#print axioms Strips11.ResetRank.Ex.exT_read_off
#print axioms Strips11.ResetRank.Ex.exT_ranked
#print axioms Strips11.ResetRank.Ex.exT_effVars
#print axioms Strips11.ResetRank.Ex.exT_minLen_le
#print axioms Strips11.ResetRank.resT_valid
#print axioms Strips11.ResetRank.resT_mem_goal
#print axioms Strips11.ResetRank.minLen_le_of_ignorable_goal
#print axioms Strips11.ResetRank.up_mem_upChain
#print axioms Strips11.ResetRank.dn_mem_dnChain
#print axioms Strips11.ResetRank.up_eff_true'
#print axioms Strips11.ResetRank.up_eff_var
#print axioms Strips11.ResetRank.up_pre_var
#print axioms Strips11.ResetRank.dn_eff_var'
#print axioms Strips11.ResetRank.dn_pre_var
#print axioms Strips11.ResetRank.mem_acts_of_roundA0
#print axioms Strips11.ResetRank.mem_acts_of_roundB0
#print axioms Strips11.ResetRank.seedUp_mem_acts
#print axioms Strips11.ResetRank.up_mem_acts
#print axioms Strips11.ResetRank.seedDn_mem_acts
#print axioms Strips11.ResetRank.dn_mem_acts
#print axioms Strips11.ResetRank.T_not_unipolar_of_ne
#print axioms Strips11.ResetRank.T_coreRank_excluded
#print axioms Strips11.ResetRank.take_take_drop
#print axioms Strips11.ResetRank.run_ne_of_shortest_mid
#print axioms Strips11.ResetRank.block_le_two_pow
#print axioms Strips11.ResetRank.two_cycle_block
#print axioms Strips11.ResetRank.exists_ranked_brTask_of_ranked_core
#print axioms Strips11.ResetRank.acyclicD_brTask_iff
#print axioms Strips11.ResetRank.ranked_brTask_iff
#print axioms Strips11.ResetRank.ExGoal.T2_solvable
#print axioms Strips11.ResetRank.ExGoal.T2_read_off
#print axioms Strips11.ResetRank.ExGoal.T2_ranked
#print axioms Strips11.ResetRank.ExGoal.T2_effVars
#print axioms Strips11.ResetRank.ExGoal.T2_plan_two
#print axioms Strips11.ResetRank.ExGoal.T2_minLen_le

-- ResidFamily.lean
#print axioms Strips11.M5Resid.v0_val
#print axioms Strips11.M5Resid.vLast_val
#print axioms Strips11.M5Resid.resEps_prv
#print axioms Strips11.M5Resid.defect_resEps
#print axioms Strips11.M5Resid.single_self
#print axioms Strips11.M5Resid.single_of_ne
#print axioms Strips11.M5Resid.chipStep_single
#print axioms Strips11.M5Resid.orbit_length
#print axioms Strips11.M5Resid.eq_orbit_of_chipValid
#print axioms Strips11.M5Resid.chipValid_orbit
#print axioms Strips11.M5Resid.chipValid_single_iff
#print axioms Strips11.M5Resid.defect_zero_resEps
#print axioms Strips11.M5Resid.site_val
#print axioms Strips11.M5Resid.nxt_site
#print axioms Strips11.M5Resid.site_zero
#print axioms Strips11.M5Resid.site_of_lt
#print axioms Strips11.M5Resid.site_n
#print axioms Strips11.M5Resid.site_last
#print axioms Strips11.M5Resid.site_add_n
#print axioms Strips11.M5Resid.site_add_two_n
#print axioms Strips11.M5Resid.site_mod_two_n
#print axioms Strips11.M5Resid.nxt_iterate_v0
#print axioms Strips11.M5Resid.sweep_length
#print axioms Strips11.M5Resid.sweep_succ
#print axioms Strips11.M5Resid.orbit_eq_map
#print axioms Strips11.M5Resid.orbit_v0_eq_sweep
#print axioms Strips11.M5Resid.togStep_apply
#print axioms Strips11.M5Resid.togValid_iff_sweep
#print axioms Strips11.M5Resid.sA_zero
#print axioms Strips11.M5Resid.sB_n
#print axioms Strips11.M5Resid.sB_n_eq_sA_zero
#print axioms Strips11.M5Resid.togStep_sA
#print axioms Strips11.M5Resid.togStep_sA_n
#print axioms Strips11.M5Resid.togStep_sB
#print axioms Strips11.M5Resid.togStep_sB_last
#print axioms Strips11.M5Resid.site_sub_n
#print axioms Strips11.M5Resid.st_succ
#print axioms Strips11.M5Resid.tstate_zero
#print axioms Strips11.M5Resid.tstate_succ
#print axioms Strips11.M5Resid.sweep_run
#print axioms Strips11.M5Resid.tgt_eq_sB
#print axioms Strips11.M5Resid.tstate_two_n_sub_one
#print axioms Strips11.M5Resid.tstate_n_sub_one
#print axioms Strips11.M5Resid.tstate_eq_tgt
#print axioms Strips11.M5Resid.kcount_nil
#print axioms Strips11.M5Resid.kcount_append
#print axioms Strips11.M5Resid.kcount_single
#print axioms Strips11.M5Resid.kcount_sweep_le
#print axioms Strips11.M5Resid.sweep_two_n_sub_one
#print axioms Strips11.M5Resid.kcount_sweep_two_n_sub_one
#print axioms Strips11.M5Resid.kcount_sweep_last
#print axioms Strips11.M5Resid.kcount_sweep_other
#print axioms Strips11.M5Resid.resid_plan
#print axioms Strips11.M5Resid.resid_lower
#print axioms Strips11.M5Resid.resid_unique
#print axioms Strips11.M5Resid.resid_profile
#print axioms Strips11.M5Resid.resid_cheap
#print axioms Strips11.M5Resid.compl_tgt
#print axioms Strips11.M5Resid.tstate_eq_sA
#print axioms Strips11.M5Resid.resid_compl_plan
#print axioms Strips11.M5Resid.resid_compl_lower
#print axioms Strips11.M5Resid.kcount_sweep_n_sub_one
#print axioms Strips11.M5Resid.mem_resActs
#print axioms Strips11.M5Resid.resActs_form
#print axioms Strips11.M5Resid.mem_resGoal
#print axioms Strips11.M5Resid.resTask_bij
#print axioms Strips11.M5Resid.resTask_closed
#print axioms Strips11.M5Resid.run_eq_togRun
#print axioms Strips11.M5Resid.shortest_toggle
#print axioms Strips11.M5Resid.resTask_plan
#print axioms Strips11.M5Resid.resTask_solvable
#print axioms Strips11.M5Resid.resTask_lower
#print axioms Strips11.M5Resid.resTask_minLen
#print axioms Strips11.M5Resid.resTask_c2
#print axioms Strips11.M5Resid.resTask_bound
#print axioms Strips11.M5Resid.resTask_profile
#print axioms Strips11.M5Resid.resTask_bound_sharp

-- Residual.lean
#print axioms Strips11.Witness.solvable_of_exists_len
#print axioms Strips11.Witness.exists_len_of_solvable
#print axioms Strips11.Witness.minLen_spec
#print axioms Strips11.Witness.minLen_le
#print axioms Strips11.Witness.minLen_eq_zero_of_not_solvable
#print axioms Strips11.Witness.valid_restrict
#print axioms Strips11.Witness.restrict_solves
#print axioms Strips11.Witness.minLen_restrict_le
#print axioms Strips11.Witness.minLen_le_of_GR
#print axioms Strips11.Witness.goal_card_le_of_consistent
#print axioms Strips11.Witness.polyPlans_of_GR
#print axioms Strips11.Witness.inNP_of_GR

-- RingAllInit.lean
#print axioms Strips11.M4RingAll.pushv_len
#print axioms Strips11.M4RingAll.pushv_run
#print axioms Strips11.M4RingAll.prevV_val
#print axioms Strips11.M4RingAll.writeFrom_lastV
#print axioms Strips11.M4RingAll.exists_open
#print axioms Strips11.M4RingAll.writeFrom_eff
#print axioms Strips11.M4RingAll.step_eq_of_alltrue
#print axioms Strips11.M4RingAll.run_eq_of_alltrue
#print axioms Strips11.M4RingAll.not_solvable_of_alltrue
#print axioms Strips11.M4RingAll.ringG_gate_false_bound
#print axioms Strips11.M4RingAll.ringG_last_two_bound
#print axioms Strips11.M4RingAll.ringG_class_bound
#print axioms Strips11.M4RingAll.minLen_le_of_acts_subset
#print axioms Strips11.M4RingAll.minLen_le_of_ring_acts_subset
#print axioms Strips11.M4RingAll.ringP_bound
#print axioms Strips11.M4RingAll.ringG_bound_nform

-- RingClass.lean
#print axioms Strips11.M1Ring.ringG_acts
#print axioms Strips11.M1Ring.ringG_init
#print axioms Strips11.M1Ring.ringG_goal
#print axioms Strips11.M1Ring.mem_goalOf
#print axioms Strips11.M1Ring.mem_goalOf_iff
#print axioms Strips11.M1Ring.agrees_of_goal
#print axioms Strips11.M1Ring.valid_congr
#print axioms Strips11.M1Ring.valid_mono
#print axioms Strips11.M1Ring.planG_spec
#print axioms Strips11.M1Ring.planG_len_two
#print axioms Strips11.M1Ring.sweep_solves
#print axioms Strips11.M1Ring.minLen_two_mul_le
#print axioms Strips11.M1Ring.ringG_tgt_eq_ringT
#print axioms Strips11.M1Ring.class_bound_attained
#print axioms Strips11.M1Ring.sweep_solves_partial
#print axioms Strips11.M1Ring.minLen_two_mul_le_partial
#print axioms Strips11.M1Ring.ringG_acts_subset
#print axioms Strips11.M1Ring.solves_of_ring_acts_subset
#print axioms Strips11.M1Ring.planG_len_eq
#print axioms Strips11.M1Ring.nxt_of_lt
#print axioms Strips11.M1Ring.nxt_of_le
#print axioms Strips11.M1Ring.nxt_val_of_lt
#print axioms Strips11.M1Ring.dep_nxt
#print axioms Strips11.M1Ring.transGen_zero
#print axioms Strips11.M1Ring.not_acyclicD
#print axioms Strips11.M1Ring.not_ranked
#print axioms Strips11.M1Ring.depReach_from_zero
#print axioms Strips11.M1Ring.oneClass
#print axioms Strips11.M1Ring.ring_class_law
#print axioms Strips11.M1Ring.ringT_solvable
#print axioms Strips11.M1Ring.oneClass_ringT
#print axioms Strips11.M1Ring.oneClass_ringG
#print axioms Strips11.M1Ring.not_ranked_ringG
#print axioms Strips11.M1Ring.shortRunBound_ge
#print axioms Strips11.M1Ring.parT_last
#print axioms Strips11.M1Ring.parT_ne
#print axioms Strips11.M1Ring.bne_bne
#print axioms Strips11.M1Ring.bne_right_inj
#print axioms Strips11.M1Ring.twist_twist
#print axioms Strips11.M1Ring.twistLit_var
#print axioms Strips11.M1Ring.twistLit_val
#print axioms Strips11.M1Ring.twistLit_twistLit
#print axioms Strips11.M1Ring.twistAct_pre
#print axioms Strips11.M1Ring.twistAct_eff
#print axioms Strips11.M1Ring.twistAct_twistAct
#print axioms Strips11.M1Ring.twistAct_inj
#print axioms Strips11.M1Ring.twist_last_false
#print axioms Strips11.M1Ring.sat_twist
#print axioms Strips11.M1Ring.twist_step
#print axioms Strips11.M1Ring.twist_run
#print axioms Strips11.M1Ring.mem_acts_image
#print axioms Strips11.M1Ring.valid_twist
#print axioms Strips11.M1Ring.image_twistLit_image
#print axioms Strips11.M1Ring.image_twistAct_image
#print axioms Strips11.M1Ring.twistTask_twistTask
#print axioms Strips11.M1Ring.solves_twist
#print axioms Strips11.M1Ring.solves_of_twist
#print axioms Strips11.M1Ring.solvable_twist
#print axioms Strips11.M1Ring.minLen_twist
#print axioms Strips11.M1Ring.bne_left_inj
#print axioms Strips11.M1Ring.flip_reverses
#print axioms Strips11.M1Ring.flip_class_law
#print axioms Strips11.M1Ring.goalOf_twist
#print axioms Strips11.M1Ring.flipTask_eq
#print axioms Strips11.M1Ring.flip_class_law_apply
#print axioms Strips11.M1Ring.flip_bound_attained

-- RingMax.lean
#print axioms Strips11.M8Ring.validB_eq_true_iff
#print axioms Strips11.M8Ring.N4.encv_lt
#print axioms Strips11.M8Ring.N4.rho_init
#print axioms Strips11.M8Ring.N4.rho_goal
#print axioms Strips11.M8Ring.N4.rho_step
#print axioms Strips11.M8Ring.N4.length_lower_aux
#print axioms Strips11.M8Ring.N4.plan_valid
#print axioms Strips11.M8Ring.N4.plan_goal
#print axioms Strips11.M8Ring.N4.plan_solves
#print axioms Strips11.M8Ring.N4.plan_len
#print axioms Strips11.M8Ring.N4.T_solvable
#print axioms Strips11.M8Ring.N4.T_minLen_le
#print axioms Strips11.M8Ring.N4.T_minLen_ge
#print axioms Strips11.M8Ring.N4.T_minLen
#print axioms Strips11.M8Ring.N4.closedTrack_edges
#print axioms Strips11.M8Ring.N4.closedTrack_reads
#print axioms Strips11.M8Ring.N4.noSelfFlip
#print axioms Strips11.M8Ring.N4.closedTrack_T
#print axioms Strips11.M8Ring.N4.not_ranked
#print axioms Strips11.M8Ring.N5.encv_lt
#print axioms Strips11.M8Ring.N5.rho_init
#print axioms Strips11.M8Ring.N5.rho_goal
#print axioms Strips11.M8Ring.N5.rho_step
#print axioms Strips11.M8Ring.N5.length_lower_aux
#print axioms Strips11.M8Ring.N5.plan_valid
#print axioms Strips11.M8Ring.N5.plan_goal
#print axioms Strips11.M8Ring.N5.plan_solves
#print axioms Strips11.M8Ring.N5.plan_len
#print axioms Strips11.M8Ring.N5.T_solvable
#print axioms Strips11.M8Ring.N5.T_minLen_le
#print axioms Strips11.M8Ring.N5.T_minLen_ge
#print axioms Strips11.M8Ring.N5.T_minLen
#print axioms Strips11.M8Ring.N5.closedTrack_edges
#print axioms Strips11.M8Ring.N5.closedTrack_reads
#print axioms Strips11.M8Ring.N5.noSelfFlip
#print axioms Strips11.M8Ring.N5.closedTrack_T
#print axioms Strips11.M8Ring.N5.not_ranked
#print axioms Strips11.M8Ring.N6.encv_lt
#print axioms Strips11.M8Ring.N6.rho_init
#print axioms Strips11.M8Ring.N6.rho_goal
#print axioms Strips11.M8Ring.N6.rho_step
#print axioms Strips11.M8Ring.N6.length_lower_aux
#print axioms Strips11.M8Ring.N6.plan_valid
#print axioms Strips11.M8Ring.N6.plan_goal
#print axioms Strips11.M8Ring.N6.plan_solves
#print axioms Strips11.M8Ring.N6.plan_len
#print axioms Strips11.M8Ring.N6.T_solvable
#print axioms Strips11.M8Ring.N6.T_minLen_le
#print axioms Strips11.M8Ring.N6.T_minLen_ge
#print axioms Strips11.M8Ring.N6.T_minLen
#print axioms Strips11.M8Ring.N6.closedTrack_edges
#print axioms Strips11.M8Ring.N6.closedTrack_reads
#print axioms Strips11.M8Ring.N6.noSelfFlip
#print axioms Strips11.M8Ring.N6.closedTrack_T
#print axioms Strips11.M8Ring.N6.not_ranked
#print axioms Strips11.M8Ring.N7.encv_lt
#print axioms Strips11.M8Ring.N7.rho_init
#print axioms Strips11.M8Ring.N7.rho_goal
#print axioms Strips11.M8Ring.N7.rho_step
#print axioms Strips11.M8Ring.N7.length_lower_aux
#print axioms Strips11.M8Ring.N7.plan_valid
#print axioms Strips11.M8Ring.N7.plan_goal
#print axioms Strips11.M8Ring.N7.plan_solves
#print axioms Strips11.M8Ring.N7.plan_len
#print axioms Strips11.M8Ring.N7.T_solvable
#print axioms Strips11.M8Ring.N7.T_minLen_le
#print axioms Strips11.M8Ring.N7.T_minLen_ge
#print axioms Strips11.M8Ring.N7.T_minLen
#print axioms Strips11.M8Ring.N7.closedTrack_edges
#print axioms Strips11.M8Ring.N7.closedTrack_reads
#print axioms Strips11.M8Ring.N7.noSelfFlip
#print axioms Strips11.M8Ring.N7.closedTrack_T
#print axioms Strips11.M8Ring.N7.not_ranked
#print axioms Strips11.M8Ring.N8.encv_lt
#print axioms Strips11.M8Ring.N8.rho_init
#print axioms Strips11.M8Ring.N8.rho_goal
#print axioms Strips11.M8Ring.N8.rho_step
#print axioms Strips11.M8Ring.N8.length_lower_aux
#print axioms Strips11.M8Ring.N8.plan_valid
#print axioms Strips11.M8Ring.N8.plan_goal
#print axioms Strips11.M8Ring.N8.plan_solves
#print axioms Strips11.M8Ring.N8.plan_len
#print axioms Strips11.M8Ring.N8.T_solvable
#print axioms Strips11.M8Ring.N8.T_minLen_le
#print axioms Strips11.M8Ring.N8.T_minLen_ge
#print axioms Strips11.M8Ring.N8.T_minLen
#print axioms Strips11.M8Ring.N8.closedTrack_edges
#print axioms Strips11.M8Ring.N8.closedTrack_reads
#print axioms Strips11.M8Ring.N8.noSelfFlip
#print axioms Strips11.M8Ring.N8.closedTrack_T
#print axioms Strips11.M8Ring.N8.not_ranked
#print axioms Strips11.M8Ring.closedTrack_not_tri
#print axioms Strips11.M8Ring.closedTrack_not_halfSquare
#print axioms Strips11.M8Ring.closedTrack_not_three_n
#print axioms Strips11.M8Ring.closedTrack_not_four_n
#print axioms Strips11.M8Ring.closedTrack_not_five_n
#print axioms Strips11.M8Ring.closedTrack_table

-- RingOC.lean
#print axioms Strips11.RingOC.writeFrom_pre_ne
#print axioms Strips11.RingOC.writeFrom_eff_ne
#print axioms Strips11.RingOC.gate_pre
#print axioms Strips11.RingOC.gate_eff
#print axioms Strips11.RingOC.oneClass_ringT

-- RingT.lean
#print axioms Strips11.M7.wc_nil
#print axioms Strips11.M7.wc_cons
#print axioms Strips11.M7.dj_le_one
#print axioms Strips11.M7.dj_of_eq
#print axioms Strips11.M7.dj_of_ne
#print axioms Strips11.M7.step_eff
#print axioms Strips11.M7.step_other
#print axioms Strips11.M7.eff_ne_val
#print axioms Strips11.M7.step_dj
#print axioms Strips11.M7.cascade_aux
#print axioms Strips11.M7.cascade
#print axioms Strips11.M7Ring.sum_wc
#print axioms Strips11.M7Ring.two_mul_sum_sub
#print axioms Strips11.M7Ring.alt_zero
#print axioms Strips11.M7Ring.alt_succ
#print axioms Strips11.M7Ring.bnot_ne_self
#print axioms Strips11.M7Ring.alt_ne
#print axioms Strips11.M7Ring.cV_val
#print axioms Strips11.M7Ring.cV_eq
#print axioms Strips11.M7Ring.lastV_val
#print axioms Strips11.M7Ring.tgt_last
#print axioms Strips11.M7Ring.writeFrom_mem
#print axioms Strips11.M7Ring.mem_goal_iff
#print axioms Strips11.M7Ring.writeFrom_pos
#print axioms Strips11.M7Ring.writeFrom_zero
#print axioms Strips11.M7Ring.copy_of_mem
#print axioms Strips11.M7Ring.writeFrom_zero'
#print axioms Strips11.M7Ring.writeFrom_succ
#print axioms Strips11.M7Ring.gateOne_eff
#print axioms Strips11.M7Ring.gateZero_eff
#print axioms Strips11.M7Ring.gateOne_pre
#print axioms Strips11.M7Ring.gateZero_pre
#print axioms Strips11.M7Ring.gateOne_val
#print axioms Strips11.M7Ring.gateZero_val
#print axioms Strips11.M7Ring.wave_len
#print axioms Strips11.M7Ring.wave_run
#print axioms Strips11.M7Ring.wv_eq_tgt
#print axioms Strips11.M7Ring.stt_zero
#print axioms Strips11.M7Ring.fullPlan_run
#print axioms Strips11.M7Ring.fullPlan_len_two
#print axioms Strips11.M7Ring.init_eq_stt_last
#print axioms Strips11.M7Ring.ringT_solves
#print axioms Strips11.M7Ring.lower_core
#print axioms Strips11.M7Ring.ringT_lower
#print axioms Strips11.M7Ring.ringT_upper
#print axioms Strips11.M7Ring.ringT_minLen

-- Round19Audit.lean
#print axioms Strips11.M7Audit.no_idle_droppable
#print axioms Strips11.M7Audit.pair_of_append
#print axioms Strips11.M7Audit.functional_actL
#print axioms Strips11.M7Audit.sharp6_arc_gate
#print axioms Strips11.M7Audit.sharp6_arc_run
#print axioms Strips11.M7Audit.sharp6_two_gate_runs_apply
#print axioms Strips11.M7Audit.sharp6_attained
#print axioms Strips11.M7Audit.sharp6_profile
#print axioms Strips11.M7Audit.chap_eq_of_between
#print axioms Strips11.M7Audit.stepsTo_two
#print axioms Strips11.M7Audit.stepsTo_three
#print axioms Strips11.M7Audit.stepsTo_four
#print axioms Strips11.M7Audit.stepsTo_five
#print axioms Strips11.M7Audit.closed14_profile_run
#print axioms Strips11.M7Audit.closed14_profile_run_other
#print axioms Strips11.M7Audit.closed14_head_gt_two
#print axioms Strips11.M7Audit.closed14_step_fails
#print axioms Strips11.M7Audit.closed14_via_sharp
#print axioms Strips11.M7Audit.gateT_six
#print axioms Strips11.M7Audit.gateT_six_ne_ceiling
#print axioms Strips11.M7Audit.no_chain_two_V8
#print axioms Strips11.M7Audit.chain_le_one_V8
#print axioms Strips11.M7Audit.CP_value_conserving
#print axioms Strips11.M7Audit.CP_solvable
#print axioms Strips11.M7Audit.CP_copyPair_01
#print axioms Strips11.M7Audit.CP_copyPair_12
#print axioms Strips11.M7Audit.class_chain_claim_false

-- Round21Audit.lean
#print axioms Strips11.M3Audit.N4_OneClass
#print axioms Strips11.M3Audit.N4_OneClass_exact
#print axioms Strips11.M3Audit.N2.dep_1_0
#print axioms Strips11.M3Audit.N2.dep_0_1
#print axioms Strips11.M3Audit.N2_OneClass
#print axioms Strips11.M3Audit.N2_OneClass_exact
#print axioms Strips11.M3Audit.N3.dep_1_0
#print axioms Strips11.M3Audit.N3.dep_2_0
#print axioms Strips11.M3Audit.N3.dep_0_1
#print axioms Strips11.M3Audit.N3.dep_0_2
#print axioms Strips11.M3Audit.N3_OneClass
#print axioms Strips11.M3Audit.N3_OneClass_exact
#print axioms Strips11.M3Audit.N5.dep_1_0
#print axioms Strips11.M3Audit.N5.dep_3_1
#print axioms Strips11.M3Audit.N5.dep_0_2
#print axioms Strips11.M3Audit.N5.dep_2_4
#print axioms Strips11.M3Audit.N5.dep_4_3
#print axioms Strips11.M3Audit.N5.to_zero
#print axioms Strips11.M3Audit.N5.from_zero
#print axioms Strips11.M3Audit.N5_OneClass
#print axioms Strips11.M3Audit.N5_OneClass_exact
#print axioms Strips11.M3Audit.n5_classMax_ge_29
#print axioms Strips11.M3Audit.n5_record_24_is_not_the_record
#print axioms Strips11.M3Audit.n5_record_dominated
#print axioms Strips11.M3Audit.n5_bracket
#print axioms Strips11.M3Audit.n5_bracket_pointwise
#print axioms Strips11.M3Audit.p_two_ge_two
#print axioms Strips11.M3Audit.p_three_ge_three
#print axioms Strips11.M3Audit.p_four_ge_four'
#print axioms Strips11.M3Audit.p_five_ge_five

-- Round22Audit.lean
#print axioms Strips11.AuditM7.mem_preLit_Tbad
#print axioms Strips11.AuditM7.Tbad_enabled
#print axioms Strips11.AuditM7.exists_no_cfg_dictionary
#print axioms Strips11.AuditM7.noShortcut_all_actions
#print axioms Strips11.AuditM7.noShortcutDatum_iff
#print axioms Strips11.AuditM7.T2_solves
#print axioms Strips11.AuditM7.T2'_init_not_goal
#print axioms Strips11.AuditM7.T2'_not_solvable
#print axioms Strips11.AuditM7.T2_minLen
#print axioms Strips11.AuditM7.T2'_minLen
#print axioms Strips11.AuditM7.T2'_guards_subcube
#print axioms Strips11.AuditM7.cfgify_is_not_monotone
#print axioms Strips11.AuditM7.two_mul_wcnt_le_of_shortest
#print axioms Strips11.AuditM7.hamiltonian_does_not_force_full_profile
#print axioms Strips11.AuditM7.N2_subcube
#print axioms Strips11.AuditM7.N3_subcube
#print axioms Strips11.AuditM7.N4_subcube
#print axioms Strips11.AuditM7.N5_subcube
#print axioms Strips11.AuditM7.M5_subcube
#print axioms Strips11.AuditM7.Path6_subcube
#print axioms Strips11.AuditM7.Path7_subcube
#print axioms Strips11.AuditM7.M7_subcube
#print axioms Strips11.AuditM7.M8_subcube
#print axioms Strips11.AuditM7.Cert8b_subcube
#print axioms Strips11.AuditM7.exists_blocking_cfg_iff_disjoint
#print axioms Strips11.AuditM7.M9_subcube
#print axioms Strips11.AuditM7.M10_subcube
#print axioms Strips11.AuditM7.acyclicD_of_causalOrder
#print axioms Strips11.AuditM7.subcube_classMax_two
#print axioms Strips11.AuditM7.subcube_classMax_three
#print axioms Strips11.AuditM7.subcube_classMax_four
#print axioms Strips11.AuditM7.subcube_attains_twentyNine

-- Rounds.lean
#print axioms Strips11.Rounds.writesOf_le_length
#print axioms Strips11.Rounds.length_eq_sum_writesOf
#print axioms Strips11.Rounds.length_le_mul
#print axioms Strips11.Rounds.relocCount_le_mul
#print axioms Strips11.Rounds.isPoly_mul_id
#print axioms Strips11.Rounds.polyPlans_of_polyWrites
#print axioms Strips11.Rounds.polyWrites_of_polyPlans
#print axioms Strips11.Rounds.polyPlans_iff_polyWrites
#print axioms Strips11.Rounds.lengthBound_of_quadWrites
#print axioms Strips11.Rounds.relocBound_of_quadWrites
#print axioms Strips11.Rounds.polyPlans_of_quadWrites
#print axioms Strips11.Rounds.inNP_of_quadWrites
#print axioms Strips11.Rounds.length_le_acts_card_mul
#print axioms Strips11.Rounds.polyReloc_of_quadWrites

-- Rules.lean
#print axioms Strips11.M1Rules.valid_mono_acts
#print axioms Strips11.M1Rules.valid_of_mem_acts
#print axioms Strips11.M1Rules.solves_mono_acts
#print axioms Strips11.M1Rules.minLen_congr_of_acts
#print axioms Strips11.M1Rules.minLen_filter_noopActs
#print axioms Strips11.M1Rules.minLen_filter_deadGuard

-- RunBound4.lean
#print axioms Strips11.M2RunBound4.dep_n4
#print axioms Strips11.M2RunBound4.oneClass_n4
#print axioms Strips11.M2RunBound4.p_four_ge_seven
#print axioms Strips11.M2RunBound4.p_four_ge_three
#print axioms Strips11.M2RunBound4.dep_n5
#print axioms Strips11.M2RunBound4.oneClass_n5
#print axioms Strips11.M2RunBound4.dep_n6
#print axioms Strips11.M2RunBound4.oneClass_n6
#print axioms Strips11.M2RunBound4.dep_n7
#print axioms Strips11.M2RunBound4.oneClass_n7
#print axioms Strips11.M2RunBound4.dep_n8
#print axioms Strips11.M2RunBound4.oneClass_n8
#print axioms Strips11.M2RunBound4.p_five_ge_four
#print axioms Strips11.M2RunBound4.p_seven_ge_five
#print axioms Strips11.M2RunBound4.p_eight_ge_six

-- RunParam.lean
#print axioms Strips11.M7RunParam.justR_eq_some_of
#print axioms Strips11.M7RunParam.nxt_gt_of
#print axioms Strips11.M7RunParam.getElem_of_getElem?
#print axioms Strips11.M7RunParam.wave_getElem?
#print axioms Strips11.M7RunParam.plan_getElem?
#print axioms Strips11.M7RunParam.writeFrom_eff
#print axioms Strips11.M7RunParam.writeFrom_pre_var
#print axioms Strips11.M7RunParam.wvar_plan
#print axioms Strips11.M7RunParam.preAt_plan
#print axioms Strips11.M7RunParam.justR_wave
#print axioms Strips11.M7RunParam.lev_wave_ge
#print axioms Strips11.M7RunParam.fullPlan_length_pos
#print axioms Strips11.M7RunParam.oneClass_ringT
#print axioms Strips11.M7RunParam.ringT_lev_ge
#print axioms Strips11.M7RunParam.shortRunBound_ge_succ
#print axioms Strips11.M7RunParam.shortRunBound_ge_pred
#print axioms Strips11.M7RunParam.not_shortRunBound_half
#print axioms Strips11.M7RunParam.justR_link
#print axioms Strips11.M7RunParam.Path6Tab.pl_len
#print axioms Strips11.M7RunParam.Path6Tab.J0
#print axioms Strips11.M7RunParam.Path6Tab.J1
#print axioms Strips11.M7RunParam.Path6Tab.J2
#print axioms Strips11.M7RunParam.Path6Tab.J3
#print axioms Strips11.M7RunParam.Path6Tab.J4
#print axioms Strips11.M7RunParam.Path6Tab.J5
#print axioms Strips11.M7RunParam.Path6Tab.J6
#print axioms Strips11.M7RunParam.Path6Tab.J7
#print axioms Strips11.M7RunParam.Path6Tab.J8
#print axioms Strips11.M7RunParam.Path6Tab.J9
#print axioms Strips11.M7RunParam.Path6Tab.J10
#print axioms Strips11.M7RunParam.Path6Tab.J11
#print axioms Strips11.M7RunParam.Path6Tab.J12
#print axioms Strips11.M7RunParam.Path6Tab.J13
#print axioms Strips11.M7RunParam.Path6Tab.J14
#print axioms Strips11.M7RunParam.Path6Tab.J15
#print axioms Strips11.M7RunParam.Path6Tab.lev_ge
#print axioms Strips11.M7RunParam.Path6Tab.minLen_eq
#print axioms Strips11.M7RunParam.Path6Tab.run_ge
#print axioms Strips11.M7RunParam.Closed14Tab.pl_len
#print axioms Strips11.M7RunParam.Closed14Tab.J0
#print axioms Strips11.M7RunParam.Closed14Tab.J1
#print axioms Strips11.M7RunParam.Closed14Tab.J2
#print axioms Strips11.M7RunParam.Closed14Tab.J3
#print axioms Strips11.M7RunParam.Closed14Tab.J4
#print axioms Strips11.M7RunParam.Closed14Tab.J5
#print axioms Strips11.M7RunParam.Closed14Tab.J6
#print axioms Strips11.M7RunParam.Closed14Tab.J7
#print axioms Strips11.M7RunParam.Closed14Tab.lev_ge
#print axioms Strips11.M7RunParam.Closed14Tab.minLen_eq
#print axioms Strips11.M7RunParam.Closed14Tab.run_ge
#print axioms Strips11.M7RunParam.not_shortRunBound_three_sub_two
#print axioms Strips11.M7RunParam.not_shortRunBound_linear
#print axioms Strips11.M7RunParam.run_ge_table

-- RunParamGround.lean
#print axioms Strips11.M7Param.minLen_le_goal_mul_runBound
#print axioms Strips11.M7Param.minLen_le_const_mul_of_shortRunBound_const
#print axioms Strips11.M7Param.le_runBound_of_goal_two
#print axioms Strips11.M7Param.Cert6Two.dep_0_3
#print axioms Strips11.M7Param.Cert6Two.dep_0_4
#print axioms Strips11.M7Param.Cert6Two.dep_1_1
#print axioms Strips11.M7Param.Cert6Two.dep_1_2
#print axioms Strips11.M7Param.Cert6Two.dep_1_3
#print axioms Strips11.M7Param.Cert6Two.dep_2_0
#print axioms Strips11.M7Param.Cert6Two.dep_2_1
#print axioms Strips11.M7Param.Cert6Two.dep_2_2
#print axioms Strips11.M7Param.Cert6Two.dep_3_0
#print axioms Strips11.M7Param.Cert6Two.dep_3_1
#print axioms Strips11.M7Param.Cert6Two.dep_3_4
#print axioms Strips11.M7Param.Cert6Two.dep_4_0
#print axioms Strips11.M7Param.Cert6Two.dep_4_3
#print axioms Strips11.M7Param.Cert6Two.dep_4_5
#print axioms Strips11.M7Param.Cert6Two.dep_5_1
#print axioms Strips11.M7Param.Cert6Two.to0_1
#print axioms Strips11.M7Param.Cert6Two.to0_2
#print axioms Strips11.M7Param.Cert6Two.to0_3
#print axioms Strips11.M7Param.Cert6Two.to0_4
#print axioms Strips11.M7Param.Cert6Two.to0_5
#print axioms Strips11.M7Param.Cert6Two.of0_1
#print axioms Strips11.M7Param.Cert6Two.of0_2
#print axioms Strips11.M7Param.Cert6Two.of0_3
#print axioms Strips11.M7Param.Cert6Two.of0_4
#print axioms Strips11.M7Param.Cert6Two.of0_5
#print axioms Strips11.M7Param.Cert6Two.toZero
#print axioms Strips11.M7Param.Cert6Two.ofZero
#print axioms Strips11.M7Param.Cert6Two.oneClass
#print axioms Strips11.M7Param.TwoGoal8b.dep_0_1
#print axioms Strips11.M7Param.TwoGoal8b.dep_0_6
#print axioms Strips11.M7Param.TwoGoal8b.dep_0_7
#print axioms Strips11.M7Param.TwoGoal8b.dep_1_0
#print axioms Strips11.M7Param.TwoGoal8b.dep_1_3
#print axioms Strips11.M7Param.TwoGoal8b.dep_1_5
#print axioms Strips11.M7Param.TwoGoal8b.dep_2_2
#print axioms Strips11.M7Param.TwoGoal8b.dep_2_3
#print axioms Strips11.M7Param.TwoGoal8b.dep_2_4
#print axioms Strips11.M7Param.TwoGoal8b.dep_2_7
#print axioms Strips11.M7Param.TwoGoal8b.dep_3_1
#print axioms Strips11.M7Param.TwoGoal8b.dep_3_4
#print axioms Strips11.M7Param.TwoGoal8b.dep_3_5
#print axioms Strips11.M7Param.TwoGoal8b.dep_3_6
#print axioms Strips11.M7Param.TwoGoal8b.dep_4_1
#print axioms Strips11.M7Param.TwoGoal8b.dep_4_2
#print axioms Strips11.M7Param.TwoGoal8b.dep_5_3
#print axioms Strips11.M7Param.TwoGoal8b.dep_5_7
#print axioms Strips11.M7Param.TwoGoal8b.dep_6_2
#print axioms Strips11.M7Param.TwoGoal8b.dep_7_0
#print axioms Strips11.M7Param.TwoGoal8b.dep_7_2
#print axioms Strips11.M7Param.TwoGoal8b.dep_7_5
#print axioms Strips11.M7Param.TwoGoal8b.dep_7_6
#print axioms Strips11.M7Param.TwoGoal8b.to0_1
#print axioms Strips11.M7Param.TwoGoal8b.to0_2
#print axioms Strips11.M7Param.TwoGoal8b.to0_3
#print axioms Strips11.M7Param.TwoGoal8b.to0_4
#print axioms Strips11.M7Param.TwoGoal8b.to0_5
#print axioms Strips11.M7Param.TwoGoal8b.to0_6
#print axioms Strips11.M7Param.TwoGoal8b.to0_7
#print axioms Strips11.M7Param.TwoGoal8b.of0_1
#print axioms Strips11.M7Param.TwoGoal8b.of0_2
#print axioms Strips11.M7Param.TwoGoal8b.of0_3
#print axioms Strips11.M7Param.TwoGoal8b.of0_4
#print axioms Strips11.M7Param.TwoGoal8b.of0_5
#print axioms Strips11.M7Param.TwoGoal8b.of0_6
#print axioms Strips11.M7Param.TwoGoal8b.of0_7
#print axioms Strips11.M7Param.TwoGoal8b.toZero
#print axioms Strips11.M7Param.TwoGoal8b.ofZero
#print axioms Strips11.M7Param.TwoGoal8b.oneClass
#print axioms Strips11.M7Param.TwoGoal9.dep_0_2
#print axioms Strips11.M7Param.TwoGoal9.dep_1_3
#print axioms Strips11.M7Param.TwoGoal9.dep_1_7
#print axioms Strips11.M7Param.TwoGoal9.dep_2_3
#print axioms Strips11.M7Param.TwoGoal9.dep_2_5
#print axioms Strips11.M7Param.TwoGoal9.dep_2_6
#print axioms Strips11.M7Param.TwoGoal9.dep_3_1
#print axioms Strips11.M7Param.TwoGoal9.dep_3_2
#print axioms Strips11.M7Param.TwoGoal9.dep_3_7
#print axioms Strips11.M7Param.TwoGoal9.dep_4_1
#print axioms Strips11.M7Param.TwoGoal9.dep_4_6
#print axioms Strips11.M7Param.TwoGoal9.dep_4_8
#print axioms Strips11.M7Param.TwoGoal9.dep_5_2
#print axioms Strips11.M7Param.TwoGoal9.dep_5_4
#print axioms Strips11.M7Param.TwoGoal9.dep_6_4
#print axioms Strips11.M7Param.TwoGoal9.dep_6_7
#print axioms Strips11.M7Param.TwoGoal9.dep_7_1
#print axioms Strips11.M7Param.TwoGoal9.dep_7_5
#print axioms Strips11.M7Param.TwoGoal9.dep_7_6
#print axioms Strips11.M7Param.TwoGoal9.dep_7_8
#print axioms Strips11.M7Param.TwoGoal9.dep_8_0
#print axioms Strips11.M7Param.TwoGoal9.dep_8_3
#print axioms Strips11.M7Param.TwoGoal9.dep_8_4
#print axioms Strips11.M7Param.TwoGoal9.to0_1
#print axioms Strips11.M7Param.TwoGoal9.to0_2
#print axioms Strips11.M7Param.TwoGoal9.to0_3
#print axioms Strips11.M7Param.TwoGoal9.to0_4
#print axioms Strips11.M7Param.TwoGoal9.to0_5
#print axioms Strips11.M7Param.TwoGoal9.to0_6
#print axioms Strips11.M7Param.TwoGoal9.to0_7
#print axioms Strips11.M7Param.TwoGoal9.to0_8
#print axioms Strips11.M7Param.TwoGoal9.of0_1
#print axioms Strips11.M7Param.TwoGoal9.of0_2
#print axioms Strips11.M7Param.TwoGoal9.of0_3
#print axioms Strips11.M7Param.TwoGoal9.of0_4
#print axioms Strips11.M7Param.TwoGoal9.of0_5
#print axioms Strips11.M7Param.TwoGoal9.of0_6
#print axioms Strips11.M7Param.TwoGoal9.of0_7
#print axioms Strips11.M7Param.TwoGoal9.of0_8
#print axioms Strips11.M7Param.TwoGoal9.toZero
#print axioms Strips11.M7Param.TwoGoal9.ofZero
#print axioms Strips11.M7Param.TwoGoal9.oneClass
#print axioms Strips11.M7Param.TwoGoal10.dep_0_7
#print axioms Strips11.M7Param.TwoGoal10.dep_0_8
#print axioms Strips11.M7Param.TwoGoal10.dep_1_5
#print axioms Strips11.M7Param.TwoGoal10.dep_2_3
#print axioms Strips11.M7Param.TwoGoal10.dep_2_5
#print axioms Strips11.M7Param.TwoGoal10.dep_3_2
#print axioms Strips11.M7Param.TwoGoal10.dep_3_4
#print axioms Strips11.M7Param.TwoGoal10.dep_3_6
#print axioms Strips11.M7Param.TwoGoal10.dep_3_7
#print axioms Strips11.M7Param.TwoGoal10.dep_4_1
#print axioms Strips11.M7Param.TwoGoal10.dep_4_3
#print axioms Strips11.M7Param.TwoGoal10.dep_4_9
#print axioms Strips11.M7Param.TwoGoal10.dep_5_2
#print axioms Strips11.M7Param.TwoGoal10.dep_5_6
#print axioms Strips11.M7Param.TwoGoal10.dep_5_9
#print axioms Strips11.M7Param.TwoGoal10.dep_6_0
#print axioms Strips11.M7Param.TwoGoal10.dep_6_3
#print axioms Strips11.M7Param.TwoGoal10.dep_6_8
#print axioms Strips11.M7Param.TwoGoal10.dep_7_0
#print axioms Strips11.M7Param.TwoGoal10.dep_7_9
#print axioms Strips11.M7Param.TwoGoal10.dep_8_0
#print axioms Strips11.M7Param.TwoGoal10.dep_8_6
#print axioms Strips11.M7Param.TwoGoal10.dep_9_5
#print axioms Strips11.M7Param.TwoGoal10.dep_9_7
#print axioms Strips11.M7Param.TwoGoal10.dep_9_8
#print axioms Strips11.M7Param.TwoGoal10.to0_1
#print axioms Strips11.M7Param.TwoGoal10.to0_2
#print axioms Strips11.M7Param.TwoGoal10.to0_3
#print axioms Strips11.M7Param.TwoGoal10.to0_4
#print axioms Strips11.M7Param.TwoGoal10.to0_5
#print axioms Strips11.M7Param.TwoGoal10.to0_6
#print axioms Strips11.M7Param.TwoGoal10.to0_7
#print axioms Strips11.M7Param.TwoGoal10.to0_8
#print axioms Strips11.M7Param.TwoGoal10.to0_9
#print axioms Strips11.M7Param.TwoGoal10.of0_1
#print axioms Strips11.M7Param.TwoGoal10.of0_2
#print axioms Strips11.M7Param.TwoGoal10.of0_3
#print axioms Strips11.M7Param.TwoGoal10.of0_4
#print axioms Strips11.M7Param.TwoGoal10.of0_5
#print axioms Strips11.M7Param.TwoGoal10.of0_6
#print axioms Strips11.M7Param.TwoGoal10.of0_7
#print axioms Strips11.M7Param.TwoGoal10.of0_8
#print axioms Strips11.M7Param.TwoGoal10.of0_9
#print axioms Strips11.M7Param.TwoGoal10.toZero
#print axioms Strips11.M7Param.TwoGoal10.ofZero
#print axioms Strips11.M7Param.TwoGoal10.oneClass
#print axioms Strips11.M7Param.p_six_ge_11
#print axioms Strips11.M7Param.p_eight_ge_18
#print axioms Strips11.M7Param.p_nine_ge_23
#print axioms Strips11.M7Param.p_ten_ge_28
#print axioms Strips11.M7Param.certified_values
#print axioms Strips11.M7Param.not_shortRunBound_const
#print axioms Strips11.M7Param.p_ten_gt_five_mul
#print axioms Strips11.M7Param.p_quarter_square
#print axioms Strips11.M7Param.collapse

-- Runs.lean
#print axioms Strips11.Runs.wB_eq
#print axioms Strips11.Runs.filter_wB
#print axioms Strips11.Runs.wB_eq_false
#print axioms Strips11.Runs.runs_flatten
#print axioms Strips11.Runs.mem_runs_imp
#print axioms Strips11.Runs.runs_ne_nil
#print axioms Strips11.Runs.exists_split_of_mem_runs
#print axioms Strips11.Runs.card_filter_eq_sum_runs
#print axioms Strips11.Runs.sum_map_length_le
#print axioms Strips11.Runs.card_filter_le_runs
#print axioms Strips11.Runs.length_le_sum_map_length
#print axioms Strips11.Runs.length_le_of_shortest_runs
#print axioms Strips11.Runs.minLen_le_of_runs
#print axioms Strips11.Runs.runs_length_eq_wcnt
#print axioms Strips11.Runs.length_le_runs_singleton
#print axioms Strips11.Runs.not_dep_of_unread
#print axioms Strips11.Runs.ranked_of_unread_brTask
#print axioms Strips11.Runs.minLen_le_sum_rank_of_unread
#print axioms Strips11.Runs.dropWhile_runs_head
#print axioms Strips11.Runs.headSlack_le_one
#print axioms Strips11.Runs.runs_length_le_add_headSlack
#print axioms Strips11.Runs.runs_length_le_succ_offCount
#print axioms Strips11.Runs.Ex4.mem_acts_cases
#print axioms Strips11.Runs.Ex4.goal_cases
#print axioms Strips11.Runs.Ex4.solves_imp_ok
#print axioms Strips11.Runs.Ex4.no_good_nil
#print axioms Strips11.Runs.Ex4.no_good_one
#print axioms Strips11.Runs.Ex4.no_good_two
#print axioms Strips11.Runs.Ex4.not_solves_short
#print axioms Strips11.Runs.Ex4.plan_solves
#print axioms Strips11.Runs.Ex4.solvable
#print axioms Strips11.Runs.Ex4.minLen_eq_three
#print axioms Strips11.Runs.Ex4.read_closed
#print axioms Strips11.Runs.Ex4.dep_cycle
#print axioms Strips11.Runs.Ex4.shortest_plan_two_runs
#print axioms Strips11.Runs.Ex4.shortest_plan_unique
#print axioms Strips11.Runs.Ex4.all_shortest_two_runs
#print axioms Strips11.Runs.Ex4.class_A_fails
#print axioms Strips11.Runs.minLen_le_of_one_run
#print axioms Strips11.Runs.minLen_le_of_no_run
#print axioms Strips11.Runs.length_le_of_feedback_vertex

-- S8Chain.lean
#print axioms Strips11.S8Chain.sat_at_index
#print axioms Strips11.S8Chain.run_take_eq_eff_val
#print axioms Strips11.S8Chain.pre_eq_eff_of_justR
#print axioms Strips11.S8Chain.chainStep_spec
#print axioms Strips11.S8Chain.chainVars_eq_ofFn
#print axioms Strips11.S8Chain.rIter_index_ge
#print axioms Strips11.S8Chain.chainStep_strictMono
#print axioms Strips11.S8Chain.chainStep_inj
#print axioms Strips11.S8Chain.fiber_chain_le_wcnt
#print axioms Strips11.S8Chain.lev_le_sum_wcnt
#print axioms Strips11.S8Chain.one_le_wcnt_of_mem_dedup
#print axioms Strips11.S8Chain.laps_le_sum_wcnt
#print axioms Strips11.S8Chain.eff_eq_iff
#print axioms Strips11.S8Chain.wcntV_eq_card
#print axioms Strips11.S8Chain.fiber_lit_le_wcntV
#print axioms Strips11.S8Chain.chain_lit_multiplicity
#print axioms Strips11.S8Chain.chainStep_succ_justR
#print axioms Strips11.S8Chain.chain_lit_walk
#print axioms Strips11.S8Chain.laps_add_card_le_sum_wcnt
#print axioms Strips11.S8Chain.polyPlans_of_chain_wcnt

-- SCC8.lean
#print axioms Strips11.SCC8.scc_closure
#print axioms Strips11.SCC8.cyc_pre
#print axioms Strips11.SCC8.cyc_eff
#print axioms Strips11.SCC8.cyc_all
#print axioms Strips11.SCC8.cyc_nodup
#print axioms Strips11.SCC8.cyc_in
#print axioms Strips11.SCC8.encv_lt
#print axioms Strips11.SCC8.rho_init
#print axioms Strips11.SCC8.rho_goal
#print axioms Strips11.SCC8.rho_step
#print axioms Strips11.SCC8.length_lower_aux
#print axioms Strips11.SCC8.plan_solves
#print axioms Strips11.SCC8.plan_len
#print axioms Strips11.SCC8.T_solvable
#print axioms Strips11.SCC8.T_minLen_le
#print axioms Strips11.SCC8.T_minLen_ge
#print axioms Strips11.SCC8.T_minLen
#print axioms Strips11.SCC8.T_goal_card

-- SCCReduction.lean
#print axioms Strips11.SCCRed.mem_anc
#print axioms Strips11.SCCRed.anc_card
#print axioms Strips11.SCCRed.anc_mono
#print axioms Strips11.SCCRed.anc_self
#print axioms Strips11.SCCRed.anc_eq_of_reach
#print axioms Strips11.SCCRed.reach_of_anc_eq
#print axioms Strips11.SCCRed.anc_eq_iff
#print axioms Strips11.SCCRed.wvar_mem_effVars
#print axioms Strips11.SCCRed.dep_wvar_justR
#print axioms Strips11.SCCRed.depReach_wvar_justR
#print axioms Strips11.SCCRed.anc_subset_rIter
#print axioms Strips11.SCCRed.rIter_chainStep
#print axioms Strips11.SCCRed.chainVars_eq
#print axioms Strips11.SCCRed.rIter_shift
#print axioms Strips11.SCCRed.chap_apply
#print axioms Strips11.SCCRed.chap_mono
#print axioms Strips11.SCCRed.chap_eq_of_le
#print axioms Strips11.SCCRed.chap_const_Icc
#print axioms Strips11.SCCRed.card_image_chap_le
#print axioms Strips11.SCCRed.runBoundFor_of_intraClassBound
#print axioms Strips11.SCCRed.shortRunBound_of_intraClassBound
#print axioms Strips11.SCCRed.runBoundFor_of_depth_le
#print axioms Strips11.SCCRed.fiber_card_le
#print axioms Strips11.SCCRed.lev_le_of_runBound
#print axioms Strips11.SCCRed.lev_le_of_intraClassBound
#print axioms Strips11.SCCRed.depth_le_of_runBound
#print axioms Strips11.SCCRed.depth_le_of_intraClassBound
#print axioms Strips11.SCCRed.isPoly_succ_mul
#print axioms Strips11.SCCRed.justDepth_le_of_shortRunBound
#print axioms Strips11.SCCRed.polyPlans_of_shortRunBound
#print axioms Strips11.SCCRed.shortRunBound_of_polyPlans
#print axioms Strips11.SCCRed.polyPlans_iff_shortRunBound
#print axioms Strips11.SCCRed.polyPlans_of_intraClassBound
#print axioms Strips11.SCCRed.minLen_le_of_shortRunBound
#print axioms Strips11.SCCRed.minLen_le_of_intraClassBound
#print axioms Strips11.SCCRed.lev_le_of_oneClass_runBound
#print axioms Strips11.SCCRed.depth_le_of_oneClass_runBound
#print axioms Strips11.SCCRed.oneClass_runBound_iff_depth
#print axioms Strips11.SCCRed.minLen_le_of_oneClass
#print axioms Strips11.SCCRed.chap_const_of_wvar_eq
#print axioms Strips11.SCCRed.sameClass_of_wvar_eq
#print axioms Strips11.SCCRed.justR_chainStep
#print axioms Strips11.SCCRed.anc_eq_one_of_acyclic
#print axioms Strips11.SCCRed.runBoundFor_one_of_acyclic
#print axioms Strips11.SCCRed.minLen_le_of_acyclic_via_reduction
#print axioms Strips11.SCCRed.dep_nx
#print axioms Strips11.SCCRed.nx_cycle
#print axioms Strips11.SCCRed.depReach_iter
#print axioms Strips11.SCCRed.path6_oneClass
#print axioms Strips11.SCCRed.runBound_at_six
#print axioms Strips11.SCCRed.not_shortRunBound_id
#print axioms Strips11.SCCRed.not_oneClass_minLen_le_sq

-- Sandwich.lean
#print axioms Strips11.Sandwich.justDepth_le_minLen
#print axioms Strips11.Sandwich.product_sandwich
#print axioms Strips11.Sandwich.minLen_eq_zero_of_goal_eq_empty
#print axioms Strips11.Sandwich.product_eq_minLen_of_goal_card_le_one
#print axioms Strips11.Sandwich.justDepth_eq_minLen_of_goal_card_eq_one
#print axioms Strips11.Sandwich.chainTask_goal_card
#print axioms Strips11.Sandwich.chainTask_minLen_pos
#print axioms Strips11.Sandwich.chainTask_product_eq
#print axioms Strips11.Sandwich.chainTask_justDepth
#print axioms Strips11.Sandwich.no_additive_improvement
#print axioms Strips11.Sandwich.minLen_le_of_product_le
#print axioms Strips11.Sandwich.product_le_of_minLen_le
#print axioms Strips11.Sandwich.product_route_equiv
#print axioms Strips11.Sandwich.polyDepth_of_polyPlans
#print axioms Strips11.Sandwich.polyPlans_iff_polyDepth
#print axioms Strips11.Sandwich.productRoute_iff_minLenRoute
#print axioms Strips11.Sandwich.ggoal_card
#print axioms Strips11.Sandwich.gateT_goal_card
#print axioms Strips11.Sandwich.gateT_product_sandwich
#print axioms Strips11.Sandwich.gateT_justDepth_lower
#print axioms Strips11.Sandwich.gateT_justDepth_linear
#print axioms Strips11.Sandwich.gateT_justDepth_upper

-- SegBound.lean
#print axioms Strips11.M9Seg.mem_wseg
#print axioms Strips11.M9Seg.run_var_of_forall
#print axioms Strips11.M9Seg.run_take_succ
#print axioms Strips11.M9Seg.run_take_invariant
#print axioms Strips11.M9Seg.segment_bound
#print axioms Strips11.M9Seg.minLen_exists_two_pow_written
#print axioms Strips11.M9Seg.minLen_le_two_pow_split
#print axioms Strips11.M9Seg.mem_acts_of_valid
#print axioms Strips11.M9Seg.minLen_le_two_pow_pred
#print axioms Strips11.M9Seg.minLen_le_two_pow_of_cut

-- SelfRank.lean
#print axioms Strips11.SelfRank.rankedSL_of_ranked
#print axioms Strips11.SelfRank.rho_lt_justR_sl
#print axioms Strips11.SelfRank.rho_add_le_rIter_sl
#print axioms Strips11.SelfRank.card_level_le_terminals_rank_sl
#print axioms Strips11.SelfRank.length_le_sum_rho_sl
#print axioms Strips11.SelfRank.minLen_le_sum_rank_sl
#print axioms Strips11.SelfRank.dep'_single
#print axioms Strips11.SelfRank.depReach'_trans
#print axioms Strips11.SelfRank.depReach'_refl
#print axioms Strips11.SelfRank.rhoStar'_def
#print axioms Strips11.SelfRank.dep'_no_cycle
#print axioms Strips11.SelfRank.rhoStar'_ranked
#print axioms Strips11.SelfRank.rankedSL_of_acyclicD'
#print axioms Strips11.SelfRank.acyclicD'_of_rankedSL
#print axioms Strips11.SelfRank.sum_rhoStar'_le
#print axioms Strips11.SelfRank.minLen_le_tri_of_no_selfCycle
#print axioms Strips11.SelfRank.minLen_le_tri_of_no_selfCycle'
#print axioms Strips11.SelfRank.minLen_le_tri_of_acyclic_sl
#print axioms Strips11.SelfRank.minLen_le_tri_of_acyclic_recovered
#print axioms Strips11.SelfRank.dep'_step
#print axioms Strips11.SelfRank.rIter_transGen_dep'
#print axioms Strips11.SelfRank.rIter_depReach'
#print axioms Strips11.SelfRank.rIter_get
#print axioms Strips11.SelfRank.no_repeat
#print axioms Strips11.SelfRank.chainVars_nodup_of_acyclicD'
#print axioms Strips11.SelfRank.laps_eq_zero_of_acyclicD'
#print axioms Strips11.SelfRank.lev_le_of_acyclicD'
#print axioms Strips11.SelfRank.depth_le_n_of_acyclicD'
#print axioms Strips11.SelfRank.length_le_n_sq_of_acyclicD'
#print axioms Strips11.SelfRank.minLen_le_n_sq_of_acyclicD'
#print axioms Strips11.SelfRank.sat_pre_take
#print axioms Strips11.SelfRank.run_take_succ_apply
#print axioms Strips11.SelfRank.run_take_succ_val
#print axioms Strips11.SelfRank.chain_val
#print axioms Strips11.SelfRank.chain_arc
#print axioms Strips11.SelfRank.chain_rank_lt
#print axioms Strips11.SelfRank.chain_rank_add
#print axioms Strips11.SelfRank.lev_le_of_copyRank
#print axioms Strips11.SelfRank.depth_le_of_copyRank
#print axioms Strips11.SelfRank.length_le_mul_of_copyRank
#print axioms Strips11.SelfRank.minLen_le_mul_of_copyRank
#print axioms Strips11.SelfRank.minLen_le_two_n_sq_of_copyRank
#print axioms Strips11.SelfRank.exists_plan_length_le_mul_of_copyRank
#print axioms Strips11.SelfRank.ex_selfLoop
#print axioms Strips11.SelfRank.ex_not_acyclicD
#print axioms Strips11.SelfRank.ex_dep'
#print axioms Strips11.SelfRank.ex_dep'_lt
#print axioms Strips11.SelfRank.ex_acyclicD'
#print axioms Strips11.SelfRank.ex_solves
#print axioms Strips11.SelfRank.ex_solvable
#print axioms Strips11.SelfRank.ex_bound

-- SelfReturn.lean
#print axioms Strips11.M12Sep.legal
#print axioms Strips11.M12Sep.goal
#print axioms Strips11.M12Sep.rets
#print axioms Strips11.M12Sep.selfs
#print axioms Strips11.M12Sep.excess
#print axioms Strips11.M12Sep.summary

-- Sens.lean
#print axioms Strips11.Witness.Sens.valid_goalSet
#print axioms Strips11.Witness.Sens.solves_goalSet_of_subset
#print axioms Strips11.Witness.Sens.minLen_goalSet_le
#print axioms Strips11.Witness.Sens.solves_goalSet_of_sat
#print axioms Strips11.Witness.Sens.solvable_goalSet
#print axioms Strips11.Witness.Sens.mem_fullGoal
#print axioms Strips11.Witness.Sens.mem_fullGoal_self
#print axioms Strips11.Witness.Sens.sat_fullGoal
#print axioms Strips11.Witness.Sens.flipState_self
#print axioms Strips11.Witness.Sens.flipState_of_ne
#print axioms Strips11.Witness.Sens.not_mem_fullGoal_flip
#print axioms Strips11.Witness.Sens.erase_subset_flip
#print axioms Strips11.Witness.Sens.state_eq_or_flip
#print axioms Strips11.Witness.Sens.minLen_erase_goal_le
#print axioms Strips11.Witness.Sens.minLen_erase_goal
#print axioms Strips11.Witness.Sens.increment_eq
#print axioms Strips11.Witness.Sens.exists_erase_minLen_le_succ_of_total
#print axioms Strips11.Witness.Sens.exists_restrictTask_le_succ_of_total

-- SharpChain.lean
#print axioms Strips11.M7Sharp.stepsTo_lt
#print axioms Strips11.M7Sharp.stepsTo_le
#print axioms Strips11.M7Sharp.stepsTo_iterate
#print axioms Strips11.M7Sharp.stepsTo_inj
#print axioms Strips11.M7Sharp.sum_stepsTo
#print axioms Strips11.M7Sharp.wcnt_le_add_stepsTo
#print axioms Strips11.M7Sharp.length_eq_sum_wcnt
#print axioms Strips11.M7Sharp.wcnt_eq_M2
#print axioms Strips11.M7Sharp.length_eq_sum_wcnt_M2
#print axioms Strips11.M7Sharp.sum_wcnt_agree
#print axioms Strips11.M7Sharp.length_le_sharp
#print axioms Strips11.M7Sharp.sharp_implies_old
#print axioms Strips11.M7Sharp.length_le_sharp_at
#print axioms Strips11.M7Sharp.minLen_le_sharp_at
#print axioms Strips11.M7Sharp.half_mul_two
#print axioms Strips11.M7Sharp.arith_two_key
#print axioms Strips11.M7Sharp.arith_one_key
#print axioms Strips11.M7Sharp.arith_two_doubled
#print axioms Strips11.M7Sharp.arith_one_doubled
#print axioms Strips11.M7Sharp.arith_two_form
#print axioms Strips11.M7Sharp.arith_one_form
#print axioms Strips11.M7Sharp.length_le_sharp_two
#print axioms Strips11.M7Sharp.length_le_sharp_one
#print axioms Strips11.M7Sharp.length_le_sharp_zero
#print axioms Strips11.M7Sharp.length_le_sharp_of_shortest_cheap
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_cheap
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_two
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_all_two
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_one
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_all_one
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_zero
#print axioms Strips11.M7Sharp.profile_four
#print axioms Strips11.M7Sharp.profile_six
#print axioms Strips11.M7Sharp.profile_eight
#print axioms Strips11.M7Sharp.minLen_eq_sharp_two_four
#print axioms Strips11.M7Sharp.minLen_eq_sharp_two_six
#print axioms Strips11.M7Sharp.minLen_eq_sharp_two_eight
#print axioms Strips11.M7Sharp.sharp_two_attained
#print axioms Strips11.M7Sharp.certified_values
#print axioms Strips11.M7Sharp.exists_one_false
#print axioms Strips11.M7Sharp.on_the_c2_boundary
#print axioms Strips11.M7Sharp.closed_forms_table
#print axioms Strips11.M7Sharp.stepsTo_check_three
#print axioms Strips11.M7Sharp.stepsTo_check_four
#print axioms Strips11.M7Sharp.stepsTo_check_five
#print axioms Strips11.M7Sharp.stepsTo_check_six
#print axioms Strips11.M7Sharp.stepsTo_check_seven
#print axioms Strips11.M7Sharp.stepsTo_check_eight
#print axioms Strips11.M7Sharp.record_table

-- SignedDep.lean
#print axioms Strips11.M4.exists_wrong_of_negCycle
#print axioms Strips11.M4.unsolvable_of_negCycle
#print axioms Strips11.M4.allWrong_of_posCycle
#print axioms Strips11.M4.unsolvable_of_posCycle
#print axioms Strips11.M4.no_fixedFree_fin1
#print axioms Strips11.M4.swap2_ne
#print axioms Strips11.M4.T2_negProd
#print axioms Strips11.M4.T2_init_eq
#print axioms Strips11.M4.T2_goal
#print axioms Strips11.M4.T2_unsolvable
#print axioms Strips11.M4.T2_posDigraph_empty
#print axioms Strips11.M4.posAcyclic_not_sufficient
#print axioms Strips11.M4.T2_dimension_minimal
#print axioms Strips11.M4.T2p_posProd
#print axioms Strips11.M4.T2p_init_eq
#print axioms Strips11.M4.T2p_goal
#print axioms Strips11.M4.T2p_unsolvable
#print axioms Strips11.M4.Tmix_run
#print axioms Strips11.M4.Tmix_solvable

-- SingleEffect.lean
#print axioms Strips11.M1C2.append_cons_append
#print axioms Strips11.M1C2.wcnt_le_one_of_noOpFree
#print axioms Strips11.M1C2.exists_shortest_chain_noop
#print axioms Strips11.M1C2.minLen_le_sq_of_constEffect
#print axioms Strips11.M1C2.exists_plan_le_sq_of_constEffect

-- SingleGoal.lean
#print axioms Strips11.Witness.reachSet_zero_eq_image
#print axioms Strips11.Witness.reachSet_zero_card
#print axioms Strips11.Witness.reachSet_card_lt_succ
#print axioms Strips11.Witness.reachSet_card_ge
#print axioms Strips11.Witness.reachSet_stable_of_eq
#print axioms Strips11.Witness.reachSet_stabilises_card
#print axioms Strips11.Witness.reachSet_le_card
#print axioms Strips11.Witness.minLen_le_card_of_goal_card_le_one
#print axioms Strips11.Witness.chainTask2_solves
#print axioms Strips11.Witness.chainTask3_solves
#print axioms Strips11.Witness.chainTask2_minLen
#print axioms Strips11.Witness.chainTask3_minLen

-- SingleSCC6.lean
#print axioms Strips11.SingleSCC6.encv_lt
#print axioms Strips11.SingleSCC6.rho_init
#print axioms Strips11.SingleSCC6.rho_goal
#print axioms Strips11.SingleSCC6.rho_step
#print axioms Strips11.SingleSCC6.length_lower_aux
#print axioms Strips11.SingleSCC6.plan_solves
#print axioms Strips11.SingleSCC6.plan_len
#print axioms Strips11.SingleSCC6.T_solvable
#print axioms Strips11.SingleSCC6.T_minLen_le
#print axioms Strips11.SingleSCC6.T_minLen_ge
#print axioms Strips11.SingleSCC6.T_minLen
#print axioms Strips11.SingleSCC6.T_goal_card
#print axioms Strips11.SingleSCC6.T_litSC
#print axioms Strips11.SingleSCC6.not_singleSCC_35
#print axioms Strips11.SingleSCC6.single_scc_gap

-- Spread6.lean
#print axioms Strips11.Spread6.satT_goal_eq
#print axioms Strips11.Spread6.satT_D_eq
#print axioms Strips11.Spread6.satT_init_eq
#print axioms Strips11.Spread6.satT_solves
#print axioms Strips11.Spread6.satT_minLen_le
#print axioms Strips11.Spread6.ringT5_minLen
#print axioms Strips11.Spread6.licence_spread
#print axioms Strips11.Spread6.minLen_not_function_of_D

-- SrcChain.lean
#print axioms Strips11.SrcChain.wcnt_eq_countP
#print axioms Strips11.SrcChain.length_eq_sum_wcnt
#print axioms Strips11.SrcChain.pred_succ
#print axioms Strips11.SrcChain.succ_pred
#print axioms Strips11.SrcChain.pred_injective
#print axioms Strips11.SrcChain.pred_cycle
#print axioms Strips11.SrcChain.chain_le
#print axioms Strips11.SrcChain.wcnt_iterate_g
#print axioms Strips11.SrcChain.length_le_of_chain_g
#print axioms Strips11.SrcChain.exists_shortest_chain_srcMap
#print axioms Strips11.SrcChain.minLen_le_srcMap_of_chain
#print axioms Strips11.SrcChain.exists_shortest_le_srcMap
#print axioms Strips11.SrcChain.closedTrack_srcMap
#print axioms Strips11.SrcChain.closedTrack_noSelf
#print axioms Strips11.SrcChain.closedTrack_srcCycle
#print axioms Strips11.SrcChain.closedTrack_minLen_le_of_chain
#print axioms Strips11.SrcChain.exists_wcnt_le_two_of_length_lt
#print axioms Strips11.SrcChain.c2_of_c2_big
#print axioms Strips11.SrcChain.gateT_mem_srcChain

-- SufCross.lean
#print axioms Strips11.M10S.suf_false_of
#print axioms Strips11.M10S.suf_true_of_not
#print axioms Strips11.M10S.suf_all_ones
#print axioms Strips11.M10S.suf_inj
#print axioms Strips11.M10S.suf_step_true_lt
#print axioms Strips11.M10S.suf_step_true_eq
#print axioms Strips11.M10S.suf_step_false_ge
#print axioms Strips11.M10S.suf_step_false_eq
#print axioms Strips11.M10S.suf_step
#print axioms Strips11.M10S.suf_chain
#print axioms Strips11.M10S.goal_not_suf
#print axioms Strips11.M10S.first_suf_zero
#print axioms Strips11.M10S.valid_append_right
#print axioms Strips11.M10S.length_ge_of_all_ones
#print axioms Strips11.M10S.minLen_two_ge

-- Sum2.lean
#print axioms Strips11.SumTask.minLen_spec
#print axioms Strips11.SumTask.minLen_le
#print axioms Strips11.SumTask.minLen_eq_zero_of_not_solvable
#print axioms Strips11.SumTask.litInl_injective
#print axioms Strips11.SumTask.litInr_injective
#print axioms Strips11.SumTask.actInl_injective
#print axioms Strips11.SumTask.actInr_injective
#print axioms Strips11.SumTask.projL_apply
#print axioms Strips11.SumTask.projR_apply
#print axioms Strips11.SumTask.sat_litInl
#print axioms Strips11.SumTask.sat_litInr
#print axioms Strips11.SumTask.step_actInl
#print axioms Strips11.SumTask.step_actInr
#print axioms Strips11.SumTask.projL_step_actInr
#print axioms Strips11.SumTask.projR_step_actInl
#print axioms Strips11.SumTask.run_map_actInl
#print axioms Strips11.SumTask.run_map_actInr
#print axioms Strips11.SumTask.sum_init_inl
#print axioms Strips11.SumTask.sum_init_inr
#print axioms Strips11.SumTask.mem_goal_sum_left
#print axioms Strips11.SumTask.mem_goal_sum_right
#print axioms Strips11.SumTask.mem_acts_sum
#print axioms Strips11.SumTask.splitL_nil
#print axioms Strips11.SumTask.splitR_nil
#print axioms Strips11.SumTask.splitL_actInr
#print axioms Strips11.SumTask.splitR_actInl
#print axioms Strips11.SumTask.splitL_actInl
#print axioms Strips11.SumTask.splitR_actInr
#print axioms Strips11.SumTask.splitL_map_actInl
#print axioms Strips11.SumTask.splitR_map_actInl
#print axioms Strips11.SumTask.splitR_map_actInr
#print axioms Strips11.SumTask.splitL_map_actInr
#print axioms Strips11.SumTask.exists_actInl_of_isL
#print axioms Strips11.SumTask.exists_actInr_of_not_isL
#print axioms Strips11.SumTask.length_split
#print axioms Strips11.SumTask.run_append
#print axioms Strips11.SumTask.valid_append
#print axioms Strips11.SumTask.valid_mem
#print axioms Strips11.SumTask.actInl_ne_actInr
#print axioms Strips11.SumTask.actInl_mem_iff
#print axioms Strips11.SumTask.actInr_mem_iff
#print axioms Strips11.SumTask.sat_actInl_pre
#print axioms Strips11.SumTask.sat_actInr_pre
#print axioms Strips11.SumTask.projL_init
#print axioms Strips11.SumTask.projR_init
#print axioms Strips11.SumTask.projL_run_map_actInr
#print axioms Strips11.SumTask.projR_run_map_actInl
#print axioms Strips11.SumTask.projL_run_split
#print axioms Strips11.SumTask.projR_run_split
#print axioms Strips11.SumTask.valid_splitL
#print axioms Strips11.SumTask.valid_splitR
#print axioms Strips11.SumTask.solves_splitL
#print axioms Strips11.SumTask.solves_splitR
#print axioms Strips11.SumTask.valid_map_actInl
#print axioms Strips11.SumTask.valid_map_actInr
#print axioms Strips11.SumTask.mem_goal_sum
#print axioms Strips11.SumTask.solves_concat
#print axioms Strips11.SumTask.minLen_sum
#print axioms Strips11.SumTask.minLen_sum_left
#print axioms Strips11.SumTask.minLen_sum_self

-- TG.lean
#print axioms Strips11.Cfg.set_apply_same
#print axioms Strips11.Cfg.set_apply_of_ne
#print axioms Strips11.Cfg.clear_apply_same
#print axioms Strips11.Cfg.clear_apply_of_ne
#print axioms Strips11.Cfg.holds_set
#print axioms Strips11.Cfg.not_holds_twin
#print axioms Strips11.Cfg.agrees_set
#print axioms Strips11.Cfg.agrees_clear_set
#print axioms Strips11.Cfg.agrees_of_agrees_step
#print axioms Strips11.regress_of_holds
#print axioms Strips11.regress_of_not_holds
#print axioms Strips11.regress_holds_pre
#print axioms Strips11.regress_eff_free
#print axioms Strips11.move_back_same
#print axioms Strips11.move_back_free
#print axioms Strips11.split_back
#print axioms Strips11.agrees_regress
#print axioms Strips11.tgStep_regress
#print axioms Strips11.regressAll_nil
#print axioms Strips11.regressAll_cons_of_holds
#print axioms Strips11.regressAll_cons_of_not_holds
#print axioms Strips11.regressAll_snd_length
#print axioms Strips11.tgRun_regressAll
#print axioms Strips11.goalCfg_spec
#print axioms Strips11.goalCfg_agrees
#print axioms Strips11.isGoal_goalCfg
#print axioms Strips11.exists_tgRun_of_solves
#print axioms Strips11.solves_of_tgRun
#print axioms Strips11.solvable_iff_tgRun
#print axioms Strips11.exists_plan_le_iff_exists_run_le

-- TargetForm.lean
#print axioms Strips11.Witness.isRelocB_compAct
#print axioms Strips11.Witness.countP_map_compAct
#print axioms Strips11.Witness.relocCount_map_compAct
#print axioms Strips11.Witness.holeBound_of_zeroInit
#print axioms Strips11.Witness.holeBound_iff_zeroInit
#print axioms Strips11.Witness.holeBound_iff_canonical
#print axioms Strips11.Witness.holeBound_one_normalForm
#print axioms Strips11.Witness.relocGoalBound_of_zeroInit
#print axioms Strips11.Witness.relocGoalBound_iff_zeroInit
#print axioms Strips11.Witness.holeBound_one_of_totalGoalBound_sq
#print axioms Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one
#print axioms Strips11.Witness.constant_sandwich

-- TentProfile.lean
#print axioms Strips11.TentProfile.bw_nil
#print axioms Strips11.TentProfile.bw_cons
#print axioms Strips11.TentProfile.bw_single
#print axioms Strips11.TentProfile.bw_append
#print axioms Strips11.TentProfile.fin_eq_iff
#print axioms Strips11.TentProfile.ite_fin_eq
#print axioms Strips11.TentProfile.upChain_succ
#print axioms Strips11.TentProfile.upChain_effect
#print axioms Strips11.TentProfile.bw_upChain
#print axioms Strips11.TentProfile.dnChain_succ
#print axioms Strips11.TentProfile.dnChain_effect
#print axioms Strips11.TentProfile.bw_dnChain
#print axioms Strips11.TentProfile.bw_roundAj
#print axioms Strips11.TentProfile.bw_roundBj
#print axioms Strips11.TentProfile.bw_roundBj'
#print axioms Strips11.TentProfile.bw_roundB0
#print axioms Strips11.TentProfile.min_succ_add
#print axioms Strips11.TentProfile.tent_arith_aux
#print axioms Strips11.TentProfile.tent_arith
#print axioms Strips11.TentProfile.bw_stages
#print axioms Strips11.TentProfile.bw_tailPlan
#print axioms Strips11.TentProfile.tent_attained
#print axioms Strips11.TentProfile.tent_sharp

-- TokWalk.lean
#print axioms Strips11.TokWalk.justL_eq_none_iff
#print axioms Strips11.TokWalk.justL_eq_none_iff_justR
#print axioms Strips11.TokWalk.justL_spec
#print axioms Strips11.TokWalk.justL_inj
#print axioms Strips11.TokWalk.tIter_zero
#print axioms Strips11.TokWalk.tIter_succ
#print axioms Strips11.TokWalk.tIter_one
#print axioms Strips11.TokWalk.tIter_add
#print axioms Strips11.TokWalk.tIter_add_one
#print axioms Strips11.TokWalk.tIter_le
#print axioms Strips11.TokWalk.exists_tIter_none
#print axioms Strips11.TokWalk.tlev_spec
#print axioms Strips11.TokWalk.tlev_min
#print axioms Strips11.TokWalk.tlev_pos
#print axioms Strips11.TokWalk.tlev_succ
#print axioms Strips11.TokWalk.exists_term_iter
#print axioms Strips11.TokWalk.tIter_inj
#print axioms Strips11.TokWalk.tlev_le_succ_none
#print axioms Strips11.TokWalk.lt_tlev_of_tIter
#print axioms Strips11.TokWalk.mem_heads
#print axioms Strips11.TokWalk.tIter_head_unique
#print axioms Strips11.TokWalk.sum_tlev_heads
#print axioms Strips11.TokWalk.length_le_heads_mul
#print axioms Strips11.TokWalk.card_heads_eq_card_tails
#print axioms Strips11.TokWalk.heads_card_le
#print axioms Strips11.TokWalk.length_le_n_mul_of_tlev
#print axioms Strips11.TokWalk.step_congr_off'
#print axioms Strips11.TokWalk.run_congr_off'
#print axioms Strips11.TokWalk.valid_of_agree_off'
#print axioms Strips11.TokWalk.solves_drop_overwritten_write
#print axioms Strips11.TokWalk.noDeadWrite_of_shortest
#print axioms Strips11.TokWalk.polyPlans_of_tokWalk
#print axioms Strips11.TokWalk.polyPlans_of_tokWalk_poly

-- TotalGoal.lean
#print axioms Strips11.Witness.padTask_goal
#print axioms Strips11.Witness.card_padTask
#print axioms Strips11.Witness.padTask_solves_iff
#print axioms Strips11.Witness.solves_of_padTask
#print axioms Strips11.Witness.exists_totalGoal_minLen_eq
#print axioms Strips11.Witness.partialGoalBound_of_holeBound
#print axioms Strips11.Witness.polyPlans_of_totalGoalBound
#print axioms Strips11.Witness.goal_card_le_of_solvable
#print axioms Strips11.Witness.isPoly_succ
#print axioms Strips11.Witness.polyPlans_of_partialGoalBound
#print axioms Strips11.Witness.totalGoalBound_of_polyPlans
#print axioms Strips11.Witness.partialGoalBound_of_polyPlans
#print axioms Strips11.Witness.polyPlans_iff_totalGoalBound
#print axioms Strips11.Witness.polyPlans_iff_partialGoalBound
#print axioms Strips11.Witness.inNP_of_totalGoalBound
#print axioms Strips11.Witness.inNP_of_partialGoalBound
#print axioms Strips11.Witness.isPoly_add_id
#print axioms Strips11.Witness.polyPlans_of_totalGoalPeelRelocPoly
#print axioms Strips11.Witness.totalGoalPeelRelocPoly_of_polyPlans
#print axioms Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly

-- TransportChain.lean
#print axioms Strips11.M8T.eq_not_of_ne
#print axioms Strips11.M8T.difF_le_one
#print axioms Strips11.M8T.difF_of_eq
#print axioms Strips11.M8T.difF_of_ne
#print axioms Strips11.M8T.difF_id_eq_dif
#print axioms Strips11.M8T.step_difF
#print axioms Strips11.M8T.pair_aux
#print axioms Strips11.M8T.count_pair
#print axioms Strips11.M8T.chain_bound
#print axioms Strips11.M8T.minLen_chain_lower
#print axioms Strips11.M8T.transport_chain_cap
#print axioms Strips11.M8T.ringT_guard
#print axioms Strips11.M8T.ringT_lower_transport
#print axioms Strips11.M8T.parT_eq_tgt
#print axioms Strips11.M8T.flipT_init
#print axioms Strips11.M8T.flipT_goal_mem
#print axioms Strips11.M8T.flipT_guard
#print axioms Strips11.M8T.flipT_no_copy
#print axioms Strips11.M8T.flipT_writer_mem
#print axioms Strips11.M8T.flipT_writer_eff
#print axioms Strips11.M8T.flipT_not_chainCount
#print axioms Strips11.M8T.flipT_init_alt
#print axioms Strips11.M8T.flipT_solvable
#print axioms Strips11.M8T.flipT_lower
#print axioms Strips11.M8T.flipT_minLen
#print axioms Strips11.M8T.run_eq_const
#print axioms Strips11.M8T.bool_const_of_not_inj
#print axioms Strips11.M8T.bool_endomap_cases
#print axioms Strips11.M8T.transport_injective
#print axioms Strips11.M8T.transport_cases
#print axioms Strips11.M8T.dep_twist
#print axioms Strips11.M8T.depReach_twist
#print axioms Strips11.M8T.effVars_twist
#print axioms Strips11.M8T.flipT_oneClass
#print axioms Strips11.M8T.ceiling_below_closedTrack
#print axioms Strips11.M8T.no_transport_chain_sharp_closedTrack8
#print axioms Strips11.M8T.N4_no_guard
#print axioms Strips11.M8T.rings_guard_everywhere

-- TwoGate.lean
#print axioms Strips11.M3TG.step_of_ne
#print axioms Strips11.M3TG.step_of_eq
#print axioms Strips11.M3TG.wr_pos
#print axioms Strips11.M3TG.wr_zero
#print axioms Strips11.M3TG.match_of_step_other
#print axioms Strips11.M3TG.inv_step
#print axioms Strips11.M3TG.inv_run
#print axioms Strips11.M3TG.wcnt_succ_le_wcnt_add_one
#print axioms Strips11.M3TG.sum_two_mul_le_head
#print axioms Strips11.M3TG.head_le_of_mem
#print axioms Strips11.M3TG.sum_le_lip
#print axioms Strips11.M3TG.two_arc_arith
#print axioms Strips11.M3TG.minLen_le_two_arcs
#print axioms Strips11.M3TG.minLen_le_one_arc
#print axioms Strips11.M3TG.step_of_arc
#print axioms Strips11.M3TG.minLen_le_two_gate_arcs
#print axioms Strips11.M3TG.minLen_le_two_runs
#print axioms Strips11.M3TG.step_back_of_arc
#print axioms Strips11.M3TG.minLen_le_two_gate_runs
#print axioms Strips11.M3TG.check_two_gate
#print axioms Strips11.M3TG.check_one_gate
#print axioms Strips11.M3TG.check_profile
#print axioms Strips11.M3TG.check_one_gate_le
#print axioms Strips11.M3TG.Sharp6.closedTrack_T
#print axioms Strips11.M3TG.Sharp6.not_functional_zero
#print axioms Strips11.M3TG.Sharp6.not_functional_one
#print axioms Strips11.M3TG.Sharp6.encv_lt
#print axioms Strips11.M3TG.Sharp6.rho_init
#print axioms Strips11.M3TG.Sharp6.rho_goal
#print axioms Strips11.M3TG.Sharp6.rho_step
#print axioms Strips11.M3TG.Sharp6.length_lower_aux
#print axioms Strips11.M3TG.Sharp6.plan_valid
#print axioms Strips11.M3TG.Sharp6.plan_goal
#print axioms Strips11.M3TG.Sharp6.plan_solves
#print axioms Strips11.M3TG.Sharp6.plan_len
#print axioms Strips11.M3TG.Sharp6.T_solvable
#print axioms Strips11.M3TG.Sharp6.T_minLen_le
#print axioms Strips11.M3TG.Sharp6.T_minLen_ge
#print axioms Strips11.M3TG.Sharp6.T_minLen
#print axioms Strips11.M3TG.Sharp6.T_minLen_eq_bound

-- TwoGoal10.lean
#print axioms Strips11.TwoGoal10.rho_init
#print axioms Strips11.TwoGoal10.rho_goal
#print axioms Strips11.TwoGoal10.rho_step_0
#print axioms Strips11.TwoGoal10.rho_step_1
#print axioms Strips11.TwoGoal10.rho_step_2
#print axioms Strips11.TwoGoal10.rho_step_3
#print axioms Strips11.TwoGoal10.rho_step
#print axioms Strips11.TwoGoal10.length_lower_aux
#print axioms Strips11.TwoGoal10.plan_solves
#print axioms Strips11.TwoGoal10.plan_len
#print axioms Strips11.TwoGoal10.T_solvable
#print axioms Strips11.TwoGoal10.T_minLen_le
#print axioms Strips11.TwoGoal10.T_minLen_ge
#print axioms Strips11.TwoGoal10.T_minLen
#print axioms Strips11.TwoGoal10.T_goal_card
#print axioms Strips11.TwoGoal10.T_n
#print axioms Strips11.TwoGoal10.T_minLen_eq_tri
#print axioms Strips11.TwoGoal10.T_gt_half_square

-- TwoGoal8.lean
#print axioms Strips11.TwoGoal8.encv_lt
#print axioms Strips11.TwoGoal8.rho_init
#print axioms Strips11.TwoGoal8.rho_goal
#print axioms Strips11.TwoGoal8.rho_step
#print axioms Strips11.TwoGoal8.length_lower_aux
#print axioms Strips11.TwoGoal8.plan_solves
#print axioms Strips11.TwoGoal8.plan_len
#print axioms Strips11.TwoGoal8.T_solvable
#print axioms Strips11.TwoGoal8.T_minLen_le
#print axioms Strips11.TwoGoal8.T_minLen_ge
#print axioms Strips11.TwoGoal8.T_minLen
#print axioms Strips11.TwoGoal8.T_goal_card
#print axioms Strips11.TwoGoal8.T_n

-- TwoGoal8b.lean
#print axioms Strips11.TwoGoal8b.encv_lt
#print axioms Strips11.TwoGoal8b.rho_init
#print axioms Strips11.TwoGoal8b.rho_goal
#print axioms Strips11.TwoGoal8b.rho_step
#print axioms Strips11.TwoGoal8b.length_lower_aux
#print axioms Strips11.TwoGoal8b.plan_solves
#print axioms Strips11.TwoGoal8b.plan_len
#print axioms Strips11.TwoGoal8b.T_solvable
#print axioms Strips11.TwoGoal8b.T_minLen_le
#print axioms Strips11.TwoGoal8b.T_minLen_ge
#print axioms Strips11.TwoGoal8b.T_minLen
#print axioms Strips11.TwoGoal8b.T_goal_card
#print axioms Strips11.TwoGoal8b.T_n

-- TwoGoal9.lean
#print axioms Strips11.TwoGoal9.rho_init
#print axioms Strips11.TwoGoal9.rho_goal
#print axioms Strips11.TwoGoal9.rho_step
#print axioms Strips11.TwoGoal9.length_lower_aux
#print axioms Strips11.TwoGoal9.plan_solves
#print axioms Strips11.TwoGoal9.plan_len
#print axioms Strips11.TwoGoal9.T_solvable
#print axioms Strips11.TwoGoal9.T_minLen_le
#print axioms Strips11.TwoGoal9.T_minLen_ge
#print axioms Strips11.TwoGoal9.T_minLen
#print axioms Strips11.TwoGoal9.T_goal_card
#print axioms Strips11.TwoGoal9.T_n
#print axioms Strips11.TwoGoal9.T_minLen_eq_tri
#print axioms Strips11.TwoGoal9.T_gt_half_square

-- TwoGoalAll.lean
#print axioms Strips11.TwoGoalAll.St.mono
#print axioms Strips11.TwoGoalAll.run_append'
#print axioms Strips11.TwoGoalAll.step_eff'
#print axioms Strips11.TwoGoalAll.step_other'
#print axioms Strips11.TwoGoalAll.step_of_eq
#print axioms Strips11.TwoGoalAll.step_of_ne
#print axioms Strips11.TwoGoalAll.validP_append
#print axioms Strips11.TwoGoalAll.task_valid_of_validP
#print axioms Strips11.TwoGoalAll.upChain_run
#print axioms Strips11.TwoGoalAll.dnChain_run
#print axioms Strips11.TwoGoalAll.length_upChain
#print axioms Strips11.TwoGoalAll.length_dnChain
#print axioms Strips11.TwoGoalAll.St.false_of_lt
#print axioms Strips11.TwoGoalAll.St.true_of_le
#print axioms Strips11.TwoGoalAll.St.false_of_lt'
#print axioms Strips11.TwoGoalAll.length_roundA0
#print axioms Strips11.TwoGoalAll.length_roundAj
#print axioms Strips11.TwoGoalAll.length_roundBj
#print axioms Strips11.TwoGoalAll.length_roundBj'
#print axioms Strips11.TwoGoalAll.length_roundB0
#print axioms Strips11.TwoGoalAll.roundA0_run
#print axioms Strips11.TwoGoalAll.roundB0_run
#print axioms Strips11.TwoGoalAll.roundAj_run
#print axioms Strips11.TwoGoalAll.roundBj_run
#print axioms Strips11.TwoGoalAll.roundBj'_run
#print axioms Strips11.TwoGoalAll.stages_run
#print axioms Strips11.TwoGoalAll.init_St
#print axioms Strips11.TwoGoalAll.plan_run
#print axioms Strips11.TwoGoalAll.goal_card
#print axioms Strips11.TwoGoalAll.plan_solves
#print axioms Strips11.TwoGoalAll.plan_minLen_le
#print axioms Strips11.TwoGoalAll.plan_solves_all
#print axioms Strips11.TwoGoalAll.length_stages_z
#print axioms Strips11.TwoGoalAll.length_plan_z
#print axioms Strips11.TwoGoalAll.plan_length_two
#print axioms Strips11.TwoGoalAll.minLen_le_tri
#print axioms Strips11.TwoGoalAll.plan_length

-- TwoGoalAssemble.lean
#print axioms Strips11.M4A.StartTask_init
#print axioms Strips11.M4A.StartTask_goal
#print axioms Strips11.M4A.StartTask_acts
#print axioms Strips11.M4A.StartTask_valid_iff
#print axioms Strips11.M4A.Dist_allOnes
#print axioms Strips11.M4A.solvable_allOnes
#print axioms Strips11.M4A.sufZero_apply
#print axioms Strips11.M4A.zState_apply
#print axioms Strips11.M4A.suf_sufZero
#print axioms Strips11.M4A.eq_sufZero_of_suf
#print axioms Strips11.M4A.Dist_le_length
#print axioms Strips11.M4A.solves_suffix
#print axioms Strips11.M4A.Dist_le_suffix
#print axioms Strips11.M4A.Dist_ge_of_cross
#print axioms Strips11.M4A.cross_sufZero
#print axioms Strips11.M4A.dist_allOnes_ge
#print axioms Strips11.M4A.solvable_sufZero
#print axioms Strips11.M4A.even_mul_pred
#print axioms Strips11.M4A.tri_three_legs
#print axioms Strips11.M4A.tri3_split
#print axioms Strips11.M4A.leg2_of_cut
#print axioms Strips11.M4A.dist_chain
#print axioms Strips11.M4A.tail_ge
#print axioms Strips11.M4A.two_goal_law
#print axioms Strips11.M4A.tail_ge_of_shift
#print axioms Strips11.M4A.eq_zState_of
#print axioms Strips11.M4A.one_le_Dist_of_not_goal
#print axioms Strips11.M4A.leg2_of_cut_T
#print axioms Strips11.M4A.leg2_of_cut_state
#print axioms Strips11.M4A.shift_of_projection
#print axioms Strips11.M4A.minLen_T_ge_three
#print axioms Strips11.M4A.minLen_T_ge_three_mul
#print axioms Strips11.M4A.tail_ge_of_legs12
#print axioms Strips11.M4A.two_goal_law_of_legs12
#print axioms Strips11.M4A.minLen_Tail_eq
#print axioms Strips11.M4A.minLen_Tail_eq_of_legs12

-- TwoGoalBlocks.lean
#print axioms Strips11.TwoGoalBlocks.exT_goal_card
#print axioms Strips11.TwoGoalBlocks.encv_lt
#print axioms Strips11.TwoGoalBlocks.rho_init
#print axioms Strips11.TwoGoalBlocks.rho_goal
#print axioms Strips11.TwoGoalBlocks.rho_step
#print axioms Strips11.TwoGoalBlocks.length_lower_aux
#print axioms Strips11.TwoGoalBlocks.exT_plan_valid
#print axioms Strips11.TwoGoalBlocks.exT_plan_goal
#print axioms Strips11.TwoGoalBlocks.exT_plan_solves
#print axioms Strips11.TwoGoalBlocks.exT_solvable
#print axioms Strips11.TwoGoalBlocks.exT_minLen_le
#print axioms Strips11.TwoGoalBlocks.exT_minLen_ge
#print axioms Strips11.TwoGoalBlocks.exT_minLen
#print axioms Strips11.TwoGoalBlocks.exT_no_write_other
#print axioms Strips11.TwoGoalBlocks.exT_lastBlock
#print axioms Strips11.TwoGoalBlocks.block_B1_bound_false
#print axioms Strips11.TwoGoalBlocks.block_B1_bound_false'
#print axioms Strips11.TwoGoalBlocks.exT_k_is_one
#print axioms Strips11.TwoGoalBlocks.exists_free_var
#print axioms Strips11.TwoGoalBlocks.minLen_le_six_of_two_goal_states
#print axioms Strips11.TwoGoalBlocks.two_goal_three_le_six
#print axioms Strips11.TwoGoalBlocks.tri_goal_card
#print axioms Strips11.TwoGoalBlocks.tri_plan_valid
#print axioms Strips11.TwoGoalBlocks.tri_plan_goal
#print axioms Strips11.TwoGoalBlocks.tri_plan_solves
#print axioms Strips11.TwoGoalBlocks.triRho_init
#print axioms Strips11.TwoGoalBlocks.triRho_goal
#print axioms Strips11.TwoGoalBlocks.triRho_step
#print axioms Strips11.TwoGoalBlocks.tri_length_lower
#print axioms Strips11.TwoGoalBlocks.triT_minLen_le
#print axioms Strips11.TwoGoalBlocks.triT_minLen_ge
#print axioms Strips11.TwoGoalBlocks.triT_minLen
#print axioms Strips11.TwoGoalBlocks.two_goal_classMax_three

-- TwoGoalCap.lean
#print axioms Strips11.M6Cap.chainFrom_append
#print axioms Strips11.M6Cap.litPotential_le_chain
#print axioms Strips11.M6Cap.litPotential_le_chainLen
#print axioms Strips11.M6Cap.up_mem_upChain
#print axioms Strips11.M6Cap.up_mem_plan
#print axioms Strips11.M6Cap.seedUp_mem_plan
#print axioms Strips11.M6Cap.cap
#print axioms Strips11.M6Cap.cap_goal
#print axioms Strips11.M6Cap.rho0_step_of_OK
#print axioms Strips11.M6Cap.OK_up
#print axioms Strips11.M6Cap.OK_seedUp
#print axioms Strips11.M6Cap.OK_jumpUp
#print axioms Strips11.M6Cap.OK_dn
#print axioms Strips11.M6Cap.OK_seedDn
#print axioms Strips11.M6Cap.OK_jumpDn
#print axioms Strips11.M6Cap.OK_upChain
#print axioms Strips11.M6Cap.OK_dnChain
#print axioms Strips11.M6Cap.OK_roundA0
#print axioms Strips11.M6Cap.OK_roundB0
#print axioms Strips11.M6Cap.OK_roundAj
#print axioms Strips11.M6Cap.OK_roundBj
#print axioms Strips11.M6Cap.OK_roundBj'
#print axioms Strips11.M6Cap.OK_stages
#print axioms Strips11.M6Cap.rho0_step
#print axioms Strips11.M6Cap.rho0_van
#print axioms Strips11.M6Cap.cap_attained
#print axioms Strips11.M6Cap.goal_mem
#print axioms Strips11.M6Cap.minLen_ge
#print axioms Strips11.M6Cap.window
#print axioms Strips11.M6Cap.no_litPotential_tri

-- TwoGoalCount.lean
#print axioms Strips11.M6Count.ones_cons
#print axioms Strips11.M6Count.zeros_cons
#print axioms Strips11.M6Count.ones_add_zeros
#print axioms Strips11.M6Count.sum_counts
#print axioms Strips11.M6Count.minLen_ge_of_counts

-- TwoGoalFinite.lean
#print axioms Strips11.TwoGoalFinite.N4.hn
#print axioms Strips11.TwoGoalFinite.N4.rho_goal
#print axioms Strips11.TwoGoalFinite.N4.rho_step_aux
#print axioms Strips11.TwoGoalFinite.N4.rho_step
#print axioms Strips11.TwoGoalFinite.N4.length_lower_aux
#print axioms Strips11.TwoGoalFinite.N4.rho_init
#print axioms Strips11.TwoGoalFinite.N4.minLen_ge
#print axioms Strips11.TwoGoalFinite.N4.minLen_T
#print axioms Strips11.TwoGoalFinite.N4.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N4.no_short_plan
#print axioms Strips11.TwoGoalFinite.N4.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N4.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N4.tail_law
#print axioms Strips11.TwoGoalFinite.N4.rho_suf0
#print axioms Strips11.TwoGoalFinite.N4.rho_z
#print axioms Strips11.TwoGoalFinite.N4.lower_suf0
#print axioms Strips11.TwoGoalFinite.N4.lower_z
#print axioms Strips11.TwoGoalFinite.N5.hn
#print axioms Strips11.TwoGoalFinite.N5.rho_goal
#print axioms Strips11.TwoGoalFinite.N5.rho_step_aux
#print axioms Strips11.TwoGoalFinite.N5.rho_step
#print axioms Strips11.TwoGoalFinite.N5.length_lower_aux
#print axioms Strips11.TwoGoalFinite.N5.rho_init
#print axioms Strips11.TwoGoalFinite.N5.minLen_ge
#print axioms Strips11.TwoGoalFinite.N5.minLen_T
#print axioms Strips11.TwoGoalFinite.N5.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N5.no_short_plan
#print axioms Strips11.TwoGoalFinite.N5.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N5.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N5.tail_law
#print axioms Strips11.TwoGoalFinite.N5.rho_suf0
#print axioms Strips11.TwoGoalFinite.N5.rho_z
#print axioms Strips11.TwoGoalFinite.N5.lower_suf0
#print axioms Strips11.TwoGoalFinite.N5.lower_z
#print axioms Strips11.TwoGoalFinite.N6.hn
#print axioms Strips11.TwoGoalFinite.N6.rho_goal
#print axioms Strips11.TwoGoalFinite.N6.rho_step_aux
#print axioms Strips11.TwoGoalFinite.N6.rho_step
#print axioms Strips11.TwoGoalFinite.N6.length_lower_aux
#print axioms Strips11.TwoGoalFinite.N6.rho_init
#print axioms Strips11.TwoGoalFinite.N6.minLen_ge
#print axioms Strips11.TwoGoalFinite.N6.minLen_T
#print axioms Strips11.TwoGoalFinite.N6.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N6.no_short_plan
#print axioms Strips11.TwoGoalFinite.N6.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N6.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N6.tail_law
#print axioms Strips11.TwoGoalFinite.N6.rho_suf0
#print axioms Strips11.TwoGoalFinite.N6.rho_z
#print axioms Strips11.TwoGoalFinite.N6.lower_suf0
#print axioms Strips11.TwoGoalFinite.N6.lower_z
#print axioms Strips11.TwoGoalFinite.N7.hn
#print axioms Strips11.TwoGoalFinite.N7.rho_goal
#print axioms Strips11.TwoGoalFinite.N7.rho_step_aux
#print axioms Strips11.TwoGoalFinite.N7.rho_step
#print axioms Strips11.TwoGoalFinite.N7.length_lower_aux
#print axioms Strips11.TwoGoalFinite.N7.rho_init
#print axioms Strips11.TwoGoalFinite.N7.minLen_ge
#print axioms Strips11.TwoGoalFinite.N7.minLen_T
#print axioms Strips11.TwoGoalFinite.N7.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N7.no_short_plan
#print axioms Strips11.TwoGoalFinite.N7.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N7.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N7.tail_law
#print axioms Strips11.TwoGoalFinite.N7.rho_suf0
#print axioms Strips11.TwoGoalFinite.N7.rho_z
#print axioms Strips11.TwoGoalFinite.N7.lower_suf0
#print axioms Strips11.TwoGoalFinite.N7.lower_z
#print axioms Strips11.TwoGoalFinite.N8.hn
#print axioms Strips11.TwoGoalFinite.N8.rho_goal
#print axioms Strips11.TwoGoalFinite.N8.rho_step_aux
#print axioms Strips11.TwoGoalFinite.N8.rho_step
#print axioms Strips11.TwoGoalFinite.N8.length_lower_aux
#print axioms Strips11.TwoGoalFinite.N8.rho_init
#print axioms Strips11.TwoGoalFinite.N8.minLen_ge
#print axioms Strips11.TwoGoalFinite.N8.minLen_T
#print axioms Strips11.TwoGoalFinite.N8.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N8.no_short_plan
#print axioms Strips11.TwoGoalFinite.N8.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N8.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N8.tail_law
#print axioms Strips11.TwoGoalFinite.N8.rho_suf0
#print axioms Strips11.TwoGoalFinite.N8.rho_z
#print axioms Strips11.TwoGoalFinite.N8.lower_suf0
#print axioms Strips11.TwoGoalFinite.N8.lower_z
#print axioms Strips11.TwoGoalFinite.N9.hn
#print axioms Strips11.TwoGoalFinite.N9.rho_goal
#print axioms Strips11.TwoGoalFinite.N9.rho_step_aux
#print axioms Strips11.TwoGoalFinite.N9.rho_step
#print axioms Strips11.TwoGoalFinite.N9.length_lower_aux
#print axioms Strips11.TwoGoalFinite.N9.rho_init
#print axioms Strips11.TwoGoalFinite.N9.minLen_ge
#print axioms Strips11.TwoGoalFinite.N9.minLen_T
#print axioms Strips11.TwoGoalFinite.N9.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N9.no_short_plan
#print axioms Strips11.TwoGoalFinite.N9.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N9.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N9.tail_law
#print axioms Strips11.TwoGoalFinite.N9.rho_suf0
#print axioms Strips11.TwoGoalFinite.N9.rho_z
#print axioms Strips11.TwoGoalFinite.N9.lower_suf0
#print axioms Strips11.TwoGoalFinite.N9.lower_z

-- TwoGoalFlow.lean
#print axioms Strips11.M8Flow.valid_mem'
#print axioms Strips11.M8Flow.valid_get'
#print axioms Strips11.M8Flow.run_append_m8
#print axioms Strips11.M8Flow.run_take_succ'
#print axioms Strips11.M8Flow.covered_upChain
#print axioms Strips11.M8Flow.covered_dnChain
#print axioms Strips11.M8Flow.covered_roundA0
#print axioms Strips11.M8Flow.covered_roundB0
#print axioms Strips11.M8Flow.covered_roundAj
#print axioms Strips11.M8Flow.covered_roundBj
#print axioms Strips11.M8Flow.covered_roundBj'
#print axioms Strips11.M8Flow.covered_stages
#print axioms Strips11.M8Flow.covered_of_mem_acts
#print axioms Strips11.M8Flow.one_write_guard2
#print axioms Strips11.M8Flow.exists_one_write
#print axioms Strips11.M8Flow.ones_pos_of_mem
#print axioms Strips11.M8Flow.zeros_pos_of_mem
#print axioms Strips11.M8Flow.chain_aux
#print axioms Strips11.M8Flow.ones_ge_one_of_le_half
#print axioms Strips11.M8Flow.exists_zero_write
#print axioms Strips11.M8Flow.exists_true_of_mem
#print axioms Strips11.M8Flow.exists_one_write_of_ones_pos
#print axioms Strips11.M8Flow.zeros_ge_one_goal
#print axioms Strips11.M8Flow.sum_range_lt
#print axioms Strips11.M8Flow.sum_half
#print axioms Strips11.M8Flow.sum_single
#print axioms Strips11.M8Flow.minLen_ge_half_add_two

-- TwoGoalLaw.lean
#print axioms Strips11.M2B.zState_eq_zst
#print axioms Strips11.M2B.seedUp_mem_acts
#print axioms Strips11.M2B.step_seedUp_zState
#print axioms Strips11.M2B.tail_valid_from_z
#print axioms Strips11.M2B.run_seedUp_tailPlan
#print axioms Strips11.M2B.solvable_zState
#print axioms Strips11.M2B.shift_self
#print axioms Strips11.M2B.zState_eq_Tgt
#print axioms Strips11.M2B.sufZero_eq_Src
#print axioms Strips11.M2B.SrcTask_acts_eq
#print axioms Strips11.M2B.SrcTask_goal_eq
#print axioms Strips11.M2B.srcTask_eq_startTask
#print axioms Strips11.M2B.solvable_srcTask_iff
#print axioms Strips11.M2B.base4
#print axioms Strips11.M2B.base5
#print axioms Strips11.M2B.base4_six
#print axioms Strips11.M2B.base5_ten
#print axioms Strips11.M2B.base4_eq
#print axioms Strips11.M2B.base5_eq
#print axioms Strips11.M2B.tail_bound_of_step
#print axioms Strips11.M2B.step_of_h12
#print axioms Strips11.M2B.step_of_hlegs
#print axioms Strips11.M2B.h12_of_cut
#print axioms Strips11.M2B.hlegs_of_cut
#print axioms Strips11.M2B.tail_bound_of_h12
#print axioms Strips11.M2B.tail_bound_of_hlegs
#print axioms Strips11.M2B.tail_law_of_h12
#print axioms Strips11.M2B.two_goal_law_of_h12
#print axioms Strips11.M2B.tail_law_of_cut
#print axioms Strips11.M2B.two_goal_law_of_cut
#print axioms Strips11.M2B.h12_of_h2
#print axioms Strips11.M2B.tail_law_of_h2
#print axioms Strips11.M2B.two_goal_law_of_h2
#print axioms Strips11.M2B.tail_law
#print axioms Strips11.M2B.two_goal_law
#print axioms Strips11.M2B.tail_bound
#print axioms Strips11.M2B.tail_bound_via_shift_hlegs

-- TwoGoalNoCopy.lean
#print axioms Strips11.TwoGoalAll.Fam.isFam_up
#print axioms Strips11.TwoGoalAll.Fam.isFam_dn
#print axioms Strips11.TwoGoalAll.Fam.isFam_seedUp
#print axioms Strips11.TwoGoalAll.Fam.isFam_seedDn
#print axioms Strips11.TwoGoalAll.Fam.fam_copy_pair_iff
#print axioms Strips11.TwoGoalAll.Fam.fam_copy_pair_unique
#print axioms Strips11.TwoGoalAll.Fam.T5_no_copy_pair
#print axioms Strips11.TwoGoalAll.Fam.T6_no_copy_pair
#print axioms Strips11.TwoGoalAll.Fam.T7_no_copy_pair
#print axioms Strips11.TwoGoalAll.Fam.T8_no_copy_pair
#print axioms Strips11.TwoGoalAll.Fam.T9_no_copy_pair
#print axioms Strips11.TwoGoalAll.Fam.up_shape
#print axioms Strips11.TwoGoalAll.Fam.dn_shape
#print axioms Strips11.TwoGoalAll.Fam.jumpUp_shape
#print axioms Strips11.TwoGoalAll.Fam.jumpDn_shape
#print axioms Strips11.TwoGoalAll.Fam.seedUp_shape
#print axioms Strips11.TwoGoalAll.Fam.seedDn_shape

-- TwoGoalPrefix.lean
#print axioms Strips11.TwoGoPre.down_false
#print axioms Strips11.TwoGoPre.shape_last
#print axioms Strips11.TwoGoPre.shape_top_val
#print axioms Strips11.TwoGoPre.shape_top_pre
#print axioms Strips11.TwoGoPre.shape_step
#print axioms Strips11.TwoGoPre.top_step_true
#print axioms Strips11.TwoGoPre.good_step
#print axioms Strips11.TwoGoPre.good_run
#print axioms Strips11.TwoGoPre.shape_seedUp
#print axioms Strips11.TwoGoPre.shape_seedDn
#print axioms Strips11.TwoGoPre.shape_up
#print axioms Strips11.TwoGoPre.shape_dn
#print axioms Strips11.TwoGoPre.shape_jumpUp
#print axioms Strips11.TwoGoPre.shape_jumpDn
#print axioms Strips11.TwoGoPre.shape_upChain
#print axioms Strips11.TwoGoPre.shape_dnChain
#print axioms Strips11.TwoGoPre.shape_roundA0
#print axioms Strips11.TwoGoPre.shape_roundB0
#print axioms Strips11.TwoGoPre.shape_roundAj
#print axioms Strips11.TwoGoPre.shape_roundBj
#print axioms Strips11.TwoGoPre.shape_roundBj'
#print axioms Strips11.TwoGoPre.shape_stages
#print axioms Strips11.TwoGoPre.shape_plan
#print axioms Strips11.TwoGoPre.shape_acts
#print axioms Strips11.TwoGoPre.halfmem
#print axioms Strips11.TwoGoPre.half_sub_le
#print axioms Strips11.TwoGoPre.validP_of_valid
#print axioms Strips11.TwoGoPre.mem_of_valid
#print axioms Strips11.TwoGoPre.ones_append_le
#print axioms Strips11.TwoGoPre.zeros_append_le
#print axioms Strips11.TwoGoPre.zeros_le_append
#print axioms Strips11.TwoGoPre.ones_pos
#print axioms Strips11.TwoGoPre.zeros_pos
#print axioms Strips11.TwoGoPre.init_good
#print axioms Strips11.TwoGoPre.goal_lits
#print axioms Strips11.TwoGoPre.not_down_goal
#print axioms Strips11.TwoGoPre.last_true_of_solves
#print axioms Strips11.TwoGoPre.crossing
#print axioms Strips11.TwoGoPre.topmem
#print axioms Strips11.TwoGoPre.minLen_ge_succ

-- TwoGoalSharp.lean
#print axioms Strips11.M3.up_inj
#print axioms Strips11.M3.dn_inj
#print axioms Strips11.M3.up_eq
#print axioms Strips11.M3.dn_eq
#print axioms Strips11.M3.dn_congr
#print axioms Strips11.M3.up_congr
#print axioms Strips11.M3.mem_upChain
#print axioms Strips11.M3.mem_dnChain
#print axioms Strips11.M3.mem_plan
#print axioms Strips11.M3.seedUp_mem_acts
#print axioms Strips11.M3.seedDn_mem_acts
#print axioms Strips11.M3.up_mem_acts
#print axioms Strips11.M3.dn_mem_acts
#print axioms Strips11.M3.counts_no_slack
#print axioms Strips11.M3.counts_forced
#print axioms Strips11.M3.sep_step
#print axioms Strips11.M3.sep_lip_other
#print axioms Strips11.M3.sep_lip_zero
#print axioms Strips11.M3.sep_lip
#print axioms Strips11.M3.separable_gap_le
#print axioms Strips11.M3.telescoping
#print axioms Strips11.M3.certifies_sound
#print axioms Strips11.M3.separable_not_certifies
#print axioms Strips11.M3.dep_up
#print axioms Strips11.M3.depJump
#print axioms Strips11.M3.depDnOne
#print axioms Strips11.M3.depReach_le
#print axioms Strips11.M3.depReach_all
#print axioms Strips11.M3.effVars_univ
#print axioms Strips11.M3.sep_example_admissible

-- TwoGoalShift.lean
#print axioms Strips11.Shift.mem_Eacts_of_acts
#print axioms Strips11.Shift.mem_Eacts_zeroLast
#print axioms Strips11.Shift.acts_subset_Eacts
#print axioms Strips11.Shift.shaped_or_eq_of_mem_Eacts
#print axioms Strips11.Shift.ETask_init
#print axioms Strips11.Shift.ETask_goal
#print axioms Strips11.Shift.ETask_acts
#print axioms Strips11.Shift.valid_mono
#print axioms Strips11.Shift.minLen_ETask_le_minLen_Tail
#print axioms Strips11.Shift.tail_bound_of_etask_bound
#print axioms Strips11.Shift.mem_upChain
#print axioms Strips11.Shift.mem_dnChain
#print axioms Strips11.Shift.mem_acts_up
#print axioms Strips11.Shift.mem_acts_dn
#print axioms Strips11.Shift.stages_succ
#print axioms Strips11.Shift.stages_le_succ
#print axioms Strips11.Shift.stages_mono
#print axioms Strips11.Shift.mem_acts_jumpUp_succ
#print axioms Strips11.Shift.mem_acts_jumpDn_succ
#print axioms Strips11.Shift.mem_acts_jumpUp
#print axioms Strips11.Shift.mem_acts_jumpDn
#print axioms Strips11.Shift.mem_acts_seedUp
#print axioms Strips11.Shift.mem_acts_seedDn
#print axioms Strips11.Shift.emb_val
#print axioms Strips11.Shift.emb_inj
#print axioms Strips11.Shift.emb_ne_zero
#print axioms Strips11.Shift.emb_ne_last
#print axioms Strips11.Shift.emb_eq_iff
#print axioms Strips11.Shift.step_apply
#print axioms Strips11.Shift.sim_some
#print axioms Strips11.Shift.sim_none
#print axioms Strips11.Shift.skip_out_zero
#print axioms Strips11.Shift.skip_out_last
#print axioms Strips11.Shift.skip_fix
#print axioms Strips11.Shift.step_case
#print axioms Strips11.Shift.two_le_succ_succ
#print axioms Strips11.Shift.shift_aux
#print axioms Strips11.Shift.shift_solves
#print axioms Strips11.Shift.zst_middle
#print axioms Strips11.Shift.leg3_from_z
#print axioms Strips11.Shift.leg3_relaxed
#print axioms Strips11.Shift.leg3_from_middle
#print axioms Strips11.Shift.good_upChain
#print axioms Strips11.Shift.dnChain_guard
#print axioms Strips11.Shift.good_dnChain
#print axioms Strips11.Shift.good_roundA0
#print axioms Strips11.Shift.good_roundB0
#print axioms Strips11.Shift.good_roundAj
#print axioms Strips11.Shift.good_roundBj
#print axioms Strips11.Shift.good_roundBj'
#print axioms Strips11.Shift.good_stages
#print axioms Strips11.Shift.good_plan
#print axioms Strips11.Shift.good_of_mem_acts
#print axioms Strips11.Shift.pre_last_true
#print axioms Strips11.Shift.goal_last_true
#print axioms Strips11.Shift.erase_zeroLast
#print axioms Strips11.Shift.minLen_Tail_le_ETask
#print axioms Strips11.Shift.leg3
#print axioms Strips11.Shift.tail_self_similarity
#print axioms Strips11.Shift.minLen_Tail_shift
#print axioms Strips11.Shift.tri_shift
#print axioms Strips11.Shift.tail_bound_step

-- TwoGoalTail.lean
#print axioms Strips11.M9.T_init
#print axioms Strips11.M9.T_goal
#print axioms Strips11.M9.T_acts
#print axioms Strips11.M9.Tail_init
#print axioms Strips11.M9.Tail_goal
#print axioms Strips11.M9.Tail_acts
#print axioms Strips11.M9.goal_mem_tail
#print axioms Strips11.M9.st0_all_ones
#print axioms Strips11.M9.tailPlan_run
#print axioms Strips11.M9.mem_tailPlan_acts
#print axioms Strips11.M9.mem_roundA0_acts
#print axioms Strips11.M9.tail_solves
#print axioms Strips11.M9.tail_solvable
#print axioms Strips11.M9.tail_double_len
#print axioms Strips11.M9.tail_len
#print axioms Strips11.M9.minLen_Tail_le
#print axioms Strips11.M9.task_valid_append
#print axioms Strips11.M9.task_valid_append_intro
#print axioms Strips11.M9.valid_acts
#print axioms Strips11.M9.solves_congr
#print axioms Strips11.M9.tail_of_solves
#print axioms Strips11.M9.minLen_T_eq
#print axioms Strips11.M9.tri_split
#print axioms Strips11.M9.law_iff
#print axioms Strips11.M9.tri_le_tail_iff
#print axioms Strips11.M9.step_zero_bound
#print axioms Strips11.M9.zeros_chain
#print axioms Strips11.M9.minLen_Tail_ge
#print axioms Strips11.M9.minLen_T_ge
#print axioms Strips11.M9.window2

-- VCP78.lean
#print axioms Strips11.M4VCP.V7.encv_lt
#print axioms Strips11.M4VCP.V7.rho_init
#print axioms Strips11.M4VCP.V7.rho_goal
#print axioms Strips11.M4VCP.V7.rho_step
#print axioms Strips11.M4VCP.V7.length_lower_aux
#print axioms Strips11.M4VCP.V7.plan_valid
#print axioms Strips11.M4VCP.V7.plan_goal
#print axioms Strips11.M4VCP.V7.plan_solves
#print axioms Strips11.M4VCP.V7.plan_len
#print axioms Strips11.M4VCP.V7.T_solvable
#print axioms Strips11.M4VCP.V7.T_minLen_le
#print axioms Strips11.M4VCP.V7.T_minLen_ge
#print axioms Strips11.M4VCP.V7.T_minLen
#print axioms Strips11.M4VCP.V7.no_negation
#print axioms Strips11.M4VCP.V7.d0_3
#print axioms Strips11.M4VCP.V7.d0_4
#print axioms Strips11.M4VCP.V7.d1_3
#print axioms Strips11.M4VCP.V7.d2_5
#print axioms Strips11.M4VCP.V7.d2_6
#print axioms Strips11.M4VCP.V7.d3_0
#print axioms Strips11.M4VCP.V7.d3_1
#print axioms Strips11.M4VCP.V7.d4_0
#print axioms Strips11.M4VCP.V7.d4_6
#print axioms Strips11.M4VCP.V7.d5_2
#print axioms Strips11.M4VCP.V7.d6_4
#print axioms Strips11.M4VCP.V7.d6_5
#print axioms Strips11.M4VCP.V7.reach_from_zero_1
#print axioms Strips11.M4VCP.V7.reach_from_zero_2
#print axioms Strips11.M4VCP.V7.reach_from_zero_3
#print axioms Strips11.M4VCP.V7.reach_from_zero_4
#print axioms Strips11.M4VCP.V7.reach_from_zero_5
#print axioms Strips11.M4VCP.V7.reach_from_zero_6
#print axioms Strips11.M4VCP.V7.reach_from_zero
#print axioms Strips11.M4VCP.V7.reach_to_zero_1
#print axioms Strips11.M4VCP.V7.reach_to_zero_2
#print axioms Strips11.M4VCP.V7.reach_to_zero_3
#print axioms Strips11.M4VCP.V7.reach_to_zero_4
#print axioms Strips11.M4VCP.V7.reach_to_zero_5
#print axioms Strips11.M4VCP.V7.reach_to_zero_6
#print axioms Strips11.M4VCP.V7.reach_to_zero
#print axioms Strips11.M4VCP.V7.one_class
#print axioms Strips11.M4VCP.V7.oneClass_T
#print axioms Strips11.M4VCP.V7.not_ranked
#print axioms Strips11.M4VCP.V7.main
#print axioms Strips11.M4VCP.V7.gt_tri
#print axioms Strips11.M4VCP.V8.encv_lt
#print axioms Strips11.M4VCP.V8.rho_init
#print axioms Strips11.M4VCP.V8.rho_goal
#print axioms Strips11.M4VCP.V8.rho_step
#print axioms Strips11.M4VCP.V8.length_lower_aux
#print axioms Strips11.M4VCP.V8.plan_valid
#print axioms Strips11.M4VCP.V8.plan_goal
#print axioms Strips11.M4VCP.V8.plan_solves
#print axioms Strips11.M4VCP.V8.plan_len
#print axioms Strips11.M4VCP.V8.T_solvable
#print axioms Strips11.M4VCP.V8.T_minLen_le
#print axioms Strips11.M4VCP.V8.T_minLen_ge
#print axioms Strips11.M4VCP.V8.T_minLen
#print axioms Strips11.M4VCP.V8.no_negation
#print axioms Strips11.M4VCP.V8.d0_2
#print axioms Strips11.M4VCP.V8.d0_6
#print axioms Strips11.M4VCP.V8.d0_7
#print axioms Strips11.M4VCP.V8.d1_4
#print axioms Strips11.M4VCP.V8.d1_5
#print axioms Strips11.M4VCP.V8.d2_3
#print axioms Strips11.M4VCP.V8.d3_2
#print axioms Strips11.M4VCP.V8.d3_4
#print axioms Strips11.M4VCP.V8.d4_1
#print axioms Strips11.M4VCP.V8.d4_3
#print axioms Strips11.M4VCP.V8.d5_1
#print axioms Strips11.M4VCP.V8.d5_6
#print axioms Strips11.M4VCP.V8.d6_0
#print axioms Strips11.M4VCP.V8.d7_0
#print axioms Strips11.M4VCP.V8.reach_from_zero_1
#print axioms Strips11.M4VCP.V8.reach_from_zero_2
#print axioms Strips11.M4VCP.V8.reach_from_zero_3
#print axioms Strips11.M4VCP.V8.reach_from_zero_4
#print axioms Strips11.M4VCP.V8.reach_from_zero_5
#print axioms Strips11.M4VCP.V8.reach_from_zero_6
#print axioms Strips11.M4VCP.V8.reach_from_zero_7
#print axioms Strips11.M4VCP.V8.reach_from_zero
#print axioms Strips11.M4VCP.V8.reach_to_zero_1
#print axioms Strips11.M4VCP.V8.reach_to_zero_2
#print axioms Strips11.M4VCP.V8.reach_to_zero_3
#print axioms Strips11.M4VCP.V8.reach_to_zero_4
#print axioms Strips11.M4VCP.V8.reach_to_zero_5
#print axioms Strips11.M4VCP.V8.reach_to_zero_6
#print axioms Strips11.M4VCP.V8.reach_to_zero_7
#print axioms Strips11.M4VCP.V8.reach_to_zero
#print axioms Strips11.M4VCP.V8.one_class
#print axioms Strips11.M4VCP.V8.oneClass_T
#print axioms Strips11.M4VCP.V8.not_ranked
#print axioms Strips11.M4VCP.V8.main
#print axioms Strips11.M4VCP.V8.gt_tri
#print axioms Strips11.M4VCP.Class.run_value_of_init
#print axioms Strips11.M4VCP.Class.run_value_of_init'
#print axioms Strips11.M4VCP.Class.not_solvable_of_absent

-- VCP9.lean
#print axioms Strips11.M4VCP9.V9.encv_lt
#print axioms Strips11.M4VCP9.V9.rho_init
#print axioms Strips11.M4VCP9.V9.rho_goal
#print axioms Strips11.M4VCP9.V9.rho_step_0
#print axioms Strips11.M4VCP9.V9.rho_step_1
#print axioms Strips11.M4VCP9.V9.rho_step_2
#print axioms Strips11.M4VCP9.V9.rho_step_3
#print axioms Strips11.M4VCP9.V9.rho_step_4
#print axioms Strips11.M4VCP9.V9.rho_step_5
#print axioms Strips11.M4VCP9.V9.rho_step_6
#print axioms Strips11.M4VCP9.V9.rho_step_7
#print axioms Strips11.M4VCP9.V9.rho_step_8
#print axioms Strips11.M4VCP9.V9.rho_step_9
#print axioms Strips11.M4VCP9.V9.rho_step_10
#print axioms Strips11.M4VCP9.V9.rho_step_11
#print axioms Strips11.M4VCP9.V9.rho_step_12
#print axioms Strips11.M4VCP9.V9.rho_step_13
#print axioms Strips11.M4VCP9.V9.rho_step_14
#print axioms Strips11.M4VCP9.V9.rho_step_15
#print axioms Strips11.M4VCP9.V9.rho_step_16
#print axioms Strips11.M4VCP9.V9.rho_step_17
#print axioms Strips11.M4VCP9.V9.rho_step_18
#print axioms Strips11.M4VCP9.V9.rho_step_19
#print axioms Strips11.M4VCP9.V9.rho_step_20
#print axioms Strips11.M4VCP9.V9.rho_step_21
#print axioms Strips11.M4VCP9.V9.rho_step_22
#print axioms Strips11.M4VCP9.V9.rho_step_23
#print axioms Strips11.M4VCP9.V9.rho_step_24
#print axioms Strips11.M4VCP9.V9.rho_step_25
#print axioms Strips11.M4VCP9.V9.rho_step_26
#print axioms Strips11.M4VCP9.V9.rho_step_27
#print axioms Strips11.M4VCP9.V9.rho_step_28
#print axioms Strips11.M4VCP9.V9.rho_step_29
#print axioms Strips11.M4VCP9.V9.rho_step_30
#print axioms Strips11.M4VCP9.V9.rho_step_31
#print axioms Strips11.M4VCP9.V9.rho_step_32
#print axioms Strips11.M4VCP9.V9.rho_step
#print axioms Strips11.M4VCP9.V9.length_lower_aux
#print axioms Strips11.M4VCP9.V9.plan_valid
#print axioms Strips11.M4VCP9.V9.plan_goal
#print axioms Strips11.M4VCP9.V9.plan_solves
#print axioms Strips11.M4VCP9.V9.plan_len
#print axioms Strips11.M4VCP9.V9.T_solvable
#print axioms Strips11.M4VCP9.V9.T_minLen_le
#print axioms Strips11.M4VCP9.V9.T_minLen_ge
#print axioms Strips11.M4VCP9.V9.T_minLen
#print axioms Strips11.M4VCP9.V9.no_negation
#print axioms Strips11.M4VCP9.V9.d0_2
#print axioms Strips11.M4VCP9.V9.d0_3
#print axioms Strips11.M4VCP9.V9.d0_5
#print axioms Strips11.M4VCP9.V9.d0_6
#print axioms Strips11.M4VCP9.V9.d0_8
#print axioms Strips11.M4VCP9.V9.d1_0
#print axioms Strips11.M4VCP9.V9.d1_3
#print axioms Strips11.M4VCP9.V9.d1_4
#print axioms Strips11.M4VCP9.V9.d1_6
#print axioms Strips11.M4VCP9.V9.d2_7
#print axioms Strips11.M4VCP9.V9.d2_8
#print axioms Strips11.M4VCP9.V9.d3_0
#print axioms Strips11.M4VCP9.V9.d3_6
#print axioms Strips11.M4VCP9.V9.d4_1
#print axioms Strips11.M4VCP9.V9.d4_5
#print axioms Strips11.M4VCP9.V9.d4_7
#print axioms Strips11.M4VCP9.V9.d5_0
#print axioms Strips11.M4VCP9.V9.d6_0
#print axioms Strips11.M4VCP9.V9.d6_1
#print axioms Strips11.M4VCP9.V9.d6_3
#print axioms Strips11.M4VCP9.V9.d7_0
#print axioms Strips11.M4VCP9.V9.d7_2
#print axioms Strips11.M4VCP9.V9.d7_3
#print axioms Strips11.M4VCP9.V9.d7_4
#print axioms Strips11.M4VCP9.V9.d7_5
#print axioms Strips11.M4VCP9.V9.d8_0
#print axioms Strips11.M4VCP9.V9.d8_2
#print axioms Strips11.M4VCP9.V9.d8_4
#print axioms Strips11.M4VCP9.V9.reach_from_zero_1
#print axioms Strips11.M4VCP9.V9.reach_from_zero_2
#print axioms Strips11.M4VCP9.V9.reach_from_zero_3
#print axioms Strips11.M4VCP9.V9.reach_from_zero_4
#print axioms Strips11.M4VCP9.V9.reach_from_zero_5
#print axioms Strips11.M4VCP9.V9.reach_from_zero_6
#print axioms Strips11.M4VCP9.V9.reach_from_zero_7
#print axioms Strips11.M4VCP9.V9.reach_from_zero_8
#print axioms Strips11.M4VCP9.V9.reach_from_zero
#print axioms Strips11.M4VCP9.V9.reach_to_zero_1
#print axioms Strips11.M4VCP9.V9.reach_to_zero_2
#print axioms Strips11.M4VCP9.V9.reach_to_zero_3
#print axioms Strips11.M4VCP9.V9.reach_to_zero_4
#print axioms Strips11.M4VCP9.V9.reach_to_zero_5
#print axioms Strips11.M4VCP9.V9.reach_to_zero_6
#print axioms Strips11.M4VCP9.V9.reach_to_zero_7
#print axioms Strips11.M4VCP9.V9.reach_to_zero_8
#print axioms Strips11.M4VCP9.V9.reach_to_zero
#print axioms Strips11.M4VCP9.V9.one_class
#print axioms Strips11.M4VCP9.V9.oneClass_T
#print axioms Strips11.M4VCP9.V9.not_ranked
#print axioms Strips11.M4VCP9.V9.main
#print axioms Strips11.M4VCP9.V9.gt_tri

-- VCPLine.lean
#print axioms Strips11.M3Line.bndc_set_ne
#print axioms Strips11.M3Line.bndc_set_same
#print axioms Strips11.M3Line.bpos_set_le
#print axioms Strips11.M3Line.bpos_step_le
#print axioms Strips11.M3Line.validC_of_valid
#print axioms Strips11.M3Line.bpos_run_le
#print axioms Strips11.M3Line.bpos_le
#print axioms Strips11.M3Line.odd_ne_succ'
#print axioms Strips11.M3Line.card_step
#print axioms Strips11.M3Line.val_step_iff
#print axioms Strips11.M3Line.bset_val
#print axioms Strips11.M3Line.bpos_val
#print axioms Strips11.M3Line.RR_of_mem_rcActs
#print axioms Strips11.M3Line.RR_of_valid
#print axioms Strips11.M3Line.lineT_init_bpos
#print axioms Strips11.M3Line.lineT_goal_bpos
#print axioms Strips11.M3Line.lineT_length_ge
#print axioms Strips11.M3Line.lineT_sq

-- VCPMonoNeg.lean
#print axioms Strips11.M4VCPMono.V6Mono.encv_lt
#print axioms Strips11.M4VCPMono.V6Mono.rho_init
#print axioms Strips11.M4VCPMono.V6Mono.rho_goal
#print axioms Strips11.M4VCPMono.V6Mono.rho_step
#print axioms Strips11.M4VCPMono.V6Mono.length_lower_aux
#print axioms Strips11.M4VCPMono.V6Mono.plan_valid
#print axioms Strips11.M4VCPMono.V6Mono.plan_goal
#print axioms Strips11.M4VCPMono.V6Mono.plan_solves
#print axioms Strips11.M4VCPMono.V6Mono.plan_len
#print axioms Strips11.M4VCPMono.V6Mono.T_solvable
#print axioms Strips11.M4VCPMono.V6Mono.T_minLen_le
#print axioms Strips11.M4VCPMono.V6Mono.T_minLen_ge
#print axioms Strips11.M4VCPMono.V6Mono.T_minLen
#print axioms Strips11.M4VCPMono.V6Mono.value_conserving
#print axioms Strips11.M4VCPMono.V6Mono.goal_total
#print axioms Strips11.M4VCPMono.V6Mono.goal_at_five
#print axioms Strips11.M4VCPMono.V6Mono.goal_agrees_off_five

-- VCRed.lean
#print axioms Strips11.VCRed.mem_acts_iff
#print axioms Strips11.VCRed.wvars_cons
#print axioms Strips11.VCRed.step_Pset
#print axioms Strips11.VCRed.step_Pedge
#print axioms Strips11.VCRed.inv_gen
#print axioms Strips11.VCRed.cover_of_solves
#print axioms Strips11.VCRed.lower
#print axioms Strips11.VCRed.ends3_zero
#print axioms Strips11.VCRed.ends3_one
#print axioms Strips11.VCRed.ends3_two
#print axioms Strips11.VCRed.plan3_solves
#print axioms Strips11.VCRed.cover3_two
#print axioms Strips11.VCRed.minLen_three

-- ValueWide.lean
#print axioms Strips11.M6Wide.pos_ext
#print axioms Strips11.M6Wide.valid_mono
#print axioms Strips11.M6Wide.solves_mono
#print axioms Strips11.M6Wide.solvable_mono
#print axioms Strips11.M6Wide.solvable_sub
#print axioms Strips11.M6Wide.minLen_le_subTask
#print axioms Strips11.M6Wide.cpA_mem_ringActs
#print axioms Strips11.M6Wide.gAd_mem_ringActs
#print axioms Strips11.M6Wide.gBd_mem_ringActs
#print axioms Strips11.M6Wide.ringClass_ringActs
#print axioms Strips11.M6Wide.minLen_le_of_ring_subset
#print axioms Strips11.M6Wide.gateActs_subset_ringActs
#print axioms Strips11.M6Wide.cpA_eff_var
#print axioms Strips11.M6Wide.gAd_eff_var
#print axioms Strips11.M6Wide.gBd_eff_var
#print axioms Strips11.M6Wide.fl_eff_var
#print axioms Strips11.M6Wide.gateFlip_eff_var
#print axioms Strips11.M6Wide.gateFlip_reads
#print axioms Strips11.M6Wide.gateFlip_not_ringClass
#print axioms Strips11.M6Wide.gateFlip_bound
#print axioms Strips11.M6Wide.length_arcList
#print axioms Strips11.M6Wide.arcList_spec
#print axioms Strips11.M6Wide.wrap_pass
#print axioms Strips11.M6Wide.minLen_le_of_wrap_pass
#print axioms Strips11.M6Wide.flipT_acts_shape
#print axioms Strips11.M6Wide.flipT_no_zero_copy

-- Waste.lean
#print axioms Strips11.M3Waste.valsOf_length
#print axioms Strips11.M3Waste.cnt_cons
#print axioms Strips11.M3Waste.cnt_sum
#print axioms Strips11.M3Waste.cnt_fix_le
#print axioms Strips11.M3Waste.length_le_two_waste
#print axioms Strips11.M3Waste.length_le_of_waste
#print axioms Strips11.M3Waste.polyPlans_of_polyWaste
#print axioms Strips11.M3Waste.polyWaste_of_polyPlans
#print axioms Strips11.M3Waste.polyPlans_iff_polyWaste

-- WindowBound.lean
#print axioms Strips11.Window.actsIn_tail
#print axioms Strips11.Window.step_agree_var
#print axioms Strips11.Window.step_agree
#print axioms Strips11.Window.run_agree
#print axioms Strips11.Window.run_agree_out
#print axioms Strips11.Window.run_outside
#print axioms Strips11.Window.valid_congr
#print axioms Strips11.Window.exists_short_of_agree
#print axioms Strips11.Window.exists_short_block
#print axioms Strips11.Window.minLen_le_two_pow_card
#print axioms Strips11.Window.mem_filter_pre
#print axioms Strips11.Window.filter_valid_agree
#print axioms Strips11.Window.mem_concat
#print axioms Strips11.Window.flatten_notIn
#print axioms Strips11.Window.valid_concat
#print axioms Strips11.Window.run_concat_agree
#print axioms Strips11.Window.window_shorten
#print axioms Strips11.Window.minLen_le_card_mul_two_pow
#print axioms Strips11.Window.minLen_le_card_mul_two_pow_fin

-- WindowParity.lean
#print axioms Strips11.WindowParity.Below.le
#print axioms Strips11.WindowParity.Above.ge
#print axioms Strips11.WindowParity.inC_b
#print axioms Strips11.WindowParity.not_inC_d
#print axioms Strips11.WindowParity.inC_write_x
#print axioms Strips11.WindowParity.cnt_zero
#print axioms Strips11.WindowParity.cnt_succ_of_not
#print axioms Strips11.WindowParity.cnt_succ_of_yes
#print axioms Strips11.WindowParity.cnt_even_of_kept
#print axioms Strips11.WindowParity.not_dev_read
#print axioms Strips11.WindowParity.not_dev_write
#print axioms Strips11.WindowParity.dev_succ_kept
#print axioms Strips11.WindowParity.dev_succ_del
#print axioms Strips11.WindowParity.dev_flip_del
#print axioms Strips11.WindowParity.bool_flip
#print axioms Strips11.WindowParity.step_at_eff
#print axioms Strips11.WindowParity.step_other
#print axioms Strips11.WindowParity.run_take_succ
#print axioms Strips11.WindowParity.step_kept
#print axioms Strips11.WindowParity.step_del
#print axioms Strips11.WindowParity.delete_valid
#print axioms Strips11.WindowParity.cnt_len_eq
#print axioms Strips11.WindowParity.window_parity

/-! ### Part 2: exact statements of the headline theorems -/


-- A7Ladder.lean
#check @Strips11.A7Cert2.T_minLen
#check @Strips11.A7Cert3.T_minLen
#check @Strips11.A7Cert4.T_minLen
#check @Strips11.A7Cert5.T_minLen
#check @Strips11.A7Cert6.T_minLen
#check @Strips11.A7Cert7.T_minLen

-- ACRefute.lean
#check @Strips11.M5Refute.minLen_T4
#check @Strips11.M5Refute.every_var_on_cycle
#check @Strips11.M5Refute.laps_plan4
#check @Strips11.M5Refute.ac_tradeoff_false
#check @Strips11.M5Refute.sharp_bound_of_write_bound

-- ACSplit.lean
#check @Strips11.ACSplit.wcount_compl
#check @Strips11.ACSplit.justR_edge
#check @Strips11.ACSplit.rIter_reach
#check @Strips11.ACSplit.cyc_of_rIter_eq
#check @Strips11.ACSplit.chainVars_nodup_of_acyc
#check @Strips11.ACSplit.laps_eq_zero_of_acyc
#check @Strips11.ACSplit.lev_le_nA
#check @Strips11.ACSplit.orb_of_some
#check @Strips11.ACSplit.card_repeats_le
#check @Strips11.ACSplit.writes_le_orb
#check @Strips11.ACSplit.pairMap_injOn
#check @Strips11.ACSplit.anc_antisymm
#check @Strips11.ACSplit.two_mul_card_orbPairs_le
#check @Strips11.ACSplit.wcount_eq_sum_wsteps
#check @Strips11.ACSplit.cap_functional
#check @Strips11.ACSplit.Witness5.T_minLen
#check @Strips11.ACSplit.Witness5.T_acyc0
#check @Strips11.ACSplit.Witness5.cap_taskBased_false
#check @Strips11.ACSplit.Witness6.plan_acyc_3
#check @Strips11.ACSplit.Witness6.cap_planBased_false

-- ACap.lean
#check @Strips11.ACap.rho_lt_justR
#check @Strips11.ACap.card_level_le_terminals_rank
#check @Strips11.ACap.length_le_sum_rho
#check @Strips11.ACap.minLen_le_sum_rank
#check @Strips11.ACap.rhoStar_ranked
#check @Strips11.ACap.sum_rhoStar_le
#check @Strips11.ACap.exists_not_mem_effVars
#check @Strips11.ACap.card_effVars_le_pred
#check @Strips11.ACap.minLen_le_tri_of_acyclic
#check @Strips11.ACap.minLen_le_pred_mul_of_acyclic

-- Abelian.lean
#check @Strips11.L6.not_commuting
#check @Strips11.L6.firing_can_disable
#check @Strips11.L6.length_not_determined
#check @Strips11.L6.dead_state_not_unique
#check @Strips11.L6.odometer_fails
#check @Strips11.L6.goal_subset_effs
#check @Strips11.L6.path6_relaxation_gap
#check @Strips11.L6.sum_flips
#check @Strips11.L6.odometer_fails_total

-- AcycBridge.lean
#check @Strips11.M8Acyc.exists_rank_of_causalOrder
#check @Strips11.M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder

-- AcycCalib.lean
#check @Strips11.M1Acyc.actsN_forward
#check @Strips11.M1Acyc.depN_forward
#check @Strips11.M1Acyc.potential_le_length
#check @Strips11.M1Acyc.phi_le_length
#check @Strips11.M1Acyc.minLenN
#check @Strips11.M1Acyc.tri_attained
#check @Strips11.M1Acyc.minLen_partial_goal
#check @Strips11.M1Acyc.minLen_partial

-- Acyclic.lean
#check @Strips11.Witness.tgRun_length_le_pot
#check @Strips11.Witness.exists_plan_length_le_of_rank
#check @Strips11.Witness.exists_plan_length_le_two_n_sq

-- Barrier.lean
#check @Strips11.M4B.step_pre
#check @Strips11.M4B.reach_pre
#check @Strips11.M4B.first_all_ones
#check @Strips11.M4B.zeros_last
#check @Strips11.M4B.sum_ones_ge
#check @Strips11.M4B.minLen_ge_self

-- Bellman.lean
#check @Strips11.Bellman.solves_cons_iff
#check @Strips11.Bellman.minLen_le_one_add
#check @Strips11.Bellman.exists_minLen_eq_one_add
#check @Strips11.Bellman.minLen_eq_one_add_min
#check @Strips11.Bellman.minLen_le_succ_iff
#check @Strips11.Bellman.minLenE_le_zero_iff
#check @Strips11.Bellman.minLenE_le_succ_iff
#check @Strips11.Bellman.bd_iff
#check @Strips11.Bellman.minLen_eq_of_bd
#check @Strips11.Bellman.valid_mono
#check @Strips11.Bellman.demo_minLen

-- BidirRich.lean
#check @Strips11.BidirRich.card_halves
#check @Strips11.BidirRich.card_three
#check @Strips11.BidirRich.posn_step_le
#check @Strips11.BidirRich.posn_pair_consec
#check @Strips11.BidirRich.pair_aligned
#check @Strips11.BidirRich.pair_crossed_false
#check @Strips11.BidirRich.no_rich_enum
#check @Strips11.BidirRich.not_rich_of_minLen_top
#check @Strips11.BidirRich.minLen_le_of_rich
#check @Strips11.BidirRich.N4_rich_and_extremal

-- Bipolar.lean
#check @Strips11.Bip.stretch_bound
#check @Strips11.Bip.two_le_filter_of_block
#check @Strips11.Bip.filtered_le_card
#check @Strips11.Bip.count_aux
#check @Strips11.Bip.minLen_succ_le_of_sets
#check @Strips11.Bip.minLen_succ_le
#check @Strips11.Bip.minLen_le_of_no_bipolar
#check @Strips11.Bip.minLen_le_quadratic_of_few_bipolar
#check @Strips11.Bip.bound_sharp_at_zero

-- BlockDict.lean
#check @Strips11.BlockDict.mem_acts_iff_preLit
#check @Strips11.BlockDict.preLit_ofPre
#check @Strips11.BlockDict.blocked_iff_lits
#check @Strips11.BlockDict.blocked_iff_vars
#check @Strips11.BlockDict.exists_cfg_of_blocked
#check @Strips11.BlockDict.exists_task_blocking
#check @Strips11.BlockDict.exists_task_digraph
#check @Strips11.BlockDict.solvable_iff_exists_tog
#check @Strips11.BlockDict.minLen_le_of_tog
#check @Strips11.BlockDict.exists_tog_of_minLen
#check @Strips11.BlockDict.minLen_isLeast_tog
#check @Strips11.BlockDict.exists_tog_le_two_pow_sub_one
#check @Strips11.BlockDict.reach_iff_exists_tog
#check @Strips11.BlockDict.togValid_mono
#check @Strips11.BlockDict.minLen_le_of_preLit_subset

-- BlockEven.lean
#check @Strips11.BlockEven.core
#check @Strips11.BlockEven.exists_last
#check @Strips11.BlockEven.exists_write_end_value
#check @Strips11.BlockEven.no_write_of_end
#check @Strips11.BlockEven.block_even_general
#check @Strips11.BlockEven.block_even
#check @Strips11.BlockEven.last_one_write_even
#check @Strips11.BlockEven.last_zero_m1_after_writes_m
#check @Strips11.BlockEven.last_zero_m1_guard_general

-- Bounds.lean
#check @Strips11.Bounds.isChain_splice
#check @Strips11.Bounds.exists_nodup_chain
#check @Strips11.Bounds.card_cfg_le
#check @Strips11.Bounds.supp_goalCfg
#check @Strips11.Bounds.tcount_chain_le_last
#check @Strips11.Bounds.minLen_le_pow_goal_card
#check @Strips11.Bounds.run_append
#check @Strips11.Bounds.minLen_le_two_pow
#check @Strips11.Bounds.minLen_le_two_n_add_one
#check @Strips11.Bounds.exists_poly_of_goal_card_le
#check @Strips11.Bounds.inNP_of_goal_card_le
#check @Strips11.Bounds.plan_length_eq_sum_writes
#check @Strips11.Bounds.exists_shorter_of_run_eq
#check @Strips11.Bounds.shortest_plan_no_noop
#check @Strips11.Bounds.minLen_le_of_repair
#check @Strips11.Bounds.minLen_le_succ_of_usable_producer
#check @Strips11.Bounds.minLen_le_of_GRrep
#check @Strips11.Bounds.polyPlans_of_GRrep
#check @Strips11.Bounds.inNP_of_GRrep

-- C1Refute.lean
#check @Strips11.C1Refute.T_minLen
#check @Strips11.C1Refute.closedTrack_T
#check @Strips11.C1Refute.c1_false

-- Canonical.lean
#check @Strips11.Witness.polyPlans_of_noFlipZeroTotalBound
#check @Strips11.Witness.polyPlans_iff_noFlipZeroTotalBound
#check @Strips11.Witness.relocCount_eq_length_canonical
#check @Strips11.Witness.polyReloc_of_canonicalRelocBound

-- Cert.lean
#check @Strips11.Cert.reach_of_finset_len
#check @Strips11.Cert.blockTask_reach
#check @Strips11.Cert.blockTask_certificate_size
#check @Strips11.Cert.blockTask_no_small_certificate
#check @Strips11.Cert.card_blockActs_le
#check @Strips11.Cert.producible_not_sufficient
#check @Strips11.Cert.barrier_blockTask
#check @Strips11.Cert.certificate_formats_separated
#check @Strips11.Cert.plan_shorter_than_reachability

-- Cert6Two.lean
#check @Strips11.Cert6Two.refute_two_goal_linear
#check @Strips11.Cert6Two.refute_two_goal_half_square

-- Cert8Two.lean
#check @Strips11.Cert8Two.refute_two_goal_linear

-- Cert8b.lean
#check @Strips11.Cert8b.T_minLen

-- Cert8bOneClass.lean
#check @Strips11.Cert8bOC.T_oneClass

-- CertChain.lean
#check @Strips11.M1Cert.cert_sound
#check @Strips11.M1Cert.cert_complete
#check @Strips11.M1Cert.solve_of_cert
#check @Strips11.M1Cert.cert_of_solve
#check @Strips11.M1Cert.minLen_le_certMinLen
#check @Strips11.M1Cert.minLen_eq_certMinLen
#check @Strips11.M1Cert.polyCert_iff_polyPlans

-- ChainAny.lean
#check @Strips11.M6Any.chain_of_shortest
#check @Strips11.M6Any.length_le_of_shortest_cheap
#check @Strips11.M6Any.minLen_le_of_exists_cheap
#check @Strips11.M6Any.minLen_le_n_mul_succ_of_exists_two
#check @Strips11.M6Any.minLen_le_n_mul_succ_of_all_two

-- ChainClass.lean
#check @Strips11.ChainClass.reach_all_of_chain
#check @Strips11.ChainClass.oneClass_of_chain

-- ChainCount.lean
#check @Strips11.ChainCount.step_key
#check @Strips11.ChainCount.pair_aux
#check @Strips11.ChainCount.count_pair
#check @Strips11.ChainCount.chain_bound
#check @Strips11.ChainCount.ringT_lower_any
#check @Strips11.ChainCount.ringT_minLen_second
#check @Strips11.ChainCount.minLen_chain_lower
#check @Strips11.ChainCount.chain_one_class
#check @Strips11.ChainCount.chain_bound_cap
#check @Strips11.ChainCount.no_chain_certifies_P8
#check @Strips11.ChainCount.no_chain_certifies_closedTrack8
#check @Strips11.ChainCount.ringT_lower_third
#check @Strips11.ChainCount.ringT_one_class
#check @Strips11.ChainCount.Weaken.T3_violates

-- ChainFamily.lean
#check @Strips11.Witness.chainTask_solvable
#check @Strips11.Witness.chainTask_minLen

-- ChainNoWaste.lean
#check @Strips11.M8Chain.exists_shorter_of_gap
#check @Strips11.M8Chain.exists_shorter_of_notgoallit
#check @Strips11.M8Chain.nowaste
#check @Strips11.M8Chain.nowaste_at
#check @Strips11.M8Chain.no_later_write_of_unread

-- ChainProfile.lean
#check @Strips11.M7Profile.exists_shortest_chain
#check @Strips11.M7Profile.exists_iterate_eq
#check @Strips11.M7Profile.length_le_of_wcnt_le
#check @Strips11.M7Profile.exists_plan_le_sq_add_of_wcnt_two

-- Charge.lean
#check @Strips11.M8Charge.G4.strongDep_gateT4
#check @Strips11.M8Charge.G4.length_lower_aux
#check @Strips11.M8Charge.G4.minLen_ge
#check @Strips11.M8Charge.G4.minLen_le
#check @Strips11.M8Charge.G4.minLen_eq
#check @Strips11.M8Charge.G6.strongDep_gateT6
#check @Strips11.M8Charge.G6.length_lower_aux
#check @Strips11.M8Charge.G6.minLen_ge
#check @Strips11.M8Charge.G6.minLen_le
#check @Strips11.M8Charge.G6.minLen_eq
#check @Strips11.M8Charge.G6.no_repreparation

-- Chip.lean
#check @Strips11.M4Chip.defect_togStep
#check @Strips11.M4Chip.chipStep_defect
#check @Strips11.M4Chip.chip_valid_iff_toggle
#check @Strips11.M4Chip.chipRun_defect
#check @Strips11.M4Chip.chip_shortest_iff_toggle
#check @Strips11.M4Chip.step_eq_togStep
#check @Strips11.M4Chip.bij_plan_chip
#check @Strips11.M4Chip.mkActs_spec
#check @Strips11.M4Chip.chip_seq_two_way
#check @Strips11.M4Chip.bij_shortest_plan_chip
#check @Strips11.M4Chip.chipCycle_iff_toggle
#check @Strips11.M4Chip.chipCycle_set
#check @Strips11.M4Chip.xor_cross
#check @Strips11.M4Chip.defect_eq_iff
#check @Strips11.Gauge2.same_chip_config
#check @Strips11.Gauge2.chip_empty
#check @Strips11.Gauge2.gauge_obstruction

-- ChipCover.lean
#check @Strips11.ChipCycle.defect_togStep
#check @Strips11.ChipCycle.recoding_not_exact
#check @Strips11.defect_not

-- ChipExact.lean
#check @Strips11.M6Exact.balance_step
#check @Strips11.M6Exact.balance_law
#check @Strips11.M6Exact.length_ge_pot
#check @Strips11.M6Exact.flow_realisable
#check @Strips11.M6Exact.exists_play_of_profile
#check @Strips11.M6Exact.chip_exact_distance
#check @Strips11.M6Exact.chip_minLen_eq

-- ClassMax.lean
#check @Strips11.ClassMax.minLen_le_two_pow_sub_one
#check @Strips11.ClassMax.N2.T_minLen
#check @Strips11.ClassMax.N3.T_minLen
#check @Strips11.ClassMax.N4.T_minLen
#check @Strips11.ClassMax.N5.T_minLen
#check @Strips11.ClassMax.classMax_two_upper
#check @Strips11.ClassMax.classMax_two
#check @Strips11.ClassMax.classMax_three
#check @Strips11.ClassMax.classMax_four
#check @Strips11.ClassMax.n5_record
#check @Strips11.ClassMax.N4.oneClass

-- ClassWitness.lean
#check @Strips11.Witness.chainTask2_isRank
#check @Strips11.Witness.chainTask2_effectsDetermined
#check @Strips11.Witness.flipTask_minLen

-- Closed14.lean
#check @Strips11.Closed14.T_minLen
#check @Strips11.Closed14.oneClass
#check @Strips11.Closed14.record

-- ClosedChain.lean
#check @Strips11.ClosedChain.chainStep_succ_val
#check @Strips11.ClosedChain.chainStep_val
#check @Strips11.ClosedChain.wvar_chainStep_eq_add
#check @Strips11.ClosedChain.mem_chainVars_of_le
#check @Strips11.ClosedChain.chainVars_dedup_eq
#check @Strips11.ClosedChain.lev_eq_n_add_laps
#check @Strips11.ClosedChain.N4W.lev_i0
#check @Strips11.ClosedChain.N4W.shortest_plan_with_deep_chain
#check @Strips11.ClosedChain.N4W.n4_depth_lower

-- Condensation.lean
#check @Strips11.M6.run_mono
#check @Strips11.M6.lfinal_append
#check @Strips11.M6.repeated_literal_confined

-- Consume.lean
#check @Strips11.Consume.terminal_effect_mem_goal
#check @Strips11.Consume.card_terms_le_goal
#check @Strips11.Consume.length_le_goal_mul_depth
#check @Strips11.Consume.minLen_le_goal_mul_justDepth
#check @Strips11.Consume.length_le_goal_mul_n_add
#check @Strips11.Consume.length_le_sum_rho_goal
#check @Strips11.Consume.minLen_le_sum_rank_goal
#check @Strips11.Consume.rhoStar_le_effVars_card
#check @Strips11.Consume.minLen_le_goal_mul_effVars_of_acyclic
#check @Strips11.Consume.minLen_le_of_depthBound
#check @Strips11.Consume.not_depthBound_one
#check @Strips11.Consume.not_depthBound_of_superquadratic
#check @Strips11.Consume.sum_card_filter_le
#check @Strips11.Consume.two_mul_minLen_le_sharp_of_acyclic
#check @Strips11.Consume.two_mul_minLen_add_sharp_of_acyclic
#check @Strips11.Consume.goalVars_eq_of_tri

-- Copy6.lean
#check @Strips11.M4Copy6.T_minLen
#check @Strips11.M4Copy6.no_negation
#check @Strips11.M4Copy6.not_ranked

-- Copy6OC.lean
#check @Strips11.Copy6OC.reach_zero
#check @Strips11.Copy6OC.reach_of_zero
#check @Strips11.Copy6OC.oneClass_copy6

-- CopyCore.lean
#check @Strips11.CopyCore.pot_step
#check @Strips11.CopyCore.tgRun_pot
#check @Strips11.CopyCore.exists_plan_length_le_of_copyCore
#check @Strips11.CopyCore.minLen_le_of_copyCore
#check @Strips11.CopyCore.exists_plan_length_le_of_varRank
#check @Strips11.CopyCore.minLen_le_cubic_of_core
#check @Strips11.CopyCore.exTask_bound

-- CoreRank.lean
#check @Strips11.CoreRank.ranked_brTask
#check @Strips11.CoreRank.minLen_le_sum_rho_acts
#check @Strips11.CoreRank.suffix_short
#check @Strips11.CoreRank.main_aux
#check @Strips11.CoreRank.minLen_le_of_unipolar_core
#check @Strips11.CoreRank.minLen_le_cubic
#check @Strips11.CoreRank.minLen_le_of_one_unipolar
#check @Strips11.CoreRank.minLen_le_quadratic_of_one_unipolar
#check @Strips11.CoreRank.exT_cyclic
#check @Strips11.CoreRank.exT_minLen_le

-- Cost.lean
#check @Strips11.Witness.polyPlans_iff_polyRuns
#check @Strips11.Witness.verifyFrom_spec
#check @Strips11.Witness.verify_spec
#check @Strips11.Witness.verifyFrom_cost
#check @Strips11.Witness.verify_cost
#check @Strips11.Witness.inNP_of_polyPlans

-- CountA3.lean
#check @Strips11.A3Count.nsplit_add_labels_le_pairsAll
#check @Strips11.A3Count.length_add_labels_le_pairsAll_add_moves
#check @Strips11.A3Count.step_determined
#check @Strips11.A3Count.lfinal_determines_start
#check @Strips11.A3Count.polyPlans_of_excess_poly
#check @Strips11.A3Count.polyPlans_of_polyExc'
#check @Strips11.A3Count.polyPlans_of_poly_moves

-- DelFirst.lean
#check @Strips11.M4Del.chipRun_frame
#check @Strips11.M4Del.chipRun_not_mem_of_false
#check @Strips11.M4Del.chip_kcount_le_one
#check @Strips11.M4Del.prv_mem_take
#check @Strips11.M4Del.togRun_delFirst
#check @Strips11.M4Del.gauge_eq_xor
#check @Strips11.M4Del.togValid_delFirst
#check @Strips11.M4Del.tog_all_two_short
#check @Strips11.M4Del.tog_exists_kcount_le_one
#check @Strips11.M4Del.minLen_le_of_bij

-- DemandAlt.lean
#check @Strips11.DemandAlt.alt_sublist
#check @Strips11.DemandAlt.wcnt_le_alt_reads

-- Dense.lean
#check @Strips11.Dense.lev_zero
#check @Strips11.Dense.not_intraClassBound

-- DetEffect.lean
#check @Strips11.DetEffect.val_ne_of_block
#check @Strips11.DetEffect.writes_card_le_one
#check @Strips11.DetEffect.length_le_card
#check @Strips11.DetEffect.minLen_le_card

-- Dichotomy.lean
#check @Strips11.Witness.dichotomy_product_bound

-- Distance.lean
#check @Strips11.Witness.legal_step
#check @Strips11.Witness.dp_le_succ_of_legal
#check @Strips11.Witness.exists_legal_of_dp_pos

-- Elim.lean
#check @Strips11.Elim.solves_of_solves_eraseLit_of_frozen
#check @Strips11.Elim.minLen_eraseLit_of_frozen
#check @Strips11.Elim.filter_valid_run
#check @Strips11.Elim.minLen_dropWriters_of_unread
#check @Strips11.Elim.run_append_singleton
#check @Strips11.Elim.solves_eraseGoalsVar_of_last
#check @Strips11.Elim.minLen_eraseGoalsVar_add_one_le
#check @Strips11.Elim.last_step_var_has_goal
#check @Strips11.Elim.hfreeze_indispensable
#check @Strips11.Elim.twoGoal_marginal_ge
#check @Strips11.Elim.no_variable_elimination
#check @Strips11.Elim.twoGoal6_all_read_written
#check @Strips11.Elim.sum_writes_eq_length
#check @Strips11.Elim.sum_reads_eq_length
#check @Strips11.Elim.no_bounded_deletion_increment
#check @Strips11.Elim.elim_class_excludes_all_read_written
#check @Strips11.Elim.minLen_le_succ_of_backchain
#check @Strips11.Elim.goals_do_not_add_up

-- EngCert11.lean
#check @Strips11.EngCert11.not_bound_half_sq_add_three

-- EngCert9.lean
#check @Strips11.EngCert9.T_minLen

-- Engine7.lean
#check @Strips11.M1A3Engine.excess2
#check @Strips11.M1A3Engine.E2_polyExc_six

-- EngineFamily.lean
#check @Strips11.M10Engine.engine_len_even
#check @Strips11.M10Engine.engine_len_odd
#check @Strips11.M10Engine.engine_headline

-- ExcDecomp.lean
#check @Strips11.M2Exc.pairsAll_eq
#check @Strips11.M2Exc.stepTok_mem_stepPairs
#check @Strips11.M2Exc.excess_decomp
#check @Strips11.M2Exc.excess_eq_repeats_sub
#check @Strips11.M2Exc.polyPlans_iff_repeatBound
#check @Strips11.M2Exc.engine7_moves_token2

-- ExcLower.lean
#check @Strips11.M1Exc.minLen_le_mul_goal_card_add_excess
#check @Strips11.M1Exc.Path6_excess_ge_nine

-- Excess8.lean
#check @Strips11.Excess8.T_minLen
#check @Strips11.Excess8.run_ok
#check @Strips11.Excess8.pair_len
#check @Strips11.Excess8.excess_summary

-- ExcessLocal.lean
#check @Strips11.M13.excess_identity
#check @Strips11.M13.excess_le_moves
#check @Strips11.M13.polyExc_iff_repeat

-- Final2.lean
#check @Strips11.Final2.chainPos_inj
#check @Strips11.Final2.dep_cycle_of_repeat
#check @Strips11.Final2.lev_le_n_add_cycPos
#check @Strips11.Final2.laps_le_cycPos
#check @Strips11.Final2.lev_le_n_add_cycWrites
#check @Strips11.Final2.lev_le_n_of_acyclicD'
#check @Strips11.Final2.isPoly_form
#check @Strips11.Final2.polyPlans_of_cyclic_bound
#check @Strips11.Final2.polyPlans_of_sum_laps_poly
#check @Strips11.Final2.polyPlans_of_laps_poly
#check @Strips11.Final2.polyPlans_of_cycWrites_bound

-- FirstLast.lean
#check @Strips11.FirstLast.wcnt_le_of_FL
#check @Strips11.FirstLast.polyPlans_of_firstLast

-- FlipProfile.lean
#check @Strips11.FlipProfile.prefInj_of_shortest
#check @Strips11.FlipProfile.cancel_of_step_ne
#check @Strips11.FlipProfile.head_not_write
#check @Strips11.FlipProfile.two_mul_wcnt_le
#check @Strips11.FlipProfile.two_mul_wcnt_le_two_pow
#check @Strips11.FlipProfile.wcnt_le_two_pow_sub_one
#check @Strips11.FlipProfile.wcnt_eq_imp_hamiltonian
#check @Strips11.FlipProfile.wcnt_le_two_pow_sub_one_sub_one
#check @Strips11.FlipProfile.exists_wcnt_ge
#check @Strips11.FlipProfile.profile_sandwich
#check @Strips11.FlipProfile.length_le_mul_of_wcnt_le
#check @Strips11.FlipProfile.minLen_le_mul_of_profile
#check @Strips11.FlipProfile.profile_imp_length
#check @Strips11.FlipProfile.length_imp_profile
#check @Strips11.FlipProfile.polyPlans_iff_profile
#check @Strips11.FlipProfile.N2_attains
#check @Strips11.FlipProfile.Path6_profile
#check @Strips11.FlipProfile.Path7_profile

-- FlipRank.lean
#check @Strips11.Witness.flips_le_of_plan
#check @Strips11.Witness.tgRun_length_le_pot_flip
#check @Strips11.Witness.exists_plan_length_le_of_copyRank
#check @Strips11.Witness.exists_plan_length_le_four_n_sq
#check @Strips11.Witness.flipPairTask_copyRank

-- FlipTrack.lean
#check @Strips11.M12Flip.fl_mem
#check @Strips11.M12Flip.writer_one
#check @Strips11.M12Flip.writer_k
#check @Strips11.M12Flip.wc_chain

-- FloorSharp.lean
#check @Strips11.M2Sharp.floor_sharp
#check @Strips11.M2Sharp.no_uniform_slack

-- ForcedAlt.lean
#check @Strips11.ForcedAlt.forced_alt

-- FormDict.lean
#check @Strips11.Witness.polyReloc_of_relocGoalBound
#check @Strips11.Witness.holeBound_one_of_relocGoalBound
#check @Strips11.Witness.polyPlans_of_relocGoalBound
#check @Strips11.Witness.inNP_of_relocGoalBound
#check @Strips11.Witness.polyPlans_of_relocHoleSq
#check @Strips11.Witness.inNP_of_relocHoleSq
#check @Strips11.Witness.threeForms
#check @Strips11.Witness.no_quadratic_bound_below
#check @Strips11.Witness.le_of_holeBound
#check @Strips11.Witness.not_holeBound_of_mul_lt
#check @Strips11.Witness.constant_window
#check @Strips11.Witness.T8_reloc_nG
#check @Strips11.Witness.open_target

-- GRneAlias.lean
#check @Strips11.grne_forms

-- Gap.lean
#check @Strips11.M4Gap.gateT_step
#check @Strips11.M4Gap.gateT_not_posRanked
#check @Strips11.M4Gap.P_step
#check @Strips11.M4Gap.P_not_posRanked
#check @Strips11.M4Gap.Pcut_posRanked
#check @Strips11.M4Gap.gateTcut_posRanked

-- GateExact.lean
#check @Strips11.M5Gate.wc01_aux
#check @Strips11.M5Gate.wc_f0_ge
#check @Strips11.M5Gate.gateT_lower_core
#check @Strips11.M5Gate.gateT_minLen_even
#check @Strips11.M5Gate.gateT_minLen_odd
#check @Strips11.M5Gate.gateT_minLen_exact
#check @Strips11.M5Gate.gateT_ceiling_gap
#check @Strips11.M5Gate.gateT_closed_track_attains

-- GateFree.lean
#check @Strips11.M5Gate.wcnt_rcnt_aux
#check @Strips11.M5Gate.wcnt_le_rcnt
#check @Strips11.M5Gate.trunc
#check @Strips11.M5Gate.skip
#check @Strips11.M5Gate.exists_shorter_plan
#check @Strips11.M5Gate.noBadPair_of_minLen
#check @Strips11.M5Gate.mem_acts_of_valid
#check @Strips11.M5Gate.wcnt_le_succ_sum_fiber
#check @Strips11.M5Gate.gdep_step
#check @Strips11.M5Gate.fiber_sum_apply
#check @Strips11.M5Gate.sum_transient_le
#check @Strips11.M5Gate.minLen_le_sq_add_cycle_writes_noGate
#check @Strips11.M5Gate.minLen_le_mul_add_of_injective
#check @Strips11.M5Gate.ledger_gap

-- GateLower.lean
#check @Strips11.M4GateLow.wc_last_ge_two
#check @Strips11.M4GateLow.two_mul_sum_range_pred
#check @Strips11.M4GateLow.gateT_minLen_ge
#check @Strips11.M4GateLow.gateT_minLen_bracket

-- GatePos.lean
#check @Strips11.M2Gate.wcnt_le_source_of_notMem
#check @Strips11.M2Gate.wcnt_le_iterate_of_notMem
#check @Strips11.M2Gate.excess_eq_zero
#check @Strips11.M2Gate.wcnt_le_iterate_add_excess
#check @Strips11.M2Gate.minLen_le_sq_add_cycle_writes_add_excess
#check @Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gateSet
#check @Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gatePos
#check @Strips11.M2Gate.RingInstance.writeFrom_gate
#check @Strips11.M2Gate.RingInstance.gatePos_ringT
#check @Strips11.M2Gate.RingInstance.srcMap_ringT
#check @Strips11.M2Gate.RingInstance.wcnt_wave
#check @Strips11.M2Gate.RingInstance.wcnt_fullPlan
#check @Strips11.M2Gate.RingInstance.noIdle_of_shortest
#check @Strips11.M2Gate.RingInstance.ringT_in_class
#check @Strips11.M2Gate.RingInstance.minLen_ringT_le_sq_add
#check @Strips11.M2Gate.RingInstance.excess_gate_ringT
#check @Strips11.M2Gate.RingInstance.ringT_reFeed_fails_shortest

-- GateScope.lean
#check @Strips11.GateScope.minLen_le_mul_of_wcnt_le
#check @Strips11.GateScope.all_cycle_mechanism_is_trivial

-- GateTrack.lean
#check @Strips11.M4Gate.sweep_run
#check @Strips11.M4Gate.rnd_run
#check @Strips11.M4Gate.planm_run
#check @Strips11.M4Gate.desc_run
#check @Strips11.M4Gate.plan_solves
#check @Strips11.M4Gate.plan_len
#check @Strips11.M4Gate.gateT_minLen_le
#check @Strips11.M4Gate.gateT_closedTrack
#check @Strips11.M4Gate.gateT_oneClass
#check @Strips11.M4Gate.gateT_not_ranked
#check @Strips11.M4Gate.gateT_record

-- Gating.lean
#check @Strips11.M3Arc.reserv_mem
#check @Strips11.M3Arc.reserv_valid
#check @Strips11.M3Arc.no_block_of_gate
#check @Strips11.M3Arc.wcnt_le_two_of_gating
#check @Strips11.M3Arc.minLen_le_mul_of_gating
#check @Strips11.M3Arc.minLen_le_sq_add
#check @Strips11.M3Arc.chain_iterate
#check @Strips11.M3Arc.sum_range_succ_iterate
#check @Strips11.M3Arc.two_gate_sum
#check @Strips11.M3Arc.minLen_le_two_gate
#check @Strips11.M3Arc.sharp6_bound

-- GatingG.lean
#check @Strips11.M3G.two_mul_sum_rank
#check @Strips11.M3G.iterate_zero_eq
#check @Strips11.M3G.iterate_eq_self_lt
#check @Strips11.M3G.gap_eq_of_succ_iterate
#check @Strips11.M3G.gap_inj
#check @Strips11.M3G.dg_exists
#check @Strips11.M3G.wcnt_le_add_dg
#check @Strips11.M3G.dg_le_rank
#check @Strips11.M3G.two_mul_sum_dg_le
#check @Strips11.M3G.sum_wcnt_le_of_cheap
#check @Strips11.M3G.sum_wcnt_le
#check @Strips11.M3G.minLen_le_of_gates
#check @Strips11.M3G.minLen_le_of_cheap_at
#check @Strips11.M3G.minLen_le_one_gate
#check @Strips11.M3G.minLen_le_of_card_gates
#check @Strips11.M3G.minLen_le_two_gate_of_pair
#check @Strips11.M3G.one_gate_sum
#check @Strips11.M3G.length_le_sharp_via_rank
#check @Strips11.M3G.minLen_le_one_gate'
#check @Strips11.M3G.sharp6_attains_G_bound
#check @Strips11.M3G.sharp6_G_law_applies
#check @Strips11.M3G.sharp6_via_two_gate_law
#check @Strips11.M3G.one_gate_law_tight_four
#check @Strips11.M3G.one_gate_law_tight_six
#check @Strips11.M3G.one_gate_law_tight_eight
#check @Strips11.M3G.one_gate_law_sharp_four
#check @Strips11.M3G.one_gate_law_sharp_six
#check @Strips11.M3G.one_gate_law_sharp_eight

-- Gauge.lean
#check @Strips11.minLen_gauge
#check @Strips11.exists_gauge_init_false
#check @Strips11.minLen_le_of_init_false
#check @Strips11.polyPlans_of_init_false
#check @Strips11.minLen_acts_mono

-- Grne2.lean
#check @Strips11.Grne2.E7_reloc_lower
#check @Strips11.Grne2.E7_minLen
#check @Strips11.Grne2.E7_every_deletion_expensive
#check @Strips11.Grne2.not_GRne_two
#check @Strips11.Grne2.not_GRne_two'
#check @Strips11.Grne2.E7_increment_profile

-- GuardDet.lean
#check @Strips11.GuardDet.no_block_of_guard
#check @Strips11.GuardDet.writes_card_le_two
#check @Strips11.GuardDet.length_le_two_mul
#check @Strips11.GuardDet.minLen_le_two_mul

-- HLegs.lean
#check @Strips11.M4H.cut_sufZero
#check @Strips11.M4H.h2_legs
#check @Strips11.M4H.h12
#check @Strips11.M4H.cut_legs12
#check @Strips11.M4H.hlegs_shift
#check @Strips11.M4H.tail_bound_step12
#check @Strips11.M4H.two_goal_law_of_leg3
#check @Strips11.M4H.tail_law_of_leg3

-- HamCriterion.lean
#check @Strips11.HamCrit.rank_step_le
#check @Strips11.HamCrit.rank_run_le
#check @Strips11.HamCrit.minLen_le_of_step_plan
#check @Strips11.HamCrit.dist_ge_of_shortest
#check @Strips11.HamCrit.minLen_fullTaskOf_le
#check @Strips11.HamCrit.minLen_fullTaskOf_ge
#check @Strips11.HamCrit.minLen_fullTaskOf_eq
#check @Strips11.HamCrit.exists_geodesicEnum_of_minLen_top
#check @Strips11.HamCrit.exists_minLen_top_iff
#check @Strips11.HamCrit.exists_geodesicEnum_four
#check @Strips11.HamCrit.minLen_ge_of_potential
#check @Strips11.HamCrit.minLen_fullTaskOf_ge_via_potential
#check @Strips11.HamCrit.minLen_taskOf_eq
#check @Strips11.HamCrit.minLen_ne_top_of_no_geodesicEnum
#check @Strips11.HamCrit.minLen_fullTaskOf_image_eq
#check @Strips11.HamCrit.exists_geodesicDatum_of_minLen_top
#check @Strips11.HamCrit.minLen_ne_top_of_no_geodesicDatum
#check @Strips11.HamCrit.minLen_ne_top_of_no_geodesicDatum_zero

-- Hamming.lean
#check @Strips11.Increment.not_GR
#check @Strips11.Increment.minLen_le_of_GRne
#check @Strips11.Increment.polyPlans_of_GRne
#check @Strips11.Increment.inNP_of_GRne
#check @Strips11.Increment.minLen_restrict_fullTask_eq_zero
#check @Strips11.Increment.dist_eq_increment
#check @Strips11.Increment.minLen_fullTask_le_of_GRU
#check @Strips11.Increment.not_GRU_of_dist_gt
#check @Strips11.Increment.minLen_le_of_singleton_goal
#check @Strips11.Increment.valid_of_noBreak
#check @Strips11.Increment.goal_of_spawnCert
#check @Strips11.Increment.solves_of_spawnCert
#check @Strips11.Increment.exists_plan_le_card
#check @Strips11.Increment.not_Dichotomy
#check @Strips11.Increment.dichotomy_product_bound_on
#check @Strips11.Increment.not_GRne_zero
#check @Strips11.Increment.valid_of_preOk
#check @Strips11.Increment.solves_of_supplyCert
#check @Strips11.Increment.exists_plan_le_card_of_supplyCert
#check @Strips11.Increment.preOk_of_noBreak

-- Hole6.lean
#check @Strips11.HoleSix.T6_reloc_lower
#check @Strips11.HoleSix.T6_violates
#check @Strips11.HoleSix.not_reloc_le_n_mul_goalCard
#check @Strips11.HoleSix.T6_minLen
#check @Strips11.HoleSix.no_len_le_n_mul_goalCard
#check @Strips11.HoleSix.T6_not_rankable

-- Hole8.lean
#check @Strips11.Hole8.T8_reloc_lower
#check @Strips11.Hole8.T8_minLen
#check @Strips11.Hole8.T8_sharp

-- HoleBound.lean
#check @Strips11.Witness.minLen_le_succ_of_total_goal
#check @Strips11.Witness.minLen_le_of_holeBound
#check @Strips11.Witness.polyPlans_of_holeBound
#check @Strips11.Witness.inNP_of_holeBound
#check @Strips11.Witness.minLen_le_two_n_of_goal_card_le_one

-- HubCert.lean
#check @Strips11.HubCert.hub_forced

-- IdealDelete.lean
#check @Strips11.IdealDelete.ideal_delete_valid
#check @Strips11.IdealDelete.ideal_odd

-- IdealOpt.lean
#check @Strips11.IdealOpt.projI_valid
#check @Strips11.IdealOpt.projR_valid
#check @Strips11.IdealOpt.ideal_opt

-- Interface.lean
#check @Strips11.Interface.minLen_le_add_of_plans
#check @Strips11.Interface.le_minLen_add
#check @Strips11.Interface.minLen_add_of_readOnly
#check @Strips11.NoTruth.not_solvable_of_needsTrue
#check @Strips11.NoTruth.not_solvable_of_fixed
#check @Strips11.NoTruth.laneTask_not_solvable

-- Inv.lean
#check @Strips11.M3Inv.good_step
#check @Strips11.M3Inv.inv_valid
#check @Strips11.M3Inv.solves_last
#check @Strips11.M3Inv.ones_last
#check @Strips11.M3Inv.pass_full_aux
#check @Strips11.M3Inv.passes_full
#check @Strips11.M3Inv.ones_every
#check @Strips11.M3Inv.minLen_ge_n

-- IvCross.lean
#check @Strips11.M1Iv.leg2_crossing
#check @Strips11.M1Iv.leg2_length
#check @Strips11.M1Iv.minLen_three_ge
#check @Strips11.M1Iv.minLen_three_leg

-- Justify.lean
#check @Strips11.Justify.exists_read_between
#check @Strips11.Justify.justR_inj
#check @Strips11.Justify.lev_succ
#check @Strips11.Justify.exists_term_iter
#check @Strips11.Justify.card_level_le_terms
#check @Strips11.Justify.card_eq_sum_lev
#check @Strips11.Justify.card_terms_le
#check @Strips11.Justify.card_terms_le_written
#check @Strips11.Justify.lev_le_length
#check @Strips11.Justify.length_le_n_mul_depth
#check @Strips11.Justify.length_le_written_mul_depth
#check @Strips11.Justify.exists_shortest_justified
#check @Strips11.Justify.minLen_le_n_mul_justDepth
#check @Strips11.Justify.polyPlans_of_polyDepth
#check @Strips11.Justify.polyPlans_of_depthBound
#check @Strips11.Justify.inNP_of_depthBound
#check @Strips11.Justify.lev_eq_distinct_add_laps
#check @Strips11.Justify.lev_le_n_add_laps
#check @Strips11.Justify.depth_le_n_add
#check @Strips11.Justify.polyPlans_of_lapBound

-- KFlip.lean
#check @Strips11.M2K.step_eff_val
#check @Strips11.M2K.all_bad_trivial
#check @Strips11.M2K.boot_cases
#check @Strips11.M2K.plan_of_false
#check @Strips11.M2K.arith_two
#check @Strips11.M2K.two_mul_minLen_le
#check @Strips11.M2K.gateT_bound'

-- KShape.lean
#check @Strips11.KShape.deletion_increment
#check @Strips11.KShape.marginal_ratio
#check @Strips11.KShape.no_linear_goal_cost
#check @Strips11.KShape.not_GRne
#check @Strips11.KShape.exists_goal_card_eq_tri
#check @Strips11.KShape.shape
#check @Strips11.KShape.lap_quadratic
#check @Strips11.KShape.T_helper_last
#check @Strips11.KShape.not_GRpoly_of_lt_tri
#check @Strips11.KShape.polyPlans_of_GRpoly
#check @Strips11.KShape.shape_sandwich
#check @Strips11.KShape.not_exists_GRne
#check @Strips11.KShape.polyPlans_of_GRpoly_tri
#check @Strips11.KShape.holeBoundPoly_quadratic
#check @Strips11.KShape.level_bound_iff
#check @Strips11.KShape.exists_free_deletion

-- Kernel.lean
#check @Strips11.M1Kernel.writes_le_one_of_unread
#check @Strips11.M1Kernel.minLen_succ_le_of_writeBound
#check @Strips11.M1Kernel.minLen_succ_le_kernel
#check @Strips11.M1Kernel.minLen_le_pow_kernel
#check @Strips11.M1Kernel.minLen_le_quadratic_of_few_read
#check @Strips11.M1Kernel.writes_le_one_of_notMem_kernel

-- KernelCascade.lean
#check @Strips11.M7K.step_AL
#check @Strips11.M7K.kernel_aux
#check @Strips11.M7K.kernel_cascade
#check @Strips11.M7K.FR_lic
#check @Strips11.M7K.FR_init_aligned
#check @Strips11.M7K.FR_mem_goal
#check @Strips11.M7K.FR_lower
#check @Strips11.M7K.FR_exact
#check @Strips11.M7K.level_law
#check @Strips11.M7K.chain_length_le
#check @Strips11.M7K.copy_ring_level

-- L4Energy.lean
#check @Strips11.M5L4.eff_length_le
#check @Strips11.M5L4.exists_plan_length_le_of_descends
#check @Strips11.M5L4.not_descends_of_conflict
#check @Strips11.M5L4.path6_not_descends
#check @Strips11.M5L4.path6_not_descends_reachable
#check @Strips11.M5L4.p6_long_runs

-- Laps.lean
#check @Strips11.M4Laps.pairsAll_card_le
#check @Strips11.M4Laps.exists_labelled_run
#check @Strips11.M4Laps.polyPlans_of_polyExc
#check @Strips11.M4Laps.inNP_of_polyExc

-- LapsAppend.lean
#check @Strips11.M3Append.pairs_card_step
#check @Strips11.M3Append.pairsAll_append_card_le
#check @Strips11.M3Append.excess_append_ge

-- LastOrder.lean
#check @Strips11.LastOrder.exists_last_write
#check @Strips11.LastOrder.post_unique
#check @Strips11.LastOrder.pre_len_unique
#check @Strips11.LastOrder.dep_later
#check @Strips11.LastOrder.dep_rank_lt
#check @Strips11.LastOrder.no_dep_cycle
#check @Strips11.LastOrder.no_neg_total_rel
#check @Strips11.LastOrder.no_neg_total
#check @Strips11.LastOrder.exists_nonneg_last_write
#check @Strips11.LastOrder.minLen_posTask
#check @Strips11.LastOrder.positive_does_not_point_backward
#check @Strips11.LastOrder.exists_plan_from_gState
#check @Strips11.LastOrder.exists_plan_card_of_schedule
#check @Strips11.LastOrder.minLen_le_of_schedule
#check @Strips11.LastOrder.minLen_cycTask

-- LastStep.lean
#check @Strips11.LastStep.last_eff_mem_goal
#check @Strips11.LastStep.last_pre_ne_eff
#check @Strips11.LastStep.last_pre_trichotomy
#check @Strips11.LastStep.minLen_le_succ_of_flip
#check @Strips11.LastStep.increment_le_one_or_helper
#check @Strips11.LastStep.exists_increment_le_one_of_no_helper
#check @Strips11.LastStep.polyPlans_iff_totalGoal
#check @Strips11.LastStep.exists_sibling_of_card
#check @Strips11.LastStep.minLen_le_of_goalCard_pred_bound
#check @Strips11.LastStep.holeBound_of_goalCard_pred
#check @Strips11.LastStep.minLen_le_of_totalGoal_bound

-- LevMech.lean
#check @Strips11.LevMech.level_card_eq_sum_levCard
#check @Strips11.LevMech.length_le_depth_mul_mult
#check @Strips11.LevMech.posCnt_le_depth_mul_mult
#check @Strips11.LevMech.exists_shortest_length_le
#check @Strips11.LevMech.levels_gt_of_sq_lt_minLen
#check @Strips11.LevMech.path6_levels
#check @Strips11.LevMech.not_levelBound_one
#check @Strips11.LevMech.polyPlans_of_levelBound
#check @Strips11.LevMech.minLen_le_justDepth_mul_of_mult
#check @Strips11.LevMech.minLen_le_sq_of_bounds
#check @Strips11.LevMech.levelBound_of_depthBound
#check @Strips11.LevMech.wcnt_eq_sum_positions
#check @Strips11.LevMech.wcnt_eq_posCnt
#check @Strips11.LevMech.wcnt_le_depth_mul_mult
#check @Strips11.LevMech.levMult_le_wcnt

-- LexPot.lean
#check @Strips11.LexPot.lex_run_bound
#check @Strips11.LexPot.lex_minLen_bound
#check @Strips11.LexPot.not_descends_of_cycle
#check @Strips11.LexPot.not_descends_of_same_pre
#check @Strips11.LexPot.gateT_effective_cycle
#check @Strips11.LexPot.gateT_no_potential
#check @Strips11.LexPot.gateT_no_lex_potential
#check @Strips11.LexPot.eff_append
#check @Strips11.LexPot.gateT_long_runs

-- LitPotential.lean
#check @Strips11.Witness.litPotential_le_length

-- Locks.lean
#check @Strips11.M3Lock.established_only_by_own_eff
#check @Strips11.M3Lock.broken_only_by_own_pre
#check @Strips11.M3Lock.frozen_no_consumption
#check @Strips11.M3Lock.step_potential
#check @Strips11.M3Lock.countC_le_countW_add
#check @Strips11.M3Lock.countC_le_countW
#check @Strips11.M3Lock.frozen_one_writer
#check @Strips11.M3Lock.pinned_label
#check @Strips11.M3Lock.full_only_flips
#check @Strips11.M3Lock.consumption_forces_rebuild
#check @Strips11.M3Lock.consumption_le_consumer
#check @Strips11.M3Lock.engine1_rebuild_plus

-- M10Cert.lean
#check @Strips11.M10Cert.T_minLen
#check @Strips11.M10Cert.edge_0_7
#check @Strips11.M10Cert.T_oneClass
#check @Strips11.M10Cert.runBound_at

-- M10Cycle.lean
#check @Strips11.M10Cycle.dep'_of_justR
#check @Strips11.M10Cycle.transGen_of_rIter
#check @Strips11.M10Cycle.eq_of_same_term_of_noCycle
#check @Strips11.M10Cycle.wcnt_le_n_of_noCycle
#check @Strips11.M10Cycle.exists_dep_cycle_of_n_lt
#check @Strips11.M10Cycle.wcnt_le_n_of_acyclicD'_recovered
#check @Strips11.M10Cycle.exists_shortest_profile_at_of_noCycle

-- M10Girth.lean
#check @Strips11.M10Girth.wvar_rIter_succ_ne
#check @Strips11.M10Girth.card_le_half_of_no_adjacent
#check @Strips11.M10Girth.count_chainVars_le_half
#check @Strips11.M10Girth.alt_count
#check @Strips11.M10Girth.fiber_card_le_half_lev
#check @Strips11.M10Girth.wcnt_le_terms_add_sum_min
#check @Strips11.M10Girth.polyPlans_of_sum_min
#check @Strips11.M10Girth.half_bound_sharp
#check @Strips11.M10Girth.acts_cases
#check @Strips11.M10Girth.acts_pre_track
#check @Strips11.M10Girth.depV_hub_hub_iff
#check @Strips11.M10Girth.depV_track_to_hub_false
#check @Strips11.M10Girth.transGen_track
#check @Strips11.M10Girth.cycle_vertex_is_hub
#check @Strips11.M10Girth.cycle_vertex_card_le_five
#check @Strips11.M10Girth.depV_two_cycle
#check @Strips11.M10Girth.no_constant_cycle_length_profile_bound
#check @Strips11.M10Girth.no_constant_scc_size_profile_bound

-- M10Tent.lean
#check @Strips11.M10Tent.tail_ge_of_tent
#check @Strips11.M10Tent.minLen_T_eq_tri_of_tent
#check @Strips11.M10Tent.noIdle_of_shortest
#check @Strips11.M10Tent.zeros_le_ones_succ
#check @Strips11.M10Tent.tail_ge_of_zero_counts

-- M11Ring.lean
#check @Strips11.M11Ring.step_le
#check @Strips11.M11Ring.phi_run_le
#check @Strips11.M11Ring.hdist_stepH
#check @Strips11.M11Ring.hdist_run_le
#check @Strips11.M11Ring.mem_goal_hub
#check @Strips11.M11Ring.ring_plan_length_ge
#check @Strips11.M11Ring.ring_minLen_ge
#check @Strips11.M11Ring.ring_no_linear_bound
#check @Strips11.M11Ring.every_var_on_cycle
#check @Strips11.M11Ring.ring4_minLen

-- M11Sum.lean
#check @Strips11.M11Sum.rIter_succ_shift
#check @Strips11.M11Sum.chainVars_succ
#check @Strips11.M11Sum.laps_succ
#check @Strips11.M11Sum.laps_antitone
#check @Strips11.M11Sum.laps_eq_zero_iff
#check @Strips11.M11Sum.transGen_of_chain_repeat
#check @Strips11.M11Sum.wcnt_le_card_add_sum_laps
#check @Strips11.M11Sum.card_le_terms
#check @Strips11.M11Sum.polyPlans_of_sum_laps_chain_count
#check @Strips11.M11Sum.polyPlans_of_sumLapsPoly
#check @Strips11.M11Sum.exists_deepest
#check @Strips11.M11Sum.exists_deepest_set
#check @Strips11.M11Sum.sumlaps_le_card_mul_length
#check @Strips11.M11Sum.exists_sumLapsPoly_of_polyPlans

-- M13.lean
#check @Strips11.M13.step_ne_self_of_prefInj
#check @Strips11.M13.eff_val_eq_not
#check @Strips11.M13.noIdle_of_prefInj
#check @Strips11.M13.run_eq_parity
#check @Strips11.M13.run_eq_self_of_forall_even
#check @Strips11.M13.no_even_window
#check @Strips11.M13.acts_card_le
#check @Strips11.M13.polyPlans_of_noSelf_mult_const
#check @Strips11.M13.mult_bound_of_wcnt_bound
#check @Strips11.M13.polyPlans_of_multBound
#check @Strips11.M13.MultBound_of_wcntV
#check @Strips11.M13.MultBound_of_length
#check @Strips11.M13.minLen_le_of_multBound
#check @Strips11.M13.mult_bound_single_goal
#check @Strips11.M13.mult_bound_of_le_five
#check @Strips11.M13.polyPlans_of_sum_laps_quadratic
#check @Strips11.M13.polyPlans_of_avgMultBound
#check @Strips11.M13.mult_bound_of_noCycle
#check @Strips11.M13.polyPlans_of_sum_laps_poly

-- M14Lap.lean
#check @Strips11.M14Lap.laps_ge_lev_sub_card
#check @Strips11.M14Lap.exists_chain_laps_ge
#check @Strips11.M14Lap.Eng9R.lev_P0
#check @Strips11.M14Lap.Eng9R.chainVars_sub
#check @Strips11.M14Lap.Eng9R.laps_P0
#check @Strips11.M14Lap.Eng10R.lev_P0
#check @Strips11.M14Lap.Eng10R.chainVars_sub
#check @Strips11.M14Lap.Eng10R.laps_P0
#check @Strips11.M14Lap.Eng11R.lev_P0
#check @Strips11.M14Lap.Eng11R.chainVars_sub
#check @Strips11.M14Lap.Eng11R.laps_P0
#check @Strips11.M14Lap.Eng12R.lev_P0
#check @Strips11.M14Lap.Eng12R.chainVars_sub
#check @Strips11.M14Lap.Eng12R.laps_P0
#check @Strips11.M14Lap.lapBound_false
#check @Strips11.M14Lap.exists_shortest_plan_with_28_laps
#check @Strips11.M14Lap.chain_length_eq_profile

-- M14Split.lean
#check @Strips11.M14Split.stepAt_pre
#check @Strips11.M14Split.succSet_card_le_rcnt
#check @Strips11.M14Split.count_chainVars_le_rcnt
#check @Strips11.M14Split.laps_le_sum_rcnt
#check @Strips11.M14Split.lev_le_add_sum_rcnt
#check @Strips11.M14Split.depth_le_of_read_bound
#check @Strips11.M14Split.minLen_le_of_read_bound
#check @Strips11.M14Split.polyPlans_of_readBound
#check @Strips11.M14Split.wcnt_le_n_add_sum_rcnt
#check @Strips11.M14Split.wcnt_le_n_add_sum_laps
#check @Strips11.M14Split.sum_rcnt_eq_length
#check @Strips11.M14Split.engine10_rcnt_four
#check @Strips11.M14Split.chain_repeat_on_dep_cycle
#check @Strips11.M14Split.engine_read_load_family
#check @Strips11.M14Split.fiber_card_le_count
#check @Strips11.M14Split.wcnt_le_sum_chaincount
#check @Strips11.M14Split.polyPlans_of_sum_chaincount
#check @Strips11.M14Split.sum_chaincount_le_succ_of_sum_laps

-- M16Fiber.lean
#check @Strips11.M16Fiber.fiber_card_le_laps
#check @Strips11.M16Fiber.wcnt_le_terms_add_sum_laps
#check @Strips11.M16Fiber.justified_of_shortest
#check @Strips11.M16Fiber.polyPlans_of_sum_laps

-- M16Lap.lean
#check @Strips11.M16Lap.minLen_eq
#check @Strips11.M16Lap.chainVars_plan
#check @Strips11.M16Lap.laps_exact
#check @Strips11.M16Lap.lap_four
#check @Strips11.M16Lap.not_forall_laps_le_three

-- M16P2.lean
#check @Strips11.M16P2.step_congr_off
#check @Strips11.M16P2.step_subcube
#check @Strips11.M16P2.enabled_congr
#check @Strips11.M16P2.crossing_guards_two_cycle
#check @Strips11.M16P2.crossing_guards_not_acyclic
#check @Strips11.M16P2.guard_at
#check @Strips11.M16P2.effect_at
#check @Strips11.M16P2.value_const
#check @Strips11.M16P2.sat_const
#check @Strips11.M16P2.occur_sep_eff
#check @Strips11.M16P2.occur_sep_off
#check @Strips11.M16P2.ham_le_length
#check @Strips11.M16P2.wcnt_mod_two
#check @Strips11.M16P2.ham_eq_sum_mod
#check @Strips11.M16P2.length_eq_ham_add_two_waste
#check @Strips11.M16P2.wcnt_le_others_add_one
#check @Strips11.M16P2.two_mul_wcnt_le_ham_waste
#check @Strips11.M16P2.ham_le_segment
#check @Strips11.M16P2.window_two_var
#check @Strips11.M16P2.face_corner_two
#check @Strips11.M16P2.polyPlans_of_waste

-- M1Cyclic.lean
#check @Strips11.M1Cyclic.sum_laps_le_cyclic_steps
#check @Strips11.M1Cyclic.exists_max_lev
#check @Strips11.M1Cyclic.exists_deepest_cover
#check @Strips11.M1Cyclic.wcnt_le_terms_add_cyclic_steps
#check @Strips11.M1Cyclic.polyPlans_of_cyclic_steps_bound
#check @Strips11.M1Cyclic.cyclicSteps_implies_sumLaps
#check @Strips11.M1Cyclic.sumLaps_implies_profile
#check @Strips11.M1Cyclic.sumLaps_implies_polyPlans
#check @Strips11.M1Cyclic.profile_implies_polyPlans
#check @Strips11.M1Cyclic.cyclicSteps_implies_polyPlans
#check @Strips11.M1Cyclic.polyPlans_of_cyclic_wcnt_bound
#check @Strips11.M1Cyclic.depthBound_implies_polyPlans
#check @Strips11.M1Cyclic.laps_le_cyclic_steps
#check @Strips11.M1Cyclic.sum_laps_eq_sum_cyclic_excess
#check @Strips11.M1Cyclic.sum_laps_add_incidences_le_cyclic_wcnt
#check @Strips11.M1Cyclic.lev_le_n_add_cyclic_steps
#check @Strips11.M1Cyclic.depth_le_n_add_cyclic_steps
#check @Strips11.M1Cyclic.sumLapsProp_of_acyclicD'
#check @Strips11.M1Cyclic.polyPlans_of_poly_wcnt
#check @Strips11.M1Cyclic.polyPlans_of_poly_wcnt_noSelf
#check @Strips11.M1Cyclic.polyPlans_of_constructed_profile
#check @Strips11.M1Cyclic.sum_count_le_card_add_cyclic_wcnt

-- M1Gate.lean
#check @Strips11.M1Gate.gfold_clears

-- M1Geo.lean
#check @Strips11.M1Geo.no_single_step_shortcut
#check @Strips11.M1Geo.run_const_of_nowrite
#check @Strips11.M1Geo.one_subcube_holds_all
#check @Strips11.M1Geo.sum_wcnt_eq_length
#check @Strips11.M1Geo.sum_blocks_eq_length_add
#check @Strips11.M1Geo.engine10_route_obstruction
#check @Strips11.M1Geo.payment_lp_unbounded
#check @Strips11.M1Geo.engine10_payment_tight

-- M1Hub.lean
#check @Strips11.M1Hub.hub_lower

-- M1Hunt.lean
#check @Strips11.M1Hunt.counterexample_needs_long_plan
#check @Strips11.M1Hunt.boundary_wcnt

-- M1Lap.lean
#check @Strips11.M1Lap.lt_nxt_of
#check @Strips11.M1Lap.justR_eq_some_of
#check @Strips11.M1Lap.justR_eq_none_of
#check @Strips11.M1Lap.le_lev_of_rIter
#check @Strips11.M1Lap.le_laps_of_lev_ge
#check @Strips11.M1Lap.iter
#check @Strips11.M1Lap.lev_eq
#check @Strips11.M1Lap.chainVars_mem_iff
#check @Strips11.M1Lap.laps_eq_24
#check @Strips11.M1Lap.lap_bound_refuted_at_10
#check @Strips11.M1Lap.lap_counterexample
#check @Strips11.M1Lap.wcnt_eq_depth_at_engine
#check @Strips11.M1Lap.polyPlans_of_depthBound_route
#check @Strips11.M1Lap.polyPlans_of_lapBound_linear
#check @Strips11.M1Lap.polyDepth_of_polyPlans
#check @Strips11.M1Lap.polyPlans_of_lapBound

-- M1Plan.lean
#check @Strips11.M1Plan.plan_cost

-- M2Delta.lean
#check @Strips11.M2Delta.srcMap_of_srcUniq
#check @Strips11.M2Delta.dep_eq_source
#check @Strips11.M2Delta.reach_eq_iterate
#check @Strips11.M2Delta.isDPath_reach
#check @Strips11.M2Delta.path_mem_orbit
#check @Strips11.M2Delta.path_unique_of_length
#check @Strips11.M2Delta.between_writes_pre_eq
#check @Strips11.M2Delta.between_writes_idle
#check @Strips11.M2Delta.wcnt_le_source
#check @Strips11.M2Delta.RingObstruction.ringT_pre_eq
#check @Strips11.M2Delta.RingObstruction.srcUniq_ringT
#check @Strips11.M2Delta.RingObstruction.ringT_not_noGate
#check @Strips11.M2Delta.RingObstruction.ringT_reFeed_fails
#check @Strips11.M2Delta.wcnt_cons'
#check @Strips11.M2Delta.minLen_le_depth_add_cycle_writes
#check @Strips11.M2Delta.minLen_le_mul_add_of_cycle_writes
#check @Strips11.M2Delta.exists_cycle_iterate
#check @Strips11.M2Delta.minLen_le_sq_add_cycle_writes

-- M2Gap.lean
#check @Strips11.M2Gap.valid_of_agree_off
#check @Strips11.M2Gap.step_pair_eq
#check @Strips11.M2Gap.run_drop_pair
#check @Strips11.M2Gap.valid_drop_pair
#check @Strips11.M2Gap.exists_shorter_of_gap_unread
#check @Strips11.M2Gap.read_between_writes
#check @Strips11.M2Gap.short_gap_of_gap
#check @Strips11.M2Gap.exists_local_gap
#check @Strips11.M2Gap.decomp_of_gap
#check @Strips11.M2Gap.local_write_read_write

-- M2Half.lean
#check @Strips11.M2Half.inv_aux
#check @Strips11.M2Half.minLen_ge_double

-- M2Last.lean
#check @Strips11.M2Last.run_apply_of_not_writes
#check @Strips11.M2Last.run_apply_eq_of_writes
#check @Strips11.M2Last.valid_of_agree_on_reads
#check @Strips11.M2Last.exists_shorter_of_agree
#check @Strips11.M2Last.not_shortest_of_eq_states
#check @Strips11.M2Last.exists_shorter_of_write_unread_after
#check @Strips11.M2Last.write_justified
#check @Strips11.M2Last.write_read_after_of_not_goal
#check @Strips11.M2Last.last_step_writes_goal
#check @Strips11.M2Last.wcnt_le_one_of_unread
#check @Strips11.M2Last.last_step_not_nonGoal
#check @Strips11.M2Last.cex_rcnt_ge
#check @Strips11.M2Last.cex_offending_read

-- M2Norm.lean
#check @Strips11.M2Norm.sat_xlit
#check @Strips11.M2Norm.step_xact
#check @Strips11.M2Norm.minLen_xT
#check @Strips11.M2Norm.exists_init_zero
#check @Strips11.M2Norm.exists_total_goal
#check @Strips11.M2Norm.exists_normal_form
#check @Strips11.M2Norm.classBound_of_normal_form

-- M2ReadCur.lean
#check @Strips11.M2ReadCur.sideOther_add_wcnt_le
#check @Strips11.M2ReadCur.sideOther_add_sideOther_add_wcnt
#check @Strips11.M2ReadCur.rcntV_le_sideOther
#check @Strips11.M2ReadCur.rcntV_add_wcnt_le_length
#check @Strips11.M2ReadCur.three_mul_wcnt_le_two_mul_length
#check @Strips11.M2ReadCur.two_mul_wcnt_le_via_reads
#check @Strips11.M2ReadCur.read_currency_dominated
#check @Strips11.M2ReadCur.sum_rcntV_eq_length
#check @Strips11.M2ReadCur.six_mul_le_length_of_wcnt

-- M2Swap.lean
#check @Strips11.M2Swap.solves_swap_prefix
#check @Strips11.M2Swap.wsumFrom_swap_lt
#check @Strips11.M2Swap.exists_noImp
#check @Strips11.M2Swap.wcnt_le_cntPairs_aux
#check @Strips11.M2Swap.exists_wcnt_le_cntPairs

-- M2TwoGoal.lean
#check @Strips11.M2TwoGoal.trueLits_injective
#check @Strips11.M2TwoGoal.card_cfg_le_finset
#check @Strips11.M2TwoGoal.card_cfg_le_two
#check @Strips11.M2TwoGoal.minLen_le_card_cfg
#check @Strips11.M2TwoGoal.minLen_le_two_goal
#check @Strips11.M2TwoGoal.card_finset_le_card
#check @Strips11.M2TwoGoal.card_cfg_le_choose
#check @Strips11.M2TwoGoal.minLen_le_goal_card

-- M3Audit.lean
#check @Strips11.M3Audit.profile_four_n_of_le_five
#check @Strips11.M3Audit.exists_noSelf_ge_wcnt
#check @Strips11.M3Audit.noSelf_attains_twelve_at_six
#check @Strips11.M3Audit.wcnt_ge_of_sum_le
#check @Strips11.M3Audit.eight_top_balanced

-- M3Eng7.lean
#check @Strips11.M3Eng7.length_lower_aux
#check @Strips11.M3Eng7.T_minLen
#check @Strips11.M3Eng7.plan_writes_15
#check @Strips11.M3Eng7.P2n_fails_at_seven
#check @Strips11.M3Eng7.writes_lower_aux
#check @Strips11.M3Eng7.T_writes_four_ge
#check @Strips11.M3Eng7.P2n_fails_every_plan_at_seven
#check @Strips11.M3Eng7.no_plan_below_two_n

-- M3Gate9.lean
#check @Strips11.M3Gate9.TK_minLen

-- M3Hunt.lean
#check @Strips11.M3Hunt.not_oneClass_of_sink
#check @Strips11.M3Hunt.eng9_not_oneClass
#check @Strips11.M3Hunt.ladder_outside_class

-- M3P2nFalse.lean
#check @Strips11.M3P2n.P2n_fails
#check @Strips11.M3P2n.not_P2n
#check @Strips11.M3P2n.P2n_fails_every_plan
#check @Strips11.M3P2n.profile_const_ge_three

-- M3Rank.lean
#check @Strips11.M3T.InF_step
#check @Strips11.M3T.rho_run
#check @Strips11.M3T.first_one_ge
#check @Strips11.M3T.minLen_Tail_ge
#check @Strips11.M3T.minLen_T_ge_three

-- M3Rec9.lean
#check @Strips11.M3Rec9.T_minLen

-- M3Rep.lean
#check @Strips11.M3Rep.key_run_take_mem_projKeys
#check @Strips11.M3Rep.two_mul_card_projKeys_ge
#check @Strips11.M3Rep.wcnt_le_card_projKeys
#check @Strips11.M3Rep.wcnt_le_min_card_repeats
#check @Strips11.M3Rep.doubled_le_card_projKeys
#check @Strips11.M3Rep.wcnt_le_doubled_le_card
#check @Strips11.M3Rep.two_mul_doubled_le
#check @Strips11.M3Rep.two_mul_wcnt_le_of_dual
#check @Strips11.M3Rep.min_card_repeats_pair
#check @Strips11.M3Rep.wcnt_eq_zero_of_card_eq
#check @Strips11.M3Rep.card_eq_of_wcnt_eq_zero
#check @Strips11.M3Rep.card_ge_half
#check @Strips11.M3Rep.card_gt_of_long
#check @Strips11.M3Rep.dual_collapses_of_long
#check @Strips11.M3Rep.wcnt_le_four_n_of_short
#check @Strips11.M3Rep.profile_four_n_of_minLen
#check @Strips11.M3Rep.minLen_le_of_repeats
#check @Strips11.M3Rep.N2_dual_tight
#check @Strips11.M3Rep.Path6_dual_gap
#check @Strips11.M3Rep.Path6_max_repeats
#check @Strips11.M3Rep.engine7_repeats_ge
#check @Strips11.M3Rep.engine7_repeat_attained
#check @Strips11.M3Rep.Record52_repeat_attained

-- M3Splice.lean
#check @Strips11.M3Splice.exists_shorter_of_agree_of_unwritten
#check @Strips11.M3Splice.exists_shorter_of_agree_recovered
#check @Strips11.M3Splice.exists_separator_of_shortest
#check @Strips11.M3Splice.proj_pair_needs_read_or_goal
#check @Strips11.M3Splice.not_written_of_not_read
#check @Strips11.M3Splice.exists_read_after_of_proj_agree
#check @Strips11.M3Splice.write_read_after_of_later_write

-- M3Zero.lean
#check @Strips11.M3Z.zero_parent
#check @Strips11.M3Z.zero_height_aux
#check @Strips11.M3Z.zero_height
#check @Strips11.M3Z.valid_append_right
#check @Strips11.M3Z.minLen_ge_three_halves

-- M4AuditFindings.lean
#check @Strips11.M4Audit.srcAt_funSrc_noOpFree_necessary
#check @Strips11.M4Audit.not_gating_of_bijLicence
#check @Strips11.M4Audit.EffCycle.effMap_singleSCC_bij
#check @Strips11.M4Audit.EffCycle.effMap_singleSCC_iterate_n
#check @Strips11.M4Audit.EffCycle.effMap_singleSCC_conj
#check @Strips11.M4Audit.Levels.hjust_of_shortest
#check @Strips11.M4Audit.Levels.minLen_le_n_mul_depth_of_shortest
#check @Strips11.M4Audit.Levels.justDepth_le_depth_of_shortest
#check @Strips11.M4Audit.Levels.levels_gt_of_sq_lt_minLen_every

-- M4Boundary.lean
#check @Strips11.M4Audit.Boundary.minLen_le_one
#check @Strips11.M4Audit.Boundary.minLen_le_of_bij_all

-- M4Freeze.lean
#check @Strips11.M4Freeze.window_length_le
#check @Strips11.M4Freeze.length_le_two_pow_support
#check @Strips11.M4Freeze.support_ge_of_length
#check @Strips11.M4Freeze.minLen_le_two_pow_support
#check @Strips11.M4Freeze.wcnt_le_two_pow_support
#check @Strips11.M4Freeze.four_step_three
#check @Strips11.M4Freeze.cex_needs_support
#check @Strips11.M4Freeze.wcnt_le_two_pow_pred
#check @Strips11.M4Freeze.profile_of_small_support
#check @Strips11.M4Freeze.window_segment
#check @Strips11.M4Freeze.window_support_ge

-- M4Lip.lean
#check @Strips11.M4Lip.wcnt_le_of_srcAt_funSrc
#check @Strips11.M4Lip.wcnt_le_of_tgtAt
#check @Strips11.M4Lip.lip_at_edge
#check @Strips11.M4Lip.srcAt_of_srcMap
#check @Strips11.M4Lip.wcnt_le_source_of_fun
#check @Strips11.M4Lip.srcAt_closedTrack
#check @Strips11.M4Lip.wcnt_le_iterate
#check @Strips11.M4Lip.minLen_le_of_srcMap_arc
#check @Strips11.M4Lip.length_le_of_srcMap_arc
#check @Strips11.M4Lip.sharp6_funSrc_needed
#check @Strips11.M4Lip.tn5_srcAt_needed

-- M4Lit.lean
#check @Strips11.M4Lit.action_det
#check @Strips11.M4Lit.pre_eq_eff_of_justR
#check @Strips11.M4Lit.litDep_of_justR
#check @Strips11.M4Lit.dep'_of_litDep
#check @Strips11.M4Lit.chainLitAt_succ_dep
#check @Strips11.M4Lit.chainLitAt_succ_var_ne
#check @Strips11.M4Lit.nxt_wlit_twin
#check @Strips11.M4Lit.twin_written_between
#check @Strips11.M4Lit.chainLitAt_inj_of_noTwin
#check @Strips11.M4Lit.card_occ_le_twin
#check @Strips11.M4Lit.occ_le_twin_of_singlePolarity
#check @Strips11.M4Lit.occ_le_offchain_twin

-- M4Profile.lean
#check @Strips11.M4Profile.key_step_self
#check @Strips11.M4Profile.wcnt_add_card_projKeys_le
#check @Strips11.M4Profile.wcnt_le_length_sub_card
#check @Strips11.M4Profile.shortest_two_bounds
#check @Strips11.M4Profile.repeats_imp_p2n
#check @Strips11.M4Profile.valid_iff_sat_start
#check @Strips11.M4Profile.run_agree_off
#check @Strips11.M4Profile.run_agree_of_no_write_then
#check @Strips11.M4Profile.solve_erase_write
#check @Strips11.M4Profile.exists_decomp_last_write
#check @Strips11.M4Profile.exists_two_writes_decomp
#check @Strips11.M4Profile.wcnt_le_one_of_shortest
#check @Strips11.M4Profile.minLen_le_of_noCross
#check @Strips11.M4Profile.copy2_bounds_attained
#check @Strips11.M4Profile.Path6_repeat_sharper
#check @Strips11.M4Profile.valid_of_agree_off
#check @Strips11.M4Profile.solve_erase_write_noRead
#check @Strips11.M4Profile.wcnt_le_one_of_shortest_mix
#check @Strips11.M4Profile.N2_repeat_tight

-- M4Rung.lean
#check @Strips11.M4Rung.wcnt_le_four_mul_of_le_five
#check @Strips11.M4Rung.six_le_of_four_mul_lt_wcnt

-- M4Table.lean
#check @Strips11.M4Table.class_collapses_of_all_bipolar
#check @Strips11.M4Table.not_class_of_all_bipolar
#check @Strips11.M4Table.gateT_not_unipolar
#check @Strips11.M4Table.gateT_coreRank_excluded
#check @Strips11.M4Table.ringT_dep_nxt
#check @Strips11.M4Table.ringT_not_unipolar
#check @Strips11.M4Table.ringT_coreRank_excluded
#check @Strips11.M4Table.flipT_dep_nxt
#check @Strips11.M4Table.flipT_not_unipolar
#check @Strips11.M4Table.flipT_coreRank_excluded
#check @Strips11.M4Table.Pn_not_unipolar
#check @Strips11.M4Table.Pn_not_acyclicD
#check @Strips11.M4Table.Pn_coreRank_excluded
#check @Strips11.M4Table.up_eff_true
#check @Strips11.M4Table.plan_good
#check @Strips11.M4Table.T_unipolar_last

-- M5Assembly.lean
#check @Strips11.M5Assembly.polyPlans_of_sum_laps_cyclic
#check @Strips11.M5Assembly.wcnt_le_terms_add_fiber_budget
#check @Strips11.M5Assembly.polyPlans_of_fiber_budget
#check @Strips11.M5Assembly.chainVars_nodup_of_acyclicD'
#check @Strips11.M5Assembly.laps_eq_zero_of_acyclicD'
#check @Strips11.M5Assembly.sum_laps_eq_zero_of_acyclicD'
#check @Strips11.M5Assembly.fiber_card_le_one_of_noCycle
#check @Strips11.M5Assembly.fiber_budget_zero_of_acyclicD'
#check @Strips11.M5Assembly.wcnt_le_terms_of_acyclicD'
#check @Strips11.M5Assembly.chainVar_inj_of_noCycle
#check @Strips11.M5Assembly.laps_le_cycPos
#check @Strips11.M5Assembly.sum_laps_le_cycPos
#check @Strips11.M5Assembly.lev_le_card_acts_of_injective
#check @Strips11.M5Assembly.champion_chain_labels_repeat
#check @Strips11.M5Assembly.polyPlans_of_cycPos_linear
#check @Strips11.M5Assembly.polyPlans_of_budget_cyclic

-- M5Cert.lean
#check @Strips11.M5Cert.T_minLen
#check @Strips11.M5Cert.edge_0_1
#check @Strips11.M5Cert.T_oneClass
#check @Strips11.M5Cert.runBound_at

-- M5Exact.lean
#check @Strips11.M5Exact.exists_shortest_play
#check @Strips11.M5Exact.chipLen_eq_min_pval
#check @Strips11.M5Exact.exists_unused_site_of_shortest
#check @Strips11.M5Exact.reachable_iff
#check @Strips11.M5Exact.chipCycle_true
#check @Strips11.M5Exact.toggle_unused_site_of_goal
#check @Strips11.M5Exact.sq_le_chipLen_half
#check @Strips11.M5Exact.chipLen_half_exact

-- M5Mult.lean
#check @Strips11.M5Mult.wcnt_le_card_mul
#check @Strips11.M5Mult.writers_card_le
#check @Strips11.M5Mult.unit_multiplicity_route
#check @Strips11.M5Mult.exists_repeat_of_wcnt_gt
#check @Strips11.M5Mult.engine7_some_action_four

-- M5Pad.lean
#check @Strips11.M5Pad.padding_survives

-- M5Refeed.lean
#check @Strips11.M5Refeed.rcnt_le_sum_wcnt_dep
#check @Strips11.M5Refeed.wcnt_le_one_add_sum_dep
#check @Strips11.M5Refeed.wcnt_le_one_of_no_dep
#check @Strips11.M5Refeed.rcnt_le_sum_srcSet_add_other
#check @Strips11.M5Refeed.wcnt_le_srcSet_add_other
#check @Strips11.M5Refeed.wcnt_le_one_of_source_cold
#check @Strips11.M5Refeed.T4_minLen
#check @Strips11.M5Refeed.rankStep_false
#check @Strips11.M5Refeed.T4_slack_tight
#check @Strips11.M5Refeed.T4_dep_tight
#check @Strips11.M5Refeed.wcnt_ge_of_weighted_potential
#check @Strips11.M5Refeed.T4_every_plan_two
#check @Strips11.M5Refeed.rankStep_false_every

-- M5Stay.lean
#check @Strips11.M5Stay.noIdle_alternates
#check @Strips11.M5Stay.wcntV_balanced
#check @Strips11.M5Stay.wcntV_balanced_of_shortest
#check @Strips11.M5Stay.cex_both_written
#check @Strips11.M5Stay.cex_both_read
#check @Strips11.M5Stay.both_written_half
#check @Strips11.M5Stay.both_read_half
#check @Strips11.M5Stay.proj_visit_two
#check @Strips11.M5Stay.proj_write_inj
#check @Strips11.M5Stay.exists_ne_of_two_writes

-- M6Audit.lean
#check @Strips11.M6Audit.hot_of_top
#check @Strips11.M6Audit.no_uniform_of_top
#check @Strips11.M6Audit.flip_bound_iff
#check @Strips11.M6Audit.no_top_of_flip_bound
#check @Strips11.M6Audit.uniform_bound_necessary
#check @Strips11.M6Audit.p4n_excludes_top
#check @Strips11.M6Audit.one_goal_no_gain
#check @Strips11.M6Audit.forall_form_imp_exists_form
#check @Strips11.M6Audit.p2n_exists_form_false

-- M6Boundary.lean
#check @Strips11.M6Boundary.bcnt_le_Phi
#check @Strips11.M6Boundary.boundary_count
#check @Strips11.M6Boundary.length_le_of_acyclic_literal
#check @Strips11.M6Boundary.exTask_boundary

-- M6Geo.lean
#check @Strips11.M6Geo.valid_drop
#check @Strips11.M6Geo.run_take_drop
#check @Strips11.M6Geo.minLen_le_of_segment
#check @Strips11.M6Geo.segment_length_le
#check @Strips11.M6Geo.prefInj_segment
#check @Strips11.M6Geo.segment_two_mul_wcnt_le

-- M6Hole.lean
#check @Strips11.M6Hole.solves_drop_hole_write
#check @Strips11.M6Hole.exists_shorter_of_unread_hole_write
#check @Strips11.M6Hole.exists_read_after_write
#check @Strips11.M6Hole.wcnt_le_rcnt_aux
#check @Strips11.M6Hole.rcnt_eq_zero_of_no_read
#check @Strips11.M6Hole.wcnt_le_rcnt_of_hole
#check @Strips11.M6Hole.wcnt_eq_zero_of_hole_of_no_read
#check @Strips11.M6Hole.wcnt_le_rcnt_add_indicator
#check @Strips11.M6Hole.read_val_in_block
#check @Strips11.M6Hole.tailReadV_of_goal_other
#check @Strips11.M6Hole.wcntV_le_rcntV_of_not_goal
#check @Strips11.M6Hole.wcntV_le_rcntV_of_hole

-- M6Rig.lean
#check @Strips11.M6Rig.pref_step
#check @Strips11.M6Rig.validP_of_valid
#check @Strips11.M6Rig.top_write_forced
#check @Strips11.M6Rig.ones_last_ge_one
#check @Strips11.M6Rig.minLen_ge_n

-- M6SelfFree.lean
#check @Strips11.M6SelfFree.noSelf_sfTask
#check @Strips11.M6SelfFree.enabled_sfTask_iff
#check @Strips11.M6SelfFree.realTog_sfTask_iff
#check @Strips11.M6SelfFree.run_cons
#check @Strips11.M6SelfFree.transfer
#check @Strips11.M6SelfFree.solvable_of_transfer
#check @Strips11.M6SelfFree.minLen_le_of_transfer
#check @Strips11.M6SelfFree.minLen_eq_of_realTog
#check @Strips11.M6SelfFree.minLen_sfTask
#check @Strips11.M6SelfFree.exists_noSelf_minLen_eq
#check @Strips11.M6SelfFree.classMax_selfFree
#check @Strips11.M6SelfFree.exists_noSelf_wcnt
#check @Strips11.M6SelfFree.noSelf_src_vars
#check @Strips11.M6SelfFree.wcnt_congr
#check @Strips11.M6SelfFree.exists_noSelf_wcnt_eq
#check @Strips11.M6SelfFree.exists_noSelf_task_blocking
#check @Strips11.M6SelfFree.exists_noSelf_task_src
#check @Strips11.M6SelfFree.profile_selfFree
#check @Strips11.M6SelfFree.minLen_le_of_goal_superset
#check @Strips11.M6SelfFree.exists_totalGoal_minLen_ge
#check @Strips11.M6SelfFree.minLen_cxTask
#check @Strips11.M6SelfFree.classMax_at_zero
#check @Strips11.M6SelfFree.noSelf_one_acts_eq_empty

-- M7Cert.lean
#check @Strips11.M7Cert.T_minLen
#check @Strips11.M7Cert.edge_0_1
#check @Strips11.M7Cert.T_oneClass
#check @Strips11.M7Cert.runBound_at

-- M7Chain.lean
#check @Strips11.M7Chain.wcnt_le_n_of_acyclicD'
#check @Strips11.M7Chain.exists_shortest_profile_of_acyclicD'
#check @Strips11.M7Chain.wcnt_le_terms_mul_succ_laps
#check @Strips11.M7Chain.wcnt_le_mul_of_laps

-- M7Gate.lean
#check @Strips11.M7Gate.gatePair_control
#check @Strips11.M7Gate.gatePair_of_gate_flip
#check @Strips11.M7Gate.T4.T_minLen
#check @Strips11.M7Gate.T4.noSelf_T4
#check @Strips11.M7Gate.T4.single_reader_law_fails
#check @Strips11.M7Gate.T4.gateFree_hypothesis_necessary
#check @Strips11.M7Gate.T4.density_attained
#check @Strips11.M7Gate.T4.gate_free_necessary
#check @Strips11.M7Gate.T4.plan_v_writes_same_literal
#check @Strips11.M7Gate.T4.dep_law_tight
#check @Strips11.M7Gate.T7.T_minLen
#check @Strips11.M7Gate.T7.no_three_bound

-- M7Mult.lean
#check @Strips11.M7Mult.exists_shortest_plan_action_mult_five

-- M7Order.lean
#check @Strips11.M7Order.stair_closed
#check @Strips11.M7Order.count_total
#check @Strips11.M7Order.tri_le_minLen_of_counts
#check @Strips11.M7Order.minLen_eq_tri_of_counts

-- M7SumLaps.lean
#check @Strips11.M7SumLaps.fiber_card_le_count
#check @Strips11.M7SumLaps.wcnt_le_sum_counts
#check @Strips11.M7SumLaps.polyPlans_of_sum_counts
#check @Strips11.M7SumLaps.termOf_eq_of_common_chain
#check @Strips11.M7SumLaps.sum_counts_le_wcnt
#check @Strips11.M7SumLaps.wcnt_eq_sum_counts
#check @Strips11.M7SumLaps.wcnt_le_terms_add_sum_laps''
#check @Strips11.M7SumLaps.sum_lev_le_length
#check @Strips11.M7SumLaps.wcnt_le_sum_lev
#check @Strips11.M7SumLaps.sum_counts_le_card_add_sum_laps
#check @Strips11.M7SumLaps.polyPlans_of_sum_laps'

-- M8Active.lean
#check @Strips11.M8Active.restrict_injOn
#check @Strips11.M8Active.card_projKeys_le_two_pow
#check @Strips11.M8Active.wcnt_le_two_pow_active
#check @Strips11.M8Active.length_le_two_pow_active
#check @Strips11.M8Active.all_written_of_big
#check @Strips11.M8Active.six_all_written
#check @Strips11.M8Active.segment_wcnt_le

-- M8Cert.lean
#check @Strips11.M8Cert.T_minLen
#check @Strips11.M8Cert.edge_0_4
#check @Strips11.M8Cert.T_oneClass
#check @Strips11.M8Cert.runBound_at

-- M8Collision.lean
#check @Strips11.M8Collision.pre_eq_of_same_reader
#check @Strips11.M8Collision.gate_pair_of_same_reader
#check @Strips11.M8Collision.same_reader_needs_reader_write
#check @Strips11.M8Collision.wcnt_le_single_reader_aux
#check @Strips11.M8Collision.wcnt_le_single_reader
#check @Strips11.M8Collision.wcnt_le_one_of_cold_single_reader
#check @Strips11.M8Collision.Eng9.gateFree_at_four
#check @Strips11.M8Collision.Eng9.readers_noAdjDup
#check @Strips11.M8Collision.Eng9.reader_block_bound_false
#check @Strips11.M8Collision.Eng9.per_reader_false
#check @Strips11.M8Collision.Eng9.per_action_false
#check @Strips11.M8Collision.Eng10.gateFree_at_four
#check @Strips11.M8Collision.Eng10.readers_noAdjDup
#check @Strips11.M8Collision.Eng10.reader_block_bound_false
#check @Strips11.M8Collision.Eng10.per_reader_false
#check @Strips11.M8Collision.Eng10.per_action_false
#check @Strips11.M8Collision.Eng11.gateFree_at_four
#check @Strips11.M8Collision.Eng11.readers_noAdjDup
#check @Strips11.M8Collision.Eng11.reader_block_bound_false
#check @Strips11.M8Collision.Eng11.per_reader_false
#check @Strips11.M8Collision.Eng11.per_action_false

-- M8Concentration.lean
#check @Strips11.M8Conc.jump_blocked
#check @Strips11.M8Conc.departure_enabled
#check @Strips11.M8Conc.departure_jump_foreign
#check @Strips11.M8Conc.jumps_agree_on_guard
#check @Strips11.M8Conc.no_jump_of_self_guard
#check @Strips11.M8Conc.single_crossing_impossible

-- M8Gate.lean
#check @Strips11.M8Gate.eng_phGo_clears
#check @Strips11.M8Gate.eng_writes_ge

-- M8RelocRefute.lean
#check @Strips11.M8.not_relocConj
#check @Strips11.M8.not_relocQuadConj
#check @Strips11.M8.not_relocOneHole
#check @Strips11.M8.not_relocOneHoleSharp
#check @Strips11.M8.not_relocPartialConj

-- M9Cert.lean
#check @Strips11.M9Cert.T_minLen
#check @Strips11.M9Cert.edge_0_4
#check @Strips11.M9Cert.T_oneClass
#check @Strips11.M9Cert.runBound_at

-- M9Laps.lean
#check @Strips11.M9Laps.Champion.champion_laps
#check @Strips11.M9Laps.polyPlans_of_laps_linear
#check @Strips11.M9Laps.polyPlans_of_lev_linear
#check @Strips11.M9Laps.depthBound_four_suffices

-- Marginal.lean
#check @Strips11.Increment.minLen_le_of_GRpoly
#check @Strips11.Increment.polyPlans_of_GRpoly
#check @Strips11.Increment.GRpoly_of_polyPlans
#check @Strips11.Increment.polyPlans_iff_exists_GRpoly
#check @Strips11.Increment.not_polyPlans_iff
#check @Strips11.Increment.polyPlans_of_GRpolyU
#check @Strips11.Increment.polyPlans_iff_exists_GRpolyU
#check @Strips11.Increment.minLen_le_succ_of_HoleBoundPoly
#check @Strips11.Increment.polyPlans_of_HoleBoundPoly
#check @Strips11.Increment.polyPlans_iff_exists_HoleBoundPoly
#check @Strips11.Increment.minLen_restrict_eq_min_flip
#check @Strips11.Increment.increment_eq_flip
#check @Strips11.Increment.polyReloc_of_RelocMarg
#check @Strips11.Increment.RelocMarg_of_polyReloc
#check @Strips11.Increment.polyReloc_iff_exists_RelocMarg

-- Mono.lean
#check @Strips11.M10Mono.mono_step
#check @Strips11.M10Mono.minLen_eq_zero_of_mono

-- N5Profile.lean
#check @Strips11.N5Profile.wcnt_plan
#check @Strips11.N5Profile.two_n_sub_one_attained_at_five

-- N6Attains.lean
#check @Strips11.N6Attains.wcnt_plan
#check @Strips11.N6Attains.two_n_attained_at_six

-- Negative.lean
#check @Strips11.tokenCount_le_of_tgRun
#check @Strips11.tokenCount_le_goal_card
#check @Strips11.occupied_set_nonincreasing
#check @Strips11.valid_append_singleton'
#check @Strips11.minLen_le_succ_of_usable_producer
#check @Strips11.Witness.reach_spec
#check @Strips11.Witness.solvesWithin_spec
#check @Strips11.not_GR_one
#check @Strips11.not_GR_two
#check @Strips11.exists_increment_le_one_of_total
#check @Strips11.exists_splits_eq_goal_card_sub
#check @Strips11.Witness.tokenCount_eq_add_splitCount
#check @Strips11.Witness.splitCount_eq_goal_card_sub
#check @Strips11.not_GRne_one
#check @Strips11.not_GRne_two

-- NetConfFree.lean
#check @Strips11.Net.minLen_le_of_confFree

-- NoFlip.lean
#check @Strips11.Witness.extAction_not_self
#check @Strips11.Witness.extState_set
#check @Strips11.Witness.step_ext_of_sat
#check @Strips11.Witness.step_ext_noop
#check @Strips11.Witness.ext_sat_pre_triv
#check @Strips11.Witness.minLen_ext
#check @Strips11.Witness.relocCount_eq_length_of_noFlip
#check @Strips11.Witness.minLen_le_of_noFlipReloc
#check @Strips11.Witness.polyPlans_of_noFlip

-- NoFreeLap.lean
#check @Strips11.M5NoFreeLap.minLen2
#check @Strips11.M5NoFreeLap.lev2_zero_ge
#check @Strips11.M5NoFreeLap.depth2_ge
#check @Strips11.M5NoFreeLap.lev2_one
#check @Strips11.M5NoFreeLap.depth2
#check @Strips11.M5NoFreeLap.laps2_zero_ge
#check @Strips11.M5NoFreeLap.no_free_lap_inequality_false
#check @Strips11.M5NoFreeLap.two_mul_depth_inequality_false

-- Normalize.lean
#check @Strips11.Witness.exists_allFalse_minLen_eq
#check @Strips11.Witness.polyPlans_of_zeroTotalBound
#check @Strips11.Witness.polyPlans_iff_zeroTotalBound
#check @Strips11.Witness.polyPlans_of_reachBound
#check @Strips11.Witness.reachBound_of_polyPlans
#check @Strips11.Witness.polyPlans_iff_reachBound

-- Occ.lean
#check @Strips11.Witness.sum_occ_eq_length
#check @Strips11.Witness.length_le_card_mul_occMax
#check @Strips11.Witness.length_le_four_mul
#check @Strips11.Witness.polyPlans_of_polyOcc
#check @Strips11.Witness.polyPlans_iff_polyOcc
#check @Strips11.Witness.polyPlans_of_occBound
#check @Strips11.Witness.polyPlans_of_repeatCeiling
#check @Strips11.Witness.occ_le_one_add_litCount
#check @Strips11.Witness.valid_get
#check @Strips11.Witness.stepwise_of_minLen
#check @Strips11.Witness.occ_le_one_add_litCount_of_minLen

-- OneClassTwoGoal.lean
#check @Strips11.M7OC.T_certified

-- P2nRefute.lean
#check @Strips11.P2nRefute.T_minLen
#check @Strips11.P2nRefute.every_shortest_plan_gt
#check @Strips11.P2nRefute.p2n_false
#check @Strips11.Rec6.T_minLen

-- P4nFinal.lean
#check @Strips11.P4nFinal.justified_of_shortest
#check @Strips11.P4nFinal.shortest_transfer
#check @Strips11.P4nFinal.polyPlans_of_noSelf_exists_const
#check @Strips11.P4nFinal.polyPlans_of_laps
#check @Strips11.P4nFinal.polyPlans_of_exists_laps

-- P4nRoute.lean
#check @Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const

-- PairAlt.lean
#check @Strips11.PairAlt.valid_delIdx
#check @Strips11.PairAlt.f1_val_ne
#check @Strips11.PairAlt.f2_false
#check @Strips11.PairAlt.card_vis_le
#check @Strips11.PairAlt.tlev_le_of_pairAlt
#check @Strips11.PairAlt.polyPlans_of_pairAlt
#check @Strips11.PairAlt.polyPlans_of_pairAlt_poly

-- ParityFloor.lean
#check @Strips11.M3Floor.length_ge_four_n_sub
#check @Strips11.M3Floor.wcnt_two_of_shortest
#check @Strips11.M3Floor.minLen_le_sq_add_of_parity_gap
#check @Strips11.M3Floor.minLen_le_sq_add_of_short

-- ParityWaste.lean
#check @Strips11.ParityWaste.run_parity
#check @Strips11.ParityWaste.minLen_parity
#check @Strips11.ParityWaste.two_mul_touched_le
#check @Strips11.ParityWaste.minLen_parity_total

-- Path6.lean
#check @Strips11.Path6.T_minLen
#check @Strips11.Path6.not_holeBound_one
#check @Strips11.Path6.holeBound_const_ge_two
#check @Strips11.Path6.T_minReloc
#check @Strips11.Path6.not_hasReloc_33

-- Path7.lean
#check @Strips11.Path7.T_minLen

-- Path8.lean
#check @Strips11.Path8.T_minLen

-- Payment.lean
#check @Strips11.Payment.wc_le_succ_rc
#check @Strips11.Payment.wc_le_succ_sum_pnbrs
#check @Strips11.Payment.two_mul_wc_le_length_add_sc
#check @Strips11.Payment.two_mul_wc_le_length
#check @Strips11.Payment.exists_shortest_payment
#check @Strips11.Payment.ClockT.batch
#check @Strips11.Payment.ClockT.length_ge
#check @Strips11.Payment.ClockT.exists_short_plan
#check @Strips11.Payment.ClockT.every_plan_long
#check @Strips11.Payment.ClockT.minLen_clock

-- Peel.lean
#check @Strips11.Reverse.tgStep_iff_revStep
#check @Strips11.Reverse.revRun_reverse
#check @Strips11.Reverse.tgRun_reverse
#check @Strips11.Reverse.exists_plan_le_iff_exists_peel_le
#check @Strips11.Reverse.exists_plan_le_iff_exists_peel_from_goal
#check @Strips11.Reverse.inNP_of_peelBound
#check @Strips11.Reverse.revStep_total
#check @Strips11.Reverse.Peel.card_add_delCount
#check @Strips11.Reverse.peel_length_eq
#check @Strips11.Reverse.plan_bound_of_peelRelocBound
#check @Strips11.Reverse.polyPlans_of_peelRelocBound
#check @Strips11.Reverse.inNP_of_peelRelocBound
#check @Strips11.Reverse.exists_peel_of_plan
#check @Strips11.Reverse.polyPlans_iff_peelRelocPoly
#check @Strips11.Reverse.inNP_of_peelRelocPoly

-- Phantom.lean
#check @Strips11.M2Phantom.not_shortRunBound_of_oneClass
#check @Strips11.M2Phantom.not_shortRunBound_half
#check @Strips11.M2Phantom.not_shortRunBound_const
#check @Strips11.M2Phantom.p_four_ge_four
#check @Strips11.M2Phantom.p_six_ge_four
#check @Strips11.M2Phantom.p_six_ge_seven

-- Phi.lean
#check @Strips11.Witness.phi_identity
#check @Strips11.Witness.exists_solve_of_repair
#check @Strips11.Witness.minLen_le_of_repair
#check @Strips11.Witness.minLen_le_repair_card
#check @Strips11.Witness.phi_le_minLen
#check @Strips11.Witness.polyPlans_of_repairBound
#check @Strips11.Witness.inNP_of_repairBound
#check @Strips11.PhiExample.T3_minLen

-- Pn6.lean
#check @Strips11.Pn6.TT_reloc_lower
#check @Strips11.Pn6.TT_reloc_exact
#check @Strips11.Pn6.TT_ratio
#check @Strips11.Pn6.rhoH_init
#check @Strips11.Pn6.TH_reloc_lower
#check @Strips11.Pn6.TH_ratio

-- Pn7.lean
#check @Strips11.Pn7.P7_minLen

-- Pn8.lean
#check @Strips11.Pn8.P8_minLen
#check @Strips11.Pn8.P8_not_acyclic
#check @Strips11.Pn8.P8_not_ranked

-- Pn9.lean
#check @Strips11.Pn9.P9_minLen

-- PnAll.lean
#check @Strips11.PnAll.minLen_even
#check @Strips11.PnAll.minLen_odd

-- PnOneClass.lean
#check @Strips11.PnOC.reach_all
#check @Strips11.PnOC.oneClass_P

-- PolyClass.lean
#check @Strips11.M1Ring.minLen_le_ringClass
#check @Strips11.M1Ring.gateT_mem_ringClass
#check @Strips11.M1Ring.gateT_bound

-- ProfBound.lean
#check @Strips11.ProfBound.wcnt_ge_of_pot
#check @Strips11.ProfBound.wcnt_ge_five
#check @Strips11.ProfBound.no_constant_profile
#check @Strips11.ProfBound.singleDSCC_Path6
#check @Strips11.ProfBound.no_uniform_profile_constant
#check @Strips11.ProfBound.sum_wcnt
#check @Strips11.ProfBound.noSelf_Path7
#check @Strips11.ProfBound.wcnt_ge_three_Path7
#check @Strips11.ProfBound.no_constant_two_canonical
#check @Strips11.ProfBound.singleDSCC_Path7
#check @Strips11.ProfBound.no_uniform_profile_two_canonical_class

-- ProfileGen.lean
#check @Strips11.M9Gen.wcnt_le_rcnt_add_one
#check @Strips11.M9Gen.chain_of_single_eff
#check @Strips11.M9Gen.length_le_of_chain_fun
#check @Strips11.M9Gen.length_le_of_chain_fun_sharp
#check @Strips11.M9Gen.minLen_le_of_effMap
#check @Strips11.M9Gen.chain_of_shortest_closedTrack
#check @Strips11.M9Gen.minLen_le_closedTrack
#check @Strips11.M9Gen.length_le_sharp_via_general
#check @Strips11.M9Gen.depReach_iterate
#check @Strips11.M9Gen.effMap_singleSCC_orbit
#check @Strips11.M9Gen.exists_wcnt_mul_le_length
#check @Strips11.M9Gen.no_length_bound_from_balance

-- Prov.lean
#check @Strips11.Prov.run_write_val
#check @Strips11.Prov.gap_read_val
#check @Strips11.Prov.gap_read_val_ne
#check @Strips11.Prov.count_le_wcntV
#check @Strips11.Prov.count_le_one_of_no_write
#check @Strips11.Prov.wcntV_le_rcntV_aux
#check @Strips11.Prov.wcntV_le_rcntV_of_minLen
#check @Strips11.Prov.wcntV_le_one_of_no_read
#check @Strips11.Prov.exists_read_literal_two_mul
#check @Strips11.Prov.filter_length_eq_sum_acnt
#check @Strips11.Prov.rcntV_le_sum_payment
#check @Strips11.Prov.wcntV_le_sum_payment
#check @Strips11.Prov.local_laws_admit_counterexample_shape

-- Pump.lean
#check @Strips11.M11Pump.repCount_add_card
#check @Strips11.M11Pump.excess_le_repCount
#check @Strips11.M11Pump.repCount_le_excess_add_card
#check @Strips11.M11Pump.polyExc_of_repeatBound
#check @Strips11.M11Pump.repeatBound_of_polyExc
#check @Strips11.M11Pump.exists_polyExc_iff_exists_repeatBound
#check @Strips11.M11Pump.runOk_relabel
#check @Strips11.M11Pump.pump_splice
#check @Strips11.M11Pump.pairsAll_eq_union
#check @Strips11.M11Pump.excess_eq_repCount_sub
#check @Strips11.M11Pump.exists_noRepeat

-- QuadAll.lean
#check @Strips11.Quad.quadT_minLen_even
#check @Strips11.Quad.quadT_minLen_odd

-- QuadFamily.lean
#check @Strips11.Quad.quadT_four_solvable
#check @Strips11.Quad.quad_no_linear_bound
#check @Strips11.Quad.quadPlan_solves
#check @Strips11.Quad.quad_solvable
#check @Strips11.Quad.copies_length
#check @Strips11.Quad.quad_minLen_upper
#check @Strips11.Quad.quad_minLen_theta
#check @Strips11.Quad.quad_minLen_lower_bound

-- QuadLaw.lean
#check @Strips11.Quad.psi_last_write
#check @Strips11.Quad.psi_step_le
#check @Strips11.Quad.psi_run_le
#check @Strips11.Quad.psi_goal_ge_even
#check @Strips11.Quad.psi_goal_ge_odd
#check @Strips11.Quad.plan_length_ge_even

-- QuadWrites2.lean
#check @Strips11.M5Quad.writes_lower_aux
#check @Strips11.M5Quad.T_writes_four_ge
#check @Strips11.M5Quad.not_quadWrites_two
#check @Strips11.M5Quad.T_minmax_writes
#check @Strips11.M5Quad.quadWrites_const_ge_three
#check @Strips11.M5Quad.totalGoal_refutes_quadWrites_two

-- Quarter.lean
#check @Strips11.chipLen_le_quarter
#check @Strips11.chipLen_half_exact_le
#check @Strips11.not_every_sheet_flip
#check @Strips11.chipLen_odd_exact

-- RankCeiling.lean
#check @Strips11.M7RC.brank_run_off
#check @Strips11.M7RC.stair_ceiling
#check @Strips11.M7RC.stair_ceiling_top
#check @Strips11.M7RC.m3_rho_attains
#check @Strips11.M7RC.sigma_max
#check @Strips11.M7RC.passage_time
#check @Strips11.M7RC.gain_le_target
#check @Strips11.M7RC.technique_max

-- Record52.lean
#check @Strips11.Record52.T_minLen
#check @Strips11.Record52.exists_minLen_52
#check @Strips11.Record52.holeBound_const_ge_52

-- Refute.lean
#check @Strips11.Refute.minLen_T
#check @Strips11.Refute.no_cheap_literal
#check @Strips11.Refute.not_GR_one
#check @Strips11.Refute.not_GRne
#check @Strips11.Refute.not_GRU

-- RefuteGoal.lean
#check @Strips11.RefuteGoal.T6_reloc_lower
#check @Strips11.RefuteGoal.not_reloc_le_n_mul_goalCard

-- RefuteHole.lean
#check @Strips11.Witness.not_relocHoleSq
#check @Strips11.Witness.not_totalGoalBound_sq
#check @Strips11.Witness.polyPlans_of_holeBoundExists
#check @Strips11.Witness.inNP_of_holeBoundExists

-- RegUnique.lean
#check @Strips11.M15.run_unique
#check @Strips11.M15.no_decomposition_space

-- Relax.lean
#check @Strips11.M4Relax.solves_of_tgRun_holds
#check @Strips11.M4Relax.polyPlans_of_polyExcSup
#check @Strips11.M4Relax.excessPoly_of_polyPlans
#check @Strips11.M4Relax.polyPlans_iff_excessPoly
#check @Strips11.M4Relax.polyPlans_iff_excessPolySup
#check @Strips11.M4Relax.inNP_of_polyExcSup
#check @Strips11.M4Relax.isGoal_of_holds_of_total
#check @Strips11.M4Relax.polyExc_of_polyExcSup_total
#check @Strips11.M4Relax.polyExc_iff_polyExcSup_total

-- Reloc.lean
#check @Strips11.no_irrelevant_block
#check @Strips11.filter_writes_le
#check @Strips11.exists_vRel_between

-- RelocCollapse.lean
#check @Strips11.M1Reloc.filter_valid_run
#check @Strips11.M1Reloc.minLen_le_relocCount
#check @Strips11.M1Reloc.minLen_le_of_hasReloc
#check @Strips11.M1Reloc.hasReloc_iff
#check @Strips11.M1Reloc.not_relocGoalSharp
#check @Strips11.M1Reloc.not_relocGR

-- RelocCore.lean
#check @Strips11.RelocCore.hasReloc_succ_of_usable
#check @Strips11.RelocCore.hasReloc_le_of_relocGR
#check @Strips11.RelocCore.polyReloc_of_relocGR
#check @Strips11.RelocCore.inNP_of_relocGR
#check @Strips11.RelocCore.relocGR_of_GRne
#check @Strips11.RelocCore.inNP_of_GRne
#check @Strips11.RelocCore.relocStep_of_totalGoal
#check @Strips11.RelocCore.inNP_of_relocConj
#check @Strips11.RelocCore.hasReloc_of_goalCard_le_pred
#check @Strips11.RelocCore.relocQuadConj_of_oneHole
#check @Strips11.RelocCore.polyReloc_of_oneHole
#check @Strips11.RelocCore.relocPartialConj_iff_oneHole
#check @Strips11.RelocCore.holeBound_two_of_oneHole
#check @Strips11.RelocCore.hasReloc_flipAt_init
#check @Strips11.RelocCore.hasReloc_succ_of_untrapped
#check @Strips11.RelocCore.relocGR_of_trapped_partial
#check @Strips11.RelocCore.relocGR_one_of_no_allTrapped

-- RelocCycle.lean
#check @Strips11.RelocCycle.hasRelCycle_of_rank
#check @Strips11.RelocCycle.rankOf_lt
#check @Strips11.RelocCycle.exists_rank_of_no_relCycle
#check @Strips11.RelocCycle.exists_rank_iff_no_relCycle
#check @Strips11.RelocCycle.exists_plan_length_le_of_no_relCycle
#check @Strips11.RelocCycle.relCycle_of_long

-- RelocNP.lean
#check @Strips11.Witness.polyPlans_iff_polyReloc
#check @Strips11.Witness.minLen_le_card_of_selfFlip

-- RelocPot.lean
#check @Strips11.RelocPot.reloc_lower_bound_aux

-- RelocSum.lean
#check @Strips11.sum_countP_writesB
#check @Strips11.sum_countP_relocReadB
#check @Strips11.length_le_relocCount_add

-- RepairGood.lean
#check @Strips11.Witness.exists_solve_of_repairGood
#check @Strips11.Witness.minLen_le_of_repairGood
#check @Strips11.Witness.polyPlans_of_repairGood
#check @Strips11.Witness.inNP_of_repairGood

-- RepairIff.lean
#check @Strips11.Witness.valid_init_irrel
#check @Strips11.Witness.exists_phi_drop_prefix
#check @Strips11.Witness.repairBoundGood_of_planBound
#check @Strips11.Witness.polyRepairGood_of_polyPlans
#check @Strips11.Witness.polyPlans_of_polyRepairGood
#check @Strips11.Witness.polyRepairGood_iff_polyPlans
#check @Strips11.Witness.repairBoundGood_of_coReachBound
#check @Strips11.Witness.coReachBound_of_planBound
#check @Strips11.Witness.polyCoReachGood_iff_polyPlans
#check @Strips11.Witness.minLen_le_n_mul_of_repairBoundGood

-- ResetRank.lean
#check @Strips11.ResetRank.run_congr_one
#check @Strips11.ResetRank.run_ne_of_shortest
#check @Strips11.ResetRank.main_aux
#check @Strips11.ResetRank.length_le_of_shortest_rank_off
#check @Strips11.ResetRank.minLen_le_of_rank_off
#check @Strips11.ResetRank.minLen_le_of_unipolar_core'
#check @Strips11.ResetRank.minLen_le_of_ignorable
#check @Strips11.ResetRank.minLen_le_of_rank_off_empty
#check @Strips11.ResetRank.Ex.exT_dep_0_1
#check @Strips11.ResetRank.Ex.exT_no_admissible_U
#check @Strips11.ResetRank.Ex.exT_minLen_le
#check @Strips11.ResetRank.minLen_le_of_ignorable_goal
#check @Strips11.ResetRank.T_not_unipolar_of_ne
#check @Strips11.ResetRank.T_coreRank_excluded
#check @Strips11.ResetRank.take_take_drop
#check @Strips11.ResetRank.block_le_two_pow
#check @Strips11.ResetRank.two_cycle_block
#check @Strips11.ResetRank.acyclicD_brTask_iff
#check @Strips11.ResetRank.ExGoal.T2_minLen_le

-- ResidFamily.lean
#check @Strips11.M5Resid.eq_orbit_of_chipValid
#check @Strips11.M5Resid.chipValid_orbit
#check @Strips11.M5Resid.togValid_iff_sweep
#check @Strips11.M5Resid.tstate_eq_tgt
#check @Strips11.M5Resid.kcount_nil
#check @Strips11.M5Resid.kcount_sweep_le
#check @Strips11.M5Resid.resid_plan
#check @Strips11.M5Resid.resid_lower
#check @Strips11.M5Resid.resid_unique
#check @Strips11.M5Resid.resid_profile
#check @Strips11.M5Resid.resid_cheap
#check @Strips11.M5Resid.resid_compl_plan
#check @Strips11.M5Resid.resid_compl_lower
#check @Strips11.M5Resid.kcount_sweep_n_sub_one
#check @Strips11.M5Resid.run_eq_togRun
#check @Strips11.M5Resid.shortest_toggle
#check @Strips11.M5Resid.resTask_plan
#check @Strips11.M5Resid.resTask_lower
#check @Strips11.M5Resid.resTask_minLen
#check @Strips11.M5Resid.resTask_c2
#check @Strips11.M5Resid.resTask_bound
#check @Strips11.M5Resid.resTask_profile
#check @Strips11.M5Resid.resTask_bound_sharp

-- Residual.lean
#check @Strips11.Witness.minLen_le_of_GR
#check @Strips11.Witness.polyPlans_of_GR
#check @Strips11.Witness.inNP_of_GR

-- RingAllInit.lean
#check @Strips11.M4RingAll.pushv_run
#check @Strips11.M4RingAll.exists_open
#check @Strips11.M4RingAll.ringG_gate_false_bound
#check @Strips11.M4RingAll.ringG_last_two_bound
#check @Strips11.M4RingAll.ringG_class_bound
#check @Strips11.M4RingAll.minLen_le_of_acts_subset
#check @Strips11.M4RingAll.minLen_le_of_ring_acts_subset
#check @Strips11.M4RingAll.ringP_bound

-- RingClass.lean
#check @Strips11.M1Ring.planG_spec
#check @Strips11.M1Ring.planG_len_two
#check @Strips11.M1Ring.sweep_solves
#check @Strips11.M1Ring.minLen_two_mul_le
#check @Strips11.M1Ring.class_bound_attained
#check @Strips11.M1Ring.sweep_solves_partial
#check @Strips11.M1Ring.solves_of_ring_acts_subset
#check @Strips11.M1Ring.dep_nxt
#check @Strips11.M1Ring.not_acyclicD
#check @Strips11.M1Ring.not_ranked
#check @Strips11.M1Ring.oneClass
#check @Strips11.M1Ring.ring_class_law
#check @Strips11.M1Ring.shortRunBound_ge
#check @Strips11.M1Ring.twist_step
#check @Strips11.M1Ring.minLen_twist
#check @Strips11.M1Ring.bne_left_inj
#check @Strips11.M1Ring.flip_reverses
#check @Strips11.M1Ring.flip_class_law
#check @Strips11.M1Ring.flipTask_eq
#check @Strips11.M1Ring.flip_class_law_apply
#check @Strips11.M1Ring.flip_bound_attained

-- RingMax.lean
#check @Strips11.M8Ring.N4.not_ranked
#check @Strips11.M8Ring.N5.not_ranked
#check @Strips11.M8Ring.N6.not_ranked
#check @Strips11.M8Ring.N7.not_ranked
#check @Strips11.M8Ring.N8.not_ranked
#check @Strips11.M8Ring.closedTrack_table

-- RingOC.lean
#check @Strips11.RingOC.oneClass_ringT

-- RingT.lean
#check @Strips11.M7.step_dj
#check @Strips11.M7.cascade_aux
#check @Strips11.M7.cascade
#check @Strips11.M7Ring.copy_of_mem
#check @Strips11.M7Ring.writeFrom_zero'
#check @Strips11.M7Ring.wave_run
#check @Strips11.M7Ring.fullPlan_run
#check @Strips11.M7Ring.init_eq_stt_last
#check @Strips11.M7Ring.lower_core
#check @Strips11.M7Ring.ringT_lower
#check @Strips11.M7Ring.ringT_upper
#check @Strips11.M7Ring.ringT_minLen

-- Round19Audit.lean
#check @Strips11.M7Audit.no_idle_droppable
#check @Strips11.M7Audit.sharp6_two_gate_runs_apply
#check @Strips11.M7Audit.chap_eq_of_between
#check @Strips11.M7Audit.chain_le_one_V8
#check @Strips11.M7Audit.class_chain_claim_false

-- Round21Audit.lean
#check @Strips11.M3Audit.N4_OneClass_exact
#check @Strips11.M3Audit.N2_OneClass_exact
#check @Strips11.M3Audit.N3_OneClass_exact
#check @Strips11.M3Audit.N5_OneClass
#check @Strips11.M3Audit.N5_OneClass_exact
#check @Strips11.M3Audit.n5_record_24_is_not_the_record
#check @Strips11.M3Audit.n5_bracket

-- Round22Audit.lean
#check @Strips11.AuditM7.exists_no_cfg_dictionary
#check @Strips11.AuditM7.noShortcut_all_actions
#check @Strips11.AuditM7.noShortcutDatum_iff
#check @Strips11.AuditM7.cfgify_is_not_monotone
#check @Strips11.AuditM7.two_mul_wcnt_le_of_shortest
#check @Strips11.AuditM7.hamiltonian_does_not_force_full_profile
#check @Strips11.AuditM7.N2_subcube
#check @Strips11.AuditM7.exists_blocking_cfg_iff_disjoint
#check @Strips11.AuditM7.acyclicD_of_causalOrder
#check @Strips11.AuditM7.subcube_classMax_two

-- Rounds.lean
#check @Strips11.Rounds.length_le_mul
#check @Strips11.Rounds.polyPlans_iff_polyWrites
#check @Strips11.Rounds.polyPlans_of_quadWrites
#check @Strips11.Rounds.length_le_acts_card_mul

-- Rules.lean
#check @Strips11.M1Rules.minLen_congr_of_acts
#check @Strips11.M1Rules.minLen_filter_noopActs
#check @Strips11.M1Rules.minLen_filter_deadGuard

-- RunBound4.lean
#check @Strips11.M2RunBound4.dep_n4
#check @Strips11.M2RunBound4.oneClass_n4
#check @Strips11.M2RunBound4.p_four_ge_seven

-- RunParam.lean
#check @Strips11.M7RunParam.justR_wave
#check @Strips11.M7RunParam.lev_wave_ge
#check @Strips11.M7RunParam.ringT_lev_ge
#check @Strips11.M7RunParam.shortRunBound_ge_succ
#check @Strips11.M7RunParam.not_shortRunBound_half
#check @Strips11.M7RunParam.not_shortRunBound_three_sub_two
#check @Strips11.M7RunParam.run_ge_table

-- RunParamGround.lean
#check @Strips11.M7Param.minLen_le_goal_mul_runBound
#check @Strips11.M7Param.minLen_le_const_mul_of_shortRunBound_const
#check @Strips11.M7Param.not_shortRunBound_const
#check @Strips11.M7Param.p_ten_gt_five_mul
#check @Strips11.M7Param.p_quarter_square
#check @Strips11.M7Param.collapse

-- Runs.lean
#check @Strips11.Runs.runs_flatten
#check @Strips11.Runs.exists_split_of_mem_runs
#check @Strips11.Runs.card_filter_le_runs
#check @Strips11.Runs.length_le_of_shortest_runs
#check @Strips11.Runs.minLen_le_of_runs
#check @Strips11.Runs.runs_length_eq_wcnt
#check @Strips11.Runs.not_dep_of_unread
#check @Strips11.Runs.ranked_of_unread_brTask
#check @Strips11.Runs.runs_length_le_add_headSlack
#check @Strips11.Runs.runs_length_le_succ_offCount
#check @Strips11.Runs.Ex4.not_solves_short
#check @Strips11.Runs.Ex4.minLen_eq_three
#check @Strips11.Runs.Ex4.read_closed
#check @Strips11.Runs.Ex4.shortest_plan_two_runs
#check @Strips11.Runs.Ex4.shortest_plan_unique
#check @Strips11.Runs.Ex4.all_shortest_two_runs
#check @Strips11.Runs.Ex4.class_A_fails
#check @Strips11.Runs.minLen_le_of_one_run
#check @Strips11.Runs.minLen_le_of_no_run
#check @Strips11.Runs.length_le_of_feedback_vertex

-- S8Chain.lean
#check @Strips11.S8Chain.pre_eq_eff_of_justR
#check @Strips11.S8Chain.chainStep_strictMono
#check @Strips11.S8Chain.chainStep_inj
#check @Strips11.S8Chain.lev_le_sum_wcnt
#check @Strips11.S8Chain.laps_le_sum_wcnt
#check @Strips11.S8Chain.wcntV_eq_card
#check @Strips11.S8Chain.chain_lit_multiplicity
#check @Strips11.S8Chain.chain_lit_walk
#check @Strips11.S8Chain.laps_add_card_le_sum_wcnt
#check @Strips11.S8Chain.polyPlans_of_chain_wcnt

-- SCC8.lean
#check @Strips11.SCC8.scc_closure
#check @Strips11.SCC8.T_minLen

-- SCCReduction.lean
#check @Strips11.SCCRed.anc_eq_iff
#check @Strips11.SCCRed.dep_wvar_justR
#check @Strips11.SCCRed.anc_subset_rIter
#check @Strips11.SCCRed.chap_mono
#check @Strips11.SCCRed.chap_eq_of_le
#check @Strips11.SCCRed.card_image_chap_le
#check @Strips11.SCCRed.fiber_card_le
#check @Strips11.SCCRed.lev_le_of_runBound
#check @Strips11.SCCRed.isPoly_succ_mul
#check @Strips11.SCCRed.justDepth_le_of_shortRunBound
#check @Strips11.SCCRed.polyPlans_of_shortRunBound
#check @Strips11.SCCRed.shortRunBound_of_polyPlans
#check @Strips11.SCCRed.polyPlans_iff_shortRunBound
#check @Strips11.SCCRed.minLen_le_of_shortRunBound
#check @Strips11.SCCRed.lev_le_of_oneClass_runBound
#check @Strips11.SCCRed.oneClass_runBound_iff_depth
#check @Strips11.SCCRed.minLen_le_of_oneClass
#check @Strips11.SCCRed.chap_const_of_wvar_eq
#check @Strips11.SCCRed.runBoundFor_one_of_acyclic
#check @Strips11.SCCRed.minLen_le_of_acyclic_via_reduction
#check @Strips11.SCCRed.path6_oneClass
#check @Strips11.SCCRed.runBound_at_six
#check @Strips11.SCCRed.not_shortRunBound_id
#check @Strips11.SCCRed.not_oneClass_minLen_le_sq

-- Sandwich.lean
#check @Strips11.Sandwich.product_sandwich
#check @Strips11.Sandwich.product_eq_minLen_of_goal_card_le_one
#check @Strips11.Sandwich.chainTask_product_eq
#check @Strips11.Sandwich.chainTask_justDepth
#check @Strips11.Sandwich.no_additive_improvement
#check @Strips11.Sandwich.product_route_equiv
#check @Strips11.Sandwich.polyDepth_of_polyPlans
#check @Strips11.Sandwich.productRoute_iff_minLenRoute
#check @Strips11.Sandwich.gateT_justDepth_lower

-- SegBound.lean
#check @Strips11.M9Seg.run_take_invariant
#check @Strips11.M9Seg.segment_bound
#check @Strips11.M9Seg.minLen_exists_two_pow_written
#check @Strips11.M9Seg.minLen_le_two_pow_split
#check @Strips11.M9Seg.minLen_le_two_pow_pred
#check @Strips11.M9Seg.minLen_le_two_pow_of_cut

-- SelfRank.lean
#check @Strips11.SelfRank.rho_lt_justR_sl
#check @Strips11.SelfRank.length_le_sum_rho_sl
#check @Strips11.SelfRank.minLen_le_sum_rank_sl
#check @Strips11.SelfRank.dep'_single
#check @Strips11.SelfRank.rhoStar'_ranked
#check @Strips11.SelfRank.minLen_le_tri_of_no_selfCycle
#check @Strips11.SelfRank.minLen_le_tri_of_acyclic_sl
#check @Strips11.SelfRank.no_repeat
#check @Strips11.SelfRank.chainVars_nodup_of_acyclicD'
#check @Strips11.SelfRank.laps_eq_zero_of_acyclicD'
#check @Strips11.SelfRank.depth_le_n_of_acyclicD'
#check @Strips11.SelfRank.chain_val
#check @Strips11.SelfRank.chain_arc
#check @Strips11.SelfRank.chain_rank_lt
#check @Strips11.SelfRank.lev_le_of_copyRank
#check @Strips11.SelfRank.depth_le_of_copyRank
#check @Strips11.SelfRank.length_le_mul_of_copyRank
#check @Strips11.SelfRank.minLen_le_mul_of_copyRank
#check @Strips11.SelfRank.minLen_le_two_n_sq_of_copyRank
#check @Strips11.SelfRank.ex_acyclicD'

-- SelfReturn.lean
#check @Strips11.M12Sep.selfs

-- Sens.lean
#check @Strips11.Witness.Sens.minLen_goalSet_le
#check @Strips11.Witness.Sens.minLen_erase_goal_le
#check @Strips11.Witness.Sens.minLen_erase_goal
#check @Strips11.Witness.Sens.increment_eq
#check @Strips11.Witness.Sens.exists_erase_minLen_le_succ_of_total
#check @Strips11.Witness.Sens.exists_restrictTask_le_succ_of_total

-- SharpChain.lean
#check @Strips11.M7Sharp.stepsTo_iterate
#check @Strips11.M7Sharp.stepsTo_inj
#check @Strips11.M7Sharp.sum_stepsTo
#check @Strips11.M7Sharp.wcnt_le_add_stepsTo
#check @Strips11.M7Sharp.sum_wcnt_agree
#check @Strips11.M7Sharp.length_le_sharp
#check @Strips11.M7Sharp.sharp_implies_old
#check @Strips11.M7Sharp.length_le_sharp_at
#check @Strips11.M7Sharp.minLen_le_sharp_at
#check @Strips11.M7Sharp.arith_two_form
#check @Strips11.M7Sharp.arith_one_form
#check @Strips11.M7Sharp.length_le_sharp_two
#check @Strips11.M7Sharp.length_le_sharp_one
#check @Strips11.M7Sharp.length_le_sharp_zero
#check @Strips11.M7Sharp.length_le_sharp_of_shortest_cheap
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_cheap
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_two
#check @Strips11.M7Sharp.minLen_le_sharp_of_all_two
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_one
#check @Strips11.M7Sharp.minLen_le_sharp_of_all_one
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_zero
#check @Strips11.M7Sharp.minLen_eq_sharp_two_four
#check @Strips11.M7Sharp.minLen_eq_sharp_two_six
#check @Strips11.M7Sharp.minLen_eq_sharp_two_eight
#check @Strips11.M7Sharp.sharp_two_attained
#check @Strips11.M7Sharp.exists_one_false

-- SignedDep.lean
#check @Strips11.M4.exists_wrong_of_negCycle
#check @Strips11.M4.allWrong_of_posCycle
#check @Strips11.M4.T2_unsolvable
#check @Strips11.M4.posAcyclic_not_sufficient
#check @Strips11.M4.T2p_unsolvable

-- SingleEffect.lean
#check @Strips11.M1C2.wcnt_le_one_of_noOpFree
#check @Strips11.M1C2.exists_shortest_chain_noop
#check @Strips11.M1C2.minLen_le_sq_of_constEffect
#check @Strips11.M1C2.exists_plan_le_sq_of_constEffect

-- SingleGoal.lean
#check @Strips11.Witness.reachSet_zero_card
#check @Strips11.Witness.reachSet_stabilises_card
#check @Strips11.Witness.reachSet_le_card
#check @Strips11.Witness.minLen_le_card_of_goal_card_le_one
#check @Strips11.Witness.chainTask2_minLen
#check @Strips11.Witness.chainTask3_minLen

-- SingleSCC6.lean
#check @Strips11.SingleSCC6.T_minLen
#check @Strips11.SingleSCC6.not_singleSCC_35
#check @Strips11.SingleSCC6.single_scc_gap

-- Spread6.lean
#check @Strips11.Spread6.satT_minLen_le
#check @Strips11.Spread6.licence_spread
#check @Strips11.Spread6.minLen_not_function_of_D

-- SrcChain.lean
#check @Strips11.SrcChain.chain_le
#check @Strips11.SrcChain.length_le_of_chain_g
#check @Strips11.SrcChain.exists_shortest_chain_srcMap
#check @Strips11.SrcChain.minLen_le_srcMap_of_chain
#check @Strips11.SrcChain.closedTrack_srcCycle
#check @Strips11.SrcChain.closedTrack_minLen_le_of_chain
#check @Strips11.SrcChain.exists_wcnt_le_two_of_length_lt
#check @Strips11.SrcChain.c2_of_c2_big

-- SufCross.lean
#check @Strips11.M10S.suf_step
#check @Strips11.M10S.suf_chain
#check @Strips11.M10S.goal_not_suf
#check @Strips11.M10S.first_suf_zero
#check @Strips11.M10S.valid_append_right
#check @Strips11.M10S.length_ge_of_all_ones
#check @Strips11.M10S.minLen_two_ge

-- Sum2.lean
#check @Strips11.SumTask.minLen_sum

-- TG.lean
#check @Strips11.tgRun_regressAll
#check @Strips11.exists_tgRun_of_solves
#check @Strips11.solves_of_tgRun
#check @Strips11.solvable_iff_tgRun
#check @Strips11.exists_plan_le_iff_exists_run_le

-- TargetForm.lean
#check @Strips11.Witness.holeBound_iff_canonical
#check @Strips11.Witness.holeBound_one_normalForm
#check @Strips11.Witness.relocGoalBound_of_zeroInit
#check @Strips11.Witness.holeBound_one_of_totalGoalBound_sq
#check @Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one
#check @Strips11.Witness.constant_sandwich

-- TentProfile.lean
#check @Strips11.TentProfile.tent_attained
#check @Strips11.TentProfile.tent_sharp

-- TokWalk.lean
#check @Strips11.TokWalk.justL_inj
#check @Strips11.TokWalk.tlev_succ
#check @Strips11.TokWalk.exists_term_iter
#check @Strips11.TokWalk.sum_tlev_heads
#check @Strips11.TokWalk.length_le_heads_mul
#check @Strips11.TokWalk.card_heads_eq_card_tails
#check @Strips11.TokWalk.heads_card_le
#check @Strips11.TokWalk.length_le_n_mul_of_tlev
#check @Strips11.TokWalk.solves_drop_overwritten_write
#check @Strips11.TokWalk.noDeadWrite_of_shortest
#check @Strips11.TokWalk.polyPlans_of_tokWalk
#check @Strips11.TokWalk.polyPlans_of_tokWalk_poly

-- TotalGoal.lean
#check @Strips11.Witness.exists_totalGoal_minLen_eq
#check @Strips11.Witness.polyPlans_of_totalGoalBound
#check @Strips11.Witness.polyPlans_of_partialGoalBound
#check @Strips11.Witness.totalGoalBound_of_polyPlans
#check @Strips11.Witness.partialGoalBound_of_polyPlans
#check @Strips11.Witness.polyPlans_iff_totalGoalBound
#check @Strips11.Witness.polyPlans_iff_partialGoalBound
#check @Strips11.Witness.inNP_of_totalGoalBound
#check @Strips11.Witness.isPoly_add_id
#check @Strips11.Witness.polyPlans_of_totalGoalPeelRelocPoly
#check @Strips11.Witness.totalGoalPeelRelocPoly_of_polyPlans
#check @Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly

-- TransportChain.lean
#check @Strips11.M8T.step_difF
#check @Strips11.M8T.pair_aux
#check @Strips11.M8T.count_pair
#check @Strips11.M8T.chain_bound
#check @Strips11.M8T.minLen_chain_lower
#check @Strips11.M8T.transport_chain_cap
#check @Strips11.M8T.ringT_lower_transport
#check @Strips11.M8T.flipT_guard
#check @Strips11.M8T.flipT_no_copy
#check @Strips11.M8T.flipT_not_chainCount
#check @Strips11.M8T.flipT_lower
#check @Strips11.M8T.flipT_minLen
#check @Strips11.M8T.run_eq_const
#check @Strips11.M8T.transport_injective
#check @Strips11.M8T.transport_cases
#check @Strips11.M8T.flipT_oneClass
#check @Strips11.M8T.no_transport_chain_sharp_closedTrack8
#check @Strips11.M8T.N4_no_guard

-- TwoGate.lean
#check @Strips11.M3TG.wcnt_succ_le_wcnt_add_one
#check @Strips11.M3TG.sum_two_mul_le_head
#check @Strips11.M3TG.sum_le_lip
#check @Strips11.M3TG.minLen_le_two_arcs
#check @Strips11.M3TG.minLen_le_one_arc
#check @Strips11.M3TG.step_of_arc
#check @Strips11.M3TG.minLen_le_two_gate_arcs
#check @Strips11.M3TG.minLen_le_two_runs
#check @Strips11.M3TG.minLen_le_two_gate_runs
#check @Strips11.M3TG.check_profile
#check @Strips11.M3TG.Sharp6.T_minLen

-- TwoGoal10.lean
#check @Strips11.TwoGoal10.T_minLen

-- TwoGoal8.lean
#check @Strips11.TwoGoal8.T_minLen

-- TwoGoal8b.lean
#check @Strips11.TwoGoal8b.T_minLen

-- TwoGoal9.lean
#check @Strips11.TwoGoal9.T_minLen

-- TwoGoalAll.lean
#check @Strips11.TwoGoalAll.minLen_le_tri

-- TwoGoalAssemble.lean
#check @Strips11.M4A.dist_allOnes_ge
#check @Strips11.M4A.tri3_split
#check @Strips11.M4A.dist_chain
#check @Strips11.M4A.tail_ge
#check @Strips11.M4A.two_goal_law
#check @Strips11.M4A.tail_ge_of_shift
#check @Strips11.M4A.leg2_of_cut_T
#check @Strips11.M4A.leg2_of_cut_state
#check @Strips11.M4A.shift_of_projection
#check @Strips11.M4A.minLen_T_ge_three
#check @Strips11.M4A.minLen_T_ge_three_mul
#check @Strips11.M4A.tail_ge_of_legs12
#check @Strips11.M4A.two_goal_law_of_legs12
#check @Strips11.M4A.minLen_Tail_eq

-- TwoGoalBlocks.lean
#check @Strips11.TwoGoalBlocks.exT_minLen
#check @Strips11.TwoGoalBlocks.block_B1_bound_false
#check @Strips11.TwoGoalBlocks.minLen_le_six_of_two_goal_states
#check @Strips11.TwoGoalBlocks.two_goal_three_le_six
#check @Strips11.TwoGoalBlocks.triT_minLen
#check @Strips11.TwoGoalBlocks.two_goal_classMax_three

-- TwoGoalCap.lean
#check @Strips11.M6Cap.litPotential_le_chain
#check @Strips11.M6Cap.cap
#check @Strips11.M6Cap.cap_goal
#check @Strips11.M6Cap.minLen_ge
#check @Strips11.M6Cap.window
#check @Strips11.M6Cap.no_litPotential_tri

-- TwoGoalCount.lean
#check @Strips11.M6Count.sum_counts
#check @Strips11.M6Count.minLen_ge_of_counts

-- TwoGoalFinite.lean
#check @Strips11.TwoGoalFinite.N4.length_lower_aux
#check @Strips11.TwoGoalFinite.N4.minLen_T
#check @Strips11.TwoGoalFinite.N4.no_short_plan
#check @Strips11.TwoGoalFinite.N4.minLen_Tail
#check @Strips11.TwoGoalFinite.N4.lower_suf0
#check @Strips11.TwoGoalFinite.N4.lower_z
#check @Strips11.TwoGoalFinite.N5.length_lower_aux
#check @Strips11.TwoGoalFinite.N5.minLen_T
#check @Strips11.TwoGoalFinite.N5.no_short_plan
#check @Strips11.TwoGoalFinite.N5.minLen_Tail
#check @Strips11.TwoGoalFinite.N5.lower_suf0
#check @Strips11.TwoGoalFinite.N5.lower_z
#check @Strips11.TwoGoalFinite.N6.length_lower_aux
#check @Strips11.TwoGoalFinite.N6.minLen_T
#check @Strips11.TwoGoalFinite.N6.no_short_plan
#check @Strips11.TwoGoalFinite.N6.minLen_Tail
#check @Strips11.TwoGoalFinite.N6.lower_suf0
#check @Strips11.TwoGoalFinite.N6.lower_z
#check @Strips11.TwoGoalFinite.N7.length_lower_aux
#check @Strips11.TwoGoalFinite.N7.minLen_T
#check @Strips11.TwoGoalFinite.N7.no_short_plan
#check @Strips11.TwoGoalFinite.N7.minLen_Tail
#check @Strips11.TwoGoalFinite.N7.lower_suf0
#check @Strips11.TwoGoalFinite.N7.lower_z
#check @Strips11.TwoGoalFinite.N8.length_lower_aux
#check @Strips11.TwoGoalFinite.N8.minLen_T
#check @Strips11.TwoGoalFinite.N8.no_short_plan
#check @Strips11.TwoGoalFinite.N8.minLen_Tail
#check @Strips11.TwoGoalFinite.N8.lower_suf0
#check @Strips11.TwoGoalFinite.N8.lower_z
#check @Strips11.TwoGoalFinite.N9.length_lower_aux
#check @Strips11.TwoGoalFinite.N9.minLen_T
#check @Strips11.TwoGoalFinite.N9.no_short_plan
#check @Strips11.TwoGoalFinite.N9.minLen_Tail
#check @Strips11.TwoGoalFinite.N9.lower_suf0
#check @Strips11.TwoGoalFinite.N9.lower_z

-- TwoGoalFlow.lean
#check @Strips11.M8Flow.covered_of_mem_acts
#check @Strips11.M8Flow.one_write_guard2
#check @Strips11.M8Flow.chain_aux
#check @Strips11.M8Flow.ones_ge_one_of_le_half
#check @Strips11.M8Flow.zeros_ge_one_goal
#check @Strips11.M8Flow.sum_range_lt
#check @Strips11.M8Flow.minLen_ge_half_add_two

-- TwoGoalLaw.lean
#check @Strips11.M2B.tail_law
#check @Strips11.M2B.two_goal_law

-- TwoGoalNoCopy.lean
#check @Strips11.TwoGoalAll.Fam.fam_copy_pair_iff
#check @Strips11.TwoGoalAll.Fam.fam_copy_pair_unique
#check @Strips11.TwoGoalAll.Fam.T5_no_copy_pair
#check @Strips11.TwoGoalAll.Fam.T6_no_copy_pair
#check @Strips11.TwoGoalAll.Fam.T7_no_copy_pair
#check @Strips11.TwoGoalAll.Fam.T8_no_copy_pair
#check @Strips11.TwoGoalAll.Fam.T9_no_copy_pair
#check @Strips11.TwoGoalAll.Fam.up_shape

-- TwoGoalSharp.lean
#check @Strips11.M3.counts_no_slack
#check @Strips11.M3.counts_forced
#check @Strips11.M3.sep_lip
#check @Strips11.M3.separable_gap_le
#check @Strips11.M3.separable_not_certifies
#check @Strips11.M3.depReach_all

-- TwoGoalShift.lean
#check @Strips11.Shift.shaped_or_eq_of_mem_Eacts
#check @Strips11.Shift.minLen_ETask_le_minLen_Tail
#check @Strips11.Shift.tail_bound_of_etask_bound
#check @Strips11.Shift.step_case
#check @Strips11.Shift.two_le_succ_succ
#check @Strips11.Shift.shift_aux
#check @Strips11.Shift.shift_solves
#check @Strips11.Shift.leg3_from_z
#check @Strips11.Shift.pre_last_true
#check @Strips11.Shift.erase_zeroLast
#check @Strips11.Shift.minLen_Tail_le_ETask
#check @Strips11.Shift.leg3
#check @Strips11.Shift.tail_self_similarity
#check @Strips11.Shift.minLen_Tail_shift
#check @Strips11.Shift.tail_bound_step

-- TwoGoalTail.lean
#check @Strips11.M9.step_zero_bound
#check @Strips11.M9.zeros_chain
#check @Strips11.M9.minLen_Tail_ge
#check @Strips11.M9.minLen_T_ge
#check @Strips11.M9.window2

-- VCP78.lean
#check @Strips11.M4VCP.Class.run_value_of_init
#check @Strips11.M4VCP.Class.not_solvable_of_absent

-- VCPLine.lean
#check @Strips11.M3Line.lineT_length_ge
#check @Strips11.M3Line.lineT_sq

-- VCRed.lean
#check @Strips11.VCRed.cover_of_solves
#check @Strips11.VCRed.lower
#check @Strips11.VCRed.minLen_three

-- ValueWide.lean
#check @Strips11.M6Wide.minLen_le_subTask
#check @Strips11.M6Wide.minLen_le_of_ring_subset
#check @Strips11.M6Wide.gateFlip_bound
#check @Strips11.M6Wide.wrap_pass
#check @Strips11.M6Wide.minLen_le_of_wrap_pass
#check @Strips11.M6Wide.flipT_no_zero_copy

-- Waste.lean
#check @Strips11.M3Waste.cnt_fix_le
#check @Strips11.M3Waste.length_le_of_waste
#check @Strips11.M3Waste.polyPlans_iff_polyWaste

-- WindowBound.lean
#check @Strips11.Window.run_agree
#check @Strips11.Window.valid_congr
#check @Strips11.Window.exists_short_of_agree
#check @Strips11.Window.exists_short_block
#check @Strips11.Window.minLen_le_two_pow_card
#check @Strips11.Window.filter_valid_agree
#check @Strips11.Window.valid_concat
#check @Strips11.Window.run_concat_agree
#check @Strips11.Window.window_shorten
#check @Strips11.Window.minLen_le_card_mul_two_pow
#check @Strips11.Window.minLen_le_card_mul_two_pow_fin

-- WindowParity.lean
#check @Strips11.WindowParity.delete_valid
#check @Strips11.WindowParity.window_parity

/-! ### Part 3: the vocabulary of the question -/

#check @Strips11.Witness.PolyPlans
#check @Strips11.Witness.polyPlans_iff_polyRuns
#check @Strips11.Witness.PolyReloc
#check @Strips11.Witness.polyPlans_iff_polyReloc
#check @Strips11.Witness.ReachBound
#check @Strips11.Witness.polyPlans_iff_reachBound
#check @Strips11.Witness.polyPlans_iff_zeroTotalBound
#check @Strips11.LastStep.polyPlans_iff_totalGoal
#check @Strips11.Witness.polyPlans_iff_totalGoalBound
#check @Strips11.Witness.polyPlans_iff_partialGoalBound
#check @Strips11.Reverse.polyPlans_iff_peelRelocPoly
#check @Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly
#check @Strips11.Witness.InNP
#check @Strips11.Witness.inNP_of_polyPlans
#check @Strips11.Increment.GRne
#check @Strips11.Increment.inNP_of_GRne
#check @Strips11.Witness.HoleBound
#check @Strips11.Witness.inNP_of_holeBound
#check @Strips11.Witness.RepairBound
#check @Strips11.Witness.inNP_of_repairBound
#check @Strips11.Witness.inNP_of_polyReloc
#check @Strips11.Bounds.inNP_of_goal_card_le

/-! ### Part 4: direct dependencies (`#deps`) -/

open Lean Elab Command

/-- `#deps` prints one line per theorem of `Strips11`:
`DEP <name> <tab> <direct development dependency>,...`, where the dependencies are the
constants of `Strips11` that the theorem's statement or its proof term mentions.  This
is the corollary graph that `STATUS.md` renders. -/
elab "#deps" : command => do
  let env ← getEnv
  let mine : Name → Bool := fun n => n.toString.startsWith "Strips11."
  let acc := env.constants.fold (fun (acc : Array (Name × Array Name)) n ci =>
      if !mine n then acc
      else
        match ci with
        | .thmInfo _ =>
          let ds := ci.getUsedConstantsAsSet.toArray.filter mine
          acc.push (n, ds.qsort Name.lt)
        | _ => acc) #[]
  let acc := acc.qsort (fun x y => Name.lt x.1 y.1)
  for (n, ds) in acc do
    logInfo m!"DEP\t{n}\t{String.intercalate "," (ds.toList.map toString)}"

#deps

