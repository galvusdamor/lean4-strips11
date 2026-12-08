# STATUS -- the machine-checked base of the STRIPS-1-1 witness question

**Generated** by `tools/status.py` from the sources and from a full build
(`./check.sh`, which runs `Audit.lean`).  Do not edit the generated sections by hand.

* 110 modules under `Strips11/`, 2270 theorems.
* Every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`: no
  `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no user `axiom` anywhere
  (from `#print axioms` on every theorem, Part 1 of `Audit.lean`; `check.sh` fails the
  build otherwise).  `tools/gen_audit.py --check` makes sure no theorem escapes the audit.
* `./check.sh` builds every file in an order computed from the `import` graph, then
  `Strips11/Union.lean` (all modules in one file -- the check that catches a duplicate
  declaration between siblings) and then `Audit.lean`.

Layout of this document: §1 the question and its three equivalent forms, §2 the
unconditional polynomial classes, §3 the reductions (a sufficient condition => NP
membership), §4 the vacuous statements and their repairs (the audit's A3),
§5 quarantine, §6 the corollary graph, §7 the complete inventory (every theorem,
its file, its exact statement, its axioms).

---

## §1. The question, in three machine-checked equivalent forms

STRIPS-1-1: `n` Boolean variables, an action `(p, e)` has exactly one precondition
literal and one effect literal, a state is a total assignment (`Strips11.Task` in
`Strips11/Basic.lean`).  Plan existence is NP-hard (Bylander 1994).  The open
question is whether it is in NP, and it has three equivalent formulations here:

**(P1) polynomial plan length.**  `Strips11.Witness.PolyPlans` (`Strips11/Cost.lean`):
some polynomial bounds the length of a shortest plan of every solvable `n`-variable task.
This is the *small solution hypothesis*.

**(P2) polynomial relocations.**  `Strips11.Witness.PolyReloc` (`Strips11/RelocNP.lean`):
some polynomial bounds the number of *relocation* steps (a step that writes a variable it
does not read) of a solving plan.  Equivalence with (P1):
`Strips11.Witness.polyPlans_iff_polyReloc`.  The bridge is the counting identity of
`Strips11/RelocSum.lean`: a shortest no-op-free plan has

    |pi| = (self-flip steps) + relocations,   self-flips <= n,

which is the machine-checked form of `|pi| <= relocCount pi + n`:
`Strips11.RelocSum.length_le_relocCount_add` is exactly `pi.length <= relocCount pi + n`
for a plan that minimises relocations among the solving plans (and is no-op free), and
`Strips11.RelocSum.exists_solve_length_le` turns `<= R` relocations into a plan of length
`<= R + n`.

**(P3) polynomial directed diameter from `0^n`.**  `Strips11.Witness.ReachBound`
(`Strips11/Normalize.lean`): for a fixed set `A` of unary actions, every state reachable
from `0^n` is reachable in at most `p n` steps.  Equivalence with (P1):
`Strips11.Witness.polyPlans_iff_reachBound` (via `polyPlans_iff_zeroTotalBound`, the
complement-normalisation `Strips11/TotalGoal.lean`, `Strips11/Normalize.lean`).
The *one-hole* form of (P3) is `Strips11.Witness.HoleBound C` (`Strips11/HoleBound.lean`):
every solvable task whose goal occupies at most `n - 1` variables has a plan of length at
most `C n^2`, and `Strips11.Witness.inNP_of_holeBound` turns it into NP membership.

**No small constant is available.**  `Strips11.Path6.not_holeBound_one` (`Strips11/Path6.lean`)
is a solvable 6-variable task with `|G| = 5` whose shortest plan is `39 > 36 = n^2`, so
`HoleBound 1` is false, and `Strips11.Path6.holeBound_const_ge_two` gives `HoleBound C -> 2 <= C`:
an integral constant is at least 2.  The same instance has 39 relocations, which refutes
`reloc <= (|G|+1)n - 3` (`Path6.not_hasReloc_33`) and `reloc <= n|G|` (`Path6.not_hasReloc_30`)
as well.  The extremal instances at small `n` are long-path instances, not the scaling families of
HANDOFF section 16; the published optima are 29 (n = 5, proved), 39 (n = 6, verified), >= 50
(n = 7).

Other equivalent forms, all machine-checked (the `iff` theorems of Part 2 of `Audit.lean`):

| form | Lean statement |
|---|---|
| token-game runs | `Strips11.Witness.polyPlans_iff_polyRuns` |
| every polynomial increment `f` (not only `C*n`) | `Strips11.Increment.polyPlans_iff_exists_GRpoly`, `Strips11.Increment.polyPlans_iff_exists_GRpolyU` |
| polynomial hole bound | `Strips11.Increment.polyPlans_iff_exists_HoleBoundPoly` |
| polynomial relocation marginal | `Strips11.Increment.polyPlans_iff_exists_RelocMarg`, `Strips11.Increment.polyReloc_iff_exists_RelocMarg` |
| total goals only | `Strips11.LastStep.polyPlans_iff_totalGoal`, `Strips11.Witness.polyPlans_iff_totalGoalBound` |
| partial goals only | `Strips11.Witness.polyPlans_iff_partialGoalBound` |
| one hole, canonical start and size | `Strips11.Witness.holeBound_iff_canonical`, `Strips11.Witness.holeBound_one_normalForm` |
| total-goal and hole regimes inter-reduce | `Strips11.Witness.holeBound_one_of_totalGoalBound_sq`, `Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one` |
| peel relocations | `Strips11.Reverse.polyPlans_iff_peelRelocPoly`, `Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly` |
| relocation currency, one hole | `Strips11.RelocCore.relocPartialConj_iff_oneHole`, `Strips11.RelocCore.holeBound_two_of_oneHole` |

The dictionary of the three forms, collected in one file with the constant-level links that
the notes only assert in prose, is `Strips11/FormDict.lean`; the WLOG reductions of the open
target (start `0^n`, goal of size exactly `n-1`) are in `Strips11/TargetForm.lean`.

**A proof of any one of them decides the question in the strong sense**: it puts plan
existence in NP, and with Bylander's NP-hardness STRIPS-1-1 becomes NP-complete.

## §2. Unconditional polynomial classes (proved outright, no hypothesis)

| class | Lean theorem | bound |
|---|---|---|
| ranked / acyclic literal digraph | `Strips11.Witness.exists_plan_length_le_two_n_sq` | `2 n^2` |
| copy-rank: no cycle through a copy action, i.e. some rank decreases along every non-flip action | `Strips11.Witness.exists_plan_length_le_of_copyRank` | `n*B + B*n`, and `Strips11.Witness.exists_plan_length_le_four_n_sq` for `B = 2n` |
| fixed goal size `goal.card` | `Strips11.Bounds.minLen_le_pow_goal_card` | `(2n+1)^goal.card` |
| supply class (a precondition supplied by an earlier write) | `Strips11.Increment.exists_plan_le_card` | `goal.card <= n` |
| every action reads the variable it writes | `Strips11.Witness.minLen_le_card_of_selfFlip` | `n` |
| goal of at most one literal | `Strips11.Witness.minLen_le_two_n_of_goal_card_le_one` | `2n` |

Each of these contains the previous one where it should: `Strips11.Witness.copyRank_of_isRank`
(ranked `=>` copy-rank), `Strips11.Witness.copyRank_of_selfFlip` (self-flip `=>` copy-rank),
`Strips11.Increment.supplyCert_of_spawnCert` (spawn `=>` supply).  The copy-rank class is the
widest unconditional class in the tree, and its boundary is exactly the hypothesis a
counterexample has to break: a cycle through a copy action.

## §2b. What is refuted, machine-checked

The conjectures that fitted the extremal data are **false**, and each refutation is a theorem
of the tree together with a certified exact optimum -- a relocation potential table checked at
every state, so the lower bound is a proof, not a search result.

| conjecture | refutation | witness |
|---|---|---|
| `relocCount pi <= n * goal.card` for a solving plan (`Witness.RelocGoalBound`, `Strips11/FormDict.lean`) | `Strips11.RefuteGoal.not_relocGoalBound`, `Strips11.HoleSix.not_reloc_le_n_mul_goalCard` | `T6`, the 19 actions of the extremal `Hole8.T8` with the goal cut to six literals: `n = 8`, `goal.card = 6`, every solving plan has `>= 51` relocations (`HoleSix.T6_reloc_lower`), one has exactly `51` (`HoleSix.plan51_solves6`), and `8 * 6 = 48` (`HoleSix.T6_violates`) |
| `minLen T <= n * goal.card` (the same bound in plan-length currency) | `Strips11.RefuteGoal.not_len_le_n_mul_goalCard`, `Strips11.HoleSix.no_len_le_n_mul_goalCard` | the same `T6`, `HoleSix.T6_minLen : minLen T6 = 51` |
| `HoleBound 1` (one hole: plans `<= n^2`) | `Strips11.Path6.not_holeBound_one`; in fact `Strips11.Path6.holeBound_const_ge_two : HoleBound C -> 2 <= C` | `Path6.T`: `n = 6`, `goal.card = 5`, `Path6.T_minLen : minLen T = 39 > 36 = 6^2`, and every solving plan has `>= 39` relocations (`Path6.T_minReloc`) |
| `Increment.GRne 2` | `Strips11.Grne2.not_GRne_two` | `Grne2.E7`: `n = 7`, `minLen E7 = 30`, every goal literal has deletion increment `>= 18 > 2 * 7` (`Grne2.E7_every_deletion_expensive`, `Grne2.E7_increment_profile`) |
| `Witness.GR C`, for every `C` | `Strips11.Increment.not_GR` | a solvable task with empty goal has no goal literal to delete |
| `Witness.Dichotomy c1 c2`, for every pair | `Strips11.Increment.not_Dichotomy` | `Increment.dichotomyOn_nonvacuous` shows the repaired form is satisfiable |
| `GR 0`, `GR 1`, `GR 2`, `GRU`, and `minLen <= 2n` | `Strips11.Refute.not_GR_zero`, `Strips11.Refute.not_GR_one`, `Strips11.not_GR_two`, `Strips11.Refute.not_GRU`, `Strips11.Refute.not_linear_bound_two`, `Strips11.not_GRne_one`, `Strips11.Refute.not_GRne` | explicit witnesses on `n = 4, 5, 6` variables |

Two consequences.  (i) The constant in the one-hole form `HoleBound C` is at least `2`, not
`1` (`Strips11.Path6.holeBound_const_ge_two`); the weaker constant-level bound
`Strips11.Witness.le_of_holeBound : HoleBound C -> 51 <= 64 * C` still records the `0.797`
lower bound of `Hole8.T8`, and `Strips11.Witness.not_holeBound_of_mul_lt` is its
contrapositive; (ii) the conjecture `reloc <= n * goal.card` of the notes is **dead** at intermediate goal
sizes, so the surviving statement in relocation currency is `PolyReloc` (P2 of §1) itself.
Nothing here touches P1/P2/P3, which quantify over *polynomials*.

The relocation refutation is formalised twice, in `Strips11/Hole6.lean` and in
`Strips11/RefuteGoal.lean`; the `RefuteGoal` version uses a cheap bound on the state encoding
(`Finset.sum_le_sum`) and elaborates in seconds, while the `Hole6` version carries a `decide`
proof over all 256 states through the whole case analysis and needs several GB.  Both build
here; a reviewer short of memory should read `RefuteGoal.lean`.

## §3. Reductions: a sufficient condition gives NP membership

Each row is a machine-checked implication from a local statement to (P1)/(NP membership).
**Some of the hypotheses are now refuted** -- the rows marked *refuted* below are vacuous and
must not be cited as routes.  The live targets are the rows not so marked, in particular
`Increment.GRne C`, `Witness.HoleBound C` (with `C >= 2`: `Path6.holeBound_const_ge_two`),
`RelocCore.RelocGR C`, `Increment.GRpoly f`, `Bounds.RelocBoundSharp`
(`reloc <= n(|G|+2)`, `RelocRefute.inNP_of_relocBoundSharp`) and `Rounds.QuadWrites 2`.

| hypothesis | Lean theorem | consequence |
|---|---|---|
| `Increment.GRne C` (some goal literal is cheap to delete) | `Strips11.Increment.inNP_of_GRne` | NP membership |
| `Witness.HoleBound C` (one-hole regime) | `Strips11.Witness.inNP_of_holeBound` | NP membership |
| `Witness.RepairBound` (repair from every `Phi >= 1` state) | `Strips11.Witness.inNP_of_repairBound` | NP membership |
| `Witness.PolyReloc` (P2) | `Strips11.Witness.inNP_of_polyReloc` | NP membership |
| `Bounds` fixed-goal-size transfer | `Strips11.Bounds.inNP_of_goal_card_le` | NP membership |
| `Increment.DichotomyOn Realises c1 c2` | `Strips11.Increment.dichotomy_product_bound_on` | linear product `kappa*sigma <= max c1 c2 * n` |
| `Witness.RelocHoleSq` (relocations in the one-hole regime, quadratic) | `Strips11.Witness.inNP_of_relocHoleSq` | NP membership, and `HoleBound 1` (`holeBound_one_of_relocHoleSq`) -- **refuted**: `Strips11.not_relocHoleSq` (`RefuteHole.lean`), since `Path6` needs 39 > 30 = n(n-1) relocations |
| `Witness.RelocGoalBound` (relocations `<= n * goal.card`) | `Strips11.Witness.inNP_of_relocGoalBound` | NP membership -- **refuted**, see §2b |
| `RelocCore.RelocOneHole` (one-hole relocation conjecture) | `Strips11.RelocCore.inNP_of_oneHole` | NP membership; it even gives `HoleBound 2` (`holeBound_two_of_oneHole`) -- **refuted**: `Strips11.M8.not_relocOneHole`, `not_relocOneHoleSharp`, `not_relocPartialConj`, `not_relocConj`, `not_relocQuadConj` (`M8RelocRefute.lean`), all from `Path6`'s 39 relocations |
| `RelocCore.RelocGR C` (relocations per deleted goal literal) | `Strips11.RelocCore.inNP_of_relocGR` | NP membership |
| no task has every goal literal trapped | `Strips11.RelocCore.inNP_of_no_allTrapped` | NP membership -- **false on exact data**: both extremal families sit in the all-trapped region (HANDOFF addendum 61), so this is not a route |
| `Increment.GRpoly f` with `f` polynomial | `Strips11.Increment.inNP_of_GRpoly` | NP membership |

## §4. Vacuous statements and their repairs (audit item A3)

Two statements in the tree have an unsatisfiable hypothesis and are **not** progress; each has
a repaired version that is the live statement, and both the vacuity and the repair are
machine-checked.  A third statement is a duplicate of a repaired one and is flagged below.

| vacuous statement | why it is vacuous | repaired statement (live) |
|---|---|---|
| `Strips11.Witness.GR C` and the theorems carrying it: `minLen_le_of_GR`, `polyPlans_of_GR`, `inNP_of_GR` (`Strips11/Residual.lean`) | `Strips11.Increment.not_GR`: a solvable task with empty goal has no goal literal, so `GR C` is false for every `C` | `Strips11.Increment.GRne C` with `minLen_le_of_GRne`, `polyPlans_of_GRne`, `inNP_of_GRne` (`Strips11/Hamming.lean`) |
| `Strips11.Witness.Dichotomy c1 c2` and `dichotomy_product_bound` (`Strips11/Dichotomy.lean`) | `Strips11.Increment.not_Dichotomy`: it quantifies over arbitrary `TrapData`, not over data a task realises, so it is false for every `c1, c2` | `Strips11.Increment.DichotomyOn Realises c1 c2` with `dichotomy_product_bound_on`, satisfiable by `dichotomyOn_nonvacuous` |
| `Strips11.GRne` (`Strips11/Negative.lean`) and `Witness.HoleGRne` (`Strips11/HoleBound.lean`) | not vacuous: two further copies of the repaired residual, written before `Increment.GRne` existed | they are *definitionally* the same proposition as `Increment.GRne` (`Strips11/GRneAlias.lean`: `grne_negative_iff_increment`, `holeGRne_iff_increment`, `grpoly_iff_increment`, and `grne_of_grpoly_of_le` for the polynomial version `Increment.GRpoly`), so the replacement is exact and the names can never drift; new work must use the `Increment` name |

The vacuous statements are kept (they are the skeleton of the deletion chain and are used
by the repaired proofs) and each carries a docstring that says so and names the repair.
Nothing in this development is progress on the question by way of `Witness.GR` or
`Witness.Dichotomy`.

## §5. Quarantine

Nothing is quarantined: every file of `Strips11/` elaborates, `Strips11/Union.lean`
imports all of them, and `Audit.lean` audits all of them.  The two defects of the audit
that motivated this check are fixed in the tree and are checked by `check.sh`:

* `Strips11/Hole8.lean` imported `RelocPot` unqualified (`import RelocPot`); it is now
  `import Strips11.RelocPot` (`tools/order.py` rejects a local import that names no file);
* `run_append_singleton`/`valid_append_singleton` were declared both in
  `Strips11/Reloc.lean` and in `Strips11/Negative.lean`; the `Negative.lean` copies are
  now primed (`run_append_singleton'`, `valid_append_singleton'`), and
  `Strips11/Union.lean` would catch a recurrence.

**Memory.**  A `lean` process on this development holds 2-3 GB of Mathlib before it
elaborates anything, and the machine is shared, so a build can be killed for memory under
load -- that is what the audit meant by "files that fail for memory".  `check.sh` therefore
retries a file up to three times with a pause, and reports a failure only after three
attempts; `Strips11/Hole6.lean` and `Strips11/Negative.lean` are the two heaviest (a
`decide` proof over all 256 states of the `T8` action set, and 59 theorems of token-game
combinatorics).  `Strips11/RefuteGoal.lean` proves the same relocation refutation as
`Hole6.lean` from a cheap encoding bound and elaborates in seconds.

## §6. Corollary graph

For every headline theorem (docstring opening with a bold sentence) this lists the
development constants its *statement or proof term* mentions directly, taken from the
kernel by `#deps` in Part 4 of `Audit.lean`.  Read "A <- B, C" as "the proof of A uses B
and C directly", i.e. A is a corollary of B and C one step down.


**`ACRefute.lean`**

* `Strips11.M5Refute.minLen_T4` <- `Strips11.M5Refute.minLen_T4_ge`, `Strips11.M5Refute.minLen_T4_le`
* `Strips11.M5Refute.every_var_on_cycle` <- `Strips11.M5Refute.e01`, `Strips11.M5Refute.e12`, `Strips11.M5Refute.e23`, `Strips11.M5Refute.e30`
* `Strips11.M5Refute.laps_plan4` <- `Strips11.Justify.chainVars_length`, `Strips11.M5Refute.lev_i0`, `Strips11.M5Refute.lev_i1`
* `Strips11.M5Refute.ac_tradeoff_false` <- `Strips11.M5Refute.every_var_on_cycle`, `Strips11.M5Refute.laps_plan4`, `Strips11.M5Refute.minLen_T4`, `Strips11.M5Refute.plan4_length`, `Strips11.M5Refute.plan4_solves`
* `Strips11.M5Refute.sharp_bound_of_write_bound` <- (nothing of this development)

**`ACSplit.lean`**

* `Strips11.ACSplit.wcount_compl` <- (nothing of this development)
* `Strips11.ACSplit.justR_edge` <- `Strips11.Justify.justR_spec`, `Strips11.Justify.preAt_getElem`
* `Strips11.ACSplit.rIter_reach` <- `Strips11.ACSplit.justR_edge`, `Strips11.Justify.rIter_succ`
* `Strips11.ACSplit.cyc_of_rIter_eq` <- `Strips11.ACSplit.rIter_edge`, `Strips11.ACSplit.rIter_reach`, `Strips11.ACSplit.rIter_some_of_le`
* `Strips11.ACSplit.chainVars_nodup_of_acyc` <- `Strips11.ACSplit.chainVars_eq`, `Strips11.ACSplit.cyc_of_chainAt_eq`
* `Strips11.ACSplit.laps_eq_zero_of_acyc` <- `Strips11.ACSplit.chainVars_nodup_of_acyc`, `Strips11.Justify.chainVars_length`
* `Strips11.ACSplit.lev_le_nA` <- `Strips11.ACSplit.chainVars_nodup_of_acyc`, `Strips11.Justify.chainVars_length`
* `Strips11.ACSplit.orb_of_some` <- `Strips11.ACSplit.range_succ_eq_insert`, `Strips11.ACSplit.si_rank`, `Strips11.ACSplit.si_succ_eq_bind`, `Strips11.ACSplit.zero_not_mem_image_succ`
* `Strips11.ACSplit.card_repeats_le` <- `Strips11.ACSplit.mem_wsteps`, `Strips11.Justify.justR_inj`, `Strips11.Justify.justR_spec`, `Strips11.Justify.preAt_getElem`
* `Strips11.ACSplit.writes_le_orb` <- `Strips11.ACSplit.orb_of_none`, `Strips11.ACSplit.orb_of_some`, `Strips11.ACSplit.writes_le_one`, `Strips11.ACSplit.writes_le_succ`
* `Strips11.ACSplit.pairMap_injOn` <- `Strips11.ACSplit.fst_orbPairs`, `Strips11.ACSplit.pairMap_spec`, `Strips11.ACSplit.si_unique_step`
* `Strips11.ACSplit.anc_antisymm` <- `Strips11.ACSplit.si_add`, `Strips11.ACSplit.si_rank`
* `Strips11.ACSplit.two_mul_card_orbPairs_le` <- `Strips11.ACSplit.anc_antisymm`, `Strips11.ACSplit.anc_of_mem_orbPairs`, `Strips11.ACSplit.fst_orbPairs`, `Strips11.ACSplit.pairMap_injOn`, `Strips11.ACSplit.pairMap_mem_offDiag`
* `Strips11.ACSplit.wcount_eq_sum_wsteps` <- (nothing of this development)
* `Strips11.ACSplit.cap_functional` <- `Strips11.ACSplit.card_orbPairs`, `Strips11.ACSplit.two_mul_card_orbPairs_le`, `Strips11.ACSplit.wcount_eq_sum_wsteps`, `Strips11.ACSplit.writes_le_orb`
* `Strips11.ACSplit.Witness5.T_minLen` <- `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.ACSplit.Witness5.T_minLen_ge`, `Strips11.ACSplit.Witness5.T_solves`
* `Strips11.ACSplit.Witness5.T_acyc0` <- `Strips11.ACSplit.mem_of_treach_closed`, `Strips11.ACSplit.Witness5.T_edge_closed12`, `Strips11.ACSplit.Witness5.T_edge_out0`
* `Strips11.ACSplit.Witness5.cap_taskBased_false` <- `Strips11.ACSplit.Witness5.A1_card`, `Strips11.ACSplit.Witness5.T_minLen`, `Strips11.ACSplit.Witness5.T_solves`, `Strips11.ACSplit.Witness5.plan_wcount`
* `Strips11.ACSplit.Witness6.plan_acyc_3` <- `Strips11.ACSplit.mem_of_reach_closed`, `Strips11.ACSplit.Witness6.closed_12`, `Strips11.ACSplit.Witness6.closed_123`
* `Strips11.ACSplit.Witness6.cap_planBased_false` <- `Strips11.ACSplit.Witness6.A1_card`, `Strips11.ACSplit.Witness6.T_solves`, `Strips11.ACSplit.Witness6.plan_acyc_3`, `Strips11.ACSplit.Witness6.plan_cyc_0`, `Strips11.ACSplit.Witness6.plan_cyc_1`, `Strips11.ACSplit.Witness6.plan_cyc_2`, `Strips11.ACSplit.Witness6.plan_cyc_4`, `Strips11.ACSplit.Witness6.plan_cyc_5`, `Strips11.ACSplit.Witness6.plan_wcount`

**`ACap.lean`**

* `Strips11.ACap.rho_lt_justR` <- `Strips11.ACap.step_action_mem`, `Strips11.Justify.justR_spec`
* `Strips11.ACap.card_level_le_terminals_rank` <- `Strips11.ACap.one_le_rho_wvar`, `Strips11.ACap.rho_add_le_rIter`, `Strips11.Justify.exists_term_iter`, `Strips11.Justify.rIter_inj`
* `Strips11.ACap.length_le_sum_rho` <- `Strips11.ACap.card_level_le_terminals_rank`, `Strips11.ACap.mem_written`, `Strips11.Justify.card_eq_sum_lev`, `Strips11.Justify.effAt_getElem`, `Strips11.Justify.lev_le_depth`, `Strips11.Justify.nxt_le`, `Strips11.Justify.nxt_le_of_eff`
* `Strips11.ACap.minLen_le_sum_rank` <- `Strips11.ACap.length_le_sum_rho`, `Strips11.ACap.mem_acts_of_valid`, `Strips11.ACap.mem_effVars`, `Strips11.ACap.mem_written`, `Strips11.Justify.exists_shortest_justified`
* `Strips11.ACap.rhoStar_ranked` <- `Strips11.ACap.depReach_refl`, `Strips11.ACap.depReach_trans`, `Strips11.ACap.dep_no_cycle`, `Strips11.ACap.dep_single`, `Strips11.ACap.mem_effVars`, `Strips11.ACap.rhoStar_def`
* `Strips11.ACap.sum_rhoStar_le` <- `Strips11.ACap.dep_no_cycle`, `Strips11.ACap.rhoStar_def`
* `Strips11.ACap.exists_not_mem_effVars` <- `Strips11.ACap.mem_effVars`
* `Strips11.ACap.card_effVars_le_pred` <- `Strips11.ACap.exists_not_mem_effVars`
* `Strips11.ACap.minLen_le_tri_of_acyclic` <- `Strips11.ACap.minLen_le_sum_rank`, `Strips11.ACap.rhoStar_ranked`, `Strips11.ACap.sum_rhoStar_le`
* `Strips11.ACap.minLen_le_pred_mul_of_acyclic` <- `Strips11.ACap.card_effVars_le_pred`, `Strips11.ACap.minLen_le_tri_of_acyclic`

**`Abelian.lean`**

* `Strips11.L6.not_commuting` <- (nothing of this development)
* `Strips11.L6.firing_can_disable` <- (nothing of this development)
* `Strips11.L6.length_not_determined` <- `Strips11.L6.gapTask_long`, `Strips11.L6.gapTask_short`
* `Strips11.L6.dead_state_not_unique` <- `Strips11.L6.deadTask_left`, `Strips11.L6.deadTask_right`
* `Strips11.L6.odometer_fails` <- `Strips11.L6.odTask_left`, `Strips11.L6.odTask_right`
* `Strips11.L6.goal_subset_effs` <- `Strips11.L6.sat_step_iff`
* `Strips11.L6.path6_relaxation_gap` <- `Strips11.Path6.T_minLen`
* `Strips11.L6.sum_flips` <- (nothing of this development)
* `Strips11.L6.odometer_fails_total` <- `Strips11.L6.odT_A`, `Strips11.L6.odT_B`

**`AcycBridge.lean`**

* `Strips11.M8Acyc.exists_rank_of_causalOrder` <- (nothing of this development)
* `Strips11.M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder` <- `Strips11.M8Acyc.exists_rank_of_causalOrder`, `Strips11.Witness.exists_plan_length_le_two_n_sq`

**`AcycCalib.lean`**

* `Strips11.M1Acyc.actsN_forward` <- (nothing of this development)
* `Strips11.M1Acyc.depN_forward` <- `Strips11.M1Acyc.actsN_forward`
* `Strips11.M1Acyc.potential_le_length` <- (nothing of this development)
* `Strips11.M1Acyc.phi_le_length` <- `Strips11.M1Acyc.phi_lipschitz`, `Strips11.M1Acyc.potential_le_length`
* `Strips11.M1Acyc.minLenN` <- `Strips11.M1Acyc.minLenN_ge`, `Strips11.M1Acyc.minLenN_le`
* `Strips11.M1Acyc.tri_attained` <- `Strips11.M1Acyc.TN_causalOrder`, `Strips11.M1Acyc.minLenN`, `Strips11.M1Acyc.planN_writes`
* `Strips11.M1Acyc.minLen_partial_goal` <- (nothing of this development)
* `Strips11.M1Acyc.minLen_partial` <- `Strips11.M1Acyc.minLen_partial_ge`, `Strips11.M1Acyc.minLen_partial_le`

**`Acyclic.lean`**

* `Strips11.Witness.tgRun_length_le_pot` <- `Strips11.Witness.pot_tgStep`
* `Strips11.Witness.exists_plan_length_le_of_rank` <- `Strips11.exists_tgRun_of_solves`, `Strips11.isGoal_goalCfg`, `Strips11.solves_of_tgRun`, `Strips11.Task.goal_consistent`, `Strips11.Witness.pot_le`, `Strips11.Witness.tgRun_length_le_pot`
* `Strips11.Witness.exists_plan_length_le_two_n_sq` <- `Strips11.Witness.exists_plan_length_le_of_rank`

**`Bellman.lean`**

* `Strips11.Bellman.solves_cons_iff` <- `Strips11.Bellman.advance_valid_iff`
* `Strips11.Bellman.minLen_le_one_add` <- `Strips11.Bellman.solves_cons_of_advance`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.Bellman.exists_minLen_eq_one_add` <- `Strips11.Bellman.minLen_le_one_add`, `Strips11.Bellman.solves_cons_iff`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.Bellman.minLen_eq_one_add_min` <- `Strips11.Bellman.exists_minLen_eq_one_add`, `Strips11.Bellman.minLen_le_one_add`
* `Strips11.Bellman.minLen_le_succ_iff` <- `Strips11.Bellman.exists_minLen_eq_one_add`, `Strips11.Bellman.minLen_eq_zero_iff`, `Strips11.Bellman.minLen_le_one_add`, `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`
* `Strips11.Bellman.minLenE_le_zero_iff` <- `Strips11.Bellman.minLenE_le_coe_iff`, `Strips11.Bellman.minLen_eq_zero_iff`, `Strips11.Witness.minLen_le`
* `Strips11.Bellman.minLenE_le_succ_iff` <- `Strips11.Bellman.exists_minLen_eq_one_add`, `Strips11.Bellman.minLenE_le_coe_iff`, `Strips11.Bellman.minLen_eq_zero_iff`, `Strips11.Bellman.minLen_le_one_add`, `Strips11.Bellman.solves_cons_of_advance`, `Strips11.Witness.minLen_le`
* `Strips11.Bellman.bd_iff` <- `Strips11.Bellman.minLenE_le_succ_iff`, `Strips11.Bellman.minLenE_le_zero_iff`
* `Strips11.Bellman.minLen_eq_of_bd` <- `Strips11.Bellman.bd_iff_minLen`
* `Strips11.Bellman.valid_mono` <- (nothing of this development)
* `Strips11.Bellman.demo_minLen` <- `Strips11.Bellman.demo_solvable`, `Strips11.Bellman.minLen_eq_of_bd`

**`Bipolar.lean`**

* `Strips11.Bip.stretch_bound` <- `Strips11.Bip.run_take_apply_of_no_write`
* `Strips11.Bip.two_le_filter_of_block` <- (nothing of this development)
* `Strips11.Bip.filtered_le_card` <- `Strips11.Bip.two_le_filter_of_block`
* `Strips11.Bip.count_aux` <- `Strips11.filter_eq_append_cons`, `Strips11.run_append`, `Strips11.Bip.inj_nat_of_inj_fin`, `Strips11.Bip.stretch_bound`
* `Strips11.Bip.minLen_succ_le_of_sets` <- `Strips11.Bip.count_aux`, `Strips11.Bip.distinct_of_shortest`, `Strips11.Bip.filtered_le_card`, `Strips11.Bip.writes_le_one_of_unipolar`, `Strips11.DetEffect.noOpFree_of_shortest`, `Strips11.Witness.minLen_spec`
* `Strips11.Bip.minLen_succ_le` <- `Strips11.Bip.mem_unipolarSet_iff`, `Strips11.Bip.mem_unipolar_union`, `Strips11.Bip.minLen_succ_le_of_sets`
* `Strips11.Bip.minLen_le_of_no_bipolar` <- `Strips11.Bip.card_unipolar_add_bipolar`, `Strips11.Bip.minLen_succ_le`
* `Strips11.Bip.minLen_le_quadratic_of_few_bipolar` <- `Strips11.Bip.minLen_le_pow_bipolar`
* `Strips11.Bip.bound_sharp_at_zero` <- `Strips11.Bip.bipolarSet_chainTask`, `Strips11.Witness.chainTask_minLen`

**`Bounds.lean`**

* `Strips11.Bounds.isChain_splice` <- (nothing of this development)
* `Strips11.Bounds.exists_nodup_chain` <- `Strips11.Bounds.exists_repeat`, `Strips11.Bounds.isChain_splice`
* `Strips11.Bounds.card_cfg_le` <- `Strips11.Bounds.enc_injective`
* `Strips11.Bounds.supp_goalCfg` <- `Strips11.goalCfg_spec`, `Strips11.Bounds.mem_supp`
* `Strips11.Bounds.tcount_chain_le_last` <- (nothing of this development)
* `Strips11.Bounds.minLen_le_pow_goal_card` <- `Strips11.exists_plan_le_iff_exists_run_le`, `Strips11.exists_tgRun_of_solves`, `Strips11.isGoal_goalCfg`, `Strips11.Bounds.card_cfg_le`, `Strips11.Bounds.exists_chain_of_run`, `Strips11.Bounds.exists_nodup_chain`, `Strips11.Bounds.exists_run_of_chain`, `Strips11.Bounds.tcount_chain_le_last`, `Strips11.Bounds.tcount_goalCfg`, `Strips11.Task.goal_consistent`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.Bounds.run_append` <- (nothing of this development)
* `Strips11.Bounds.minLen_le_two_pow` <- `Strips11.Bounds.run_append`, `Strips11.Bounds.valid_append`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.Bounds.minLen_le_two_n_add_one` <- `Strips11.Bounds.minLen_le_pow_goal_card`
* `Strips11.Bounds.exists_poly_of_goal_card_le` <- `Strips11.Bounds.minLen_le_pow_goal_card`
* `Strips11.Bounds.inNP_of_goal_card_le` <- `Strips11.Bounds.minLen_le_pow_goal_card`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.verify_cost`, `Strips11.Witness.verify_spec`, `Strips11.Witness.IsPoly.mul_linear`
* `Strips11.Bounds.plan_length_eq_sum_writes` <- (nothing of this development)
* `Strips11.Bounds.exists_shorter_of_run_eq` <- `Strips11.Bounds.run_append`, `Strips11.Bounds.valid_append`
* `Strips11.Bounds.shortest_plan_no_noop` <- `Strips11.Bounds.exists_shorter_of_run_eq`, `Strips11.Bounds.run_append`, `Strips11.Witness.minLen_le`
* `Strips11.Bounds.minLen_le_of_repair` <- `Strips11.Bounds.run_append`, `Strips11.Bounds.valid_append`, `Strips11.Bounds.valid_restrictTask_iff`, `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Bounds.minLen_le_succ_of_usable_producer` <- `Strips11.Bounds.minLen_le_of_repair`, `Strips11.State.sat_set`, `Strips11.State.set_other`
* `Strips11.Bounds.minLen_le_of_GRrep` <- `Strips11.Bounds.minLen_le_of_repair`, `Strips11.Witness.minLen_le`, `Strips11.Witness.restrict_solves`
* `Strips11.Bounds.polyPlans_of_GRrep` <- `Strips11.Bounds.minLen_le_of_GRrep`, `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_spec`
* `Strips11.Bounds.inNP_of_GRrep` <- `Strips11.Bounds.polyPlans_of_GRrep`, `Strips11.Witness.inNP_of_polyPlans`

**`Canonical.lean`**

* `Strips11.Witness.polyPlans_of_noFlipZeroTotalBound` <- `Strips11.Witness.card_padTask`, `Strips11.Witness.compTask_minLen`, `Strips11.Witness.compTask_self_init`, `Strips11.Witness.compTask_solvable`, `Strips11.Witness.extState_allFalse`, `Strips11.Witness.extTask_noFlip`, `Strips11.Witness.isPoly_shift`, `Strips11.Witness.minLen_ext`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.polyPlans_of_noFlip`, `Strips11.Witness.solvable_iff_ext`, `Strips11.Witness.solves_of_padTask`
* `Strips11.Witness.polyPlans_iff_noFlipZeroTotalBound` <- `Strips11.Witness.noFlipZeroTotalBound_of_polyPlans`, `Strips11.Witness.polyPlans_of_noFlipZeroTotalBound`
* `Strips11.Witness.relocCount_eq_length_canonical` <- `Strips11.Witness.relocCount_eq_length_of_noFlip`, `Strips11.Witness.valid_mem_acts`
* `Strips11.Witness.polyReloc_of_canonicalRelocBound` <- `Strips11.relocCount_le_length`, `Strips11.Witness.card_padTask`, `Strips11.Witness.compTask_minLen`, `Strips11.Witness.compTask_self_init`, `Strips11.Witness.compTask_solvable`, `Strips11.Witness.extState_allFalse`, `Strips11.Witness.extTask_noFlip`, `Strips11.Witness.isPoly_shift`, `Strips11.Witness.minLen_ext`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.relocCount_eq_length_of_noFlip`, `Strips11.Witness.solvable_iff_ext`, `Strips11.Witness.solves_of_padTask`, `Strips11.Witness.valid_mem_acts`

**`Cert.lean`**

* `Strips11.Cert.reach_of_finset_len` <- `Strips11.Cert.mem_blockActs`, `Strips11.Cert.run_append`, `Strips11.Cert.valid_append`, `Strips11.Cert.valid_singleton`, `Strips11.State.set_other`, `Strips11.State.set_same`
* `Strips11.Cert.blockTask_reach` <- `Strips11.Cert.reach_of_finset`
* `Strips11.Cert.blockTask_certificate_size` <- `Strips11.Cert.blockTask_reach`, `Strips11.Cert.card_erase_allTrue`, `Strips11.Cert.closed_contains_reach`
* `Strips11.Cert.blockTask_no_small_certificate` <- `Strips11.Cert.blockTask_certificate_size`, `Strips11.Cert.closed_sound`
* `Strips11.Cert.card_blockActs_le` <- `Strips11.Cert.card_action_fin`
* `Strips11.Cert.producible_not_sufficient` <- `Strips11.Cert.blockTask_unsolvable`, `Strips11.Cert.exists_other`, `Strips11.Cert.mem_blockActs`
* `Strips11.Cert.barrier_blockTask` <- `Strips11.Cert.step_ne_allTrue`
* `Strips11.Cert.certificate_formats_separated` <- `Strips11.Cert.barrier_blockTask`, `Strips11.Cert.blockTask_certificate_size`
* `Strips11.Cert.plan_shorter_than_reachability` <- `Strips11.Cert.blockTaskP_plan`, `Strips11.Cert.blockTaskP_plan_length`, `Strips11.Cert.blockTask_certificate_size`

**`Cert6Two.lean`**

* `Strips11.Cert6Two.refute_two_goal_linear` <- `Strips11.Cert6Two.T_goal_card`, `Strips11.Cert6Two.T_minLen`, `Strips11.Cert6Two.T_solvable`
* `Strips11.Cert6Two.refute_two_goal_half_square` <- `Strips11.Cert6Two.T_goal_card`, `Strips11.Cert6Two.T_minLen`, `Strips11.Cert6Two.T_solvable`

**`Cert8Two.lean`**

* `Strips11.Cert8Two.refute_two_goal_linear` <- `Strips11.Cert8Two.T_goal_card`, `Strips11.Cert8Two.T_minLen`, `Strips11.Cert8Two.T_solvable`

**`Cert8b.lean`**

* `Strips11.Cert8b.T_minLen` <- `Strips11.Cert8b.T_minLen_ge`, `Strips11.Cert8b.T_minLen_le`

**`CertChain.lean`**

* `Strips11.M1Cert.cert_sound` <- (nothing of this development)
* `Strips11.M1Cert.cert_complete` <- (nothing of this development)
* `Strips11.M1Cert.solve_of_cert` <- `Strips11.M1Cert.cert_sound`
* `Strips11.M1Cert.cert_of_solve` <- `Strips11.M1Cert.cert_complete`
* `Strips11.M1Cert.minLen_le_certMinLen` <- `Strips11.M1Cert.cert_of_solve`, `Strips11.M1Cert.solve_of_cert`, `Strips11.SumTask.minLen_eq_zero_of_not_solvable`, `Strips11.SumTask.minLen_le`, `Strips11.SumTask.minLen_spec`
* `Strips11.M1Cert.minLen_eq_certMinLen` <- `Strips11.M1Cert.certMinLen_le_minLen`, `Strips11.M1Cert.minLen_le_certMinLen`
* `Strips11.M1Cert.polyCert_iff_polyPlans` <- `Strips11.M1Cert.minLen_eq_certMinLen`, `Strips11.SumTask.minLen_le`, `Strips11.SumTask.minLen_spec`

**`ChainFamily.lean`**

* `Strips11.Witness.chainTask_solvable` <- `Strips11.Witness.chainTask_reach_goal`, `Strips11.Witness.plan_of_reach`
* `Strips11.Witness.chainTask_minLen` <- `Strips11.Witness.chainRho_goal`, `Strips11.Witness.chainRho_init`, `Strips11.Witness.chainRho_step`, `Strips11.Witness.chainTask_solvable`, `Strips11.Witness.litPotential_le_length`, `Strips11.Witness.minLen_le_card_of_goal_card_le_one`, `Strips11.Witness.minLen_spec`

**`ChainNoWaste.lean`**

* `Strips11.M8Chain.exists_shorter_of_gap` <- `Strips11.Bounds.run_append`, `Strips11.Bounds.valid_append`, `Strips11.M8Chain.agreeOff_symm`, `Strips11.M8Chain.run_shift`, `Strips11.M8Chain.valid_shift`
* `Strips11.M8Chain.exists_shorter_of_notgoallit` <- `Strips11.Bounds.run_append`, `Strips11.Bounds.valid_append`, `Strips11.M8Chain.agreeOff_run`, `Strips11.M8Chain.valid_of_agree`
* `Strips11.M8Chain.nowaste` <- `Strips11.Bounds.run_append`, `Strips11.M8Chain.exists_shorter_of_gap`, `Strips11.M8Chain.exists_shorter_of_notgoallit`, `Strips11.M8Chain.exists_split_first`, `Strips11.M8Chain.noWriteIn_left`, `Strips11.M8Chain.run_apply_of_nowrite`, `Strips11.Witness.minLen_le`
* `Strips11.M8Chain.nowaste_at` <- `Strips11.M8Chain.nowaste`, `Strips11.M8Chain.take_append_getElem_drop`
* `Strips11.M8Chain.no_later_write_of_unread` <- `Strips11.M8Chain.exists_shorter_of_gap`, `Strips11.M8Chain.exists_split_first`, `Strips11.M8Chain.take_append_getElem_drop`, `Strips11.Witness.minLen_le`

**`ClassWitness.lean`**

* `Strips11.Witness.chainTask2_isRank` <- (nothing of this development)
* `Strips11.Witness.chainTask2_effectsDetermined` <- (nothing of this development)
* `Strips11.Witness.flipTask_minLen` <- `Strips11.Bellman.bd_false_iff`, `Strips11.Witness.flipTask_solves`, `Strips11.Witness.minLen_le`

**`Condensation.lean`**

* `Strips11.M6.run_mono` <- `Strips11.M4Laps.labels_step`, `Strips11.M4Laps.mem_labels`, `Strips11.M6.distinct_nxt`, `Strips11.M6.reach_single`, `Strips11.M6.reach_trans`, `Strips11.M6.step_tok`
* `Strips11.M6.lfinal_append` <- (nothing of this development)
* `Strips11.M6.repeated_literal_confined` <- `Strips11.M6.distinct_lfinal`, `Strips11.M6.lfinal_append`, `Strips11.M6.reach_refl`, `Strips11.M6.runOk_append`, `Strips11.M6.run_mono`

**`CopyCore.lean`**

* `Strips11.CopyCore.pot_step` <- `Strips11.Cfg.clear_apply_of_ne`, `Strips11.Cfg.set_apply_of_ne`, `Strips11.Cfg.set_apply_same`, `Strips11.CopyCore.crk_core`, `Strips11.CopyCore.crk_out`, `Strips11.Witness.pot_update`
* `Strips11.CopyCore.tgRun_pot` <- `Strips11.CopyCore.nSB_spec`, `Strips11.CopyCore.pot_step`
* `Strips11.CopyCore.exists_plan_length_le_of_copyCore` <- `Strips11.goalCfg_agrees`, `Strips11.isGoal_goalCfg`, `Strips11.regressAll_snd_length`, `Strips11.solves_of_tgRun`, `Strips11.tgRun_regressAll`, `Strips11.Bip.count_aux`, `Strips11.Bip.distinct_of_shortest`, `Strips11.CopyCore.countP_eq_filter_length`, `Strips11.CopyCore.crk_le`, `Strips11.CopyCore.filter_sdiff`, `Strips11.CopyCore.tgRun_pot`, `Strips11.Task.goal_consistent`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.pot_le`
* `Strips11.CopyCore.minLen_le_of_copyCore` <- `Strips11.CopyCore.exists_plan_length_le_of_copyCore`, `Strips11.Witness.minLen_le`
* `Strips11.CopyCore.exists_plan_length_le_of_varRank` <- `Strips11.CopyCore.exists_plan_length_le_of_copyCore`
* `Strips11.CopyCore.minLen_le_cubic_of_core` <- `Strips11.CopyCore.minLen_le_of_copyCore`
* `Strips11.CopyCore.exTask_bound` <- `Strips11.CopyCore.exTask_core`, `Strips11.CopyCore.exTask_flips`, `Strips11.CopyCore.exTask_rank`, `Strips11.CopyCore.exTask_solvable`, `Strips11.CopyCore.minLen_le_of_copyCore`

**`Cost.lean`**

* `Strips11.Witness.polyPlans_iff_polyRuns` <- `Strips11.exists_tgRun_of_solves`, `Strips11.isGoal_goalCfg`, `Strips11.solves_of_tgRun`, `Strips11.Task.goal_consistent`
* `Strips11.Witness.verifyFrom_spec` <- (nothing of this development)
* `Strips11.Witness.verify_spec` <- `Strips11.Witness.verifyFrom_spec`
* `Strips11.Witness.verifyFrom_cost` <- `Strips11.Witness.goal_card_le`
* `Strips11.Witness.verify_cost` <- `Strips11.Witness.verifyFrom_cost`
* `Strips11.Witness.inNP_of_polyPlans` <- `Strips11.Witness.verify_cost`, `Strips11.Witness.verify_spec`, `Strips11.Witness.IsPoly.mul_linear`

**`CountA3.lean`**

* `Strips11.A3Count.nsplit_add_labels_le_pairsAll` <- `Strips11.A3Count.labels_lfinal_card_ge`, `Strips11.A3Count.pairs_lfinal_subset_pairsAll`
* `Strips11.A3Count.length_add_labels_le_pairsAll_add_moves` <- `Strips11.A3Count.nsplit_add_labels_le_pairsAll`, `Strips11.A3Count.nsplit_le_length`
* `Strips11.A3Count.step_determined` <- `Strips11.A3Count.holds_of_pre`, `Strips11.A3Count.nxt_inj`, `Strips11.M4Laps.LConf.nxtMove_apply`, `Strips11.M4Laps.LConf.nxtSplit_apply`
* `Strips11.A3Count.lfinal_determines_start` <- `Strips11.A3Count.nxt_inj`
* `Strips11.A3Count.polyPlans_of_excess_poly` <- `Strips11.solves_of_tgRun`, `Strips11.M4Laps.pairsAll_card_le`, `Strips11.M4Laps.runOk_toRun`, `Strips11.Witness.IsPoly.add`
* `Strips11.A3Count.polyPlans_of_polyExc'` <- `Strips11.A3Count.polyPlans_of_excess_poly`
* `Strips11.A3Count.polyPlans_of_poly_moves` <- `Strips11.A3Count.nsplit_add_labels_le_pairsAll`, `Strips11.A3Count.nsplit_le_length`, `Strips11.A3Count.polyPlans_of_excess_poly`

**`DetEffect.lean`**

* `Strips11.DetEffect.val_ne_of_block` <- `Strips11.run_append`, `Strips11.run_apply_of_no_write`, `Strips11.State.set_same`
* `Strips11.DetEffect.writes_card_le_one` <- `Strips11.filter_eq_append_cons`, `Strips11.DetEffect.exists_two_cons`, `Strips11.DetEffect.val_ne_of_block`, `Strips11.Witness.valid_imp_mem_acts`
* `Strips11.DetEffect.length_le_card` <- `Strips11.Bounds.plan_length_eq_sum_writes`, `Strips11.DetEffect.noOpFree_of_shortest`, `Strips11.DetEffect.writes_card_le_one`
* `Strips11.DetEffect.minLen_le_card` <- `Strips11.DetEffect.length_le_card`, `Strips11.Witness.minLen_spec`

**`Dichotomy.lean`**

* `Strips11.Witness.dichotomy_product_bound` <- (nothing of this development)

**`Distance.lean`**

* `Strips11.Witness.legal_step` <- `Strips11.Witness.flipAt_other`, `Strips11.Witness.flipAt_same`, `Strips11.Witness.set_of_eq`
* `Strips11.Witness.dp_le_succ_of_legal` <- `Strips11.run_append_singleton`, `Strips11.valid_append_singleton`, `Strips11.Witness.legal_step`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`
* `Strips11.Witness.exists_legal_of_dp_pos` <- `Strips11.run_append_singleton`, `Strips11.valid_append_singleton`, `Strips11.State.set_eq_self`, `Strips11.State.set_other`, `Strips11.State.set_same`, `Strips11.Witness.dp_le_succ_of_legal`, `Strips11.Witness.flipAt_other`, `Strips11.Witness.flipAt_same`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.solves_padTask`

**`EngCert9.lean`**

* `Strips11.EngCert9.T_minLen` <- `Strips11.EngCert9.T_minLen_ge`, `Strips11.EngCert9.T_minLen_le`

**`Engine7.lean`**

* `Strips11.M1A3Engine.excess2` <- (nothing of this development)
* `Strips11.M1A3Engine.E2_polyExc_six` <- `Strips11.M1A3Engine.goal2_reached`, `Strips11.M1A3Engine.run2`, `Strips11.M1A3Engine.start2`

**`EngineFamily.lean`**

* `Strips11.M10Engine.engine_len_even` <- `Strips11.M10Engine.blen_even`, `Strips11.M10Engine.plan_len`
* `Strips11.M10Engine.engine_len_odd` <- `Strips11.M10Engine.blen_odd`, `Strips11.M10Engine.plan_len`
* `Strips11.M10Engine.engine_headline` <- `Strips11.M10Engine.engine_solves`, `Strips11.M10Engine.plan_len`

**`ExcDecomp.lean`**

* `Strips11.M2Exc.pairsAll_eq` <- `Strips11.M2Exc.pairsAll_subset`, `Strips11.M2Exc.pairs_subset_pairsAll`, `Strips11.M2Exc.stepPairs_subset_pairsAll`
* `Strips11.M2Exc.stepTok_mem_stepPairs` <- (nothing of this development)
* `Strips11.M2Exc.excess_decomp` <- `Strips11.M2Exc.moveToks_length`, `Strips11.M2Exc.moveToks_toFinset_subset`, `Strips11.M2Exc.moves_add_splits`, `Strips11.M2Exc.stepToks_length`, `Strips11.M2Exc.stepToks_toFinset_subset`, `Strips11.M2Exc.sum_count_eq_length`, `Strips11.M2Exc.sum_dcount`
* `Strips11.M2Exc.excess_eq_repeats_sub` <- `Strips11.M2Exc.pairsAll_eq`
* `Strips11.M2Exc.polyPlans_iff_repeatBound` <- `Strips11.M2Exc.polyPlans_of_repeatBound`, `Strips11.M2Exc.repeatBound_of_polyPlans`
* `Strips11.M2Exc.engine7_moves_token2` <- (nothing of this development)

**`ExcLower.lean`**

* `Strips11.M1Exc.minLen_le_mul_goal_card_add_excess` <- `Strips11.solves_of_tgRun`, `Strips11.M1Exc.pairsAll_card_le_mul_goal_card`, `Strips11.M4Laps.runOk_toRun`, `Strips11.Witness.minLen_le`
* `Strips11.M1Exc.Path6_excess_ge_nine` <- `Strips11.M1Exc.minLen_le_mul_goal_card_add_excess`, `Strips11.Path6.T_goal_card`, `Strips11.Path6.T_minLen`

**`Excess8.lean`**

* `Strips11.Excess8.T_minLen` <- `Strips11.Excess8.T_minLen_ge`, `Strips11.Excess8.T_minLen_le`
* `Strips11.Excess8.run_ok` <- (nothing of this development)
* `Strips11.Excess8.pair_len` <- (nothing of this development)
* `Strips11.Excess8.excess_summary` <- `Strips11.Excess8.T_goal_card`, `Strips11.Excess8.T_minLen`, `Strips11.Excess8.pair_len`, `Strips11.Excess8.pair_nodup`, `Strips11.Excess8.run_ok`

**`ExcessLocal.lean`**

* `Strips11.M13.excess_identity` <- `Strips11.M13.acc_pairs_eq`, `Strips11.M13.acc_spec`, `Strips11.M13.label_mem_of_mem_pairs`
* `Strips11.M13.excess_le_moves` <- `Strips11.M13.acc_pairs_eq`, `Strips11.M13.acc_spec`, `Strips11.M13.label_mem_of_mem_pairs`
* `Strips11.M13.polyExc_iff_repeat` <- `Strips11.M13.excess_identity`

**`FlipRank.lean`**

* `Strips11.Witness.flips_le_of_plan` <- `Strips11.length_le_relocCount_add`, `Strips11.Witness.countP_flip_add_reloc`
* `Strips11.Witness.tgRun_length_le_pot_flip` <- `Strips11.Witness.isFlipB_eq`, `Strips11.Witness.pot_tgStep_flip`
* `Strips11.Witness.exists_plan_length_le_of_copyRank` <- `Strips11.exists_min_noOpFree`, `Strips11.goalCfg_agrees`, `Strips11.isGoal_goalCfg`, `Strips11.solves_of_tgRun`, `Strips11.tgRun_regressAll`, `Strips11.Task.goal_consistent`, `Strips11.Witness.flips_le_of_plan`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.pot_le`, `Strips11.Witness.regressAll_countP_flip`, `Strips11.Witness.tgRun_length_le_pot_flip`
* `Strips11.Witness.exists_plan_length_le_four_n_sq` <- `Strips11.Witness.exists_plan_length_le_of_copyRank`
* `Strips11.Witness.flipPairTask_copyRank` <- `Strips11.Witness.exists_plan_length_le_of_copyRank`, `Strips11.Witness.flipPairTask_solves`

**`FormDict.lean`**

* `Strips11.Witness.polyReloc_of_relocGoalBound` <- `Strips11.Witness.goal_card_le_of_solvable`
* `Strips11.Witness.holeBound_one_of_relocGoalBound` <- `Strips11.exists_solve_length_le`, `Strips11.Witness.minLen_le`
* `Strips11.Witness.polyPlans_of_relocGoalBound` <- `Strips11.Witness.holeBound_one_of_relocGoalBound`, `Strips11.Witness.minLen_le_of_holeBound`, `Strips11.Witness.minLen_spec`
* `Strips11.Witness.inNP_of_relocGoalBound` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_relocGoalBound`
* `Strips11.Witness.polyPlans_of_relocHoleSq` <- `Strips11.Witness.holeBound_one_of_relocHoleSq`, `Strips11.Witness.polyPlans_of_holeBound`
* `Strips11.Witness.inNP_of_relocHoleSq` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_relocHoleSq`
* `Strips11.Witness.threeForms` <- `Strips11.Witness.partialGoalBound_of_polyPlans`, `Strips11.Witness.polyPlans_of_polyReloc`, `Strips11.Witness.polyReloc_of_polyPlans`, `Strips11.Witness.reachBound_of_polyPlans`
* `Strips11.Witness.no_quadratic_bound_below` <- `Strips11.Hole8.T8_minLen`, `Strips11.Hole8.T8_solvable`
* `Strips11.Witness.le_of_holeBound` <- `Strips11.Hole8.T8_goal_card`, `Strips11.Hole8.T8_minLen`, `Strips11.Hole8.T8_solvable`
* `Strips11.Witness.not_holeBound_of_mul_lt` <- `Strips11.Witness.le_of_holeBound`
* `Strips11.Witness.constant_window` <- `Strips11.Witness.le_of_holeBound`, `Strips11.Witness.not_holeBound_of_mul_lt`
* `Strips11.Witness.T8_reloc_nG` <- `Strips11.relocCount_le_length`, `Strips11.Hole8.T8_goal_card`, `Strips11.Hole8.T8_reloc_lower`, `Strips11.Hole8.plan51_len`, `Strips11.Hole8.plan51_solves`
* `Strips11.Witness.open_target` <- `Strips11.Witness.inNP_of_holeBound`

**`GRneAlias.lean`**

* `Strips11.grne_forms` <- (nothing of this development)

**`Gauge.lean`**

* `Strips11.minLen_gauge` <- `Strips11.gauge_involutive`, `Strips11.solvable_iff`, `Strips11.solves_map`, `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.exists_gauge_init_false` <- `Strips11.minLen_gauge`, `Strips11.solvable_iff`
* `Strips11.minLen_le_of_init_false` <- `Strips11.gauge_goal_card`, `Strips11.minLen_gauge`
* `Strips11.polyPlans_of_init_false` <- `Strips11.minLen_gauge`, `Strips11.solvable_iff`
* `Strips11.minLen_acts_mono` <- `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`

**`Grne2.lean`**

* `Strips11.Grne2.E7_reloc_lower` <- `Strips11.Grne2.rho_goal`, `Strips11.Grne2.rho_init`, `Strips11.Grne2.rho_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.Grne2.E7_minLen` <- `Strips11.Grne2.E7_minLen_ge`, `Strips11.Grne2.E7_minLen_le`
* `Strips11.Grne2.E7_every_deletion_expensive` <- `Strips11.Grne2.E7_minLen`, `Strips11.Grne2.E7_sub_le`
* `Strips11.Grne2.not_GRne_two` <- `Strips11.Grne2.E7_every_deletion_expensive`, `Strips11.Grne2.E7_goal_nonempty`, `Strips11.Grne2.E7_solvable`
* `Strips11.Grne2.not_GRne_two'` <- `Strips11.Grne2.E7_every_deletion_expensive`, `Strips11.Grne2.E7_goal_nonempty`, `Strips11.Grne2.E7_solvable`
* `Strips11.Grne2.E7_increment_profile` <- `Strips11.Grne2.E7_minLen`, `Strips11.Grne2.E7_sub_le`

**`GuardDet.lean`**

* `Strips11.GuardDet.no_block_of_guard` <- `Strips11.agreeOff_self_step`, `Strips11.agreeOff_symm`, `Strips11.prefix_run`, `Strips11.run_agreeOff`, `Strips11.run_append`, `Strips11.run_apply_of_no_write`, `Strips11.valid_append`, `Strips11.valid_congr`, `Strips11.GuardDet.exists_append_cons_of_mem`, `Strips11.GuardDet.valid_at`, `Strips11.State.set_other`, `Strips11.State.set_same`
* `Strips11.GuardDet.writes_card_le_two` <- `Strips11.filter_eq_append_cons`, `Strips11.DetEffect.noOpFree_of_shortest`, `Strips11.DetEffect.val_ne_of_block`, `Strips11.GuardDet.exists_three_cons`, `Strips11.GuardDet.guard_unique`, `Strips11.GuardDet.no_block_of_guard`, `Strips11.Witness.minLen_le`
* `Strips11.GuardDet.length_le_two_mul` <- `Strips11.Bounds.plan_length_eq_sum_writes`, `Strips11.GuardDet.writes_card_le_two`
* `Strips11.GuardDet.minLen_le_two_mul` <- `Strips11.GuardDet.length_le_two_mul`, `Strips11.Witness.minLen_spec`

**`Hamming.lean`**

* `Strips11.Increment.not_GR` <- (nothing of this development)
* `Strips11.Increment.minLen_le_of_GRne` <- `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Increment.polyPlans_of_GRne` <- `Strips11.Increment.minLen_le_of_GRne`, `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_spec`
* `Strips11.Increment.inNP_of_GRne` <- `Strips11.Increment.polyPlans_of_GRne`, `Strips11.Witness.inNP_of_polyPlans`
* `Strips11.Increment.minLen_restrict_fullTask_eq_zero` <- `Strips11.Increment.mem_fullGoal`, `Strips11.Witness.minLen_le`
* `Strips11.Increment.dist_eq_increment` <- `Strips11.Increment.minLen_restrict_fullTask_eq_zero`
* `Strips11.Increment.minLen_fullTask_le_of_GRU` <- `Strips11.Increment.minLen_restrict_fullTask_eq_zero`
* `Strips11.Increment.not_GRU_of_dist_gt` <- `Strips11.Increment.dist_le_of_GRU`
* `Strips11.Increment.minLen_le_of_singleton_goal` <- `Strips11.Witness.minLen_le`
* `Strips11.Increment.valid_of_noBreak` <- `Strips11.State.set_other`
* `Strips11.Increment.goal_of_spawnCert` <- `Strips11.Increment.eq_of_mem_goal`, `Strips11.Increment.run_sat_iff`
* `Strips11.Increment.solves_of_spawnCert` <- `Strips11.Increment.goal_of_spawnCert`, `Strips11.Increment.valid_of_noBreak`
* `Strips11.Increment.exists_plan_le_card` <- `Strips11.Increment.length_le_card_of_nodup`, `Strips11.Increment.solves_of_spawnCert`
* `Strips11.Increment.not_Dichotomy` <- (nothing of this development)
* `Strips11.Increment.dichotomy_product_bound_on` <- (nothing of this development)
* `Strips11.Increment.not_GRne_zero` <- `Strips11.Increment.exTask_cons`, `Strips11.Increment.exTask_minLen`, `Strips11.Increment.exTask_spawnCert`, `Strips11.Increment.solves_of_spawnCert`, `Strips11.Witness.minLen_le`
* `Strips11.Increment.valid_of_preOk` <- `Strips11.Increment.applyW_set`
* `Strips11.Increment.solves_of_supplyCert` <- `Strips11.Increment.applyW_bot`, `Strips11.Increment.eq_of_mem_goal`, `Strips11.Increment.run_sat_iff`, `Strips11.Increment.valid_of_preOk`
* `Strips11.Increment.exists_plan_le_card_of_supplyCert` <- `Strips11.Increment.length_le_card_of_nodup`, `Strips11.Increment.solves_of_supplyCert`
* `Strips11.Increment.preOk_of_noBreak` <- `Strips11.Cfg.set_apply_of_ne`

**`Hole6.lean`**

* `Strips11.HoleSix.T6_reloc_lower` <- `Strips11.HoleSix.rho6_goal`, `Strips11.HoleSix.rho6_init`, `Strips11.HoleSix.rho6_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.HoleSix.T6_violates` <- `Strips11.HoleSix.T6_goal_card`
* `Strips11.HoleSix.not_reloc_le_n_mul_goalCard` <- `Strips11.HoleSix.T6_goal_card`, `Strips11.HoleSix.T6_reloc_lower`, `Strips11.HoleSix.T6_solvable`
* `Strips11.HoleSix.T6_minLen` <- `Strips11.relocCount_le_length`, `Strips11.Hole8.plan51_len`, `Strips11.HoleSix.T6_reloc_lower`, `Strips11.HoleSix.T6_solvable`, `Strips11.HoleSix.plan51_solves6`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.HoleSix.no_len_le_n_mul_goalCard` <- `Strips11.relocCount_le_length`, `Strips11.HoleSix.T6_goal_card`, `Strips11.HoleSix.T6_reloc_lower`, `Strips11.HoleSix.T6_solvable`
* `Strips11.HoleSix.T6_not_rankable` <- `Strips11.HoleSix.T6_hasRelCycle`, `Strips11.RelocCycle.hasRelCycle_of_rank`

**`Hole8.lean`**

* `Strips11.Hole8.T8_reloc_lower` <- `Strips11.Hole8.rho_goal`, `Strips11.Hole8.rho_init`, `Strips11.Hole8.rho_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.Hole8.T8_minLen` <- `Strips11.Hole8.T8_minLen_ge`, `Strips11.Hole8.T8_minLen_le`
* `Strips11.Hole8.T8_sharp` <- `Strips11.Hole8.T8_minLen`

**`HoleBound.lean`**

* `Strips11.Witness.minLen_le_succ_of_total_goal` <- `Strips11.State.set_eq_self`, `Strips11.State.set_other`, `Strips11.State.set_same`, `Strips11.Witness.eq_set_of_agree`, `Strips11.Witness.goal_var_surj`, `Strips11.Witness.lit_eq_of_var_val`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`, `Strips11.Witness.run_concat_last`, `Strips11.Witness.set_congr_of_agree`, `Strips11.Witness.valid_concat_last`, `Strips11.Witness.valid_restrictTask`
* `Strips11.Witness.minLen_le_of_holeBound` <- `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_le_succ_of_total_goal`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Witness.polyPlans_of_holeBound` <- `Strips11.Witness.minLen_le_of_holeBound`, `Strips11.Witness.minLen_spec`
* `Strips11.Witness.inNP_of_holeBound` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_holeBound`
* `Strips11.Witness.minLen_le_two_n_of_goal_card_le_one` <- `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.plan_of_reach`, `Strips11.Witness.reachSet_le_two_n`, `Strips11.Witness.reach_of_plan`

**`HubCert.lean`**

* `Strips11.HubCert.hub_forced` <- `Strips11.HubCert.rw_init`, `Strips11.HubCert.wlength_lower_aux`

**`Interface.lean`**

* `Strips11.Interface.minLen_le_add_of_plans` <- `Strips11.Interface.agree_run`, `Strips11.Interface.agree_run_nil`, `Strips11.Interface.mem_sub_acts`, `Strips11.Interface.mem_sub_goal`, `Strips11.Interface.sat_congr`, `Strips11.Interface.sub_acts_subset`, `Strips11.Interface.valid_mono`, `Strips11.Interface.valid_of_agree`, `Strips11.SumTask.minLen_le`, `Strips11.SumTask.run_append`, `Strips11.SumTask.valid_append`, `Strips11.SumTask.valid_mem`
* `Strips11.Interface.le_minLen_add` <- `Strips11.Interface.filter_solves_sub`, `Strips11.Interface.length_filter_add`, `Strips11.SumTask.minLen_le`, `Strips11.SumTask.minLen_spec`, `Strips11.SumTask.valid_mem`
* `Strips11.Interface.minLen_add_of_readOnly` <- `Strips11.Interface.filter_solves_sub`, `Strips11.Interface.le_minLen_add`, `Strips11.Interface.minLen_le_add_of_plans`, `Strips11.SumTask.minLen_spec`, `Strips11.SumTask.valid_mem`
* `Strips11.NoTruth.not_solvable_of_needsTrue` <- `Strips11.NoTruth.run_allFalse`
* `Strips11.NoTruth.not_solvable_of_fixed` <- `Strips11.SumTask.valid_mem`
* `Strips11.NoTruth.laneTask_not_solvable` <- `Strips11.NoTruth.not_solvable_of_needsTrue`

**`Justify.lean`**

* `Strips11.Justify.exists_read_between` <- `Strips11.no_irrelevant_block`, `Strips11.Justify.effAt_getElem`, `Strips11.Justify.eq_take_getElem_take_getElem_drop`, `Strips11.Justify.exists_index_of_mem_take_drop`, `Strips11.Justify.nxt_gt`, `Strips11.Justify.nxt_min`, `Strips11.Justify.nxt_spec`
* `Strips11.Justify.justR_inj` <- `Strips11.Justify.effAt_getElem`, `Strips11.Justify.justR_spec`, `Strips11.Justify.nxt_le_of_eff`
* `Strips11.Justify.lev_succ` <- `Strips11.Justify.exists_rIter_none`, `Strips11.Justify.lev_min`, `Strips11.Justify.lev_spec`, `Strips11.Justify.rIter_add`, `Strips11.Justify.rIter_one`, `Strips11.Justify.rIter_zero`
* `Strips11.Justify.exists_term_iter` <- `Strips11.Justify.lev_min`, `Strips11.Justify.lev_spec`, `Strips11.Justify.rIter_succ`
* `Strips11.Justify.card_level_le_terms` <- `Strips11.Justify.exists_term_iter`, `Strips11.Justify.rIter_inj`
* `Strips11.Justify.card_eq_sum_lev` <- `Strips11.Justify.lev_pos`
* `Strips11.Justify.card_terms_le` <- `Strips11.Justify.effAt_getElem`, `Strips11.Justify.nxt_le`, `Strips11.Justify.nxt_le_of_eff`
* `Strips11.Justify.card_terms_le_written` <- `Strips11.Justify.effAt_getElem`, `Strips11.Justify.nxt_le`, `Strips11.Justify.nxt_le_of_eff`
* `Strips11.Justify.lev_le_length` <- `Strips11.Justify.exists_term_iter`, `Strips11.Justify.lev_pos`, `Strips11.Justify.rIter_le`
* `Strips11.Justify.length_le_n_mul_depth` <- `Strips11.Justify.card_eq_sum_lev`, `Strips11.Justify.card_level_le_terms`, `Strips11.Justify.card_terms_le`, `Strips11.Justify.lev_le_depth`
* `Strips11.Justify.length_le_written_mul_depth` <- `Strips11.Justify.card_eq_sum_lev`, `Strips11.Justify.card_level_le_terms`, `Strips11.Justify.card_terms_le_written`, `Strips11.Justify.lev_le_depth`
* `Strips11.Justify.exists_shortest_justified` <- `Strips11.exists_min_noOpFree`, `Strips11.Justify.exists_read_between`, `Strips11.Justify.justR_isSome`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.Justify.minLen_le_n_mul_justDepth` <- `Strips11.Justify.justDepth_spec`, `Strips11.Justify.length_le_n_mul_depth`
* `Strips11.Justify.polyPlans_of_polyDepth` <- `Strips11.Justify.justDepth_spec`, `Strips11.Justify.minLen_le_n_mul_justDepth`
* `Strips11.Justify.polyPlans_of_depthBound` <- `Strips11.Justify.polyDepth_of_depthBound`, `Strips11.Justify.polyPlans_of_polyDepth`
* `Strips11.Justify.inNP_of_depthBound` <- `Strips11.Justify.polyPlans_of_depthBound`, `Strips11.Witness.inNP_of_polyPlans`
* `Strips11.Justify.lev_eq_distinct_add_laps` <- `Strips11.Justify.chainVars_length`
* `Strips11.Justify.lev_le_n_add_laps` <- `Strips11.Justify.dedup_chainVars_le`, `Strips11.Justify.lev_eq_distinct_add_laps`
* `Strips11.Justify.depth_le_n_add` <- `Strips11.Justify.lev_le_n_add_laps`
* `Strips11.Justify.polyPlans_of_lapBound` <- `Strips11.Justify.depth_le_n_add`, `Strips11.Justify.justDepth_le_depth`, `Strips11.Justify.polyPlans_of_polyDepth`

**`Kernel.lean`**

* `Strips11.M1Kernel.writes_le_one_of_unread` <- `Strips11.agreeOff_self_step`, `Strips11.filter_eq_append_cons`, `Strips11.run_agreeOff`, `Strips11.run_append`, `Strips11.valid_append`, `Strips11.valid_congr`, `Strips11.valid_cons`, `Strips11.DetEffect.exists_two_cons`, `Strips11.State.set_other`, `Strips11.State.set_same`, `Strips11.Witness.minLen_le`, `Strips11.Witness.valid_imp_mem_acts`
* `Strips11.M1Kernel.minLen_succ_le_of_writeBound` <- `Strips11.Bip.count_aux`, `Strips11.Bip.distinct_of_shortest`, `Strips11.Bip.filtered_le_card`, `Strips11.Witness.minLen_spec`
* `Strips11.M1Kernel.minLen_succ_le_kernel` <- `Strips11.Bip.mem_bipolarSet_iff`, `Strips11.Bip.writes_le_one_of_unipolar`, `Strips11.DetEffect.noOpFree_of_shortest`, `Strips11.M1Kernel.minLen_succ_le_of_writeBound`, `Strips11.M1Kernel.not_mem_readSet_iff`, `Strips11.M1Kernel.writes_le_one_of_unread`
* `Strips11.M1Kernel.minLen_le_pow_kernel` <- `Strips11.M1Kernel.minLen_succ_le_kernel`
* `Strips11.M1Kernel.minLen_le_quadratic_of_few_read` <- `Strips11.M1Kernel.kernelSet_subset_read`, `Strips11.M1Kernel.minLen_le_pow_kernel`
* `Strips11.M1Kernel.writes_le_one_of_notMem_kernel` <- `Strips11.Bip.mem_bipolarSet_iff`, `Strips11.Bip.writes_le_one_of_unipolar`, `Strips11.DetEffect.noOpFree_of_shortest`, `Strips11.M1Kernel.not_mem_readSet_iff`, `Strips11.M1Kernel.writes_le_one_of_unread`

**`L4Energy.lean`**

* `Strips11.M5L4.eff_length_le` <- (nothing of this development)
* `Strips11.M5L4.exists_plan_length_le_of_descends` <- `Strips11.M5L4.eff_length_le`, `Strips11.M5L4.eff_valid`, `Strips11.M5L4.exists_eff_of_valid`
* `Strips11.M5L4.not_descends_of_conflict` <- `Strips11.M5L4.cycState_sat`, `Strips11.M5L4.cycState_sat'`, `Strips11.M5L4.cyc_ne`, `Strips11.M5L4.cyc_step`, `Strips11.State.set_other`
* `Strips11.M5L4.path6_not_descends` <- `Strips11.M5L4.not_descends_of_conflict`, `Strips11.M5L4.p6a_mem`, `Strips11.M5L4.p6b_mem`
* `Strips11.M5L4.path6_not_descends_reachable` <- `Strips11.M5L4.not_descendsReach_of_conflict`, `Strips11.M5L4.p6_cycState_reachable`, `Strips11.M5L4.p6a_mem`, `Strips11.M5L4.p6b_mem`
* `Strips11.M5L4.p6_long_runs` <- `Strips11.M5L4.p6_init_two_cycle`, `Strips11.M5L4.p6a_mem`, `Strips11.M5L4.p6b_mem`, `Strips11.M5L4.run_append`, `Strips11.M5L4.valid_append`

**`Laps.lean`**

* `Strips11.M4Laps.pairsAll_card_le` <- `Strips11.M4Laps.labels_card_le`, `Strips11.M4Laps.pairsAll_subset`
* `Strips11.M4Laps.exists_labelled_run` <- `Strips11.M4Laps.exists_labelled_step`
* `Strips11.M4Laps.polyPlans_of_polyExc` <- `Strips11.solves_of_tgRun`, `Strips11.M4Laps.pairsAll_card_le`, `Strips11.M4Laps.runOk_toRun`
* `Strips11.M4Laps.inNP_of_polyExc` <- `Strips11.M4Laps.polyPlans_of_polyExc`, `Strips11.Witness.inNP_of_polyPlans`

**`LapsAppend.lean`**

* `Strips11.M3Append.pairs_card_step` <- `Strips11.M3Append.pairs_nxtMove_card`, `Strips11.M3Append.pairs_nxtSplit_card`, `Strips11.M4Laps.has_some_of_holds`, `Strips11.M4Laps.LConf.val_eq_none`
* `Strips11.M3Append.pairsAll_append_card_le` <- `Strips11.M13.excess_identity`, `Strips11.M13.pairs_subset_pairsAll`, `Strips11.M3Append.pairsAll_append`, `Strips11.M3Append.pairs_card_mono`, `Strips11.M3Append.pairs_lfinal_subset_pairsAll`, `Strips11.M3Append.runOk_append`
* `Strips11.M3Append.excess_append_ge` <- `Strips11.M3Append.pairsAll_append_card_le`

**`LastStep.lean`**

* `Strips11.LastStep.last_eff_mem_goal` <- `Strips11.LastStep.lit_eq_of_var_val`, `Strips11.LastStep.run_concat`, `Strips11.LastStep.valid_concat`, `Strips11.State.sat_set`, `Strips11.State.set_other`, `Strips11.Witness.minLen_le`
* `Strips11.LastStep.last_pre_ne_eff` <- `Strips11.LastStep.run_concat`, `Strips11.LastStep.valid_concat`, `Strips11.State.set_eq_self`, `Strips11.Witness.minLen_le`
* `Strips11.LastStep.last_pre_trichotomy` <- `Strips11.LastStep.lit_eq_of_var_val`, `Strips11.LastStep.run_concat`, `Strips11.LastStep.valid_concat`, `Strips11.State.set_other`
* `Strips11.LastStep.minLen_le_succ_of_flip` <- `Strips11.Bounds.minLen_le_of_repair`, `Strips11.LastStep.sat_twin_of_not_sat`, `Strips11.LastStep.val_eq_not_of_ne`, `Strips11.State.sat_set`, `Strips11.State.set_other`
* `Strips11.LastStep.increment_le_one_or_helper` <- `Strips11.Bounds.minLen_le_succ_of_usable_producer`, `Strips11.LastStep.exists_append_singleton`, `Strips11.LastStep.last_eff_mem_goal`, `Strips11.LastStep.last_pre_ne_eff`, `Strips11.LastStep.last_pre_trichotomy`, `Strips11.LastStep.lit_eq_of_var_val`, `Strips11.LastStep.minLen_le_succ_of_flip`, `Strips11.LastStep.run_concat`, `Strips11.LastStep.valid_concat`, `Strips11.State.sat_set`, `Strips11.Witness.minLen_spec`
* `Strips11.LastStep.exists_increment_le_one_of_no_helper` <- `Strips11.LastStep.increment_le_one_or_helper`, `Strips11.LastStep.last_eff_mem_goal`, `Strips11.LastStep.valid_concat`
* `Strips11.LastStep.polyPlans_iff_totalGoal` <- `Strips11.LastStep.valid_of_acts_eq`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.LastStep.exists_sibling_of_card` <- `Strips11.LastStep.valid_of_acts_eq`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.LastStep.minLen_le_of_goalCard_pred_bound` <- `Strips11.LastStep.exists_sibling_of_card`
* `Strips11.LastStep.holeBound_of_goalCard_pred` <- `Strips11.LastStep.exists_sibling_of_card`
* `Strips11.LastStep.minLen_le_of_totalGoal_bound` <- `Strips11.LastStep.valid_of_acts_eq`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`

**`LitPotential.lean`**

* `Strips11.Witness.litPotential_le_length` <- `Strips11.Witness.le_psi`, `Strips11.Witness.psi_init`, `Strips11.Witness.psi_run_le`

**`Locks.lean`**

* `Strips11.M3Lock.established_only_by_own_eff` <- `Strips11.M3Lock.lit_eq_of`, `Strips11.M3Lock.nxt_false_val`, `Strips11.M3Lock.nxt_true_val`, `Strips11.M4Laps.has_some_of_holds`
* `Strips11.M3Lock.broken_only_by_own_pre` <- `Strips11.M3Lock.nxt_false_val`, `Strips11.M3Lock.nxt_true_val`, `Strips11.M3Lock.pre_eq_of_holds`, `Strips11.M4Laps.has_some_of_holds`
* `Strips11.M3Lock.frozen_no_consumption` <- (nothing of this development)
* `Strips11.M3Lock.step_potential` <- `Strips11.M3Lock.established_only_by_own_eff`
* `Strips11.M3Lock.countC_le_countW_add` <- `Strips11.M3Lock.step_potential`
* `Strips11.M3Lock.countC_le_countW` <- `Strips11.M3Lock.countC_le_countW_add`
* `Strips11.M3Lock.frozen_one_writer` <- `Strips11.M3Lock.countC_le_countW_add`, `Strips11.M3Lock.frozen_countC`, `Strips11.M3Lock.frozen_countW_le_one`
* `Strips11.M3Lock.pinned_label` <- `Strips11.M4Laps.has_some_of_holds`, `Strips11.M4Laps.LConf.nxtMove_apply`, `Strips11.M4Laps.LConf.nxtSplit_apply`, `Strips11.M4Laps.LConf.nxt_false`, `Strips11.M4Laps.LConf.nxt_true`
* `Strips11.M3Lock.full_only_flips` <- (nothing of this development)
* `Strips11.M3Lock.consumption_forces_rebuild` <- `Strips11.M3Lock.countC_le_countW`, `Strips11.M3Lock.countW_eq_countA_of_uniqueProducer`
* `Strips11.M3Lock.consumption_le_consumer` <- `Strips11.M3Lock.countC_le_countP`, `Strips11.M3Lock.countP_le_countA_of_uniqueConsumer`
* `Strips11.M3Lock.engine1_rebuild_plus` <- `Strips11.M3Lock.consumption_forces_rebuild`, `Strips11.M3Lock.engine1_producer_plus`

**`M11Ring.lean`**

* `Strips11.M11Ring.step_le` <- `Strips11.M11Ring.trk_set_inr`, `Strips11.M11Ring.trk_step_of_hubA`, `Strips11.Quad.phi_copy_le`, `Strips11.Quad.phi_set_zero_le`, `Strips11.Quad.pv_val`
* `Strips11.M11Ring.phi_run_le` <- `Strips11.M11Ring.filter_len_cons_neg`, `Strips11.M11Ring.filter_len_cons_pos`, `Strips11.M11Ring.step_le`, `Strips11.M11Ring.trk_step_of_hubA`
* `Strips11.M11Ring.hdist_stepH` <- (nothing of this development)
* `Strips11.M11Ring.hdist_run_le` <- `Strips11.M11Ring.filter_len_cons_neg`, `Strips11.M11Ring.filter_len_cons_pos`, `Strips11.M11Ring.hdist_stepH`, `Strips11.M11Ring.hnext_hAct`, `Strips11.M11Ring.hubA_iff`, `Strips11.M11Ring.hubA_mem`, `Strips11.M11Ring.hubOf_step`
* `Strips11.M11Ring.mem_goal_hub` <- (nothing of this development)
* `Strips11.M11Ring.ring_plan_length_ge` <- `Strips11.M11Ring.goal_hub`, `Strips11.M11Ring.goal_track`, `Strips11.M11Ring.hdist_all`, `Strips11.M11Ring.hdist_none`, `Strips11.M11Ring.hdist_run_le`, `Strips11.M11Ring.phi_goal`, `Strips11.M11Ring.phi_run_le`, `Strips11.M11Ring.trk_init`, `Strips11.Quad.phi_const`
* `Strips11.M11Ring.ring_minLen_ge` <- `Strips11.M11Ring.plen_spec`, `Strips11.M11Ring.ring_plan_length_ge`
* `Strips11.M11Ring.ring_no_linear_bound` <- `Strips11.M11Ring.ring_plan_length_ge`
* `Strips11.M11Ring.every_var_on_cycle` <- `Strips11.M11Ring.dedge_copy`, `Strips11.M11Ring.dedge_hub`, `Strips11.M11Ring.dedge_wrap`, `Strips11.M11Ring.refl_up`, `Strips11.M11Ring.transGen_of_step`
* `Strips11.M11Ring.ring4_minLen` <- `Strips11.M11Ring.plan9_length`, `Strips11.M11Ring.plan9_solves`, `Strips11.M11Ring.plen_le`, `Strips11.M11Ring.ring4_solvable`, `Strips11.M11Ring.ring_minLen_ge`

**`M8RelocRefute.lean`**

* `Strips11.M8.not_relocConj` <- `Strips11.M8.path6_datum`
* `Strips11.M8.not_relocQuadConj` <- `Strips11.M8.path6_datum`
* `Strips11.M8.not_relocOneHole` <- `Strips11.M8.path6_datum`
* `Strips11.M8.not_relocOneHoleSharp` <- `Strips11.M8.path6_datum`
* `Strips11.M8.not_relocPartialConj` <- `Strips11.M8.not_relocOneHole`, `Strips11.RelocCore.relocPartialConj_iff_oneHole`

**`Marginal.lean`**

* `Strips11.Increment.minLen_le_of_GRpoly` <- `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Increment.polyPlans_of_GRpoly` <- `Strips11.Increment.goal_card_le_of_solvable`, `Strips11.Increment.minLen_le_of_GRpoly`, `Strips11.Witness.minLen_spec`
* `Strips11.Increment.GRpoly_of_polyPlans` <- `Strips11.Witness.minLen_le`
* `Strips11.Increment.polyPlans_iff_exists_GRpoly` <- `Strips11.Increment.GRpoly_of_polyPlans`, `Strips11.Increment.polyPlans_of_exists_GRpoly`
* `Strips11.Increment.not_polyPlans_iff` <- `Strips11.Increment.GRpoly_of_polyPlans`, `Strips11.Increment.polyPlans_of_GRpoly`
* `Strips11.Increment.polyPlans_of_GRpolyU` <- `Strips11.Increment.GRpoly_of_GRpolyU`, `Strips11.Increment.polyPlans_of_GRpoly`
* `Strips11.Increment.polyPlans_iff_exists_GRpolyU` <- `Strips11.Increment.polyPlans_of_GRpolyU`, `Strips11.Witness.minLen_le`
* `Strips11.Increment.minLen_le_succ_of_HoleBoundPoly` <- `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_le_succ_of_total_goal`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Increment.polyPlans_of_HoleBoundPoly` <- `Strips11.Increment.minLen_le_succ_of_HoleBoundPoly`, `Strips11.Witness.minLen_spec`
* `Strips11.Increment.polyPlans_iff_exists_HoleBoundPoly` <- `Strips11.Increment.polyPlans_of_HoleBoundPoly`, `Strips11.Witness.minLen_le`
* `Strips11.Increment.minLen_restrict_eq_min_flip` <- `Strips11.Increment.restrict_eq_goalSet`, `Strips11.Increment.sat_twin_iff`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`, `Strips11.Witness.valid_restrictTask`, `Strips11.Witness.Sens.minLen_goalSet_le`, `Strips11.Witness.Sens.valid_goalSet`
* `Strips11.Increment.increment_eq_flip` <- `Strips11.Increment.minLen_restrict_eq_min_flip`
* `Strips11.Increment.polyReloc_of_RelocMarg` <- `Strips11.Increment.goal_card_le_of_solvable`, `Strips11.Increment.minReloc_le_of_RelocMarg`, `Strips11.Increment.minReloc_spec`, `Strips11.Increment.IsPoly.mul_id`
* `Strips11.Increment.RelocMarg_of_polyReloc` <- `Strips11.Increment.minReloc_le`
* `Strips11.Increment.polyReloc_iff_exists_RelocMarg` <- `Strips11.Increment.RelocMarg_of_polyReloc`, `Strips11.Increment.polyReloc_of_RelocMarg`

**`Negative.lean`**

* `Strips11.tokenCount_le_of_tgRun` <- `Strips11.tokenCount_tgStep_le`
* `Strips11.tokenCount_le_goal_card` <- `Strips11.tokenCount_eq_goal_card_of_isGoal`, `Strips11.tokenCount_le_of_tgRun`
* `Strips11.occupied_set_nonincreasing` <- `Strips11.vacate_step`
* `Strips11.valid_append_singleton'` <- (nothing of this development)
* `Strips11.minLen_le_succ_of_usable_producer` <- `Strips11.run_append_singleton'`, `Strips11.sat_set_of_ne`, `Strips11.valid_append_singleton'`, `Strips11.valid_restrictTask_iff`, `Strips11.State.sat_set`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.Witness.reach_spec` <- `Strips11.run_append_singleton'`, `Strips11.valid_append_singleton'`, `Strips11.Witness.exists_append_singleton_of_length_eq`, `Strips11.Witness.mem_succs`
* `Strips11.Witness.solvesWithin_spec` <- `Strips11.Witness.goalBool_spec`, `Strips11.Witness.reach_spec`
* `Strips11.not_GR_one` <- `Strips11.grTask_solvable`, `Strips11.minLen_grTask`, `Strips11.minLen_grTask_del0`, `Strips11.minLen_grTask_del1`
* `Strips11.not_GR_two` <- `Strips11.eng6Task_solvable`, `Strips11.minLen_eng6Task`, `Strips11.minLen_eng6Task_del0`, `Strips11.minLen_eng6Task_del2`, `Strips11.minLen_eng6Task_del5`
* `Strips11.exists_increment_le_one_of_total` <- `Strips11.bool_eq_of_ne_of_ne`, `Strips11.lit_eq_of_var_eq_of_val_eq`, `Strips11.run_append_singleton'`, `Strips11.sat_set_of_ne`, `Strips11.valid_append_singleton'`, `Strips11.valid_restrictTask_iff`, `Strips11.State.set_same`, `Strips11.Task.goal_consistent`, `Strips11.Witness.exists_append_singleton_of_length_eq`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.exists_splits_eq_goal_card_sub` <- `Strips11.tokenCount_eq_goal_card_of_isGoal`, `Strips11.SplitsTo.exists`, `Strips11.SplitsTo.tokenCount_eq_add`
* `Strips11.Witness.tokenCount_eq_add_splitCount` <- `Strips11.SplitsTo.tokenCount_eq_add`, `Strips11.Witness.splitCount_spec`
* `Strips11.Witness.splitCount_eq_goal_card_sub` <- `Strips11.tokenCount_eq_goal_card_of_isGoal`, `Strips11.Witness.tokenCount_eq_add_splitCount`
* `Strips11.not_GRne_one` <- `Strips11.grTask_solvable`, `Strips11.minLen_grTask`, `Strips11.minLen_grTask_del0`, `Strips11.minLen_grTask_del1`
* `Strips11.not_GRne_two` <- `Strips11.eng6Task_solvable`, `Strips11.minLen_eng6Task`, `Strips11.minLen_eng6Task_del0`, `Strips11.minLen_eng6Task_del2`, `Strips11.minLen_eng6Task_del5`

**`NetConfFree.lean`**

* `Strips11.Net.minLen_le_of_confFree` <- `Strips11.Bounds.plan_length_eq_sum_writes`, `Strips11.Net.writes_var_le_one`, `Strips11.Witness.minLen_spec`

**`NoFlip.lean`**

* `Strips11.Witness.extAction_not_self` <- `Strips11.Witness.extAction_eff_copy`, `Strips11.Witness.extAction_eff_flip`, `Strips11.Witness.extAction_eff_triv`, `Strips11.Witness.extAction_pre_copy`, `Strips11.Witness.extAction_pre_flip`, `Strips11.Witness.extAction_pre_triv`
* `Strips11.Witness.extState_set` <- `Strips11.Witness.extState_ext`, `Strips11.Witness.extState_orig`
* `Strips11.Witness.step_ext_of_sat` <- `Strips11.State.set_eq_self`, `Strips11.Witness.extAction_eff_copy`, `Strips11.Witness.extAction_eff_flip`, `Strips11.Witness.extAction_eff_triv`, `Strips11.Witness.extState_ext`, `Strips11.Witness.extState_set`
* `Strips11.Witness.step_ext_noop` <- `Strips11.State.set_eq_self`, `Strips11.Witness.extState_orig`
* `Strips11.Witness.ext_sat_pre_triv` <- `Strips11.Witness.extAction_pre_triv`, `Strips11.Witness.extState_orig`
* `Strips11.Witness.minLen_ext` <- `Strips11.Witness.exists_plan_of_ext_valid`, `Strips11.Witness.extState_orig`, `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.solvable_iff_ext`, `Strips11.Witness.solves_ext`, `Strips11.Witness.valid_mem_acts`
* `Strips11.Witness.relocCount_eq_length_of_noFlip` <- `Strips11.isRelocB_eq`
* `Strips11.Witness.minLen_le_of_noFlipReloc` <- `Strips11.Witness.extTask_noFlip`, `Strips11.Witness.minLen_ext`, `Strips11.Witness.minLen_le`, `Strips11.Witness.relocCount_eq_length_of_noFlip`, `Strips11.Witness.solvable_iff_ext`, `Strips11.Witness.valid_mem_acts`
* `Strips11.Witness.polyPlans_of_noFlip` <- `Strips11.Witness.minLen_le_of_noFlip`, `Strips11.Witness.minLen_spec`

**`NoFreeLap.lean`**

* `Strips11.M5NoFreeLap.minLen2` <- `Strips11.Bellman.minLen_eq_of_bd`, `Strips11.M5NoFreeLap.bd_one`, `Strips11.M5NoFreeLap.bd_three`, `Strips11.M5NoFreeLap.bd_two`, `Strips11.M5NoFreeLap.bd_zero`, `Strips11.M5NoFreeLap.solvable2`
* `Strips11.M5NoFreeLap.lev2_zero_ge` <- `Strips11.Justify.exists_rIter_none`, `Strips11.Justify.rIter_one`, `Strips11.Justify.rIter_zero`, `Strips11.M5NoFreeLap.justR2_zero`, `Strips11.M5NoFreeLap.rIter2_two_ne`
* `Strips11.M5NoFreeLap.depth2_ge` <- `Strips11.Justify.lev_le_depth`, `Strips11.M5NoFreeLap.lev2_zero_ge`
* `Strips11.M5NoFreeLap.lev2_one` <- `Strips11.Justify.exists_rIter_none`, `Strips11.Justify.lev_le_length`, `Strips11.Justify.rIter_one`, `Strips11.Justify.rIter_zero`, `Strips11.M5NoFreeLap.i1_val`, `Strips11.M5NoFreeLap.justR2_one_ne`, `Strips11.M5NoFreeLap.pi2_len`
* `Strips11.M5NoFreeLap.depth2` <- `Strips11.Justify.depth_le_length`, `Strips11.M5NoFreeLap.depth2_ge`
* `Strips11.M5NoFreeLap.laps2_zero_ge` <- `Strips11.Justify.dedup_chainVars_le`, `Strips11.Justify.lev_eq_distinct_add_laps`, `Strips11.M5NoFreeLap.lev2_zero_ge`
* `Strips11.M5NoFreeLap.no_free_lap_inequality_false` <- `Strips11.M5NoFreeLap.hjust2`, `Strips11.M5NoFreeLap.laps2_zero_ge`, `Strips11.M5NoFreeLap.len2`, `Strips11.M5NoFreeLap.lev2_zero_ge`, `Strips11.M5NoFreeLap.noop2`, `Strips11.M5NoFreeLap.solves2`
* `Strips11.M5NoFreeLap.two_mul_depth_inequality_false` <- `Strips11.M5NoFreeLap.depth2_ge`, `Strips11.M5NoFreeLap.hjust2`, `Strips11.M5NoFreeLap.len2`, `Strips11.M5NoFreeLap.noop2`, `Strips11.M5NoFreeLap.solves2`

**`Normalize.lean`**

* `Strips11.Witness.exists_allFalse_minLen_eq` <- `Strips11.Witness.compTask_minLen`, `Strips11.Witness.compTask_self_init`
* `Strips11.Witness.polyPlans_of_zeroTotalBound` <- `Strips11.Witness.compTask_goal_card`, `Strips11.Witness.compTask_minLen`, `Strips11.Witness.compTask_self_init`, `Strips11.Witness.compTask_solvable`, `Strips11.Witness.polyPlans_of_totalGoalBound`
* `Strips11.Witness.polyPlans_iff_zeroTotalBound` <- `Strips11.Witness.polyPlans_of_zeroTotalBound`, `Strips11.Witness.zeroTotalBound_of_polyPlans`
* `Strips11.Witness.polyPlans_of_reachBound` <- `Strips11.Witness.card_fullGoal`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.polyPlans_of_zeroTotalBound`, `Strips11.Witness.valid_congr_acts`, `Strips11.Witness.Sens.mem_fullGoal`
* `Strips11.Witness.reachBound_of_polyPlans` <- `Strips11.Witness.Sens.mem_fullGoal`
* `Strips11.Witness.polyPlans_iff_reachBound` <- `Strips11.Witness.polyPlans_of_reachBound`, `Strips11.Witness.reachBound_of_polyPlans`

**`Occ.lean`**

* `Strips11.Witness.sum_occ_eq_length` <- `Strips11.Witness.occ_cons`
* `Strips11.Witness.length_le_card_mul_occMax` <- `Strips11.Witness.occ_le_occMax`, `Strips11.Witness.sum_occ_eq_length`
* `Strips11.Witness.length_le_four_mul` <- `Strips11.Witness.card_action`, `Strips11.Witness.length_le_card_mul_occMax`
* `Strips11.Witness.polyPlans_of_polyOcc` <- `Strips11.Witness.isPoly_quad_mul`, `Strips11.Witness.length_le_four_mul`
* `Strips11.Witness.polyPlans_iff_polyOcc` <- `Strips11.Witness.polyOcc_of_polyPlans`, `Strips11.Witness.polyPlans_of_polyOcc`
* `Strips11.Witness.polyPlans_of_occBound` <- `Strips11.Witness.isPoly_quad_cubic`, `Strips11.Witness.length_le_four_mul`
* `Strips11.Witness.polyPlans_of_repeatCeiling` <- `Strips11.Witness.isPoly_quad_lin`, `Strips11.Witness.length_le_four_mul`
* `Strips11.Witness.occ_le_one_add_litCount` <- `Strips11.Lit.twin_ne`, `Strips11.State.sat_set`, `Strips11.State.set_other`, `Strips11.State.set_same`, `Strips11.Witness.litCount_append`, `Strips11.Witness.litCount_single`, `Strips11.Witness.occ_append`, `Strips11.Witness.occ_single`, `Strips11.Witness.run_append`, `Strips11.Witness.run_single`, `Strips11.Witness.stepwise_get`
* `Strips11.Witness.valid_get` <- (nothing of this development)
* `Strips11.Witness.stepwise_of_minLen` <- `Strips11.Witness.effective_of_minLen`, `Strips11.Witness.stepwise_of_valid`
* `Strips11.Witness.occ_le_one_add_litCount_of_minLen` <- `Strips11.Witness.occ_le_one_add_litCount`, `Strips11.Witness.stepwise_of_minLen`

**`Path6.lean`**

* `Strips11.Path6.T_minLen` <- `Strips11.Path6.T_minLen_ge`, `Strips11.Path6.T_minLen_le`
* `Strips11.Path6.not_holeBound_one` <- `Strips11.Path6.T_goal_card`, `Strips11.Path6.T_minLen`, `Strips11.Path6.T_solvable`
* `Strips11.Path6.holeBound_const_ge_two` <- `Strips11.Path6.T_goal_card`, `Strips11.Path6.T_minLen`, `Strips11.Path6.T_solvable`
* `Strips11.Path6.T_minReloc` <- `Strips11.Path6.rhoR_goal`, `Strips11.Path6.rhoR_init`, `Strips11.Path6.rhoR_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.Path6.not_hasReloc_33` <- `Strips11.Path6.T_minReloc`

**`Path7.lean`**

* `Strips11.Path7.T_minLen` <- `Strips11.Path7.T_minLen_ge`, `Strips11.Path7.T_minLen_le`

**`Path8.lean`**

* `Strips11.Path8.T_minLen` <- `Strips11.Path8.T_minLen_ge`, `Strips11.Path8.T_minLen_le`

**`Peel.lean`**

* `Strips11.Reverse.tgStep_iff_revStep` <- `Strips11.Cfg.clear_apply_of_ne`, `Strips11.Cfg.clear_apply_same`, `Strips11.Cfg.holds_set`, `Strips11.Cfg.set_apply_of_ne`, `Strips11.Cfg.set_apply_same`, `Strips11.Reverse.hop_back`, `Strips11.Reverse.hop_fwd`, `Strips11.Reverse.Cfg.clear_eq_self`, `Strips11.Reverse.Cfg.clear_set_same`, `Strips11.Reverse.Cfg.clear_set_self`
* `Strips11.Reverse.revRun_reverse` <- `Strips11.Reverse.revRun_append`, `Strips11.Reverse.tgStep_iff_revStep`
* `Strips11.Reverse.tgRun_reverse` <- `Strips11.Reverse.tgRun_snoc`, `Strips11.Reverse.tgStep_iff_revStep`
* `Strips11.Reverse.exists_plan_le_iff_exists_peel_le` <- `Strips11.exists_plan_le_iff_exists_run_le`, `Strips11.Reverse.revRun_reverse`, `Strips11.Reverse.tgRun_reverse`
* `Strips11.Reverse.exists_plan_le_iff_exists_peel_from_goal` <- `Strips11.isGoal_goalCfg`, `Strips11.Reverse.eq_of_isGoal`, `Strips11.Reverse.exists_plan_le_iff_exists_peel_le`, `Strips11.Reverse.goal_consistent_of_lit`, `Strips11.Reverse.tokens_card_goalCfg`, `Strips11.Reverse.tokens_card_revRun_le`
* `Strips11.Reverse.inNP_of_peelBound` <- `Strips11.Reverse.polyPlans_of_peelBound`, `Strips11.Witness.inNP_of_polyPlans`
* `Strips11.Reverse.revStep_total` <- (nothing of this development)
* `Strips11.Reverse.Peel.card_add_delCount` <- (nothing of this development)
* `Strips11.Reverse.peel_length_eq` <- `Strips11.Reverse.tokens_card_goalCfg`, `Strips11.Reverse.Peel.card_add_delCount`, `Strips11.Reverse.Peel.length_eq`
* `Strips11.Reverse.plan_bound_of_peelRelocBound` <- `Strips11.Reverse.exists_plan_le_of_peel`, `Strips11.Reverse.lit_consistent_of_state`
* `Strips11.Reverse.polyPlans_of_peelRelocBound` <- `Strips11.Reverse.plan_bound_of_peelRelocBound`
* `Strips11.Reverse.inNP_of_peelRelocBound` <- `Strips11.Reverse.polyPlans_of_peelRelocBound`, `Strips11.Witness.inNP_of_polyPlans`
* `Strips11.Reverse.exists_peel_of_plan` <- `Strips11.Reverse.exists_peel_step`, `Strips11.Reverse.run_append`, `Strips11.Reverse.valid_append`, `Strips11.Reverse.Peel.append`
* `Strips11.Reverse.polyPlans_iff_peelRelocPoly` <- `Strips11.Reverse.peelRelocPoly_of_polyPlans`, `Strips11.Reverse.polyPlans_of_peelRelocPoly`
* `Strips11.Reverse.inNP_of_peelRelocPoly` <- `Strips11.Reverse.polyPlans_of_peelRelocPoly`, `Strips11.Witness.inNP_of_polyPlans`

**`Phi.lean`**

* `Strips11.Witness.phi_identity` <- `Strips11.Witness.phiCounts_balance`, `Strips11.Witness.phiCounts_sum`, `Strips11.Witness.phi_eq_zero_of_sat`
* `Strips11.Witness.exists_solve_of_repair` <- `Strips11.Witness.phi_eq_zero_iff`, `Strips11.Witness.reach_after`, `Strips11.Witness.run_append`, `Strips11.Witness.valid_append`
* `Strips11.Witness.minLen_le_of_repair` <- `Strips11.Witness.exists_solve_of_repair`, `Strips11.Witness.minLen_le`, `Strips11.Witness.reach_init`
* `Strips11.Witness.minLen_le_repair_card` <- `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_le_of_repair`, `Strips11.Witness.phi_le_goal_card`
* `Strips11.Witness.phi_le_minLen` <- `Strips11.Witness.minLen_spec`, `Strips11.Witness.phi_le_length`
* `Strips11.Witness.polyPlans_of_repairBound` <- `Strips11.Witness.cons_of_solvable`, `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_le_of_repair`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.phi_le_goal_card`
* `Strips11.Witness.inNP_of_repairBound` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_repairBound`
* `Strips11.PhiExample.T3_minLen` <- `Strips11.PhiExample.T3_length_ge_two`, `Strips11.PhiExample.T3_solves`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`

**`Pn6.lean`**

* `Strips11.Pn6.TT_reloc_lower` <- `Strips11.Pn6.rhoT_goal`, `Strips11.Pn6.rhoT_init`, `Strips11.Pn6.rhoT_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.Pn6.TT_reloc_exact` <- `Strips11.Pn6.TT_reloc_lower`, `Strips11.Pn6.planT_len`, `Strips11.Pn6.planT_solves`
* `Strips11.Pn6.TT_ratio` <- `Strips11.Pn6.TT_reloc_lower`
* `Strips11.Pn6.rhoH_init` <- (nothing of this development)
* `Strips11.Pn6.TH_reloc_lower` <- `Strips11.Pn6.rhoH_goal`, `Strips11.Pn6.rhoH_init`, `Strips11.Pn6.rhoH_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.Pn6.TH_ratio` <- `Strips11.Pn6.TH_reloc_lower`

**`Pn7.lean`**

* `Strips11.Pn7.P7_minLen` <- `Strips11.Pn7.P7_minLen_ge`, `Strips11.Pn7.P7_minLen_le`

**`Pump.lean`**

* `Strips11.M11Pump.repCount_add_card` <- `Strips11.M11Pump.card_stepPairsAux_cons`
* `Strips11.M11Pump.excess_le_repCount` <- `Strips11.M11Pump.repCount_add_card`, `Strips11.M11Pump.stepPairsAux_subset_pairsAll`
* `Strips11.M11Pump.repCount_le_excess_add_card` <- `Strips11.M11Pump.card_pairsAll_le`, `Strips11.M11Pump.repCount_add_card`
* `Strips11.M11Pump.polyExc_of_repeatBound` <- `Strips11.M11Pump.excess_le_repCount`
* `Strips11.M11Pump.repeatBound_of_polyExc` <- `Strips11.M11Pump.repCount_le_excess_add_card`
* `Strips11.M11Pump.exists_polyExc_iff_exists_repeatBound` <- `Strips11.M11Pump.polyExc_of_repeatBound`, `Strips11.M11Pump.repeatBound_of_polyExc`
* `Strips11.M11Pump.runOk_relabel` <- `Strips11.M11Pump.nxt_val_congr_of_stepOk`, `Strips11.M11Pump.stepOk_congr`
* `Strips11.M11Pump.pump_splice` <- `Strips11.M11Pump.lfinal_append`, `Strips11.M11Pump.lfinal_val_congr`, `Strips11.M11Pump.runOk_append`, `Strips11.M11Pump.runOk_append'`, `Strips11.M11Pump.runOk_relabel`
* `Strips11.M11Pump.pairsAll_eq_union` <- `Strips11.M11Pump.pairsAll_subset_pairs_union`, `Strips11.M11Pump.pairs_subset_pairsAll`, `Strips11.M11Pump.stepPairsAux_subset_pairsAll`
* `Strips11.M11Pump.excess_eq_repCount_sub` <- `Strips11.M11Pump.pairsAll_eq_union`, `Strips11.M11Pump.repCount_add_card`
* `Strips11.M11Pump.exists_noRepeat` <- `Strips11.M11Pump.pump_splice`

**`QuadFamily.lean`**

* `Strips11.Quad.quadT_four_solvable` <- (nothing of this development)
* `Strips11.Quad.quad_no_linear_bound` <- `Strips11.Quad.quad_plan_length_ge`
* `Strips11.Quad.quadPlan_solves` <- `Strips11.Quad.planDown_spec`, `Strips11.Quad.run_append'`, `Strips11.Quad.valid_append'`, `Strips11.Quad.wave_spec`
* `Strips11.Quad.quad_solvable` <- `Strips11.Quad.quadPlan_solves`
* `Strips11.Quad.copies_length` <- (nothing of this development)
* `Strips11.Quad.quad_minLen_upper` <- `Strips11.Quad.quadPlan_length`, `Strips11.Quad.quadPlan_solves`, `Strips11.Witness.minLen_le`
* `Strips11.Quad.quad_minLen_theta` <- `Strips11.Quad.quad_minLen_ge`, `Strips11.Quad.quad_minLen_upper`, `Strips11.Quad.quad_solvable`
* `Strips11.Quad.quad_minLen_lower_bound` <- `Strips11.Quad.quad_minLen_ge`, `Strips11.Quad.quad_solvable`

**`QuadWrites2.lean`**

* `Strips11.M5Quad.writes_lower_aux` <- (nothing of this development)
* `Strips11.M5Quad.T_writes_four_ge` <- `Strips11.M5Quad.rhoW_init`, `Strips11.M5Quad.writes_lower_aux`
* `Strips11.M5Quad.not_quadWrites_two` <- `Strips11.M5Quad.T_writes_four_ge`, `Strips11.Record52.T_solvable`
* `Strips11.M5Quad.T_minmax_writes` <- `Strips11.M5Quad.T_forced_nineteen`, `Strips11.M5Quad.plan_writes_le_nineteen`, `Strips11.Record52.plan_solves`
* `Strips11.M5Quad.quadWrites_const_ge_three` <- `Strips11.M5Quad.T_writes_four_ge`, `Strips11.Record52.T_solvable`
* `Strips11.M5Quad.totalGoal_refutes_quadWrites_two` <- `Strips11.M5Quad.Ttot_goal_card`, `Strips11.M5Quad.Ttot_solvable`, `Strips11.M5Quad.Ttot_writes_four_ge`

**`Record52.lean`**

* `Strips11.Record52.T_minLen` <- `Strips11.Record52.T_minLen_ge`, `Strips11.Record52.T_minLen_le`
* `Strips11.Record52.exists_minLen_52` <- `Strips11.Record52.T_goal_card`, `Strips11.Record52.T_minLen`, `Strips11.Record52.T_solvable`
* `Strips11.Record52.holeBound_const_ge_52` <- `Strips11.Record52.T_goal_card`, `Strips11.Record52.T_minLen`, `Strips11.Record52.T_solvable`

**`Refute.lean`**

* `Strips11.Refute.minLen_T` <- `Strips11.Refute.minLen_ge_twelve`, `Strips11.Refute.minLen_le_twelve`
* `Strips11.Refute.no_cheap_literal` <- `Strips11.Refute.goal_mem_cases`, `Strips11.Refute.minLen_T`, `Strips11.Refute.minLen_restrict_one`, `Strips11.Refute.minLen_restrict_three`, `Strips11.Refute.minLen_restrict_zero`
* `Strips11.Refute.not_GR_one` <- `Strips11.Refute.T_solvable`, `Strips11.Refute.no_cheap_literal`
* `Strips11.Refute.not_GRne` <- `Strips11.Refute.T_solvable`, `Strips11.Refute.goal_nonempty`, `Strips11.Refute.no_cheap_literal`
* `Strips11.Refute.not_GRU` <- `Strips11.Refute.T_solvable`, `Strips11.Refute.no_cheap_literal`

**`RefuteGoal.lean`**

* `Strips11.RefuteGoal.T6_reloc_lower` <- `Strips11.RefuteGoal.rho_goal`, `Strips11.RefuteGoal.rho_init`, `Strips11.RefuteGoal.rho_step`, `Strips11.RelocPot.reloc_lower_bound`
* `Strips11.RefuteGoal.not_reloc_le_n_mul_goalCard` <- `Strips11.RefuteGoal.T6_reloc_lower`, `Strips11.RefuteGoal.T6_solvable`, `Strips11.RefuteGoal.goal6_card`

**`RefuteHole.lean`**

* `Strips11.Witness.not_relocHoleSq` <- `Strips11.Path6.T_goal_card`, `Strips11.Path6.T_minReloc`, `Strips11.Path6.T_solvable`
* `Strips11.Witness.not_totalGoalBound_sq` <- `Strips11.Path6.not_holeBound_one`, `Strips11.Witness.holeBound_one_of_totalGoalBound_sq`
* `Strips11.Witness.polyPlans_of_holeBoundExists` <- `Strips11.Witness.polyPlans_of_holeBound`
* `Strips11.Witness.inNP_of_holeBoundExists` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_holeBoundExists`

**`RegUnique.lean`**

* `Strips11.M15.run_unique` <- `Strips11.A3Count.step_determined`, `Strips11.M15.lfinal_append`, `Strips11.M15.runOk_append`, `Strips11.M15.runOk_singleton`
* `Strips11.M15.no_decomposition_space` <- `Strips11.M15.run_unique`

**`Relax.lean`**

* `Strips11.M4Relax.solves_of_tgRun_holds` <- `Strips11.Cfg.agrees_clear_set`, `Strips11.Cfg.agrees_set`
* `Strips11.M4Relax.polyPlans_of_polyExcSup` <- `Strips11.M4Laps.pairsAll_card_le`, `Strips11.M4Laps.runOk_toRun`, `Strips11.M4Relax.solves_of_tgRun_holds`
* `Strips11.M4Relax.excessPoly_of_polyPlans` <- `Strips11.exists_tgRun_of_solves`, `Strips11.isGoal_goalCfg`, `Strips11.M4Laps.exists_labelled_run`, `Strips11.M4Laps.ofCfg_val`, `Strips11.Task.goal_consistent`
* `Strips11.M4Relax.polyPlans_iff_excessPoly` <- `Strips11.A3Count.polyPlans_of_excess_poly`, `Strips11.M4Relax.excessPoly_of_polyPlans`
* `Strips11.M4Relax.polyPlans_iff_excessPolySup` <- `Strips11.M4Relax.excessPolySup_of_excessPoly`, `Strips11.M4Relax.excessPoly_of_polyPlans`, `Strips11.M4Relax.polyPlans_of_excessPolySup`
* `Strips11.M4Relax.inNP_of_polyExcSup` <- `Strips11.M4Relax.polyPlans_of_polyExcSup`, `Strips11.Witness.inNP_of_polyPlans`
* `Strips11.M4Relax.isGoal_of_holds_of_total` <- (nothing of this development)
* `Strips11.M4Relax.polyExc_of_polyExcSup_total` <- `Strips11.M4Relax.isGoal_of_holds_of_total`
* `Strips11.M4Relax.polyExc_iff_polyExcSup_total` <- `Strips11.M4Relax.polyExc_of_polyExcSup_total`

**`Reloc.lean`**

* `Strips11.no_irrelevant_block` <- `Strips11.agreeOff_self_step`, `Strips11.agreeOff_symm`, `Strips11.prefix_run`, `Strips11.relocCount_erase_two`, `Strips11.run_agreeOff`, `Strips11.run_append`, `Strips11.run_append_assoc`, `Strips11.run_apply_of_no_write`, `Strips11.valid_append`, `Strips11.valid_congr`, `Strips11.valid_cons`, `Strips11.Bool.eq_of_ne_of_ne`, `Strips11.State.set_other`, `Strips11.State.set_same`
* `Strips11.filter_writes_le` <- (nothing of this development)
* `Strips11.exists_vRel_between` <- `Strips11.no_irrelevant_block`, `Strips11.vRelB_eq`

**`RelocCollapse.lean`**

* `Strips11.M1Reloc.filter_valid_run` <- `Strips11.M1Reloc.step_eq_self_of_pre_eq_eff`
* `Strips11.M1Reloc.minLen_le_relocCount` <- `Strips11.M1Reloc.solves_filter`, `Strips11.M1Reloc.valid_mem_acts`, `Strips11.Witness.minLen_le`
* `Strips11.M1Reloc.minLen_le_of_hasReloc` <- `Strips11.M1Reloc.minLen_le_relocCount`
* `Strips11.M1Reloc.hasReloc_iff` <- `Strips11.relocCount_le_length`, `Strips11.M1Reloc.minLen_le_relocCount`, `Strips11.Witness.minLen_spec`
* `Strips11.M1Reloc.not_relocGoalSharp` <- `Strips11.M1Reloc.twoGoal8b_minReloc`, `Strips11.TwoGoal8b.T_goal_card`, `Strips11.TwoGoal8b.T_solvable`
* `Strips11.M1Reloc.not_relocGR` <- `Strips11.M1Reloc.hasReloc_restrict_one`, `Strips11.M1Reloc.hasReloc_restrict_two`, `Strips11.M1Reloc.twoGoal8b_not_hasReloc`, `Strips11.TwoGoal8b.T_solvable`

**`RelocCore.lean`**

* `Strips11.RelocCore.hasReloc_succ_of_usable` <- `Strips11.relocCount_append`, `Strips11.run_append_singleton`, `Strips11.valid_append_singleton`, `Strips11.Bounds.valid_restrictTask_iff`, `Strips11.RelocCore.eq_of_mem_goal`, `Strips11.RelocCore.relocCount_singleton_le`, `Strips11.State.set_other`, `Strips11.State.set_same`
* `Strips11.RelocCore.hasReloc_le_of_relocGR` <- `Strips11.Witness.restrict_solves`
* `Strips11.RelocCore.polyReloc_of_relocGR` <- `Strips11.RelocCore.hasReloc_le_of_relocGR`, `Strips11.RelocCore.hasReloc_mono`, `Strips11.Witness.goal_card_le_of_solvable`
* `Strips11.RelocCore.inNP_of_relocGR` <- `Strips11.RelocCore.polyReloc_of_relocGR`, `Strips11.Witness.inNP_of_polyReloc`
* `Strips11.RelocCore.relocGR_of_GRne` <- `Strips11.exists_solve_length_le`, `Strips11.relocCount_le_length`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.RelocCore.inNP_of_GRne` <- `Strips11.RelocCore.inNP_of_relocGR`, `Strips11.RelocCore.relocGR_of_GRne`
* `Strips11.RelocCore.relocStep_of_totalGoal` <- `Strips11.relocCount_append`, `Strips11.run_append`, `Strips11.run_append_singleton`, `Strips11.valid_append`, `Strips11.valid_append_singleton`, `Strips11.Bounds.valid_restrictTask_iff`, `Strips11.RelocCore.relocCount_singleton_le`, `Strips11.State.set_other`, `Strips11.State.set_same`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.Sens.mem_fullGoal`, `Strips11.Witness.Sens.sat_fullGoal`, `Strips11.Witness.Sens.state_eq_or_flip`
* `Strips11.RelocCore.inNP_of_relocConj` <- `Strips11.RelocCore.polyReloc_of_relocQuadConj`, `Strips11.RelocCore.relocQuadConj_of_relocConj`, `Strips11.Witness.inNP_of_polyReloc`
* `Strips11.RelocCore.hasReloc_of_goalCard_le_pred` <- `Strips11.LastStep.exists_sibling_of_card`, `Strips11.LastStep.valid_of_acts_eq`
* `Strips11.RelocCore.relocQuadConj_of_oneHole` <- `Strips11.RelocCore.hasReloc_mono`, `Strips11.RelocCore.hasReloc_of_goalCard_le_pred`, `Strips11.RelocCore.relocStep_of_totalGoal`, `Strips11.Witness.card_padTask`, `Strips11.Witness.goal_card_le_of_solvable`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_goal`, `Strips11.Witness.restrict_solves`, `Strips11.Witness.Sens.mem_fullGoal`
* `Strips11.RelocCore.polyReloc_of_oneHole` <- `Strips11.RelocCore.polyReloc_of_relocQuadConj`, `Strips11.RelocCore.relocQuadConj_of_oneHole`
* `Strips11.RelocCore.relocPartialConj_iff_oneHole` <- `Strips11.RelocCore.hasReloc_of_goalCard_le_pred`
* `Strips11.RelocCore.holeBound_two_of_oneHole` <- `Strips11.exists_solve_length_le`, `Strips11.LastStep.holeBound_of_goalCard_pred`, `Strips11.Witness.minLen_le`
* `Strips11.RelocCore.hasReloc_flipAt_init` <- `Strips11.LastStep.valid_of_acts_eq`, `Strips11.RelocCore.agreeOff_flipAt`, `Strips11.RelocCore.agreeOff_run_all`, `Strips11.RelocCore.valid_congr_all`, `Strips11.Witness.valid_imp_mem_acts`
* `Strips11.RelocCore.hasReloc_succ_of_untrapped` <- `Strips11.RelocCore.hasReloc_succ_of_flip`, `Strips11.RelocCore.hasReloc_succ_of_stable`, `Strips11.RelocCore.hasReloc_succ_of_usable`
* `Strips11.RelocCore.relocGR_of_trapped_partial` <- `Strips11.RelocCore.cons_of_solvable`, `Strips11.RelocCore.hasReloc_mono`, `Strips11.RelocCore.hasReloc_succ_of_untrapped`, `Strips11.RelocCore.relocStep_of_totalGoal`, `Strips11.Witness.card_padTask`, `Strips11.Witness.goal_card_le_of_solvable`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_goal`, `Strips11.Witness.Sens.mem_fullGoal`
* `Strips11.RelocCore.relocGR_one_of_no_allTrapped` <- `Strips11.RelocCore.relocGR_of_trapped_partial`

**`RelocCycle.lean`**

* `Strips11.RelocCycle.hasRelCycle_of_rank` <- `Strips11.RelocCycle.rank_anti`, `Strips11.RelocCycle.relEdge_lt`
* `Strips11.RelocCycle.rankOf_lt` <- `Strips11.RelocCycle.reach_ssubset`
* `Strips11.RelocCycle.exists_rank_of_no_relCycle` <- `Strips11.RelocCycle.rankOf_lt`, `Strips11.RelocCycle.rankOf_lt_bound`
* `Strips11.RelocCycle.exists_rank_iff_no_relCycle` <- `Strips11.RelocCycle.exists_rank_of_no_relCycle`, `Strips11.RelocCycle.hasRelCycle_of_rank`
* `Strips11.RelocCycle.exists_plan_length_le_of_no_relCycle` <- `Strips11.RelocCycle.exists_rank_of_no_relCycle`, `Strips11.Witness.exists_plan_length_le_of_copyRank`
* `Strips11.RelocCycle.relCycle_of_long` <- `Strips11.RelocCycle.exists_plan_length_le_of_no_relCycle`

**`RelocNP.lean`**

* `Strips11.Witness.polyPlans_iff_polyReloc` <- `Strips11.Witness.polyPlans_of_polyReloc`, `Strips11.Witness.polyReloc_of_polyPlans`
* `Strips11.Witness.minLen_le_card_of_selfFlip` <- `Strips11.exists_solve_length_le`, `Strips11.isRelocB_eq`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.valid_imp_mem_acts`

**`RelocPot.lean`**

* `Strips11.RelocPot.reloc_lower_bound_aux` <- (nothing of this development)

**`RelocSum.lean`**

* `Strips11.sum_countP_writesB` <- `Strips11.writesB_eq`
* `Strips11.sum_countP_relocReadB` <- `Strips11.isRelocB_eq`, `Strips11.relocReadB_eq`
* `Strips11.length_le_relocCount_add` <- `Strips11.sum_countP_relocReadB`, `Strips11.sum_countP_writesB`, `Strips11.writes_le_reloc_read`

**`RepairGood.lean`**

* `Strips11.Witness.exists_solve_of_repairGood` <- `Strips11.Witness.phi_eq_zero_iff`, `Strips11.Witness.run_append`, `Strips11.Witness.valid_append`
* `Strips11.Witness.minLen_le_of_repairGood` <- `Strips11.Witness.exists_solve_of_repairGood`, `Strips11.Witness.good_init`, `Strips11.Witness.minLen_le`
* `Strips11.Witness.polyPlans_of_repairGood` <- `Strips11.Witness.cons_of_solvable`, `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_le_of_repairGood`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.phi_le_goal_card`
* `Strips11.Witness.inNP_of_repairGood` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_repairGood`

**`Residual.lean`**

* `Strips11.Witness.minLen_le_of_GR` <- `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Witness.polyPlans_of_GR` <- `Strips11.Witness.goal_card_le_of_consistent`, `Strips11.Witness.minLen_le_of_GR`, `Strips11.Witness.minLen_spec`
* `Strips11.Witness.inNP_of_GR` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_GR`

**`RingT.lean`**

* `Strips11.M7.step_dj` <- `Strips11.M7.dj_le_one`, `Strips11.M7.dj_of_eq`, `Strips11.M7.dj_of_ne`, `Strips11.M7.eff_ne_val`, `Strips11.M7.step_eff`, `Strips11.M7.step_other`
* `Strips11.M7.cascade_aux` <- (nothing of this development)
* `Strips11.M7.cascade` <- `Strips11.Bounds.shortest_plan_no_noop`, `Strips11.M7.cascade_aux`, `Strips11.M7.dj_of_eq`, `Strips11.M7.dj_of_ne`
* `Strips11.M7Ring.copy_of_mem` <- `Strips11.M7Ring.writeFrom_pos`, `Strips11.M7Ring.writeFrom_zero`
* `Strips11.M7Ring.writeFrom_zero'` <- `Strips11.M7Ring.writeFrom_zero`
* `Strips11.M7Ring.wave_run` <- (nothing of this development)
* `Strips11.M7Ring.fullPlan_run` <- (nothing of this development)
* `Strips11.M7Ring.init_eq_stt_last` <- `Strips11.M7Ring.tgt_last`
* `Strips11.M7Ring.lower_core` <- (nothing of this development)
* `Strips11.M7Ring.ringT_lower` <- `Strips11.M7Ring.lower_core`, `Strips11.M7Ring.ringT_solves`, `Strips11.M7Ring.sum_wc`, `Strips11.M7Ring.two_mul_sum_sub`, `Strips11.Witness.minLen_spec`
* `Strips11.M7Ring.ringT_upper` <- `Strips11.M7Ring.fullPlan_len_two`, `Strips11.M7Ring.ringT_solves`, `Strips11.Witness.minLen_le`
* `Strips11.M7Ring.ringT_minLen` <- `Strips11.M7Ring.ringT_lower`, `Strips11.M7Ring.ringT_upper`

**`Rounds.lean`**

* `Strips11.Rounds.length_le_mul` <- `Strips11.Rounds.length_eq_sum_writesOf`
* `Strips11.Rounds.polyPlans_iff_polyWrites` <- `Strips11.Rounds.polyPlans_of_polyWrites`, `Strips11.Rounds.polyWrites_of_polyPlans`
* `Strips11.Rounds.polyPlans_of_quadWrites` <- `Strips11.Rounds.polyPlans_of_polyWrites`
* `Strips11.Rounds.length_le_acts_card_mul` <- (nothing of this development)

**`Rules.lean`**

* `Strips11.M1Rules.minLen_congr_of_acts` <- `Strips11.M1Rules.solves_mono_acts`, `Strips11.M1Rules.valid_of_mem_acts`, `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`
* `Strips11.M1Rules.minLen_filter_noopActs` <- `Strips11.valid_append`, `Strips11.valid_cons`, `Strips11.DetEffect.noOpFree_of_shortest`, `Strips11.M1Rules.minLen_congr_of_acts`, `Strips11.Witness.valid_imp_mem_acts`
* `Strips11.M1Rules.minLen_filter_deadGuard` <- `Strips11.run_apply_of_no_write`, `Strips11.valid_append`, `Strips11.valid_cons`, `Strips11.M1Rules.minLen_congr_of_acts`, `Strips11.Witness.valid_imp_mem_acts`

**`SCC8.lean`**

* `Strips11.SCC8.scc_closure` <- (nothing of this development)
* `Strips11.SCC8.T_minLen` <- `Strips11.SCC8.T_minLen_ge`, `Strips11.SCC8.T_minLen_le`

**`SegBound.lean`**

* `Strips11.M9Seg.run_take_invariant` <- `Strips11.M9Seg.run_take_succ`
* `Strips11.M9Seg.segment_bound` <- `Strips11.Bounds.exists_shorter_of_run_eq`, `Strips11.M9Seg.mem_wseg`, `Strips11.M9Seg.run_take_invariant`, `Strips11.Witness.minLen_le`
* `Strips11.M9Seg.minLen_exists_two_pow_written` <- `Strips11.M9Seg.segment_bound`, `Strips11.Witness.minLen_spec`
* `Strips11.M9Seg.minLen_le_two_pow_split` <- `Strips11.M9Seg.segment_bound`, `Strips11.Witness.minLen_spec`
* `Strips11.M9Seg.minLen_le_two_pow_pred` <- `Strips11.M9Seg.mem_acts_of_valid`, `Strips11.M9Seg.mem_wseg`, `Strips11.M9Seg.segment_bound`, `Strips11.Witness.minLen_spec`
* `Strips11.M9Seg.minLen_le_two_pow_of_cut` <- `Strips11.M9Seg.segment_bound`

**`SelfReturn.lean`**

* `Strips11.M12Sep.selfs` <- (nothing of this development)

**`Sens.lean`**

* `Strips11.Witness.Sens.minLen_goalSet_le` <- `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.Sens.solves_goalSet_of_subset`
* `Strips11.Witness.Sens.minLen_erase_goal_le` <- `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.Sens.erase_subset_flip`, `Strips11.Witness.Sens.sat_fullGoal`, `Strips11.Witness.Sens.solves_goalSet_of_sat`, `Strips11.Witness.Sens.solves_goalSet_of_subset`, `Strips11.Witness.Sens.state_eq_or_flip`, `Strips11.Witness.Sens.valid_goalSet`
* `Strips11.Witness.Sens.minLen_erase_goal` <- `Strips11.Witness.Sens.erase_subset_flip`, `Strips11.Witness.Sens.minLen_erase_goal_le`, `Strips11.Witness.Sens.minLen_goalSet_le`
* `Strips11.Witness.Sens.increment_eq` <- `Strips11.Witness.Sens.minLen_erase_goal`
* `Strips11.Witness.Sens.exists_erase_minLen_le_succ_of_total` <- `Strips11.State.set_other`, `Strips11.Witness.minLen_eq_zero_of_not_solvable`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.run_append`, `Strips11.Witness.valid_append`, `Strips11.Witness.Sens.mem_fullGoal`, `Strips11.Witness.Sens.sat_fullGoal`, `Strips11.Witness.Sens.solves_goalSet_of_sat`, `Strips11.Witness.Sens.state_eq_or_flip`, `Strips11.Witness.Sens.valid_goalSet`
* `Strips11.Witness.Sens.exists_restrictTask_le_succ_of_total` <- `Strips11.Witness.Sens.exists_erase_minLen_le_succ_of_total`, `Strips11.Witness.Sens.mem_fullGoal_self`

**`SignedDep.lean`**

* `Strips11.M4.exists_wrong_of_negCycle` <- `Strips11.State.set_other`, `Strips11.State.set_same`
* `Strips11.M4.allWrong_of_posCycle` <- `Strips11.State.set_other`, `Strips11.State.set_same`
* `Strips11.M4.T2_unsolvable` <- `Strips11.M4.T2_goal`, `Strips11.M4.T2_init_eq`, `Strips11.M4.T2_negProd`, `Strips11.M4.swap2_ne`, `Strips11.M4.unsolvable_of_negCycle`
* `Strips11.M4.posAcyclic_not_sufficient` <- `Strips11.M4.T2_posDigraph_empty`, `Strips11.M4.T2_unsolvable`
* `Strips11.M4.T2p_unsolvable` <- `Strips11.M4.T2p_goal`, `Strips11.M4.T2p_init_eq`, `Strips11.M4.T2p_posProd`, `Strips11.M4.unsolvable_of_posCycle`

**`SingleGoal.lean`**

* `Strips11.Witness.reachSet_zero_card` <- `Strips11.Witness.reachSet_zero_eq_image`
* `Strips11.Witness.reachSet_stabilises_card` <- `Strips11.Witness.reachSet_card_ge`, `Strips11.Witness.reachSet_card_le`, `Strips11.Witness.reachSet_stable_of_eq`
* `Strips11.Witness.reachSet_le_card` <- `Strips11.Witness.reachSet_mono_le`, `Strips11.Witness.reachSet_stabilises_card`, `Strips11.Witness.reachSet_stable_of_eq`
* `Strips11.Witness.minLen_le_card_of_goal_card_le_one` <- `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.plan_of_reach`, `Strips11.Witness.reachSet_le_card`, `Strips11.Witness.reach_of_plan`
* `Strips11.Witness.chainTask2_minLen` <- `Strips11.Bellman.bd_false_iff`, `Strips11.Witness.chainTask2_solves`, `Strips11.Witness.minLen_le`
* `Strips11.Witness.chainTask3_minLen` <- `Strips11.Bellman.bd_false_iff`, `Strips11.Witness.chainTask3_solves`, `Strips11.Witness.minLen_le`

**`SingleSCC6.lean`**

* `Strips11.SingleSCC6.T_minLen` <- `Strips11.SingleSCC6.T_minLen_ge`, `Strips11.SingleSCC6.T_minLen_le`
* `Strips11.SingleSCC6.not_singleSCC_35` <- `Strips11.SingleSCC6.T_litSC`, `Strips11.SingleSCC6.T_minLen`, `Strips11.SingleSCC6.T_solvable`
* `Strips11.SingleSCC6.single_scc_gap` <- `Strips11.Path6.T_minLen`, `Strips11.SingleSCC6.T_minLen`

**`Sum2.lean`**

* `Strips11.SumTask.minLen_sum` <- `Strips11.SumTask.length_split`, `Strips11.SumTask.minLen_le`, `Strips11.SumTask.minLen_spec`, `Strips11.SumTask.solves_concat`, `Strips11.SumTask.solves_splitL`, `Strips11.SumTask.solves_splitR`, `Strips11.SumTask.valid_mem`

**`TG.lean`**

* `Strips11.tgRun_regressAll` <- `Strips11.agrees_regress`, `Strips11.regressAll_cons_of_holds`, `Strips11.regressAll_cons_of_not_holds`, `Strips11.regressAll_nil`, `Strips11.tgStep_regress`, `Strips11.Cfg.agrees_of_agrees_step`
* `Strips11.exists_tgRun_of_solves` <- `Strips11.goalCfg_agrees`, `Strips11.regressAll_snd_length`, `Strips11.tgRun_regressAll`
* `Strips11.solves_of_tgRun` <- `Strips11.Cfg.agrees_clear_set`, `Strips11.Cfg.agrees_set`
* `Strips11.solvable_iff_tgRun` <- `Strips11.exists_tgRun_of_solves`, `Strips11.isGoal_goalCfg`, `Strips11.solves_of_tgRun`, `Strips11.Task.goal_consistent`
* `Strips11.exists_plan_le_iff_exists_run_le` <- `Strips11.exists_tgRun_of_solves`, `Strips11.isGoal_goalCfg`, `Strips11.solves_of_tgRun`, `Strips11.Task.goal_consistent`

**`TargetForm.lean`**

* `Strips11.Witness.holeBound_iff_canonical` <- `Strips11.LastStep.exists_sibling_of_card`, `Strips11.Witness.holeBound_of_zeroInit`
* `Strips11.Witness.holeBound_one_normalForm` <- `Strips11.Witness.holeBound_iff_canonical`
* `Strips11.Witness.relocGoalBound_of_zeroInit` <- `Strips11.Witness.compTask_compTask`, `Strips11.Witness.compTask_goal_card`, `Strips11.Witness.compTask_self_init`, `Strips11.Witness.compTask_solvable`, `Strips11.Witness.compTask_solves`, `Strips11.Witness.relocCount_map_compAct`
* `Strips11.Witness.holeBound_one_of_totalGoalBound_sq` <- `Strips11.Witness.card_padTask`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.solves_of_padTask`
* `Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one` <- `Strips11.Witness.minLen_le_of_holeBound`
* `Strips11.Witness.constant_sandwich` <- `Strips11.Witness.holeBound_one_of_totalGoalBound_sq`, `Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one`

**`TotalGoal.lean`**

* `Strips11.Witness.exists_totalGoal_minLen_eq` <- `Strips11.Witness.card_padTask`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.solves_of_padTask`
* `Strips11.Witness.polyPlans_of_totalGoalBound` <- `Strips11.Witness.card_padTask`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.solves_of_padTask`
* `Strips11.Witness.polyPlans_of_partialGoalBound` <- `Strips11.Witness.goal_card_le_of_solvable`, `Strips11.Witness.isPoly_succ`, `Strips11.Witness.minLen_le_succ_of_total_goal`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.restrict_solves`
* `Strips11.Witness.totalGoalBound_of_polyPlans` <- `Strips11.Witness.minLen_le`
* `Strips11.Witness.partialGoalBound_of_polyPlans` <- `Strips11.Witness.minLen_le`
* `Strips11.Witness.polyPlans_iff_totalGoalBound` <- `Strips11.Witness.polyPlans_of_totalGoalBound`, `Strips11.Witness.totalGoalBound_of_polyPlans`
* `Strips11.Witness.polyPlans_iff_partialGoalBound` <- `Strips11.Witness.partialGoalBound_of_polyPlans`, `Strips11.Witness.polyPlans_of_partialGoalBound`
* `Strips11.Witness.inNP_of_totalGoalBound` <- `Strips11.Witness.inNP_of_polyPlans`, `Strips11.Witness.polyPlans_of_totalGoalBound`
* `Strips11.Witness.isPoly_add_id` <- (nothing of this development)
* `Strips11.Witness.polyPlans_of_totalGoalPeelRelocPoly` <- `Strips11.Reverse.exists_plan_le_of_peel`, `Strips11.Witness.card_padTask`, `Strips11.Witness.isPoly_add_id`, `Strips11.Witness.minLen_spec`, `Strips11.Witness.padTask_solves_iff`, `Strips11.Witness.solves_of_padTask`
* `Strips11.Witness.totalGoalPeelRelocPoly_of_polyPlans` <- `Strips11.goalCfg_agrees`, `Strips11.Reverse.exists_peel_of_plan`, `Strips11.Witness.minLen_le`, `Strips11.Witness.minLen_spec`, `Strips11.Reverse.Peel.length_eq`
* `Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly` <- `Strips11.Witness.polyPlans_of_totalGoalPeelRelocPoly`, `Strips11.Witness.totalGoalPeelRelocPoly_of_polyPlans`

**`TwoGoal8.lean`**

* `Strips11.TwoGoal8.T_minLen` <- `Strips11.TwoGoal8.T_minLen_ge`, `Strips11.TwoGoal8.T_minLen_le`

**`TwoGoal8b.lean`**

* `Strips11.TwoGoal8b.T_minLen` <- `Strips11.TwoGoal8b.T_minLen_ge`, `Strips11.TwoGoal8b.T_minLen_le`

**`VCRed.lean`**

* `Strips11.VCRed.cover_of_solves` <- `Strips11.VCRed.inv_gen`
* `Strips11.VCRed.lower` <- `Strips11.VCRed.inv_gen`
* `Strips11.VCRed.minLen_three` <- `Strips11.SumTask.minLen_le`, `Strips11.SumTask.minLen_spec`, `Strips11.VCRed.cover3_two`, `Strips11.VCRed.cover_of_solves`, `Strips11.VCRed.lower`, `Strips11.VCRed.plan3_solves`

**`Waste.lean`**

* `Strips11.M3Waste.cnt_fix_le` <- `Strips11.M3Waste.cnt_cons`
* `Strips11.M3Waste.length_le_of_waste` <- `Strips11.Bounds.plan_length_eq_sum_writes`, `Strips11.M3Waste.length_le_two_waste`, `Strips11.M3Waste.valsOf_length`
* `Strips11.M3Waste.polyPlans_iff_polyWaste` <- `Strips11.M3Waste.polyPlans_of_polyWaste`, `Strips11.M3Waste.polyWaste_of_polyPlans`

---

## §7. Complete inventory: every theorem, its file, its statement, its axioms

Starred entries are the headline theorems of §6 (docstring opening with a bold
sentence).  The statement is the source text of the declaration after its name, i.e.
the exact statement as written (the kernel form of the headline theorems is Part 2 of
`Audit.lean`).


### `Strips11/ACRefute.lean` (23 theorems)

* `Strips11.M5Refute.plan4_length`
  * axioms: propext
  * statement:

```
    plan4_length : plan4.length = 2
```
* `Strips11.M5Refute.plan4_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan4_valid : T4.Valid T4.init plan4
```
* `Strips11.M5Refute.plan4_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan4_solves : T4.Solves plan4
```
* `Strips11.M5Refute.minLen_T4_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_T4_le : minLen T4 ≤ 2
```
* `Strips11.M5Refute.not_solves_nil`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_solves_nil : ¬ T4.Solves []
```
* `Strips11.M5Refute.no_one_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_one_step : ∀ a ∈ acts4, T4.init.Sat a.pre → ¬ (∀ l ∈ goal4, (step T4.init a).Sat l)
```
* `Strips11.M5Refute.minLen_T4_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_T4_ge : 2 ≤ minLen T4
```
* *`Strips11.M5Refute.minLen_T4`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_T4 : minLen T4 = 2
```
* `Strips11.M5Refute.e01`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    e01 : edge T4 0 1
```
* `Strips11.M5Refute.e12`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    e12 : edge T4 1 2
```
* `Strips11.M5Refute.e23`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    e23 : edge T4 2 3
```
* `Strips11.M5Refute.e30`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    e30 : edge T4 3 0
```
* *`Strips11.M5Refute.every_var_on_cycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    every_var_on_cycle : ∀ v : Fin 4, ∃ w : Fin 4, edge T4 v w ∧ Relation.ReflTransGen (edge T4) w v
```
* `Strips11.M5Refute.preAt_plan4_one`
  * axioms: propext
  * statement:

```
    preAt_plan4_one : preAt plan4 1 = some 2
```
* `Strips11.M5Refute.wvar_i0`
  * axioms: propext
  * statement:

```
    wvar_i0 : wvar plan4 i0 = 1
```
* `Strips11.M5Refute.justR_i0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_i0 : justR plan4 i0 = none
```
* `Strips11.M5Refute.justR_i1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_i1 : justR plan4 i1 = none
```
* `Strips11.M5Refute.lev_i0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_i0 : lev plan4 i0 = 1
```
* `Strips11.M5Refute.lev_i1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_i1 : lev plan4 i1 = 1
```
* *`Strips11.M5Refute.laps_plan4`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    laps_plan4 : ∀ i : Fin plan4.length, laps plan4 i = 0
```
* *`Strips11.M5Refute.ac_tradeoff_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ac_tradeoff_false : ∃ (T : Task (Fin 4)) (π : List (Action (Fin 4))), T.Solves π ∧ π.length = minLen
    T ∧ (∀ v : Fin 4, ∃ w : Fin 4, edge T v w ∧ Relation.ReflTransGen (edge T) w v) ∧ (∀ i : Fin
    π.length, laps π i = 0) ∧ (0 : ℕ) < minLen T
```
* `Strips11.M5Refute.ac_rhs_is_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ac_rhs_is_zero : (0 : ℕ) * (0 + 1) / 2 + 4 * 0 < minLen T4
```
* *`Strips11.M5Refute.sharp_bound_of_write_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sharp_bound_of_write_bound {nA nC LA LC W L n : ℕ} (hsum : nA + nC = n) (hL : L = LA + LC) (hA : 2 *
    LA ≤ nA * (nA + 1)) (hC : LC ≤ nC * W) (hW : 2 * W ≤ n) : 2 * L ≤ n * (n + 1)
```


### `Strips11/ACSplit.lean` (86 theorems)

* *`Strips11.ACSplit.wcount_compl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    wcount_compl (π : List (Action (Fin n))) (A : Finset (Fin n)) : wcount π A + wcount π (Finset.univ \
    A) = π.length
```
* `Strips11.ACSplit.mem_of_reach_closed`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_of_reach_closed {π : List (Action (Fin n))} {S : Finset (Fin n)} (hS : ∀ a ∈ S, ∀ b, Edge π a b
    → b ∈ S) {a b : Fin n} (h : Reach π a b) (ha : a ∈ S) : b ∈ S
```
* *`Strips11.ACSplit.justR_edge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_edge {π : List (Action (Fin n))} {i j : Fin π.length} (h : justR π i = some j) : Edge π (wvar
    π i) (wvar π j)
```
* `Strips11.ACSplit.rIter_edge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_edge {π : List (Action (Fin n))} (i : Fin π.length) : ∀ (k : ℕ) {a b : Fin π.length}, rIter π
    k i = some a → rIter π (k + 1) i = some b → Edge π (wvar π a) (wvar π b)
```
* `Strips11.ACSplit.rIter_some_of_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_some_of_le {π : List (Action (Fin n))} {i : Fin π.length} : ∀ {k l : ℕ} {b : Fin π.length}, k
    ≤ l → rIter π l i = some b → ∃ a, rIter π k i = some a
```
* *`Strips11.ACSplit.rIter_reach`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_reach {π : List (Action (Fin n))} (i : Fin π.length) : ∀ {k l : ℕ} {a b : Fin π.length}, k ≤ l
    → rIter π k i = some a → rIter π l i = some b → Reach π (wvar π a) (wvar π b)
```
* *`Strips11.ACSplit.cyc_of_rIter_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cyc_of_rIter_eq {π : List (Action (Fin n))} (i : Fin π.length) {k l : ℕ} (hkl : k < l) {a b : Fin
    π.length} (ha : rIter π k i = some a) (hb : rIter π l i = some b) (hv : wvar π a = wvar π b) : Cyc π
    (wvar π a)
```
* `Strips11.ACSplit.chainAt_var_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainAt_var_eq (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) : rIter π k.1 i =
    some (chainAt π i k)
```
* `Strips11.ACSplit.chainVars_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainVars_eq (π : List (Action (Fin n))) (i : Fin π.length) : chainVars π i = List.ofFn (fun k : Fin
    (lev π i) => wvar π (chainAt π i k))
```
* `Strips11.ACSplit.cyc_of_chainAt_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cyc_of_chainAt_eq {π : List (Action (Fin n))} (i : Fin π.length) {k l : Fin (lev π i)} (hkl : k.1 <
    l.1) (hv : wvar π (chainAt π i k) = wvar π (chainAt π i l)) : Cyc π (wvar π (chainAt π i k))
```
* *`Strips11.ACSplit.chainVars_nodup_of_acyc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainVars_nodup_of_acyc (π : List (Action (Fin n))) (i : Fin π.length) (h : ∀ k : Fin (lev π i),
    Acyc π (wvar π (chainAt π i k))) : (chainVars π i).Nodup
```
* *`Strips11.ACSplit.laps_eq_zero_of_acyc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    laps_eq_zero_of_acyc (π : List (Action (Fin n))) (i : Fin π.length) (h : ∀ k : Fin (lev π i), Acyc π
    (wvar π (chainAt π i k))) : laps π i = 0
```
* *`Strips11.ACSplit.lev_le_nA`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_le_nA (π : List (Action (Fin n))) (i : Fin π.length) (A : Finset (Fin n)) (hacyc : ∀ v ∈ A, Acyc
    π v) (h : ∀ k : Fin (lev π i), wvar π (chainAt π i k) ∈ A) : lev π i ≤ A.card
```
* `Strips11.ACSplit.si_zero`
  * axioms: none
  * statement:

```
    si_zero (s : Fin n → Option (Fin n)) : si s 0 = fun v => some v
```
* `Strips11.ACSplit.si_succ`
  * axioms: none
  * statement:

```
    si_succ (s : Fin n → Option (Fin n)) (k : ℕ) (v : Fin n) : si s (k + 1) v = (si s k v).bind s
```
* `Strips11.ACSplit.si_succ_eq_bind`
  * axioms: propext
  * statement:

```
    si_succ_eq_bind (s : Fin n → Option (Fin n)) : ∀ (j : ℕ) (v : Fin n), si s (j + 1) v = (s v).bind
    (si s j)
```
* `Strips11.ACSplit.si_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    si_mem {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w, s v =
    some w → w ∈ A ∧ ρ w < ρ v) : ∀ (k : ℕ) {v w : Fin n}, v ∈ A → si s k v = some w → w ∈ A
```
* `Strips11.ACSplit.si_rank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    si_rank {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w, s v =
    some w → w ∈ A ∧ ρ w < ρ v) : ∀ (k : ℕ) {v w : Fin n}, v ∈ A → si s k v = some w → ρ w + k ≤ ρ v
```
* `Strips11.ACSplit.orb_of_none`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    orb_of_none {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {v : Fin n} (hv : s v = none) : orb s ρ v =
    0
```
* `Strips11.ACSplit.range_succ_eq_insert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    range_succ_eq_insert (k : ℕ) : Finset.range (k + 1) = insert 0 ((Finset.range k).image (fun j => j +
    1))
```
* `Strips11.ACSplit.zero_not_mem_image_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    zero_not_mem_image_succ (S : Finset ℕ) : 0 ∉ S.image (fun j => j + 1)
```
* *`Strips11.ACSplit.orb_of_some`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    orb_of_some {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w, s
    v = some w → w ∈ A ∧ ρ w < ρ v) {v w : Fin n} (hvA : v ∈ A) (hv : s v = some w) : orb s ρ v = orb s
    ρ w + 1
```
* `Strips11.ACSplit.si_add`
  * axioms: none
  * statement:

```
    si_add (s : Fin n → Option (Fin n)) (a b : ℕ) : ∀ v : Fin n, si s (a + b) v = (si s a v).bind (si s
    b)
```
* `Strips11.ACSplit.mem_wsteps`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_wsteps {π : List (Action (Fin n))} {v : Fin n} {i : Fin π.length} : i ∈ wsteps π v ↔ wvar π i =
    v
```
* `Strips11.ACSplit.card_last_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_last_le_one (π : List (Action (Fin n))) (v : Fin n) : ((wsteps π v).filter (fun i => ¬ nxt π i
    < π.length)).card ≤ 1
```
* *`Strips11.ACSplit.card_repeats_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_repeats_le (π : List (Action (Fin n))) (A : Finset (Fin n)) (s : Fin n → Option (Fin n)) (hfun
    : ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A → s ((π[i.1]'i.2).pre.var) = some
    ((π[i.1]'i.2).eff.var)) (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) {v w :
    Fin n} (hvA : v ∈ A) (hv : s v = some w) : ((wsteps π v).filter (fun i => nxt π i < π.length)).card
    ≤ (wsteps π w).card
```
* `Strips11.ACSplit.writes_le_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_succ (π : List (Action (Fin n))) (A : Finset (Fin n)) (s : Fin n → Option (Fin n)) (hfun :
    ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A → s ((π[i.1]'i.2).pre.var) = some
    ((π[i.1]'i.2).eff.var)) (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) {v w :
    Fin n} (hvA : v ∈ A) (hv : s v = some w) : (wsteps π v).card ≤ 1 + (wsteps π w).card
```
* `Strips11.ACSplit.writes_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_one (π : List (Action (Fin n))) (A : Finset (Fin n)) (s : Fin n → Option (Fin n)) (hfun :
    ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A → s ((π[i.1]'i.2).pre.var) = some
    ((π[i.1]'i.2).eff.var)) (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) {v : Fin
    n} (hvA : v ∈ A) (hv : s v = none) : (wsteps π v).card ≤ 1
```
* *`Strips11.ACSplit.writes_le_orb`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_orb (π : List (Action (Fin n))) (A : Finset (Fin n)) (s : Fin n → Option (Fin n)) (ρ : Fin
    n → ℕ) (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) (hfun : ∀ i : Fin π.length,
    (π[i.1]'i.2).pre.var ∈ A → s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var)) (hjust : ∀ i :
    Fin π.length, nxt π i < π.length → justR π i ≠ none) : ∀ (m : ℕ) {v : Fin n}, v ∈ A → ρ v ≤ m →
    (wsteps π v).card ≤ 1 + orb s ρ v
```
* `Strips11.ACSplit.card_orbPairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_orbPairs (s : Fin n → Option (Fin n)) (ρ : Fin n → ℕ) (A : Finset (Fin n)) : (orbPairs s ρ
    A).card = ∑ v ∈ A, orb s ρ v
```
* `Strips11.ACSplit.fst_orbPairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fst_orbPairs {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} {x : (v : Fin n) × ℕ}
    (hx : x ∈ orbPairs s ρ A) : x.1 ∈ A
```
* `Strips11.ACSplit.snd_orbPairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    snd_orbPairs {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} {x : (v : Fin n) × ℕ}
    (hx : x ∈ orbPairs s ρ A) : (si s (x.2 + 1) x.1).isSome = true
```
* `Strips11.ACSplit.pairMap_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairMap_spec {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} {x : (v : Fin n) × ℕ}
    (hx : x ∈ orbPairs s ρ A) : si s (x.2 + 1) x.1 = some (pairMap s x).2
```
* `Strips11.ACSplit.anc_of_mem_orbPairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    anc_of_mem_orbPairs {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} {x : (v : Fin
    n) × ℕ} (hx : x ∈ orbPairs s ρ A) : Anc s x.1 (pairMap s x).2
```
* `Strips11.ACSplit.pairMap_snd_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairMap_snd_mem {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀
    w, s v = some w → w ∈ A ∧ ρ w < ρ v) {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : (pairMap s
    x).2 ∈ A
```
* `Strips11.ACSplit.pairMap_neq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairMap_neq {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w, s
    v = some w → w ∈ A ∧ ρ w < ρ v) {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : (pairMap s x).2 ≠
    x.1
```
* `Strips11.ACSplit.si_step_ne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    si_step_ne {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w, s
    v = some w → w ∈ A ∧ ρ w < ρ v) {w : Fin n} (hwA : w ∈ A) {m : ℕ} (hm : 1 ≤ m) (h : si s m w = some
    w) : False
```
* `Strips11.ACSplit.si_unique_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    si_unique_step {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀
    w, s v = some w → w ∈ A ∧ ρ w < ρ v) {v w : Fin n} (hvA : v ∈ A) {j j' : ℕ} (hj : si s j v = some w)
    (hj' : si s j' v = some w) : j = j'
```
* *`Strips11.ACSplit.pairMap_injOn`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairMap_injOn {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w,
    s v = some w → w ∈ A ∧ ρ w < ρ v) : Set.InjOn (pairMap s) ↑(orbPairs s ρ A)
```
* `Strips11.ACSplit.pairMap_mem_offDiag`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairMap_mem_offDiag {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈
    A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : pairMap
    s x ∈ A.offDiag
```
* *`Strips11.ACSplit.anc_antisymm`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    anc_antisymm {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀ v ∈ A, ∀ w,
    s v = some w → w ∈ A ∧ ρ w < ρ v) {v w : Fin n} (hvA : v ∈ A) (h1 : Anc s v w) (h2 : Anc s w v) :
    False
```
* *`Strips11.ACSplit.two_mul_card_orbPairs_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_mul_card_orbPairs_le {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)} (hcl : ∀
    v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) : 2 * (orbPairs s ρ A).card ≤ A.offDiag.card
```
* *`Strips11.ACSplit.wcount_eq_sum_wsteps`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    wcount_eq_sum_wsteps (π : List (Action (Fin n))) (A : Finset (Fin n)) : wcount π A = ∑ v ∈ A,
    (wsteps π v).card
```
* *`Strips11.ACSplit.cap_functional`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cap_functional (π : List (Action (Fin n))) (A : Finset (Fin n)) (s : Fin n → Option (Fin n)) (ρ :
    Fin n → ℕ) (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) (hfun : ∀ i : Fin π.length,
    (π[i.1]'i.2).pre.var ∈ A → s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var)) (hjust : ∀ i :
    Fin π.length, nxt π i < π.length → justR π i ≠ none) : wcount π A ≤ A.card * (A.card + 1) / 2
```
* `Strips11.ACSplit.validB_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    validB_iff {n : ℕ} (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), validB T
    s π = true ↔ T.Valid s π | _, [] =>
```
* `Strips11.ACSplit.solvesB_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvesB_iff {n : ℕ} (T : Task (Fin n)) (π : List (Action (Fin n))) : solvesB T π = true ↔ T.Solves π
```
* `Strips11.ACSplit.not_solvesB`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_solvesB {n : ℕ} (T : Task (Fin n)) (π : List (Action (Fin n))) (h : solvesB T π = false) : ¬
    T.Solves π
```
* `Strips11.ACSplit.tcyc_of_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcyc_of_two {T : Task (Fin n)} {a b : Fin n} (h1 : TEdge T a b) (h2 : TEdge T b a) : TCyc T a
```
* `Strips11.ACSplit.mem_of_treach_closed`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_of_treach_closed {T : Task (Fin n)} {S : Finset (Fin n)} (hS : ∀ a ∈ T.acts, a.pre.var ∈ S →
    a.eff.var ∈ S) {a b : Fin n} (h : Relation.ReflTransGen (TEdge T) a b) (ha : a ∈ S) : b ∈ S
```
* `Strips11.ACSplit.Witness5.plan_solvesB`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solvesB : solvesB T plan = true
```
* `Strips11.ACSplit.Witness5.T_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solves : T.Solves plan
```
* `Strips11.ACSplit.Witness5.T_no_short`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_no_short : solvesB T [] = false ∧ (∀ a ∈ T.acts, solvesB T [a] = false) ∧ (∀ a ∈ T.acts, ∀ b ∈
    T.acts, solvesB T [a, b] = false)
```
* `Strips11.ACSplit.Witness5.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : ∀ (π : List (Action (Fin 5))), π.length ≤ 2 → ¬ T.Solves π
```
* *`Strips11.ACSplit.Witness5.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 3
```
* `Strips11.ACSplit.Witness5.T_cyc1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_cyc1 : TCyc T 1
```
* `Strips11.ACSplit.Witness5.T_cyc2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_cyc2 : TCyc T 2
```
* `Strips11.ACSplit.Witness5.T_cyc3`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_cyc3 : TCyc T 3
```
* `Strips11.ACSplit.Witness5.T_cyc4`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_cyc4 : TCyc T 4
```
* `Strips11.ACSplit.Witness5.T_edge_out0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_edge_out0 : ∀ a ∈ T.acts, a.pre.var = 0 → a.eff.var = 1
```
* `Strips11.ACSplit.Witness5.T_edge_closed12`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_edge_closed12 : ∀ a ∈ T.acts, a.pre.var ∈ ({1, 2} : Finset (Fin 5)) → a.eff.var ∈ ({1, 2} : Finset
    (Fin 5))
```
* *`Strips11.ACSplit.Witness5.T_acyc0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_acyc0 : ¬ TCyc T 0
```
* `Strips11.ACSplit.Witness5.A1_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    A1_spec : ∀ v : Fin 5, v ∈ A1 ↔ ¬ TCyc T v
```
* `Strips11.ACSplit.Witness5.plan_wcount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_wcount : wcount plan A1 = 2
```
* `Strips11.ACSplit.Witness5.A1_card`
  * axioms: propext, Quot.sound
  * statement:

```
    A1_card : A1.card * (A1.card + 1) / 2 = 1
```
* *`Strips11.ACSplit.Witness5.cap_taskBased_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cap_taskBased_false : ∃ π : List (Action (Fin 5)), T.Solves π ∧ π.length = minLen T ∧ A1.card *
    (A1.card + 1) / 2 < wcount π A1
```
* `Strips11.ACSplit.Witness6.plan_solvesB`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solvesB : solvesB T plan = true
```
* `Strips11.ACSplit.Witness6.T_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solves : T.Solves plan
```
* `Strips11.ACSplit.Witness6.edge_1_2`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_1_2 : Edge plan 1 2
```
* `Strips11.ACSplit.Witness6.edge_2_1`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_2_1 : Edge plan 2 1
```
* `Strips11.ACSplit.Witness6.edge_4_5`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_4_5 : Edge plan 4 5
```
* `Strips11.ACSplit.Witness6.edge_5_4`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_5_4 : Edge plan 5 4
```
* `Strips11.ACSplit.Witness6.edge_0_5`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_0_5 : Edge plan 0 5
```
* `Strips11.ACSplit.Witness6.edge_4_0`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_4_0 : Edge plan 4 0
```
* `Strips11.ACSplit.Witness6.edge_3_2`
  * axioms: propext, Quot.sound
  * statement:

```
    edge_3_2 : Edge plan 3 2
```
* `Strips11.ACSplit.Witness6.closed_12`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    closed_12 : ∀ a ∈ ({1, 2} : Finset (Fin 6)), ∀ b, Edge plan a b → b ∈ ({1, 2} : Finset (Fin 6))
```
* `Strips11.ACSplit.Witness6.closed_123`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    closed_123 : ∀ a ∈ ({1, 2, 3} : Finset (Fin 6)), ∀ b, Edge plan a b → b ∈ ({1, 2, 3} : Finset (Fin
    6))
```
* `Strips11.ACSplit.Witness6.plan_cyc_1`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_cyc_1 : Cyc plan 1
```
* `Strips11.ACSplit.Witness6.plan_cyc_2`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_cyc_2 : Cyc plan 2
```
* `Strips11.ACSplit.Witness6.plan_cyc_4`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_cyc_4 : Cyc plan 4
```
* `Strips11.ACSplit.Witness6.plan_cyc_5`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_cyc_5 : Cyc plan 5
```
* `Strips11.ACSplit.Witness6.plan_cyc_0`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_cyc_0 : Cyc plan 0
```
* *`Strips11.ACSplit.Witness6.plan_acyc_3`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_acyc_3 : ¬ Cyc plan 3
```
* `Strips11.ACSplit.Witness6.plan_f1`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_f1 : Edge plan 3 2 ∧ (plan.get ⟨7,
```
* `Strips11.ACSplit.Witness6.plan_wcount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_wcount : wcount plan A1 = 2
```
* `Strips11.ACSplit.Witness6.A1_card`
  * axioms: propext, Quot.sound
  * statement:

```
    A1_card : A1.card * (A1.card + 1) / 2 = 1
```
* *`Strips11.ACSplit.Witness6.cap_planBased_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cap_planBased_false : ∃ π : List (Action (Fin 6)), T.Solves π ∧ (¬ Cyc π 3) ∧ (∀ v : Fin 6, v ≠ 3 →
    Cyc π v) ∧ A1.card * (A1.card + 1) / 2 < wcount π A1
```


### `Strips11/ACap.lean` (25 theorems)

* `Strips11.ACap.mem_effVars`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_effVars {T : Task (Fin n)} {v : Fin n} : v ∈ effVars T ↔ ∃ a ∈ T.acts, a.eff.var = v
```
* `Strips11.ACap.mem_acts_of_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_of_valid {T : Task (Fin n)} : ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s
    π → ∀ a ∈ π, a ∈ T.acts
```
* `Strips11.ACap.step_action_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_action_mem {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s
    π) (i : Fin π.length) : (π[i.1]'i.2) ∈ T.acts
```
* `Strips11.ACap.one_le_rho_wvar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    one_le_rho_wvar {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) {s : State (Fin n)} {π :
    List (Action (Fin n))} (hval : T.Valid s π) (i : Fin π.length) : 1 ≤ rho (wvar π i)
```
* `Strips11.ACap.mem_written`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_written {π : List (Action (Fin n))} {v : Fin n} : v ∈ written π ↔ ∃ a ∈ π, a.eff.var = v
```
* *`Strips11.ACap.rho_lt_justR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_lt_justR {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) {s : State (Fin n)} {π : List
    (Action (Fin n))} (hval : T.Valid s π) {i j : Fin π.length} (h : justR π i = some j) : rho (wvar π
    i) < rho (wvar π j)
```
* `Strips11.ACap.rho_add_le_rIter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_add_le_rIter {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) {s : State (Fin n)} {π :
    List (Action (Fin n))} (hval : T.Valid s π) : ∀ (k : ℕ) {i t : Fin π.length}, rIter π k i = some t →
    rho (wvar π i) + k ≤ rho (wvar π t)
```
* *`Strips11.ACap.card_level_le_terminals_rank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_level_le_terminals_rank {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) {s : State
    (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) (k : ℕ) : (Finset.univ.filter (fun i : Fin
    π.length => lev π i = k + 1)).card ≤ (Finset.univ.filter (fun t : Fin π.length => justR π t = none ∧
    k + 1 ≤ rho (wvar π t))).card
```
* *`Strips11.ACap.length_le_sum_rho`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_sum_rho {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) {s : State (Fin n)} {π :
    List (Action (Fin n))} (hval : T.Valid s π) (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR
    π i ≠ none) : π.length ≤ ∑ v ∈ written π, rho v
```
* *`Strips11.ACap.minLen_le_sum_rank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_sum_rank (T : Task (Fin n)) (hT : T.Solvable) {rho : Fin n → ℕ} (hρ : Ranked T rho) :
    Witness.minLen T ≤ ∑ v ∈ effVars T, rho v
```
* `Strips11.ACap.dep_single`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dep_single {T : Task (Fin n)} {u v : Fin n} (h : Dep T u v) : DepReach T u v
```
* `Strips11.ACap.depReach_trans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depReach_trans {T : Task (Fin n)} {u v w : Fin n} (h1 : DepReach T u v) (h2 : DepReach T v w) :
    DepReach T u w
```
* `Strips11.ACap.depReach_refl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depReach_refl (T : Task (Fin n)) (u : Fin n) : DepReach T u u
```
* `Strips11.ACap.rhoStar_def`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoStar_def (T : Task (Fin n)) (v : Fin n) : rhoStar T v = ((effVars T).filter (fun w => DepReach T
    w v)).card
```
* `Strips11.ACap.dep_no_cycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dep_no_cycle {T : Task (Fin n)} (hac : AcyclicD T) {u v : Fin n} (h1 : DepReach T u v) (h2 :
    DepReach T v u) : u = v
```
* *`Strips11.ACap.rhoStar_ranked`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoStar_ranked {T : Task (Fin n)} (hac : AcyclicD T) : Ranked T (rhoStar T)
```
* `Strips11.ACap.ranked_of_acyclicD`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ranked_of_acyclicD {T : Task (Fin n)} (hac : AcyclicD T) : ∃ rho : Fin n → ℕ, Ranked T rho
```
* `Strips11.ACap.dep_rank_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dep_rank_lt {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) {x y : Fin n} (h : Dep T x y) :
    rho x < rho y
```
* `Strips11.ACap.acyclicD_of_ranked`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    acyclicD_of_ranked {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) : AcyclicD T
```
* *`Strips11.ACap.sum_rhoStar_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_rhoStar_le {T : Task (Fin n)} (hac : AcyclicD T) : ∑ v ∈ effVars T, rhoStar T v ≤ (effVars
    T).card * ((effVars T).card + 1) / 2
```
* *`Strips11.ACap.exists_not_mem_effVars`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_not_mem_effVars {T : Task (Fin n)} (hac : AcyclicD T) (hn : 0 < n) : ∃ v : Fin n, v ∉ effVars
    T
```
* *`Strips11.ACap.card_effVars_le_pred`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_effVars_le_pred {T : Task (Fin n)} (hac : AcyclicD T) (hn : 0 < n) : (effVars T).card ≤ n - 1
```
* *`Strips11.ACap.minLen_le_tri_of_acyclic`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_tri_of_acyclic (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD T) : Witness.minLen T
    ≤ (effVars T).card * ((effVars T).card + 1) / 2
```
* `Strips11.ACap.minLen_le_tri_of_acyclic'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_tri_of_acyclic' (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD T) : Witness.minLen T
    ≤ n * (n + 1) / 2
```
* *`Strips11.ACap.minLen_le_pred_mul_of_acyclic`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_pred_mul_of_acyclic (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD T) (hn : 0 < n) :
    Witness.minLen T ≤ n * (n - 1) / 2
```


### `Strips11/Abelian.lean` (20 theorems)

* *`Strips11.L6.not_commuting`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_commuting : ∃ (s : State (Fin 2)) (a b : Action (Fin 2)), s.Sat a.pre ∧ s.Sat b.pre ∧ step (step
    s a) b ≠ step (step s b) a
```
* `Strips11.L6.not_commuting_witness`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_commuting_witness : step (step s00 fA) fB = s00 ∧ step (step s00 fB) fA = fun v => if v = (1 :
    Fin 2) then true else false
```
* *`Strips11.L6.firing_can_disable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    firing_can_disable : ∃ (T : Task (Fin 2)) (s : State (Fin 2)) (π : List (Action (Fin 2))) (a :
    Action (Fin 2)), a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid s π ∧ ¬ (run s π).Sat a.pre
```
* `Strips11.L6.gapTask_short`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gapTask_short : gapTask.Solves [fC]
```
* `Strips11.L6.gapTask_long`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gapTask_long : gapTask.Solves [fA, fD]
```
* *`Strips11.L6.length_not_determined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_not_determined : ∃ (T : Task (Fin 2)) (π₁ π₂ : List (Action (Fin 2))), T.Solves π₁ ∧ T.Solves
    π₂ ∧ π₁.length < π₂.length ∧ run T.init π₁ ≠ run T.init π₂
```
* `Strips11.L6.deadTask_left`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    deadTask_left : deadTask.Valid s00 [fC] ∧ run s00 [fC] = s10 ∧ Dead deadTask s10
```
* `Strips11.L6.deadTask_right`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    deadTask_right : deadTask.Valid s00 [fA, fD] ∧ run s00 [fA, fD] = s11 ∧ Dead deadTask s11
```
* *`Strips11.L6.dead_state_not_unique`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dead_state_not_unique : ∃ (T : Task (Fin 2)) (t₁ t₂ : State (Fin 2)) (π₁ π₂ : List (Action (Fin
    2))), T.Valid T.init π₁ ∧ run T.init π₁ = t₁ ∧ Dead T t₁ ∧ T.Valid T.init π₂ ∧ run T.init π₂ = t₂ ∧
    Dead T t₂ ∧ t₁ ≠ t₂ ∧ π₁.length < π₂.length
```
* `Strips11.L6.odTask_left`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    odTask_left : odTask.Solves [g1, g3]
```
* `Strips11.L6.odTask_right`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    odTask_right : odTask.Solves [g2, g4]
```
* *`Strips11.L6.odometer_fails`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    odometer_fails : ∃ (T : Task (Fin 3)) (π₁ π₂ : List (Action (Fin 3))), T.Solves π₁ ∧ T.Solves π₂ ∧
    π₁.length = π₂.length ∧ flips π₁ 1 ≠ flips π₂ 1 ∧ flips π₁ 2 ≠ flips π₂ 2
```
* `Strips11.L6.sat_step_iff`
  * axioms: propext
  * statement:

```
    sat_step_iff (s : State (Fin n)) (a : Action (Fin n)) (l : Lit (Fin n)) : (step s a).Sat l ↔ (a.eff
    = l ∨ (a.eff.var ≠ l.var ∧ s.Sat l))
```
* *`Strips11.L6.goal_subset_effs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_subset_effs (T : Task (Fin n)) (π : List (Action (Fin n))) : ∀ s : State (Fin n), T.goal.filter
    (fun l => ¬ s.Sat l) ⊆ (T.goal.filter (fun l => ¬ (run s π).Sat l)) ∪ (π.map Action.eff).toFinset
```
* `Strips11.L6.card_unsat_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_unsat_le_length {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) :
    (T.goal.filter (fun l => ¬ T.init.Sat l)).card ≤ π.length
```
* *`Strips11.L6.path6_relaxation_gap`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    path6_relaxation_gap : (Path6.T.goal.filter (fun l => ¬ Path6.T.init.Sat l)).card = 3 ∧
    Witness.minLen Path6.T = 39 ∧ 13 * (Path6.T.goal.filter (fun l => ¬ Path6.T.init.Sat l)).card ≤
    Witness.minLen Path6.T
```
* *`Strips11.L6.sum_flips`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_flips {n : ℕ} (π : List (Action (Fin n))) : ∑ v : Fin n, flips π v = π.length
```
* `Strips11.L6.odT_A`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    odT_A : odT.Solves [hP, hQ, hR]
```
* `Strips11.L6.odT_B`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    odT_B : odT.Solves [hS, hT, hU]
```
* *`Strips11.L6.odometer_fails_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    odometer_fails_total : ∃ (T : Task (Fin 4)) (π₁ π₂ : List (Action (Fin 4))), T.Solves π₁ ∧ T.Solves
    π₂ ∧ π₁.length = π₂.length ∧ run T.init π₁ = run T.init π₂ ∧ flips π₁ 3 ≠ flips π₂ 3 ∧ flips π₁ 2 ≠
    flips π₂ 2
```


### `Strips11/AcycBridge.lean` (3 theorems)

* *`Strips11.M8Acyc.exists_rank_of_causalOrder`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_rank_of_causalOrder (T : Task (Fin n)) (rho : Fin n → ℕ) (hrho : ∀ v : Fin n, rho v ≤ n) (h :
    IsCausalOrder T rho) : ∃ rk : Lit (Fin n) → ℕ, Witness.IsRank T rk ∧ ∀ l : Lit (Fin n), rk l < 2 * n
```
* *`Strips11.M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_two_n_sq_of_causalOrder (T : Task (Fin n)) (rho : Fin n → ℕ) (hrho : ∀ v : Fin
    n, rho v ≤ n) (h : IsCausalOrder T rho) : T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧
    π.length ≤ 2 * n ^ 2
```
* `Strips11.M8Acyc.exists_plan_length_le_two_n_sq_of_injective_order`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_two_n_sq_of_injective_order (T : Task (Fin n)) (sigma : Fin n → Fin n) (h : ∀
    a ∈ T.acts, sigma a.pre.var < sigma a.eff.var) : T.Solvable → ∃ π : List (Action (Fin n)), T.Solves
    π ∧ π.length ≤ 2 * n ^ 2
```


### `Strips11/AcycCalib.lean` (27 theorems)

* *`Strips11.M1Acyc.actsN_forward`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    actsN_forward : ∀ a ∈ actsN, a.pre.var < a.eff.var
```
* *`Strips11.M1Acyc.depN_forward`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depN_forward : ∀ p ∈ depN, p.1 < p.2
```
* `Strips11.M1Acyc.TN_causalOrder`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TN_causalOrder : M8Acyc.IsCausalOrder TN (fun i : Fin 6 => (i : ℕ))
```
* `Strips11.M1Acyc.planN_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planN_valid : TN.Valid TN.init planN
```
* `Strips11.M1Acyc.planN_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planN_run : run TN.init planN = tgtN
```
* `Strips11.M1Acyc.planN_length`
  * axioms: propext
  * statement:

```
    planN_length : planN.length = 15
```
* `Strips11.M1Acyc.planN_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planN_solves : TN.Solves planN
```
* `Strips11.M1Acyc.planN_writes`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planN_writes : (planN.map (fun a => a.eff.var)).toFinset = {1, 2, 3, 4, 5}
```
* `Strips11.M1Acyc.planN_profile`
  * axioms: propext
  * statement:

```
    planN_profile : (planN.filter (fun a => a.eff.var = 1)).length = 5 ∧ (planN.filter (fun a =>
    a.eff.var = 2)).length = 4 ∧ (planN.filter (fun a => a.eff.var = 3)).length = 3 ∧ (planN.filter (fun
    a => a.eff.var = 4)).length = 2 ∧ (planN.filter (fun a => a.eff.var = 5)).length = 1
```
* `Strips11.M1Acyc.phi_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_init : phi initN = 15
```
* `Strips11.M1Acyc.phi_tgt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_tgt : phi tgtN = 0
```
* `Strips11.M1Acyc.phi_lipschitz`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_lipschitz (a : Action (Fin 6)) (ha : a ∈ actsN) : ∀ s : State (Fin 6), s.Sat a.pre → phi s ≤ phi
    (step s a) + 1
```
* *`Strips11.M1Acyc.potential_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    potential_le_length (T : Task (Fin 6)) (hT : T.acts = actsN) (φ : State (Fin 6) → ℕ) (hφ : ∀ a ∈
    actsN, ∀ s : State (Fin 6), s.Sat a.pre → φ s ≤ φ (step s a) + 1) : ∀ (π : List (Action (Fin 6))) (s
    : State (Fin 6)), T.Valid s π → φ s ≤ π.length + φ (run s π)
```
* *`Strips11.M1Acyc.phi_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_le_length (π : List (Action (Fin 6))) (s : State (Fin 6)) (hv : TN.Valid s π) : phi s ≤ π.length
    + phi (run s π)
```
* `Strips11.M1Acyc.run_eq_tgt_of_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run_eq_tgt_of_solves {π : List (Action (Fin 6))} (h : TN.Solves π) : run TN.init π = tgtN
```
* `Strips11.M1Acyc.minLenN_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenN_le : Witness.minLen TN ≤ 15
```
* `Strips11.M1Acyc.minLenN_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenN_ge : 15 ≤ Witness.minLen TN
```
* *`Strips11.M1Acyc.minLenN`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenN : Witness.minLen TN = 15
```
* *`Strips11.M1Acyc.tri_attained`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tri_attained : Witness.minLen TN = 5 * (5 + 1) / 2 ∧ M8Acyc.IsCausalOrder TN (fun i : Fin 6 => (i :
    ℕ)) ∧ (planN.map (fun a => a.eff.var)).toFinset = {1, 2, 3, 4, 5}
```
* `Strips11.M1Acyc.two_n_sq_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_n_sq_bound : ∃ π : List (Action (Fin 6)), TN.Solves π ∧ π.length ≤ 2 * 6 ^ 2
```
* *`Strips11.M1Acyc.minLen_partial_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_partial_goal : TP.Solves planP ∧ planP.length = 5
```
* `Strips11.M1Acyc.phiP_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phiP_init : phiP initN = 5
```
* `Strips11.M1Acyc.phiP_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phiP_goal : ∀ s : State (Fin 6), (∀ l ∈ goalP, s.Sat l) → phiP s = 0
```
* `Strips11.M1Acyc.phiP_lipschitz`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phiP_lipschitz : ∀ a ∈ actsN, ∀ s : State (Fin 6), s.Sat a.pre → phiP s ≤ phiP (step s a) + 1
```
* `Strips11.M1Acyc.minLen_partial_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_partial_le : Witness.minLen TP ≤ 5
```
* `Strips11.M1Acyc.minLen_partial_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_partial_ge : 5 ≤ Witness.minLen TP
```
* *`Strips11.M1Acyc.minLen_partial`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_partial : Witness.minLen TP = 5
```


### `Strips11/Acyclic.lean` (11 theorems)

* `Strips11.Witness.pot_update`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_update (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (i : Fin n) (val : Option Bool) : pot rk
    B (fun v => if v = i then val else P v) + (match P i with | none => B | some b => rk ⟨i, b⟩) = pot
    rk B P + (match val with | none => B | some b => rk ⟨i, b⟩)
```
* `Strips11.Witness.pot_set_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_set_le (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (e : Lit (Fin n)) (hfree : P e.var =
    none) (hB : rk e < B) : pot rk B (P.set e) + 1 ≤ pot rk B P
```
* `Strips11.Witness.pot_set_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_set_eq (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (e : Lit (Fin n)) (hfree : P e.var =
    none) : pot rk B (P.set e) + B = pot rk B P + rk e
```
* `Strips11.Witness.pot_clear_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_clear_eq (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (v : Fin n) (b : Bool) (h : P v = some
    b) : pot rk B (P.clear v) + rk ⟨v, b⟩ = pot rk B P + B
```
* `Strips11.Witness.pot_move_free`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_move_free (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (p e : Lit (Fin n)) (hp : P p.var =
    some p.val) (hne : p.var ≠ e.var) (hfree : P e.var = none) (hrk : rk e < rk p) : pot rk B ((P.clear
    p.var).set e) + 1 ≤ pot rk B P
```
* `Strips11.Witness.pot_move_same`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_move_same (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (p e : Lit (Fin n)) (hp : P p.var =
    some p.val) (hsame : p.var = e.var) (hrk : rk e < rk p) : pot rk B ((P.clear p.var).set e) + 1 ≤ pot
    rk B P
```
* `Strips11.Witness.pot_tgStep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_tgStep (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ) (hrank : IsRank T rk) (hB : ∀ l : Lit
    (Fin n), rk l < B) : ∀ {P P' : Cfg (Fin n)} {a : Action (Fin n)}, TGStep T P a P' → pot rk B P' + 1
    ≤ pot rk B P
```
* *`Strips11.Witness.tgRun_length_le_pot`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgRun_length_le_pot (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ) (hrank : IsRank T rk) (hB : ∀
    l : Lit (Fin n), rk l < B) : ∀ {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))}, TGRun T P π Pf →
    π.length + pot rk B Pf ≤ pot rk B P
```
* `Strips11.Witness.pot_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_le (rk : Lit (Fin n) → ℕ) (B : ℕ) (hB : ∀ l : Lit (Fin n), rk l ≤ B) (P : Cfg (Fin n)) : pot rk
    B P ≤ n * B
```
* *`Strips11.Witness.exists_plan_length_le_of_rank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_of_rank (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ) (hrank : IsRank T
    rk) (hB : ∀ l : Lit (Fin n), rk l < B) : T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧
    π.length ≤ n * B
```
* *`Strips11.Witness.exists_plan_length_le_two_n_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_two_n_sq (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (hrank : IsRank T rk) (hB :
    ∀ l : Lit (Fin n), rk l < 2 * n) : T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤
    2 * n ^ 2
```


### `Strips11/Basic.lean` (12 theorems)

* `Strips11.Lit.twin_var`
  * axioms: none
  * statement:

```
    twin_var (l : Lit V) : (twin l).var = l.var
```
* `Strips11.Lit.twin_val`
  * axioms: none
  * statement:

```
    twin_val (l : Lit V) : (twin l).val = !l.val
```
* `Strips11.Lit.twin_twin`
  * axioms: propext
  * statement:

```
    twin_twin (l : Lit V) : twin (twin l) = l
```
* `Strips11.Lit.twin_inj`
  * axioms: propext
  * statement:

```
    twin_inj {l₁ l₂ : Lit V} (h : twin l₁ = twin l₂) : l₁ = l₂
```
* `Strips11.Lit.twin_ne`
  * axioms: propext
  * statement:

```
    twin_ne (l : Lit V) : twin l ≠ l
```
* `Strips11.Lit.ne_twin`
  * axioms: propext
  * statement:

```
    ne_twin (l : Lit V) : l ≠ twin l
```
* `Strips11.State.set_same`
  * axioms: propext
  * statement:

```
    set_same (s : State V) (l : Lit V) : s.set l l.var = l.val
```
* `Strips11.State.set_other`
  * axioms: propext
  * statement:

```
    set_other (s : State V) (l : Lit V) {v : V} (h : v ≠ l.var) : s.set l v = s v
```
* `Strips11.State.sat_set`
  * axioms: propext
  * statement:

```
    sat_set (s : State V) (l : Lit V) : (s.set l).Sat l
```
* `Strips11.State.set_eq_self`
  * axioms: propext, Quot.sound
  * statement:

```
    set_eq_self {s : State V} {l : Lit V} (h : s.Sat l) : s.set l = s
```
* `Strips11.Task.goal_consistent`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_consistent {T : Task V} {s : State V} (hs : ∀ l ∈ T.goal, s.Sat l) : ∀ (v : V) (b b' : Bool),
    (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b'
```
* `Strips11.Task.zero_plan_of_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    zero_plan_of_goal {T : Task V} (h : ∀ l ∈ T.goal, T.init.Sat l) : T.Solves []
```


### `Strips11/Bellman.lean` (28 theorems)

* `Strips11.Bellman.validB_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    validB_iff (T : Task V) : ∀ (s : State V) (π : List (Action V)), (validB T s π = true ↔ T.Valid s π)
    | _, [] =>
```
* `Strips11.Bellman.advance_init`
  * axioms: propext, Quot.sound
  * statement:

```
    advance_init (T : Task (Fin n)) (a : Action (Fin n)) : (advance T a).init = step T.init a
```
* `Strips11.Bellman.advance_goal`
  * axioms: propext, Quot.sound
  * statement:

```
    advance_goal (T : Task (Fin n)) (a : Action (Fin n)) : (advance T a).goal = T.goal
```
* `Strips11.Bellman.advance_acts`
  * axioms: propext, Quot.sound
  * statement:

```
    advance_acts (T : Task (Fin n)) (a : Action (Fin n)) : (advance T a).acts = T.acts
```
* `Strips11.Bellman.advance_valid_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    advance_valid_iff (T : Task (Fin n)) (a : Action (Fin n)) (s : State (Fin n)) (π : List (Action (Fin
    n))) : (advance T a).Valid s π ↔ T.Valid s π
```
* *`Strips11.Bellman.solves_cons_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_cons_iff (T : Task (Fin n)) (a : Action (Fin n)) (π : List (Action (Fin n))) : T.Solves (a ::
    π) ↔ a ∈ T.acts ∧ T.init.Sat a.pre ∧ (advance T a).Solves π
```
* `Strips11.Bellman.solves_cons_of_advance`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_cons_of_advance {T : Task (Fin n)} {a : Action (Fin n)} {π : List (Action (Fin n))} (ha : a ∈
    T.acts) (hp : T.init.Sat a.pre) (h : (advance T a).Solves π) : T.Solves (a :: π)
```
* `Strips11.Bellman.solves_nil_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_nil_iff (T : Task (Fin n)) : T.Solves [] ↔ ∀ l ∈ T.goal, T.init.Sat l
```
* `Strips11.Bellman.minLen_eq_zero_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_zero_iff (T : Task (Fin n)) : minLen T = 0 ↔ T.Solves [] ∨ ¬ T.Solvable
```
* `Strips11.Bellman.minLen_le_zero_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_zero_iff (T : Task (Fin n)) : minLen T ≤ 0 ↔ T.Solves [] ∨ ¬ T.Solvable
```
* `Strips11.Bellman.minLen_pos_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_pos_iff (T : Task (Fin n)) : 0 < minLen T ↔ T.Solvable ∧ ¬ T.Solves []
```
* *`Strips11.Bellman.minLen_le_one_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_one_add (T : Task (Fin n)) (a : Action (Fin n)) (ha : a ∈ T.acts) (hp : T.init.Sat a.pre)
    (hs : (advance T a).Solvable) : minLen T ≤ 1 + minLen (advance T a)
```
* *`Strips11.Bellman.exists_minLen_eq_one_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_minLen_eq_one_add (T : Task (Fin n)) (hT : T.Solvable) (hpos : 0 < minLen T) : ∃ a ∈ T.acts,
    T.init.Sat a.pre ∧ (advance T a).Solvable ∧ minLen T = 1 + minLen (advance T a)
```
* *`Strips11.Bellman.minLen_eq_one_add_min`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_one_add_min (T : Task (Fin n)) (hT : T.Solvable) (hpos : 0 < minLen T) : (∃ a ∈ T.acts,
    T.init.Sat a.pre ∧ (advance T a).Solvable ∧ minLen T = 1 + minLen (advance T a)) ∧ (∀ a ∈ T.acts, ∀
    _ : T.init.Sat a.pre, ∀ _ : (advance T a).Solvable, 1 + minLen (advance T a) ≥ minLen T)
```
* *`Strips11.Bellman.minLen_le_succ_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_succ_iff (T : Task (Fin n)) (k : ℕ) : minLen T ≤ k + 1 ↔ ¬ T.Solvable ∨ T.Solves [] ∨ ∃ a
    ∈ T.acts, T.init.Sat a.pre ∧ (advance T a).Solvable ∧ minLen (advance T a) ≤ k
```
* `Strips11.Bellman.minLenE_coe_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenE_coe_of_solvable {T : Task (Fin n)} (h : T.Solvable) : minLenE T = (minLen T : WithTop ℕ)
```
* `Strips11.Bellman.minLenE_eq_top_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenE_eq_top_iff (T : Task (Fin n)) : minLenE T = ⊤ ↔ ¬ T.Solvable
```
* `Strips11.Bellman.minLenE_le_coe_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenE_le_coe_iff (T : Task (Fin n)) (k : ℕ) : minLenE T ≤ (k : WithTop ℕ) ↔ T.Solvable ∧ minLen T
    ≤ k
```
* *`Strips11.Bellman.minLenE_le_zero_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenE_le_zero_iff (T : Task (Fin n)) : minLenE T ≤ ((0 : ℕ) : WithTop ℕ) ↔ T.Solves []
```
* *`Strips11.Bellman.minLenE_le_succ_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLenE_le_succ_iff (T : Task (Fin n)) (k : ℕ) : minLenE T ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔ T.Solves []
    ∨ ∃ a ∈ T.acts, T.init.Sat a.pre ∧ minLenE (advance T a) ≤ (k : WithTop ℕ)
```
* *`Strips11.Bellman.bd_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_iff (k : ℕ) (T : Task (Fin n)) : bd k T = true ↔ minLenE T ≤ (k : WithTop ℕ)
```
* `Strips11.Bellman.bd_iff_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_iff_minLen (k : ℕ) (T : Task (Fin n)) : bd k T = true ↔ T.Solvable ∧ minLen T ≤ k
```
* `Strips11.Bellman.bd_false_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_false_iff (k : ℕ) (T : Task (Fin n)) : bd k T = false ↔ ¬ (T.Solvable ∧ minLen T ≤ k)
```
* *`Strips11.Bellman.minLen_eq_of_bd`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_of_bd {k : ℕ} {T : Task (Fin n)} (hsol : T.Solvable) (hk : bd k T = true) (hlt : ∀ j, j <
    k → bd j T = false) : minLen T = k
```
* *`Strips11.Bellman.valid_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_mono {T T' : Task (Fin n)} (h : T.acts ⊆ T'.acts) : ∀ {s : State (Fin n)} {π : List (Action
    (Fin n))}, T.Valid s π → T'.Valid s π | _, [], hv => hv | _, _ :: _, hv => ⟨h hv.1, hv.2.1,
    valid_mono h hv.2.2⟩ theorem minLen_withActs_le (T : Task (Fin n)) (A : Finset (Action (Fin n))) (h
    : T.acts ⊆ A) (hT : T.Solvable) : minLen { T with acts
```
* `Strips11.Bellman.minLen_withActs_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_withActs_le (T : Task (Fin n)) (A : Finset (Action (Fin n))) (h : T.acts ⊆ A) (hT :
    T.Solvable) : minLen { T with acts
```
* `Strips11.Bellman.demo_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    demo_solvable : demoTask.Solvable
```
* *`Strips11.Bellman.demo_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    demo_minLen : minLen demoTask = 1
```


### `Strips11/Bipolar.lean` (20 theorems)

* `Strips11.Bip.run_take_apply_of_no_write`
  * axioms: propext
  * statement:

```
    run_take_apply_of_no_write {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n} (hW : ∀ a ∈
    π, a.eff.var ≠ v) (k : ℕ) : (run s (π.take k)) v = s v
```
* *`Strips11.Bip.stretch_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stretch_bound {B : Finset (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} (hW : ∀ a ∈ π,
    a.eff.var ∈ B) (hinj : Function.Injective (fun k : Fin (π.length + 1) => run s (π.take (k : ℕ)))) :
    π.length + 1 ≤ 2 ^ B.card
```
* *`Strips11.Bip.two_le_filter_of_block`
  * axioms: propext, Quot.sound
  * statement:

```
    two_le_filter_of_block {π : List (Action (Fin n))} {v : Fin n} {π₁ σ π₂ : List (Action (Fin n))} {a
    b : Action (Fin n)} (hdec : π = π₁ ++ a :: σ ++ b :: π₂) (ha : a.eff.var = v) (hb : b.eff.var = v) :
    2 ≤ (π.filter (fun c => c.eff.var = v)).length
```
* *`Strips11.Bip.filtered_le_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    filtered_le_card : ∀ (U : Finset (Fin n)) (π : List (Action (Fin n))), (∀ v ∈ U, (π.filter (fun a =>
    a.eff.var = v)).length ≤ 1) → (π.filter (fun a => a.eff.var ∈ U)).length ≤ U.card
```
* `Strips11.Bip.distinct_of_shortest`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    distinct_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen :
    π.length = Witness.minLen T) : Function.Injective (fun k : Fin (π.length + 1) => run T.init (π.take
    (k : ℕ)))
```
* `Strips11.Bip.inj_nat_of_inj_fin`
  * axioms: propext, Quot.sound
  * statement:

```
    inj_nat_of_inj_fin {s : State (Fin n)} {π : List (Action (Fin n))} (hinj : Function.Injective (fun k
    : Fin (π.length + 1) => run s (π.take (k : ℕ)))) : ∀ (a b : ℕ), a ≤ π.length → b ≤ π.length → run s
    (π.take a) = run s (π.take b) → a = b
```
* *`Strips11.Bip.count_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    count_aux (U B : Finset (Fin n)) : ∀ (j : ℕ) (s : State (Fin n)) (π : List (Action (Fin n))), (∀ a ∈
    π, a.eff.var ∈ U ∪ B) → (π.filter (fun a => a.eff.var ∈ U)).length ≤ j → Function.Injective (fun k :
    Fin (π.length + 1) => run s (π.take (k : ℕ))) → π.length + 1 ≤ (j + 1) * 2 ^ B.card
```
* `Strips11.Bip.writes_le_one_of_unipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_one_of_unipolar {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n} (hunip :
    Unipolar T v) (hval : T.Valid T.init π) (hnoop : NoOpFree T.init π) : (π.filter (fun a => a.eff.var
    = v)).length ≤ 1
```
* *`Strips11.Bip.minLen_succ_le_of_sets`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_succ_le_of_sets (T : Task (Fin n)) (hT : T.Solvable) {U B : Finset (Fin n)} (hcov : ∀ v, v ∈
    U ∪ B) (hU : ∀ v ∈ U, Unipolar T v) : Witness.minLen T + 1 ≤ (U.card + 1) * 2 ^ B.card
```
* `Strips11.Bip.mem_unipolarSet_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_unipolarSet_iff {T : Task (Fin n)} {v : Fin n} : v ∈ unipolarSet T ↔ Unipolar T v
```
* `Strips11.Bip.mem_bipolarSet_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_bipolarSet_iff {T : Task (Fin n)} {v : Fin n} : v ∈ bipolarSet T ↔ ¬ Unipolar T v
```
* `Strips11.Bip.mem_unipolar_union`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_unipolar_union (T : Task (Fin n)) (v : Fin n) : v ∈ unipolarSet T ∪ bipolarSet T
```
* `Strips11.Bip.card_unipolar_add_bipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_unipolar_add_bipolar (T : Task (Fin n)) : (unipolarSet T).card + (bipolarSet T).card = n
```
* *`Strips11.Bip.minLen_succ_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_succ_le (T : Task (Fin n)) (hT : T.Solvable) : Witness.minLen T + 1 ≤ ((unipolarSet T).card +
    1) * 2 ^ (bipolarSet T).card
```
* `Strips11.Bip.minLen_le_pow_bipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_pow_bipolar (T : Task (Fin n)) (hT : T.Solvable) : Witness.minLen T ≤ (n + 1) * 2 ^
    (bipolarSet T).card
```
* *`Strips11.Bip.minLen_le_of_no_bipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_no_bipolar (T : Task (Fin n)) (hT : T.Solvable) (h : bipolarSet T = ∅) : Witness.minLen
    T ≤ n
```
* *`Strips11.Bip.minLen_le_quadratic_of_few_bipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_quadratic_of_few_bipolar (T : Task (Fin n)) (hT : T.Solvable) (h : 2 ^ (bipolarSet T).card
    ≤ n) : Witness.minLen T ≤ n * (n + 1)
```
* `Strips11.Bip.chainTask_unipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_unipolar (m : ℕ) (v : Fin (m + 1)) : Unipolar (Witness.chainTask m) v
```
* `Strips11.Bip.bipolarSet_chainTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bipolarSet_chainTask (m : ℕ) : bipolarSet (Witness.chainTask m) = ∅
```
* *`Strips11.Bip.bound_sharp_at_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bound_sharp_at_zero (m : ℕ) : bipolarSet (Witness.chainTask m) = ∅ ∧ Witness.minLen
    (Witness.chainTask m) = m + 1
```


### `Strips11/Bounds.lean` (45 theorems)

* `Strips11.Bounds.mem_supp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_supp {P : Cfg (Fin n)} {v : Fin n} : v ∈ supp P ↔ P v ≠ none
```
* `Strips11.Bounds.holds_ne`
  * axioms: propext
  * statement:

```
    holds_ne {P : Cfg (Fin n)} {l : Lit (Fin n)} (h : P.holds l) : P l.var ≠ none
```
* `Strips11.Bounds.supp_set`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supp_set (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var = none) : supp (P.set l) = insert l.var
    (supp P)
```
* `Strips11.Bounds.supp_clear`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supp_clear (P : Cfg (Fin n)) (v : Fin n) : supp (P.clear v) = (supp P).erase v
```
* `Strips11.Bounds.supp_set_of_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supp_set_of_mem (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var ≠ none) : supp (P.set l) = supp P
```
* `Strips11.Bounds.tcount_set_free`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_set_free (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var = none) : tcount (P.set l) = tcount
    P + 1
```
* `Strips11.Bounds.tcount_set_of_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_set_of_mem (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var ≠ none) : tcount (P.set l) =
    tcount P
```
* `Strips11.Bounds.tcount_clear_of_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_clear_of_mem {P : Cfg (Fin n)} {v : Fin n} (h : P v ≠ none) : tcount (P.clear v) + 1 = tcount
    P
```
* `Strips11.Bounds.tcount_clear_of_eq_none`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_clear_of_eq_none {P : Cfg (Fin n)} {v : Fin n} (h : P v = none) : tcount (P.clear v) = tcount
    P
```
* `Strips11.Bounds.tcount_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_step {T : Task (Fin n)} {P P' : Cfg (Fin n)} {a : Action (Fin n)} (h : TGStep T P a P') :
    tcount P ≤ tcount P'
```
* `Strips11.Bounds.tcount_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_run {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} (h : TGRun T P π Pf)
    : tcount P ≤ tcount Pf
```
* `Strips11.Bounds.tcount_regress_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_regress_le (P : Cfg (Fin n)) (a : Action (Fin n)) : tcount (regress P a) ≤ tcount P
```
* `Strips11.Bounds.stepRel_of_tgStep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepRel_of_tgStep {T : Task (Fin n)} {P P' : Cfg (Fin n)} {a : Action (Fin n)} (h : TGStep T P a P')
    : stepRel T P P'
```
* `Strips11.Bounds.exists_run_of_chain`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_run_of_chain (T : Task (Fin n)) : ∀ (l : List (Cfg (Fin n))) (P : Cfg (Fin n)), l.head? =
    some P → l.IsChain (stepRel T) → ∃ (Q : Cfg (Fin n)) (π : List (Action (Fin n))), TGRun T P π Q ∧
    l.getLast? = some Q ∧ l.length = π.length + 1 | [], P, h, _ =>
```
* `Strips11.Bounds.exists_repeat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_repeat {α : Type*} : ∀ (l : List α), ¬ l.Nodup → ∃ (p : List α) (a : α) (q r : List α), l =
    (p ++ a :: q) ++ a :: r | [], h => absurd List.nodup_nil h | a :: rest, h =>
```
* *`Strips11.Bounds.isChain_splice`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isChain_splice {α : Type*} {R : α → α → Prop} {p : List α} {a : α} {q r : List α} (h : ((p ++ a ::
    q) ++ a :: r).IsChain R) : (p ++ a :: r).IsChain R
```
* `Strips11.Bounds.exists_chain_of_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_chain_of_run {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} (h : TGRun T
    P π Pf) : ∃ l : List (Cfg (Fin n)), l.head? = some P ∧ l.getLast? = some Pf ∧ l.length = π.length +
    1 ∧ l.IsChain (stepRel T)
```
* *`Strips11.Bounds.exists_nodup_chain`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_nodup_chain {α : Type*} {R : α → α → Prop} (l : List α) (h : l.IsChain R) : ∃ l' : List α,
    l'.IsChain R ∧ l'.Nodup ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast?
```
* `Strips11.Bounds.enc_apply_of_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    enc_apply_of_lt {c : ℕ} {P : Cfg (Fin n)} {i : Fin c} (h : (i : ℕ) < (supp P).card) : enc c P i =
    some ((((Finset.equivFin (supp P)).symm ⟨(i : ℕ), h⟩ : ↥(supp P))).val, (P (((Finset.equivFin (supp
    P)).symm ⟨(i : ℕ), h⟩ : ↥(supp P))).val).getD false)
```
* `Strips11.Bounds.exists_enc_index`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_enc_index {c : ℕ} {P : Cfg (Fin n)} {v : Fin n} (hv : v ∈ supp P) (hc : (supp P).card ≤ c) :
    ∃ i : Fin c, enc c P i = some (v, (P v).getD false)
```
* `Strips11.Bounds.enc_ne_of_not_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    enc_ne_of_not_mem {c : ℕ} {P : Cfg (Fin n)} {v : Fin n} (hv : v ∉ supp P) (i : Fin c) (b : Bool) :
    enc c P i ≠ some (v, b)
```
* `Strips11.Bounds.enc_injective`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    enc_injective (c : ℕ) : Function.Injective (fun P : {P : Cfg (Fin n) // tcount P ≤ c} => enc c P.1)
```
* *`Strips11.Bounds.card_cfg_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_cfg_le (c : ℕ) : Fintype.card {P : Cfg (Fin n) // tcount P ≤ c} ≤ (2 * n + 1) ^ c
```
* *`Strips11.Bounds.supp_goalCfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supp_goalCfg (T : Task (Fin n)) (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
    (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') : supp (goalCfg T) = T.goal.image Lit.var
```
* `Strips11.Bounds.tcount_goalCfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_goalCfg (T : Task (Fin n)) (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal
    → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') : tcount (goalCfg T) = T.goal.card
```
* *`Strips11.Bounds.tcount_chain_le_last`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tcount_chain_le_last {T : Task (Fin n)} : ∀ (l : List (Cfg (Fin n))), l.IsChain (stepRel T) → ∀ x ∈
    l, ∀ y, l.getLast? = some y → tcount x ≤ tcount y | [], _, x, hx, y, _ =>
```
* *`Strips11.Bounds.minLen_le_pow_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_pow_goal_card (T : Task (Fin n)) (h : T.Solvable) : minLen T ≤ (2 * n + 1) ^ T.goal.card
```
* *`Strips11.Bounds.run_append`
  * axioms: none
  * statement:

```
    run_append (s : State (Fin n)) (π σ : List (Action (Fin n))) : run s (π ++ σ) = run (run s π) σ
```
* `Strips11.Bounds.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append (T : Task (Fin n)) (s : State (Fin n)) (π σ : List (Action (Fin n))) : T.Valid s (π ++
    σ) ↔ T.Valid s π ∧ T.Valid (run s π) σ
```
* *`Strips11.Bounds.minLen_le_two_pow`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_pow (T : Task (Fin n)) (h : T.Solvable) : minLen T ≤ 2 ^ n
```
* *`Strips11.Bounds.minLen_le_two_n_add_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_n_add_one (T : Task (Fin n)) (h : T.Solvable) (hcard : T.goal.card ≤ 1) : minLen T ≤ 2
    * n + 1
```
* *`Strips11.Bounds.exists_poly_of_goal_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_poly_of_goal_card_le (c : ℕ) : ∃ p : ℕ → ℕ, Witness.IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)),
    T.Solvable → T.goal.card ≤ c → minLen T ≤ p n
```
* *`Strips11.Bounds.inNP_of_goal_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_goal_card_le (c : ℕ) : ∃ q : ℕ → ℕ, Witness.IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)),
    (T.Solvable ∧ T.goal.card ≤ c) ↔ ∃ π : List (Action (Fin n)), π.length ≤ q n ∧ (verifySmall c n T
    π).2 ≤ q n ∧ (verifySmall c n T π).1 = true
```
* *`Strips11.Bounds.plan_length_eq_sum_writes`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_length_eq_sum_writes (π : List (Action (Fin n))) : π.length = ∑ v : Fin n, (π.filter (fun a =>
    a.eff.var = v)).length
```
* `Strips11.Bounds.writes_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_length (π : List (Action (Fin n))) (v : Fin n) : (π.filter (fun a => a.eff.var =
    v)).length ≤ π.length
```
* `Strips11.Bounds.exists_writes_mul_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_writes_mul_ge (π : List (Action (Fin n))) (hn : 0 < n) : ∃ v : Fin n, π.length ≤ n *
    (π.filter (fun a => a.eff.var = v)).length
```
* `Strips11.Bounds.minLen_eq_zero_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_zero_iff (T : Task (Fin n)) : minLen T = 0 ↔ T.Solves [] ∨ ¬ T.Solvable
```
* *`Strips11.Bounds.exists_shorter_of_run_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_shorter_of_run_eq (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π) {k₁ k₂ :
    ℕ} (hlt : k₁ < k₂) (hk : k₂ ≤ π.length) (heq : run T.init (π.take k₁) = run T.init (π.take k₂)) : ∃
    σ : List (Action (Fin n)), T.Solves σ ∧ σ.length < π.length
```
* *`Strips11.Bounds.shortest_plan_no_noop`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    shortest_plan_no_noop (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen :
    π.length = minLen T) : ∀ (i : ℕ) (hi : i < π.length), step (run T.init (π.take i)) π[i] ≠ run T.init
    (π.take i)
```
* `Strips11.Bounds.valid_restrictTask_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_restrictTask_iff (T : Task (Fin n)) (l : Lit (Fin n)) (s : State (Fin n)) (π : List (Action
    (Fin n))) : (restrictTask T l).Valid s π ↔ T.Valid s π
```
* *`Strips11.Bounds.minLen_le_of_repair`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_repair (T : Task (Fin n)) (l : Lit (Fin n)) (_hl : l ∈ T.goal) (k : ℕ) (hrep : ∀ z :
    State (Fin n), (∀ m ∈ T.goal, m ≠ l → z.Sat m) → ∃ τ : List (Action (Fin n)), T.Valid z τ ∧ τ.length
    ≤ k ∧ (run z τ).Sat l ∧ ∀ m ∈ T.goal, m ≠ l → (run z τ).Sat m) : minLen T ≤ minLen (restrictTask T
    l) + k
```
* *`Strips11.Bounds.minLen_le_succ_of_usable_producer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_succ_of_usable_producer (T : Task (Fin n)) (l : Lit (Fin n)) (hl : l ∈ T.goal) (a : Action
    (Fin n)) (ha : a ∈ T.acts) (heff : a.eff = l) (hpre : a.pre ∈ T.goal) (hne : a.pre.var ≠ l.var)
    (hcons : ∀ m ∈ T.goal, m.var = l.var → m = l) : minLen T ≤ minLen (restrictTask T l) + 1
```
* *`Strips11.Bounds.minLen_le_of_GRrep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_GRrep (C : ℕ) (h : GRrep C) (n : ℕ) : ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k →
    T.Solvable → minLen T ≤ C * n * T.goal.card
```
* *`Strips11.Bounds.polyPlans_of_GRrep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_GRrep (C : ℕ) (h : GRrep C) : Witness.PolyPlans
```
* *`Strips11.Bounds.inNP_of_GRrep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_GRrep (C : ℕ) (h : GRrep C) : Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable})
```


### `Strips11/Canonical.lean` (9 theorems)

* `Strips11.Witness.extState_allFalse`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    extState_allFalse (n : ℕ) : extState (allFalse n) = allFalse (n + 1)
```
* `Strips11.Witness.isPoly_shift`
  * axioms: propext, Quot.sound
  * statement:

```
    isPoly_shift {p : ℕ → ℕ} (hp : IsPoly p) : IsPoly (fun m => p (m + 1))
```
* `Strips11.Witness.noFlipZeroTotalBound_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    noFlipZeroTotalBound_of_polyPlans (h : PolyPlans) : ∃ p : ℕ → ℕ, IsPoly p ∧ NoFlipZeroTotalBound p
```
* *`Strips11.Witness.polyPlans_of_noFlipZeroTotalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_noFlipZeroTotalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : NoFlipZeroTotalBound p) :
    PolyPlans
```
* *`Strips11.Witness.polyPlans_iff_noFlipZeroTotalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_noFlipZeroTotalBound : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ NoFlipZeroTotalBound p
```
* *`Strips11.Witness.relocCount_eq_length_canonical`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocCount_eq_length_canonical {T : Task (Fin n)} (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {π :
    List (Action (Fin n))} (hπ : T.Valid T.init π) : relocCount π = π.length
```
* `Strips11.Witness.canonicalRelocBound_of_polyReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    canonicalRelocBound_of_polyReloc (h : PolyReloc) : ∃ q : ℕ → ℕ, IsPoly q ∧ CanonicalRelocBound q
```
* *`Strips11.Witness.polyReloc_of_canonicalRelocBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_canonicalRelocBound {q : ℕ → ℕ} (hq : IsPoly q) (h : CanonicalRelocBound q) : PolyReloc
```
* `Strips11.Witness.polyReloc_iff_canonicalRelocBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_iff_canonicalRelocBound : PolyReloc ↔ ∃ q : ℕ → ℕ, IsPoly q ∧ CanonicalRelocBound q
```


### `Strips11/Cert.lean` (37 theorems)

* `Strips11.Cert.run_append`
  * axioms: none
  * statement:

```
    run_append (s : State V) : ∀ (l₁ l₂ : List (Action V)), run s (l₁ ++ l₂) = run (run s l₁) l₂ | [], _
    => rfl | a :: t, l₂ => run_append (step s a) t l₂ theorem valid_append (T : Task V) (s : State V) :
    ∀ (l₁ l₂ : List (Action V)), T.Valid s (l₁ ++ l₂) ↔ T.Valid s l₁ ∧ T.Valid (run s l₁) l₂ | [], _ =>
    ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ | a :: t, l₂ =>
```
* `Strips11.Cert.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append (T : Task V) (s : State V) : ∀ (l₁ l₂ : List (Action V)), T.Valid s (l₁ ++ l₂) ↔
    T.Valid s l₁ ∧ T.Valid (run s l₁) l₂ | [], _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ | a :: t, l₂
    =>
```
* `Strips11.Cert.valid_singleton`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_singleton (T : Task V) (s : State V) (a : Action V) : T.Valid s [a] ↔ a ∈ T.acts ∧ s.Sat a.pre
```
* `Strips11.Cert.reach_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_init (T : Task V) : Reach T T.init
```
* `Strips11.Cert.reach_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_step {T : Task V} {s : State V} (h : Reach T s) {a : Action V} (ha : a ∈ T.acts) (hp : s.Sat
    a.pre) : Reach T (step s a)
```
* `Strips11.Cert.closed_contains_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    closed_contains_run {T : Task V} {S : Finset (State V)} (hS : Closed T S) : ∀ (s : State V) (π :
    List (Action V)), s ∈ S → T.Valid s π → run s π ∈ S | _, [], hs, _ => hs | s, a :: t, hs, hv =>
```
* `Strips11.Cert.closed_contains_reach`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    closed_contains_reach {T : Task V} {S : Finset (State V)} (hS : Closed T S) : ∀ s, Reach T s → s ∈ S
```
* `Strips11.Cert.closed_sound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    closed_sound {T : Task V} {S : Finset (State V)} (hS : Closed T S) (havoid : ∀ s ∈ S, ∃ l ∈ T.goal,
    ¬ s.Sat l) : ¬ T.Solvable
```
* `Strips11.Cert.mem_blockActs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_blockActs {n : ℕ} {a : Action (Fin n)} : a ∈ blockActs n ↔ a.pre.var ≠ a.eff.var ∧ (a.eff.val =
    false ∨ a.pre.val = false)
```
* `Strips11.Cert.hasFalse_init`
  * axioms: propext, Quot.sound
  * statement:

```
    hasFalse_init {n : ℕ} (hn : 1 ≤ n) : HasFalse (allFalse n)
```
* `Strips11.Cert.hasFalse_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasFalse_step {n : ℕ} {s : State (Fin n)} {a : Action (Fin n)} (ha : a ∈ blockActs n) (hp : s.Sat
    a.pre) (hs : HasFalse s) : HasFalse (step s a)
```
* `Strips11.Cert.allTrue_not_hasFalse`
  * axioms: propext
  * statement:

```
    allTrue_not_hasFalse {n : ℕ} : ¬ HasFalse (allTrue n)
```
* `Strips11.Cert.blockTask_unsolvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockTask_unsolvable {n : ℕ} (hn : 1 ≤ n) : ¬ (blockTask n).Solvable
```
* *`Strips11.Cert.reach_of_finset_len`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_of_finset_len (n : ℕ) : ∀ (J : Finset (Fin n)) (k : Fin n), k ∉ J → ∃ π : List (Action (Fin
    n)), (blockTask n).Valid (allFalse n) π ∧ run (allFalse n) π = (fun v => if v ∈ J then true else
    false) ∧ π.length = J.card
```
* `Strips11.Cert.reach_of_finset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_of_finset (n : ℕ) (J : Finset (Fin n)) (k : Fin n) (hk : k ∉ J) : Reach (blockTask n) (fun v
    => if v ∈ J then true else false)
```
* *`Strips11.Cert.blockTask_reach`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockTask_reach {n : ℕ} {s : State (Fin n)} (hs : s ≠ allTrue n) : Reach (blockTask n) s
```
* `Strips11.Cert.step_ne_allTrue`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_ne_allTrue {n : ℕ} {s : State (Fin n)} {a : Action (Fin n)} (ha : a ∈ blockActs n) (hp : s.Sat
    a.pre) : step s a ≠ allTrue n
```
* `Strips11.Cert.closed_erase_allTrue`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    closed_erase_allTrue {n : ℕ} (hn : 1 ≤ n) : Closed (blockTask n) (Finset.univ.erase (allTrue n))
```
* `Strips11.Cert.card_erase_allTrue`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_erase_allTrue (n : ℕ) : (Finset.univ.erase (allTrue n)).card = 2 ^ n - 1
```
* *`Strips11.Cert.blockTask_certificate_size`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockTask_certificate_size {n : ℕ} (S : Finset (State (Fin n))) (hS : Closed (blockTask n) S) : 2 ^
    n - 1 ≤ S.card
```
* *`Strips11.Cert.blockTask_no_small_certificate`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockTask_no_small_certificate {n : ℕ} (S : Finset (State (Fin n))) (hS : Closed (blockTask n) S)
    (havoid : ∀ s ∈ S, ∃ l ∈ (blockTask n).goal, ¬ s.Sat l) : ¬ (blockTask n).Solvable ∧ 2 ^ n - 1 ≤
    S.card
```
* `Strips11.Cert.card_goal_blockTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_goal_blockTask (n : ℕ) : (blockTask n).goal.card = n
```
* `Strips11.Cert.card_lit_fin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_lit_fin (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n
```
* `Strips11.Cert.card_action_fin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_action_fin (n : ℕ) : Fintype.card (Action (Fin n)) = 4 * n ^ 2
```
* *`Strips11.Cert.card_blockActs_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_blockActs_le (n : ℕ) : (blockActs n).card ≤ 4 * n ^ 2
```
* `Strips11.Cert.exists_other`
  * axioms: propext, Quot.sound
  * statement:

```
    exists_other {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i
```
* *`Strips11.Cert.producible_not_sufficient`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    producible_not_sufficient {n : ℕ} (hn : 2 ≤ n) : ¬ (blockTask n).Solvable ∧ ∀ l ∈ (blockTask
    n).goal, Producible (blockTask n) (allFalse n) l
```
* `Strips11.Cert.barrier_sound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    barrier_sound {T : Task V} {F : Finset (State V)} (h : Barrier T F) : ¬ T.Solvable
```
* *`Strips11.Cert.barrier_blockTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    barrier_blockTask {n : ℕ} (hn : 1 ≤ n) : Barrier (blockTask n) {allTrue n}
```
* *`Strips11.Cert.certificate_formats_separated`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    certificate_formats_separated {n : ℕ} (hn : 1 ≤ n) : Barrier (blockTask n) {allTrue n} ∧ ({allTrue
    n} : Finset (State (Fin n))).card = 1 ∧ ∀ S : Finset (State (Fin n)), Closed (blockTask n) S → (∀ s
    ∈ S, ∃ l ∈ (blockTask n).goal, ¬ s.Sat l) → 2 ^ n - 1 ≤ S.card
```
* `Strips11.Cert.trueCount_step_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    trueCount_step_le {n : ℕ} (s : State (Fin n)) (a : Action (Fin n)) : trueCount (step s a) ≤
    trueCount s + 1
```
* `Strips11.Cert.trueCount_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    trueCount_run_le {n : ℕ} (π : List (Action (Fin n))) (s : State (Fin n)) : trueCount (run s π) ≤
    trueCount s + π.length
```
* `Strips11.Cert.valid_congr_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_congr_acts {T T' : Task V} (h : T.acts = T'.acts) (s : State V) : ∀ π : List (Action V),
    T.Valid s π ↔ T'.Valid s π | [] =>
```
* `Strips11.Cert.reach_blockTaskP_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_blockTaskP_iff {n : ℕ} {s : State (Fin n)} : Reach (blockTaskP n) s ↔ Reach (blockTask n) s
```
* `Strips11.Cert.blockTaskP_plan`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockTaskP_plan {n : ℕ} (hn : 1 ≤ n) : ∃ π : List (Action (Fin n)), (blockTaskP n).Solves π ∧
    π.length = n - 1
```
* `Strips11.Cert.blockTaskP_plan_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockTaskP_plan_length {n : ℕ} (hn : 1 ≤ n) {π : List (Action (Fin n))} (h : (blockTaskP n).Solves
    π) : n - 1 ≤ π.length
```
* *`Strips11.Cert.plan_shorter_than_reachability`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_shorter_than_reachability {n : ℕ} (hn : 1 ≤ n) : (∃ π : List (Action (Fin n)), (blockTaskP
    n).Solves π ∧ π.length = n - 1) ∧ (∀ π : List (Action (Fin n)), (blockTaskP n).Solves π → n - 1 ≤
    π.length) ∧ (∀ S : Finset (State (Fin n)), Closed (blockTask n) S → (∀ s ∈ S, ∃ l ∈ (blockTask
    n).goal, ¬ s.Sat l) → 2 ^ n - 1 ≤ S.card)
```


### `Strips11/Cert6Two.lean` (17 theorems)

* `Strips11.Cert6Two.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 6)) : encv s < 64
```
* `Strips11.Cert6Two.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 21
```
* `Strips11.Cert6Two.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Cert6Two.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Cert6Two.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Cert6Two.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Cert6Two.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 21
```
* `Strips11.Cert6Two.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Cert6Two.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 21
```
* `Strips11.Cert6Two.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 21 ≤ minLen T
```
* `Strips11.Cert6Two.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 21
```
* `Strips11.Cert6Two.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 2
```
* `Strips11.Cert6Two.T_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_n : Fintype.card (Fin 6) = 6
```
* `Strips11.Cert6Two.T_gt_half_square`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_gt_half_square : minLen T > 6 * 6 / 2
```
* `Strips11.Cert6Two.T_gt_three_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_gt_three_n : minLen T > 3 * 6
```
* *`Strips11.Cert6Two.refute_two_goal_linear`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    refute_two_goal_linear : ¬ (∀ (m : ℕ) (T : Task (Fin m)), T.Solvable → T.goal.card = 2 → minLen T ≤
    3 * m)
```
* *`Strips11.Cert6Two.refute_two_goal_half_square`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    refute_two_goal_half_square : ¬ (∀ (T : Task (Fin 6)), T.Solvable → T.goal.card = 2 → 2 * minLen T ≤
    6 * 6)
```


### `Strips11/Cert8Two.lean` (15 theorems)

* `Strips11.Cert8Two.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.Cert8Two.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 27
```
* `Strips11.Cert8Two.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Cert8Two.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Cert8Two.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Cert8Two.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Cert8Two.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 27
```
* `Strips11.Cert8Two.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Cert8Two.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 27
```
* `Strips11.Cert8Two.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 27 ≤ minLen T
```
* `Strips11.Cert8Two.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 27
```
* `Strips11.Cert8Two.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 2
```
* `Strips11.Cert8Two.T_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_n : Fintype.card (Fin 8) = 8
```
* `Strips11.Cert8Two.T_gt_three_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_gt_three_n : minLen T > 3 * 8
```
* *`Strips11.Cert8Two.refute_two_goal_linear`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    refute_two_goal_linear : ¬ (∀ (m : ℕ) (T : Task (Fin m)), T.Solvable → T.goal.card = 2 → minLen T ≤
    3 * m)
```


### `Strips11/Cert8b.lean` (12 theorems)

* `Strips11.Cert8b.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.Cert8b.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 59
```
* `Strips11.Cert8b.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Cert8b.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Cert8b.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Cert8b.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Cert8b.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 59
```
* `Strips11.Cert8b.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Cert8b.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 59
```
* `Strips11.Cert8b.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 59 ≤ minLen T
```
* *`Strips11.Cert8b.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 59
```
* `Strips11.Cert8b.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 8
```


### `Strips11/CertChain.lean` (10 theorems)

* `Strips11.M1Cert.valid_of_applies`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_applies {T : Task V} {s : State V} {π : List (Action V)} (ha : ∀ a ∈ π, a ∈ T.acts) (h :
    Applies s π) : T.Valid s π
```
* `Strips11.M1Cert.applies_of_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    applies_of_valid {T : Task V} {s : State V} {π : List (Action V)} (h : T.Valid s π) : Applies s π
```
* *`Strips11.M1Cert.cert_sound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cert_sound {T : Task V} {P R : Cfg V} {π : List (Action V)} (h : CertChain T P π R) : ∀ s : State V,
    R.agrees s → ∃ s0 : State V, P.agrees s0 ∧ T.Valid s0 π ∧ run s0 π = s
```
* *`Strips11.M1Cert.cert_complete`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cert_complete {T : Task V} {s0 : State V} {π : List (Action V)} (h : T.Valid s0 π) : ∃ R : Cfg V,
    CertChain T (fun v => some (s0 v)) π R ∧ R.agrees (run s0 π)
```
* *`Strips11.M1Cert.solve_of_cert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solve_of_cert {T : Task V} {π : List (Action V)} {P : Cfg V} (hc : CertChain T (fun v => some
    (T.init v)) π P) (hg : MeetsGoal T P) : T.Solves π
```
* *`Strips11.M1Cert.cert_of_solve`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cert_of_solve {T : Task V} {π : List (Action V)} (h : T.Solves π) : ∃ P : Cfg V, CertChain T (fun v
    => some (T.init v)) π P ∧ MeetsGoal T P
```
* *`Strips11.M1Cert.minLen_le_certMinLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_certMinLen (T : Task V) : SumTask.minLen T ≤ certMinLen T
```
* `Strips11.M1Cert.certMinLen_le_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    certMinLen_le_minLen (T : Task V) : certMinLen T ≤ SumTask.minLen T
```
* *`Strips11.M1Cert.minLen_eq_certMinLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_certMinLen (T : Task V) : SumTask.minLen T = certMinLen T
```
* *`Strips11.M1Cert.polyCert_iff_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyCert_iff_polyPlans : PolyCert ↔ Witness.PolyPlans
```


### `Strips11/ChainFamily.lean` (17 theorems)

* `Strips11.Witness.nxt_val_of_ne`
  * axioms: propext, Quot.sound
  * statement:

```
    nxt_val_of_ne {m : ℕ} {i : Fin (m+1)} (h : i.val ≠ m) : (nxt m i).val = i.val + 1
```
* `Strips11.Witness.nxt_val_of_eq`
  * axioms: propext, Quot.sound
  * statement:

```
    nxt_val_of_eq {m : ℕ} {i : Fin (m+1)} (h : i.val = m) : (nxt m i).val = 0
```
* `Strips11.Witness.mem_chainTask_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_chainTask_acts {m : ℕ} {a : Action (Fin (m+1))} : a ∈ (chainTask m).acts ↔ ∃ i : Fin (m+1),
    chainAct m i = a
```
* `Strips11.Witness.chainAct_apply`
  * axioms: propext, Quot.sound
  * statement:

```
    chainAct_apply (m : ℕ) (i : Fin (m+1)) : chainAct m i = ⟨(⟨⟨i.val, i.isLt⟩, decide (i.val = 0)⟩ :
    Lit (Fin (m+1))), (⟨nxt m i, false⟩ : Lit (Fin (m+1)))⟩
```
* `Strips11.Witness.lit_false_eq`
  * axioms: none
  * statement:

```
    lit_false_eq {v w : Fin (m+1)} (h : v = w) : (⟨v, false⟩ : Lit (Fin (m+1))) = ⟨w, false⟩
```
* `Strips11.Witness.chainTask_seed`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_seed (m : ℕ) : (⟨⟨0, Nat.succ_pos m⟩, true⟩ : Lit (Fin (m+1))) ∈ reachSet (chainTask m)
    (chainTask m).init 0
```
* `Strips11.Witness.chainTask_reach_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_reach_aux (m : ℕ) : ∀ (j : ℕ) (_h1 : 1 ≤ j) (hj : j ≤ m), (⟨⟨j, Nat.lt_succ_of_le hj⟩,
    false⟩ : Lit (Fin (m+1))) ∈ reachSet (chainTask m) (chainTask m).init j
```
* `Strips11.Witness.chainTask_reach_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_reach_goal (m : ℕ) : (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) ∈ reachSet
    (chainTask m) (chainTask m).init (m + 1)
```
* *`Strips11.Witness.chainTask_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_solvable (m : ℕ) : (chainTask m).Solvable
```
* `Strips11.Witness.chainRho_true`
  * axioms: none
  * statement:

```
    chainRho_true (m : ℕ) (v : Fin (m+1)) : chainRho m (⟨v, true⟩ : Lit (Fin (m+1))) = 0
```
* `Strips11.Witness.chainRho_goal`
  * axioms: propext
  * statement:

```
    chainRho_goal (m : ℕ) : chainRho m (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) = m + 1
```
* `Strips11.Witness.chainRho_false`
  * axioms: none
  * statement:

```
    chainRho_false (m : ℕ) (v : Fin (m+1)) : chainRho m (⟨v, false⟩ : Lit (Fin (m+1))) = if v.val = 0
    then m + 1 else v.val
```
* `Strips11.Witness.chainRho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainRho_init (m : ℕ) : ∀ l : Lit (Fin (m+1)), (chainTask m).init.Sat l → chainRho m l = 0
```
* `Strips11.Witness.chainRho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainRho_step (m : ℕ) : ∀ a ∈ (chainTask m).acts, chainRho m a.eff ≤ chainRho m a.pre + 1
```
* *`Strips11.Witness.chainTask_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_minLen (m : ℕ) : minLen (chainTask m) = m + 1
```
* `Strips11.Witness.chainTask_effectsDetermined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_effectsDetermined (m : ℕ) : DetEffect.EffectsDetermined (chainTask m)
```
* `Strips11.Witness.chainTask_detEffect`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask_detEffect (m : ℕ) : minLen (chainTask m) ≤ m + 1
```


### `Strips11/ChainNoWaste.lean` (20 theorems)

* `Strips11.M8Chain.agreeOff_refl`
  * axioms: none
  * statement:

```
    agreeOff_refl (v : Fin n) (s : State (Fin n)) : AgreeOff v s s
```
* `Strips11.M8Chain.agreeOff_symm`
  * axioms: none
  * statement:

```
    agreeOff_symm {v : Fin n} {s s' : State (Fin n)} (h : AgreeOff v s s') : AgreeOff v s' s
```
* `Strips11.M8Chain.agreeOff_step`
  * axioms: propext
  * statement:

```
    agreeOff_step {v : Fin n} {s s' : State (Fin n)} (h : AgreeOff v s s') (a : Action (Fin n)) :
    AgreeOff v (step s a) (step s' a)
```
* `Strips11.M8Chain.step_congr`
  * axioms: propext, Quot.sound
  * statement:

```
    step_congr {v : Fin n} {s s' : State (Fin n)} (h : AgreeOff v s s') {a : Action (Fin n)} (ha :
    a.eff.var = v) : step s a = step s' a
```
* `Strips11.M8Chain.agreeOff_run`
  * axioms: propext
  * statement:

```
    agreeOff_run {v : Fin n} : ∀ (σ : List (Action (Fin n))) {s s' : State (Fin n)}, AgreeOff v s s' →
    AgreeOff v (run s σ) (run s' σ) | [], s, s', h => h | a :: t, s, s', h => agreeOff_run t
    (agreeOff_step h a) /-- No element of the list reads `v` (its precondition is on another variable).
    -/ def NoReadIn (v : Fin n) (l : List (Action (Fin n))) : Prop
```
* `Strips11.M8Chain.noReadIn_append`
  * axioms: propext
  * statement:

```
    noReadIn_append {v : Fin n} {l1 l2 : List (Action (Fin n))} : NoReadIn v (l1 ++ l2) ↔ NoReadIn v l1
    ∧ NoReadIn v l2
```
* `Strips11.M8Chain.noWriteIn_append`
  * axioms: propext
  * statement:

```
    noWriteIn_append {v : Fin n} {l1 l2 : List (Action (Fin n))} : NoWriteIn v (l1 ++ l2) ↔ NoWriteIn v
    l1 ∧ NoWriteIn v l2
```
* `Strips11.M8Chain.valid_of_agree`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_agree {T : Task (Fin n)} {v : Fin n} (σ : List (Action (Fin n))) {s s' : State (Fin n)}
    (hag : AgreeOff v s s') (hpre : NoReadIn v σ) (h : T.Valid s σ) : T.Valid s' σ
```
* `Strips11.M8Chain.valid_shift`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_shift {T : Task (Fin n)} {v : Fin n} : ∀ (mu : List (Action (Fin n))) (b : Action (Fin n))
    (rho : List (Action (Fin n))) {s s' : State (Fin n)}, AgreeOff v s s' → NoReadIn v mu → b.pre.var ≠
    v → b.eff.var = v → T.Valid s (mu ++ b :: rho) → T.Valid s' (mu ++ b :: rho) | [], b, rho, s, s',
    hag, _, hbpre, hbeff, h =>
```
* `Strips11.M8Chain.run_shift`
  * axioms: propext, Quot.sound
  * statement:

```
    run_shift {v : Fin n} : ∀ (mu : List (Action (Fin n))) (b : Action (Fin n)) (rho : List (Action (Fin
    n))) {s s' : State (Fin n)}, AgreeOff v s s' → NoWriteIn v mu → b.eff.var = v → run s (mu ++ b ::
    rho) = run s' (mu ++ b :: rho) | [], b, rho, s, s', hag, _, hbeff =>
```
* `Strips11.M8Chain.exists_split_first`
  * axioms: propext, Quot.sound
  * statement:

```
    exists_split_first (p : Action (Fin n) → Prop) [DecidablePred p] (l : List (Action (Fin n))) : (∃ mu
    b nu, l = mu ++ b :: nu ∧ (∀ x ∈ mu, ¬ p x) ∧ p b) ∨ (∀ x ∈ l, ¬ p x)
```
* `Strips11.M8Chain.run_apply_of_nowrite`
  * axioms: propext
  * statement:

```
    run_apply_of_nowrite {v : Fin n} : ∀ (σ : List (Action (Fin n))) (s : State (Fin n)), NoWriteIn v σ
    → run s σ v = s v | [], s, _ => rfl | a :: t, s, h =>
```
* *`Strips11.M8Chain.exists_shorter_of_gap`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_shorter_of_gap {T : Task (Fin n)} {v : Fin n} {al mu nu : List (Action (Fin n))} {a b :
    Action (Fin n)} (hpi : T.Solves (al ++ a :: (mu ++ b :: nu))) (hav : a.eff.var = v) (hbv : b.eff.var
    = v) (hmur : NoReadIn v mu) (hmow : NoWriteIn v mu) (hbr : b.pre.var ≠ v) : ∃ sigma : List (Action
    (Fin n)), T.Solves sigma ∧ sigma.length < (al ++ a :: (mu ++ b :: nu)).length
```
* `Strips11.M8Chain.noWriteIn_left`
  * axioms: none
  * statement:

```
    noWriteIn_left {v : Fin n} {l1 l2 : List (Action (Fin n))} (h : NoWriteIn v (l1 ++ l2)) : NoWriteIn
    v l1
```
* `Strips11.M8Chain.noReadIn_left`
  * axioms: none
  * statement:

```
    noReadIn_left {v : Fin n} {l1 l2 : List (Action (Fin n))} (h : NoReadIn v (l1 ++ l2)) : NoReadIn v
    l1
```
* *`Strips11.M8Chain.exists_shorter_of_notgoallit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_shorter_of_notgoallit {T : Task (Fin n)} {v : Fin n} {al rho : List (Action (Fin n))} {a :
    Action (Fin n)} (hpi : T.Solves (al ++ a :: rho)) (hav : a.eff.var = v) (hnoread : NoReadIn v rho)
    (hgoalv : ∀ c : Bool, (⟨v, c⟩ : Lit (Fin n)) ∉ T.goal) : ∃ sigma : List (Action (Fin n)), T.Solves
    sigma ∧ sigma.length < (al ++ a :: rho).length
```
* *`Strips11.M8Chain.nowaste`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nowaste {T : Task (Fin n)} {al rho : List (Action (Fin n))} {a : Action (Fin n)} (hpi : T.Solves (al
    ++ a :: rho)) (hlen : (al ++ a :: rho).length = minLen T) : (∃ mu b nu, rho = mu ++ b :: nu ∧
    NoWriteIn a.eff.var mu ∧ b.pre.var = a.eff.var) ∨ (NoReadIn a.eff.var rho ∧ a.eff ∈ T.goal)
```
* `Strips11.M8Chain.take_append_getElem_drop`
  * axioms: none
  * statement:

```
    take_append_getElem_drop {pi : List (Action (Fin n))} {i : ℕ} (hi : i < pi.length) : pi = pi.take i
    ++ pi[i] :: pi.drop (i + 1)
```
* *`Strips11.M8Chain.nowaste_at`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nowaste_at {T : Task (Fin n)} {pi : List (Action (Fin n))} (hpi : T.Solves pi) (hlen : pi.length =
    minLen T) {i : ℕ} (hi : i < pi.length) : (∃ mu b nu, pi.drop (i + 1) = mu ++ b :: nu ∧ NoWriteIn
    pi[i].eff.var mu ∧ b.pre.var = pi[i].eff.var) ∨ (NoReadIn pi[i].eff.var (pi.drop (i + 1)) ∧
    pi[i].eff ∈ T.goal)
```
* *`Strips11.M8Chain.no_later_write_of_unread`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_later_write_of_unread {T : Task (Fin n)} {pi : List (Action (Fin n))} (hpi : T.Solves pi) (hlen :
    pi.length = minLen T) {i : ℕ} (hi : i < pi.length) : NoReadIn pi[i].eff.var (pi.drop (i + 1)) →
    NoWriteIn pi[i].eff.var (pi.drop (i + 1))
```


### `Strips11/ClassWitness.lean` (10 theorems)

* *`Strips11.Witness.chainTask2_isRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_isRank : IsRank chainTask2 chainRank2
```
* `Strips11.Witness.chainTask2_rank_lt`
  * axioms: propext
  * statement:

```
    chainTask2_rank_lt (l : Lit (Fin 2)) : chainRank2 l < 2 * 2
```
* `Strips11.Witness.chainTask2_plan_le_two_n_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_plan_le_two_n_sq : ∃ π : List (Action (Fin 2)), chainTask2.Solves π ∧ π.length ≤ 2 * 2 ^
    2
```
* *`Strips11.Witness.chainTask2_effectsDetermined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_effectsDetermined : DetEffect.EffectsDetermined chainTask2
```
* `Strips11.Witness.chainTask2_detEffect_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_detEffect_bound : minLen chainTask2 ≤ 2 ∧ minLen chainTask2 = 2
```
* `Strips11.Witness.chainTask2_copyRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_copyRank : ∀ a ∈ chainTask2.acts, a.pre.var ≠ a.eff.var → chainRank2 a.eff < chainRank2
    a.pre
```
* `Strips11.Witness.flipTask_selfFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipTask_selfFlip : ∀ a ∈ flipTask.acts, a.pre.var = a.eff.var
```
* `Strips11.Witness.flipTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipTask_solves : flipTask.Solves [⟨(⟨0, true⟩ : Lit (Fin 1)), (⟨0, false⟩ : Lit (Fin 1))⟩]
```
* *`Strips11.Witness.flipTask_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipTask_minLen : minLen flipTask = 1
```
* `Strips11.Witness.flipTask_le_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipTask_le_card : minLen flipTask ≤ 1
```


### `Strips11/Condensation.lean` (16 theorems)

* `Strips11.M6.arc_def`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    arc_def {T : Task V} {l l' : Lit V} : Arc T l l' ↔ ∃ a ∈ T.acts, a.pre.var = l.var ∧ a.pre.val =
    l.val ∧ a.eff.var = l'.var ∧ a.eff.val = l'.val
```
* `Strips11.M6.reach_single`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_single {T : Task V} {l l' : Lit V} (h : Arc T l l') : Reach T l l'
```
* `Strips11.M6.reach_refl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_refl {T : Task V} (l : Lit V) : Reach T l l
```
* `Strips11.M6.reach_trans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_trans {T : Task V} {l m l' : Lit V} (h : Reach T l m) (h2 : Reach T m l') : Reach T l l'
```
* `Strips11.M6.fresh_notin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fresh_notin (L : LConf V) : LConf.fresh L ∉ LConf.labels L
```
* `Strips11.M6.nxtMove_cases`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtMove_cases {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ} (hb : L a.pre.var = some (b, t0)) {v
    : V} {c : Bool} {t : ℕ} (hv : LConf.nxtMove L a v = some (c, t)) : (v = a.eff.var ∧ a.eff.val = c ∧
    t0 = t) ∨ (v ≠ a.eff.var ∧ v ≠ a.pre.var ∧ L v = some (c, t))
```
* `Strips11.M6.nxtSplit_cases`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtSplit_cases {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ} (hb : L a.pre.var = some (b, t0)) {v
    : V} {c : Bool} {t : ℕ} (hv : LConf.nxtSplit L a v = some (c, t)) : (v = a.eff.var ∧ a.eff.val = c ∧
    LConf.fresh L = t) ∨ (v ≠ a.eff.var ∧ L v = some (c, t))
```
* `Strips11.M6.distinct_nxtMove`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    distinct_nxtMove {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ} (hd : Distinct L) (hb : L
    a.pre.var = some (b, t0)) : Distinct (LConf.nxtMove L a)
```
* `Strips11.M6.distinct_nxtSplit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    distinct_nxtSplit {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ} (hd : Distinct L) (hb : L
    a.pre.var = some (b, t0)) : Distinct (LConf.nxtSplit L a)
```
* `Strips11.M6.distinct_nxt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    distinct_nxt {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) (hd :
    Distinct L) : Distinct (LConf.nxt L a sp)
```
* `Strips11.M6.distinct_lfinal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    distinct_lfinal (T : Task V) (s : Script V) (L : LConf V) (h : RunOk T L s) (hd : Distinct L) :
    Distinct (lfinal L s)
```
* `Strips11.M6.step_tok`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_tok {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) (hd : Distinct
    L) {v w : V} {c c' : Bool} {t : ℕ} (h1 : L v = some (c, t)) (h2 : LConf.nxt L a sp w = some (c', t))
    : (w = v ∧ c' = c) ∨ Arc T ⟨v, c⟩ ⟨w, c'⟩
```
* *`Strips11.M6.run_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run_mono (T : Task V) : ∀ (s : Script V) (L : LConf V), RunOk T L s → Distinct L → ∀ {v w : V} {c c'
    : Bool} {t : ℕ}, L v = some (c, t) → lfinal L s w = some (c', t) → (w = v ∧ c' = c) ∨ Reach T ⟨v, c⟩
    ⟨w, c'⟩
```
* *`Strips11.M6.lfinal_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lfinal_append (L : LConf V) (s1 : Script V) : ∀ s2 : Script V, lfinal L (s1 ++ s2) = lfinal (lfinal
    L s1) s2
```
* `Strips11.M6.runOk_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_append (T : Task V) (s1 s2 : Script V) (L : LConf V) (h : RunOk T L (s1 ++ s2)) : RunOk T L s1
    ∧ RunOk T (lfinal L s1) s2
```
* *`Strips11.M6.repeated_literal_confined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repeated_literal_confined (T : Task V) (s1 s2 : Script V) (L : LConf V) (hrun : RunOk T L (s1 ++
    s2)) (hd : Distinct L) {v w : V} {c c' : Bool} {t : ℕ} (h1 : L v = some (c, t)) (hend : lfinal L (s1
    ++ s2) v = some (c, t)) (hmid : lfinal L s1 w = some (c', t)) : Reach T ⟨v, c⟩ ⟨w, c'⟩ ∧ Reach T ⟨w,
    c'⟩ ⟨v, c⟩
```


### `Strips11/CopyCore.lean` (21 theorems)

* `Strips11.CopyCore.crk_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    crk_le {S : Finset (Fin n)} {ρ : Fin n → ℕ} (hρ : ∀ v, v ∉ S → ρ v < n) (l : Lit (Fin n)) : crk S ρ
    l ≤ 2 * n
```
* `Strips11.CopyCore.crk_core`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    crk_core {S : Finset (Fin n)} {ρ : Fin n → ℕ} {l : Lit (Fin n)} (h : l.var ∈ S) : crk S ρ l = 2 * n
```
* `Strips11.CopyCore.crk_out`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    crk_out {S : Finset (Fin n)} {ρ : Fin n → ℕ} {l : Lit (Fin n)} (h : l.var ∉ S) : crk S ρ l = 2 * (ρ
    l.var)
```
* `Strips11.CopyCore.nSB_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nSB_spec (S : Finset (Fin n)) (a : Action (Fin n)) : ((if nSB S a then 1 else 0 : ℕ)) = (if
    a.eff.var ∈ S then 0 else 1)
```
* *`Strips11.CopyCore.pot_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_step (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ v, v ∉ S → ρ v < n) (h1 : ∀
    a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S) (h2 : ∀ a ∈ T.acts, a.pre.var =
    a.eff.var → a.eff.var ∈ S) (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S
    → ρ a.eff.var < ρ a.pre.var) {P P' : Cfg (Fin n)} {a : Action (Fin n)} (h : TGStep T P a P') :
    Witness.pot (crk S ρ) (2 * n) P' + (if a.eff.var ∈ S then 0 else 1) ≤ Witness.pot (crk S ρ) (2 * n)
    P
```
* *`Strips11.CopyCore.tgRun_pot`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgRun_pot (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ v, v ∉ S → ρ v < n) (h1 :
    ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S) (h2 : ∀ a ∈ T.acts, a.pre.var =
    a.eff.var → a.eff.var ∈ S) (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S
    → ρ a.eff.var < ρ a.pre.var) {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} (hrun : TGRun T P π
    Pf) : Witness.pot (crk S ρ) (2 * n) Pf + π.countP (nSB S) ≤ Witness.pot (crk S ρ) (2 * n) P
```
* `Strips11.CopyCore.filter_len_congr`
  * axioms: propext
  * statement:

```
    filter_len_congr {α : Type*} {p q : α → Bool} (h : ∀ a, p a = q a) : ∀ (l : List α), (l.filter
    p).length = (l.filter q).length | [] => rfl | a :: t =>
```
* `Strips11.CopyCore.countP_eq_filter_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countP_eq_filter_length (S : Finset (Fin n)) (π : List (Action (Fin n))) : π.countP (nSB S) =
    (π.filter (fun a => a.eff.var ∉ S)).length
```
* `Strips11.CopyCore.filter_sdiff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    filter_sdiff (S : Finset (Fin n)) (π : List (Action (Fin n))) : π.filter (fun a => a.eff.var ∈
    (Finset.univ \ S)) = π.filter (fun a => a.eff.var ∉ S)
```
* *`Strips11.CopyCore.exists_plan_length_le_of_copyCore`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_of_copyCore (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ v,
    v ∉ S → ρ v < n) (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S) (h2 : ∀
    a ∈ T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S) (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var →
    a.eff.var ∉ S → a.pre.var ∉ S → ρ a.eff.var < ρ a.pre.var) (hT : T.Solvable) : ∃ π : List (Action
    (Fin n)), T.Solves π ∧ π.length + 1 ≤ (2 * n ^ 2 + 1) * 2 ^ S.card
```
* *`Strips11.CopyCore.minLen_le_of_copyCore`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_copyCore (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ v, v ∉ S → ρ v
    < n) (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S) (h2 : ∀ a ∈ T.acts,
    a.pre.var = a.eff.var → a.eff.var ∈ S) (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S →
    a.pre.var ∉ S → ρ a.eff.var < ρ a.pre.var) (hT : T.Solvable) : Witness.minLen T + 1 ≤ (2 * n ^ 2 +
    1) * 2 ^ S.card
```
* *`Strips11.CopyCore.exists_plan_length_le_of_varRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_of_varRank (T : Task (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ v, ρ v < n) (h3 : ∀ a ∈
    T.acts, ρ a.eff.var < ρ a.pre.var) (hT : T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves π ∧
    π.length + 1 ≤ 2 * n ^ 2 + 1
```
* *`Strips11.CopyCore.minLen_le_cubic_of_core`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_cubic_of_core (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ v, v ∉ S → ρ
    v < n) (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S) (h2 : ∀ a ∈
    T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S) (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var
    ∉ S → a.pre.var ∉ S → ρ a.eff.var < ρ a.pre.var) (hcard : 2 ^ S.card ≤ n + 1) (hT : T.Solvable) :
    Witness.minLen T + 1 ≤ (2 * n ^ 2 + 1) * (n + 1)
```
* `Strips11.CopyCore.exTask_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_acts : exTask.acts = [(⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 3)), ⟨⟨1, true⟩, ⟨0, true⟩⟩, ⟨⟨1,
    true⟩, ⟨2, true⟩⟩].toFinset
```
* `Strips11.CopyCore.exTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_solves : exTask.Solves [(⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 3)), ⟨⟨1, true⟩, ⟨2, true⟩⟩]
```
* `Strips11.CopyCore.exTask_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_solvable : exTask.Solvable
```
* `Strips11.CopyCore.exTask_core`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_core : ∀ a ∈ exTask.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ ({0, 1} : Finset (Fin 3)) →
    a.pre.var ∈ ({0, 1} : Finset (Fin 3))
```
* `Strips11.CopyCore.exTask_flips`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_flips : ∀ a ∈ exTask.acts, a.pre.var = a.eff.var → a.eff.var ∈ ({0, 1} : Finset (Fin 3))
```
* `Strips11.CopyCore.exTask_rank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_rank : ∀ a ∈ exTask.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ ({0, 1} : Finset (Fin 3)) →
    a.pre.var ∉ ({0, 1} : Finset (Fin 3)) → (fun _ => 0 : Fin 3 → ℕ) a.eff.var < (fun _ => 0 : Fin 3 →
    ℕ) a.pre.var
```
* *`Strips11.CopyCore.exTask_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_bound : Witness.minLen exTask + 1 ≤ (2 * 3 ^ 2 + 1) * 2 ^ ({0, 1} : Finset (Fin 3)).card
```
* `Strips11.CopyCore.exTask_not_copyRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_not_copyRank : ¬ ∃ rk : Lit (Fin 3) → ℕ, ∀ a ∈ exTask.acts, a.pre.var ≠ a.eff.var → rk a.eff
    < rk a.pre
```


### `Strips11/CoreComm.lean` (7 theorems)

* `Strips11.M13Core.set_comm`
  * axioms: propext, Quot.sound
  * statement:

```
    set_comm (s : State V) (l l' : Lit V) (h : l.var ≠ l'.var) : (s.set l).set l' = (s.set l').set l
```
* `Strips11.M13Core.step_comm`
  * axioms: propext, Quot.sound
  * statement:

```
    step_comm (s : State V) (a b : Action V) (h : a.eff.var ≠ b.eff.var) : step (step s a) b = step
    (step s b) a
```
* `Strips11.M13Core.sat_step_other`
  * axioms: none
  * statement:

```
    sat_step_other (s : State V) (a : Action V) (l : Lit V) (h : a.eff.var ≠ l.var) : (step s a).Sat l ↔
    s.Sat l
```
* `Strips11.M13Core.indep_symm`
  * axioms: none
  * statement:

```
    indep_symm {a b : Action V} (h : Indep a b) : Indep b a
```
* `Strips11.M13Core.run_swap`
  * axioms: propext, Quot.sound
  * statement:

```
    run_swap (s : State V) (a b : Action V) (h : Indep a b) (t : List (Action V)) : run s (a :: b :: t)
    = run s (b :: a :: t)
```
* `Strips11.M13Core.valid_swap`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_swap (T : Task V) (s : State V) (a b : Action V) (h : Indep a b) (t : List (Action V)) :
    T.Valid s (a :: b :: t) → T.Valid s (b :: a :: t)
```
* `Strips11.M13Core.solves_swap`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_swap (T : Task V) (a b : Action V) (h : Indep a b) (t : List (Action V)) (hs : T.Solves (a ::
    b :: t)) : T.Solves (b :: a :: t)
```


### `Strips11/Cost.lean` (10 theorems)

* `Strips11.Witness.IsPoly.const`
  * axioms: propext
  * statement:

```
    const (C : ℕ) : IsPoly (fun _ => C)
```
* `Strips11.Witness.IsPoly.add`
  * axioms: propext, Quot.sound
  * statement:

```
    add {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f + g)
```
* `Strips11.Witness.IsPoly.mul_linear`
  * axioms: propext, Quot.sound
  * statement:

```
    mul_linear {f : ℕ → ℕ} (hf : IsPoly f) : IsPoly (fun m => (f m + 1) * (2 * m + 2) + 1)
```
* *`Strips11.Witness.polyPlans_iff_polyRuns`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_polyRuns : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)),
    T.Solvable → ∃ (π : List (Action (Fin n))) (P₀ Pf : Cfg (Fin n)), P₀.agrees T.init ∧ TGRun T P₀ π Pf
    ∧ IsGoal T Pf ∧ π.length ≤ p n
```
* `Strips11.Witness.goal_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_card_le (n : ℕ) (T : Task (Fin n)) : T.goal.card ≤ 2 * n
```
* *`Strips11.Witness.verifyFrom_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    verifyFrom_spec (n : ℕ) (T : Task (Fin n)) : ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
    (verifyFrom n T s π).1 = true ↔ T.Valid s π ∧ ∀ l ∈ T.goal, (run s π).Sat l
```
* *`Strips11.Witness.verify_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    verify_spec (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) : (verify n T π).1 = true ↔
    T.Solves π
```
* *`Strips11.Witness.verifyFrom_cost`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    verifyFrom_cost (n : ℕ) (T : Task (Fin n)) : ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
    (verifyFrom n T s π).2 ≤ (π.length + 1) * (2 * n + 2)
```
* *`Strips11.Witness.verify_cost`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    verify_cost (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) : (verify n T π).2 ≤ (π.length +
    1) * (2 * n + 2)
```
* *`Strips11.Witness.inNP_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_polyPlans (h : PolyPlans) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```


### `Strips11/CountA3.lean` (21 theorems)

* `Strips11.A3Count.fresh_gt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fresh_gt [Fintype V] (L : LConf V) {t : ℕ} (ht : t ∈ LConf.labels L) : t < LConf.fresh L
```
* `Strips11.A3Count.fresh_not_mem_labels`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fresh_not_mem_labels [Fintype V] (L : LConf V) : LConf.fresh L ∉ LConf.labels L
```
* `Strips11.A3Count.nsplit_nil`
  * axioms: none
  * statement:

```
    nsplit_nil : nsplit ([] : Script V) = 0
```
* `Strips11.A3Count.nsplit_cons_true`
  * axioms: propext
  * statement:

```
    nsplit_cons_true (a : Action V) (rest : Script V) : nsplit ((a, true) :: rest) = 1 + nsplit rest
```
* `Strips11.A3Count.nsplit_cons_false`
  * axioms: propext
  * statement:

```
    nsplit_cons_false (a : Action V) (rest : Script V) : nsplit ((a, false) :: rest) = nsplit rest
```
* `Strips11.A3Count.nsplit_le_length`
  * axioms: propext, Quot.sound
  * statement:

```
    nsplit_le_length (s : Script V) : nsplit s ≤ s.length
```
* `Strips11.A3Count.labels_lfinal_card_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    labels_lfinal_card_ge [Fintype V] (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (LConf.labels L).card + nsplit s ≤ (LConf.labels (lfinal L s)).card
```
* `Strips11.A3Count.pairs_lfinal_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_lfinal_subset_pairsAll [Fintype V] (L : LConf V) (s : Script V) : LConf.pairs (lfinal L s) ⊆
    pairsAll L s
```
* *`Strips11.A3Count.nsplit_add_labels_le_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nsplit_add_labels_le_pairsAll [Fintype V] (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L
    s) : nsplit s + (LConf.labels L).card ≤ (pairsAll L s).card
```
* *`Strips11.A3Count.length_add_labels_le_pairsAll_add_moves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_add_labels_le_pairsAll_add_moves [Fintype V] (T : Task V) (L : LConf V) (s : Script V) (h :
    RunOk T L s) : s.length + (LConf.labels L).card ≤ (pairsAll L s).card + (s.length - nsplit s)
```
* `Strips11.A3Count.length_le_pairsAll_of_nsplit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_pairsAll_of_nsplit [Fintype V] (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s)
    (hs : nsplit s = s.length) : s.length ≤ (pairsAll L s).card
```
* `Strips11.A3Count.holds_of_pre`
  * axioms: propext
  * statement:

```
    holds_of_pre {L : LConf V} {a : Action V} (h : L.holds a.pre) : ∃ t : ℕ, L a.pre.var = some
    (a.pre.val, t)
```
* `Strips11.A3Count.nxtMove_inj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtMove_inj [Fintype V] {L L' : LConf V} {a : Action V} (h1 : L.holds a.pre) (h2 : L'.holds a.pre)
    (hf : a.pre.var = a.eff.var ∨ L.val a.eff.var = none) (hf' : a.pre.var = a.eff.var ∨ L'.val
    a.eff.var = none) (heq : LConf.nxtMove L a = LConf.nxtMove L' a) : L = L'
```
* `Strips11.A3Count.nxtSplit_inj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtSplit_inj [Fintype V] {L L' : LConf V} {a : Action V} (h1 : L.holds a.pre) (h2 : L'.holds a.pre)
    (hf : L.val a.eff.var = none) (hf' : L'.val a.eff.var = none) (heq : LConf.nxtSplit L a =
    LConf.nxtSplit L' a) : L = L'
```
* `Strips11.A3Count.nxt_inj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_inj [Fintype V] {T : Task V} {L L' : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp)
    (h' : StepOk T L' a sp) (heq : LConf.nxt L a sp = LConf.nxt L' a sp) : L = L'
```
* *`Strips11.A3Count.step_determined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_determined [Fintype V] {T : Task V} {L L' : LConf V} {a : Action V} {sp sp' : Bool} (h : StepOk
    T L a sp) (h' : StepOk T L' a sp') (heq : LConf.nxt L a sp = LConf.nxt L' a sp') : sp = sp' ∧ L = L'
```
* *`Strips11.A3Count.lfinal_determines_start`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lfinal_determines_start [Fintype V] (T : Task V) : ∀ (s : Script V) (L L' : LConf V), RunOk T L s →
    RunOk T L' s → lfinal L s = lfinal L' s → L = L'
```
* `Strips11.A3Count.pairsAll_unique`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_unique [Fintype V] (T : Task V) (s : Script V) (L L' : LConf V) (h : RunOk T L s) (h' :
    RunOk T L' s) (heq : lfinal L s = lfinal L' s) : pairsAll L s = pairsAll L' s
```
* *`Strips11.A3Count.polyPlans_of_excess_poly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_excess_poly (q : ℕ → ℕ) (hq : Witness.IsPoly q) (h : ∀ (n : ℕ) (T : Task (Fin n)),
    T.Solvable → ∃ (s : Script (Fin n)) (L : LConf (Fin n)), RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal
    T (lfinal L s).val ∧ s.length ≤ (pairsAll L s).card + q n) : Witness.PolyPlans
```
* *`Strips11.A3Count.polyPlans_of_polyExc'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyExc' (C : ℕ) (h : M4Laps.PolyExc C) : Witness.PolyPlans
```
* *`Strips11.A3Count.polyPlans_of_poly_moves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_poly_moves (q : ℕ → ℕ) (hq : Witness.IsPoly q) (h : ∀ (n : ℕ) (T : Task (Fin n)),
    T.Solvable → ∃ (s : Script (Fin n)) (L : LConf (Fin n)), RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal
    T (lfinal L s).val ∧ s.length - nsplit s ≤ q n) : Witness.PolyPlans
```


### `Strips11/DetEffect.lean` (6 theorems)

* `Strips11.DetEffect.noOpFree_of_shortest`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    noOpFree_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen :
    π.length = Witness.minLen T) : NoOpFree T.init π
```
* *`Strips11.DetEffect.val_ne_of_block`
  * axioms: propext
  * statement:

```
    val_ne_of_block {s : State (Fin n)} {π : List (Action (Fin n))} (hnoop : NoOpFree s π) {π₁ σ π₂ :
    List (Action (Fin n))} {a b : Action (Fin n)} (hdec : π = π₁ ++ a :: σ ++ b :: π₂) (hvar : a.eff.var
    = b.eff.var) (hσ : ∀ c ∈ σ, c.eff.var ≠ b.eff.var) : a.eff.val ≠ b.eff.val
```
* `Strips11.DetEffect.exists_two_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_two_cons {α : Type} : ∀ {l : List α}, 2 ≤ l.length → ∃ (L₁ : List α) (a b : α) (L₂ : List α),
    l = L₁ ++ a :: b :: L₂ | [], h =>
```
* *`Strips11.DetEffect.writes_card_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_card_le_one {T : Task (Fin n)} {π : List (Action (Fin n))} (hdet : EffectsDetermined T) (hval
    : T.Valid T.init π) (hnoop : NoOpFree T.init π) (v : Fin n) : (π.filter (fun a => a.eff.var =
    v)).length ≤ 1
```
* *`Strips11.DetEffect.length_le_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_card {T : Task (Fin n)} {π : List (Action (Fin n))} (hdet : EffectsDetermined T) (hπ :
    T.Solves π) (hlen : π.length = Witness.minLen T) : π.length ≤ n
```
* *`Strips11.DetEffect.minLen_le_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_card {T : Task (Fin n)} (hdet : EffectsDetermined T) (hT : T.Solvable) : Witness.minLen T
    ≤ n
```


### `Strips11/Dichotomy.lean` (1 theorems)

* *`Strips11.Witness.dichotomy_product_bound`
  * axioms: propext
  * statement:

```
    dichotomy_product_bound {c₁ c₂ : ℕ} (h : Dichotomy c₁ c₂) (n : ℕ) (d : TrapData) : d.kappa * d.sigma
    ≤ max c₁ c₂ * n
```


### `Strips11/Distance.lean` (9 theorems)

* `Strips11.Witness.flipAt_same`
  * axioms: propext
  * statement:

```
    flipAt_same (z : State (Fin n)) (w : Fin n) : flipAt z w w = !(z w)
```
* `Strips11.Witness.flipAt_other`
  * axioms: propext
  * statement:

```
    flipAt_other (z : State (Fin n)) {v w : Fin n} (h : v ≠ w) : flipAt z w v = z v
```
* `Strips11.Witness.flipAt_flipAt`
  * axioms: propext, Quot.sound
  * statement:

```
    flipAt_flipAt (z : State (Fin n)) (w : Fin n) : flipAt (flipAt z w) w = z
```
* `Strips11.Witness.set_of_eq`
  * axioms: propext, Quot.sound
  * statement:

```
    set_of_eq {z y : State (Fin n)} {w : Fin n} {b : Bool} (h : z w = b) (h2 : ∀ v, v ≠ w → y v = z v) :
    y.set (⟨w, b⟩ : Lit (Fin n)) = z
```
* `Strips11.Witness.valid_padTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_padTask {T : Task (Fin n)} {z : State (Fin n)} {π : List (Action (Fin n))} (h : (padTask T
    z).Valid T.init π) : T.Valid T.init π
```
* `Strips11.Witness.solves_padTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_padTask {T : Task (Fin n)} {z : State (Fin n)} {π : List (Action (Fin n))} (hv : T.Valid
    T.init π) (hx : run T.init π = z) : (padTask T z).Solves π
```
* *`Strips11.Witness.legal_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    legal_step {T : Task (Fin n)} {z : State (Fin n)} {w : Fin n} (h : Legal T z w) : ∃ a ∈ T.acts,
    (flipAt z w).Sat a.pre ∧ step (flipAt z w) a = z
```
* *`Strips11.Witness.dp_le_succ_of_legal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dp_le_succ_of_legal {T : Task (Fin n)} {z : State (Fin n)} {w : Fin n} (h : Legal T z w) (hsol :
    (padTask T (flipAt z w)).Solvable) : dp T z ≤ 1 + dp T (flipAt z w)
```
* *`Strips11.Witness.exists_legal_of_dp_pos`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_legal_of_dp_pos {T : Task (Fin n)} {z : State (Fin n)} (hsol : (padTask T z).Solvable) (hpos
    : 0 < dp T z) : ∃ w : Fin n, Legal T z w ∧ dp T z = 1 + dp T (flipAt z w)
```


### `Strips11/EngCert9.lean` (12 theorems)

* `Strips11.EngCert9.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 9)) : encv s < 512
```
* `Strips11.EngCert9.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 65
```
* `Strips11.EngCert9.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 9), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.EngCert9.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.EngCert9.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], _, hg =>
```
* `Strips11.EngCert9.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.EngCert9.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 65
```
* `Strips11.EngCert9.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.EngCert9.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 65
```
* `Strips11.EngCert9.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 65 ≤ minLen T
```
* *`Strips11.EngCert9.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 65
```
* `Strips11.EngCert9.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 9
```


### `Strips11/Engine7.lean` (9 theorems)

* `Strips11.M1A3Engine.run2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run2 : RunOk E2 L0 s2
```
* `Strips11.M1A3Engine.start2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    start2 : L0.val.agrees E2.init
```
* `Strips11.M1A3Engine.goal2_reached`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal2_reached : IsGoal E2 (lfinal L0 s2).val
```
* `Strips11.M1A3Engine.len2`
  * axioms: propext
  * statement:

```
    len2 : s2.length = 38
```
* `Strips11.M1A3Engine.pairs2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs2 : (pairsAll L0 s2).card = 24
```
* *`Strips11.M1A3Engine.excess2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess2 : s2.length - (pairsAll L0 s2).card = 14
```
* *`Strips11.M1A3Engine.E2_polyExc_six`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E2_polyExc_six : ∃ (L : LConf (Fin 7)) (s : Script (Fin 7)), RunOk E2 L s ∧ L.val.agrees E2.init ∧
    IsGoal E2 (lfinal L s).val ∧ s.length ≤ (pairsAll L s).card + 6 * 7
```
* `Strips11.M1A3Engine.E2_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E2_solves : E2.Solves (s2.map Prod.fst)
```
* `Strips11.M1A3Engine.E2_excess_le_six_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E2_excess_le_six_n : s2.length - (pairsAll L0 s2).card ≤ 6 * 7
```


### `Strips11/EngineFamily.lean` (72 theorems)

* `Strips11.M10Engine.W0_ok`
  * axioms: propext
  * statement:

```
    W0_ok : HOk hubNone W0
```
* `Strips11.M10Engine.W0_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    W0_run : hrun hubNone W0 = hubAll
```
* `Strips11.M10Engine.H1_ok`
  * axioms: propext
  * statement:

```
    H1_ok : HOk hubAll H1
```
* `Strips11.M10Engine.H1_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    H1_run : hrun hubAll H1 = hubMid
```
* `Strips11.M10Engine.H2_ok`
  * axioms: propext
  * statement:

```
    H2_ok : HOk hubMid H2
```
* `Strips11.M10Engine.H2_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    H2_run : hrun hubMid H2 = hubAll
```
* `Strips11.M10Engine.hubMid_three`
  * axioms: propext
  * statement:

```
    hubMid_three : hubMid 3 = false
```
* `Strips11.M10Engine.hubAll_zero`
  * axioms: propext
  * statement:

```
    hubAll_zero : hubAll 0 = true
```
* `Strips11.M10Engine.memW0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    memW0 : ∀ p ∈ W0, p ∈ hubList
```
* `Strips11.M10Engine.memH1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    memH1 : ∀ p ∈ H1, p ∈ hubList
```
* `Strips11.M10Engine.memH2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    memH2 : ∀ p ∈ H2, p ∈ hubList
```
* `Strips11.M10Engine.W0_len`
  * axioms: propext
  * statement:

```
    W0_len : W0.length = 15
```
* `Strips11.M10Engine.H1_len`
  * axioms: propext
  * statement:

```
    H1_len : H1.length = 10
```
* `Strips11.M10Engine.H2_len`
  * axioms: propext
  * statement:

```
    H2_len : H2.length = 10
```
* `Strips11.M10Engine.toSt2_inl`
  * axioms: none
  * statement:

```
    toSt2_inl {L : ℕ} (p : St2 L) (i : Fin 5) : toSt2 p (Sum.inl i) = p.1 i
```
* `Strips11.M10Engine.toSt2_inr`
  * axioms: none
  * statement:

```
    toSt2_inr {L : ℕ} (p : St2 L) (j : Fin L) : toSt2 p (Sum.inr j) = p.2 j.val
```
* `Strips11.M10Engine.toSt2_sat_hb`
  * axioms: none
  * statement:

```
    toSt2_sat_hb {L : ℕ} (p : St2 L) (i : Fin 5) (b : Bool) : (toSt2 p).Sat (hb i b) ↔ p.1 i = b
```
* `Strips11.M10Engine.toSt2_sat_tb`
  * axioms: none
  * statement:

```
    toSt2_sat_tb {L : ℕ} (p : St2 L) (i : Fin L) (b : Bool) : (toSt2 p).Sat (tb i b) ↔ p.2 i.val = b
```
* `Strips11.M10Engine.step2_hAct`
  * axioms: propext, Quot.sound
  * statement:

```
    step2_hAct {L : ℕ} (p : St2 L) (q : HA) : step (toSt2 p) (hAct q) = toSt2 (hstep p.1 q, p.2)
```
* `Strips11.M10Engine.setAt_same`
  * axioms: propext
  * statement:

```
    setAt_same (t : ℕ → Bool) (i : ℕ) (b : Bool) : setAt t i b i = b
```
* `Strips11.M10Engine.setAt_of_ne`
  * axioms: propext
  * statement:

```
    setAt_of_ne {t : ℕ → Bool} {i j : ℕ} (h : j ≠ i) (b : Bool) : setAt t i b j = t j
```
* `Strips11.M10Engine.step2_tAct`
  * axioms: propext, Quot.sound
  * statement:

```
    step2_tAct {L : ℕ} (p : St2 L) (i : ℕ) (hi : i < L) (b : Bool) (i' : ℕ) (hi' : i' < L) (b' : Bool) :
    step (toSt2 p) (tAct ⟨i, hi⟩ b ⟨i', hi'⟩ b') = toSt2 (p.1, setAt p.2 i' b')
```
* `Strips11.M10Engine.step2_htAct`
  * axioms: propext, Quot.sound
  * statement:

```
    step2_htAct {L : ℕ} (p : St2 L) (i : Fin 5) (b : Bool) (j : ℕ) (hj : j < L) (c : Bool) : step (toSt2
    p) (htAct i b ⟨j, hj⟩ c) = toSt2 (p.1, setAt p.2 j c)
```
* `Strips11.M10Engine.mem_acts_hub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_hub {L : ℕ} (hL : 0 < L) {p : HA} (hp : p ∈ hubList) : hAct p ∈ (engTask L hL).acts
```
* `Strips11.M10Engine.mem_acts_emitP`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_emitP {L : ℕ} (hL : 0 < L) : emitP hL ∈ (engTask L hL).acts
```
* `Strips11.M10Engine.mem_acts_emitM`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_emitM {L : ℕ} (hL : 0 < L) : emitM hL ∈ (engTask L hL).acts
```
* `Strips11.M10Engine.mem_trackActs`
  * axioms: propext, Quot.sound
  * statement:

```
    mem_trackActs {L : ℕ} {i : Fin L} {b : Bool} (h : i.val + 1 < L) : tAct i b ⟨i.val + 1, h⟩ b ∈
    trackActs
```
* `Strips11.M10Engine.mem_acts_track`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_track {L : ℕ} (hL : 0 < L) {i : Fin L} {b : Bool} (h : i.val + 1 < L) : tAct i b ⟨i.val +
    1, h⟩ b ∈ (engTask L hL).acts
```
* `Strips11.M10Engine.mem_acts_track'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_track' {L : ℕ} (hL : 0 < L) {i : ℕ} (hi : i < L) {b : Bool} (h : i + 1 < L) : tAct ⟨i, hi⟩
    b ⟨i + 1, h⟩ b ∈ (engTask L hL).acts
```
* `Strips11.M10Engine.run_cons`
  * axioms: none
  * statement:

```
    run_cons {L : ℕ} (s : State (V L)) (a : Action (V L)) (l : List (Action (V L))) : run s (a :: l) =
    run (step s a) l
```
* `Strips11.M10Engine.run_append`
  * axioms: none
  * statement:

```
    run_append {L : ℕ} (s : State (V L)) : ∀ (l₁ l₂ : List (Action (V L))), run s (l₁ ++ l₂) = run (run
    s l₁) l₂ | [], _ => rfl | _ :: l₁, l₂ => run_append (step s _) l₁ l₂ theorem valid_append {L : ℕ} (T
    : Task (V L)) (s : State (V L)) : ∀ (l₁ l₂ : List (Action (V L))), T.Valid s (l₁ ++ l₂) → T.Valid s
    l₁ ∧ T.Valid (run s l₁) l₂ | [], l₂ => fun h => ⟨trivial, h⟩ | a :: l₁, l₂ => fun h =>
```
* `Strips11.M10Engine.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append {L : ℕ} (T : Task (V L)) (s : State (V L)) : ∀ (l₁ l₂ : List (Action (V L))), T.Valid s
    (l₁ ++ l₂) → T.Valid s l₁ ∧ T.Valid (run s l₁) l₂ | [], l₂ => fun h => ⟨trivial, h⟩ | a :: l₁, l₂ =>
    fun h =>
```
* `Strips11.M10Engine.hubrun_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hubrun_valid {L : ℕ} (hL : 0 < L) (l : List HA) (h : Fin 5 → Bool) (t : ℕ → Bool) (hok : HOk h l)
    (hmem : ∀ p ∈ l, p ∈ hubList) : (engTask L hL).Valid (toSt2 (L
```
* `Strips11.M10Engine.emitP_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    emitP_valid {L : ℕ} (hL : 0 < L) (h : Fin 5 → Bool) (t : ℕ → Bool) (h0 : h 0 = true) : (engTask L
    hL).Valid (toSt2 (h, t)) [emitP hL] ∧ run (toSt2 (h, t)) [emitP hL] = toSt2 (h, setAt t 0 true)
```
* `Strips11.M10Engine.emitM_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    emitM_valid {L : ℕ} (hL : 0 < L) (h : Fin 5 → Bool) (t : ℕ → Bool) (h3 : h 3 = false) : (engTask L
    hL).Valid (toSt2 (h, t)) [emitM hL] ∧ run (toSt2 (h, t)) [emitM hL] = toSt2 (h, setAt t 0 false)
```
* `Strips11.M10Engine.shiftW_len`
  * axioms: propext, Quot.sound
  * statement:

```
    shiftW_len {L : ℕ} (f : ℕ → Bool) : ∀ (k : ℕ) (hk : k ≤ L), (shiftW f k hk).length = k - 1 | 0, hk
    => rfl | 1, hk => rfl | (k+2), hk =>
```
* `Strips11.M10Engine.valid_append'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append' {L : ℕ} (T : Task (V L)) (s : State (V L)) : ∀ (l₁ l₂ : List (Action (V L))), T.Valid
    s l₁ → T.Valid (run s l₁) l₂ → T.Valid s (l₁ ++ l₂) | [], _, _, h2 => h2 | a :: l₁, l₂, h1, h2 =>
    ⟨h1.1, h1.2.1, valid_append' T (step s a) l₁ l₂ h1.2.2 h2⟩ /-! ## The shift lemma -/ theorem
    shiftW_valid {L : ℕ} (hL : 0 < L) (f : ℕ → Bool) : ∀ (k : ℕ) (hk : k ≤ L) (h : Fin 5 → Bool) (t : ℕ
    → Bool), (∀ (i : ℕ), i < k → t i = f i) → (engTask L hL).Valid (toSt2 (h, t)) (shiftW f k hk) ∧ run
    (toSt2 (h, t)) (shiftW f k hk) = toSt2 (h, copyState f t k)
```
* `Strips11.M10Engine.shiftW_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    shiftW_valid {L : ℕ} (hL : 0 < L) (f : ℕ → Bool) : ∀ (k : ℕ) (hk : k ≤ L) (h : Fin 5 → Bool) (t : ℕ
    → Bool), (∀ (i : ℕ), i < k → t i = f i) → (engTask L hL).Valid (toSt2 (h, t)) (shiftW f k hk) ∧ run
    (toSt2 (h, t)) (shiftW f k hk) = toSt2 (h, copyState f t k)
```
* `Strips11.M10Engine.hubK_zero`
  * axioms: none
  * statement:

```
    hubK_zero : hubK 0 = hubNone
```
* `Strips11.M10Engine.hubK_pos`
  * axioms: propext
  * statement:

```
    hubK_pos {k : ℕ} (h : k ≠ 0) : hubK k = hubAll
```
* `Strips11.M10Engine.patB0_even`
  * axioms: propext
  * statement:

```
    patB0_even {j : ℕ} (h : j % 2 = 0) : patB j 0 = false
```
* `Strips11.M10Engine.patB0_odd`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    patB0_odd {j : ℕ} (h : j % 2 ≠ 0) : patB j 0 = true
```
* `Strips11.M10Engine.update_copy_Tn`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    update_copy_Tn {j : ℕ} (hj : 1 ≤ j) : setAt (copyState (patB (j-1)) (Tn (j-1)) j) 0 (patB j 0) = Tn
    j
```
* `Strips11.M10Engine.Tn_zero`
  * axioms: propext, Quot.sound
  * statement:

```
    Tn_zero : Tn 0 = fun _ => false
```
* `Strips11.M10Engine.Tn_succ_self`
  * axioms: propext
  * statement:

```
    Tn_succ_self {j : ℕ} : Tn j j = false
```
* `Strips11.M10Engine.hag_Tn`
  * axioms: propext, Quot.sound
  * statement:

```
    hag_Tn {j : ℕ} : ∀ i < j, Tn (j-1) i = patB (j-1) i
```
* `Strips11.M10Engine.setAt_Tn0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    setAt_Tn0 : setAt (Tn 0) 0 true = Tn 1
```
* `Strips11.M10Engine.block1_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    block1_run {L : ℕ} (hL : 0 < L) : (engTask L hL).Valid (toSt2 (hubK 0, Tn 0)) (block1 hL) ∧ run
    (toSt2 (hubK 0, Tn 0)) (block1 hL) = toSt2 (hubAll, Tn 1)
```
* `Strips11.M10Engine.blockEven_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockEven_run {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L) (hev : j % 2 = 0) : (engTask L
    hL).Valid (toSt2 (hubK (j-1), Tn (j-1))) (blockEven hL j hjL) ∧ run (toSt2 (hubK (j-1), Tn (j-1)))
    (blockEven hL j hjL) = toSt2 (hubAll, Tn j)
```
* `Strips11.M10Engine.blockOdd_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockOdd_run {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 3 ≤ j) (hjL : j ≤ L) (hod : j % 2 ≠ 0) : (engTask L
    hL).Valid (toSt2 (hubK (j-1), Tn (j-1))) (blockOdd hL j hjL) ∧ run (toSt2 (hubK (j-1), Tn (j-1)))
    (blockOdd hL j hjL) = toSt2 (hubAll, Tn j)
```
* `Strips11.M10Engine.blockAt_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    blockAt_run {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) : (engTask L hL).Valid (toSt2
    (hubK (j-1), Tn (j-1))) (blockAt hL j hj hjL) ∧ run (toSt2 (hubK (j-1), Tn (j-1))) (blockAt hL j hj
    hjL) = toSt2 (hubAll, Tn j)
```
* `Strips11.M10Engine.planFrom_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planFrom_run {L : ℕ} (hL : 0 < L) (k : ℕ) (hk : k ≤ L) : (engTask L hL).Valid (toSt2 (hubK 0, Tn 0))
    (planFrom hL k hk) ∧ run (toSt2 (hubK 0, Tn 0)) (planFrom hL k hk) = toSt2 (hubK k, Tn k)
```
* `Strips11.M10Engine.init_eq`
  * axioms: propext, Quot.sound
  * statement:

```
    init_eq {L : ℕ} : toSt2 (hubK 0, Tn 0) = (fun _ : V L => false)
```
* `Strips11.M10Engine.plan_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_valid {L : ℕ} (hL : 0 < L) : (engTask L hL).Valid (fun _ => false) (plan hL)
```
* `Strips11.M10Engine.plan_final`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_final {L : ℕ} (hL : 0 < L) : run (fun _ : V L => false) (plan hL) = toSt2 (hubAll, Tn L)
```
* `Strips11.M10Engine.plan_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_goal {L : ℕ} (hL : 0 < L) : ∀ l ∈ (engTask L hL).goal, (run (fun _ : V L => false) (plan
    hL)).Sat l
```
* `Strips11.M10Engine.engine_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine_solves {L : ℕ} (hL : 0 < L) : (engTask L hL).Solves (plan hL)
```
* `Strips11.M10Engine.block1_len`
  * axioms: propext
  * statement:

```
    block1_len {L : ℕ} (hL : 0 < L) : (block1 hL).length = 16
```
* `Strips11.M10Engine.blockEven_len`
  * axioms: propext, Quot.sound
  * statement:

```
    blockEven_len {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L) : (blockEven hL j hjL).length
    = j + 20
```
* `Strips11.M10Engine.blockOdd_len`
  * axioms: propext, Quot.sound
  * statement:

```
    blockOdd_len {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 3 ≤ j) (hjL : j ≤ L) : (blockOdd hL j hjL).length =
    j
```
* `Strips11.M10Engine.blockAt_len`
  * axioms: propext, Quot.sound
  * statement:

```
    blockAt_len {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) : (blockAt hL j hj hjL).length =
    if j = 1 then 16 else j + (if j % 2 = 0 then 20 else 0)
```
* `Strips11.M10Engine.planFrom_len`
  * axioms: propext, Quot.sound
  * statement:

```
    planFrom_len {L : ℕ} (hL : 0 < L) (k : ℕ) (hk : k ≤ L) : (planFrom hL k hk).length = blen k
```
* `Strips11.M10Engine.blen_step`
  * axioms: propext, Quot.sound
  * statement:

```
    blen_step {k : ℕ} (hk : 1 ≤ k) : blen (k+1) = blen k + (k+1) + (if (k+1) % 2 = 0 then 20 else 0)
```
* `Strips11.M10Engine.blen_pair`
  * axioms: propext, Quot.sound
  * statement:

```
    blen_pair (m : ℕ) : blen (2*m+1) = 2*m^2 + 23*m + 16 ∧ blen (2*m+2) = 2*m^2 + 25*m + 38
```
* `Strips11.M10Engine.blen_odd`
  * axioms: propext, Quot.sound
  * statement:

```
    blen_odd (m : ℕ) : blen (2*m+1) = 2*m^2 + 23*m + 16
```
* `Strips11.M10Engine.blen_even`
  * axioms: propext, Quot.sound
  * statement:

```
    blen_even {m : ℕ} (hm : 1 ≤ m) : blen (2*m) = 2*m^2 + 21*m + 15
```
* `Strips11.M10Engine.plan_len`
  * axioms: propext, Quot.sound
  * statement:

```
    plan_len {L : ℕ} (hL : 0 < L) : (plan hL).length = blen L
```
* *`Strips11.M10Engine.engine_len_even`
  * axioms: propext, Quot.sound
  * statement:

```
    engine_len_even (m : ℕ) (hm : 1 ≤ m) (hL : 0 < 2*m) : (plan hL).length = 2*m^2 + 21*m + 15
```
* *`Strips11.M10Engine.engine_len_odd`
  * axioms: propext, Quot.sound
  * statement:

```
    engine_len_odd (m : ℕ) (hL : 0 < 2*m+1) : (plan hL).length = 2*m^2 + 23*m + 16
```
* `Strips11.M10Engine.engine_n_even`
  * axioms: propext, Quot.sound
  * statement:

```
    engine_n_even (m : ℕ) (hm : 1 ≤ m) (hL : 0 < 2*m) : 2 * (plan hL).length = (2*m+5)^2 + 11*(2*m+5) -
    50
```
* `Strips11.M10Engine.engine_n_odd`
  * axioms: propext, Quot.sound
  * statement:

```
    engine_n_odd (m : ℕ) (hL : 0 < 2*m+1) : 2 * (plan hL).length = (2*m+6)^2 + 11*(2*m+6) - 70
```
* *`Strips11.M10Engine.engine_headline`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine_headline (L : ℕ) (hL : 0 < L) : (engTask L hL).Solves (plan hL) ∧ ∃ b : ℕ, (plan hL).length =
    b ∧ b ≤ 2*L^2 + 23*L + 16
```


### `Strips11/ExcDecomp.lean` (40 theorems)

* `Strips11.M2Exc.stepTok_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepTok_false {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some (b, t)) :
    stepTok L a false = t
```
* `Strips11.M2Exc.stepTok_true`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepTok_true (L : LConf V) (a : Action V) : stepTok L a true = LConf.fresh L
```
* `Strips11.M2Exc.pairsAll_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) : pairsAll L ((a, sp) ::
    rest) = LConf.pairs L ∪ pairsAll (LConf.nxt L a sp) rest
```
* `Strips11.M2Exc.stepToks_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepToks_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) : stepToks L ((a, sp) ::
    rest) = stepTok L a sp :: stepToks (LConf.nxt L a sp) rest
```
* `Strips11.M2Exc.moveToks_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    moveToks_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) : moveToks L ((a, sp) ::
    rest) = (if sp then [] else [stepTok L a sp]) ++ moveToks (LConf.nxt L a sp) rest
```
* `Strips11.M2Exc.stepPairs_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepPairs_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) : stepPairs L ((a, sp) ::
    rest) = insert (stepTok L a sp, a.eff.var) (stepPairs (LConf.nxt L a sp) rest)
```
* `Strips11.M2Exc.stepToks_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepToks_length (L : LConf V) (s : Script V) : (stepToks L s).length = s.length
```
* `Strips11.M2Exc.stepVars_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepVars_length (s : Script V) : (stepVars s).length = s.length
```
* `Strips11.M2Exc.zip_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    zip_length (L : LConf V) (s : Script V) : ((stepToks L s).zip (stepVars s)).length = s.length
```
* `Strips11.M2Exc.stepTok_incidence`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepTok_incidence {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) :
    (stepTok L a sp, a.eff.var) ∈ LConf.pairs (LConf.nxt L a sp)
```
* `Strips11.M2Exc.pairs_nxtMove_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtMove_subset {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some (b, t))
    : LConf.pairs (LConf.nxtMove L a) ⊆ LConf.pairs L ∪ {(t, a.eff.var)}
```
* `Strips11.M2Exc.pairs_nxtSplit_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtSplit_subset {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some (b,
    t)) : LConf.pairs (LConf.nxtSplit L a) ⊆ LConf.pairs L ∪ {(LConf.fresh L, a.eff.var)}
```
* `Strips11.M2Exc.pairs_nxt_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxt_subset {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) :
    LConf.pairs (LConf.nxt L a sp) ⊆ LConf.pairs L ∪ {(stepTok L a sp, a.eff.var)}
```
* `Strips11.M2Exc.pairs_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_subset_pairsAll (L : LConf V) (s : Script V) : LConf.pairs L ⊆ pairsAll L s
```
* `Strips11.M2Exc.pairsAll_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_subset (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : pairsAll L s ⊆
    LConf.pairs L ∪ stepPairs L s
```
* `Strips11.M2Exc.stepPairs_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepPairs_subset_pairsAll (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : stepPairs L
    s ⊆ pairsAll L s
```
* *`Strips11.M2Exc.pairsAll_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_eq (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : pairsAll L s = LConf.pairs
    L ∪ stepPairs L s
```
* *`Strips11.M2Exc.stepTok_mem_stepPairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepTok_mem_stepPairs (L : LConf V) : ∀ (s : Script V) {t : ℕ}, t ∈ stepToks L s → ∃ v, (t, v) ∈
    stepPairs L s | [], t, ht =>
```
* `Strips11.M2Exc.stepToks_toFinset_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepToks_toFinset_subset (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (stepToks L s
    : Multiset ℕ).toFinset ⊆ (pairsAll L s).image Prod.fst
```
* `Strips11.M2Exc.mem_moveToks_imp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_moveToks_imp (L : LConf V) : ∀ (s : Script V) {t : ℕ}, t ∈ moveToks L s → t ∈ stepToks L s | [],
    t, ht =>
```
* `Strips11.M2Exc.moveToks_toFinset_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    moveToks_toFinset_subset (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (moveToks L s
    : Multiset ℕ).toFinset ⊆ (pairsAll L s).image Prod.fst
```
* `Strips11.M2Exc.sum_count_eq_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_count_eq_length (P : List ℕ) (S : Finset ℕ) (h : (P : Multiset ℕ).toFinset ⊆ S) : (∑ t ∈ S, (P :
    Multiset ℕ).count t) = P.length
```
* `Strips11.M2Exc.sum_dcount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_dcount (L : LConf V) (s : Script V) : (pairsAll L s).card = ∑ t ∈ (pairsAll L s).image Prod.fst,
    ((pairsAll L s).filter (fun p => p.1 = t)).card
```
* `Strips11.M2Exc.moves_add_splits`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    moves_add_splits (s : Script V) : movesCount s + splitsCount s = s.length
```
* `Strips11.M2Exc.moveToks_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    moveToks_length (L : LConf V) (s : Script V) : (moveToks L s).length = movesCount s
```
* *`Strips11.M2Exc.excess_decomp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_decomp (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : ((s.length : ℤ) -
    ((pairsAll L s).card : ℤ)) = (∑ t ∈ (pairsAll L s).image Prod.fst, (((moveToks L s : Multiset
    ℕ).count t : ℤ) - (((pairsAll L s).filter (fun p => p.1 = t)).card : ℤ))) + (splitsCount s : ℤ)
```
* *`Strips11.M2Exc.excess_eq_repeats_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_eq_repeats_sub (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : ((s.length : ℤ)
    - ((stepPairs L s).card : ℤ)) - (((LConf.pairs L) \ (stepPairs L s)).card : ℤ) = (s.length : ℤ) -
    ((pairsAll L s).card : ℤ)
```
* `Strips11.M2Exc.excess_le_repeats`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_le_repeats (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (s.length : ℤ) -
    ((pairsAll L s).card : ℤ) ≤ (s.length : ℤ) - ((stepPairs L s).card : ℤ)
```
* `Strips11.M2Exc.repeats_le_excess_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repeats_le_excess_add (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (s.length : ℤ) -
    ((stepPairs L s).card : ℤ) ≤ ((s.length : ℤ) - ((pairsAll L s).card : ℤ)) + (((LConf.pairs L).card :
    ℕ) : ℤ)
```
* `Strips11.M2Exc.repeats_le_excess_add_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repeats_le_excess_add_card (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (s.length :
    ℤ) - ((stepPairs L s).card : ℤ) ≤ ((s.length : ℤ) - ((pairsAll L s).card : ℤ)) + (Fintype.card V :
    ℤ)
```
* `Strips11.M2Exc.polyPlans_of_repeatBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_repeatBound (h : RepeatBound) : Witness.PolyPlans
```
* `Strips11.M2Exc.repeatBound_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repeatBound_of_polyPlans (h : Witness.PolyPlans) : RepeatBound
```
* *`Strips11.M2Exc.polyPlans_iff_repeatBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_repeatBound : Witness.PolyPlans ↔ RepeatBound
```
* `Strips11.M2Exc.polyPlans_iff_excessPoly_reference`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_excessPoly_reference : Witness.PolyPlans ↔ M4Relax.ExcessPoly
```
* `Strips11.M2Exc.engine7_stepPairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine7_stepPairs : (M2Exc.stepPairs L0 s2).card = 23
```
* `Strips11.M2Exc.engine7_start_unrepeated`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine7_start_unrepeated : ((LConf.pairs L0) \ (M2Exc.stepPairs L0 s2)).card = 1
```
* `Strips11.M2Exc.engine7_splits`
  * axioms: propext
  * statement:

```
    engine7_splits : M2Exc.splitsCount s2 = 5
```
* *`Strips11.M2Exc.engine7_moves_token2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine7_moves_token2 : (M2Exc.moveToks L0 s2).count 2 = 14
```
* `Strips11.M2Exc.engine7_dvars_token2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine7_dvars_token2 : ((pairsAll L0 s2).filter (fun p => p.1 = 2)).card = 3
```
* `Strips11.M2Exc.engine7_identity`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine7_identity : ((s2.length : ℤ) - ((M2Exc.stepPairs L0 s2).card : ℤ)) - (((LConf.pairs L0) \
    (M2Exc.stepPairs L0 s2)).card : ℤ) = 14
```


### `Strips11/ExcLower.lean` (5 theorems)

* `Strips11.M1Exc.pairs_fun`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_fun {L : LConf V} {p q : ℕ × V} (hp : p ∈ LConf.pairs L) (hq : q ∈ LConf.pairs L) (h : p.2 =
    q.2) : p = q
```
* `Strips11.M1Exc.pairs_card_le_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_card_le_goal (T : Task V) {L : LConf V} (h : IsGoal T L.val) : (LConf.pairs L).card ≤
    T.goal.card
```
* `Strips11.M1Exc.pairsAll_card_le_mul_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_card_le_mul_goal_card (T : Task V) (L : LConf V) (s : Script V) (hok : RunOk T L s) (hgoal
    : IsGoal T (lfinal L s).val) : (pairsAll L s).card ≤ Fintype.card V * T.goal.card
```
* *`Strips11.M1Exc.minLen_le_mul_goal_card_add_excess`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_mul_goal_card_add_excess {n : ℕ} (T : Task (Fin n)) (L : LConf (Fin n)) (s : Script (Fin
    n)) (hok : RunOk T L s) (hstart : L.val.agrees T.init) (hgoal : IsGoal T (lfinal L s).val) : minLen
    T ≤ n * T.goal.card + (s.length - (pairsAll L s).card)
```
* *`Strips11.M1Exc.Path6_excess_ge_nine`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    Path6_excess_ge_nine (L : LConf (Fin 6)) (s : Script (Fin 6)) (hok : RunOk Path6.T L s) (hstart :
    L.val.agrees Path6.T.init) (hgoal : IsGoal Path6.T (lfinal L s).val) : 9 ≤ s.length - (pairsAll L
    s).card
```


### `Strips11/Excess8.lean` (17 theorems)

* `Strips11.Excess8.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.Excess8.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 56
```
* `Strips11.Excess8.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Excess8.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Excess8.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Excess8.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Excess8.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 56
```
* `Strips11.Excess8.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Excess8.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 56
```
* `Strips11.Excess8.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 56 ≤ minLen T
```
* *`Strips11.Excess8.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 56
```
* `Strips11.Excess8.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 4
```
* *`Strips11.Excess8.run_ok`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run_ok : RunOK
```
* `Strips11.Excess8.pair_nodup`
  * axioms: propext
  * statement:

```
    pair_nodup : pairList.dedup.Nodup
```
* *`Strips11.Excess8.pair_len`
  * axioms: propext
  * statement:

```
    pair_len : pairList.dedup.length = 21
```
* `Strips11.Excess8.excess_arith`
  * axioms: none
  * statement:

```
    excess_arith : 56 - 21 = 35 ∧ 4 * 8 < 35
```
* *`Strips11.Excess8.excess_summary`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_summary : minLen T = 56 ∧ RunOK ∧ pairList.dedup.Nodup ∧ pairList.dedup.length = 21 ∧
    T.goal.card = 4 ∧ 4 * 8 < 35
```


### `Strips11/ExcessLocal.lean` (17 theorems)

* `Strips11.M13.fresh_gt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fresh_gt {L : LConf V} {t : ℕ} (h : t ∈ LConf.labels L) : t < LConf.fresh L
```
* `Strips11.M13.fresh_not_mem_labels`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fresh_not_mem_labels (L : LConf V) : LConf.fresh L ∉ LConf.labels L
```
* `Strips11.M13.fresh_pair_not_mem_pairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fresh_pair_not_mem_pairs (L : LConf V) (v : V) : (LConf.fresh L, v) ∉ LConf.pairs L
```
* `Strips11.M13.pairs_nxtMove_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtMove_subset {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b,
    t)) : LConf.pairs (LConf.nxtMove L a) ⊆ insert (t, a.eff.var) (LConf.pairs L)
```
* `Strips11.M13.pairs_nxtSplit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtSplit {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    (hfree : L a.eff.var = none) : LConf.pairs (LConf.nxtSplit L a) = insert (LConf.fresh L, a.eff.var)
    (LConf.pairs L)
```
* `Strips11.M13.exists_cand`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_cand {T : Strips11.Task V} {L : LConf V} {a : Action V} {sp : Bool} {P : Finset (ℕ × V)}
    (hstep : StepOk T L a sp) (hmono : LConf.pairs L ⊆ P) : ∃ c : ℕ × V, LConf.pairs (LConf.nxt L a sp)
    ⊆ insert c P
```
* `Strips11.M13.card_union_self_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_union_self_add {P S : Finset (ℕ × V)} {c : ℕ × V} (hS : S ⊆ insert c P) : (P ∪ S).card + (if S
    ⊆ P then 1 else 0) = P.card + 1
```
* `Strips11.M13.label_mem_of_mem_pairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    label_mem_of_mem_pairs {L : LConf V} {p : ℕ × V} (hp : p ∈ LConf.pairs L) : p.1 ∈ LConf.labels L
```
* `Strips11.M13.pairs_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_subset_pairsAll (L : LConf V) (s : Script V) : LConf.pairs L ⊆ pairsAll L s
```
* `Strips11.M13.countMoves_cons_true`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countMoves_cons_true (a : Action V) (rest : Script V) : countMoves ((a, true) :: rest) = countMoves
    rest
```
* `Strips11.M13.countMoves_cons_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countMoves_cons_false (a : Action V) (rest : Script V) : countMoves ((a, false) :: rest) =
    countMoves rest + 1
```
* `Strips11.M13.acc_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    acc_spec (T : Strips11.Task V) : ∀ (s : Script V) (L : LConf V) (P : Finset (ℕ × V)) (r : ℕ),
    LConf.pairs L ⊆ P → (∀ p ∈ P, p.1 ∈ LConf.labels L) → RunOk T L s → pairsAll L s ⊆ (acc L P r s).2.1
    ∧ (acc L P r s).2.1 ⊆ P ∪ pairsAll L s ∧ (acc L P r s).2.1.card + (acc L P r s).2.2 = P.card + r +
    s.length ∧ (∀ p ∈ (acc L P r s).2.1, p.1 ∈ LConf.labels (acc L P r s).1) ∧ (acc L P r s).2.2 ≤ r +
    countMoves s ∧ P ⊆ (acc L P r s).2.1
```
* `Strips11.M13.acc_pairs_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    acc_pairs_eq (T : Strips11.Task V) (L : LConf V) (s : Script V) (hok : RunOk T L s) : (acc L
    (LConf.pairs L) 0 s).2.1 = pairsAll L s
```
* *`Strips11.M13.excess_identity`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_identity (T : Strips11.Task V) (L : LConf V) (s : Script V) (hok : RunOk T L s) : (pairsAll L
    s).card + (acc L (LConf.pairs L) 0 s).2.2 = (LConf.pairs L).card + s.length
```
* *`Strips11.M13.excess_le_moves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_le_moves (T : Strips11.Task V) (L : LConf V) (s : Script V) (hok : RunOk T L s) : s.length +
    (LConf.pairs L).card ≤ (pairsAll L s).card + countMoves s
```
* `Strips11.M13.split_only_no_excess`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    split_only_no_excess (T : Strips11.Task V) (L : LConf V) (s : Script V) (hok : RunOk T L s) (hmoves
    : countMoves s = 0) : s.length ≤ (pairsAll L s).card
```
* *`Strips11.M13.polyExc_iff_repeat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyExc_iff_repeat (C : ℕ) : PolyExc C ↔ ∀ (n : ℕ) (T : Strips11.Task (Fin n)), T.Solvable → ∃ (s :
    Script (Fin n)) (L : LConf (Fin n)), RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
    (acc L (LConf.pairs L) 0 s).2.2 ≤ (LConf.pairs L).card + C * n
```


### `Strips11/FlipRank.lean` (16 theorems)

* `Strips11.Witness.isFlipB_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isFlipB_eq {a : Action (Fin n)} : isFlipB a = true ↔ a.pre.var = a.eff.var
```
* `Strips11.Witness.flip_reloc_compl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flip_reloc_compl {a : Action (Fin n)} : (isFlipB a = true ∧ isRelocB a = false) ∨ (isFlipB a = false
    ∧ isRelocB a = true)
```
* `Strips11.Witness.countP_flip_add_reloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countP_flip_add_reloc (π : List (Action (Fin n))) : π.countP isFlipB + π.countP isRelocB = π.length
```
* `Strips11.Witness.countP_add_countP_not`
  * axioms: propext, Quot.sound
  * statement:

```
    countP_add_countP_not {α : Type*} : ∀ (l : List α) (p : α → Bool), l.countP p + l.countP (fun a =>
    !p a) = l.length | [], _ => rfl | a :: t, p =>
```
* *`Strips11.Witness.flips_le_of_plan`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flips_le_of_plan (T : Task (Fin n)) {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π) (hR :
    relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤
    π'.length) (hnoop : NoOpFree T.init π) : π.countP isFlipB ≤ n
```
* `Strips11.Witness.regressAll_countP_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    regressAll_countP_flip (Pg : Cfg (Fin n)) : ∀ (π : List (Action (Fin n))), (regressAll Pg
    π).2.countP isFlipB ≤ π.countP isFlipB | [] =>
```
* `Strips11.Witness.pot_move_same_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_move_same_le (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (p e : Lit (Fin n)) (hp : P p.var
    = some p.val) (hsame : p.var = e.var) (hB : rk e < B) : pot rk B ((P.clear p.var).set e) + 1 ≤ pot
    rk B P + B
```
* `Strips11.Witness.pot_tgStep_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pot_tgStep_flip (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ) (hrank : ∀ a ∈ T.acts, a.pre.var ≠
    a.eff.var → rk a.eff < rk a.pre) (hB : ∀ l : Lit (Fin n), rk l < B) : ∀ {P P' : Cfg (Fin n)} {a :
    Action (Fin n)}, TGStep T P a P' → pot rk B P' + 1 ≤ pot rk B P + (if a.pre.var = a.eff.var then B
    else 0)
```
* *`Strips11.Witness.tgRun_length_le_pot_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgRun_length_le_pot_flip (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ) (hrank : ∀ a ∈ T.acts,
    a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) (hB : ∀ l : Lit (Fin n), rk l < B) : ∀ {P Pf : Cfg (Fin
    n)} {π : List (Action (Fin n))}, TGRun T P π Pf → π.length + pot rk B Pf ≤ pot rk B P + B * π.countP
    isFlipB
```
* *`Strips11.Witness.exists_plan_length_le_of_copyRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_of_copyRank (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ) (hrank : ∀ a ∈
    T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) (hB : ∀ l : Lit (Fin n), rk l < B) (hT :
    T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ n * B + B * n
```
* *`Strips11.Witness.exists_plan_length_le_four_n_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_four_n_sq (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (hrank : ∀ a ∈ T.acts,
    a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) (hB : ∀ l : Lit (Fin n), rk l < 2 * n) (hT :
    T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 4 * n ^ 2
```
* `Strips11.Witness.copyRank_of_isRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    copyRank_of_isRank {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : IsRank T rk) : ∀ a ∈ T.acts,
    a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre
```
* `Strips11.Witness.copyRank_of_selfFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    copyRank_of_selfFlip {T : Task (Fin n)} (h : ∀ a ∈ T.acts, a.pre.var = a.eff.var) (rk : Lit (Fin n)
    → ℕ) : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre
```
* `Strips11.Witness.flipPairTask_not_rankable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipPairTask_not_rankable (rk : Lit (Fin 1) → ℕ) : ¬ IsRank flipPairTask rk
```
* `Strips11.Witness.flipPairTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipPairTask_solves : flipPairTask.Solves [⟨⟨0, false⟩, ⟨0, true⟩⟩]
```
* *`Strips11.Witness.flipPairTask_copyRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipPairTask_copyRank (rk : Lit (Fin 1) → ℕ) (B : ℕ) (hB : ∀ l, rk l < B) : ∃ π : List (Action (Fin
    1)), flipPairTask.Solves π ∧ π.length ≤ 1 * B + B * 1
```


### `Strips11/FormDict.lean` (17 theorems)

* *`Strips11.Witness.polyReloc_of_relocGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_relocGoalBound (h : RelocGoalBound) : PolyReloc
```
* *`Strips11.Witness.holeBound_one_of_relocGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_one_of_relocGoalBound (h : RelocGoalBound) : HoleBound 1
```
* *`Strips11.Witness.polyPlans_of_relocGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_relocGoalBound (h : RelocGoalBound) : PolyPlans
```
* *`Strips11.Witness.inNP_of_relocGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_relocGoalBound (h : RelocGoalBound) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Witness.holeBound_one_of_relocHoleSq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_one_of_relocHoleSq (h : RelocHoleSq) : HoleBound 1
```
* *`Strips11.Witness.polyPlans_of_relocHoleSq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_relocHoleSq (h : RelocHoleSq) : PolyPlans
```
* *`Strips11.Witness.inNP_of_relocHoleSq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_relocHoleSq (h : RelocHoleSq) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Witness.T8_relocHoleSq_witness`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_relocHoleSq_witness : ∃ π : List (Action (Fin 8)), Hole8.T8.Solves π ∧ relocCount π ≤ 8 * (8 - 1)
```
* *`Strips11.Witness.threeForms`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    threeForms : PolyPlans ↔ (PolyReloc ∧ (∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p) ∧ (∃ p : ℕ → ℕ,
    IsPoly p ∧ ReachBound p))
```
* `Strips11.Witness.polyPlans_of_partialGoalBound'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_partialGoalBound' {p : ℕ → ℕ} (hp : IsPoly p) (h : PartialGoalBound p) : PolyPlans
```
* `Strips11.Witness.polyPlans_of_reachBound'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_reachBound' {p : ℕ → ℕ} (hp : IsPoly p) (h : ReachBound p) : PolyPlans
```
* *`Strips11.Witness.no_quadratic_bound_below`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_quadratic_bound_below (C : ℕ) (h : 64 * C < 51) : ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    minLen T ≤ C * n * n)
```
* *`Strips11.Witness.le_of_holeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    le_of_holeBound (C : ℕ) (h : HoleBound C) : 51 ≤ 64 * C
```
* *`Strips11.Witness.not_holeBound_of_mul_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_holeBound_of_mul_lt (C : ℕ) (h : 64 * C < 51) : ¬ HoleBound C
```
* *`Strips11.Witness.constant_window`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    constant_window : (∀ C : ℕ, HoleBound C → 51 ≤ 64 * C) ∧ ¬ HoleBound 0
```
* *`Strips11.Witness.T8_reloc_nG`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_reloc_nG : 8 * Hole8.T8.goal.card = 56 ∧ (∃ π : List (Action (Fin 8)), Hole8.T8.Solves π ∧
    relocCount π = 51) ∧ (∀ π : List (Action (Fin 8)), Hole8.T8.Solves π → 51 ≤ relocCount π)
```
* *`Strips11.Witness.open_target`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    open_target (h : HoleBound 1) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```


### `Strips11/GRneAlias.lean` (5 theorems)

* `Strips11.grne_negative_iff_increment`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    grne_negative_iff_increment (C : ℕ) : GRne C ↔ Increment.GRne C
```
* `Strips11.holeGRne_iff_increment`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeGRne_iff_increment (C : ℕ) : Witness.HoleGRne C ↔ Increment.GRne C
```
* `Strips11.grpoly_iff_increment`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    grpoly_iff_increment (C : ℕ) : Increment.GRpoly (fun n => C * n) ↔ Increment.GRne C
```
* `Strips11.grne_of_grpoly_of_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    grne_of_grpoly_of_le {f : ℕ → ℕ} {C : ℕ} (hf : ∀ n, f n ≤ C * n) (h : Increment.GRpoly f) :
    Increment.GRne C
```
* *`Strips11.grne_forms`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    grne_forms (C : ℕ) : GRne C ↔ Increment.GRne C ∧ (Witness.HoleGRne C ↔ Increment.GRne C)
```


### `Strips11/Gauge.lean` (32 theorems)

* `Strips11.flipState_apply`
  * axioms: none
  * statement:

```
    flipState_apply (σ : Fin n → Bool) (s : State (Fin n)) (v : Fin n) : flipState σ s v = if σ v then
    !(s v) else s v
```
* `Strips11.flipState_involutive`
  * axioms: propext, Quot.sound
  * statement:

```
    flipState_involutive (σ : Fin n → Bool) (s : State (Fin n)) : flipState σ (flipState σ s) = s
```
* `Strips11.flipLit_var`
  * axioms: none
  * statement:

```
    flipLit_var (σ : Fin n → Bool) (l : Lit (Fin n)) : (flipLit σ l).var = l.var
```
* `Strips11.flipLit_val`
  * axioms: none
  * statement:

```
    flipLit_val (σ : Fin n → Bool) (l : Lit (Fin n)) : (flipLit σ l).val = if σ l.var then !l.val else
    l.val
```
* `Strips11.flipLit_involutive`
  * axioms: propext
  * statement:

```
    flipLit_involutive (σ : Fin n → Bool) (l : Lit (Fin n)) : flipLit σ (flipLit σ l) = l
```
* `Strips11.flipLit_injective`
  * axioms: propext
  * statement:

```
    flipLit_injective (σ : Fin n → Bool) : Function.Injective (flipLit σ)
```
* `Strips11.flipLit_twin`
  * axioms: propext
  * statement:

```
    flipLit_twin (σ : Fin n → Bool) (l : Lit (Fin n)) : flipLit σ (Lit.twin l) = Lit.twin (flipLit σ l)
```
* `Strips11.flipState_sat`
  * axioms: propext
  * statement:

```
    flipState_sat (σ : Fin n → Bool) (s : State (Fin n)) (l : Lit (Fin n)) : (flipState σ s).Sat
    (flipLit σ l) ↔ s.Sat l
```
* `Strips11.flipState_set`
  * axioms: propext, Quot.sound
  * statement:

```
    flipState_set (σ : Fin n → Bool) (s : State (Fin n)) (l : Lit (Fin n)) : flipState σ (s.set l) =
    (flipState σ s).set (flipLit σ l)
```
* `Strips11.flipAction_pre`
  * axioms: none
  * statement:

```
    flipAction_pre (σ : Fin n → Bool) (a : Action (Fin n)) : (flipAction σ a).pre = flipLit σ a.pre
```
* `Strips11.flipAction_eff`
  * axioms: none
  * statement:

```
    flipAction_eff (σ : Fin n → Bool) (a : Action (Fin n)) : (flipAction σ a).eff = flipLit σ a.eff
```
* `Strips11.flipAction_involutive`
  * axioms: propext
  * statement:

```
    flipAction_involutive (σ : Fin n → Bool) (a : Action (Fin n)) : flipAction σ (flipAction σ a) = a
```
* `Strips11.flipAction_injective`
  * axioms: propext
  * statement:

```
    flipAction_injective (σ : Fin n → Bool) : Function.Injective (flipAction σ)
```
* `Strips11.flipState_step`
  * axioms: propext, Quot.sound
  * statement:

```
    flipState_step (σ : Fin n → Bool) (s : State (Fin n)) (a : Action (Fin n)) : flipState σ (step s a)
    = step (flipState σ s) (flipAction σ a)
```
* `Strips11.flipState_run`
  * axioms: propext, Quot.sound
  * statement:

```
    flipState_run (σ : Fin n → Bool) (s : State (Fin n)) (π : List (Action (Fin n))) : flipState σ (run
    s π) = run (flipState σ s) (π.map (flipAction σ))
```
* `Strips11.gauge_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_init (σ : Fin n → Bool) (T : Task (Fin n)) : (gauge σ T).init = flipState σ T.init
```
* `Strips11.gauge_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_goal (σ : Fin n → Bool) (T : Task (Fin n)) : (gauge σ T).goal = T.goal.image (flipLit σ)
```
* `Strips11.gauge_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_acts (σ : Fin n → Bool) (T : Task (Fin n)) : (gauge σ T).acts = T.acts.image (flipAction σ)
```
* `Strips11.mem_gauge_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_gauge_acts (σ : Fin n → Bool) (T : Task (Fin n)) (a : Action (Fin n)) : a ∈ (gauge σ T).acts ↔
    flipAction σ a ∈ T.acts
```
* `Strips11.gauge_acts_rev`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_acts_rev (σ : Fin n → Bool) (T : Task (Fin n)) (a : Action (Fin n)) : flipAction σ a ∈ (gauge
    σ T).acts ↔ a ∈ T.acts
```
* `Strips11.valid_map`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_map (σ : Fin n → Bool) (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) :
    (gauge σ T).Valid (flipState σ s) (π.map (flipAction σ)) ↔ T.Valid s π
```
* `Strips11.solves_map`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_map (σ : Fin n → Bool) (T : Task (Fin n)) (π : List (Action (Fin n))) (h : T.Solves π) :
    (gauge σ T).Solves (π.map (flipAction σ))
```
* `Strips11.gauge_involutive`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_involutive (σ : Fin n → Bool) (T : Task (Fin n)) : gauge σ (gauge σ T) = T
```
* `Strips11.solvable_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable_iff (σ : Fin n → Bool) (T : Task (Fin n)) : (gauge σ T).Solvable ↔ T.Solvable
```
* *`Strips11.minLen_gauge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_gauge (σ : Fin n → Bool) (T : Task (Fin n)) : minLen (gauge σ T) = minLen T
```
* *`Strips11.exists_gauge_init_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_gauge_init_false (T : Task (Fin n)) : ∃ T' : Task (Fin n), T'.init = (fun _ => false) ∧
    minLen T' = minLen T ∧ (T'.Solvable ↔ T.Solvable)
```
* `Strips11.gauge_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_goal_card (σ : Fin n → Bool) (T : Task (Fin n)) : (gauge σ T).goal.card = T.goal.card
```
* `Strips11.gauge_acts_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    gauge_acts_card (σ : Fin n → Bool) (T : Task (Fin n)) : (gauge σ T).acts.card = T.acts.card
```
* *`Strips11.minLen_le_of_init_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_init_false {f : ℕ → ℕ → ℕ} (h : ∀ (T : Task (Fin n)), T.init = (fun _ => false) →
    minLen T ≤ f n T.goal.card) (T : Task (Fin n)) : minLen T ≤ f n T.goal.card
```
* *`Strips11.polyPlans_of_init_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_init_false {p : ℕ → ℕ} (h : ∀ (T : Task (Fin n)), T.init = (fun _ => false) →
    T.Solvable → minLen T ≤ p n) : ∀ (T : Task (Fin n)), T.Solvable → minLen T ≤ p n
```
* `Strips11.solves_of_acts_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_acts_subset {T T' : Task (Fin n)} (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal)
    (hacts : T'.acts ⊆ T.acts) : T'.Solvable → T.Solvable
```
* *`Strips11.minLen_acts_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_acts_mono {T T' : Task (Fin n)} (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal) (hacts
    : T'.acts ⊆ T.acts) (hS : T'.Solvable) : minLen T ≤ minLen T'
```


### `Strips11/Grne2.lean` (26 theorems)

* `Strips11.Grne2.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 7)) : encv s < 128
```
* `Strips11.Grne2.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc E7.init) = 30
```
* `Strips11.Grne2.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 7), (∀ l ∈ E7.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Grne2.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ (if
    isRelocB a then 1 else 0) + rho (enc (step s a))
```
* *`Strips11.Grne2.E7_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_reloc_lower : ∀ π : List (Action (Fin 7)), E7.Solves π → 30 ≤ relocCount π
```
* `Strips11.Grne2.plan30_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan30_solves : E7.Solves plan30
```
* `Strips11.Grne2.plan30_len`
  * axioms: propext
  * statement:

```
    plan30_len : plan30.length = 30
```
* `Strips11.Grne2.E7_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_solvable : E7.Solvable
```
* `Strips11.Grne2.E7_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_minLen_le : minLen E7 ≤ 30
```
* `Strips11.Grne2.E7_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_minLen_ge : 30 ≤ minLen E7
```
* *`Strips11.Grne2.E7_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_minLen : minLen E7 = 30
```
* `Strips11.Grne2.E7_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_goal_card : E7.goal.card = 4
```
* `Strips11.Grne2.E7_goal_nonempty`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_goal_nonempty : E7.goal.Nonempty
```
* `Strips11.Grne2.p20_len`
  * axioms: propext
  * statement:

```
    p20_len : p20.length = 6
```
* `Strips11.Grne2.p31_len`
  * axioms: propext
  * statement:

```
    p31_len : p31.length = 4
```
* `Strips11.Grne2.p50_len`
  * axioms: propext
  * statement:

```
    p50_len : p50.length = 12
```
* `Strips11.Grne2.p61_len`
  * axioms: propext
  * statement:

```
    p61_len : p61.length = 7
```
* `Strips11.Grne2.p20_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p20_solves : (restrictTask E7 ⟨2, false⟩).Solves p20
```
* `Strips11.Grne2.p31_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p31_solves : (restrictTask E7 ⟨3, true⟩).Solves p31
```
* `Strips11.Grne2.p50_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p50_solves : (restrictTask E7 ⟨5, false⟩).Solves p50
```
* `Strips11.Grne2.p61_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p61_solves : (restrictTask E7 ⟨6, true⟩).Solves p61
```
* `Strips11.Grne2.E7_sub_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_sub_le : ∀ l ∈ E7.goal, minLen (restrictTask E7 l) ≤ 12
```
* *`Strips11.Grne2.E7_every_deletion_expensive`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_every_deletion_expensive : ∀ l ∈ E7.goal, 2 * 7 + minLen (restrictTask E7 l) < minLen E7
```
* *`Strips11.Grne2.not_GRne_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRne_two : ¬ Increment.GRne 2
```
* *`Strips11.Grne2.not_GRne_two'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRne_two' : ¬ GRne 2
```
* *`Strips11.Grne2.E7_increment_profile`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    E7_increment_profile : ∀ l ∈ E7.goal, minLen E7 - minLen (restrictTask E7 l) ≥ 18
```


### `Strips11/GuardDet.lean` (13 theorems)

* `Strips11.GuardDet.guard_unique`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    guard_unique {T : Task (Fin n)} (hgd : PreDetermined T) (v : Fin n) : ∃ g : Bool, ∀ c ∈ T.acts,
    c.pre.var = v → c.pre.val = g
```
* `Strips11.GuardDet.valid_at`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_at {T : Task (Fin n)} {s : State (Fin n)} {α β : List (Action (Fin n))} {c : Action (Fin n)}
    (h : T.Valid s (α ++ (c :: β))) : c ∈ T.acts ∧ (run s α).Sat c.pre
```
* `Strips11.GuardDet.exists_append_cons_of_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_append_cons_of_mem {α : Type} : ∀ {l : List α} {c : α}, c ∈ l → ∃ l₁ l₂ : List α, l = l₁ ++
    (c :: l₂) | [], c, h =>
```
* `Strips11.GuardDet.exists_three_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_three_cons {α : Type} : ∀ {l : List α}, 3 ≤ l.length → ∃ (a b c : α) (L₂ : List α), l = a ::
    b :: c :: L₂ | [], h =>
```
* *`Strips11.GuardDet.no_block_of_guard`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_block_of_guard {T : Task (Fin n)} {π : List (Action (Fin n))} (hsol : T.Solves π) (hmin : ∀ π' :
    List (Action (Fin n)), T.Solves π' → π.length ≤ π'.length) {π₁ σ π₂ : List (Action (Fin n))} {a b :
    Action (Fin n)} {v : Fin n} {g : Bool} (hdec : π = π₁ ++ (a :: (σ ++ (b :: π₂)))) (haW : a.eff.var =
    v) (hbW : b.eff.var = v) (hσW : ∀ c ∈ σ, c.eff.var ≠ v) (hg : ∀ c ∈ T.acts, c.pre.var = v →
    c.pre.val = g) (hne : a.eff.val ≠ g) : False
```
* *`Strips11.GuardDet.writes_card_le_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_card_le_two {T : Task (Fin n)} (hgd : PreDetermined T) {π : List (Action (Fin n))} (hsol :
    T.Solves π) (hlen : π.length = Witness.minLen T) (v : Fin n) : (π.filter (fun a => a.eff.var =
    v)).length ≤ 2
```
* *`Strips11.GuardDet.length_le_two_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_two_mul {T : Task (Fin n)} (hgd : PreDetermined T) {π : List (Action (Fin n))} (hsol :
    T.Solves π) (hlen : π.length = Witness.minLen T) : π.length ≤ 2 * n
```
* *`Strips11.GuardDet.minLen_le_two_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_mul (T : Task (Fin n)) (hgd : PreDetermined T) (hT : T.Solvable) : Witness.minLen T ≤
    2 * n
```
* `Strips11.GuardDet.exTask_mem1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_mem1 : exA ∈ exTask.acts
```
* `Strips11.GuardDet.exTask_preDetermined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_preDetermined : PreDetermined exTask
```
* `Strips11.GuardDet.exTask_not_effectsDetermined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_not_effectsDetermined : ¬ DetEffect.EffectsDetermined exTask
```
* `Strips11.GuardDet.exTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_solves : exTask.Solves [exA]
```
* `Strips11.GuardDet.exTask_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_minLen : Witness.minLen exTask = 1
```


### `Strips11/Hamming.lean` (42 theorems)

* *`Strips11.Increment.not_GR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GR (C : ℕ) : ¬ GR C
```
* *`Strips11.Increment.minLen_le_of_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_GRne (C : ℕ) (hGR : GRne C) (n : ℕ) : ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k →
    minLen T ≤ C * n * T.goal.card
```
* *`Strips11.Increment.polyPlans_of_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_GRne (C : ℕ) (hGR : GRne C) : PolyPlans
```
* *`Strips11.Increment.inNP_of_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_GRne (C : ℕ) (hGR : GRne C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Increment.GRne_of_GRU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    GRne_of_GRU {C : ℕ} (h : GRU C) : GRne C
```
* `Strips11.Increment.mem_fullGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_fullGoal {x : State (Fin n)} {l : Lit (Fin n)} (h : l ∈ fullGoal x) : x.Sat l
```
* `Strips11.Increment.fullGoal_sat_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fullGoal_sat_iff {x s : State (Fin n)} : (∀ l ∈ fullGoal x, s.Sat l) ↔ s = x
```
* `Strips11.Increment.solves_fullTask_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_fullTask_iff {A : Finset (Action (Fin n))} {y x : State (Fin n)} {π : List (Action (Fin n))}
    : (fullTask A y x).Solves π ↔ (fullTask A y x).Valid y π ∧ run y π = x
```
* *`Strips11.Increment.minLen_restrict_fullTask_eq_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_restrict_fullTask_eq_zero {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v : Fin n}
    (hoff : ∀ w : Fin n, w ≠ v → y w = x w) : minLen (restrictTask (fullTask A y x) (⟨v, x v⟩ : Lit (Fin
    n))) = 0
```
* *`Strips11.Increment.dist_eq_increment`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dist_eq_increment {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v : Fin n} (hoff : ∀ w : Fin
    n, w ≠ v → y w = x w) : minLen (fullTask A y x) - minLen (restrictTask (fullTask A y x) (⟨v, x v⟩ :
    Lit (Fin n))) = dist A y x
```
* *`Strips11.Increment.minLen_fullTask_le_of_GRU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_fullTask_le_of_GRU {C : ℕ} (h : GRU C) {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v
    : Fin n} (hoff : ∀ w : Fin n, w ≠ v → y w = x w) (hsol : (fullTask A y x).Solvable) : minLen
    (fullTask A y x) ≤ C * n
```
* `Strips11.Increment.dist_le_of_GRU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dist_le_of_GRU {C : ℕ} (h : GRU C) {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v : Fin n}
    (hoff : ∀ w : Fin n, w ≠ v → y w = x w) (hsol : (fullTask A y x).Solvable) : dist A y x ≤ C * n
```
* *`Strips11.Increment.not_GRU_of_dist_gt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRU_of_dist_gt {C : ℕ} {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v : Fin n} (hoff : ∀
    w : Fin n, w ≠ v → y w = x w) (hsol : (fullTask A y x).Solvable) (hgt : C * n < dist A y x) : ¬ GRU
    C
```
* *`Strips11.Increment.minLen_le_of_singleton_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_singleton_goal {C : ℕ} (h : GRne C) {T : Task (Fin n)} {l : Lit (Fin n)} (hgoal :
    T.goal = {l}) (hsol : T.Solvable) : minLen T ≤ C * n
```
* *`Strips11.Increment.valid_of_noBreak`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_noBreak {T : Task (Fin n)} : ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, NoBreak π →
    (∀ a ∈ π, a ∈ T.acts) → (∀ a ∈ π, s.Sat a.pre) → T.Valid s π
```
* `Strips11.Increment.run_sat_iff`
  * axioms: propext
  * statement:

```
    run_sat_iff {l : Lit (Fin n)} : ∀ (π : List (Action (Fin n))) (s : State (Fin n)), (∀ a ∈ π,
    a.eff.var = l.var → a.eff = l) → ((run s π).Sat l ↔ ((∃ a ∈ π, a.eff = l) ∨ s.Sat l))
```
* `Strips11.Increment.eq_of_mem_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eq_of_mem_goal {T : Task (Fin n)} (hcons : Cons T) {l l' : Lit (Fin n)} (h : l ∈ T.goal) (h' : l' ∈
    T.goal) (hvar : l.var = l'.var) : l = l'
```
* *`Strips11.Increment.goal_of_spawnCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SpawnCert T π) (hcons : Cons
    T) : ∀ l ∈ T.goal, (run T.init π).Sat l
```
* *`Strips11.Increment.solves_of_spawnCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SpawnCert T π) (hcons : Cons
    T) : T.Solves π
```
* `Strips11.Increment.length_le_card_of_nodup`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_card_of_nodup {G : Finset (Lit (Fin n))} {π : List (Action (Fin n))} (hnd : (π.map (fun a
    => a.eff)).Nodup) (hsub : ∀ a ∈ π, a.eff ∈ G) : π.length ≤ G.card
```
* *`Strips11.Increment.exists_plan_le_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_le_card {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SpawnCert T π) (hcons : Cons
    T) : ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length ≤ T.goal.card
```
* `Strips11.Increment.solvable_of_spawnCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SpawnCert T π) (hcons :
    Cons T) : T.Solvable
```
* *`Strips11.Increment.not_Dichotomy`
  * axioms: propext, Quot.sound
  * statement:

```
    not_Dichotomy (c₁ c₂ : ℕ) : ¬ Dichotomy c₁ c₂
```
* *`Strips11.Increment.dichotomy_product_bound_on`
  * axioms: propext
  * statement:

```
    dichotomy_product_bound_on {Realises : ℕ → TrapData → Prop} {c₁ c₂ : ℕ} (h : DichotomyOn Realises c₁
    c₂) {n : ℕ} {d : TrapData} (hr : Realises n d) : d.kappa * d.sigma ≤ max c₁ c₂ * n
```
* `Strips11.Increment.dichotomyOn_nonvacuous`
  * axioms: propext, Quot.sound
  * statement:

```
    dichotomyOn_nonvacuous : DichotomyOn (fun n d => d.kappa ≤ n ∧ d.sigma = 0) 0 0
```
* `Strips11.Increment.exTask_spawnCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_spawnCert : SpawnCert exTask exPlan
```
* `Strips11.Increment.exTask_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_cons : Cons exTask
```
* `Strips11.Increment.exTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_solves : ∃ π : List (Action (Fin 1)), exTask.Solves π ∧ π.length ≤ exTask.goal.card
```
* `Strips11.Increment.exTask_not_rankable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_not_rankable (rk : Lit (Fin 1) → ℕ) : ¬ IsRank exTask rk
```
* `Strips11.Increment.exTask_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_minLen : minLen exTask = 1
```
* *`Strips11.Increment.not_GRne_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRne_zero : ¬ GRne 0
```
* `Strips11.Increment.applyW_bot`
  * axioms: Quot.sound
  * statement:

```
    applyW_bot (s : State (Fin n)) : applyW (fun _ => none) s = s
```
* `Strips11.Increment.applyW_set`
  * axioms: propext, Quot.sound
  * statement:

```
    applyW_set (w : Cfg (Fin n)) (s : State (Fin n)) (l : Lit (Fin n)) : applyW (w.set l) s = (applyW w
    s).set l
```
* *`Strips11.Increment.valid_of_preOk`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_preOk (T : Task (Fin n)) : ∀ {w : Cfg (Fin n)} {π : List (Action (Fin n))}, PreOk T w π →
    (∀ a ∈ π, a ∈ T.acts) → T.Valid (applyW w T.init) π
```
* *`Strips11.Increment.solves_of_supplyCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_supplyCert {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SupplyCert T π) (hcons :
    Cons T) : T.Solves π
```
* *`Strips11.Increment.exists_plan_le_card_of_supplyCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_le_card_of_supplyCert {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SupplyCert T
    π) (hcons : Cons T) : ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length ≤ T.goal.card
```
* `Strips11.Increment.supTask_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supTask_cons : Cons supTask
```
* `Strips11.Increment.supTask_supplyCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supTask_supplyCert : SupplyCert supTask supPlan
```
* `Strips11.Increment.supTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supTask_solves : ∃ π : List (Action (Fin 2)), supTask.Solves π ∧ π.length ≤ supTask.goal.card
```
* `Strips11.Increment.supTask_not_rankable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supTask_not_rankable (rk : Lit (Fin 2) → ℕ) : ¬ IsRank supTask rk
```
* *`Strips11.Increment.preOk_of_noBreak`
  * axioms: propext, Quot.sound
  * statement:

```
    preOk_of_noBreak {T : Task (Fin n)} : ∀ (π : List (Action (Fin n))) (w : Cfg (Fin n)), (∀ a ∈ π, w
    a.pre.var = none) → (∀ a ∈ π, T.init.Sat a.pre) → NoBreak π → PreOk T w π
```
* `Strips11.Increment.supplyCert_of_spawnCert`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    supplyCert_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))} (h : SpawnCert T π) :
    SupplyCert T π where acts
```


### `Strips11/Hole6.lean` (15 theorems)

* `Strips11.HoleSix.rho6_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho6_init : rho6 (Hole8.enc T6.init) = 51
```
* `Strips11.HoleSix.rho6_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho6_goal : ∀ s : State (Fin 8), (∀ l ∈ T6.goal, s.Sat l) → rho6 (Hole8.enc s) = 0
```
* `Strips11.HoleSix.rho6_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho6_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ Hole8.actL → s.Sat a.pre → rho6
    (Hole8.enc s) ≤ (if isRelocB a then 1 else 0) + rho6 (Hole8.enc (step s a))
```
* *`Strips11.HoleSix.T6_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_reloc_lower : ∀ π : List (Action (Fin 8)), T6.Solves π → 51 ≤ relocCount π
```
* `Strips11.HoleSix.plan51_solves6`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan51_solves6 : T6.Solves Hole8.plan51
```
* `Strips11.HoleSix.T6_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_solvable : T6.Solvable
```
* `Strips11.HoleSix.T6_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_goal_card : T6.goal.card = 6
```
* *`Strips11.HoleSix.T6_violates`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_violates : 8 * T6.goal.card < 51
```
* *`Strips11.HoleSix.not_reloc_le_n_mul_goalCard`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_reloc_le_n_mul_goalCard : ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ π : List (Action (Fin
    n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card
```
* *`Strips11.HoleSix.T6_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_minLen : minLen T6 = 51
```
* `Strips11.HoleSix.flat_profile`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flat_profile : minLen T6 = minLen Hole8.T8
```
* *`Strips11.HoleSix.no_len_le_n_mul_goalCard`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_len_le_n_mul_goalCard : ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ π : List (Action (Fin n)),
    T.Solves π ∧ π.length ≤ n * T.goal.card
```
* `Strips11.HoleSix.T6_hasRelCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_hasRelCycle : RelocCycle.HasRelCycle T6
```
* *`Strips11.HoleSix.T6_not_rankable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_not_rankable : ¬ ∃ rk : Lit (Fin 8) → ℕ, ∀ a ∈ T6.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk
    a.pre
```
* `Strips11.HoleSix.T6_reloc_le_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_reloc_le_sq : ∃ π : List (Action (Fin 8)), T6.Solves π ∧ relocCount π ≤ 8 * 8
```


### `Strips11/Hole8.lean` (14 theorems)

* `Strips11.Hole8.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.Hole8.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T8.init) = 51
```
* `Strips11.Hole8.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T8.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Hole8.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ (if
    isRelocB a then 1 else 0) + rho (enc (step s a))
```
* *`Strips11.Hole8.T8_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_reloc_lower : ∀ π : List (Action (Fin 8)), T8.Solves π → 51 ≤ relocCount π
```
* `Strips11.Hole8.plan51_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan51_solves : T8.Solves plan51
```
* `Strips11.Hole8.plan51_len`
  * axioms: propext
  * statement:

```
    plan51_len : plan51.length = 51
```
* `Strips11.Hole8.T8_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_solvable : T8.Solvable
```
* `Strips11.Hole8.T8_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_minLen_le : minLen T8 ≤ 51
```
* `Strips11.Hole8.T8_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_minLen_ge : 51 ≤ minLen T8
```
* *`Strips11.Hole8.T8_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_minLen : minLen T8 = 51
```
* `Strips11.Hole8.T8_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_goal_card : T8.goal.card = 7
```
* *`Strips11.Hole8.T8_sharp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_sharp : T8.goal.card ≤ 8 - 1 ∧ 79 * 8 ^ 2 ≤ 100 * minLen T8
```
* `Strips11.Hole8.T8_reloc_sharp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T8_reloc_sharp : ∀ π : List (Action (Fin 8)), T8.Solves π → 79 * 8 ^ 2 ≤ 100 * relocCount π
```


### `Strips11/HoleBound.lean` (29 theorems)

* `Strips11.Witness.run_concat_last`
  * axioms: none
  * statement:

```
    run_concat_last (s : State (Fin n)) (π : List (Action (Fin n))) (a : Action (Fin n)) : run s (π ++
    [a]) = (run s π).set a.eff
```
* `Strips11.Witness.valid_concat_last`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_concat_last (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) (a : Action
    (Fin n)) : T.Valid s (π ++ [a]) ↔ T.Valid s π ∧ a ∈ T.acts ∧ (run s π).Sat a.pre
```
* `Strips11.Witness.valid_restrictTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_restrictTask (T : Task (Fin n)) (l : Lit (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action
    (Fin n))), (restrictTask T l).Valid s π ↔ T.Valid s π | _, [] => Iff.rfl | s, a :: t => and_congr
    Iff.rfl (and_congr Iff.rfl (valid_restrictTask T l (step s a) t)) /-! ### States -/ /-- Two states
    that agree off a literal's variable and both assign that variable the literal's value coincide. -/
    theorem eq_set_of_agree {s y : State (Fin n)} {l : Lit (Fin n)} (h : ∀ v : Fin n, v ≠ l.var → y v =
    s v) (hv : y l.var = l.val) : y = s.set l
```
* `Strips11.Witness.eq_set_of_agree`
  * axioms: propext, Quot.sound
  * statement:

```
    eq_set_of_agree {s y : State (Fin n)} {l : Lit (Fin n)} (h : ∀ v : Fin n, v ≠ l.var → y v = s v) (hv
    : y l.var = l.val) : y = s.set l
```
* `Strips11.Witness.set_congr_of_agree`
  * axioms: propext, Quot.sound
  * statement:

```
    set_congr_of_agree {s y : State (Fin n)} {l : Lit (Fin n)} (h : ∀ v : Fin n, v ≠ l.var → y v = s v)
    : y.set l = s.set l
```
* `Strips11.Witness.lit_eq_of_var_val`
  * axioms: propext
  * statement:

```
    lit_eq_of_var_val {l l' : Lit (Fin n)} (hv : l.var = l'.var) (hval : l.val = l'.val) : l = l'
```
* `Strips11.Witness.goal_var_surj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_var_surj {T : Task (Fin n)} (hcard : T.goal.card = n) (hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal,
    l.var = l'.var → l = l') : ∀ v : Fin n, ∃ l ∈ T.goal, l.var = v
```
* `Strips11.Witness.eq_of_total_goal_sat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eq_of_total_goal_sat {T : Task (Fin n)} {t y : State (Fin n)} (hcard : T.goal.card = n) (hcons : ∀ l
    ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') (ht : ∀ l ∈ T.goal, t.Sat l) (hy : ∀ l ∈ T.goal,
    y.Sat l) : y = t
```
* *`Strips11.Witness.minLen_le_succ_of_total_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_succ_of_total_goal {T : Task (Fin n)} (hsol : T.Solvable) (hcard : T.goal.card = n) (hn :
    0 < n) : ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1
```
* `Strips11.Witness.minLen_le_of_HoleGRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_HoleGRne (C : ℕ) (h : HoleGRne C) (n : ℕ) : ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card =
    k → minLen T ≤ C * n * T.goal.card
```
* `Strips11.Witness.holeBound_of_HoleGRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_of_HoleGRne (C : ℕ) (h : HoleGRne C) : HoleBound C
```
* *`Strips11.Witness.minLen_le_of_holeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_holeBound (C : ℕ) (h : HoleBound C) (n : ℕ) (T : Task (Fin n)) (hT : T.Solvable) :
    minLen T ≤ C * n * n + 1
```
* *`Strips11.Witness.polyPlans_of_holeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_holeBound (C : ℕ) (h : HoleBound C) : PolyPlans
```
* *`Strips11.Witness.inNP_of_holeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_holeBound (C : ℕ) (h : HoleBound C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Witness.writesTo_self`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writesTo_self {T : Task (Fin n)} {a : Action (Fin n)} (ha : a ∈ T.acts) : WritesTo T a.pre a.eff
```
* `Strips11.Witness.reachSet_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_zero (T : Task (Fin n)) (s : State (Fin n)) (l : Lit (Fin n)) : l ∈ reachSet T s 0 ↔ s.Sat
    l
```
* `Strips11.Witness.reachSet_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_succ (T : Task (Fin n)) (s : State (Fin n)) (m : ℕ) (l : Lit (Fin n)) : l ∈ reachSet T s (m
    + 1) ↔ l ∈ reachSet T s m ∨ ∃ p ∈ reachSet T s m, WritesTo T p l
```
* `Strips11.Witness.reachSet_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_mono (T : Task (Fin n)) (s : State (Fin n)) : ∀ m : ℕ, reachSet T s m ⊆ reachSet T s (m +
    1)
```
* `Strips11.Witness.reachSet_mono_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_mono_le (T : Task (Fin n)) (s : State (Fin n)) : ∀ {m m' : ℕ}, m ≤ m' → reachSet T s m ⊆
    reachSet T s m'
```
* `Strips11.Witness.writesTo_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writesTo_step (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} {p l : Lit (Fin n)} (hp : p ∈ reachSet
    T s m) (hw : WritesTo T p l) : l ∈ reachSet T s (m + 1)
```
* `Strips11.Witness.clo_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    clo_mono (T : Task (Fin n)) {A B : Finset (Lit (Fin n))} (h : A ⊆ B) : (Finset.univ.filter (fun l =>
    ∃ p ∈ A, WritesTo T p l)) ⊆ (Finset.univ.filter (fun l => ∃ p ∈ B, WritesTo T p l))
```
* `Strips11.Witness.lit_eq_of_sat_set`
  * axioms: propext
  * statement:

```
    lit_eq_of_sat_set {s : State (Fin n)} {a : Action (Fin n)} {l : Lit (Fin n)} (h : (s.set a.eff).Sat
    l) (hv : l.var = a.eff.var) : l = a.eff
```
* `Strips11.Witness.plan_of_reach`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_of_reach (T : Task (Fin n)) (s : State (Fin n)) : ∀ (m : ℕ) (l : Lit (Fin n)), l ∈ reachSet T s
    m → ∃ π : List (Action (Fin n)), T.Valid s π ∧ (run s π).Sat l ∧ π.length ≤ m
```
* `Strips11.Witness.reach_of_plan`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_of_plan (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))) (l : Lit (Fin
    n)), T.Valid s π → (run s π).Sat l → ∃ m, l ∈ reachSet T s m
```
* `Strips11.Witness.card_lit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_lit (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n
```
* `Strips11.Witness.reachSet_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_card_le (T : Task (Fin n)) (s : State (Fin n)) (m : ℕ) : (reachSet T s m).card ≤ 2 * n
```
* `Strips11.Witness.reachSet_stabilises`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_stabilises (T : Task (Fin n)) (s : State (Fin n)) : reachSet T s (2 * n) = reachSet T s (2
    * n + 1)
```
* `Strips11.Witness.reachSet_le_two_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_le_two_n (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} {l : Lit (Fin n)} (hl : l ∈
    reachSet T s m) : l ∈ reachSet T s (2 * n)
```
* *`Strips11.Witness.minLen_le_two_n_of_goal_card_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_n_of_goal_card_le_one {T : Task (Fin n)} (hsol : T.Solvable) (hgoal : T.goal.card ≤ 1)
    : minLen T ≤ 2 * n
```


### `Strips11/HubCert.lean` (7 theorems)

* `Strips11.HubCert.rw_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rw_init : rw (EngCert9.enc EngCert9.T.init) = 55
```
* `Strips11.HubCert.rw_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rw_goal : ∀ s : State (Fin 9), (∀ l ∈ EngCert9.T.goal, s.Sat l) → rw (EngCert9.enc s) = 0
```
* `Strips11.HubCert.rw_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rw_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ EngCert9.actL → s.Sat a.pre → rw
    (EngCert9.enc s) ≤ w a + rw (EngCert9.enc (step s a))
```
* `Strips11.HubCert.wlength_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    wlength_lower_aux : ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), EngCert9.T.Valid s π → (∀ l ∈
    EngCert9.T.goal, (run s π).Sat l) → rw (EngCert9.enc s) ≤ (π.map w).sum | s, [], _, hg =>
```
* *`Strips11.HubCert.hub_forced`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hub_forced (π : List (Action (Fin 9))) (h : EngCert9.T.Solves π) : 55 ≤ (π.map w).sum
```
* `Strips11.HubCert.hub_forced_attained`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hub_forced_attained : (EngCert9.plan.map w).sum = 55
```
* `Strips11.HubCert.track_le_ten`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    track_le_ten (π : List (Action (Fin 9))) (h : EngCert9.T.Solves π) (hlen : π.length = 65) : π.length
    - (π.map w).sum ≤ 10
```


### `Strips11/Interface.lean` (29 theorems)

* `Strips11.Interface.agree_refl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_refl (s : State V) (S : Finset V) : Agree s s S
```
* `Strips11.Interface.Agree.symm`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    symm {s t : State V} {S : Finset V} (h : Agree s t S) : Agree t s S
```
* `Strips11.Interface.Agree.trans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    trans {s t r : State V} {S : Finset V} (h₁ : Agree s t S) (h₂ : Agree t r S) : Agree s r S
```
* `Strips11.Interface.sat_congr`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sat_congr {s t : State V} {S : Finset V} (h : Agree s t S) {l : Lit V} (hl : l.var ∈ S) : (s.Sat l ↔
    t.Sat l)
```
* `Strips11.Interface.agree_step_self`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_step_self {s : State V} {S : Finset V} {a : Action V} (he : a.eff.var ∉ S) : Agree s (step s
    a) S
```
* `Strips11.Interface.agree_step_in`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_step_in {s t : State V} {S : Finset V} (h : Agree s t S) {a : Action V} (he : a.eff.var ∈ S) :
    Agree (step s a) (step t a) S
```
* `Strips11.Interface.agree_step_out`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_step_out {s t : State V} {S : Finset V} (h : Agree s t S) {a : Action V} (he : a.eff.var ∉ S)
    : Agree (step s a) (step t a) S
```
* `Strips11.Interface.agree_run_of_noWrite`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_run_of_noWrite {s t : State V} {S : Finset V} (h : Agree s t S) : ∀ π : List (Action V), (∀ a
    ∈ π, a.eff.var ∉ S) → Agree (run s π) (run t π) S | [], _ => h | a :: tl, hw =>
```
* `Strips11.Interface.agree_run_nil`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_run_nil {s : State V} {S : Finset V} : ∀ (π : List (Action V)), (∀ a ∈ π, a.eff.var ∉ S) →
    Agree (run s π) s S | [], _ => agree_refl s S | a :: tl, h =>
```
* `Strips11.Interface.agree_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_run {s t : State V} {S : Finset V} : ∀ (π : List (Action V)), (∀ a ∈ π, a.pre.var ∈ S ∧
    a.eff.var ∈ S) → Agree s t S → Agree (run s π) (run t π) S | [], _, h => h | a :: tl, hl, h =>
```
* `Strips11.Interface.valid_of_agree`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_agree {T : Task V} {s t : State V} {S : Finset V} : ∀ (π : List (Action V)), (∀ a ∈ π,
    a.pre.var ∈ S ∧ a.eff.var ∈ S) → Agree s t S → (T.Valid s π ↔ T.Valid t π) | [], _, _ => Iff.rfl | a
    :: tl, hl, h =>
```
* `Strips11.Interface.agree_run_filter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    agree_run_filter {S : Finset V} (p : Action V → Bool) : ∀ (π : List (Action V)) (s : State V), (∀ a
    ∈ π, p a = true → a.pre.var ∈ S ∧ a.eff.var ∈ S) → (∀ a ∈ π, p a = false → a.eff.var ∉ S) → Agree
    (run s π) (run s (π.filter p)) S | [], s, _, _ => agree_refl s S | a :: tl, s, ht, hf =>
```
* `Strips11.Interface.mem_sub_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_sub_acts {T : Task V} {S : Finset V} {a : Action V} : a ∈ (sub T S).acts ↔ a ∈ T.acts ∧
    a.pre.var ∈ S ∧ a.eff.var ∈ S
```
* `Strips11.Interface.mem_sub_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_sub_goal {T : Task V} {S : Finset V} {l : Lit V} : l ∈ (sub T S).goal ↔ l ∈ T.goal ∧ l.var ∈ S
```
* `Strips11.Interface.sub_acts_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sub_acts_subset (T : Task V) (S : Finset V) : (sub T S).acts ⊆ T.acts
```
* `Strips11.Interface.sub_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sub_init (T : Task V) (S : Finset V) : (sub T S).init = T.init
```
* `Strips11.Interface.valid_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_mono {T T' : Task V} (h : T'.acts ⊆ T.acts) : ∀ {s : State V} {π : List (Action V)}, T'.Valid
    s π → T.Valid s π | _, [], _ => trivial | s, a :: tl, hv =>
```
* `Strips11.Interface.valid_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_sub {T : Task V} {S : Finset V} : ∀ {s : State V} {π : List (Action V)}, (∀ a ∈ π, a.pre.var ∈
    S ∧ a.eff.var ∈ S) → T.Valid s π → (sub T S).Valid s π | _, [], _, _ => trivial | s, a :: tl, hl, hv
    =>
```
* `Strips11.Interface.valid_filter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_filter {T : Task V} {S : Finset V} (p : Action V → Bool) : ∀ {s : State V} {π : List (Action
    V)}, (∀ a ∈ π, p a = true → a.pre.var ∈ S ∧ a.eff.var ∈ S) → (∀ a ∈ π, p a = false → a.eff.var ∉ S)
    → T.Valid s π → T.Valid s (π.filter p) | _, [], _, _, _ => trivial | s, a :: tl, ht, hf, hv =>
```
* `Strips11.Interface.length_filter_add`
  * axioms: propext, Quot.sound
  * statement:

```
    length_filter_add (p : Action V → Bool) : ∀ π : List (Action V), (π.filter p).length + (π.filter
    (fun a => !p a)).length = π.length | [] => rfl | a :: tl =>
```
* `Strips11.Interface.filter_solves_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    filter_solves_sub {S : Finset V} (p : Action V → Bool) (htrue : ∀ a ∈ T.acts, p a = true → a.pre.var
    ∈ S ∧ a.eff.var ∈ S) (hfalse : ∀ a ∈ T.acts, p a = false → a.eff.var ∉ S) {π : List (Action V)} (hπ
    : T.Solves π) : (sub T S).Solves (π.filter p)
```
* *`Strips11.Interface.minLen_le_add_of_plans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_add_of_plans (hact : ∀ a ∈ T.acts, (a.pre.var ∈ X ∧ a.eff.var ∈ X) ∨ (a.pre.var ∈ Y ∧
    a.eff.var ∈ Y)) (hI : ∀ a ∈ T.acts, a.eff.var ∉ X ∩ Y) (hgoal : ∀ l ∈ T.goal, l.var ∈ X ∨ l.var ∈ Y)
    {π₁ π₂ : List (Action V)} (h₁ : (sub T X).Solves π₁) (h₂ : (sub T Y).Solves π₂) : SumTask.minLen T ≤
    π₁.length + π₂.length
```
* *`Strips11.Interface.le_minLen_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    le_minLen_add (hT : T.Solvable) (hact : ∀ a ∈ T.acts, (a.pre.var ∈ X ∧ a.eff.var ∈ X) ∨ (a.pre.var ∈
    Y ∧ a.eff.var ∈ Y)) (hI : ∀ a ∈ T.acts, a.eff.var ∉ X ∩ Y) (hgoal : ∀ l ∈ T.goal, l.var ∈ X ∨ l.var
    ∈ Y) : SumTask.minLen (sub T X) + SumTask.minLen (sub T Y) ≤ SumTask.minLen T
```
* *`Strips11.Interface.minLen_add_of_readOnly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_add_of_readOnly (hT : T.Solvable) (hact : ∀ a ∈ T.acts, (a.pre.var ∈ X ∧ a.eff.var ∈ X) ∨
    (a.pre.var ∈ Y ∧ a.eff.var ∈ Y)) (hI : ∀ a ∈ T.acts, a.eff.var ∉ X ∩ Y) (hgoal : ∀ l ∈ T.goal, l.var
    ∈ X ∨ l.var ∈ Y) : SumTask.minLen T = SumTask.minLen (sub T X) + SumTask.minLen (sub T Y)
```
* `Strips11.NoTruth.step_allFalse`
  * axioms: propext, Quot.sound
  * statement:

```
    step_allFalse {a : Action V} (hp : a.pre.val = false → a.eff.val = false) (happ : (allFalse V).Sat
    a.pre) : step (allFalse V) a = allFalse V
```
* `Strips11.NoTruth.run_allFalse`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run_allFalse {T : Task V} (hinit : T.init = allFalse V) (hA : ∀ a ∈ T.acts, a.pre.val = false →
    a.eff.val = false) : ∀ π, T.Valid T.init π → run T.init π = T.init | [], _ => rfl | a :: tl, hv =>
```
* *`Strips11.NoTruth.not_solvable_of_needsTrue`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_solvable_of_needsTrue {T : Task V} (hinit : T.init = allFalse V) (hA : ∀ a ∈ T.acts, a.pre.val =
    false → a.eff.val = false) {v : V} (hg : (⟨v, true⟩ : Lit V) ∈ T.goal) : ¬ T.Solvable
```
* *`Strips11.NoTruth.not_solvable_of_fixed`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_solvable_of_fixed {T : Task V} {v : V} {b : Bool} (hfixed : ∀ a ∈ T.acts, a.eff.var ≠ v) (hg :
    (⟨v, b⟩ : Lit V) ∈ T.goal) (hne : T.init v ≠ b) : ¬ T.Solvable
```
* *`Strips11.NoTruth.laneTask_not_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    laneTask_not_solvable (L : ℕ) : ¬ (laneTask L).Solvable
```


### `Strips11/Justify.lean` (57 theorems)

* `Strips11.Justify.eq_take_getElem_take_getElem_drop`
  * axioms: propext, Quot.sound
  * statement:

```
    eq_take_getElem_take_getElem_drop {α : Type*} {π : List α} {i j : ℕ} (hi : i < π.length) (hj : j <
    π.length) (hij : i < j) : π = π.take i ++ π[i] :: (π.drop (i + 1)).take (j - (i + 1)) ++ π[j] ::
    π.drop (j + 1)
```
* `Strips11.Justify.exists_index_of_mem_take_drop`
  * axioms: propext, Quot.sound
  * statement:

```
    exists_index_of_mem_take_drop {α : Type*} {π : List α} {i j : ℕ} {c : α} (hc : c ∈ (π.drop (i +
    1)).take (j - (i + 1))) : ∃ k, i < k ∧ k < j ∧ π[k]? = some c
```
* `Strips11.Justify.effAt_getElem`
  * axioms: propext
  * statement:

```
    effAt_getElem {π : List (Action (Fin n))} {j : ℕ} (h : j < π.length) : effAt π j = some
    (π[j]'h).eff.var
```
* `Strips11.Justify.preAt_getElem`
  * axioms: propext
  * statement:

```
    preAt_getElem {π : List (Action (Fin n))} {j : ℕ} (h : j < π.length) : preAt π j = some
    (π[j]'h).pre.var
```
* `Strips11.Justify.lt_length_of_effAt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lt_length_of_effAt {π : List (Action (Fin n))} {j : ℕ} {v : Fin n} (h : effAt π j = some v) : j <
    π.length
```
* `Strips11.Justify.lt_length_of_preAt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lt_length_of_preAt {π : List (Action (Fin n))} {j : ℕ} {v : Fin n} (h : preAt π j = some v) : j <
    π.length
```
* `Strips11.Justify.nxt_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_le (π : List (Action (Fin n))) (i : Fin π.length) : nxt π i ≤ π.length
```
* `Strips11.Justify.nxt_lt_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_lt_iff (π : List (Action (Fin n))) (i : Fin π.length) : nxt π i < π.length ↔ ∃ j, i.1 < j ∧
    effAt π j = some (wvar π i)
```
* `Strips11.Justify.nxt_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_spec (π : List (Action (Fin n))) (i : Fin π.length) (h : nxt π i < π.length) : effAt π (nxt π i)
    = some (wvar π i)
```
* `Strips11.Justify.nxt_min`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_min (π : List (Action (Fin n))) (i : Fin π.length) {k : ℕ} (h1 : i.1 < k) (h2 : k < nxt π i) :
    effAt π k ≠ some (wvar π i)
```
* `Strips11.Justify.nxt_le_of`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_le_of (π : List (Action (Fin n))) (i : Fin π.length) {j : ℕ} (h1 : i.1 < j) (h2 : effAt π j =
    some (wvar π i)) : nxt π i ≤ j
```
* `Strips11.Justify.nxt_le_of_eff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_le_of_eff (π : List (Action (Fin n))) (i : Fin π.length) {j : ℕ} (h1 : i.1 < j) (h2 : effAt π j
    = effAt π i.1) : nxt π i ≤ j
```
* `Strips11.Justify.nxt_gt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_gt (π : List (Action (Fin n))) (i : Fin π.length) : i.1 < nxt π i
```
* *`Strips11.Justify.exists_read_between`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_read_between {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π) (hR :
    relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤
    π'.length) (hnoop : NoOpFree T.init π) {i : Fin π.length} (hn : nxt π i < π.length) : ∃ k : Fin
    π.length, i.1 < k.1 ∧ k.1 < nxt π i ∧ preAt π k.1 = some (wvar π i)
```
* `Strips11.Justify.justR_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_spec {π : List (Action (Fin n))} {i j : Fin π.length} (h : justR π i = some j) : i.1 < j.1 ∧
    j.1 < nxt π i ∧ preAt π j.1 = some (wvar π i)
```
* `Strips11.Justify.justR_isSome`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_isSome {π : List (Action (Fin n))} {i : Fin π.length} (h : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt
    π k = some (wvar π i)) : (justR π i).isSome
```
* *`Strips11.Justify.justR_inj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_inj {π : List (Action (Fin n))} {i i' j : Fin π.length} (h : justR π i = some j) (h' : justR π
    i' = some j) : i = i'
```
* `Strips11.Justify.rIter_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_zero (π : List (Action (Fin n))) (i : Fin π.length) : rIter π 0 i = some i
```
* `Strips11.Justify.rIter_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_succ (π : List (Action (Fin n))) (k : ℕ) (i : Fin π.length) : rIter π (k + 1) i = (rIter π k
    i).bind (justR π)
```
* `Strips11.Justify.rIter_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_one (π : List (Action (Fin n))) (i : Fin π.length) : rIter π 1 i = justR π i
```
* `Strips11.Justify.rIter_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_add (π : List (Action (Fin n))) (a : ℕ) : ∀ (b : ℕ) (i : Fin π.length), rIter π (a + b) i =
    (rIter π a i).bind (rIter π b)
```
* `Strips11.Justify.rIter_add_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_add_one (π : List (Action (Fin n))) (k : ℕ) (i : Fin π.length) : rIter π (k + 1) i = rIter π
    (1 + k) i
```
* `Strips11.Justify.rIter_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_le (π : List (Action (Fin n))) : ∀ (k : ℕ) {i j : Fin π.length}, rIter π k i = some j → i.1 +
    k ≤ j.1
```
* `Strips11.Justify.exists_rIter_none`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_rIter_none (π : List (Action (Fin n))) (i : Fin π.length) : ∃ k, rIter π k i = none
```
* `Strips11.Justify.lev_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_spec (π : List (Action (Fin n))) (i : Fin π.length) : rIter π (lev π i) i = none
```
* `Strips11.Justify.lev_min`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_min (π : List (Action (Fin n))) (i : Fin π.length) {k : ℕ} (h : k < lev π i) : rIter π k i ≠
    none
```
* `Strips11.Justify.lev_pos`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_pos (π : List (Action (Fin n))) (i : Fin π.length) : 1 ≤ lev π i
```
* *`Strips11.Justify.lev_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_succ {π : List (Action (Fin n))} {i j : Fin π.length} (h : justR π i = some j) : lev π i = lev π
    j + 1
```
* *`Strips11.Justify.exists_term_iter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_term_iter (π : List (Action (Fin n))) : ∀ (k : ℕ) (i : Fin π.length), lev π i = k + 1 → ∃ t :
    Fin π.length, rIter π k i = some t ∧ justR π t = none
```
* `Strips11.Justify.rIter_inj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter_inj (π : List (Action (Fin n))) : ∀ (k : ℕ) {i i' t : Fin π.length}, rIter π k i = some t →
    rIter π k i' = some t → i = i'
```
* *`Strips11.Justify.card_level_le_terms`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_level_le_terms (π : List (Action (Fin n))) (k : ℕ) : (Finset.univ.filter (fun i : Fin π.length
    => lev π i = k + 1)).card ≤ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
```
* *`Strips11.Justify.card_eq_sum_lev`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_eq_sum_lev (π : List (Action (Fin n))) (D : ℕ) (hD : ∀ i, lev π i ≤ D) : π.length = ∑ k ∈
    Finset.Icc 1 D, (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
```
* *`Strips11.Justify.card_terms_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_terms_le (π : List (Action (Fin n))) (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π
    i ≠ none) : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n
```
* `Strips11.Justify.card_written_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_written_le (π : List (Action (Fin n))) : (written π).card ≤ n
```
* *`Strips11.Justify.card_terms_le_written`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_terms_le_written (π : List (Action (Fin n))) (hjust : ∀ i : Fin π.length, nxt π i < π.length →
    justR π i ≠ none) : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ (written
    π).card
```
* *`Strips11.Justify.lev_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_le_length (π : List (Action (Fin n))) (i : Fin π.length) : lev π i ≤ π.length - i.1
```
* `Strips11.Justify.lev_le_depth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_le_depth (π : List (Action (Fin n))) (i : Fin π.length) : lev π i ≤ depth π
```
* `Strips11.Justify.depth_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depth_le_length (π : List (Action (Fin n))) : depth π ≤ π.length
```
* `Strips11.Justify.one_le_depth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    one_le_depth (π : List (Action (Fin n))) (h : 0 < π.length) : 1 ≤ depth π
```
* *`Strips11.Justify.length_le_n_mul_depth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_n_mul_depth (π : List (Action (Fin n))) (hjust : ∀ i : Fin π.length, nxt π i < π.length →
    justR π i ≠ none) : π.length ≤ n * depth π
```
* *`Strips11.Justify.length_le_written_mul_depth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_written_mul_depth (π : List (Action (Fin n))) (hjust : ∀ i : Fin π.length, nxt π i <
    π.length → justR π i ≠ none) : π.length ≤ (written π).card * depth π
```
* *`Strips11.Justify.exists_shortest_justified`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_shortest_justified (T : Task (Fin n)) (hT : T.Solvable) : ∃ π : List (Action (Fin n)),
    T.Solves π ∧ π.length = minLen T ∧ ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none
```
* `Strips11.Justify.exists_justified_depth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_justified_depth (T : Task (Fin n)) (h : T.Solvable) : ∃ d, ∃ π : List (Action (Fin n)),
    T.Solves π ∧ π.length = minLen T ∧ (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) ∧
    depth π = d
```
* `Strips11.Justify.justDepth_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justDepth_spec (T : Task (Fin n)) (h : T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves π ∧
    π.length = minLen T ∧ (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) ∧ depth π =
    justDepth T
```
* *`Strips11.Justify.minLen_le_n_mul_justDepth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_n_mul_justDepth (T : Task (Fin n)) (hT : T.Solvable) : minLen T ≤ n * justDepth T
```
* `Strips11.Justify.polyDepth_of_depthBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyDepth_of_depthBound (C : ℕ) (h : DepthBound C) : PolyDepth
```
* *`Strips11.Justify.polyPlans_of_polyDepth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyDepth (h : PolyDepth) : PolyPlans
```
* *`Strips11.Justify.polyPlans_of_depthBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_depthBound (C : ℕ) (h : DepthBound C) : PolyPlans
```
* *`Strips11.Justify.inNP_of_depthBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_depthBound (C : ℕ) (h : DepthBound C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Justify.justR_wvar_ne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_wvar_ne {π : List (Action (Fin n))} {i j : Fin π.length} (h : justR π i = some j) : wvar π j ≠
    wvar π i
```
* `Strips11.Justify.chainVars_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainVars_length (π : List (Action (Fin n))) (i : Fin π.length) : (chainVars π i).length = lev π i
```
* `Strips11.Justify.dedup_chainVars_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dedup_chainVars_le (π : List (Action (Fin n))) (i : Fin π.length) : (chainVars π i).dedup.length ≤ n
```
* *`Strips11.Justify.lev_eq_distinct_add_laps`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_eq_distinct_add_laps (π : List (Action (Fin n))) (i : Fin π.length) : lev π i = (chainVars π
    i).dedup.length + laps π i
```
* *`Strips11.Justify.lev_le_n_add_laps`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev_le_n_add_laps (π : List (Action (Fin n))) (i : Fin π.length) : lev π i ≤ n + laps π i
```
* *`Strips11.Justify.depth_le_n_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depth_le_n_add (π : List (Action (Fin n))) (D : ℕ) (hD : ∀ i, laps π i ≤ D) : depth π ≤ n + D
```
* `Strips11.Justify.justDepth_le_depth`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justDepth_le_depth {T : Task (Fin n)} (hT : T.Solvable) {π : List (Action (Fin n))} (hsol : T.Solves
    π) (hlen : π.length = minLen T) (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    : justDepth T ≤ depth π
```
* *`Strips11.Justify.polyPlans_of_lapBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_lapBound (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ π : List (Action
    (Fin n)), ∃ D : ℕ, T.Solves π ∧ π.length = minLen T ∧ (∀ i : Fin π.length, nxt π i < π.length →
    justR π i ≠ none) ∧ (∀ i : Fin π.length, laps π i ≤ D) ∧ D ≤ C * (n + 1)) : PolyPlans
```


### `Strips11/Kernel.lean` (19 theorems)

* *`Strips11.M1Kernel.writes_le_one_of_unread`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_one_of_unread {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n} (hunread : ∀ a ∈
    T.acts, a.pre.var ≠ v) (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) : (π.filter (fun a =>
    a.eff.var = v)).length ≤ 1
```
* `Strips11.M1Kernel.mem_readSet_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_readSet_iff {T : Task (Fin n)} {v : Fin n} : v ∈ readSet T ↔ ∃ a ∈ T.acts, a.pre.var = v
```
* `Strips11.M1Kernel.not_mem_readSet_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_mem_readSet_iff {T : Task (Fin n)} {v : Fin n} : v ∉ readSet T ↔ ∀ a ∈ T.acts, a.pre.var ≠ v
```
* `Strips11.M1Kernel.kernelSet_subset_bipolar`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    kernelSet_subset_bipolar (T : Task (Fin n)) : kernelSet T ⊆ Bip.bipolarSet T
```
* `Strips11.M1Kernel.kernelSet_subset_read`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    kernelSet_subset_read (T : Task (Fin n)) : kernelSet T ⊆ readSet T
```
* *`Strips11.M1Kernel.minLen_succ_le_of_writeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_succ_le_of_writeBound (T : Task (Fin n)) (hT : T.Solvable) {U B : Finset (Fin n)} (hcov : ∀
    v, v ∈ U ∪ B) (hU : ∀ v ∈ U, ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
    (π.filter (fun a => a.eff.var = v)).length ≤ 1) : Witness.minLen T + 1 ≤ (U.card + 1) * 2 ^ B.card
```
* *`Strips11.M1Kernel.minLen_succ_le_kernel`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_succ_le_kernel (T : Task (Fin n)) (hT : T.Solvable) : Witness.minLen T + 1 ≤ ((Finset.univ \
    kernelSet T).card + 1) * 2 ^ (kernelSet T).card
```
* `Strips11.M1Kernel.kernelSet_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    kernelSet_card_le (T : Task (Fin n)) : (kernelSet T).card ≤ n
```
* *`Strips11.M1Kernel.minLen_le_pow_kernel`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_pow_kernel (T : Task (Fin n)) (hT : T.Solvable) : Witness.minLen T ≤ (n + 1) * 2 ^
    (kernelSet T).card
```
* `Strips11.M1Kernel.minLen_le_pow_bipolar_of_kernel`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_pow_bipolar_of_kernel (T : Task (Fin n)) (hT : T.Solvable) : Witness.minLen T ≤ (n + 1) *
    2 ^ (Bip.bipolarSet T).card
```
* *`Strips11.M1Kernel.minLen_le_quadratic_of_few_read`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_quadratic_of_few_read (T : Task (Fin n)) (hT : T.Solvable) (h : 2 ^ (readSet T).card ≤ n)
    : Witness.minLen T ≤ n * (n + 1)
```
* *`Strips11.M1Kernel.writes_le_one_of_notMem_kernel`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_one_of_notMem_kernel {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n} (hv : v ∉
    kernelSet T) (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) : (π.filter (fun a => a.eff.var
    = v)).length ≤ 1
```
* `Strips11.M1Kernel.mem_kernel_of_two_le_writes`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_kernel_of_two_le_writes {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n} (hπ :
    T.Solves π) (hlen : π.length = Witness.minLen T) (h2 : 2 ≤ (π.filter (fun a => a.eff.var =
    v)).length) : v ∈ kernelSet T
```
* `Strips11.M1Kernel.exTask_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_solvable : exTask.Solvable
```
* `Strips11.M1Kernel.exTask_readSet`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_readSet : readSet exTask = {0}
```
* `Strips11.M1Kernel.exTask_bipolarSet`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_bipolarSet : Bip.bipolarSet exTask = {1}
```
* `Strips11.M1Kernel.exTask_kernelSet`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_kernelSet : kernelSet exTask = ∅
```
* `Strips11.M1Kernel.exTask_kernel_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_kernel_card : (kernelSet exTask).card = 0
```
* `Strips11.M1Kernel.exTask_bipolar_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exTask_bipolar_card : (Bip.bipolarSet exTask).card = 1
```


### `Strips11/L4Energy.lean` (22 theorems)

* `Strips11.M5L4.eff_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eff_valid {T : Task V} {s : State V} {π : List (Action V)} (h : Eff T s π) : T.Valid s π
```
* *`Strips11.M5L4.eff_length_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eff_length_le {T : Task V} {Φ : State V → ℕ} (hΦ : Descends T Φ) {s : State V} {π : List (Action V)}
    (h : Eff T s π) : π.length ≤ Φ s
```
* `Strips11.M5L4.exists_eff_of_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_eff_of_valid {T : Task V} (s : State V) : ∀ (π : List (Action V)), T.Valid s π → ∃ π' : List
    (Action V), Eff T s π' ∧ run s π' = run s π ∧ π'.length ≤ π.length | [], _ => ⟨[], Eff.nil s, rfl,
    le_rfl⟩ | a :: t, h =>
```
* *`Strips11.M5L4.exists_plan_length_le_of_descends`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_of_descends {T : Task V} {Φ : State V → ℕ} (hΦ : Descends T Φ) (h :
    T.Solvable) : ∃ π : List (Action V), T.Solves π ∧ π.length ≤ Φ T.init
```
* `Strips11.M5L4.cycState_sat`
  * axioms: none
  * statement:

```
    cycState_sat (a a' : Action V) : (cycState a a').Sat a.pre
```
* `Strips11.M5L4.cycState_sat'`
  * axioms: none
  * statement:

```
    cycState_sat' {a a' : Action V} (h : a.pre.var ≠ a'.pre.var ∨ a.pre.val = a'.pre.val) : (cycState a
    a').Sat a'.pre
```
* `Strips11.M5L4.cycState_eff`
  * axioms: none
  * statement:

```
    cycState_eff {a a' : Action V} (heff : a.eff.var = a'.eff.var) (hp : a.pre.var ≠ a.eff.var) (hp' :
    a'.pre.var ≠ a'.eff.var) : cycState a a' a.eff.var = a'.eff.val
```
* `Strips11.M5L4.cyc_step`
  * axioms: Quot.sound
  * statement:

```
    cyc_step {a a' : Action V} (heff : a.eff.var = a'.eff.var) (hp : a.pre.var ≠ a.eff.var) (hp' :
    a'.pre.var ≠ a'.eff.var) : step (step (cycState a a') a) a' = cycState a a'
```
* `Strips11.M5L4.cyc_ne`
  * axioms: none
  * statement:

```
    cyc_ne {a a' : Action V} (heff : a.eff.var = a'.eff.var) (hval : a.eff.val ≠ a'.eff.val) (hp :
    a.pre.var ≠ a.eff.var) (hp' : a'.pre.var ≠ a'.eff.var) : step (cycState a a') a ≠ cycState a a'
```
* *`Strips11.M5L4.not_descends_of_conflict`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_descends_of_conflict {T : Task V} {a a' : Action V} (ha : a ∈ T.acts) (ha' : a' ∈ T.acts) (heff
    : a.eff.var = a'.eff.var) (hval : a.eff.val ≠ a'.eff.val) (hp : a.pre.var ≠ a.eff.var) (hp' :
    a'.pre.var ≠ a'.eff.var) (hcompat : a.pre.var ≠ a'.pre.var ∨ a.pre.val = a'.pre.val) : ¬ ∃ Φ : State
    V → ℕ, Descends T Φ
```
* `Strips11.M5L4.run_append`
  * axioms: none
  * statement:

```
    run_append (s : State V) : ∀ (π τ : List (Action V)), run s (π ++ τ) = run (run s π) τ | [], _ =>
    rfl | a :: π, τ => run_append (step s a) π τ /-- Glue two valid runs. -/ theorem valid_append {T :
    Task V} (s : State V) : ∀ (π τ : List (Action V)), T.Valid s π → T.Valid (run s π) τ → T.Valid s (π
    ++ τ) | [], τ, _, h2 =>
```
* `Strips11.M5L4.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append {T : Task V} (s : State V) : ∀ (π τ : List (Action V)), T.Valid s π → T.Valid (run s π)
    τ → T.Valid s (π ++ τ) | [], τ, _, h2 =>
```
* `Strips11.M5L4.reachable_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachable_step {T : Task V} {s : State V} (h : Reachable T s) {a : Action V} (ha : a ∈ T.acts) (hp :
    s.Sat a.pre) : Reachable T (step s a)
```
* `Strips11.M5L4.cycState_sat_step`
  * axioms: propext
  * statement:

```
    cycState_sat_step {a a' : Action V} (heff : a.eff.var = a'.eff.var) (hp' : a'.pre.var ≠ a'.eff.var)
    (h : (cycState a a').Sat a'.pre) : (step (cycState a a') a).Sat a'.pre
```
* `Strips11.M5L4.not_descendsReach_of_conflict`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_descendsReach_of_conflict {T : Task V} {a a' : Action V} (hx : Reachable T (cycState a a')) (ha
    : a ∈ T.acts) (ha' : a' ∈ T.acts) (heff : a.eff.var = a'.eff.var) (hval : a.eff.val ≠ a'.eff.val)
    (hp : a.pre.var ≠ a.eff.var) (hp' : a'.pre.var ≠ a'.eff.var) (hcompat : a.pre.var ≠ a'.pre.var ∨
    a.pre.val = a'.pre.val) : ¬ ∃ Φ : State V → ℕ, DescendsReach T Φ
```
* `Strips11.M5L4.p6a_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p6a_mem : p6a ∈ Path6.T.acts
```
* `Strips11.M5L4.p6b_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p6b_mem : p6b ∈ Path6.T.acts
```
* *`Strips11.M5L4.path6_not_descends`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    path6_not_descends : ¬ ∃ Φ : State (Fin 6) → ℕ, Descends Path6.T Φ
```
* `Strips11.M5L4.p6_cycState_reachable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p6_cycState_reachable : Reachable Path6.T (cycState p6a p6b)
```
* *`Strips11.M5L4.path6_not_descends_reachable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    path6_not_descends_reachable : ¬ ∃ Φ : State (Fin 6) → ℕ, DescendsReach Path6.T Φ
```
* `Strips11.M5L4.p6_init_two_cycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p6_init_two_cycle : step (step Path6.T.init p6b) p6a = Path6.T.init ∧ step Path6.T.init p6b ≠
    Path6.T.init
```
* *`Strips11.M5L4.p6_long_runs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    p6_long_runs (k : ℕ) : ∃ π : List (Action (Fin 6)), Path6.T.Valid Path6.T.init π ∧ run Path6.T.init
    π = Path6.T.init ∧ π.length = 2 * k
```


### `Strips11/Laps.lean` (27 theorems)

* `Strips11.M4Laps.LConf.nxt_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_false [Fintype V] (L : LConf V) (a : Action V) : nxt L a false = nxtMove L a
```
* `Strips11.M4Laps.LConf.nxt_true`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_true [Fintype V] (L : LConf V) (a : Action V) : nxt L a true = nxtSplit L a
```
* `Strips11.M4Laps.LConf.val_eq_none`
  * axioms: propext
  * statement:

```
    val_eq_none {L : LConf V} {v : V} : L.val v = none ↔ L v = none
```
* `Strips11.M4Laps.LConf.nxtMove_of_some`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtMove_of_some [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some
    (b, t)) : nxtMove L a = fun x => if x = a.eff.var then some (a.eff.val, t) else if x = a.pre.var
    then none else L x
```
* `Strips11.M4Laps.LConf.nxtSplit_of_some`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtSplit_of_some [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some
    (b, t)) : nxtSplit L a = fun x => if x = a.eff.var then some (a.eff.val, fresh L) else L x
```
* `Strips11.M4Laps.LConf.nxtMove_apply`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtMove_apply [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some
    (b, t)) (x : V) : nxtMove L a x = if x = a.eff.var then some (a.eff.val, t) else if x = a.pre.var
    then none else L x
```
* `Strips11.M4Laps.LConf.nxtSplit_apply`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtSplit_apply [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some
    (b, t)) (x : V) : nxtSplit L a x = if x = a.eff.var then some (a.eff.val, fresh L) else L x
```
* `Strips11.M4Laps.has_some_of_holds`
  * axioms: propext
  * statement:

```
    has_some_of_holds {L : LConf V} {l : Lit V} (h : L.holds l) : ∃ (b : Bool) (t : ℕ), L l.var = some
    (b, t)
```
* `Strips11.M4Laps.nxtMove_val`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtMove_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some (b, t)) :
    (LConf.nxtMove L a).val = (L.val.clear a.pre.var).set a.eff
```
* `Strips11.M4Laps.nxtSplit_val`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxtSplit_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (h : L a.pre.var = some (b, t)) :
    (LConf.nxtSplit L a).val = L.val.set a.eff
```
* `Strips11.M4Laps.stepOk_toStep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepOk_toStep {T : Strips11.Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) :
    TGStep T L.val a (LConf.nxt L a sp).val
```
* `Strips11.M4Laps.runOk_toRun`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_toRun (T : Strips11.Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : TGRun T L.val
    (s.map Prod.fst) (lfinal L s).val
```
* `Strips11.M4Laps.mem_pairs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_pairs {L : LConf V} {t : ℕ} {v : V} : (t, v) ∈ LConf.pairs L ↔ ∃ b : Bool, L v = some (b, t)
```
* `Strips11.M4Laps.mem_labels`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_labels {L : LConf V} {t : ℕ} : t ∈ LConf.labels L ↔ ∃ (v : V) (b : Bool), L v = some (b, t)
```
* `Strips11.M4Laps.labels_nxtMove`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    labels_nxtMove {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    (hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none) : LConf.labels (LConf.nxtMove L a) =
    LConf.labels L
```
* `Strips11.M4Laps.labels_nxtSplit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    labels_nxtSplit {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    (hfree : L a.eff.var = none) : LConf.labels (LConf.nxtSplit L a) = insert (LConf.fresh L)
    (LConf.labels L)
```
* `Strips11.M4Laps.labels_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    labels_step {T : Strips11.Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) :
    LConf.labels L ⊆ LConf.labels (LConf.nxt L a sp)
```
* `Strips11.M4Laps.labels_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    labels_mono (T : Strips11.Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : LConf.labels L ⊆
    LConf.labels (lfinal L s)
```
* `Strips11.M4Laps.pairsAll_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_subset (T : Strips11.Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : pairsAll L s
    ⊆ (LConf.labels (lfinal L s)) ×ˢ (Finset.univ : Finset V)
```
* `Strips11.M4Laps.pairs_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_card_le (L : LConf V) : (LConf.pairs L).card ≤ Fintype.card V
```
* `Strips11.M4Laps.labels_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    labels_card_le (L : LConf V) : (LConf.labels L).card ≤ Fintype.card V
```
* *`Strips11.M4Laps.pairsAll_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_card_le (T : Strips11.Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (pairsAll L
    s).card ≤ Fintype.card V * Fintype.card V
```
* `Strips11.M4Laps.ofCfg_val`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ofCfg_val (P : Cfg V) : (ofCfg P).val = P
```
* `Strips11.M4Laps.exists_labelled_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_labelled_step {T : Strips11.Task V} {P P' : Cfg V} {a : Action V} {L : LConf V} (hL : L.val =
    P) (h : TGStep T P a P') : ∃ (sp : Bool) (M : LConf V), M = LConf.nxt L a sp ∧ M.val = P' ∧ StepOk T
    L a sp
```
* *`Strips11.M4Laps.exists_labelled_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_labelled_run (T : Strips11.Task V) : ∀ (s : List (Action V)) (P P' : Cfg V) (L : LConf V),
    L.val = P → TGRun T P s P' → ∃ (sc : Script V) (M : LConf V), M.val = P' ∧ sc.map Prod.fst = s ∧
    RunOk T L sc ∧ lfinal L sc = M
```
* *`Strips11.M4Laps.polyPlans_of_polyExc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyExc (C : ℕ) (h : PolyExc C) : Witness.PolyPlans
```
* *`Strips11.M4Laps.inNP_of_polyExc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_polyExc (C : ℕ) (h : PolyExc C) : Witness.InNP (fun n => {T : Strips11.Task (Fin n) |
    T.Solvable})
```


### `Strips11/LapsAppend.lean` (12 theorems)

* `Strips11.M3Append.lfinal_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lfinal_append (L : LConf V) (p q : Script V) : lfinal L (p ++ q) = lfinal (lfinal L p) q
```
* `Strips11.M3Append.pairsAll_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_append (L : LConf V) (p q : Script V) : pairsAll L (p ++ q) = pairsAll L p ∪ pairsAll
    (lfinal L p) q
```
* `Strips11.M3Append.pairs_lfinal_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_lfinal_subset_pairsAll (L : LConf V) (p : Script V) : LConf.pairs (lfinal L p) ⊆ pairsAll L p
```
* `Strips11.M3Append.runOk_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_append (T : Task V) (L : LConf V) (p q : Script V) : RunOk T L (p ++ q) ↔ RunOk T L p ∧ RunOk
    T (lfinal L p) q
```
* `Strips11.M3Append.pairs_nxtSplit_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtSplit_card {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    (hfree : L a.eff.var = none) : (LConf.pairs (LConf.nxtSplit L a)).card = (LConf.pairs L).card + 1
```
* `Strips11.M3Append.exists_some_pair`
  * axioms: none
  * statement:

```
    exists_some_pair {x : Bool} {t u : ℕ} : (∃ c : Bool, (some (x, t) : Option (Bool × ℕ)) = some (c,
    u)) ↔ u = t
```
* `Strips11.M3Append.pairs_nxtMove_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtMove_eq {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    (hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none) : LConf.pairs (LConf.nxtMove L a) = insert (t,
    a.eff.var) ((LConf.pairs L).erase (t, a.pre.var))
```
* `Strips11.M3Append.pairs_nxtMove_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxtMove_card {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    (hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none) : (LConf.pairs (LConf.nxtMove L a)).card =
    (LConf.pairs L).card
```
* *`Strips11.M3Append.pairs_card_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_card_step {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) :
    (LConf.pairs (LConf.nxt L a sp)).card = (LConf.pairs L).card + (if sp then 1 else 0)
```
* `Strips11.M3Append.pairs_card_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_card_mono (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : (LConf.pairs L).card ≤
    (LConf.pairs (lfinal L s)).card
```
* *`Strips11.M3Append.pairsAll_append_card_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_append_card_le (T : Task V) (L : LConf V) (p q : Script V) (h : RunOk T L (p ++ q)) :
    (pairsAll L (p ++ q)).card ≤ (pairsAll (lfinal L p) q).card + p.length
```
* *`Strips11.M3Append.excess_append_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_append_ge (T : Task V) (L : LConf V) (p q : Script V) (h : RunOk T L (p ++ q)) : excess
    (lfinal L p) q ≤ excess L (p ++ q)
```


### `Strips11/LastStep.lean` (18 theorems)

* `Strips11.LastStep.run_concat`
  * axioms: none
  * statement:

```
    run_concat (s : State (Fin n)) (σ : List (Action (Fin n))) (a : Action (Fin n)) : run s (σ ++ [a]) =
    step (run s σ) a
```
* `Strips11.LastStep.valid_concat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_concat (T : Task (Fin n)) (s : State (Fin n)) (σ : List (Action (Fin n))) (a : Action (Fin n))
    : T.Valid s (σ ++ [a]) ↔ T.Valid s σ ∧ a ∈ T.acts ∧ (run s σ).Sat a.pre
```
* `Strips11.LastStep.exists_append_singleton`
  * axioms: propext
  * statement:

```
    exists_append_singleton : ∀ (l : List (Action (Fin n))), l ≠ [] → ∃ (σ : List (Action (Fin n))) (a :
    Action (Fin n)), l = σ ++ [a] | [], h => absurd rfl h | [a], _ => ⟨[], a, rfl⟩ | a :: b :: t, _ =>
```
* `Strips11.LastStep.val_eq_not_of_ne`
  * axioms: propext
  * statement:

```
    val_eq_not_of_ne {l₁ l₂ : Lit (Fin n)} (h : l₁.var = l₂.var) (hne : l₁ ≠ l₂) : l₁.val = !l₂.val
```
* `Strips11.LastStep.sat_twin_of_not_sat`
  * axioms: propext
  * statement:

```
    sat_twin_of_not_sat {z : State (Fin n)} {l : Lit (Fin n)} (h : ¬ z.Sat l) : z l.var = !l.val
```
* `Strips11.LastStep.lit_eq_of_var_val`
  * axioms: propext
  * statement:

```
    lit_eq_of_var_val {l₁ l₂ : Lit (Fin n)} (h1 : l₁.var = l₂.var) (h2 : l₁.val = l₂.val) : l₁ = l₂
```
* *`Strips11.LastStep.last_eff_mem_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    last_eff_mem_goal {T : Task (Fin n)} {σ : List (Action (Fin n))} {a : Action (Fin n)} (hπ : T.Solves
    (σ ++ [a])) (hmin : (σ ++ [a]).length = minLen T) : a.eff ∈ T.goal
```
* *`Strips11.LastStep.last_pre_ne_eff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    last_pre_ne_eff {T : Task (Fin n)} {σ : List (Action (Fin n))} {a : Action (Fin n)} (hπ : T.Solves
    (σ ++ [a])) (hmin : (σ ++ [a]).length = minLen T) : a.pre ≠ a.eff
```
* *`Strips11.LastStep.last_pre_trichotomy`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    last_pre_trichotomy {T : Task (Fin n)} {σ : List (Action (Fin n))} {a : Action (Fin n)} (hπ :
    T.Solves (σ ++ [a])) (_hmin : (σ ++ [a]).length = minLen T) : a.pre ∈ T.goal ∨ a.pre.var = a.eff.var
    ∨ ∀ m ∈ T.goal, m.var ≠ a.pre.var
```
* *`Strips11.LastStep.minLen_le_succ_of_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_succ_of_flip {T : Task (Fin n)} {l : Lit (Fin n)} (hl : l ∈ T.goal) {a : Action (Fin n)}
    (ha : a ∈ T.acts) (heff : a.eff = l) (hvar : a.pre.var = l.var) (hne : a.pre ≠ l) (hcons : ∀ m ∈
    T.goal, m.var = l.var → m = l) : minLen T ≤ minLen (restrictTask T l) + 1
```
* *`Strips11.LastStep.increment_le_one_or_helper`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    increment_le_one_or_helper (T : Task (Fin n)) (hT : T.Solvable) (hne : T.goal.Nonempty) : (∃ l ∈
    T.goal, minLen T ≤ minLen (restrictTask T l) + 1) ∨ (∃ (σ : List (Action (Fin n))) (a : Action (Fin
    n)), T.Solves (σ ++ [a]) ∧ (σ ++ [a]).length = minLen T ∧ ∀ m ∈ T.goal, m.var ≠ a.pre.var)
```
* *`Strips11.LastStep.exists_increment_le_one_of_no_helper`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_increment_le_one_of_no_helper (T : Task (Fin n)) (hT : T.Solvable) (hne : T.goal.Nonempty)
    (hno : ∀ l ∈ T.goal, ∀ a ∈ T.acts, a.eff = l → ∃ b : Bool, (⟨a.pre.var, b⟩ : Lit (Fin n)) ∈ T.goal)
    : ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1
```
* `Strips11.LastStep.valid_of_acts_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_acts_eq {T T' : Task (Fin n)} (h : T'.acts = T.acts) : ∀ {s : State (Fin n)} {l : List
    (Action (Fin n))}, T.Valid s l → T'.Valid s l
```
* *`Strips11.LastStep.polyPlans_iff_totalGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_totalGoal : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)),
    T.Solvable → TotalGoal T → ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ p n
```
* *`Strips11.LastStep.exists_sibling_of_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_sibling_of_card (T : Task (Fin n)) (hT : T.Solvable) (k : ℕ) (hlo : T.goal.card ≤ k) (hhi : k
    ≤ n) : ∃ T' : Task (Fin n), T'.init = T.init ∧ T'.acts = T.acts ∧ T'.Solvable ∧ T.goal ⊆ T'.goal ∧
    T'.goal.card = k ∧ minLen T' = minLen T
```
* *`Strips11.LastStep.minLen_le_of_goalCard_pred_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_goalCard_pred_bound (f : ℕ → ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    T.goal.card = n - 1 → minLen T ≤ f n) : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n -
    1 → minLen T ≤ f n
```
* *`Strips11.LastStep.holeBound_of_goalCard_pred`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_of_goalCard_pred (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n -
    1 → minLen T ≤ C * n * n) : HoleBound C
```
* *`Strips11.LastStep.minLen_le_of_totalGoal_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_totalGoal_bound (f : ℕ → ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → TotalGoal T
    → minLen T ≤ f n) : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ f n
```


### `Strips11/LitPotential.lean` (5 theorems)

* `Strips11.Witness.le_psi`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    le_psi (ρ : Lit (Fin n) → ℕ) {s : State (Fin n)} {l : Lit (Fin n)} (h : s.Sat l) : ρ l ≤ psi ρ s
```
* `Strips11.Witness.psi_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    psi_init (ρ : Lit (Fin n) → ℕ) (s : State (Fin n)) (h : ∀ l : Lit (Fin n), s.Sat l → ρ l = 0) : psi
    ρ s = 0
```
* `Strips11.Witness.psi_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    psi_step (ρ : Lit (Fin n) → ℕ) (T : Task (Fin n)) (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) {a :
    Action (Fin n)} (ha : a ∈ T.acts) {s : State (Fin n)} (hp : s.Sat a.pre) : psi ρ (step s a) ≤ psi ρ
    s + 1
```
* `Strips11.Witness.psi_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    psi_run_le (ρ : Lit (Fin n) → ℕ) (T : Task (Fin n)) (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → psi ρ (run s π) ≤ psi ρ s +
    π.length
```
* *`Strips11.Witness.litPotential_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    litPotential_le_length (ρ : Lit (Fin n) → ℕ) (T : Task (Fin n)) (hinit : ∀ l : Lit (Fin n),
    T.init.Sat l → ρ l = 0) (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) : ∀ (π : List (Action (Fin
    n))), T.Valid T.init π → ∀ l : Lit (Fin n), (run T.init π).Sat l → ρ l ≤ π.length
```


### `Strips11/Locks.lean` (39 theorems)

* `Strips11.M3Lock.lit_eq_of`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lit_eq_of {l m : Lit V} (h1 : l.var = m.var) (h2 : l.val = m.val) : l = m
```
* `Strips11.M3Lock.nxt_false_val`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_false_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t)) (x :
    V) : (LConf.nxt L a false).val x = if x = a.eff.var then some a.eff.val else if x = a.pre.var then
    none else L.val x
```
* `Strips11.M3Lock.nxt_true_val`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_true_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t)) (x :
    V) : (LConf.nxt L a true).val x = if x = a.eff.var then some a.eff.val else L.val x
```
* `Strips11.M3Lock.pre_eq_of_holds`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pre_eq_of_holds {L : LConf V} {a : Action V} {l : Lit V} (hp : L.holds a.pre) (hh : L.holds l) (hv :
    a.pre.var = l.var) : a.pre = l
```
* *`Strips11.M3Lock.established_only_by_own_eff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    established_only_by_own_eff {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} {l : Lit V} (h :
    StepOk T L a sp) (hnew : (LConf.nxt L a sp).holds l) (hold : ¬ L.holds l) : a.eff = l
```
* *`Strips11.M3Lock.broken_only_by_own_pre`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    broken_only_by_own_pre {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} {l : Lit V} (h : StepOk
    T L a sp) (hholds : L.holds l) (hgone : ¬ (LConf.nxt L a sp).holds l) : a.pre = l
```
* `Strips11.M3Lock.frozen_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_step {T : Task V} {l : Lit V} (hf : Frozen T l) {L : LConf V} {a : Action V} {sp : Bool} (hh
    : L.holds l) (h : StepOk T L a sp) : (LConf.nxt L a sp).holds l
```
* `Strips11.M3Lock.frozen_step_label`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_step_label {T : Task V} {l : Lit V} (hf : Frozen T l) {L : LConf V} {a : Action V} {sp :
    Bool} (hh : L.holds l) (h : StepOk T L a sp) : LConf.nxt L a sp l.var = L l.var
```
* `Strips11.M3Lock.frozen_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_run {T : Task V} {l : Lit V} (hf : Frozen T l) : ∀ (s : Script V) (L : LConf V), L.holds l →
    RunOk T L s → (lfinal L s).holds l
```
* `Strips11.M3Lock.frozen_run_label`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_run_label {T : Task V} {l : Lit V} (hf : Frozen T l) : ∀ (s : Script V) (L : LConf V),
    L.holds l → RunOk T L s → lfinal L s l.var = L l.var
```
* *`Strips11.M3Lock.frozen_no_consumption`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_no_consumption {T : Task V} {l : Lit V} (hf : Frozen T l) : ∀ (s : Script V) (L : LConf V),
    RunOk T L s → ∀ q ∈ s, q.1.pre ≠ l
```
* `Strips11.M3Lock.frozen_no_writer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_no_writer {T : Task V} {l : Lit V} (hf : Frozen T l) {L : LConf V} {a : Action V} {sp : Bool}
    (hh : L.holds l) (h : StepOk T L a sp) : a.eff ≠ l
```
* `Strips11.M3Lock.holds_nxt_eff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holds_nxt_eff {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a sp) :
    (LConf.nxt L a sp).holds a.eff
```
* *`Strips11.M3Lock.step_potential`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_potential {T : Task V} {l : Lit V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T L a
    sp) : (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0) + (if (LConf.nxt L a sp).holds l
    then 1 else 0) ≤ (if a.eff = l then 1 else 0) + (if L.holds l then 1 else 0)
```
* `Strips11.M3Lock.step_pre_of_destroy`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_pre_of_destroy {T : Task V} {l : Lit V} {L : LConf V} {a : Action V} {sp : Bool} (h : StepOk T
    L a sp) : (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0) ≤ (if a.pre = l then 1 else 0)
```
* *`Strips11.M3Lock.countC_le_countW_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countC_le_countW_add {T : Task V} (l : Lit V) : ∀ (s : Script V) (L : LConf V), RunOk T L s → countC
    l L s + (if (lfinal L s).holds l then 1 else 0) ≤ countW l s + (if L.holds l then 1 else 0)
```
* *`Strips11.M3Lock.countC_le_countW`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countC_le_countW {T : Task V} {l : Lit V} {s : Script V} {L : LConf V} (hok : RunOk T L s) (hstart :
    ¬ L.holds l) : countC l L s ≤ countW l s
```
* `Strips11.M3Lock.countC_lt_countW`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countC_lt_countW {T : Task V} {l : Lit V} {s : Script V} {L : LConf V} (hok : RunOk T L s) (hstart :
    ¬ L.holds l) (hend : (lfinal L s).holds l) : countC l L s < countW l s
```
* `Strips11.M3Lock.countC_le_countP`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countC_le_countP {T : Task V} (l : Lit V) : ∀ (s : Script V) (L : LConf V), RunOk T L s → countC l L
    s ≤ countP l s
```
* `Strips11.M3Lock.frozen_countC`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_countC {T : Task V} {l : Lit V} (hf : Frozen T l) : ∀ (s : Script V) (L : LConf V), RunOk T L
    s → countC l L s = 0
```
* `Strips11.M3Lock.frozen_countW_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_countW_zero {T : Task V} {l : Lit V} (hf : Frozen T l) : ∀ (s : Script V) (L : LConf V),
    RunOk T L s → L.holds l → countW l s = 0
```
* `Strips11.M3Lock.frozen_countW_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_countW_le_one {T : Task V} {l : Lit V} (hf : Frozen T l) : ∀ (s : Script V) (L : LConf V),
    RunOk T L s → countW l s ≤ 1
```
* *`Strips11.M3Lock.frozen_one_writer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    frozen_one_writer {T : Task V} {l : Lit V} (hf : Frozen T l) {s : Script V} {L : LConf V} (hok :
    RunOk T L s) (hstart : ¬ L.holds l) (hend : (lfinal L s).holds l) : countW l s = 1
```
* *`Strips11.M3Lock.pinned_label`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pinned_label {T : Task V} {v : V} (hpin : PinnedVar T v) {L : LConf V} {a : Action V} {sp : Bool} {b
    : Bool} {t : ℕ} (hL : L v = some (b, t)) (h : StepOk T L a sp) : ∃ b', (LConf.nxt L a sp) v = some
    (b', t)
```
* `Strips11.M3Lock.pinned_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pinned_run {T : Task V} {v : V} (hpin : PinnedVar T v) : ∀ (s : Script V) (L : LConf V) {b : Bool}
    {t : ℕ}, L v = some (b, t) → RunOk T L s → ∃ b', lfinal L s v = some (b', t)
```
* *`Strips11.M3Lock.full_only_flips`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    full_only_flips {T : Task V} {L : LConf V} {a : Action V} {sp : Bool} (hfull : ∀ v : V, L.val v ≠
    none) (h : StepOk T L a sp) : sp = false ∧ a.pre.var = a.eff.var
```
* `Strips11.M3Lock.full_preserved`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    full_preserved {T : Task V} : ∀ (s : Script V) (L : LConf V), (∀ v : V, L.val v ≠ none) → RunOk T L
    s → ∀ v : V, (lfinal L s).val v ≠ none
```
* `Strips11.M3Lock.uniqueProducer_of_filter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    uniqueProducer_of_filter {T : Task V} {l : Lit V} {b : Action V} (hb : b ∈ T.acts) (heff : b.eff =
    l) (hf : T.acts.filter (fun a => a.eff = l) = {b}) : UniqueProducer T l b
```
* `Strips11.M3Lock.uniqueConsumer_of_filter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    uniqueConsumer_of_filter {T : Task V} {l : Lit V} {e : Action V} (he : e ∈ T.acts) (hpre : e.pre =
    l) (hf : T.acts.filter (fun a => a.pre = l) = {e}) : UniqueConsumer T l e
```
* `Strips11.M3Lock.countW_eq_countA_of_uniqueProducer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countW_eq_countA_of_uniqueProducer {T : Task V} {l : Lit V} {b : Action V} (hu : UniqueProducer T l
    b) : ∀ (s : Script V) (L : LConf V), RunOk T L s → countW l s = countA b s
```
* *`Strips11.M3Lock.consumption_forces_rebuild`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    consumption_forces_rebuild {T : Task V} {l : Lit V} {b : Action V} (hu : UniqueProducer T l b) {s :
    Script V} {L : LConf V} (hok : RunOk T L s) (hstart : ¬ L.holds l) : countC l L s ≤ countA b s
```
* `Strips11.M3Lock.countP_le_countA_of_uniqueConsumer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    countP_le_countA_of_uniqueConsumer {T : Task V} {l : Lit V} {e : Action V} (hu : UniqueConsumer T l
    e) : ∀ (s : Script V) (L : LConf V), RunOk T L s → countP l s ≤ countA e s
```
* *`Strips11.M3Lock.consumption_le_consumer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    consumption_le_consumer {T : Task V} {l : Lit V} {e : Action V} (hu : UniqueConsumer T l e) {s :
    Script V} {L : LConf V} (hok : RunOk T L s) : countC l L s ≤ countA e s
```
* `Strips11.M3Lock.engine1_producer_plus`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine1_producer_plus : UniqueProducer engine1 (lit6 0 true) ⟨lit6 1 false, lit6 0 true⟩
```
* `Strips11.M3Lock.engine1_consumer_plus`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine1_consumer_plus : UniqueConsumer engine1 (lit6 0 true) ⟨lit6 0 true, lit6 5 true⟩
```
* `Strips11.M3Lock.engine1_producer_minus`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine1_producer_minus : UniqueProducer engine1 (lit6 3 false) ⟨lit6 1 false, lit6 3 false⟩
```
* `Strips11.M3Lock.engine1_consumer_minus`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine1_consumer_minus : UniqueConsumer engine1 (lit6 3 false) ⟨lit6 3 false, lit6 5 false⟩
```
* *`Strips11.M3Lock.engine1_rebuild_plus`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine1_rebuild_plus {s : Script (Fin 6)} {L : LConf (Fin 6)} (hok : RunOk engine1 L s) (hstart : ¬
    L.holds (lit6 0 true)) : countC (lit6 0 true) L s ≤ countA ⟨lit6 1 false, lit6 0 true⟩ s
```
* `Strips11.M3Lock.engine1_rebuild_minus`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    engine1_rebuild_minus {s : Script (Fin 6)} {L : LConf (Fin 6)} (hok : RunOk engine1 L s) (hstart : ¬
    L.holds (lit6 3 false)) : countC (lit6 3 false) L s ≤ countA ⟨lit6 1 false, lit6 3 false⟩ s
```


### `Strips11/M11Ring.lean` (44 theorems)

* `Strips11.M11Ring.plen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plen_le {W : Type} [DecidableEq W] {T : Task W} {π : List (Action W)} (h : T.Solves π) : plen T ≤
    π.length
```
* `Strips11.M11Ring.plen_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plen_spec {W : Type} [DecidableEq W] {T : Task W} (h : T.Solvable) : ∃ π : List (Action W), T.Solves
    π ∧ π.length = plen T
```
* `Strips11.M11Ring.plen_eq_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plen_eq_minLen {n : ℕ} (T : Task (Fin n)) : plen T = Witness.minLen T
```
* `Strips11.M11Ring.trk_init`
  * axioms: none
  * statement:

```
    trk_init {L : ℕ} : trk (ringInit (L
```
* `Strips11.M11Ring.trk_set_inr`
  * axioms: propext, Quot.sound
  * statement:

```
    trk_set_inr {L : ℕ} (s : State (V L)) (j : Fin L) (b : Bool) : trk (s.set (tb j b)) = (trk s).set
    (⟨j, b⟩ : Lit (Fin L))
```
* `Strips11.M11Ring.trk_set_inl`
  * axioms: propext, Quot.sound
  * statement:

```
    trk_set_inl {L : ℕ} (s : State (V L)) (i : Fin 5) (b : Bool) : trk (s.set (hb i b)) = trk s
```
* `Strips11.M11Ring.altT_ne`
  * axioms: propext
  * statement:

```
    altT_ne (k : ℕ) : altT (k + 1) ≠ altT k
```
* `Strips11.M11Ring.two_dvd_mul_pred`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_dvd_mul_pred (L : ℕ) : 2 ∣ L * (L - 1)
```
* `Strips11.M11Ring.phi_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_goal {L : ℕ} (t : State (Fin L)) (ht : ∀ i : Fin L, t i = altT i.val) : 2 * Quad.phi t = L * (L
    - 1)
```
* `Strips11.M11Ring.hubA_iff`
  * axioms: propext, Quot.sound
  * statement:

```
    hubA_iff {L : ℕ} (a : Action (V L)) : hubA a = true ↔ ∃ i : Fin 5, a.eff.var = Sum.inl i
```
* `Strips11.M11Ring.trk_step_of_hubA`
  * axioms: propext, Quot.sound
  * statement:

```
    trk_step_of_hubA {L : ℕ} (s : State (V L)) (a : Action (V L)) (h : hubA a = true) : trk (step s a) =
    trk s
```
* *`Strips11.M11Ring.step_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_le {L : ℕ} (hL : 0 < L) (s : State (V L)) (a : Action (V L)) (ha : a ∈ ringActs hL) (hs : s.Sat
    a.pre) : Quad.phi (trk (step s a)) ≤ Quad.phi (trk s) + 1
```
* `Strips11.M11Ring.filter_len_add`
  * axioms: propext, Quot.sound
  * statement:

```
    filter_len_add {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length + (l.filter (fun a =>
    !p a)).length = l.length | [] => rfl | a :: t =>
```
* `Strips11.M11Ring.filter_len_cons`
  * axioms: propext, Quot.sound
  * statement:

```
    filter_len_cons {α : Type} (p : α → Bool) (a : α) (t : List α) : ((a :: t).filter p).length = (if p
    a then 1 else 0) + (t.filter p).length
```
* `Strips11.M11Ring.filter_len_cons_pos`
  * axioms: propext, Quot.sound
  * statement:

```
    filter_len_cons_pos {α : Type} (p : α → Bool) {a : α} (h : p a = true) (t : List α) : ((a ::
    t).filter p).length = 1 + (t.filter p).length
```
* `Strips11.M11Ring.filter_len_cons_neg`
  * axioms: propext
  * statement:

```
    filter_len_cons_neg {α : Type} (p : α → Bool) {a : α} (h : p a = false) (t : List α) : ((a ::
    t).filter p).length = (t.filter p).length
```
* *`Strips11.M11Ring.phi_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_run_le {L : ℕ} (hL : 0 < L) (s : State (V L)) (π : List (Action (V L))) (hv : (ringT hL).Valid s
    π) : Quad.phi (trk (run s π)) + (π.filter hubA).length ≤ Quad.phi (trk s) + π.length
```
* `Strips11.M11Ring.hubOf_step`
  * axioms: propext, Quot.sound
  * statement:

```
    hubOf_step {L : ℕ} (s : State (V L)) (a : Action (V L)) : hubOf (step s a) = hnext (hubOf s) a
```
* `Strips11.M11Ring.hubOf_run`
  * axioms: propext, Quot.sound
  * statement:

```
    hubOf_run {L : ℕ} (s : State (V L)) : ∀ π : List (Action (V L)), hubOf (run s π) = hrun (hubOf s) π
    | [] => rfl | a :: t =>
```
* `Strips11.M11Ring.hdist_none`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hdist_none : hdist (fun _ => false) = 0
```
* `Strips11.M11Ring.hdist_all`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hdist_all : hdist (fun _ => true) = 15
```
* `Strips11.M11Ring.hnext_hAct`
  * axioms: propext, Quot.sound
  * statement:

```
    hnext_hAct {L : ℕ} (h : Fin 5 → Bool) (p : HA) : hnext h (hAct (L
```
* *`Strips11.M11Ring.hdist_stepH`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hdist_stepH : ∀ (h : Fin 5 → Bool) (p : HA), p ∈ hubSet → h p.pi = p.pv → hdist (hnextH h p) ≤ hdist
    h + 1
```
* `Strips11.M11Ring.hubA_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hubA_mem {L : ℕ} (hL : 0 < L) {a : Action (V L)} (ha : a ∈ ringActs hL) (hh : hubA a = true) : a ∈
    hubActs (L
```
* *`Strips11.M11Ring.hdist_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hdist_run_le {L : ℕ} (hL : 0 < L) (s : State (V L)) (π : List (Action (V L))) (hv : (ringT hL).Valid
    s π) : hdist (hubOf (run s π)) ≤ hdist (hubOf s) + (π.filter hubA).length
```
* *`Strips11.M11Ring.mem_goal_hub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_goal_hub {L : ℕ} (i : Fin 5) : hb i true ∈ ringGoal (L
```
* `Strips11.M11Ring.mem_goal_track`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_goal_track {L : ℕ} (i : Fin L) : tb i (altT i.val) ∈ ringGoal (L
```
* `Strips11.M11Ring.goal_hub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_hub {L : ℕ} (s : State (V L)) (hs : ∀ l ∈ ringGoal (L
```
* `Strips11.M11Ring.goal_track`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_track {L : ℕ} (s : State (V L)) (hs : ∀ l ∈ ringGoal (L
```
* *`Strips11.M11Ring.ring_plan_length_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ring_plan_length_ge {L : ℕ} (hL : 0 < L) (π : List (Action (V L))) (hπ : (ringT hL).Solves π) : L *
    (L - 1) + 30 ≤ 2 * π.length
```
* *`Strips11.M11Ring.ring_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ring_minLen_ge {L : ℕ} (hL : 0 < L) (hs : (ringT hL).Solvable) : L * (L - 1) + 30 ≤ 2 * plen (ringT
    hL)
```
* *`Strips11.M11Ring.ring_no_linear_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ring_no_linear_bound (C : ℕ) : ∃ L : ℕ, ∃ hL : 0 < L, ∀ π : List (Action (V L)), (ringT hL).Solves π
    → C * (L + 5) < π.length
```
* `Strips11.M11Ring.copy_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    copy_mem {L : ℕ} (hL : 0 < L) (i : Fin L) (b : Bool) : (⟨tb i b, tb (nxt hL i) b⟩ : Action (V L)) ∈
    ringActs hL
```
* `Strips11.M11Ring.dedge_copy`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dedge_copy {L : ℕ} (hL : 0 < L) (i : Fin L) (b : Bool) : Dedge (ringT hL) (Sum.inr i) (Sum.inr (nxt
    hL i))
```
* `Strips11.M11Ring.dedge_hub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dedge_hub {L : ℕ} (hL : 0 < L) (p : HA) (hp : p ∈ hubSet) : Dedge (ringT hL) (Sum.inl p.pi) (Sum.inl
    p.ei)
```
* `Strips11.M11Ring.nxt_last`
  * axioms: propext, Quot.sound
  * statement:

```
    nxt_last {L : ℕ} (hL : 0 < L) : nxt hL ⟨L - 1,
```
* `Strips11.M11Ring.dedge_wrap`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    dedge_wrap {L : ℕ} (hL : 0 < L) (b : Bool) : Dedge (ringT hL) (Sum.inr ⟨L - 1,
```
* `Strips11.M11Ring.refl_up`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    refl_up {L : ℕ} (hL : 0 < L) (a : Fin L) : ∀ (m : ℕ) (b : Fin L), b.val = a.val + m →
    Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr a) (Sum.inr b)
```
* `Strips11.M11Ring.transGen_of_step`
  * axioms: none
  * statement:

```
    transGen_of_step {α : Type} {r : α → α → Prop} {a b c : α} (h1 : r a b) (h2 : Relation.ReflTransGen
    r b c) : Relation.TransGen r a c
```
* *`Strips11.M11Ring.every_var_on_cycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    every_var_on_cycle {L : ℕ} (hL : 0 < L) : ∀ v : V L, Relation.TransGen (Dedge (ringT hL)) v v
```
* `Strips11.M11Ring.plan9_length`
  * axioms: propext
  * statement:

```
    plan9_length : plan9.length = 21
```
* `Strips11.M11Ring.plan9_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan9_solves : (ringT (L
```
* `Strips11.M11Ring.ring4_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ring4_solvable : (ringT (L
```
* *`Strips11.M11Ring.ring4_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ring4_minLen : plen (ringT (L
```


### `Strips11/M8RelocRefute.lean` (18 theorems)

* `Strips11.M8.path6_datum`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    path6_datum : Path6.T.Solvable ∧ Path6.T.goal.card = 6 - 1 ∧ (∀ π : List (Action (Fin 6)),
    Path6.T.Solves π → 39 ≤ relocCount π) ∧ (∀ π : List (Action (Fin 6)), Path6.T.Solves π → 36 <
    relocCount π)
```
* *`Strips11.M8.not_relocConj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocConj : ¬ RelocConj
```
* *`Strips11.M8.not_relocQuadConj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocQuadConj : ¬ RelocQuadConj
```
* *`Strips11.M8.not_relocOneHole`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocOneHole : ¬ RelocOneHole
```
* *`Strips11.M8.not_relocOneHoleSharp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocOneHoleSharp : ¬ RelocOneHoleSharp
```
* *`Strips11.M8.not_relocPartialConj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocPartialConj : ¬ RelocPartialConj
```
* `Strips11.M8.relocOneHoleC_const_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocOneHoleC_const_ge (C : ℕ) (h : RelocOneHoleC C) : 13 ≤ 12 * C
```
* `Strips11.M8.not_relocOneHoleC_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocOneHoleC_one : ¬ RelocOneHoleC 1
```
* `Strips11.M8.holeBound_const_ge_13_12`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_const_ge_13_12 (C : ℕ) (h : HoleBound C) : 13 ≤ 12 * C
```
* `Strips11.M8.relocBoundSharp_survives_path6`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocBoundSharp_survives_path6 : 39 ≤ 6 * (5 + 2)
```
* `Strips11.M8.not_reloc_quad_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_reloc_quad_add (c : ℕ) (hc : c ≤ 2) : ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T
    (n * n + c))
```
* `Strips11.M8.not_reloc_goal_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_reloc_goal_add (c : ℕ) (hc : c ≤ 1) : ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T
    (n * (T.goal.card + c)))
```
* `Strips11.M8.relocBoundSharp_gap_path6`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocBoundSharp_gap_path6 : 39 ≤ 6 * (5 + 2) ∧ ¬ (39 ≤ 6 * (5 + 1))
```
* `Strips11.M8.oneHole_hypothesis_unsatisfiable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    oneHole_hypothesis_unsatisfiable (h : RelocOneHole) : False
```
* `Strips11.M8.relocConj_hypothesis_unsatisfiable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocConj_hypothesis_unsatisfiable (h : RelocConj) : False
```
* `Strips11.M8.oneHoleSharp_hypothesis_unsatisfiable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    oneHoleSharp_hypothesis_unsatisfiable (h : RelocOneHoleSharp) : False
```
* `Strips11.M8.window_is_empty`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    window_is_empty (C : ℕ) (h : HoleBound C) : 1 < C ∨ 13 ≤ 12 * C
```
* `Strips11.M8.relocGoalSharp_allows_path6`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGoalSharp_allows_path6 : 39 ≤ 6 * (5 + 2)
```


### `Strips11/Main.lean` (2 theorems)

* `Strips11.Witness.trichotomy`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    trichotomy : PolyPlans ∨ ¬ PolyPlans
```
* `Strips11.Witness.not_polyPlans_of_not_inNP`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_polyPlans_of_not_inNP (h : ¬ InNP (fun n => {T : Task (Fin n) | T.Solvable})) : ¬ PolyPlans
```


### `Strips11/Marginal.lean` (34 theorems)

* `Strips11.Increment.GRpoly_of_GRpolyU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    GRpoly_of_GRpolyU {f : ℕ → ℕ} (h : GRpolyU f) : GRpoly f
```
* `Strips11.Increment.GRpoly_of_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    GRpoly_of_GRne {C : ℕ} (h : GRne C) : GRpoly (fun n => C * n)
```
* `Strips11.Increment.GRpolyU_of_GRU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    GRpolyU_of_GRU {C : ℕ} (h : GRU C) : GRpolyU (fun n => C * n)
```
* *`Strips11.Increment.minLen_le_of_GRpoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_GRpoly (f : ℕ → ℕ) (h : GRpoly f) (n : ℕ) : ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card =
    k → minLen T ≤ f n * T.goal.card
```
* `Strips11.Increment.goal_card_le_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_card_le_of_solvable {T : Task (Fin n)} (hT : T.Solvable) : T.goal.card ≤ n
```
* *`Strips11.Increment.polyPlans_of_GRpoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_GRpoly {f : ℕ → ℕ} (hf : IsPoly f) (h : GRpoly f) : PolyPlans
```
* `Strips11.Increment.polyPlans_of_exists_GRpoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_exists_GRpoly (h : ∃ f : ℕ → ℕ, IsPoly f ∧ GRpoly f) : PolyPlans
```
* `Strips11.Increment.inNP_of_GRpoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_GRpoly {f : ℕ → ℕ} (hf : IsPoly f) (h : GRpoly f) : InNP (fun n => {T : Task (Fin n) |
    T.Solvable})
```
* *`Strips11.Increment.GRpoly_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    GRpoly_of_polyPlans (h : PolyPlans) : ∃ f : ℕ → ℕ, IsPoly f ∧ GRpoly f
```
* *`Strips11.Increment.polyPlans_iff_exists_GRpoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_exists_GRpoly : PolyPlans ↔ ∃ f : ℕ → ℕ, IsPoly f ∧ GRpoly f
```
* *`Strips11.Increment.not_polyPlans_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_polyPlans_iff : ¬ PolyPlans ↔ ∀ f : ℕ → ℕ, IsPoly f → ∃ (n : ℕ) (T : Task (Fin n)), T.Solvable ∧
    T.goal.Nonempty ∧ ∀ l ∈ T.goal, minLen (restrictTask T l) + f n < minLen T
```
* *`Strips11.Increment.polyPlans_of_GRpolyU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_GRpolyU {f : ℕ → ℕ} (hf : IsPoly f) (h : GRpolyU f) : PolyPlans
```
* *`Strips11.Increment.polyPlans_iff_exists_GRpolyU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_exists_GRpolyU : PolyPlans ↔ ∃ f : ℕ → ℕ, IsPoly f ∧ GRpolyU f
```
* `Strips11.Increment.HoleBoundPoly_of_holeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    HoleBoundPoly_of_holeBound {C : ℕ} (h : HoleBound C) : HoleBoundPoly (fun n => C * n * n)
```
* `Strips11.Increment.HoleBoundPoly_of_GRpoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    HoleBoundPoly_of_GRpoly {f : ℕ → ℕ} (h : GRpoly f) : HoleBoundPoly (fun n => f n * n)
```
* *`Strips11.Increment.minLen_le_succ_of_HoleBoundPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_succ_of_HoleBoundPoly {f : ℕ → ℕ} (h : HoleBoundPoly f) (n : ℕ) (T : Task (Fin n)) (hT :
    T.Solvable) : minLen T ≤ f n + 1
```
* *`Strips11.Increment.polyPlans_of_HoleBoundPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_HoleBoundPoly {f : ℕ → ℕ} (hf : IsPoly f) (h : HoleBoundPoly f) : PolyPlans
```
* *`Strips11.Increment.polyPlans_iff_exists_HoleBoundPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_exists_HoleBoundPoly : PolyPlans ↔ ∃ f : ℕ → ℕ, IsPoly f ∧ HoleBoundPoly f
```
* `Strips11.Increment.restrict_eq_goalSet`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    restrict_eq_goalSet (T : Task (Fin n)) (l : Lit (Fin n)) : restrictTask T l = goalSet T
    (T.goal.erase l)
```
* `Strips11.Increment.sat_twin_iff`
  * axioms: propext
  * statement:

```
    sat_twin_iff (s : State (Fin n)) (l : Lit (Fin n)) : s.Sat (Lit.twin l) ↔ ¬ s.Sat l
```
* *`Strips11.Increment.minLen_restrict_eq_min_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_restrict_eq_min_flip (T : Task (Fin n)) (l : Lit (Fin n)) (h1 : T.Solvable) (h2 : (flipGoal T
    l).Solvable) : minLen (restrictTask T l) = min (minLen T) (minLen (flipGoal T l))
```
* *`Strips11.Increment.increment_eq_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    increment_eq_flip (T : Task (Fin n)) (l : Lit (Fin n)) (h1 : T.Solvable) (h2 : (flipGoal T
    l).Solvable) : minLen T - minLen (restrictTask T l) = max 0 (minLen T - minLen (flipGoal T l))
```
* `Strips11.Increment.IsPoly.mul_id`
  * axioms: propext
  * statement:

```
    mul_id {f : ℕ → ℕ} (hf : IsPoly f) : IsPoly (fun m => f m * m)
```
* `Strips11.Increment.exists_reloc_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_reloc_of_solvable {T : Task (Fin n)} (h : T.Solvable) : ∃ m : ℕ, ∃ π : List (Action (Fin n)),
    T.Solves π ∧ relocCount π = m
```
* `Strips11.Increment.minReloc_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minReloc_spec {T : Task (Fin n)} (h : T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves π ∧
    relocCount π = minReloc T
```
* `Strips11.Increment.minReloc_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minReloc_le {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) : minReloc T ≤
    relocCount π
```
* `Strips11.Increment.minReloc_eq_zero_of_not_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minReloc_eq_zero_of_not_solvable {T : Task (Fin n)} (h : ¬ T.Solvable) : minReloc T = 0
```
* `Strips11.Increment.minReloc_restrict_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minReloc_restrict_le {T : Task (Fin n)} (hT : T.Solvable) (l : Lit (Fin n)) : minReloc (restrictTask
    T l) ≤ minReloc T
```
* `Strips11.Increment.minReloc_le_of_RelocMarg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minReloc_le_of_RelocMarg (g : ℕ → ℕ) (h : RelocMarg g) (n : ℕ) : ∀ (k : ℕ) (T : Task (Fin n)),
    T.goal.card = k → minReloc T ≤ g n * T.goal.card
```
* *`Strips11.Increment.polyReloc_of_RelocMarg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_RelocMarg {g : ℕ → ℕ} (hg : IsPoly g) (h : RelocMarg g) : PolyReloc
```
* *`Strips11.Increment.RelocMarg_of_polyReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    RelocMarg_of_polyReloc (h : PolyReloc) : ∃ g : ℕ → ℕ, IsPoly g ∧ RelocMarg g
```
* *`Strips11.Increment.polyReloc_iff_exists_RelocMarg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_iff_exists_RelocMarg : PolyReloc ↔ ∃ g : ℕ → ℕ, IsPoly g ∧ RelocMarg g
```
* `Strips11.Increment.polyPlans_iff_exists_RelocMarg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_exists_RelocMarg : PolyPlans ↔ ∃ g : ℕ → ℕ, IsPoly g ∧ RelocMarg g
```
* `Strips11.Increment.inNP_of_RelocMarg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_RelocMarg {g : ℕ → ℕ} (hg : IsPoly g) (h : RelocMarg g) : InNP (fun n => {T : Task (Fin n) |
    T.Solvable})
```


### `Strips11/Negative.lean` (59 theorems)

* `Strips11.tokenCount_eq_sum`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_eq_sum (P : Cfg V) : tokenCount P = ∑ v : V, (if P v = none then 0 else 1)
```
* `Strips11.tokenCount_update`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_update (P : Cfg V) (i : V) (val : Option Bool) : tokenCount (fun v => if v = i then val
    else P v) + (if P i = none then 0 else 1) = tokenCount P + (if val = none then 0 else 1)
```
* `Strips11.tokenCount_set_of_free`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_set_of_free {P : Cfg V} {l : Lit V} (h : P l.var = none) : tokenCount (P.set l) =
    tokenCount P + 1
```
* `Strips11.tokenCount_set_of_some`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_set_of_some {P : Cfg V} {l : Lit V} {b : Bool} (h : P l.var = some b) : tokenCount (P.set
    l) = tokenCount P
```
* `Strips11.tokenCount_clear_of_some`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_clear_of_some {P : Cfg V} {v : V} {b : Bool} (h : P v = some b) : tokenCount (P.clear v)
    + 1 = tokenCount P
```
* `Strips11.tokenCount_clear_of_free`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_clear_of_free {P : Cfg V} {v : V} (h : P v = none) : tokenCount (P.clear v) = tokenCount
    P
```
* `Strips11.tokenCount_move`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_move {P : Cfg V} {p e : Lit V} (hp : P.holds p) (hfree : p.var = e.var ∨ P e.var = none)
    : tokenCount ((P.clear p.var).set e) = tokenCount P
```
* `Strips11.tokenCount_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_split {P : Cfg V} {e : Lit V} (hfree : P e.var = none) : tokenCount (P.set e) =
    tokenCount P + 1
```
* `Strips11.tokenCount_tgStep_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_tgStep_le {T : Task V} {P P' : Cfg V} {a : Action V} (h : TGStep T P a P') : tokenCount P
    ≤ tokenCount P'
```
* *`Strips11.tokenCount_le_of_tgRun`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_le_of_tgRun {T : Task V} {P Pf : Cfg V} {π : List (Action V)} (h : TGRun T P π Pf) :
    tokenCount P ≤ tokenCount Pf
```
* `Strips11.tokenCount_goalCfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_goalCfg {T : Task V} (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩
    : Lit V) ∈ T.goal → b = b') : tokenCount (goalCfg T) = T.goal.card
```
* `Strips11.tokenCount_eq_goal_card_of_isGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_eq_goal_card_of_isGoal {T : Task V} {Pf : Cfg V} (hgoal : IsGoal T Pf) (hc : ∀ (v : V) (b
    b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b') : tokenCount Pf =
    T.goal.card
```
* *`Strips11.tokenCount_le_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_le_goal_card {T : Task V} {P Pf : Cfg V} {π : List (Action V)} (h : TGRun T P π Pf)
    (hgoal : IsGoal T Pf) (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit V) ∈
    T.goal → b = b') : tokenCount P ≤ T.goal.card
```
* `Strips11.vacate_cfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    vacate_cfg : (vacateP.clear vacateA.pre.var).set vacateA.eff = vacateP'
```
* `Strips11.vacate_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    vacate_step : TGStep vacateTask vacateP vacateA vacateP'
```
* *`Strips11.occupied_set_nonincreasing`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    occupied_set_nonincreasing : ∃ (T : Task (Fin 2)) (P P' : Cfg (Fin 2)) (a : Action (Fin 2)), TGStep
    T P a P' ∧ ∃ v, P v ≠ none ∧ P' v = none
```
* `Strips11.occupied_set_nonincreasing_count_preserved`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    occupied_set_nonincreasing_count_preserved : ∃ (T : Task (Fin 2)) (P P' : Cfg (Fin 2)) (a : Action
    (Fin 2)), TGStep T P a P' ∧ (∃ v, P v ≠ none ∧ P' v = none) ∧ tokenCount P = tokenCount P'
```
* `Strips11.run_append_singleton'`
  * axioms: none
  * statement:

```
    run_append_singleton' {V : Type u} [DecidableEq V] (s : State V) (π : List (Action V)) (a : Action
    V) : run s (π ++ [a]) = (run s π).set a.eff
```
* *`Strips11.valid_append_singleton'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append_singleton' {V : Type u} [DecidableEq V] (T : Task V) (s : State V) (π : List (Action
    V)) (a : Action V) : T.Valid s (π ++ [a]) ↔ T.Valid s π ∧ a ∈ T.acts ∧ (run s π).Sat a.pre
```
* `Strips11.sat_set_of_ne`
  * axioms: propext
  * statement:

```
    sat_set_of_ne {V : Type u} [DecidableEq V] {s : State V} {l g : Lit V} (h : g.var ≠ l.var) : (s.set
    l).Sat g ↔ s.Sat g
```
* `Strips11.valid_restrictTask_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_restrictTask_iff {n : ℕ} {T : Task (Fin n)} {l : Lit (Fin n)} (s : State (Fin n)) {π : List
    (Action (Fin n))} : (Witness.restrictTask T l).Valid s π ↔ T.Valid s π
```
* *`Strips11.minLen_le_succ_of_usable_producer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_succ_of_usable_producer {n : ℕ} {T : Task (Fin n)} {l : Lit (Fin n)} (hl : l ∈ T.goal)
    (hcons : ∀ g ∈ T.goal, ∀ g' ∈ T.goal, g.var = g'.var → g = g') (a : Action (Fin n)) (ha : a ∈
    T.acts) (heff : a.eff = l) (hpre : a.pre ∈ T.goal) (hvar : a.pre.var ≠ l.var) (hT' :
    (Witness.restrictTask T l).Solvable) : Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l)
    + 1
```
* `Strips11.minLen_le_add_of_usable_producer`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_add_of_usable_producer {n : ℕ} {T : Task (Fin n)} {l : Lit (Fin n)} (hl : l ∈ T.goal)
    (hcons : ∀ g ∈ T.goal, ∀ g' ∈ T.goal, g.var = g'.var → g = g') (a : Action (Fin n)) (ha : a ∈
    T.acts) (heff : a.eff = l) (hpre : a.pre ∈ T.goal) (hvar : a.pre.var ≠ l.var) (hT' :
    (Witness.restrictTask T l).Solvable) (C : ℕ) (hC : 1 ≤ C * n) : Witness.minLen T ≤ Witness.minLen
    (Witness.restrictTask T l) + C * n
```
* `Strips11.Witness.mem_succs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_succs {T : Task (Fin n)} {s t : State (Fin n)} : t ∈ succs T s ↔ ∃ a ∈ T.acts, s.Sat a.pre ∧
    step s a = t
```
* `Strips11.Witness.exists_append_singleton_of_length_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_append_singleton_of_length_eq {α : Type} {π : List α} {k : ℕ} (h : π.length = k + 1) : ∃ (π'
    : List α) (a : α), π = π' ++ [a] ∧ π'.length = k
```
* *`Strips11.Witness.reach_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_spec (T : Task (Fin n)) : ∀ (k : ℕ) (s : State (Fin n)), s ∈ reach T k ↔ ∃ π : List (Action
    (Fin n)), π.length ≤ k ∧ T.Valid T.init π ∧ run T.init π = s
```
* `Strips11.Witness.goalBool_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goalBool_spec (T : Task (Fin n)) (s : State (Fin n)) : goalBool T s = true ↔ ∀ l ∈ T.goal, s.Sat l
```
* *`Strips11.Witness.solvesWithin_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvesWithin_spec (T : Task (Fin n)) (k : ℕ) : solvesWithin T k = true ↔ ∃ π : List (Action (Fin
    n)), T.Solves π ∧ π.length ≤ k
```
* `Strips11.Witness.solvesWithin_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvesWithin_mono {T : Task (Fin n)} {j k : ℕ} (hjk : j ≤ k) (h : solvesWithin T j = true) :
    solvesWithin T k = true
```
* `Strips11.Witness.minLen_le_iff_exists`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_iff_exists {T : Task (Fin n)} (hT : T.Solvable) (k : ℕ) : minLen T ≤ k ↔ ∃ π : List
    (Action (Fin n)), T.Solves π ∧ π.length ≤ k
```
* `Strips11.Witness.minLen_eq_of_solvesWithin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_of_solvesWithin {T : Task (Fin n)} {k : ℕ} (hk : 1 ≤ k) (h1 : solvesWithin T k = true) (h2
    : solvesWithin T (k - 1) = false) : minLen T = k
```
* `Strips11.Witness.minLen_eq_zero_of_solvesWithin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_zero_of_solvesWithin {T : Task (Fin n)} (h : solvesWithin T 0 = true) : minLen T = 0
```
* `Strips11.minLen_grTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_grTask : Witness.minLen grTask = 8
```
* `Strips11.minLen_grTask_del0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_grTask_del0 : Witness.minLen (Witness.restrictTask grTask ⟨0, true⟩) = 1
```
* `Strips11.minLen_grTask_del1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_grTask_del1 : Witness.minLen (Witness.restrictTask grTask ⟨1, false⟩) = 1
```
* `Strips11.grTask_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    grTask_solvable : grTask.Solvable
```
* *`Strips11.not_GR_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GR_one : ¬ Witness.GR 1
```
* `Strips11.minLen_eng6Task`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eng6Task : Witness.minLen eng6Task = 18
```
* `Strips11.minLen_eng6Task_del0`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eng6Task_del0 : Witness.minLen (Witness.restrictTask eng6Task ⟨0, false⟩) = 2
```
* `Strips11.minLen_eng6Task_del2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eng6Task_del2 : Witness.minLen (Witness.restrictTask eng6Task ⟨2, false⟩) = 4
```
* `Strips11.minLen_eng6Task_del5`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eng6Task_del5 : Witness.minLen (Witness.restrictTask eng6Task ⟨5, true⟩) = 0
```
* `Strips11.eng6Task_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eng6Task_solvable : eng6Task.Solvable
```
* *`Strips11.not_GR_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GR_two : ¬ Witness.GR 2
```
* `Strips11.lit_eq_of_var_eq_of_val_eq`
  * axioms: none
  * statement:

```
    lit_eq_of_var_eq_of_val_eq {n : ℕ} {l l' : Lit (Fin n)} (h1 : l.var = l'.var) (h2 : l.val = l'.val)
    : l = l'
```
* `Strips11.bool_eq_of_ne_of_ne`
  * axioms: propext
  * statement:

```
    bool_eq_of_ne_of_ne {b b' x : Bool} (h : b ≠ x) (h' : b' ≠ x) : b = b'
```
* *`Strips11.exists_increment_le_one_of_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_increment_le_one_of_total {n : ℕ} {T : Task (Fin n)} (htot : ∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩
    : Lit (Fin n)) ∈ T.goal) (hne : T.goal.Nonempty) (hT : T.Solvable) : ∃ l ∈ T.goal, Witness.minLen T
    ≤ Witness.minLen (Witness.restrictTask T l) + 1
```
* `Strips11.exists_increment_le_n_of_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_increment_le_n_of_total {n : ℕ} (hn : 1 ≤ n) {T : Task (Fin n)} (htot : ∀ v : Fin n, ∃ b :
    Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) (hne : T.goal.Nonempty) (hT : T.Solvable) : ∃ l ∈ T.goal,
    Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l) + 1 * n
```
* `Strips11.SplitsTo.exists`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} (h : TGRun T P π
    Pf) : ∃ k, SplitsTo h k
```
* `Strips11.SplitsTo.tokenCount_eq_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_eq_add {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} {h :
    TGRun T P π Pf} {k : ℕ} (hk : SplitsTo h k) : tokenCount Pf = tokenCount P + k
```
* *`Strips11.exists_splits_eq_goal_card_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_splits_eq_goal_card_sub {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action
    (Fin n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf) (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ :
    Lit (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') : ∃ k, SplitsTo h k ∧ k =
    T.goal.card - tokenCount P
```
* `Strips11.exists_splits_le_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_splits_le_goal_card {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin
    n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf) (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit
    (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') : ∃ k, SplitsTo h k ∧ k ≤ T.goal.card
    ∧ tokenCount P + k = T.goal.card
```
* `Strips11.Witness.splitCount_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    splitCount_spec {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} (h :
    TGRun T P π Pf) : SplitsTo h (splitCount h)
```
* *`Strips11.Witness.tokenCount_eq_add_splitCount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokenCount_eq_add_splitCount {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin
    n))} (h : TGRun T P π Pf) : tokenCount Pf = tokenCount P + splitCount h
```
* *`Strips11.Witness.splitCount_eq_goal_card_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    splitCount_eq_goal_card_sub {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin
    n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf) (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit
    (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') : splitCount h = T.goal.card -
    tokenCount P
```
* `Strips11.Witness.splitCount_le_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    splitCount_le_goal_card {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))}
    (h : TGRun T P π Pf) (hgoal : IsGoal T Pf) (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n))
    ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') : splitCount h ≤ T.goal.card
```
* `Strips11.grGoal_nonempty`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    grGoal_nonempty : grGoal.Nonempty
```
* `Strips11.eng6Goal_nonempty`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eng6Goal_nonempty : eng6Goal.Nonempty
```
* *`Strips11.not_GRne_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRne_one : ¬ GRne 1
```
* *`Strips11.not_GRne_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRne_two : ¬ GRne 2
```


### `Strips11/NetConfFree.lean` (9 theorems)

* `Strips11.Net.killers_subset_postset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    killers_subset_postset (T : Task (Fin n)) (l : Lit (Fin n)) : killers T l ⊆ postset T l
```
* `Strips11.Net.cf_elim`
  * axioms: propext, Quot.sound
  * statement:

```
    cf_elim {T : Task (Fin n)} (h : ConfFree T) (l : Lit (Fin n)) (hl : 1 < (postset T l).card) :
    (killers T l).card = 0
```
* `Strips11.Net.writes_lit_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_lit_le_one (T : Task (Fin n)) (hcf : ConfFree T) (l : Lit (Fin n)) : (T.acts.filter (fun a =>
    a.eff = l)).card ≤ 1
```
* `Strips11.Net.reads_write_of_both`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reads_write_of_both (T : Task (Fin n)) (hcf : ConfFree T) {v : Fin n} {c₀ c₁ : Action (Fin n)} (hc₀
    : c₀ ∈ T.acts) (hc₁ : c₁ ∈ T.acts) (h0 : c₀.eff = (⟨v, false⟩ : Lit (Fin n))) (h1 : c₁.eff = (⟨v,
    true⟩ : Lit (Fin n))) {a : Action (Fin n)} (ha : a ∈ T.acts) (hread : a.pre.var = v) : a.eff.var = v
```
* `Strips11.Net.step_erase_pair`
  * axioms: propext, Quot.sound
  * statement:

```
    step_erase_pair {s : State (Fin n)} {v : Fin n} {σ : List (Action (Fin n))} {a b : Action (Fin n)}
    (hwa : a.eff.var = v) (hwb : b.eff.var = v) (hσW : ∀ c ∈ σ, c.eff.var ≠ v) (hvb : b.eff.val = s v) :
    step (run (step s a) σ) b = run s σ
```
* `Strips11.Net.run_erase_pair`
  * axioms: propext, Quot.sound
  * statement:

```
    run_erase_pair {s : State (Fin n)} {v : Fin n} {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin
    n)} (hwa : a.eff.var = v) (hwb : b.eff.var = v) (hσW : ∀ c ∈ σ, c.eff.var ≠ v) (hvb : b.eff.val =
    (run s π₁) v) : run s (π₁ ++ σ ++ π₂) = run s (π₁ ++ a :: (σ ++ b :: π₂))
```
* `Strips11.Net.writes_var_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_var_le_one (T : Task (Fin n)) (hcf : ConfFree T) {π : List (Action (Fin n))} (hsol : T.Solves
    π) (hlen : π.length = Witness.minLen T) (v : Fin n) : (π.filter (fun a => a.eff.var = v)).length ≤ 1
```
* *`Strips11.Net.minLen_le_of_confFree`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_confFree (T : Task (Fin n)) (hcf : ConfFree T) (hT : T.Solvable) : Witness.minLen T ≤ n
```
* `Strips11.Net.confFree_of_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    confFree_of_flip (T : Task (Fin n)) (h : ∀ a ∈ T.acts, a.pre = Lit.twin a.eff) : ConfFree T
```


### `Strips11/NoFlip.lean` (30 theorems)

* `Strips11.Witness.extLit_var`
  * axioms: none
  * statement:

```
    extLit_var (l : Lit (Fin n)) : (extLit l).var = origVar l.var
```
* `Strips11.Witness.extLit_val`
  * axioms: none
  * statement:

```
    extLit_val (l : Lit (Fin n)) : (extLit l).val = l.val
```
* `Strips11.Witness.extLit_inj`
  * axioms: propext
  * statement:

```
    extLit_inj {l l' : Lit (Fin n)} (h : extLit l = extLit l') : l = l'
```
* `Strips11.Witness.extState_orig`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    extState_orig (s : State (Fin n)) (v : Fin n) : extState s (origVar v) = s v
```
* `Strips11.Witness.extState_ext`
  * axioms: propext, Quot.sound
  * statement:

```
    extState_ext (s : State (Fin n)) : extState s (extVar n) = false
```
* `Strips11.Witness.extAction_pre_triv`
  * axioms: propext
  * statement:

```
    extAction_pre_triv {a : Action (Fin n)} (h : a.pre = a.eff) : (extAction a).pre = extLit a.pre
```
* `Strips11.Witness.extAction_eff_triv`
  * axioms: propext
  * statement:

```
    extAction_eff_triv {a : Action (Fin n)} (h : a.pre = a.eff) : (extAction a).eff = (⟨extVar n, false⟩
    : Lit (Fin (n + 1)))
```
* `Strips11.Witness.extAction_pre_flip`
  * axioms: propext
  * statement:

```
    extAction_pre_flip {a : Action (Fin n)} (h1 : a.pre ≠ a.eff) (h2 : a.pre.var = a.eff.var) :
    (extAction a).pre = (⟨extVar n, false⟩ : Lit (Fin (n + 1)))
```
* `Strips11.Witness.extAction_eff_flip`
  * axioms: propext
  * statement:

```
    extAction_eff_flip {a : Action (Fin n)} (h1 : a.pre ≠ a.eff) (h2 : a.pre.var = a.eff.var) :
    (extAction a).eff = extLit a.eff
```
* `Strips11.Witness.extAction_pre_copy`
  * axioms: propext
  * statement:

```
    extAction_pre_copy {a : Action (Fin n)} (h : a.pre.var ≠ a.eff.var) : (extAction a).pre = extLit
    a.pre
```
* `Strips11.Witness.extAction_eff_copy`
  * axioms: propext
  * statement:

```
    extAction_eff_copy {a : Action (Fin n)} (h : a.pre.var ≠ a.eff.var) : (extAction a).eff = extLit
    a.eff
```
* *`Strips11.Witness.extAction_not_self`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    extAction_not_self (a : Action (Fin n)) : (extAction a).pre.var ≠ (extAction a).eff.var
```
* *`Strips11.Witness.extState_set`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    extState_set (s : State (Fin n)) (l : Lit (Fin n)) : (extState s).set (extLit l) = extState (s.set
    l)
```
* *`Strips11.Witness.step_ext_of_sat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_ext_of_sat (s : State (Fin n)) (a : Action (Fin n)) (hs : s.Sat a.pre) : step (extState s)
    (extAction a) = extState (step s a)
```
* *`Strips11.Witness.step_ext_noop`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_ext_noop (s : State (Fin n)) (a : Action (Fin n)) (h1 : a.pre ≠ a.eff) (h2 : a.pre.var =
    a.eff.var) (hs : ¬ s.Sat a.pre) : step (extState s) (extAction a) = extState s
```
* *`Strips11.Witness.ext_sat_pre_triv`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ext_sat_pre_triv {a : Action (Fin n)} (h : a.pre = a.eff) (s : State (Fin n)) : (extState s).Sat
    (extAction a).pre ↔ s.Sat a.pre
```
* `Strips11.Witness.ext_sat_pre_copy`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ext_sat_pre_copy {a : Action (Fin n)} (h : a.pre.var ≠ a.eff.var) (s : State (Fin n)) : (extState
    s).Sat (extAction a).pre ↔ s.Sat a.pre
```
* `Strips11.Witness.ext_sat_pre_of_sat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ext_sat_pre_of_sat {a : Action (Fin n)} {s : State (Fin n)} (hs : s.Sat a.pre) : (extState s).Sat
    (extAction a).pre
```
* `Strips11.Witness.extTask_noFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    extTask_noFlip (T : Task (Fin n)) : ∀ a ∈ (extTask T).acts, a.pre.var ≠ a.eff.var
```
* `Strips11.Witness.valid_ext`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_ext (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
    (extTask T).Valid (extState s) (π.map extAction)
```
* `Strips11.Witness.run_ext`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run_ext (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π → run
    (extState s) (π.map extAction) = extState (run s π)
```
* `Strips11.Witness.valid_mem_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_mem_acts (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
    ∀ a ∈ π, a ∈ T.acts
```
* `Strips11.Witness.solves_ext`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_ext {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) : (extTask T).Solves
    (π.map extAction)
```
* `Strips11.Witness.exists_plan_of_ext_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_of_ext_valid (T : Task (Fin n)) : ∀ (σ : List (Action (Fin (n + 1)))) (s : State (Fin
    n)), (∀ a ∈ σ, a ∈ (extTask T).acts) → (extTask T).Valid (extState s) σ → ∃ π' : List (Action (Fin
    n)), T.Valid s π' ∧ π'.length ≤ σ.length ∧ run (extState s) σ = extState (run s π')
```
* `Strips11.Witness.solvable_iff_ext`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable_iff_ext (T : Task (Fin n)) : T.Solvable ↔ (extTask T).Solvable
```
* *`Strips11.Witness.minLen_ext`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_ext (T : Task (Fin n)) : minLen (extTask T) = minLen T
```
* *`Strips11.Witness.relocCount_eq_length_of_noFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocCount_eq_length_of_noFlip (π : List (Action (Fin n))) (h : ∀ a ∈ π, a.pre.var ≠ a.eff.var) :
    relocCount π = π.length
```
* *`Strips11.Witness.minLen_le_of_noFlipReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_noFlipReloc {q : ℕ → ℕ} (hq : ∀ (m : ℕ) (T : Task (Fin m)), (∀ a ∈ T.acts, a.pre.var ≠
    a.eff.var) → T.Solvable → ∃ π : List (Action (Fin m)), T.Solves π ∧ relocCount π ≤ q m) (T : Task
    (Fin n)) (hT : T.Solvable) : minLen T ≤ q (n + 1)
```
* `Strips11.Witness.minLen_le_of_noFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_noFlip {p : ℕ → ℕ} (hp : ∀ (m : ℕ) (T : Task (Fin m)), (∀ a ∈ T.acts, a.pre.var ≠
    a.eff.var) → T.Solvable → minLen T ≤ p m) (T : Task (Fin n)) (hT : T.Solvable) : minLen T ≤ p (n +
    1)
```
* *`Strips11.Witness.polyPlans_of_noFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_noFlip (p : ℕ → ℕ) (hpoly : IsPoly p) (hp : ∀ (m : ℕ) (T : Task (Fin m)), (∀ a ∈
    T.acts, a.pre.var ≠ a.eff.var) → T.Solvable → minLen T ≤ p m) : PolyPlans
```


### `Strips11/NoFreeLap.lean` (36 theorems)

* `Strips11.M5NoFreeLap.pi2_len`
  * axioms: propext
  * statement:

```
    pi2_len : pi2.length = 3
```
* `Strips11.M5NoFreeLap.i0_val`
  * axioms: propext
  * statement:

```
    i0_val : (i0 : Fin pi2.length).1 = 0
```
* `Strips11.M5NoFreeLap.i1_val`
  * axioms: propext
  * statement:

```
    i1_val : (i1 : Fin pi2.length).1 = 1
```
* `Strips11.M5NoFreeLap.i2_val`
  * axioms: propext
  * statement:

```
    i2_val : (i2 : Fin pi2.length).1 = 2
```
* `Strips11.M5NoFreeLap.valid2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid2 : T2.Valid T2.init pi2
```
* `Strips11.M5NoFreeLap.goal2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal2 : ∀ l ∈ T2.goal, (run T2.init pi2).Sat l
```
* `Strips11.M5NoFreeLap.solves2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves2 : T2.Solves pi2
```
* `Strips11.M5NoFreeLap.bd_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_zero : Bellman.bd 0 T2 = false
```
* `Strips11.M5NoFreeLap.bd_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_one : Bellman.bd 1 T2 = false
```
* `Strips11.M5NoFreeLap.bd_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_two : Bellman.bd 2 T2 = false
```
* `Strips11.M5NoFreeLap.bd_three`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    bd_three : Bellman.bd 3 T2 = true
```
* `Strips11.M5NoFreeLap.solvable2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable2 : T2.Solvable
```
* *`Strips11.M5NoFreeLap.minLen2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen2 : minLen T2 = 3
```
* `Strips11.M5NoFreeLap.len2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    len2 : pi2.length = minLen T2
```
* `Strips11.M5NoFreeLap.noop2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    noop2 : NoOpFree T2.init pi2
```
* `Strips11.M5NoFreeLap.nxt2_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt2_zero : nxt pi2 i0 = 2
```
* `Strips11.M5NoFreeLap.nxt2_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt2_one : nxt pi2 i1 = 3
```
* `Strips11.M5NoFreeLap.nxt2_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt2_two : nxt pi2 i2 = 3
```
* `Strips11.M5NoFreeLap.justR_eq_some_of`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_eq_some_of {m : ℕ} {π : List (Action (Fin m))} {i j : Fin π.length} (h1 : i.1 < j.1) (h2 : j.1
    < nxt π i) (h3 : preAt π j.1 = some (wvar π i)) (h4 : ∀ k, i.1 < k → k < j.1 → preAt π k ≠ some
    (wvar π i)) : justR π i = some j
```
* `Strips11.M5NoFreeLap.justR_eq_none_of`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR_eq_none_of {m : ℕ} {π : List (Action (Fin m))} {i : Fin π.length} (h : ¬ ∃ k, i.1 < k ∧ k <
    nxt π i ∧ preAt π k = some (wvar π i)) : justR π i = none
```
* `Strips11.M5NoFreeLap.justR2_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR2_zero : justR pi2 i0 = some i1
```
* `Strips11.M5NoFreeLap.justR2_one_some`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR2_one_some : (justR pi2 i1).isSome
```
* `Strips11.M5NoFreeLap.justR2_one_ne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR2_one_ne : justR pi2 i1 ≠ none
```
* `Strips11.M5NoFreeLap.rIter2_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter2_two : rIter pi2 2 i0 = justR pi2 i1
```
* `Strips11.M5NoFreeLap.rIter2_two_ne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rIter2_two_ne : rIter pi2 2 i0 ≠ none
```
* *`Strips11.M5NoFreeLap.lev2_zero_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev2_zero_ge : 3 ≤ lev pi2 i0
```
* *`Strips11.M5NoFreeLap.depth2_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depth2_ge : 3 ≤ depth pi2
```
* `Strips11.M5NoFreeLap.justR2_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    justR2_two : justR pi2 i2 = none
```
* *`Strips11.M5NoFreeLap.lev2_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev2_one : lev pi2 i1 = 2
```
* `Strips11.M5NoFreeLap.lev2_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev2_two : lev pi2 i2 = 1
```
* `Strips11.M5NoFreeLap.lev2_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lev2_zero : lev pi2 i0 = 3
```
* *`Strips11.M5NoFreeLap.depth2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    depth2 : depth pi2 = 3
```
* `Strips11.M5NoFreeLap.hjust2`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hjust2 : ∀ j : Fin pi2.length, nxt pi2 j < pi2.length → justR pi2 j ≠ none
```
* *`Strips11.M5NoFreeLap.laps2_zero_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    laps2_zero_ge : 1 ≤ laps pi2 i0
```
* *`Strips11.M5NoFreeLap.no_free_lap_inequality_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_free_lap_inequality_false : ∃ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin
    π.length), T.Solves π ∧ π.length = minLen T ∧ NoOpFree T.init π ∧ (∀ j : Fin π.length, nxt π j <
    π.length → justR π j ≠ none) ∧ π.length - lev π i < laps π i
```
* *`Strips11.M5NoFreeLap.two_mul_depth_inequality_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_mul_depth_inequality_false : ∃ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves
    π ∧ π.length = minLen T ∧ NoOpFree T.init π ∧ (∀ j : Fin π.length, nxt π j < π.length → justR π j ≠
    none) ∧ π.length + n < 2 * depth π
```


### `Strips11/Normalize.lean` (27 theorems)

* `Strips11.Witness.xor_xor_self`
  * axioms: none
  * statement:

```
    xor_xor_self (a b : Bool) : Bool.xor (Bool.xor a b) b = a
```
* `Strips11.Witness.xor_right_inj`
  * axioms: propext
  * statement:

```
    xor_right_inj {a b c : Bool} (h : Bool.xor a c = Bool.xor b c) : a = b
```
* `Strips11.Witness.xor_self`
  * axioms: none
  * statement:

```
    xor_self (a : Bool) : Bool.xor a a = false
```
* `Strips11.Witness.compLit_compLit`
  * axioms: none
  * statement:

```
    compLit_compLit (base : State (Fin n)) (l : Lit (Fin n)) : compLit base (compLit base l) = l
```
* `Strips11.Witness.compLit_inj`
  * axioms: none
  * statement:

```
    compLit_inj (base : State (Fin n)) : Function.Injective (compLit base)
```
* `Strips11.Witness.compState_compState`
  * axioms: Quot.sound
  * statement:

```
    compState_compState (base s : State (Fin n)) : compState base (compState base s) = s
```
* `Strips11.Witness.compState_sat`
  * axioms: propext
  * statement:

```
    compState_sat (base s : State (Fin n)) (l : Lit (Fin n)) : (compState base s).Sat (compLit base l) ↔
    s.Sat l
```
* `Strips11.Witness.compState_sat_compAct_pre`
  * axioms: propext
  * statement:

```
    compState_sat_compAct_pre (base s : State (Fin n)) (a : Action (Fin n)) : (compState base s).Sat
    (compAct base a).pre ↔ s.Sat a.pre
```
* `Strips11.Witness.compState_step`
  * axioms: propext, Quot.sound
  * statement:

```
    compState_step (base s : State (Fin n)) (a : Action (Fin n)) : compState base (step s a) = step
    (compState base s) (compAct base a)
```
* `Strips11.Witness.compState_run`
  * axioms: propext, Quot.sound
  * statement:

```
    compState_run (base s : State (Fin n)) (π : List (Action (Fin n))) : compState base (run s π) = run
    (compState base s) (π.map (compAct base))
```
* `Strips11.Witness.compAct_inj`
  * axioms: none
  * statement:

```
    compAct_inj (base : State (Fin n)) : Function.Injective (compAct base)
```
* `Strips11.Witness.compTask_compTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_compTask (base : State (Fin n)) (T : Task (Fin n)) : compTask base (compTask base T) = T
```
* `Strips11.Witness.compTask_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_valid (base : State (Fin n)) (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action
    (Fin n))), T.Valid s π ↔ (compTask base T).Valid (compState base s) (π.map (compAct base))
```
* `Strips11.Witness.compTask_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_solves (base : State (Fin n)) (T : Task (Fin n)) (π : List (Action (Fin n))) : T.Solves π ↔
    (compTask base T).Solves (π.map (compAct base))
```
* `Strips11.Witness.compTask_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_goal_card (base : State (Fin n)) (T : Task (Fin n)) : (compTask base T).goal.card =
    T.goal.card
```
* `Strips11.Witness.compTask_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_solvable (base : State (Fin n)) (T : Task (Fin n)) : T.Solvable ↔ (compTask base
    T).Solvable
```
* `Strips11.Witness.compTask_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_minLen (base : State (Fin n)) (T : Task (Fin n)) : minLen (compTask base T) = minLen T
```
* `Strips11.Witness.compTask_self_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    compTask_self_init (T : Task (Fin n)) : (compTask T.init T).init = allFalse n
```
* *`Strips11.Witness.exists_allFalse_minLen_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_allFalse_minLen_eq (T : Task (Fin n)) : (compTask T.init T).init = allFalse n ∧ minLen
    (compTask T.init T) = minLen T
```
* `Strips11.Witness.valid_congr_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_congr_acts {T T' : Task (Fin n)} (h : T'.acts = T.acts) (s : State (Fin n)) (π : List (Action
    (Fin n))) : T'.Valid s π ↔ T.Valid s π
```
* *`Strips11.Witness.polyPlans_of_zeroTotalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_zeroTotalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : ZeroTotalBound p) : PolyPlans
```
* `Strips11.Witness.zeroTotalBound_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    zeroTotalBound_of_polyPlans (h : PolyPlans) : ∃ p : ℕ → ℕ, IsPoly p ∧ ZeroTotalBound p
```
* *`Strips11.Witness.polyPlans_iff_zeroTotalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_zeroTotalBound : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ ZeroTotalBound p
```
* `Strips11.Witness.card_fullGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_fullGoal (t : State (Fin n)) : (Sens.fullGoal t).card = n
```
* *`Strips11.Witness.polyPlans_of_reachBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_reachBound {p : ℕ → ℕ} (hp : IsPoly p) (h : ReachBound p) : PolyPlans
```
* *`Strips11.Witness.reachBound_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachBound_of_polyPlans (h : PolyPlans) : ∃ p : ℕ → ℕ, IsPoly p ∧ ReachBound p
```
* *`Strips11.Witness.polyPlans_iff_reachBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_reachBound : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ ReachBound p
```


### `Strips11/Occ.lean` (38 theorems)

* `Strips11.Witness.card_lit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_lit (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n
```
* `Strips11.Witness.card_action`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_action (n : ℕ) : Fintype.card (Action (Fin n)) = 4 * n ^ 2
```
* `Strips11.Witness.occ_cons`
  * axioms: propext
  * statement:

```
    occ_cons (a b : Action (Fin n)) (π : List (Action (Fin n))) : occ a (b :: π) = occ a π + if b = a
    then 1 else 0
```
* `Strips11.Witness.occ_nil`
  * axioms: none
  * statement:

```
    occ_nil (a : Action (Fin n)) : occ a ([] : List (Action (Fin n))) = 0
```
* `Strips11.Witness.occ_le_length`
  * axioms: propext
  * statement:

```
    occ_le_length (a : Action (Fin n)) (π : List (Action (Fin n))) : occ a π ≤ π.length
```
* `Strips11.Witness.occ_le_occMax`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    occ_le_occMax (a : Action (Fin n)) (π : List (Action (Fin n))) : occ a π ≤ occMax π
```
* `Strips11.Witness.occMax_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    occMax_le_length (π : List (Action (Fin n))) : occMax π ≤ π.length
```
* *`Strips11.Witness.sum_occ_eq_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_occ_eq_length (π : List (Action (Fin n))) : ∑ a : Action (Fin n), occ a π = π.length
```
* *`Strips11.Witness.length_le_card_mul_occMax`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_card_mul_occMax (π : List (Action (Fin n))) : π.length ≤ Fintype.card (Action (Fin n)) *
    occMax π
```
* *`Strips11.Witness.length_le_four_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_four_mul (π : List (Action (Fin n))) : π.length ≤ 4 * n ^ 2 * occMax π
```
* `Strips11.Witness.minLen_le_four_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_four_mul {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) : minLen T ≤ 4 *
    n ^ 2 * occMax π
```
* `Strips11.Witness.isPoly_quad_mul`
  * axioms: propext
  * statement:

```
    isPoly_quad_mul {f : ℕ → ℕ} (hf : IsPoly f) : IsPoly (fun m => 4 * m ^ 2 * f m)
```
* `Strips11.Witness.isPoly_quad_lin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isPoly_quad_lin : IsPoly (fun m => 4 * m ^ 2 * (2 * m + 1))
```
* `Strips11.Witness.isPoly_quad_cubic`
  * axioms: propext
  * statement:

```
    isPoly_quad_cubic (C : ℕ) : IsPoly (fun m => 4 * m ^ 2 * (C * m))
```
* *`Strips11.Witness.polyPlans_of_polyOcc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyOcc (h : PolyOcc) : PolyPlans
```
* `Strips11.Witness.polyOcc_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyOcc_of_polyPlans (h : PolyPlans) : PolyOcc
```
* *`Strips11.Witness.polyPlans_iff_polyOcc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_polyOcc : PolyPlans ↔ PolyOcc
```
* `Strips11.Witness.inNP_of_polyOcc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_polyOcc (h : PolyOcc) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.Witness.polyPlans_of_occBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_occBound (C : ℕ) (h : OccBound C) : PolyPlans
```
* `Strips11.Witness.inNP_of_occBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_occBound (C : ℕ) (h : OccBound C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.Witness.polyPlans_of_repeatCeiling`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_repeatCeiling (h : RepeatCeiling) : PolyPlans
```
* `Strips11.Witness.inNP_of_repeatCeiling`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_repeatCeiling (h : RepeatCeiling) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Witness.litCount_cons`
  * axioms: propext
  * statement:

```
    litCount_cons (l : Lit (Fin n)) (x : Action (Fin n)) (π : List (Action (Fin n))) : litCount l (x ::
    π) = litCount l π + if x.eff = l then 1 else 0
```
* `Strips11.Witness.occ_append`
  * axioms: propext, Quot.sound
  * statement:

```
    occ_append (a : Action (Fin n)) (p q : List (Action (Fin n))) : occ a (p ++ q) = occ a p + occ a q
```
* `Strips11.Witness.litCount_append`
  * axioms: propext, Quot.sound
  * statement:

```
    litCount_append (l : Lit (Fin n)) (p q : List (Action (Fin n))) : litCount l (p ++ q) = litCount l p
    + litCount l q
```
* `Strips11.Witness.occ_single`
  * axioms: propext
  * statement:

```
    occ_single (a x : Action (Fin n)) : occ a [x] = if x = a then 1 else 0
```
* `Strips11.Witness.litCount_single`
  * axioms: propext
  * statement:

```
    litCount_single (l : Lit (Fin n)) (x : Action (Fin n)) : litCount l [x] = if x.eff = l then 1 else 0
```
* `Strips11.Witness.run_append`
  * axioms: propext
  * statement:

```
    run_append (s : State (Fin n)) (p q : List (Action (Fin n))) : run s (p ++ q) = run (run s p) q
```
* `Strips11.Witness.run_single`
  * axioms: none
  * statement:

```
    run_single (s : State (Fin n)) (x : Action (Fin n)) : run s [x] = step s x
```
* `Strips11.Witness.stepwise_get`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepwise_get (s : State (Fin n)) (π : List (Action (Fin n))) (hw : Stepwise s π) : ∀ (i : ℕ) (h : i
    < π.length), (run s (π.take i)).Sat (π[i]).pre ∧ ¬ (run s (π.take i)).Sat (π[i]).eff
```
* *`Strips11.Witness.occ_le_one_add_litCount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    occ_le_one_add_litCount (s : State (Fin n)) (π : List (Action (Fin n))) (hw : Stepwise s π) (a :
    Action (Fin n)) : occ a π ≤ 1 + litCount a.eff.twin π
```
* *`Strips11.Witness.valid_get`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_get {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} (h : T.Valid s π) : ∀
    (i : ℕ) (hi : i < π.length), (run s (π.take i)).Sat (π[i]).pre
```
* `Strips11.Witness.valid_of_noop`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_noop {T : Task (Fin n)} {s : State (Fin n)} {p q : List (Action (Fin n))} {x : Action (Fin
    n)} (h : T.Valid s (p ++ x :: q)) (hx : step (run s p) x = run s p) : T.Valid s (p ++ q)
```
* `Strips11.Witness.run_of_noop`
  * axioms: propext
  * statement:

```
    run_of_noop {s : State (Fin n)} {p q : List (Action (Fin n))} {x : Action (Fin n)} (hx : step (run s
    p) x = run s p) : run s (p ++ x :: q) = run s (p ++ q)
```
* `Strips11.Witness.effective_of_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    effective_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen :
    π.length = minLen T) (i : ℕ) (hi : i < π.length) : ¬ (run T.init (π.take i)).Sat (π[i]).eff
```
* `Strips11.Witness.stepwise_of_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepwise_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} (h : T.Valid s
    π) (heff : ∀ (i : ℕ) (hi : i < π.length), ¬ (run s (π.take i)).Sat (π[i]).eff) : Stepwise s π
```
* *`Strips11.Witness.stepwise_of_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepwise_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length
    = minLen T) : Stepwise T.init π
```
* *`Strips11.Witness.occ_le_one_add_litCount_of_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    occ_le_one_add_litCount_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) (a : Action (Fin n)) : occ a π ≤ 1 + litCount a.eff.twin π
```


### `Strips11/Path6.lean` (20 theorems)

* `Strips11.Path6.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 6)) : encv s < 64
```
* `Strips11.Path6.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 39
```
* `Strips11.Path6.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Path6.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Path6.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Path6.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Path6.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 39
```
* `Strips11.Path6.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Path6.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 39
```
* `Strips11.Path6.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 39 ≤ minLen T
```
* *`Strips11.Path6.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 39
```
* `Strips11.Path6.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 5
```
* *`Strips11.Path6.not_holeBound_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_holeBound_one : ¬ HoleBound 1
```
* *`Strips11.Path6.holeBound_const_ge_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_const_ge_two (C : ℕ) (h : HoleBound C) : 2 ≤ C
```
* `Strips11.Path6.rhoR_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoR_init : rhoR (enc T.init) = 39
```
* `Strips11.Path6.rhoR_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoR_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rhoR (enc s) = 0
```
* `Strips11.Path6.rhoR_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoR_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre → rhoR (enc s) ≤ (if
    isRelocB a then 1 else 0) + rhoR (enc (step s a))
```
* *`Strips11.Path6.T_minReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minReloc : ∀ π : List (Action (Fin 6)), T.Solves π → 39 ≤ relocCount π
```
* *`Strips11.Path6.not_hasReloc_33`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_hasReloc_33 : ¬ RelocCore.HasReloc T 33
```
* `Strips11.Path6.not_hasReloc_30`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_hasReloc_30 : ¬ RelocCore.HasReloc T 30
```


### `Strips11/Path6Classes.lean` (4 theorems)

* `Strips11.Path6.T_relEdge03`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_relEdge03 : RelocCycle.RelEdge T ⟨0, false⟩ ⟨3, false⟩
```
* `Strips11.Path6.T_relEdge30`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_relEdge30 : RelocCycle.RelEdge T ⟨3, false⟩ ⟨0, false⟩
```
* `Strips11.Path6.T_hasRelCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_hasRelCycle : RelocCycle.HasRelCycle T
```
* `Strips11.Path6.T_not_rankable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_not_rankable : ¬ ∃ rk : Lit (Fin 6) → ℕ, ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre
```


### `Strips11/Path7.lean` (13 theorems)

* `Strips11.Path7.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 7)) : encv s < 128
```
* `Strips11.Path7.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 49
```
* `Strips11.Path7.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Path7.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Path7.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Path7.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Path7.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 49
```
* `Strips11.Path7.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Path7.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 49
```
* `Strips11.Path7.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 49 ≤ minLen T
```
* *`Strips11.Path7.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 49
```
* `Strips11.Path7.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 7
```
* `Strips11.Path7.T_minLen_eq_n_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_eq_n_sq : minLen T = 7 * 7
```


### `Strips11/Path8.lean` (12 theorems)

* `Strips11.Path8.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.Path8.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 52
```
* `Strips11.Path8.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Path8.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Path8.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Path8.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Path8.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 52
```
* `Strips11.Path8.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Path8.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 52
```
* `Strips11.Path8.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 52 ≤ minLen T
```
* *`Strips11.Path8.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 52
```
* `Strips11.Path8.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 8
```


### `Strips11/Peel.lean` (54 theorems)

* `Strips11.Reverse.Cfg.set_eq_self`
  * axioms: propext, Quot.sound
  * statement:

```
    set_eq_self {P : Cfg V} {l : Lit V} (h : P.holds l) : P.set l = P
```
* `Strips11.Reverse.Cfg.clear_eq_self`
  * axioms: propext, Quot.sound
  * statement:

```
    clear_eq_self {P : Cfg V} {v : V} (h : P v = none) : P.clear v = P
```
* `Strips11.Reverse.Cfg.clear_set_same`
  * axioms: propext, Quot.sound
  * statement:

```
    clear_set_same (P : Cfg V) (l : Lit V) : (P.set l).clear l.var = P.clear l.var
```
* `Strips11.Reverse.Cfg.clear_set_self`
  * axioms: propext, Quot.sound
  * statement:

```
    clear_set_self {P : Cfg V} {l : Lit V} (h : P.holds l) : (P.clear l.var).set l = P
```
* `Strips11.Reverse.hop_back`
  * axioms: propext, Quot.sound
  * statement:

```
    hop_back {P : Cfg V} {a : Action V} (hp : P.holds a.pre) (hfree : a.pre.var = a.eff.var ∨ P
    a.eff.var = none) : P = (((P.clear a.pre.var).set a.eff).clear a.eff.var).set a.pre
```
* `Strips11.Reverse.hop_fwd`
  * axioms: propext, Quot.sound
  * statement:

```
    hop_fwd {Q : Cfg V} {a : Action V} (he : Q.holds a.eff) (hfree : a.pre.var = a.eff.var ∨ Q a.pre.var
    = none) : (((Q.clear a.eff.var).set a.pre).clear a.pre.var).set a.eff = Q
```
* *`Strips11.Reverse.tgStep_iff_revStep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgStep_iff_revStep {T : Task V} {P Q : Cfg V} {a : Action V} : TGStep T P a Q ↔ RevStep T Q a P
```
* `Strips11.Reverse.revRun_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    revRun_append {T : Task V} {P Q R : Cfg V} {π σ : List (Action V)} (h₁ : RevRun T P π Q) (h₂ :
    RevRun T Q σ R) : RevRun T P (π ++ σ) R
```
* `Strips11.Reverse.tgRun_snoc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgRun_snoc {T : Task V} : ∀ {P Pf : Cfg V} {π : List (Action V)}, TGRun T P π Pf → ∀ {a : Action V}
    {R : Cfg V}, TGStep T Pf a R → TGRun T P (π ++ [a]) R
```
* *`Strips11.Reverse.revRun_reverse`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    revRun_reverse {T : Task V} : ∀ {P Pf : Cfg V} {π : List (Action V)}, TGRun T P π Pf → RevRun T Pf
    π.reverse P
```
* *`Strips11.Reverse.tgRun_reverse`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgRun_reverse {T : Task V} : ∀ {P Pf : Cfg V} {π : List (Action V)}, RevRun T P π Pf → TGRun T Pf
    π.reverse P
```
* `Strips11.Reverse.mem_tokens`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_tokens {P : Cfg V} {v : V} : v ∈ tokens P ↔ P v ≠ none
```
* `Strips11.Reverse.tokens_set`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_set (P : Cfg V) (l : Lit V) : tokens (P.set l) = insert l.var (tokens P)
```
* `Strips11.Reverse.tokens_clear`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_clear (P : Cfg V) (v : V) : tokens (P.clear v) = (tokens P).erase v
```
* `Strips11.Reverse.tokens_move_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_move_card {P : Cfg V} {a : Action V} (hp : P.holds a.pre) (hfree : a.pre.var = a.eff.var ∨ P
    a.eff.var = none) : (tokens ((P.clear a.pre.var).set a.eff)).card = (tokens P).card
```
* `Strips11.Reverse.tokens_split_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_split_card {P : Cfg V} {a : Action V} (hfree : P a.eff.var = none) : (tokens (P.set
    a.eff)).card = (tokens P).card + 1
```
* `Strips11.Reverse.tokens_card_tgStep`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_card_tgStep {T : Task V} {P Q : Cfg V} {a : Action V} (h : TGStep T P a Q) : (tokens P).card
    ≤ (tokens Q).card
```
* `Strips11.Reverse.tokens_card_tgStep_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_card_tgStep_succ {T : Task V} {P Q : Cfg V} {a : Action V} (h : TGStep T P a Q) : (tokens
    Q).card ≤ (tokens P).card + 1
```
* `Strips11.Reverse.tokens_card_run_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_card_run_mono {T : Task V} : ∀ {P Q : Cfg V} {π : List (Action V)}, TGRun T P π Q → (tokens
    P).card ≤ (tokens Q).card
```
* `Strips11.Reverse.tokens_card_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_card_run_le {T : Task V} : ∀ {P Q : Cfg V} {π : List (Action V)}, TGRun T P π Q → (tokens
    Q).card ≤ (tokens P).card + π.length
```
* `Strips11.Reverse.tokens_card_revRun_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_card_revRun_le {T : Task V} {P Q : Cfg V} {π : List (Action V)} (h : RevRun T P π Q) :
    (tokens Q).card ≤ (tokens P).card
```
* `Strips11.Reverse.tokens_goalCfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_goalCfg (T : Task (Fin n)) : tokens (goalCfg T) = T.goal.image Lit.var
```
* `Strips11.Reverse.tokens_card_goalCfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_card_goalCfg {T : Task (Fin n)} (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') :
    (tokens (goalCfg T)).card = T.goal.card
```
* `Strips11.Reverse.goal_consistent_of_lit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_consistent_of_lit {T : Task (Fin n)} (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l =
    l') : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈
    T.goal → b = b'
```
* `Strips11.Reverse.eq_of_isGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eq_of_isGoal {T : Task (Fin n)} (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
    (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') {Pf : Cfg (Fin n)} (h : IsGoal T Pf) : Pf = goalCfg T
```
* *`Strips11.Reverse.exists_plan_le_iff_exists_peel_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_le_iff_exists_peel_le (T : Task (Fin n)) (m : ℕ) : (∃ π : List (Action (Fin n)),
    T.Solves π ∧ π.length ≤ m) ↔ ∃ (π : List (Action (Fin n))) (P₀ Pf : Cfg (Fin n)), P₀.agrees T.init ∧
    RevRun T Pf π P₀ ∧ IsGoal T Pf ∧ π.length ≤ m
```
* *`Strips11.Reverse.exists_plan_le_iff_exists_peel_from_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_le_iff_exists_peel_from_goal (T : Task (Fin n)) (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var
    = l'.var → l = l') (m : ℕ) : (∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ m) ↔ ∃ (π : List
    (Action (Fin n))) (P₀ : Cfg (Fin n)), P₀.agrees T.init ∧ RevRun T (goalCfg T) π P₀ ∧ (tokens
    P₀).card ≤ T.goal.card ∧ π.length ≤ m
```
* `Strips11.Reverse.exists_peel_of_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_peel_of_minLen {T : Task (Fin n)} (hT : T.Solvable) : ∃ (π : List (Action (Fin n))) (P₀ : Cfg
    (Fin n)), RevRun T (goalCfg T) π P₀ ∧ P₀.agrees T.init ∧ π.length = Witness.minLen T
```
* `Strips11.Reverse.polyPlans_of_peelBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_peelBound {C : ℕ} (h : PeelBound C) : Witness.PolyPlans
```
* *`Strips11.Reverse.inNP_of_peelBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_peelBound {C : ℕ} (h : PeelBound C) : Witness.InNP (fun n => {T : Task (Fin n) |
    T.Solvable})
```
* *`Strips11.Reverse.revStep_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    revStep_total {T : Task V} {P Q : Cfg V} {a : Action V} (h : RevStep T Q a P) (hfull : ∀ v : V, Q v
    ≠ none) : a.pre.var = a.eff.var ∨ P = Q.clear a.eff.var
```
* `Strips11.Reverse.tokens_reloc_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tokens_reloc_card {G : Cfg V} {a : Action V} (he : G.holds a.eff) (hfree : a.pre.var = a.eff.var ∨ G
    a.pre.var = none) : (tokens ((G.clear a.eff.var).set a.pre)).card = (tokens G).card
```
* `Strips11.Reverse.Peel.toRevRun`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    toRevRun {T : Task V} : {G M : Cfg V} → {π : List (Action V)} → Peel T G π M → RevRun T G π M | _,
    _, _, .nil _ => RevRun.nil _ | _, _, _, .del G _M R a π ha he hne hp hM r => RevRun.cons
    (RevStep.delete ha he hne hp hM) r.toRevRun | _, _, _, .reloc G _M R a π ha he hfree hM r =>
    RevRun.cons (RevStep.relocate ha he hfree hM) r.toRevRun /-- The number of deletions in a peel. -/
    def delCount {T : Task V} : {G M : Cfg V} → {π : List (Action V)} → Peel T G π M → ℕ | _, _, _, .nil
    _ => 0 | _, _, _, .del G _M R a π ha he hne hp hM r => r.delCount + 1 | _, _, _, .reloc G _M R a π
    ha he hfree hM r => r.delCount /-- The number of relocations in a peel. -/ def relocCount {T : Task
    V} : {G M : Cfg V} → {π : List (Action V)} → Peel T G π M → ℕ | _, _, _, .nil _ => 0 | _, _, _, .del
    G _M R a π ha he hne hp hM r => r.relocCount | _, _, _, .reloc G _M R a π ha he hfree hM r =>
    r.relocCount + 1 /-- Every step is a deletion or a relocation. -/ theorem length_eq {T : Task V} : ∀
    {G M : Cfg V} {π : List (Action V)} (ρ : Peel T G π M), π.length = ρ.delCount + ρ.relocCount | _, _,
    _, .nil _ => rfl | _, _, _, .del G _M R a π ha he hne hp hM r =>
```
* `Strips11.Reverse.Peel.length_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_eq {T : Task V} : ∀ {G M : Cfg V} {π : List (Action V)} (ρ : Peel T G π M), π.length =
    ρ.delCount + ρ.relocCount | _, _, _, .nil _ => rfl | _, _, _, .del G _M R a π ha he hne hp hM r =>
```
* *`Strips11.Reverse.Peel.card_add_delCount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_add_delCount {T : Task V} : ∀ {G M : Cfg V} {π : List (Action V)} (ρ : Peel T G π M), (tokens
    M).card + ρ.delCount = (tokens G).card | _, _, _, .nil _ =>
```
* *`Strips11.Reverse.peel_length_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    peel_length_eq {T : Task (Fin n)} {π : List (Action (Fin n))} {P₀ : Cfg (Fin n)} (ρ : Peel T
    (goalCfg T) π P₀) (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') : π.length =
    (T.goal.card - (tokens P₀).card) + ρ.relocCount
```
* `Strips11.Reverse.exists_plan_le_of_peel`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_le_of_peel {T : Task (Fin n)} {π : List (Action (Fin n))} {P₀ : Cfg (Fin n)} (ρ : Peel T
    (goalCfg T) π P₀) (hag : P₀.agrees T.init) (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l =
    l') (M : ℕ) (hM : ρ.relocCount ≤ M) : ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length ≤ n + M
```
* `Strips11.Reverse.lit_consistent_of_state`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lit_consistent_of_state {T : Task (Fin n)} {s : State (Fin n)} (hs : ∀ l ∈ T.goal, s.Sat l) : ∀ l ∈
    T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l'
```
* `Strips11.Reverse.plan_length_le_goal_card_of_no_reloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_length_le_goal_card_of_no_reloc {T : Task (Fin n)} {π : List (Action (Fin n))} {P₀ : Cfg (Fin
    n)} (ρ : Peel T (goalCfg T) π P₀) (hag : P₀.agrees T.init) (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var
    = l'.var → l = l') (h0 : ρ.relocCount = 0) : ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length ≤ n
```
* *`Strips11.Reverse.plan_bound_of_peelRelocBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_bound_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) : ∀ (n : ℕ) (T : Task (Fin n)),
    T.Solvable → ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length ≤ (C + 1) * n
```
* *`Strips11.Reverse.polyPlans_of_peelRelocBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) : Witness.PolyPlans
```
* *`Strips11.Reverse.inNP_of_peelRelocBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) : Witness.InNP (fun n => {T : Task (Fin n) |
    T.Solvable})
```
* `Strips11.Reverse.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append {T : Task V} {s : State V} : ∀ {π₁ π₂ : List (Action V)}, T.Valid s (π₁ ++ π₂) →
    T.Valid s π₁ ∧ T.Valid (run s π₁) π₂ | [], π₂, h => ⟨trivial, h⟩ | a :: t, π₂, h =>
```
* `Strips11.Reverse.run_append`
  * axioms: none
  * statement:

```
    run_append (s : State V) (π₁ π₂ : List (Action V)) : run s (π₁ ++ π₂) = run (run s π₁) π₂
```
* `Strips11.Reverse.Peel.append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    append {T : Task V} {G R' : Cfg V} {π₁ π₂ : List (Action V)} {M : Cfg V} (h₁ : Peel T G π₁ M) (h₂ :
    Peel T M π₂ R') : Nonempty (Peel T G (π₁ ++ π₂) R')
```
* `Strips11.Reverse.agrees_reloc`
  * axioms: propext
  * statement:

```
    agrees_reloc {R : Cfg V} {s : State V} {a : Action V} (hR : R.agrees (step s a)) (hp : s.Sat a.pre)
    (hfree : a.pre.var = a.eff.var ∨ R a.pre.var = none) : ((R.clear a.eff.var).set a.pre).agrees s
```
* `Strips11.Reverse.agrees_delete`
  * axioms: propext
  * statement:

```
    agrees_delete {R : Cfg V} {s : State V} {a : Action V} (hR : R.agrees (step s a)) : (R.clear
    a.eff.var).agrees s
```
* `Strips11.Reverse.exists_peel_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_peel_step {T : Task V} {s : State V} {R : Cfg V} {a : Action V} (ha : a ∈ T.acts) (hp : s.Sat
    a.pre) (hR : R.agrees (step s a)) : ∃ (π' : List (Action V)) (P : Cfg V), π'.length ≤ 1 ∧ Nonempty
    (Peel T R π' P) ∧ P.agrees s
```
* *`Strips11.Reverse.exists_peel_of_plan`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_peel_of_plan {T : Task V} : ∀ (π : List (Action V)) (s : State V) (G : Cfg V), T.Valid s π →
    G.agrees (run s π) → ∃ (π' : List (Action V)) (M : Cfg V), π'.length ≤ π.length ∧ Nonempty (Peel T G
    π' M) ∧ M.agrees s
```
* `Strips11.Reverse.polyPlans_of_peelRelocPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_peelRelocPoly (h : PeelRelocPoly) : Witness.PolyPlans
```
* `Strips11.Reverse.peelRelocPoly_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    peelRelocPoly_of_polyPlans (h : Witness.PolyPlans) : PeelRelocPoly
```
* *`Strips11.Reverse.polyPlans_iff_peelRelocPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_peelRelocPoly : Witness.PolyPlans ↔ PeelRelocPoly
```
* `Strips11.Reverse.peelRelocPoly_of_peelRelocBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    peelRelocPoly_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) : PeelRelocPoly
```
* *`Strips11.Reverse.inNP_of_peelRelocPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_peelRelocPoly (h : PeelRelocPoly) : Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable})
```


### `Strips11/Phi.lean` (39 theorems)

* `Strips11.Witness.mem_wrong`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_wrong {T : Task (Fin n)} {s : State (Fin n)} {l : Lit (Fin n)} : l ∈ T.goal.filter (fun l => ¬
    s.Sat l) ↔ l ∈ T.goal ∧ ¬ s.Sat l
```
* `Strips11.Witness.phi_eq_zero_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_eq_zero_iff (T : Task (Fin n)) (s : State (Fin n)) : phi T s = 0 ↔ ∀ l ∈ T.goal, s.Sat l
```
* `Strips11.Witness.phi_eq_zero_of_sat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_eq_zero_of_sat (T : Task (Fin n)) (s : State (Fin n)) (h : ∀ l ∈ T.goal, s.Sat l) : phi T s = 0
```
* `Strips11.Witness.sat_of_phi_eq_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sat_of_phi_eq_zero (T : Task (Fin n)) (s : State (Fin n)) (h : phi T s = 0) : ∀ l ∈ T.goal, s.Sat l
```
* `Strips11.Witness.phi_le_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_le_goal_card (T : Task (Fin n)) (s : State (Fin n)) : phi T s ≤ T.goal.card
```
* `Strips11.Witness.sat_step_of_ne`
  * axioms: propext
  * statement:

```
    sat_step_of_ne (s : State (Fin n)) (a : Action (Fin n)) {l : Lit (Fin n)} (h : l.var ≠ a.eff.var) :
    (step s a).Sat l ↔ s.Sat l
```
* `Strips11.Witness.card_filter_var_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_filter_var_le_one (T : Task (Fin n)) (hcons : Cons T) (v : Fin n) : (T.goal.filter (fun l =>
    l.var = v)).card ≤ 1
```
* `Strips11.Witness.phi_step_le_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_step_le_succ (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) (hcons : Cons T) : phi
    T (step s a) ≤ phi T s + 1
```
* `Strips11.Witness.phi_le_step_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_le_step_succ (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) (hcons : Cons T) : phi
    T s ≤ phi T (step s a) + 1
```
* `Strips11.Witness.decr_add_incr_add_same`
  * axioms: propext, Quot.sound
  * statement:

```
    decr_add_incr_add_same (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) : decr T s a +
    incr T s a + same T s a = 1
```
* `Strips11.Witness.phi_step_balance`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_step_balance (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) (hcons : Cons T) : phi
    T s + incr T s a = phi T (step s a) + decr T s a
```
* `Strips11.Witness.phiCounts_sum`
  * axioms: propext, Quot.sound
  * statement:

```
    phiCounts_sum (T : Task (Fin n)) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), (phiCounts T s
    π).1 + (phiCounts T s π).2.1 + (phiCounts T s π).2.2 = π.length
```
* `Strips11.Witness.phiCounts_balance`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phiCounts_balance (T : Task (Fin n)) (hcons : Cons T) : ∀ (s : State (Fin n)) (π : List (Action (Fin
    n))), phi T s + (phiCounts T s π).2.1 = phi T (run s π) + (phiCounts T s π).1
```
* *`Strips11.Witness.phi_identity`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_identity (T : Task (Fin n)) (hcons : Cons T) (s : State (Fin n)) (π : List (Action (Fin n)))
    (hgoal : ∀ l ∈ T.goal, (run s π).Sat l) : π.length = phi T s + 2 * (phiCounts T s π).2.1 +
    (phiCounts T s π).2.2
```
* `Strips11.Witness.fixes_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fixes_eq (T : Task (Fin n)) (hcons : Cons T) (s : State (Fin n)) (π : List (Action (Fin n))) (hgoal
    : ∀ l ∈ T.goal, (run s π).Sat l) : (phiCounts T s π).1 = phi T s + (phiCounts T s π).2.1
```
* `Strips11.Witness.phi_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_le_length (T : Task (Fin n)) (hcons : Cons T) (s : State (Fin n)) (π : List (Action (Fin n)))
    (hgoal : ∀ l ∈ T.goal, (run s π).Sat l) : phi T s ≤ π.length
```
* `Strips11.Witness.run_append`
  * axioms: propext
  * statement:

```
    run_append (s : State (Fin n)) : ∀ π σ : List (Action (Fin n)), run s (π ++ σ) = run (run s π) σ
```
* `Strips11.Witness.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append (T : Task (Fin n)) (π σ : List (Action (Fin n))) (s : State (Fin n)) : T.Valid s (π ++
    σ) ↔ T.Valid s π ∧ T.Valid (run s π) σ
```
* `Strips11.Witness.reach_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_init (T : Task (Fin n)) : Reach T T.init
```
* `Strips11.Witness.reach_after`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_after {T : Task (Fin n)} {s : State (Fin n)} (hs : Reach T s) {σ : List (Action (Fin n))} (hσ
    : T.Valid s σ) : Reach T (run s σ)
```
* *`Strips11.Witness.exists_solve_of_repair`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_solve_of_repair (T : Task (Fin n)) {M : ℕ} (hM : RepairBound T M) : ∀ (k : ℕ) (s : State (Fin
    n)), Reach T s → phi T s ≤ k → ∃ π : List (Action (Fin n)), T.Valid s π ∧ (∀ l ∈ T.goal, (run s
    π).Sat l) ∧ π.length ≤ phi T s * M
```
* *`Strips11.Witness.minLen_le_of_repair`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_repair (T : Task (Fin n)) {M : ℕ} (hM : RepairBound T M) : minLen T ≤ phi T T.init * M
```
* `Strips11.Witness.repairBound_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repairBound_mono {T : Task (Fin n)} {M M' : ℕ} (h : RepairBound T M) (hle : M ≤ M') : RepairBound T
    M'
```
* *`Strips11.Witness.minLen_le_repair_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_repair_card (T : Task (Fin n)) (hcons : Cons T) {M : ℕ} (hM : RepairBound T M) : minLen T
    ≤ n * M
```
* *`Strips11.Witness.phi_le_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_le_minLen (T : Task (Fin n)) (hcons : Cons T) (hT : T.Solvable) : phi T T.init ≤ minLen T
```
* `Strips11.Witness.cons_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cons_of_solvable {T : Task (Fin n)} (hT : T.Solvable) : Cons T
```
* *`Strips11.Witness.polyPlans_of_repairBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_repairBound (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n
    ∧ RepairBound T M) : PolyPlans
```
* *`Strips11.Witness.inNP_of_repairBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_repairBound (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧
    RepairBound T M) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.PhiExample.T2_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_cons : Cons T2
```
* `Strips11.PhiExample.T2_phi`
  * axioms: propext, Quot.sound
  * statement:

```
    T2_phi : phi T2 T2.init = 2
```
* `Strips11.PhiExample.T2_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_solves : T2.Solves [a0, a1]
```
* `Strips11.PhiExample.T2_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_minLen : minLen T2 = 2
```
* `Strips11.PhiExample.T3_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T3_cons : Cons T3
```
* `Strips11.PhiExample.T3_phi`
  * axioms: propext, Quot.sound
  * statement:

```
    T3_phi : phi T3 T3.init = 1
```
* `Strips11.PhiExample.T3_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T3_solves : T3.Solves [b0, b1]
```
* `Strips11.PhiExample.T3_not_init`
  * axioms: propext, Quot.sound
  * statement:

```
    T3_not_init : ¬ T3.init.Sat (⟨0, true⟩ : Lit (Fin 3))
```
* `Strips11.PhiExample.T3_no_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T3_no_one : ∀ a ∈ T3.acts, ¬ (T3.Valid T3.init [a] ∧ (run T3.init [a]).Sat (⟨0, true⟩ : Lit (Fin
    3)))
```
* `Strips11.PhiExample.T3_length_ge_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T3_length_ge_two : ∀ π : List (Action (Fin 3)), T3.Solves π → 2 ≤ π.length
```
* *`Strips11.PhiExample.T3_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T3_minLen : minLen T3 = 2
```


### `Strips11/Pn6.lean` (18 theorems)

* `Strips11.Pn6.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 6)) : encv s < 64
```
* `Strips11.Pn6.rhoT_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoT_init : rhoT (enc TT.init) = 30
```
* `Strips11.Pn6.rhoT_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoT_goal : ∀ s : State (Fin 6), (∀ l ∈ TT.goal, s.Sat l) → rhoT (enc s) = 0
```
* `Strips11.Pn6.rhoT_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoT_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre → rhoT (enc s) ≤ (if
    isRelocB a then 1 else 0) + rhoT (enc (step s a))
```
* *`Strips11.Pn6.TT_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TT_reloc_lower : ∀ π : List (Action (Fin 6)), TT.Solves π → 30 ≤ relocCount π
```
* `Strips11.Pn6.planT_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planT_solves : TT.Solves planT
```
* `Strips11.Pn6.planT_len`
  * axioms: propext
  * statement:

```
    planT_len : relocCount planT = 30
```
* *`Strips11.Pn6.TT_reloc_exact`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TT_reloc_exact : (∀ π : List (Action (Fin 6)), TT.Solves π → 30 ≤ relocCount π) ∧ ∃ π : List (Action
    (Fin 6)), TT.Solves π ∧ relocCount π = 30
```
* *`Strips11.Pn6.TT_ratio`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TT_ratio : ∀ π : List (Action (Fin 6)), TT.Solves π → 5 * 6 ^ 2 ≤ 6 * relocCount π
```
* `Strips11.Pn6.TT_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TT_goal_card : TT.goal.card = 6
```
* *`Strips11.Pn6.rhoH_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoH_init : rhoH (enc TH.init) = 29
```
* `Strips11.Pn6.rhoH_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoH_goal : ∀ s : State (Fin 6), (∀ l ∈ TH.goal, s.Sat l) → rhoH (enc s) = 0
```
* `Strips11.Pn6.rhoH_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoH_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre → rhoH (enc s) ≤ (if
    isRelocB a then 1 else 0) + rhoH (enc (step s a))
```
* *`Strips11.Pn6.TH_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TH_reloc_lower : ∀ π : List (Action (Fin 6)), TH.Solves π → 29 ≤ relocCount π
```
* `Strips11.Pn6.planH_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planH_solves : TH.Solves planH
```
* `Strips11.Pn6.planH_len`
  * axioms: propext
  * statement:

```
    planH_len : relocCount planH = 29
```
* `Strips11.Pn6.TH_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TH_goal_card : TH.goal.card = 5
```
* *`Strips11.Pn6.TH_ratio`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    TH_ratio : ∀ π : List (Action (Fin 6)), TH.Solves π → 79 * 6 ^ 2 ≤ 100 * relocCount π
```


### `Strips11/Pn7.lean` (13 theorems)

* `Strips11.Pn7.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 7)) : encv s < 128
```
* `Strips11.Pn7.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc P7.init) = 35
```
* `Strips11.Pn7.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 7), (∀ l ∈ P7.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Pn7.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ (if
    isRelocB a then 1 else 0) + rho (enc (step s a))
```
* `Strips11.Pn7.P7_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    P7_reloc_lower : ∀ π : List (Action (Fin 7)), P7.Solves π → 35 ≤ relocCount π
```
* `Strips11.Pn7.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : P7.Solves plan
```
* `Strips11.Pn7.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 35
```
* `Strips11.Pn7.P7_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    P7_solvable : P7.Solvable
```
* `Strips11.Pn7.P7_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    P7_minLen_le : minLen P7 ≤ 35
```
* `Strips11.Pn7.P7_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    P7_minLen_ge : 35 ≤ minLen P7
```
* *`Strips11.Pn7.P7_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    P7_minLen : minLen P7 = 35
```
* `Strips11.Pn7.P7_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    P7_goal_card : P7.goal.card = 7
```
* `Strips11.Pn7.P7_sharper_than_add57`
  * axioms: none
  * statement:

```
    P7_sharper_than_add57 : 28 < 35
```


### `Strips11/Pump.lean` (27 theorems)

* `Strips11.M11Pump.stepTok_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepTok_eq {L : LConf V} {a : Action V} {sp : Bool} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b,
    t)) : stepTok L a sp = if sp then LConf.fresh L else t
```
* `Strips11.M11Pump.nxt_eff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_eff {L : LConf V} {a : Action V} {sp : Bool} {b : Bool} {t : ℕ} (hb : L a.pre.var = some (b, t))
    : LConf.nxt L a sp a.eff.var = some (a.eff.val, stepTok L a sp)
```
* `Strips11.M11Pump.pairs_nxt_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxt_subset {L : LConf V} {a : Action V} {sp : Bool} {b : Bool} {t : ℕ} (hb : L a.pre.var =
    some (b, t)) : LConf.pairs (LConf.nxt L a sp) ⊆ insert (stepPair L a sp) (LConf.pairs L)
```
* `Strips11.M11Pump.pairs_nxt_subset'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_nxt_subset' (L : LConf V) (a : Action V) (sp : Bool) : LConf.pairs (LConf.nxt L a sp) ⊆ insert
    (stepPair L a sp) (LConf.pairs L)
```
* `Strips11.M11Pump.pairs_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairs_subset_pairsAll (L : LConf V) (rest : Script V) : LConf.pairs L ⊆ pairsAll L rest
```
* `Strips11.M11Pump.stepPairsAux_subset_pairsAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepPairsAux_subset_pairsAll (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    stepPairsAux L s ⊆ pairsAll L s
```
* `Strips11.M11Pump.pairsAll_subset_pairs_union`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_subset_pairs_union (L : LConf V) (s : Script V) : pairsAll L s ⊆ LConf.pairs L ∪
    stepPairsAux L s
```
* `Strips11.M11Pump.card_stepPairsAux_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_stepPairsAux_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) : (stepPairsAux L
    ((a, sp) :: rest)).card = (stepPairsAux (LConf.nxt L a sp) rest).card + (if stepPair L a sp ∈
    stepPairsAux (LConf.nxt L a sp) rest then 0 else 1)
```
* *`Strips11.M11Pump.repCount_add_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repCount_add_card (L : LConf V) (s : Script V) : repCount L s + (stepPairsAux L s).card = s.length
```
* `Strips11.M11Pump.card_pairsAll_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_pairsAll_le (L : LConf V) (s : Script V) : (pairsAll L s).card ≤ Fintype.card V + (stepPairsAux
    L s).card
```
* *`Strips11.M11Pump.excess_le_repCount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_le_repCount (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) : s.length -
    (pairsAll L s).card ≤ repCount L s
```
* *`Strips11.M11Pump.repCount_le_excess_add_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repCount_le_excess_add_card (L : LConf V) (s : Script V) : repCount L s ≤ s.length - (pairsAll L
    s).card + Fintype.card V
```
* *`Strips11.M11Pump.polyExc_of_repeatBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyExc_of_repeatBound (C : ℕ) (h : RepeatBound C) : PolyExc C
```
* *`Strips11.M11Pump.repeatBound_of_polyExc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repeatBound_of_polyExc (C : ℕ) (h : PolyExc C) : RepeatBound (C + 1)
```
* *`Strips11.M11Pump.exists_polyExc_iff_exists_repeatBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_polyExc_iff_exists_repeatBound : (∃ C, PolyExc C) ↔ (∃ C, RepeatBound C)
```
* `Strips11.M11Pump.polyPlans_of_repeatBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_repeatBound (C : ℕ) (h : RepeatBound C) : Witness.PolyPlans
```
* `Strips11.M11Pump.stepOk_congr`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    stepOk_congr {T : Task V} {L L' : LConf V} {a : Action V} {sp : Bool} (h : L.val = L'.val) : StepOk
    T L a sp ↔ StepOk T L' a sp
```
* `Strips11.M11Pump.nxt_val_congr_of_stepOk`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nxt_val_congr_of_stepOk {T : Task V} {L L' : LConf V} {a : Action V} {sp : Bool} (h : L.val =
    L'.val) (hok : StepOk T L a sp) (hok' : StepOk T L' a sp) : (LConf.nxt L a sp).val = (LConf.nxt L' a
    sp).val
```
* *`Strips11.M11Pump.runOk_relabel`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_relabel {T : Task V} {L L' : LConf V} (s : Script V) (h : L.val = L'.val) : RunOk T L s →
    RunOk T L' s
```
* `Strips11.M11Pump.lfinal_val_congr`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lfinal_val_congr {T : Task V} (s : Script V) {L L' : LConf V} (h : L.val = L'.val) (hok : RunOk T L
    s) (hok' : RunOk T L' s) : (lfinal L s).val = (lfinal L' s).val
```
* `Strips11.M11Pump.lfinal_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lfinal_append (L : LConf V) (s₁ s₂ : Script V) : lfinal L (s₁ ++ s₂) = lfinal (lfinal L s₁) s₂
```
* `Strips11.M11Pump.runOk_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_append {T : Task V} (L : LConf V) (s₁ s₂ : Script V) (h : RunOk T L (s₁ ++ s₂)) : RunOk T L s₁
    ∧ RunOk T (lfinal L s₁) s₂
```
* `Strips11.M11Pump.runOk_append'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_append' {T : Task V} (L : LConf V) (s₁ s₂ : Script V) (h1 : RunOk T L s₁) (h2 : RunOk T
    (lfinal L s₁) s₂) : RunOk T L (s₁ ++ s₂)
```
* *`Strips11.M11Pump.pump_splice`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pump_splice {T : Task V} (L : LConf V) (s₁ r s₂ : Script V) (hr : r ≠ []) (h : RunOk T L (s₁ ++ r ++
    s₂)) (hval : (lfinal L s₁).val = (lfinal L (s₁ ++ r)).val) : ∃ s' : Script V, RunOk T L s' ∧
    s'.length < (s₁ ++ r ++ s₂).length ∧ (lfinal L s').val = (lfinal L (s₁ ++ r ++ s₂)).val
```
* *`Strips11.M11Pump.pairsAll_eq_union`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    pairsAll_eq_union {T : Task V} {L : LConf V} {s : Script V} (h : RunOk T L s) : pairsAll L s =
    LConf.pairs L ∪ stepPairsAux L s
```
* *`Strips11.M11Pump.excess_eq_repCount_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_eq_repCount_sub {T : Task V} {L : LConf V} {s : Script V} (h : RunOk T L s) : s.length -
    (pairsAll L s).card = repCount L s - ((LConf.pairs L) \ stepPairsAux L s).card
```
* *`Strips11.M11Pump.exists_noRepeat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_noRepeat (T : Task V) (L : LConf V) : ∀ (m : ℕ) (s : Script V), s.length ≤ m → RunOk T L s →
    ∃ s' : Script V, RunOk T L s' ∧ s'.length ≤ s.length ∧ (lfinal L s').val = (lfinal L s).val ∧
    NoRepeat L s'
```


### `Strips11/QuadFamily.lean` (37 theorems)

* `Strips11.Quad.pv_val`
  * axioms: none
  * statement:

```
    pv_val (i : Fin n) : (pv i).val = i.val - 1
```
* `Strips11.Quad.bterm_zero`
  * axioms: none
  * statement:

```
    bterm_zero (s : State (Fin n)) (h : 0 < n) : bterm s ⟨0, h⟩ = 0
```
* `Strips11.Quad.bterm_le`
  * axioms: none
  * statement:

```
    bterm_le (s : State (Fin n)) (i : Fin n) : bterm s i ≤ (i : ℕ)
```
* `Strips11.Quad.bterm_congr`
  * axioms: none
  * statement:

```
    bterm_congr {s s' : State (Fin n)} {i : Fin n} (hi : s i = s' i) (hp : s (pv i) = s' (pv i)) : bterm
    s i = bterm s' i
```
* `Strips11.Quad.sum_one_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_one_split (j : Fin n) (f : Fin n → ℕ) : f j + (∑ i ∈ univ.erase j, f i) = ∑ i : Fin n, f i
```
* `Strips11.Quad.sum_two_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_two_split (j k : Fin n) (hjk : k ≠ j) (f : Fin n → ℕ) : (∑ i ∈ (univ.erase j).erase k, f i) + f
    k + f j = ∑ i : Fin n, f i
```
* `Strips11.Quad.phi_set_zero_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_set_zero_le (s : State (Fin n)) (b : Bool) (h : 0 < n) : phi (s.set (⟨⟨0, h⟩, b⟩ : Lit (Fin n)))
    ≤ phi s + 1
```
* `Strips11.Quad.phi_copy_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_copy_le (s : State (Fin n)) (j : Fin n) (hj : 0 < (j : ℕ)) : phi (s.set (⟨j, s (pv j)⟩ : Lit
    (Fin n))) ≤ phi s + 1
```
* `Strips11.Quad.altVal_zero`
  * axioms: none
  * statement:

```
    altVal_zero : altVal 0 = true
```
* `Strips11.Quad.altVal_succ`
  * axioms: none
  * statement:

```
    altVal_succ (k : ℕ) : altVal (k + 1) = !altVal k
```
* `Strips11.Quad.altVal_ne`
  * axioms: propext
  * statement:

```
    altVal_ne (k : ℕ) : altVal (k + 1) ≠ altVal k
```
* `Strips11.Quad.step_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_le (h : 0 < n) (s : State (Fin n)) (a : Action (Fin n)) (ha : a ∈ copyActs n ∪ zeroActs n h)
    (hs : s.Sat a.pre) : phi (step s a) ≤ phi s + 1
```
* `Strips11.Quad.phi_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_run_le (h : 0 < n) (T : Task (Fin n)) (hsub : ∀ a ∈ T.acts, a ∈ copyActs n ∪ zeroActs n h) (s :
    State (Fin n)) (π : List (Action (Fin n))) (hv : T.Valid s π) : phi (run s π) ≤ phi s + π.length
```
* `Strips11.Quad.phi_const`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_const (b : Bool) : phi (fun _ => b : State (Fin n)) = 0
```
* `Strips11.Quad.two_mul_sum_fin`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_mul_sum_fin (m : ℕ) : 2 * (∑ k : Fin m, (k.val + 1)) = m * (m + 1)
```
* `Strips11.Quad.phi_goal_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    phi_goal_ge {s : State (Fin n)} (hn : 2 ≤ n) (hs : ∀ l ∈ quadGoal n, s.Sat l) : (n - 2) * (n - 1) ≤
    2 * phi s
```
* `Strips11.Quad.quad_plan_length_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_plan_length_ge (hn : 2 ≤ n) (h : 0 < n) {π : List (Action (Fin n))} (hπ : (quadT n h).Solves π)
    : (n - 2) * (n - 1) ≤ 2 * π.length
```
* `Strips11.Quad.quad_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_minLen_ge (hn : 2 ≤ n) (h : 0 < n) (hs : (quadT n h).Solvable) : (n - 2) * (n - 1) ≤ 2 *
    Witness.minLen (quadT n h)
```
* *`Strips11.Quad.quadT_four_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quadT_four_solvable : (quadT 4 (by omega)).Solvable
```
* *`Strips11.Quad.quad_no_linear_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_no_linear_bound (C : ℕ) : ∃ n : ℕ, 2 ≤ n ∧ ∀ (h : 0 < n) (π : List (Action (Fin n))), (quadT n
    h).Solves π → C * n < π.length
```
* `Strips11.Quad.copyTo_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    copyTo_mem (h : 0 < n) (b : Bool) (i : Fin n) : copyTo b i ∈ (quadT n h).acts
```
* `Strips11.Quad.flipTo_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    flipTo_mem (h : 0 < n) (b₀ b : Bool) : flipTo h b₀ b ∈ (quadT n h).acts
```
* `Strips11.Quad.run_append'`
  * axioms: none
  * statement:

```
    run_append' (s : State (Fin n)) (l₁ l₂ : List (Action (Fin n))) : run s (l₁ ++ l₂) = run (run s l₁)
    l₂
```
* `Strips11.Quad.valid_append'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append' (T : Task (Fin n)) (s : State (Fin n)) (l₁ l₂ : List (Action (Fin n))) : T.Valid s (l₁
    ++ l₂) ↔ T.Valid s l₁ ∧ T.Valid (run s l₁) l₂
```
* `Strips11.Quad.copies_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    copies_spec (h : 0 < n) (b : Bool) (s : State (Fin n)) (hs : s ⟨0, h⟩ = b) : ∀ (j : ℕ) (hj : j < n),
    (quadT n h).Valid s (copies b j hj) ∧ (∀ i : Fin n, i.val ≤ j → run s (copies b j hj) i = b) ∧ (∀ i
    : Fin n, j < i.val → run s (copies b j hj) i = s i)
```
* `Strips11.Quad.wave_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    wave_spec (h : 0 < n) (b₀ b : Bool) (k : ℕ) (hk : k < n) (s : State (Fin n)) (hs : s ⟨0, h⟩ = b₀) :
    (quadT n h).Valid s (wave h b₀ b k hk) ∧ (∀ i : Fin n, i.val ≤ k → run s (wave h b₀ b k hk) i = b) ∧
    (∀ i : Fin n, k < i.val → run s (wave h b₀ b k hk) i = s i)
```
* `Strips11.Quad.planDown_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planDown_spec (h : 0 < n) : ∀ (k : ℕ) (hk : k + 1 ≤ n - 1) (s : State (Fin n)), s ⟨0, h⟩ = altVal (k
    + 1) → (quadT n h).Valid s (planDown h k hk) ∧ (∀ i : Fin n, i.val ≤ k → run s (planDown h k hk) i =
    altVal i.val) ∧ (∀ i : Fin n, k < i.val → run s (planDown h k hk) i = s i)
```
* *`Strips11.Quad.quadPlan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quadPlan_solves (hn : 2 ≤ n) (h : 0 < n) : (quadT n h).Solves (quadPlan hn h)
```
* *`Strips11.Quad.quad_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_solvable (hn : 2 ≤ n) (h : 0 < n) : (quadT n h).Solvable
```
* *`Strips11.Quad.copies_length`
  * axioms: propext, Quot.sound
  * statement:

```
    copies_length (b : Bool) : ∀ (j : ℕ) (hj : j < n), (copies b j hj).length = j
```
* `Strips11.Quad.wave_length`
  * axioms: propext, Quot.sound
  * statement:

```
    wave_length (h : 0 < n) (b₀ b : Bool) (k : ℕ) (hk : k < n) : (wave h b₀ b k hk).length = k + 1
```
* `Strips11.Quad.planDown_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planDown_length (h : 0 < n) : ∀ (k : ℕ) (hk : k + 1 ≤ n - 1), 2 * (planDown h k hk).length = (k + 1)
    * (k + 2)
```
* `Strips11.Quad.quadPlan_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quadPlan_length (hn : 2 ≤ n) (h : 0 < n) : 2 * (quadPlan hn h).length = n * (n + 1)
```
* *`Strips11.Quad.quad_minLen_upper`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_minLen_upper (hn : 2 ≤ n) (h : 0 < n) : 2 * Witness.minLen (quadT n h) ≤ n * (n + 1)
```
* *`Strips11.Quad.quad_minLen_theta`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_minLen_theta (hn : 2 ≤ n) (h : 0 < n) : (n - 2) * (n - 1) / 2 ≤ Witness.minLen (quadT n h) ∧
    Witness.minLen (quadT n h) ≤ n * (n + 1) / 2
```
* *`Strips11.Quad.quad_minLen_lower_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_minLen_lower_bound (hn : 2 ≤ n) (h : 0 < n) : (n - 2) * (n - 1) ≤ 2 * Witness.minLen (quadT n
    h)
```
* `Strips11.Quad.quad_minLen_lower_bound'`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quad_minLen_lower_bound' (hn : 2 ≤ n) (h : 0 < n) : (n - 2) * (n - 1) / 2 ≤ Witness.minLen (quadT n
    h)
```


### `Strips11/QuadWrites2.lean` (20 theorems)

* `Strips11.M5Quad.rhoW_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoW_init : rhoW (enc T.init) = 19
```
* `Strips11.M5Quad.rhoW_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoW_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rhoW (enc s) = 0
```
* `Strips11.M5Quad.rhoW_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoW_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rhoW (enc s) ≤ (if
    a.eff.var = 4 then 1 else 0) + rhoW (enc (step s a))
```
* `Strips11.M5Quad.writesOf_cons`
  * axioms: propext, Quot.sound
  * statement:

```
    writesOf_cons (a : Action (Fin 8)) (t : List (Action (Fin 8))) : Rounds.writesOf 4 (a :: t) = (if
    a.eff.var = 4 then 1 else 0) + Rounds.writesOf 4 t
```
* *`Strips11.M5Quad.writes_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rhoW (enc s) ≤ Rounds.writesOf 4 π | s, [], hv, hg =>
```
* *`Strips11.M5Quad.T_writes_four_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_writes_four_ge {π : List (Action (Fin 8))} (hπ : T.Solves π) : 19 ≤ Rounds.writesOf 4 π
```
* `Strips11.M5Quad.plan_writes_four`
  * axioms: propext
  * statement:

```
    plan_writes_four : Rounds.writesOf 4 Record52.plan = 19
```
* *`Strips11.M5Quad.not_quadWrites_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_quadWrites_two : ¬ Rounds.QuadWrites 2
```
* `Strips11.M5Quad.T_forced_nineteen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_forced_nineteen {π : List (Action (Fin 8))} (hπ : T.Solves π) : ∃ v : Fin 8, 19 ≤ Rounds.writesOf
    v π
```
* `Strips11.M5Quad.plan_writes_le_nineteen`
  * axioms: propext
  * statement:

```
    plan_writes_le_nineteen : ∀ v : Fin 8, Rounds.writesOf v Record52.plan ≤ 19
```
* *`Strips11.M5Quad.T_minmax_writes`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minmax_writes : (∀ π : List (Action (Fin 8)), T.Solves π → ∃ v : Fin 8, 19 ≤ Rounds.writesOf v π)
    ∧ (∃ π : List (Action (Fin 8)), T.Solves π ∧ ∀ v : Fin 8, Rounds.writesOf v π ≤ 19)
```
* `Strips11.M5Quad.not_quadWrites_of_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_quadWrites_of_le (C : ℕ) (h : C ≤ 2) : ¬ Rounds.QuadWrites C
```
* *`Strips11.M5Quad.quadWrites_const_ge_three`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    quadWrites_const_ge_three (C : ℕ) (h : Rounds.QuadWrites C) : 3 ≤ C
```
* `Strips11.M5Quad.planTot_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    planTot_solves : Ttot.Solves planTot
```
* `Strips11.M5Quad.Ttot_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    Ttot_goal_card : Ttot.goal.card = 8
```
* `Strips11.M5Quad.Ttot_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    Ttot_solvable : Ttot.Solvable
```
* `Strips11.M5Quad.writes_lower_tot_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_lower_tot_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), Ttot.Valid s π → (∀ l ∈
    Ttot.goal, (run s π).Sat l) → rhoW (enc s) ≤ Rounds.writesOf 4 π | s, [], hv, hg =>
```
* `Strips11.M5Quad.rhoW_tot_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rhoW_tot_init : rhoW (enc Ttot.init) = 19
```
* `Strips11.M5Quad.Ttot_writes_four_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    Ttot_writes_four_ge {π : List (Action (Fin 8))} (hπ : Ttot.Solves π) : 19 ≤ Rounds.writesOf 4 π
```
* *`Strips11.M5Quad.totalGoal_refutes_quadWrites_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    totalGoal_refutes_quadWrites_two : ∃ (n : ℕ) (T : Task (Fin n)), T.Solvable ∧ T.goal.card = n ∧ ∀ π
    : List (Action (Fin n)), T.Solves π → ∃ v : Fin n, 2 * n < Rounds.writesOf v π
```


### `Strips11/Record52.lean` (14 theorems)

* `Strips11.Record52.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.Record52.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 52
```
* `Strips11.Record52.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.Record52.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.Record52.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.Record52.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.Record52.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 52
```
* `Strips11.Record52.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Record52.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 52
```
* `Strips11.Record52.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 52 ≤ minLen T
```
* *`Strips11.Record52.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 52
```
* `Strips11.Record52.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 7
```
* *`Strips11.Record52.exists_minLen_52`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_minLen_52 : ∃ (T : Task (Fin 8)), T.Solvable ∧ T.goal.card = 7 ∧ minLen T = 52
```
* *`Strips11.Record52.holeBound_const_ge_52`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_const_ge_52 (C : ℕ) (h : HoleBound C) : 52 ≤ C * 8 * 8
```


### `Strips11/Refute.lean` (23 theorems)

* `Strips11.Refute.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 5), (∀ l ∈ goal, s.Sat l) → rho s = 0
```
* `Strips11.Refute.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ s : State (Fin 5), ∀ a ∈ acts, s.Sat a.pre → rho s ≤ rho (step s a) + 1
```
* `Strips11.Refute.rho_init`
  * axioms: propext
  * statement:

```
    rho_init : rho init = 12
```
* `Strips11.Refute.rho_le_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_le_run : ∀ (s : State (Fin 5)) (π : List (Action (Fin 5))), T.Valid s π → rho s ≤ rho (run s π)
    + π.length
```
* `Strips11.Refute.plan12_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan12_valid : T.Valid init plan12
```
* `Strips11.Refute.plan12_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan12_goal : ∀ l ∈ goal, (run init plan12).Sat l
```
* `Strips11.Refute.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.Refute.minLen_le_twelve`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_twelve : minLen T ≤ 12
```
* `Strips11.Refute.minLen_ge_twelve`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_ge_twelve : 12 ≤ minLen T
```
* *`Strips11.Refute.minLen_T`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_T : minLen T = 12
```
* `Strips11.Refute.minLen_restrict_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_restrict_zero : minLen (restrictTask T ⟨0, true⟩) ≤ 5
```
* `Strips11.Refute.minLen_restrict_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_restrict_one : minLen (restrictTask T ⟨1, true⟩) ≤ 3
```
* `Strips11.Refute.minLen_restrict_three`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_restrict_three : minLen (restrictTask T ⟨3, true⟩) ≤ 3
```
* `Strips11.Refute.goal_mem_cases`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_mem_cases : ∀ l ∈ goal, l = ⟨0, true⟩ ∨ l = ⟨1, true⟩ ∨ l = ⟨3, true⟩
```
* `Strips11.Refute.goal_nonempty`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_nonempty : goal.Nonempty
```
* *`Strips11.Refute.no_cheap_literal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_cheap_literal (C : ℕ) (hC : C * 5 < 7) : ¬ ∃ l ∈ goal, minLen T ≤ minLen (restrictTask T l) + C *
    5
```
* *`Strips11.Refute.not_GR_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GR_one : ¬ GR 1
```
* `Strips11.Refute.not_GR_zero`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GR_zero : ¬ GR 0
```
* *`Strips11.Refute.not_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRne (C : ℕ) (hC : C * 5 < 7) : ¬ Increment.GRne C
```
* *`Strips11.Refute.not_GRU`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_GRU (C : ℕ) (hC : C * 5 < 7) : ¬ Increment.GRU C
```
* `Strips11.Refute.not_linear_bound_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_linear_bound_two : ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ 2 * n
```
* `Strips11.Refute.sum_deletions_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_deletions_lt : minLen (restrictTask T ⟨0, true⟩) + minLen (restrictTask T ⟨1, true⟩) + minLen
    (restrictTask T ⟨3, true⟩) < minLen T
```
* `Strips11.Refute.deletion_increments`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    deletion_increments : 7 ≤ minLen T - minLen (restrictTask T ⟨0, true⟩) ∧ 9 ≤ minLen T - minLen
    (restrictTask T ⟨1, true⟩) ∧ 9 ≤ minLen T - minLen (restrictTask T ⟨3, true⟩)
```


### `Strips11/RefuteGoal.lean` (11 theorems)

* `Strips11.RefuteGoal.encv_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_le (s : State (Fin 8)) : encv s ≤ 255
```
* `Strips11.RefuteGoal.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.RefuteGoal.goal6_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal6_card : T6.goal.card = 6
```
* `Strips11.RefuteGoal.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T6.init) = 51
```
* `Strips11.RefuteGoal.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T6.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.RefuteGoal.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ Hole8.actL → s.Sat a.pre → rho (enc s) ≤
    (if isRelocB a then 1 else 0) + rho (enc (step s a))
```
* *`Strips11.RefuteGoal.T6_reloc_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_reloc_lower : ∀ π : List (Action (Fin 8)), T6.Solves π → 51 ≤ relocCount π
```
* `Strips11.RefuteGoal.T6_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T6_solvable : T6.Solvable
```
* *`Strips11.RefuteGoal.not_reloc_le_n_mul_goalCard`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_reloc_le_n_mul_goalCard : ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ π : List (Action (Fin
    n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card
```
* `Strips11.RefuteGoal.not_relocGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocGoalBound : ¬ RelocGoalBound
```
* `Strips11.RefuteGoal.not_len_le_n_mul_goalCard`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_len_le_n_mul_goalCard : ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ π : List (Action (Fin
    n)), T.Solves π ∧ π.length ≤ n * T.goal.card
```


### `Strips11/RefuteHole.lean` (7 theorems)

* *`Strips11.Witness.not_relocHoleSq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocHoleSq : ¬ RelocHoleSq
```
* *`Strips11.Witness.not_totalGoalBound_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_totalGoalBound_sq : ¬ TotalGoalBound (fun m => m * m)
```
* `Strips11.Witness.holeBound_const_ge_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_const_ge_two : ∀ C : ℕ, HoleBound C → 2 ≤ C
```
* *`Strips11.Witness.polyPlans_of_holeBoundExists`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_holeBoundExists (h : HoleBoundExists) : PolyPlans
```
* *`Strips11.Witness.inNP_of_holeBoundExists`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_holeBoundExists (h : HoleBoundExists) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Witness.holeBoundExists_suffices`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBoundExists_suffices : HoleBoundExists → PolyPlans
```
* `Strips11.Witness.partialGoalBound_of_holeBoundExists`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    partialGoalBound_of_holeBoundExists (h : HoleBoundExists) : ∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound
    p
```


### `Strips11/RegUnique.lean` (10 theorems)

* `Strips11.M15.lfinal_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lfinal_append (L : LConf V) (p q : Script V) : lfinal L (p ++ q) = lfinal (lfinal L p) q
```
* `Strips11.M15.runOk_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_append (T : Task V) (L : LConf V) (p q : Script V) : RunOk T L (p ++ q) ↔ RunOk T L p ∧ RunOk
    T (lfinal L p) q
```
* `Strips11.M15.runOk_singleton`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    runOk_singleton (T : Task V) (L : LConf V) (a : Action V) (sp : Bool) : RunOk T L [(a, sp)] ↔ StepOk
    T L a sp
```
* `Strips11.M15.nSplit_nil`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nSplit_nil : nSplit ([] : Script V) = 0
```
* `Strips11.M15.nSplit_cons_true`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nSplit_cons_true (a : Action V) (rest : Script V) : nSplit ((a, true) :: rest) = 1 + nSplit rest
```
* `Strips11.M15.nSplit_cons_false`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    nSplit_cons_false (a : Action V) (rest : Script V) : nSplit ((a, false) :: rest) = nSplit rest
```
* *`Strips11.M15.run_unique`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    run_unique (T : Task V) : ∀ (s s' : Script V) (L L' : LConf V), s.map Prod.fst = s'.map Prod.fst →
    RunOk T L s → RunOk T L' s' → lfinal L s = lfinal L' s' → s = s' ∧ L = L'
```
* *`Strips11.M15.no_decomposition_space`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_decomposition_space (T : Task V) (s s' : Script V) (L L' : LConf V) (hmap : s.map Prod.fst =
    s'.map Prod.fst) (hok : RunOk T L s) (hok' : RunOk T L' s') (hend : lfinal L s = lfinal L' s') :
    nSplit s = nSplit s' ∧ s.length = s'.length ∧ (pairsAll L s).card = (pairsAll L' s').card
```
* `Strips11.M15.excess_determined`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excess_determined (T : Task V) (s s' : Script V) (L L' : LConf V) (hmap : s.map Prod.fst = s'.map
    Prod.fst) (hok : RunOk T L s) (hok' : RunOk T L' s') (hend : lfinal L s = lfinal L' s') : s.length -
    (pairsAll L s).card = s'.length - (pairsAll L' s').card
```
* `Strips11.M15.two_runs_same_start`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_runs_same_start : ∃ (L : LConf (Fin 2)) (a : Action (Fin 2)), LConf.nxt L a false ≠ LConf.nxt L
    a true ∧ RunOk (⟨fun _ => false, ∅, {a}⟩ : Task (Fin 2)) L [(a, false)] ∧ RunOk (⟨fun _ => false, ∅,
    {a}⟩ : Task (Fin 2)) L [(a, true)]
```


### `Strips11/Relax.lean` (14 theorems)

* *`Strips11.M4Relax.solves_of_tgRun_holds`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_tgRun_holds {T : Task V} {P Pf : Cfg V} {π : List (Action V)} (hstart : P.agrees T.init)
    (hrun : TGRun T P π Pf) (hgoal : ∀ l ∈ T.goal, Pf.holds l) : T.Solves π
```
* `Strips11.M4Relax.polyExcSup_of_polyExc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyExcSup_of_polyExc (C : ℕ) (h : M4Laps.PolyExc C) : PolyExcSup C
```
* *`Strips11.M4Relax.polyPlans_of_polyExcSup`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyExcSup (C : ℕ) (h : PolyExcSup C) : Witness.PolyPlans
```
* `Strips11.M4Relax.polyPlans_of_excessPolySup`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_excessPolySup (h : ExcessPolySup) : Witness.PolyPlans
```
* `Strips11.M4Relax.excessPoly_of_polyExc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excessPoly_of_polyExc (C : ℕ) (h : M4Laps.PolyExc C) : ExcessPoly
```
* *`Strips11.M4Relax.excessPoly_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excessPoly_of_polyPlans (h : Witness.PolyPlans) : ExcessPoly
```
* *`Strips11.M4Relax.polyPlans_iff_excessPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_excessPoly : Witness.PolyPlans ↔ ExcessPoly
```
* `Strips11.M4Relax.excessPolySup_of_excessPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    excessPolySup_of_excessPoly (h : ExcessPoly) : ExcessPolySup
```
* *`Strips11.M4Relax.polyPlans_iff_excessPolySup`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_excessPolySup : Witness.PolyPlans ↔ ExcessPolySup
```
* *`Strips11.M4Relax.inNP_of_polyExcSup`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_polyExcSup (C : ℕ) (h : PolyExcSup C) : Witness.InNP (fun n => {T : Task (Fin n) |
    T.Solvable})
```
* *`Strips11.M4Relax.isGoal_of_holds_of_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isGoal_of_holds_of_total {T : Task V} (htot : ∀ v : V, ∃ b : Bool, (⟨v, b⟩ : Lit V) ∈ T.goal) {Pf :
    Cfg V} (h : ∀ l ∈ T.goal, Pf.holds l) : IsGoal T Pf
```
* *`Strips11.M4Relax.polyExc_of_polyExcSup_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyExc_of_polyExcSup_total (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), (∀ v : Fin n, ∃ b : Bool,
    (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) → T.Solvable → ∃ (s : Script (Fin n)) (L : LConf (Fin n)), RunOk T
    L s ∧ L.val.agrees T.init ∧ (∀ l ∈ T.goal, (lfinal L s).val.holds l) ∧ s.length ≤ (pairsAll L
    s).card + C * n) : ∀ (n : ℕ) (T : Task (Fin n)), (∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈
    T.goal) → T.Solvable → ∃ (s : Script (Fin n)) (L : LConf (Fin n)), RunOk T L s ∧ L.val.agrees T.init
    ∧ IsGoal T (lfinal L s).val ∧ s.length ≤ (pairsAll L s).card + C * n
```
* *`Strips11.M4Relax.polyExc_iff_polyExcSup_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyExc_iff_polyExcSup_total (C : ℕ) : PolyExcTot C ↔ PolyExcSupTot C
```
* `Strips11.M4Relax.length_le_pairsAll_of_no_repeat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_pairsAll_of_no_repeat (T : Task V) (L : LConf V) (s : Script V) (hok : RunOk T L s) (h :
    (M13.acc L (LConf.pairs L) 0 s).2.2 = 0) : s.length ≤ (pairsAll L s).card
```


### `Strips11/Reloc.lean` (37 theorems)

* `Strips11.valid_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_cons (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) (t : List (Action (Fin n))) :
    T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t
```
* `Strips11.run_append`
  * axioms: propext
  * statement:

```
    run_append (s : State (Fin n)) (π₁ π₂ : List (Action (Fin n))) : run s (π₁ ++ π₂) = run (run s π₁)
    π₂
```
* `Strips11.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append (T : Task (Fin n)) (s : State (Fin n)) (π₁ π₂ : List (Action (Fin n))) : T.Valid s (π₁
    ++ π₂) ↔ T.Valid s π₁ ∧ T.Valid (run s π₁) π₂
```
* `Strips11.valid_append_singleton`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append_singleton (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) (a :
    Action (Fin n)) : T.Valid s (π ++ [a]) ↔ T.Valid s π ∧ a ∈ T.acts ∧ (run s π).Sat a.pre
```
* `Strips11.run_append_singleton`
  * axioms: propext
  * statement:

```
    run_append_singleton (s : State (Fin n)) (π : List (Action (Fin n))) (a : Action (Fin n)) : run s (π
    ++ [a]) = step (run s π) a
```
* `Strips11.solves_of_append_singleton`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_append_singleton {T : Task (Fin n)} {π : List (Action (Fin n))} {a : Action (Fin n)}
    (hvalid : T.Valid T.init (π ++ [a])) (hgoal : ∀ l ∈ T.goal, (run T.init (π ++ [a])).Sat l) :
    T.Solves (π ++ [a])
```
* `Strips11.step_eq_self_of_sat`
  * axioms: propext, Quot.sound
  * statement:

```
    step_eq_self_of_sat {s : State (Fin n)} {a : Action (Fin n)} (h : s.Sat a.eff) : step s a = s
```
* `Strips11.valid_erase_noop`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_erase_noop {T : Task (Fin n)} {s : State (Fin n)} {π₁ π₂ : List (Action (Fin n))} {a : Action
    (Fin n)} (hv : T.Valid s (π₁ ++ a :: π₂)) (h : (run s π₁).Sat a.eff) : T.Valid s (π₁ ++ π₂)
```
* `Strips11.run_erase_noop`
  * axioms: propext, Quot.sound
  * statement:

```
    run_erase_noop {s : State (Fin n)} {π₁ π₂ : List (Action (Fin n))} {a : Action (Fin n)} (h : (run s
    π₁).Sat a.eff) : run s (π₁ ++ π₂) = run s (π₁ ++ a :: π₂)
```
* `Strips11.noOpFree_iff`
  * axioms: none
  * statement:

```
    noOpFree_iff {s : State (Fin n)} {π : List (Action (Fin n))} : NoOpFree s π ↔ ∀ (π₁ π₂ : List
    (Action (Fin n))) (a : Action (Fin n)), π = π₁ ++ a :: π₂ → ¬ (run s π₁).Sat a.eff
```
* `Strips11.isRelocB_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isRelocB_eq (a : Action (Fin n)) : (isRelocB a = true) ↔ a.pre.var ≠ a.eff.var
```
* `Strips11.relocCount_append`
  * axioms: propext
  * statement:

```
    relocCount_append (π₁ π₂ : List (Action (Fin n))) : relocCount (π₁ ++ π₂) = relocCount π₁ +
    relocCount π₂
```
* `Strips11.relocCount_le_length`
  * axioms: propext
  * statement:

```
    relocCount_le_length (π : List (Action (Fin n))) : relocCount π ≤ π.length
```
* `Strips11.relocCount_cons_le`
  * axioms: propext, Quot.sound
  * statement:

```
    relocCount_cons_le (a : Action (Fin n)) (t : List (Action (Fin n))) : relocCount (a :: t) ≤
    relocCount t + 1
```
* `Strips11.relocCount_erase_two`
  * axioms: propext, Quot.sound
  * statement:

```
    relocCount_erase_two (π₁ σ π₂ : List (Action (Fin n))) (a b : Action (Fin n)) : relocCount (π₁ ++ σ
    ++ π₂) ≤ relocCount (π₁ ++ a :: σ ++ b :: π₂)
```
* `Strips11.exists_min_noOpFree`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_min_noOpFree (T : Task (Fin n)) (R : ℕ) (h : ∃ π : List (Action (Fin n)), T.Solves π ∧
    relocCount π ≤ R) : ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ R ∧ (∀ π' : List
    (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length) ∧ NoOpFree T.init π
```
* `Strips11.agreeOff_symm`
  * axioms: none
  * statement:

```
    agreeOff_symm {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) : AgreeOff v t s
```
* `Strips11.agreeOff_step`
  * axioms: propext
  * statement:

```
    agreeOff_step {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) {a : Action (Fin n)} (_ha :
    a.eff.var ≠ v) : AgreeOff v (step s a) (step t a)
```
* `Strips11.agreeOff_self_step`
  * axioms: propext
  * statement:

```
    agreeOff_self_step (v : Fin n) (s : State (Fin n)) {a : Action (Fin n)} (ha : a.eff.var = v) :
    AgreeOff v s (step s a)
```
* `Strips11.run_agreeOff`
  * axioms: propext
  * statement:

```
    run_agreeOff {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) {π : List (Action (Fin n))} (hW
    : ∀ a ∈ π, a.eff.var ≠ v) : AgreeOff v (run s π) (run t π)
```
* `Strips11.run_apply_of_no_write`
  * axioms: propext
  * statement:

```
    run_apply_of_no_write {v : Fin n} {s : State (Fin n)} {π : List (Action (Fin n))} (hW : ∀ a ∈ π,
    a.eff.var ≠ v) : (run s π) v = s v
```
* `Strips11.valid_congr`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_congr {T : Task (Fin n)} {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) {π : List
    (Action (Fin n))} (hR : ∀ a ∈ π, a.pre.var ≠ v) (hW : ∀ a ∈ π, a.eff.var ≠ v) : (T.Valid s π ↔
    T.Valid t π)
```
* `Strips11.valid_of_state_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_state_eq {T : Task (Fin n)} {s t : State (Fin n)} (h : s = t) {π : List (Action (Fin n))} :
    (T.Valid s π ↔ T.Valid t π)
```
* `Strips11.run_append_assoc`
  * axioms: propext
  * statement:

```
    run_append_assoc (s : State (Fin n)) (π₁ σ π₂ : List (Action (Fin n))) : run s ((π₁ ++ σ) ++ π₂) =
    run (run (run s π₁) σ) π₂
```
* `Strips11.prefix_run`
  * axioms: propext
  * statement:

```
    prefix_run (s : State (Fin n)) (π₁ σ : List (Action (Fin n))) (a : Action (Fin n)) : run s (π₁ ++ a
    :: σ) = run (step (run s π₁) a) σ
```
* `Strips11.Bool.eq_of_ne_of_ne`
  * axioms: propext
  * statement:

```
    eq_of_ne_of_ne {c x y : Bool} (hx : x ≠ c) (hy : y ≠ c) : x = y
```
* *`Strips11.no_irrelevant_block`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_irrelevant_block {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π) (hR :
    relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤
    π'.length) (hnoop : NoOpFree T.init π) {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)} {v :
    Fin n} (hdec : π = π₁ ++ a :: σ ++ b :: π₂) (haW : a.eff.var = v) (hbW : b.eff.var = v) (hσW : ∀ c ∈
    σ, c.eff.var ≠ v) (hσR : ∀ c ∈ σ, c.pre.var ≠ v) : False
```
* `Strips11.writesB_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writesB_eq {v : Fin n} {a : Action (Fin n)} : (writesB v a = true) ↔ a.eff.var = v
```
* `Strips11.vRelB_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    vRelB_eq {v : Fin n} {a : Action (Fin n)} : (vRelB v a = true) ↔ (a.eff.var = v ∨ a.pre.var = v)
```
* `Strips11.relocReadB_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocReadB_eq {v : Fin n} {a : Action (Fin n)} : (relocReadB v a = true) ↔ (a.pre.var = v ∧
    a.eff.var ≠ v)
```
* `Strips11.filter_eq_append_cons`
  * axioms: propext
  * statement:

```
    filter_eq_append_cons {π : List (Action (Fin n))} {p : Action (Fin n) → Bool} {L₁ : List (Action
    (Fin n))} {b : Action (Fin n)} {L₂ : List (Action (Fin n))} (h : π.filter p = L₁ ++ b :: L₂) : ∃ π₁
    π₂, π = π₁ ++ b :: π₂ ∧ π₁.filter p = L₁ ∧ π₂.filter p = L₂
```
* `Strips11.no_pair_of_filter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_pair_of_filter {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π) (hR :
    relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤
    π'.length) (hnoop : NoOpFree T.init π) {v : Fin n} {L₁ : List (Action (Fin n))} {a b : Action (Fin
    n)} {L₂ : List (Action (Fin n))} (hf : π.filter (vRelB v) = L₁ ++ a :: b :: L₂) (ha : writesB v a =
    true) (hb : writesB v b = true) : False
```
* `Strips11.filter_writes_vRelB`
  * axioms: propext, Quot.sound
  * statement:

```
    filter_writes_vRelB {v : Fin n} (l : List (Action (Fin n))) : ((l.filter (vRelB v)).filter (writesB
    v)).length = (l.filter (writesB v)).length
```
* `Strips11.filter_notWrites_vRelB`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    filter_notWrites_vRelB {v : Fin n} (l : List (Action (Fin n))) : ((l.filter (vRelB v)).filter (fun a
    => !(writesB v a))).length = (l.filter (relocReadB v)).length
```
* *`Strips11.filter_writes_le`
  * axioms: propext, Quot.sound
  * statement:

```
    filter_writes_le {v : Fin n} : ∀ (V : List (Action (Fin n))), (∀ (L₁ : List (Action (Fin n))) (a b :
    Action (Fin n)) (L₂ : List (Action (Fin n))), V = L₁ ++ a :: b :: L₂ → ¬ (writesB v a = true ∧
    writesB v b = true)) → (V.filter (writesB v)).length ≤ (V.filter (fun a => !(writesB v a))).length +
    1 | [], _ =>
```
* `Strips11.writes_le_reloc_read`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writes_le_reloc_read {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π) (hR
    : relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length
    ≤ π'.length) (hnoop : NoOpFree T.init π) (v : Fin n) : (π.filter (writesB v)).length ≤ (π.filter
    (relocReadB v)).length + 1
```
* *`Strips11.exists_vRel_between`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_vRel_between {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π) (hR :
    relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤
    π'.length) (hnoop : NoOpFree T.init π) {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)} {v :
    Fin n} (hdec : π = π₁ ++ a :: σ ++ b :: π₂) (ha : a.eff.var = v) (hb : b.eff.var = v) : ∃ c ∈ σ,
    vRelB v c = true
```


### `Strips11/RelocCollapse.lean` (23 theorems)

* `Strips11.M1Reloc.step_eq_self_of_pre_eq_eff`
  * axioms: propext, Quot.sound
  * statement:

```
    step_eq_self_of_pre_eq_eff {s : State (Fin n)} {a : Action (Fin n)} (h : a.pre = a.eff) (hs : s.Sat
    a.pre) : step s a = s
```
* `Strips11.M1Reloc.valid_mem_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_mem_acts (T : Task (Fin n)) : ∀ (l : List (Action (Fin n))) (s : State (Fin n)), T.Valid s l →
    ∀ a ∈ l, a ∈ T.acts
```
* *`Strips11.M1Reloc.filter_valid_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    filter_valid_run (T : Task (Fin n)) : ∀ (l : List (Action (Fin n))) (s : State (Fin n)), T.Valid s l
    → (∀ a ∈ l, isRelocB a = false → a.pre = a.eff) → T.Valid s (l.filter isRelocB) ∧ run s (l.filter
    isRelocB) = run s l
```
* `Strips11.M1Reloc.solves_filter`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_filter (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π) (htriv : ∀ a ∈ π,
    isRelocB a = false → a.pre = a.eff) : T.Solves (π.filter isRelocB)
```
* *`Strips11.M1Reloc.minLen_le_relocCount`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_relocCount (T : Task (Fin n)) (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff)
    {π : List (Action (Fin n))} (hπ : T.Solves π) : minLen T ≤ relocCount π
```
* *`Strips11.M1Reloc.minLen_le_of_hasReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_hasReloc (T : Task (Fin n)) (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff)
    {R : ℕ} (h : HasReloc T R) : minLen T ≤ R
```
* *`Strips11.M1Reloc.hasReloc_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_iff (T : Task (Fin n)) (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff) {R : ℕ} :
    HasReloc T R ↔ T.Solvable ∧ minLen T ≤ R
```
* `Strips11.M1Reloc.not_hasReloc_of_lt_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_hasReloc_of_lt_minLen (T : Task (Fin n)) (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre =
    a.eff) {R : ℕ} (h : R < minLen T) : ¬ HasReloc T R
```
* `Strips11.M1Reloc.twoGoal8b_triv`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    twoGoal8b_triv : ∀ a ∈ TwoGoal8b.T.acts, isRelocB a = false → a.pre = a.eff
```
* `Strips11.M1Reloc.twoGoal8b_minReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    twoGoal8b_minReloc {π : List (Action (Fin 8))} (hπ : TwoGoal8b.T.Solves π) : 36 ≤ relocCount π
```
* *`Strips11.M1Reloc.not_relocGoalSharp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocGoalSharp : ¬ M8.RelocGoalSharp
```
* `Strips11.M1Reloc.not_relocGoal_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocGoal_add (c : ℕ) (hc : c ≤ 2) : ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n
    * (T.goal.card + c)))
```
* `Strips11.M1Reloc.not_minLen_le_n_mul_goal_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_minLen_le_n_mul_goal_add (c : ℕ) (hc : c ≤ 2) : ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    minLen T ≤ n * (T.goal.card + c))
```
* `Strips11.M1Reloc.twoGoal8b_datum`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    twoGoal8b_datum : Fintype.card (Fin 8) = 8 ∧ TwoGoal8b.T.goal.card = 2 ∧ (∀ π : List (Action (Fin
    8)), TwoGoal8b.T.Solves π → 36 ≤ relocCount π) ∧ 8 * (TwoGoal8b.T.goal.card + 2) < 36
```
* `Strips11.M1Reloc.shortPlan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    shortPlan_solves : (restrictTask TwoGoal8b.T ⟨5, false⟩).Solves shortPlan
```
* `Strips11.M1Reloc.shortPlan_reloc`
  * axioms: propext
  * statement:

```
    shortPlan_reloc : relocCount shortPlan ≤ 5
```
* `Strips11.M1Reloc.hasReloc_restrict_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_restrict_one : HasReloc (restrictTask TwoGoal8b.T ⟨3, true⟩) 0
```
* `Strips11.M1Reloc.hasReloc_restrict_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_restrict_two : HasReloc (restrictTask TwoGoal8b.T ⟨5, false⟩) 5
```
* `Strips11.M1Reloc.twoGoal8b_not_hasReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    twoGoal8b_not_hasReloc {R : ℕ} (hR : R < 36) : ¬ HasReloc TwoGoal8b.T R
```
* *`Strips11.M1Reloc.not_relocGR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_relocGR (C : ℕ) (hC : C ≤ 3) : ¬ RelocCore.RelocGR C
```
* `Strips11.M1Reloc.relocGR_frontier`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGR_frontier : ∀ C : ℕ, C ≤ 3 → ¬ RelocCore.RelocGR C
```
* `Strips11.M1Reloc.path6_triv`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    path6_triv : ∀ a ∈ Path6.T.acts, isRelocB a = false → a.pre = a.eff
```
* `Strips11.M1Reloc.path6_hasReloc_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    path6_hasReloc_iff {R : ℕ} : HasReloc Path6.T R ↔ Path6.T.Solvable ∧ minLen Path6.T ≤ R
```


### `Strips11/RelocCore.lean` (36 theorems)

* `Strips11.RelocCore.hasReloc_mono`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_mono {T : Task (Fin n)} {R R' : ℕ} (h : R ≤ R') (hh : HasReloc T R) : HasReloc T R'
```
* `Strips11.RelocCore.hasReloc_restrict`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_restrict {T : Task (Fin n)} {l : Lit (Fin n)} {R : ℕ} (h : HasReloc T R) : HasReloc
    (restrictTask T l) R
```
* `Strips11.RelocCore.relocCount_singleton_le`
  * axioms: propext
  * statement:

```
    relocCount_singleton_le (a : Action (Fin n)) : relocCount [a] ≤ 1
```
* `Strips11.RelocCore.eq_of_mem_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    eq_of_mem_goal {T : Task (Fin n)} (hcons : Cons T) {l l' : Lit (Fin n)} (h : l ∈ T.goal) (h' : l' ∈
    T.goal) (hvar : l.var = l'.var) : l = l'
```
* *`Strips11.RelocCore.hasReloc_succ_of_usable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_succ_of_usable (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal) (hprod : ∃ a ∈ T.acts,
    a.eff = l ∧ a.pre ∈ T.goal ∧ a.pre.var ≠ l.var) : ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc
    T (R + 1)
```
* *`Strips11.RelocCore.hasReloc_le_of_relocGR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_le_of_relocGR (C : ℕ) (hGR : RelocGR C) : ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k →
    T.Solvable → HasReloc T (C * n * k)
```
* *`Strips11.RelocCore.polyReloc_of_relocGR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_relocGR (C : ℕ) (hGR : RelocGR C) : PolyReloc
```
* *`Strips11.RelocCore.inNP_of_relocGR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_relocGR (C : ℕ) (hGR : RelocGR C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.RelocCore.relocGR_of_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGR_of_GRne {C : ℕ} (hGR : Increment.GRne C) : RelocGR (C + 1)
```
* *`Strips11.RelocCore.inNP_of_GRne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_GRne {C : ℕ} (hGR : Increment.GRne C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.RelocCore.relocStep_of_totalGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocStep_of_totalGoal (T : Task (Fin n)) (t : State (Fin n)) (hT : T.goal = Sens.fullGoal t) (hsol
    : T.Solvable) (hne : T.goal.Nonempty) : ∃ l ∈ T.goal, ∀ R : ℕ, HasReloc (restrictTask T l) R →
    HasReloc T (R + 1)
```
* `Strips11.RelocCore.isPoly_sq_add_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isPoly_sq_add_one : Witness.IsPoly (fun m => m * m + 1)
```
* `Strips11.RelocCore.polyReloc_of_relocQuadConj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_relocQuadConj (h : RelocQuadConj) : PolyReloc
```
* `Strips11.RelocCore.relocQuadConj_of_relocConj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocQuadConj_of_relocConj (h : RelocConj) : RelocQuadConj
```
* *`Strips11.RelocCore.inNP_of_relocConj`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_relocConj (h : RelocConj) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.RelocCore.hasReloc_of_goalCard_le_pred`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_of_goalCard_le_pred (h : RelocOneHole) {T : Task (Fin n)} (hT : T.Solvable) (hcard :
    T.goal.card ≤ n - 1) : HasReloc T (n * n)
```
* *`Strips11.RelocCore.relocQuadConj_of_oneHole`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocQuadConj_of_oneHole (h : RelocOneHole) : RelocQuadConj
```
* *`Strips11.RelocCore.polyReloc_of_oneHole`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_oneHole (h : RelocOneHole) : PolyReloc
```
* `Strips11.RelocCore.inNP_of_oneHole`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_oneHole (h : RelocOneHole) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.RelocCore.relocPartialConj_iff_oneHole`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocPartialConj_iff_oneHole : RelocPartialConj ↔ RelocOneHole
```
* *`Strips11.RelocCore.holeBound_two_of_oneHole`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_two_of_oneHole (h : RelocOneHole) : HoleBound 2
```
* `Strips11.RelocCore.relocOneHole_of_sharp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocOneHole_of_sharp (h : RelocOneHoleSharp) : RelocOneHole
```
* `Strips11.RelocCore.inNP_of_oneHoleSharp`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_oneHoleSharp (h : RelocOneHoleSharp) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.RelocCore.agreeOff_flipAt`
  * axioms: propext
  * statement:

```
    agreeOff_flipAt (v : Fin n) (s : State (Fin n)) : AgreeOff v (flipAt v s) s
```
* `Strips11.RelocCore.agreeOff_step_all`
  * axioms: propext
  * statement:

```
    agreeOff_step_all {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) (a : Action (Fin n)) :
    AgreeOff v (step s a) (step t a)
```
* `Strips11.RelocCore.agreeOff_run_all`
  * axioms: propext
  * statement:

```
    agreeOff_run_all {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) (π : List (Action (Fin n)))
    : AgreeOff v (run s π) (run t π)
```
* `Strips11.RelocCore.valid_congr_all`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_congr_all {T : Task (Fin n)} {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) {π : List
    (Action (Fin n))} (hR : ∀ a ∈ π, a.pre.var ≠ v) : (T.Valid s π ↔ T.Valid t π)
```
* *`Strips11.RelocCore.hasReloc_flipAt_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_flipAt_init (T : Task (Fin n)) (v : Fin n) (hread : ∀ a ∈ T.acts, a.pre.var ≠ v) (hgoal : ∀
    b, (⟨v, b⟩ : Lit (Fin n)) ∉ T.goal) : ∀ R : ℕ, HasReloc T R → HasReloc { T with init
```
* `Strips11.RelocCore.hasReloc_succ_of_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_succ_of_flip (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal) (hprod : ∃ a ∈ T.acts,
    a.eff = l ∧ a.pre = Lit.twin l) : ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1)
```
* `Strips11.RelocCore.hasReloc_succ_of_stable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_succ_of_stable (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal) (hprod : ∃ a ∈ T.acts,
    a.eff = l ∧ a.pre.var ≠ l.var ∧ T.init.Sat a.pre ∧ ∀ a' ∈ T.acts, a'.eff.var ≠ a.pre.var) : ∀ R : ℕ,
    HasReloc (restrictTask T l) R → HasReloc T (R + 1)
```
* `Strips11.RelocCore.cons_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cons_of_solvable {T : Task (Fin n)} (h : T.Solvable) : Cons T
```
* *`Strips11.RelocCore.hasReloc_succ_of_untrapped`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasReloc_succ_of_untrapped {T : Task (Fin n)} (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal)
    (h : ¬ Trapped T l) : ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1)
```
* *`Strips11.RelocCore.relocGR_of_trapped_partial`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGR_of_trapped_partial (C : ℕ) (hC : 1 ≤ C) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    T.goal.Nonempty → T.goal.card < n → (∀ l ∈ T.goal, Trapped T l) → ∃ l ∈ T.goal, ∀ R : ℕ, HasReloc
    (restrictTask T l) R → HasReloc T (R + C * n)) : RelocGR C
```
* *`Strips11.RelocCore.relocGR_one_of_no_allTrapped`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGR_one_of_no_allTrapped (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    T.goal.card < n → ¬ (∀ l ∈ T.goal, Trapped T l)) : RelocGR 1
```
* `Strips11.RelocCore.polyReloc_of_no_allTrapped`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_no_allTrapped (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    T.goal.card < n → ¬ (∀ l ∈ T.goal, Trapped T l)) : PolyReloc
```
* `Strips11.RelocCore.inNP_of_no_allTrapped`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_no_allTrapped (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty → T.goal.card
    < n → ¬ (∀ l ∈ T.goal, Trapped T l)) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```


### `Strips11/RelocCycle.lean` (20 theorems)

* `Strips11.RelocCycle.relEdge_litEdge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relEdge_litEdge {T : Task (Fin n)} {l l' : Lit (Fin n)} (h : RelEdge T l l') : LitEdge T l l'
```
* `Strips11.RelocCycle.relEdge_var_ne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relEdge_var_ne {T : Task (Fin n)} {l l' : Lit (Fin n)} (h : RelEdge T l l') : l.var ≠ l'.var
```
* `Strips11.RelocCycle.mem_reach`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_reach {T : Task (Fin n)} {l l' : Lit (Fin n)} : l' ∈ reach T l ↔ Relation.ReflTransGen (RelEdge
    T) l l'
```
* `Strips11.RelocCycle.reach_self`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_self (T : Task (Fin n)) (l : Lit (Fin n)) : l ∈ reach T l
```
* `Strips11.RelocCycle.relEdge_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relEdge_lt {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk
    a.eff < rk a.pre) {l l' : Lit (Fin n)} (he : RelEdge T l l') : rk l' < rk l
```
* `Strips11.RelocCycle.rank_anti`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rank_anti {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk
    a.eff < rk a.pre) {l l' : Lit (Fin n)} (hp : Relation.ReflTransGen (RelEdge T) l l') : rk l' ≤ rk l
```
* *`Strips11.RelocCycle.hasRelCycle_of_rank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    hasRelCycle_of_rank {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : ∀ a ∈ T.acts, a.pre.var ≠
    a.eff.var → rk a.eff < rk a.pre) : ¬ HasRelCycle T
```
* `Strips11.RelocCycle.reach_subset_of_edge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_subset_of_edge {T : Task (Fin n)} {l l' : Lit (Fin n)} (he : RelEdge T l l') : reach T l' ⊆
    reach T l
```
* `Strips11.RelocCycle.not_reach_of_no_cycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_reach_of_no_cycle {T : Task (Fin n)} (h : ¬ HasRelCycle T) {l l' : Lit (Fin n)} (he : RelEdge T
    l l') : l ∉ reach T l'
```
* `Strips11.RelocCycle.reach_ssubset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reach_ssubset {T : Task (Fin n)} (h : ¬ HasRelCycle T) {l l' : Lit (Fin n)} (he : RelEdge T l l') :
    reach T l' ⊂ reach T l
```
* *`Strips11.RelocCycle.rankOf_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rankOf_lt {T : Task (Fin n)} (h : ¬ HasRelCycle T) {l l' : Lit (Fin n)} (he : RelEdge T l l') :
    rankOf T l' < rankOf T l
```
* `Strips11.RelocCycle.card_lit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_lit (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n
```
* `Strips11.RelocCycle.rankOf_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rankOf_le (T : Task (Fin n)) (l : Lit (Fin n)) : rankOf T l ≤ 2 * n
```
* `Strips11.RelocCycle.rankOf_lt_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rankOf_lt_bound (T : Task (Fin n)) (l : Lit (Fin n)) : rankOf T l < 2 * n + 1
```
* *`Strips11.RelocCycle.exists_rank_of_no_relCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_rank_of_no_relCycle (T : Task (Fin n)) (h : ¬ HasRelCycle T) : ∃ rk : Lit (Fin n) → ℕ, (∀ a ∈
    T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) ∧ ∀ l, rk l < 2 * n + 1
```
* *`Strips11.RelocCycle.exists_rank_iff_no_relCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_rank_iff_no_relCycle (T : Task (Fin n)) : (∃ rk : Lit (Fin n) → ℕ, (∀ a ∈ T.acts, a.pre.var ≠
    a.eff.var → rk a.eff < rk a.pre) ∧ ∀ l, rk l < 2 * n + 1) ↔ ¬ HasRelCycle T
```
* *`Strips11.RelocCycle.exists_plan_length_le_of_no_relCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_length_le_of_no_relCycle (T : Task (Fin n)) (h : ¬ HasRelCycle T) (hT : T.Solvable) : ∃
    π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 4 * n ^ 2 + 2 * n
```
* *`Strips11.RelocCycle.relCycle_of_long`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relCycle_of_long (T : Task (Fin n)) (hT : T.Solvable) (hlong : ∀ π : List (Action (Fin n)), T.Solves
    π → 4 * n ^ 2 + 2 * n < π.length) : HasRelCycle T
```
* `Strips11.RelocCycle.no_relCycle_of_isRank`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_relCycle_of_isRank {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : IsRank T rk) : ¬ HasRelCycle T
```
* `Strips11.RelocCycle.no_relCycle_of_selfFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_relCycle_of_selfFlip {T : Task (Fin n)} (h : ∀ a ∈ T.acts, a.pre.var = a.eff.var) : ¬ HasRelCycle
    T
```


### `Strips11/RelocNP.lean` (8 theorems)

* `Strips11.Witness.isPoly_id`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isPoly_id : IsPoly (fun m => m)
```
* `Strips11.Witness.IsPoly.add_id`
  * axioms: propext, Quot.sound
  * statement:

```
    add_id {p : ℕ → ℕ} (hp : IsPoly p) : IsPoly (fun m => p m + m)
```
* `Strips11.Witness.valid_imp_mem_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_imp_mem_acts {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} (h : T.Valid s
    π) : ∀ a ∈ π, a ∈ T.acts
```
* `Strips11.Witness.polyPlans_of_polyReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyReloc (h : PolyReloc) : PolyPlans
```
* `Strips11.Witness.polyReloc_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_polyPlans (h : PolyPlans) : PolyReloc
```
* *`Strips11.Witness.polyPlans_iff_polyReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_polyReloc : PolyPlans ↔ PolyReloc
```
* `Strips11.Witness.inNP_of_polyReloc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_polyReloc (h : PolyReloc) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.Witness.minLen_le_card_of_selfFlip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_card_of_selfFlip (T : Task (Fin n)) (hself : ∀ a ∈ T.acts, a.pre.var = a.eff.var) (hsol :
    T.Solvable) : minLen T ≤ n
```


### `Strips11/RelocPot.lean` (2 theorems)

* *`Strips11.RelocPot.reloc_lower_bound_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reloc_lower_bound_aux {T : Task (Fin n)} {ρ : State (Fin n) → ℕ} (hgoal : ∀ s : State (Fin n), (∀ l
    ∈ T.goal, s.Sat l) → ρ s = 0) (hstep : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts →
    s.Sat a.pre → ρ s ≤ (if isRelocB a then 1 else 0) + ρ (step s a)) : ∀ (s : State (Fin n)) (π : List
    (Action (Fin n))), T.Valid s π → (∀ l ∈ T.goal, (run s π).Sat l) → ρ s ≤ relocCount π | s, [], hv,
    hg =>
```
* `Strips11.RelocPot.reloc_lower_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reloc_lower_bound {T : Task (Fin n)} {ρ : State (Fin n) → ℕ} (hgoal : ∀ s : State (Fin n), (∀ l ∈
    T.goal, s.Sat l) → ρ s = 0) (hstep : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → s.Sat
    a.pre → ρ s ≤ (if isRelocB a then 1 else 0) + ρ (step s a)) {π : List (Action (Fin n))} (hS :
    T.Solves π) : ρ T.init ≤ relocCount π
```


### `Strips11/RelocSum.lean` (4 theorems)

* *`Strips11.sum_countP_writesB`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_countP_writesB (l : List (Action (Fin n))) : (∑ v : Fin n, l.countP (writesB v)) = l.length
```
* *`Strips11.sum_countP_relocReadB`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_countP_relocReadB (l : List (Action (Fin n))) : (∑ v : Fin n, l.countP (relocReadB v)) =
    relocCount l
```
* *`Strips11.length_le_relocCount_add`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_relocCount_add (T : Task (Fin n)) {R : ℕ} {π : List (Action (Fin n))} (hsol : T.Solves π)
    (hR : relocCount π ≤ R) (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R →
    π.length ≤ π'.length) (hnoop : NoOpFree T.init π) : π.length ≤ relocCount π + n
```
* `Strips11.exists_solve_length_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_solve_length_le (T : Task (Fin n)) (R : ℕ) (h : ∃ π : List (Action (Fin n)), T.Solves π ∧
    relocCount π ≤ R) : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ R + n
```


### `Strips11/RepairGood.lean` (7 theorems)

* `Strips11.Witness.good_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    good_init {T : Task (Fin n)} (h : T.Solvable) : Good T T.init
```
* `Strips11.Witness.good_after`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    good_after {T : Task (Fin n)} {s : State (Fin n)} (hs : Good T s) {σ : List (Action (Fin n))} (hσ :
    T.Valid s σ) (hcoreach : CoReach T (run s σ)) : Good T (run s σ)
```
* *`Strips11.Witness.exists_solve_of_repairGood`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_solve_of_repairGood (T : Task (Fin n)) {M : ℕ} (hM : RepairBoundGood T M) : ∀ (k : ℕ) (s :
    State (Fin n)), Good T s → phi T s ≤ k → ∃ π : List (Action (Fin n)), T.Valid s π ∧ (∀ l ∈ T.goal,
    (run s π).Sat l) ∧ π.length ≤ phi T s * M
```
* *`Strips11.Witness.minLen_le_of_repairGood`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_repairGood (T : Task (Fin n)) {M : ℕ} (h : T.Solvable) (hM : RepairBoundGood T M) :
    minLen T ≤ phi T T.init * M
```
* *`Strips11.Witness.polyPlans_of_repairGood`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_repairGood (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧
    RepairBoundGood T M) : PolyPlans
```
* *`Strips11.Witness.inNP_of_repairGood`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_repairGood (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧
    RepairBoundGood T M) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* `Strips11.Witness.repairBoundGood_of_repairBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    repairBoundGood_of_repairBound (T : Task (Fin n)) {M : ℕ} (hM : RepairBound T M) (hgood : ∀ s, Reach
    T s → 0 < phi T s → ∀ σ, T.Valid s σ → phi T (run s σ) < phi T s → CoReach T (run s σ)) :
    RepairBoundGood T M
```


### `Strips11/Residual.lean` (12 theorems)

* `Strips11.Witness.solvable_of_exists_len`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable_of_exists_len {T : Task (Fin n)} (h : ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧
    π.length = m) : T.Solvable
```
* `Strips11.Witness.exists_len_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_len_of_solvable {T : Task (Fin n)} (h : T.Solvable) : ∃ m : ℕ, ∃ π : List (Action (Fin n)),
    T.Solves π ∧ π.length = m
```
* `Strips11.Witness.minLen_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_spec {T : Task (Fin n)} (h : T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length
    = minLen T
```
* `Strips11.Witness.minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) : minLen T ≤ π.length
```
* `Strips11.Witness.minLen_eq_zero_of_not_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_zero_of_not_solvable {T : Task (Fin n)} (h : ¬ T.Solvable) : minLen T = 0
```
* `Strips11.Witness.valid_restrict`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_restrict (T : Task (Fin n)) (l : Lit (Fin n)) : ∀ {s : State (Fin n)} {π : List (Action (Fin
    n))}, T.Valid s π → (restrictTask T l).Valid s π | s, [], h => h | s, a :: t, h => ⟨h.1, h.2.1,
    valid_restrict T l h.2.2⟩ theorem restrict_solves {T : Task (Fin n)} {l : Lit (Fin n)} {π : List
    (Action (Fin n))} (h : T.Solves π) : (restrictTask T l).Solves π
```
* `Strips11.Witness.restrict_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    restrict_solves {T : Task (Fin n)} {l : Lit (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) :
    (restrictTask T l).Solves π
```
* `Strips11.Witness.minLen_restrict_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_restrict_le {T : Task (Fin n)} (hT : T.Solvable) (l : Lit (Fin n)) : minLen (restrictTask T
    l) ≤ minLen T
```
* *`Strips11.Witness.minLen_le_of_GR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_of_GR (C : ℕ) (hGR : GR C) (n : ℕ) : ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k →
    minLen T ≤ C * n * T.goal.card
```
* `Strips11.Witness.goal_card_le_of_consistent`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_card_le_of_consistent (T : Task (Fin n)) (hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var →
    l = l') : T.goal.card ≤ n
```
* *`Strips11.Witness.polyPlans_of_GR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_GR (C : ℕ) (hGR : GR C) : PolyPlans
```
* *`Strips11.Witness.inNP_of_GR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_GR (C : ℕ) (hGR : GR C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```


### `Strips11/RingT.lean` (46 theorems)

* `Strips11.M7.wc_nil`
  * axioms: none
  * statement:

```
    wc_nil (v : Fin n) : wc v ([] : List (Action (Fin n))) = 0
```
* `Strips11.M7.wc_cons`
  * axioms: none
  * statement:

```
    wc_cons (v : Fin n) (a : Action (Fin n)) (t : List (Action (Fin n))) : wc v (a :: t) = (if a.eff.var
    = v then 1 else 0) + wc v t
```
* `Strips11.M7.dj_le_one`
  * axioms: propext, Quot.sound
  * statement:

```
    dj_le_one (s : State (Fin n)) (x y : Fin n) : dj s x y ≤ 1
```
* `Strips11.M7.dj_of_eq`
  * axioms: none
  * statement:

```
    dj_of_eq (s : State (Fin n)) {x y : Fin n} (h : s x = s y) : dj s x y = 0
```
* `Strips11.M7.dj_of_ne`
  * axioms: none
  * statement:

```
    dj_of_ne (s : State (Fin n)) {x y : Fin n} (h : s x ≠ s y) : dj s x y = 1
```
* `Strips11.M7.step_eff`
  * axioms: propext
  * statement:

```
    step_eff (s : State (Fin n)) (a : Action (Fin n)) : (step s a) a.eff.var = a.eff.val
```
* `Strips11.M7.step_other`
  * axioms: propext
  * statement:

```
    step_other (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v ≠ a.eff.var) : (step s a) v =
    s v
```
* `Strips11.M7.eff_ne_val`
  * axioms: propext, Quot.sound
  * statement:

```
    eff_ne_val {s : State (Fin n)} {a : Action (Fin n)} (h : step s a ≠ s) : s a.eff.var ≠ a.eff.val
```
* *`Strips11.M7.step_dj`
  * axioms: propext, Quot.sound
  * statement:

```
    step_dj {x y : Fin n} (hxy : x ≠ y) {a : Action (Fin n)} (hc : a.eff.var = y → a.pre = (⟨x,
    a.eff.val⟩ : Lit (Fin n))) {s : State (Fin n)} (happ : s.Sat a.pre) (heff : step s a ≠ s) : (if
    a.eff.var = y then 1 else 0) + dj (step s a) x y ≤ (if a.eff.var = x then 1 else 0) + dj s x y
```
* *`Strips11.M7.cascade_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cascade_aux {x y : Fin n} (hxy : x ≠ y) {T : Task (Fin n)} (hcopy : ∀ a ∈ T.acts, a.eff.var = y →
    a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n))) : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid
    s π → (∀ (i : ℕ) (hi : i < π.length), step (run s (π.take i)) π[i] ≠ run s (π.take i)) → wc y π + dj
    (run s π) x y ≤ wc x π + dj s x y | s, [], _, _ =>
```
* *`Strips11.M7.cascade`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cascade {x y : Fin n} (hxy : x ≠ y) {T : Task (Fin n)} (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre
    = (⟨x, a.eff.val⟩ : Lit (Fin n))) (hinit : T.init x = T.init y) {bx byv : Bool} (hgx : (⟨x, bx⟩ :
    Lit (Fin n)) ∈ T.goal) (hgy : (⟨y, byv⟩ : Lit (Fin n)) ∈ T.goal) (hb : bx ≠ byv) {π : List (Action
    (Fin n))} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) : wc y π + 1 ≤ wc x π
```
* `Strips11.M7Ring.sum_wc`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_wc {n : ℕ} (π : List (Action (Fin n))) : (∑ v : Fin n, wc v π) = π.length
```
* `Strips11.M7Ring.two_mul_sum_sub`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    two_mul_sum_sub : ∀ (L : ℕ), 2 * (Finset.sum (Finset.range (L+1)) (fun i => L - i)) = L * (L+1) | 0
    => rfl | L + 1 =>
```
* `Strips11.M7Ring.alt_zero`
  * axioms: none
  * statement:

```
    alt_zero : alt 0 = false
```
* `Strips11.M7Ring.alt_succ`
  * axioms: none
  * statement:

```
    alt_succ (k : ℕ) : alt (k + 1) = !alt k
```
* `Strips11.M7Ring.bnot_ne_self`
  * axioms: propext
  * statement:

```
    bnot_ne_self (b : Bool) : (!b) ≠ b
```
* `Strips11.M7Ring.alt_ne`
  * axioms: propext
  * statement:

```
    alt_ne (k : ℕ) : alt (k + 1) ≠ alt k
```
* `Strips11.M7Ring.cV_val`
  * axioms: none
  * statement:

```
    cV_val (i : ℕ) (h : i ≤ L) : (cV L i h).val = i
```
* `Strips11.M7Ring.cV_eq`
  * axioms: none
  * statement:

```
    cV_eq {i : ℕ} (h1 : i ≤ L) (h2 : i ≤ L) : cV L i h1 = cV L i h2
```
* `Strips11.M7Ring.lastV_val`
  * axioms: none
  * statement:

```
    lastV_val : (lastV L).val = L
```
* `Strips11.M7Ring.tgt_last`
  * axioms: propext
  * statement:

```
    tgt_last : tgt L (lastV L) = false
```
* `Strips11.M7Ring.writeFrom_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writeFrom_mem (v : Bool) (i : Fin (L+1)) : writeFrom L v i ∈ (ringT L).acts
```
* `Strips11.M7Ring.mem_goal_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_goal_iff (j : Fin (L+1)) (b : Bool) : (⟨j, b⟩ : Lit (Fin (L+1))) ∈ (ringT L).goal ↔ tgt L j = b
```
* `Strips11.M7Ring.writeFrom_pos`
  * axioms: propext, Quot.sound
  * statement:

```
    writeFrom_pos {v : Bool} {i : Fin (L+1)} (h : i.val ≠ 0) : writeFrom L v i = ⟨⟨⟨i.val - 1,
```
* `Strips11.M7Ring.writeFrom_zero`
  * axioms: propext, Quot.sound
  * statement:

```
    writeFrom_zero {v : Bool} {i : Fin (L+1)} (h : i.val = 0) : writeFrom L v i = (if v then gateOne L
    else gateZero L)
```
* *`Strips11.M7Ring.copy_of_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    copy_of_mem {a : Action (Fin (L+1))} (ha : a ∈ (ringT L).acts) {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L)
    (heff : a.eff.var = (⟨m,
```
* *`Strips11.M7Ring.writeFrom_zero'`
  * axioms: propext, Quot.sound
  * statement:

```
    writeFrom_zero' (v : Bool) : writeFrom L v (⟨0, Nat.succ_pos L⟩) = (if v then gateOne L else
    gateZero L)
```
* `Strips11.M7Ring.writeFrom_succ`
  * axioms: propext, Quot.sound
  * statement:

```
    writeFrom_succ (v : Bool) (k : ℕ) (hk : k + 1 ≤ L) : writeFrom L v (⟨k+1, Nat.lt_succ_of_le hk⟩) =
    ⟨⟨⟨k,
```
* `Strips11.M7Ring.gateOne_eff`
  * axioms: none
  * statement:

```
    gateOne_eff : (gateOne L).eff.var = (⟨0, Nat.succ_pos L⟩ : Fin (L+1))
```
* `Strips11.M7Ring.gateZero_eff`
  * axioms: none
  * statement:

```
    gateZero_eff : (gateZero L).eff.var = (⟨0, Nat.succ_pos L⟩ : Fin (L+1))
```
* `Strips11.M7Ring.gateOne_pre`
  * axioms: none
  * statement:

```
    gateOne_pre : (gateOne L).pre = (⟨lastV L, false⟩ : Lit (Fin (L+1)))
```
* `Strips11.M7Ring.gateZero_pre`
  * axioms: none
  * statement:

```
    gateZero_pre : (gateZero L).pre = (⟨lastV L, false⟩ : Lit (Fin (L+1)))
```
* `Strips11.M7Ring.gateOne_val`
  * axioms: none
  * statement:

```
    gateOne_val : (gateOne L).eff.val = true
```
* `Strips11.M7Ring.gateZero_val`
  * axioms: none
  * statement:

```
    gateZero_val : (gateZero L).eff.val = false
```
* `Strips11.M7Ring.wave_len`
  * axioms: propext, Quot.sound
  * statement:

```
    wave_len (v : Bool) : ∀ (m : ℕ) (hm : m ≤ L), (wave L v m hm).length = m | 0, _ => rfl | m + 1, hm
    =>
```
* *`Strips11.M7Ring.wave_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    wave_run (v : Bool) : ∀ (m : ℕ) (hm : m ≤ L) (s : State (Fin (L+1))), s (lastV L) = false → (ringT
    L).Valid s (wave L v m hm) ∧ ∀ j : Fin (L+1), run s (wave L v m hm) j = if j.val < m then v else s j
    | 0, hm, s, hs =>
```
* `Strips11.M7Ring.wv_eq_tgt`
  * axioms: propext, Quot.sound
  * statement:

```
    wv_eq_tgt (m : ℕ) (hm : m + 1 ≤ L) : wv L (m+1) = tgt L (cV L m (by omega))
```
* `Strips11.M7Ring.stt_zero`
  * axioms: propext, Quot.sound
  * statement:

```
    stt_zero (b : Bool) : stt L 0 b = tgt L
```
* *`Strips11.M7Ring.fullPlan_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    fullPlan_run : ∀ (m : ℕ) (hm : m ≤ L), (ringT L).Valid (stt L m (tgt L (cV L m (by omega))))
    (fullPlan L m hm) ∧ ∀ j : Fin (L+1), run (stt L m (tgt L (cV L m (by omega)))) (fullPlan L m hm) j =
    tgt L j | 0, hm =>
```
* `Strips11.M7Ring.fullPlan_len_two`
  * axioms: propext, Quot.sound
  * statement:

```
    fullPlan_len_two : ∀ (m : ℕ) (hm : m ≤ L), 2 * (fullPlan L m hm).length = m * (m + 1) | 0, _ => rfl
    | m + 1, hm =>
```
* *`Strips11.M7Ring.init_eq_stt_last`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    init_eq_stt_last : (ringT L).init = stt L L (tgt L (cV L L le_rfl))
```
* `Strips11.M7Ring.ringT_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ringT_solves : (ringT L).Solves (fullPlan L L le_rfl)
```
* *`Strips11.M7Ring.lower_core`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lower_core (π : List (Action (Fin (L+1)))) (hπ : (ringT L).Solves π) (hlen : π.length =
    Witness.minLen (ringT L)) : ∀ (k : ℕ) (hk : k ≤ L), k ≤ wc (⟨L - k,
```
* *`Strips11.M7Ring.ringT_lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ringT_lower : L * (L+1) ≤ 2 * Witness.minLen (ringT L)
```
* *`Strips11.M7Ring.ringT_upper`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ringT_upper : 2 * Witness.minLen (ringT L) ≤ L * (L+1)
```
* *`Strips11.M7Ring.ringT_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    ringT_minLen : 2 * Witness.minLen (ringT L) = L * (L+1)
```


### `Strips11/Rounds.lean` (14 theorems)

* `Strips11.Rounds.writesOf_le_length`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    writesOf_le_length (v : Fin n) (π : List (Action (Fin n))) : writesOf v π ≤ π.length
```
* `Strips11.Rounds.length_eq_sum_writesOf`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_eq_sum_writesOf (π : List (Action (Fin n))) : π.length = ∑ v : Fin n, writesOf v π
```
* *`Strips11.Rounds.length_le_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_mul (π : List (Action (Fin n))) (B : ℕ) (h : ∀ v : Fin n, writesOf v π ≤ B) : π.length ≤ n
    * B
```
* `Strips11.Rounds.relocCount_le_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocCount_le_mul (π : List (Action (Fin n))) (B : ℕ) (h : ∀ v : Fin n, writesOf v π ≤ B) :
    relocCount π ≤ n * B
```
* `Strips11.Rounds.isPoly_mul_id`
  * axioms: propext
  * statement:

```
    isPoly_mul_id {q : ℕ → ℕ} (hq : IsPoly q) : IsPoly (fun m => m * q m)
```
* `Strips11.Rounds.polyPlans_of_polyWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyWrites (h : PolyWrites) : PolyPlans
```
* `Strips11.Rounds.polyWrites_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyWrites_of_polyPlans (h : PolyPlans) : PolyWrites
```
* *`Strips11.Rounds.polyPlans_iff_polyWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_polyWrites : PolyPlans ↔ PolyWrites
```
* `Strips11.Rounds.lengthBound_of_quadWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lengthBound_of_quadWrites (C : ℕ) (h : QuadWrites C) (n : ℕ) (T : Task (Fin n)) (hT : T.Solvable) :
    minLen T ≤ C * n * n
```
* `Strips11.Rounds.relocBound_of_quadWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocBound_of_quadWrites (C : ℕ) (h : QuadWrites C) (n : ℕ) (T : Task (Fin n)) (hT : T.Solvable) : ∃
    π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ C * n * n
```
* *`Strips11.Rounds.polyPlans_of_quadWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_quadWrites (C : ℕ) (h : QuadWrites C) : PolyPlans
```
* `Strips11.Rounds.inNP_of_quadWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_quadWrites (C : ℕ) (h : QuadWrites C) : InNP (fun n => {T : Task (Fin n) | T.Solvable})
```
* *`Strips11.Rounds.length_le_acts_card_mul`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_acts_card_mul (T : Task (Fin n)) {π : List (Action (Fin n))} {B : ℕ} (hsub : ∀ a ∈ π, a ∈
    T.acts) (h : ∀ a ∈ T.acts, usesOf a π ≤ B) : π.length ≤ T.acts.card * B
```
* `Strips11.Rounds.polyReloc_of_quadWrites`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyReloc_of_quadWrites (C : ℕ) (h : QuadWrites C) : PolyReloc
```


### `Strips11/Rules.lean` (6 theorems)

* `Strips11.M1Rules.valid_mono_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_mono_acts {T T' : Task (Fin n)} (h : T'.acts ⊆ T.acts) {s : State (Fin n)} : ∀ {π : List
    (Action (Fin n))}, T'.Valid s π → T.Valid s π | [], _ => trivial | a :: t, hv =>
```
* `Strips11.M1Rules.valid_of_mem_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_of_mem_acts {T T' : Task (Fin n)} {s : State (Fin n)} : ∀ {π : List (Action (Fin n))}, T.Valid
    s π → (∀ a ∈ π, a ∈ T'.acts) → T'.Valid s π | [], _, _ => trivial | a :: t, hv, hm =>
```
* `Strips11.M1Rules.solves_mono_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_mono_acts {T T' : Task (Fin n)} (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal) (hsub :
    T'.acts ⊆ T.acts) {π : List (Action (Fin n))} (h : T'.Solves π) : T.Solves π
```
* *`Strips11.M1Rules.minLen_congr_of_acts`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_congr_of_acts {T T' : Task (Fin n)} (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal)
    (hsub : T'.acts ⊆ T.acts) (hcover : ∀ π : List (Action (Fin n)), T.Solves π → π.length =
    Witness.minLen T → ∀ a ∈ π, a ∈ T'.acts) : Witness.minLen T' = Witness.minLen T
```
* *`Strips11.M1Rules.minLen_filter_noopActs`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_filter_noopActs (T : Task (Fin n)) : Witness.minLen { T with acts
```
* *`Strips11.M1Rules.minLen_filter_deadGuard`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_filter_deadGuard (T : Task (Fin n)) (l : Lit (Fin n)) (hinit : ¬ T.init.Sat l) (hnoW : ∀ a ∈
    T.acts, a.eff.var ≠ l.var) : Witness.minLen { T with acts
```


### `Strips11/SCC8.lean` (18 theorems)

* *`Strips11.SCC8.scc_closure`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    scc_closure : ∀ src : Lit (Fin 8), reachB src = Finset.univ
```
* `Strips11.SCC8.cyc_pre`
  * axioms: propext
  * statement:

```
    cyc_pre : cycA.map (fun a => a.pre) = cycLits
```
* `Strips11.SCC8.cyc_eff`
  * axioms: propext
  * statement:

```
    cyc_eff : cycA.map (fun a => a.eff) = cycEffs
```
* `Strips11.SCC8.cyc_all`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cyc_all : forall l : Lit (Fin 8), l ∈ cycLits
```
* `Strips11.SCC8.cyc_nodup`
  * axioms: propext
  * statement:

```
    cyc_nodup : cycLits.Nodup
```
* `Strips11.SCC8.cyc_in`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cyc_in : forall a : Action (Fin 8), a ∈ cycA → a ∈ T.acts
```
* `Strips11.SCC8.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : (∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0) < 256
```
* `Strips11.SCC8.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 52
```
* `Strips11.SCC8.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.SCC8.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.SCC8.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], _, hg =>
```
* `Strips11.SCC8.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.SCC8.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 52
```
* `Strips11.SCC8.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.SCC8.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 52
```
* `Strips11.SCC8.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 52 ≤ minLen T
```
* *`Strips11.SCC8.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 52
```
* `Strips11.SCC8.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 8
```


### `Strips11/SegBound.lean` (10 theorems)

* `Strips11.M9Seg.mem_wseg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_wseg {π : List (Action (Fin n))} {k₁ k₂ : ℕ} {v : Fin n} : v ∈ wseg π k₁ k₂ ↔ ∃ j : ℕ, ∃ hj : j
    < π.length, k₁ ≤ j ∧ j < k₂ ∧ (π.get ⟨j, hj⟩).eff.var = v
```
* `Strips11.M9Seg.run_var_of_forall`
  * axioms: propext
  * statement:

```
    run_var_of_forall (s : State (Fin n)) (σ : List (Action (Fin n))) (w : Fin n) (h : ∀ a ∈ σ,
    a.eff.var ≠ w) : run s σ w = s w
```
* `Strips11.M9Seg.run_take_succ`
  * axioms: propext
  * statement:

```
    run_take_succ (s : State (Fin n)) (σ : List (Action (Fin n))) (j : ℕ) (hj : j < σ.length) : run s
    (σ.take (j + 1)) = step (run s (σ.take j)) (σ.get ⟨j, hj⟩)
```
* *`Strips11.M9Seg.run_take_invariant`
  * axioms: propext, Quot.sound
  * statement:

```
    run_take_invariant (T : Task (Fin n)) (π : List (Action (Fin n))) (w : Fin n) : ∀ (d k₁ : ℕ), k₁ + d
    ≤ π.length → (∀ j : ℕ, ∀ hj : j < π.length, k₁ ≤ j → j < k₁ + d → (π.get ⟨j, hj⟩).eff.var ≠ w) → run
    T.init (π.take (k₁ + d)) w = run T.init (π.take k₁) w
```
* *`Strips11.M9Seg.segment_bound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    segment_bound (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length =
    minLen T) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ π.length) : k₂ - k₁ ≤ 2 ^ (wseg π k₁ k₂).card
```
* *`Strips11.M9Seg.minLen_exists_two_pow_written`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_exists_two_pow_written (T : Task (Fin n)) (h : T.Solvable) : ∃ π : List (Action (Fin n)),
    T.Solves π ∧ minLen T ≤ 2 ^ (wseg π 0 π.length).card
```
* *`Strips11.M9Seg.minLen_le_two_pow_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_pow_split (T : Task (Fin n)) (h : T.Solvable) : ∃ π : List (Action (Fin n)), T.Solves
    π ∧ ∀ k : ℕ, k ≤ π.length → minLen T ≤ 2 ^ (wseg π 0 k).card + 2 ^ (wseg π k π.length).card
```
* `Strips11.M9Seg.mem_acts_of_valid`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} (h : T.Valid s
    π) : ∀ a ∈ π, a ∈ T.acts
```
* *`Strips11.M9Seg.minLen_le_two_pow_pred`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_pow_pred (T : Task (Fin n)) (h : T.Solvable) (v : Fin n) (hv : ∀ a ∈ T.acts, a.eff.var
    ≠ v) : minLen T ≤ 2 ^ (n - 1)
```
* *`Strips11.M9Seg.minLen_le_two_pow_of_cut`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_two_pow_of_cut (T : Task (Fin n)) (h : T.Solvable) (c : ℕ) (π : List (Action (Fin n))) (hπ
    : T.Solves π) (hlen : π.length = minLen T) (k : ℕ) (hk : k ≤ π.length) (h1 : (wseg π 0 k).card ≤ c)
    (h2 : (wseg π k π.length).card ≤ c) : minLen T ≤ 2 ^ (c + 1)
```


### `Strips11/SelfReturn.lean` (6 theorems)

* `Strips11.M12Sep.legal`
  * axioms: none
  * statement:

```
    legal : (replay start run).isSome = true
```
* `Strips11.M12Sep.goal`
  * axioms: none
  * statement:

```
    goal : (replay start run).map (fun s => sameVals s.lab goalLab) = some true
```
* `Strips11.M12Sep.rets`
  * axioms: none
  * statement:

```
    rets : out (fun s => s.rets) = 19
```
* *`Strips11.M12Sep.selfs`
  * axioms: none
  * statement:

```
    selfs : out (fun s => s.selfs) = 4
```
* `Strips11.M12Sep.excess`
  * axioms: none
  * statement:

```
    excess : (39 : Nat) - out (fun s => (dedup s.vis).length) = 18
```
* `Strips11.M12Sep.summary`
  * axioms: none
  * statement:

```
    summary : (out (fun s => s.rets), out (fun s => s.selfs), out (fun s => (dedup s.vis).length)) =
    (19, 4, 21)
```


### `Strips11/Sens.lean` (18 theorems)

* `Strips11.Witness.Sens.valid_goalSet`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_goalSet (T : Task (Fin n)) (G : Finset (Lit (Fin n))) (s : State (Fin n)) (π : List (Action
    (Fin n))) : (goalSet T G).Valid s π ↔ T.Valid s π
```
* `Strips11.Witness.Sens.solves_goalSet_of_subset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_goalSet_of_subset {T : Task (Fin n)} {G₁ G₂ : Finset (Lit (Fin n))} (h : G₁ ⊆ G₂) {π : List
    (Action (Fin n))} (hπ : (goalSet T G₂).Solves π) : (goalSet T G₁).Solves π
```
* *`Strips11.Witness.Sens.minLen_goalSet_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_goalSet_le {T : Task (Fin n)} {G₁ G₂ : Finset (Lit (Fin n))} (h : G₁ ⊆ G₂) (hs : (goalSet T
    G₂).Solvable) : minLen (goalSet T G₁) ≤ minLen (goalSet T G₂)
```
* `Strips11.Witness.Sens.solves_goalSet_of_sat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_goalSet_of_sat {T : Task (Fin n)} {G : Finset (Lit (Fin n))} {π : List (Action (Fin n))} (hv
    : T.Valid T.init π) (hg : ∀ l ∈ G, (run T.init π).Sat l) : (goalSet T G).Solves π
```
* `Strips11.Witness.Sens.solvable_goalSet`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable_goalSet {T : Task (Fin n)} {G : Finset (Lit (Fin n))} {π : List (Action (Fin n))} (hv :
    T.Valid T.init π) (hg : ∀ l ∈ G, (run T.init π).Sat l) : (goalSet T G).Solvable
```
* `Strips11.Witness.Sens.mem_fullGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_fullGoal {t : State (Fin n)} {l : Lit (Fin n)} : l ∈ fullGoal t ↔ t l.var = l.val
```
* `Strips11.Witness.Sens.mem_fullGoal_self`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_fullGoal_self (t : State (Fin n)) (u : Fin n) : (⟨u, t u⟩ : Lit (Fin n)) ∈ fullGoal t
```
* `Strips11.Witness.Sens.sat_fullGoal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sat_fullGoal {t z : State (Fin n)} : (∀ l ∈ fullGoal t, z.Sat l) ↔ z = t
```
* `Strips11.Witness.Sens.flipState_self`
  * axioms: propext
  * statement:

```
    flipState_self (t : State (Fin n)) (v : Fin n) : flipState t v v = !t v
```
* `Strips11.Witness.Sens.flipState_of_ne`
  * axioms: propext
  * statement:

```
    flipState_of_ne (t : State (Fin n)) {v u : Fin n} (h : u ≠ v) : flipState t v u = t u
```
* `Strips11.Witness.Sens.not_mem_fullGoal_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_mem_fullGoal_flip (t : State (Fin n)) (v : Fin n) : (⟨v, t v⟩ : Lit (Fin n)) ∉ fullGoal
    (flipState t v)
```
* `Strips11.Witness.Sens.erase_subset_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    erase_subset_flip (t : State (Fin n)) (v : Fin n) : (fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)) ⊆
    fullGoal (flipState t v)
```
* `Strips11.Witness.Sens.state_eq_or_flip`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    state_eq_or_flip {t z : State (Fin n)} {v : Fin n} (h : ∀ l ∈ (fullGoal t).erase (⟨v, t v⟩ : Lit
    (Fin n)), z.Sat l) : z = t ∨ z = flipState t v
```
* *`Strips11.Witness.Sens.minLen_erase_goal_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_erase_goal_le (T : Task (Fin n)) (t : State (Fin n)) (v : Fin n) : min (minLen (goalSet T
    (fullGoal t))) (minLen (goalSet T (fullGoal (flipState t v)))) ≤ minLen (goalSet T ((fullGoal
    t).erase (⟨v, t v⟩ : Lit (Fin n))))
```
* *`Strips11.Witness.Sens.minLen_erase_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_erase_goal (T : Task (Fin n)) (t : State (Fin n)) (v : Fin n) (h1 : (goalSet T (fullGoal
    t)).Solvable) (h2 : (goalSet T (fullGoal (flipState t v))).Solvable) : minLen (goalSet T ((fullGoal
    t).erase (⟨v, t v⟩ : Lit (Fin n)))) = min (minLen (goalSet T (fullGoal t))) (minLen (goalSet T
    (fullGoal (flipState t v))))
```
* *`Strips11.Witness.Sens.increment_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    increment_eq (T : Task (Fin n)) (t : State (Fin n)) (v : Fin n) (h1 : (goalSet T (fullGoal
    t)).Solvable) (h2 : (goalSet T (fullGoal (flipState t v))).Solvable) : minLen (goalSet T (fullGoal
    t)) - minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)))) = max 0 (minLen (goalSet T
    (fullGoal t)) - minLen (goalSet T (fullGoal (flipState t v))))
```
* *`Strips11.Witness.Sens.exists_erase_minLen_le_succ_of_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_erase_minLen_le_succ_of_total (T : Task (Fin n)) (t : State (Fin n)) (hT : T.goal = fullGoal
    t) (hD : 0 < minLen T) : ∃ v : Fin n, minLen T ≤ minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ :
    Lit (Fin n)))) + 1
```
* *`Strips11.Witness.Sens.exists_restrictTask_le_succ_of_total`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_restrictTask_le_succ_of_total (T : Task (Fin n)) (t : State (Fin n)) (hT : T.goal = fullGoal
    t) (hD : 0 < minLen T) : ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1
```


### `Strips11/SignedDep.lean` (19 theorems)

* *`Strips11.M4.exists_wrong_of_negCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_wrong_of_negCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V) (hσne : ∀ v, S v → σ
    v ≠ v) (hS : ∀ v, S v → S (σ v)) (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v →
    a.pre = (⟨σ v, !(G (σ v))⟩ : Lit V)) : ∀ (s : State V), (∃ v, S v ∧ s v ≠ G v) → ∀ (π : List (Action
    V)), T.Valid s π → ∃ v, S v ∧ (run s π) v ≠ G v
```
* `Strips11.M4.unsolvable_of_negCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    unsolvable_of_negCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V) (hσne : ∀ v, S v → σ v
    ≠ v) (hS : ∀ v, S v → S (σ v)) (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v →
    a.pre = (⟨σ v, !(G (σ v))⟩ : Lit V)) (hw : ∃ v, S v) (hinit : ∀ v, S v → T.init v = !(G v)) (hgoal :
    ∀ v, S v → (⟨v, G v⟩ : Lit V) ∈ T.goal) : ¬ T.Solvable
```
* *`Strips11.M4.allWrong_of_posCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    allWrong_of_posCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V) (hS : ∀ v, S v → S (σ
    v)) (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v → a.pre = (⟨σ v, G (σ v)⟩ :
    Lit V)) : ∀ (s : State V), (∀ v, S v → s v ≠ G v) → ∀ (π : List (Action V)), T.Valid s π → ∀ v, S v
    → (run s π) v ≠ G v
```
* `Strips11.M4.unsolvable_of_posCycle`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    unsolvable_of_posCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V) (hS : ∀ v, S v → S (σ
    v)) (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v → a.pre = (⟨σ v, G (σ v)⟩ :
    Lit V)) (hw : ∃ v, S v) (hinit : ∀ v, S v → T.init v = !(G v)) (hgoal : ∀ v, S v → (⟨v, G v⟩ : Lit
    V) ∈ T.goal) : ¬ T.Solvable
```
* `Strips11.M4.no_fixedFree_fin1`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    no_fixedFree_fin1 : ∀ σ : Fin 1 → Fin 1, ∃ v, σ v = v
```
* `Strips11.M4.swap2_ne`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    swap2_ne (v : Fin 2) : swap2 v ≠ v
```
* `Strips11.M4.T2_negProd`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_negProd : ∀ a ∈ T2.acts, ∀ v : Fin 2, True → a.eff.var = v → a.eff.val = true → a.pre = (⟨swap2
    v, false⟩ : Lit (Fin 2))
```
* `Strips11.M4.T2_init_eq`
  * axioms: propext, Quot.sound
  * statement:

```
    T2_init_eq : ∀ v : Fin 2, True → T2.init v = !((fun _ => true) v)
```
* `Strips11.M4.T2_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_goal : ∀ v : Fin 2, True → (⟨v, true⟩ : Lit (Fin 2)) ∈ T2.goal
```
* *`Strips11.M4.T2_unsolvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_unsolvable : ¬ T2.Solvable
```
* `Strips11.M4.T2_posDigraph_empty`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_posDigraph_empty : ¬ ∃ a ∈ T2.acts, ∃ v u : Fin 2, a.eff.var = v ∧ a.eff.val = true ∧ a.pre.var =
    u ∧ a.pre.val = true
```
* *`Strips11.M4.posAcyclic_not_sufficient`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    posAcyclic_not_sufficient : ¬ T2.Solvable ∧ ¬ ∃ a ∈ T2.acts, ∃ v u : Fin 2, a.eff.var = v ∧
    a.eff.val = true ∧ a.pre.var = u ∧ a.pre.val = true
```
* `Strips11.M4.T2_dimension_minimal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2_dimension_minimal : (∀ σ : Fin 1 → Fin 1, ∃ v, σ v = v) ∧ ¬ T2.Solvable
```
* `Strips11.M4.T2p_posProd`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2p_posProd : ∀ a ∈ T2p.acts, ∀ v : Fin 2, True → a.eff.var = v → a.eff.val = true → a.pre = (⟨swap2
    v, true⟩ : Lit (Fin 2))
```
* `Strips11.M4.T2p_init_eq`
  * axioms: propext, Quot.sound
  * statement:

```
    T2p_init_eq : ∀ v : Fin 2, True → T2p.init v = !((fun _ => true) v)
```
* `Strips11.M4.T2p_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2p_goal : ∀ v : Fin 2, True → (⟨v, true⟩ : Lit (Fin 2)) ∈ T2p.goal
```
* *`Strips11.M4.T2p_unsolvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T2p_unsolvable : ¬ T2p.Solvable
```
* `Strips11.M4.Tmix_run`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    Tmix_run : run Tmix.init [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩] = fun _ => true
```
* `Strips11.M4.Tmix_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    Tmix_solvable : Tmix.Solves [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩]
```


### `Strips11/SingleGoal.lean` (12 theorems)

* `Strips11.Witness.reachSet_zero_eq_image`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_zero_eq_image (T : Task (Fin n)) (s : State (Fin n)) : reachSet T s 0 = Finset.univ.image
    (fun v : Fin n => (⟨v, s v⟩ : Lit (Fin n)))
```
* *`Strips11.Witness.reachSet_zero_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_zero_card (T : Task (Fin n)) (s : State (Fin n)) : (reachSet T s 0).card = n
```
* `Strips11.Witness.reachSet_card_lt_succ`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_card_lt_succ (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} (h : reachSet T s m ≠ reachSet
    T s (m + 1)) : (reachSet T s m).card < (reachSet T s (m + 1)).card
```
* `Strips11.Witness.reachSet_card_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_card_ge (T : Task (Fin n)) (s : State (Fin n)) : ∀ k : ℕ, (∀ j, j < k → reachSet T s j ≠
    reachSet T s (j + 1)) → n + k ≤ (reachSet T s k).card
```
* `Strips11.Witness.reachSet_stable_of_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_stable_of_eq (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} (h : reachSet T s m = reachSet
    T s (m + 1)) : ∀ j, m ≤ j → reachSet T s j = reachSet T s m
```
* *`Strips11.Witness.reachSet_stabilises_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_stabilises_card (T : Task (Fin n)) (s : State (Fin n)) : reachSet T s n = reachSet T s (n +
    1)
```
* *`Strips11.Witness.reachSet_le_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    reachSet_le_card (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} {l : Lit (Fin n)} (hl : l ∈ reachSet
    T s m) : l ∈ reachSet T s n
```
* *`Strips11.Witness.minLen_le_card_of_goal_card_le_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le_card_of_goal_card_le_one {T : Task (Fin n)} (hsol : T.Solvable) (hgoal : T.goal.card ≤ 1)
    : minLen T ≤ n
```
* `Strips11.Witness.chainTask2_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_solves : chainTask2.Solves [⟨(⟨0, true⟩ : Lit (Fin 2)), (⟨1, false⟩ : Lit (Fin 2))⟩,
    ⟨(⟨1, false⟩ : Lit (Fin 2)), (⟨0, false⟩ : Lit (Fin 2))⟩]
```
* `Strips11.Witness.chainTask3_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask3_solves : chainTask3.Solves [⟨(⟨0, true⟩ : Lit (Fin 3)), (⟨1, false⟩ : Lit (Fin 3))⟩,
    ⟨(⟨1, false⟩ : Lit (Fin 3)), (⟨2, false⟩ : Lit (Fin 3))⟩, ⟨(⟨2, false⟩ : Lit (Fin 3)), (⟨0, false⟩ :
    Lit (Fin 3))⟩]
```
* *`Strips11.Witness.chainTask2_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask2_minLen : minLen chainTask2 = 2
```
* *`Strips11.Witness.chainTask3_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    chainTask3_minLen : minLen chainTask3 = 3
```


### `Strips11/SingleSCC6.lean` (15 theorems)

* `Strips11.SingleSCC6.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 6)) : encv s < 64
```
* `Strips11.SingleSCC6.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 36
```
* `Strips11.SingleSCC6.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.SingleSCC6.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.SingleSCC6.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.SingleSCC6.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.SingleSCC6.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 36
```
* `Strips11.SingleSCC6.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.SingleSCC6.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 36
```
* `Strips11.SingleSCC6.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 36 ≤ minLen T
```
* *`Strips11.SingleSCC6.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 36
```
* `Strips11.SingleSCC6.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 5
```
* `Strips11.SingleSCC6.T_litSC`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_litSC : LitSC T.acts
```
* *`Strips11.SingleSCC6.not_singleSCC_35`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    not_singleSCC_35 : ¬ (∀ (T : Task (Fin 6)), LitSC T.acts → T.Solvable → minLen T ≤ 35)
```
* *`Strips11.SingleSCC6.single_scc_gap`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    single_scc_gap : minLen T + 3 = minLen Path6.T
```


### `Strips11/Sum2.lean` (60 theorems)

* `Strips11.SumTask.minLen_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_spec {T : Task V} (h : T.Solvable) : ∃ π : List (Action V), T.Solves π ∧ π.length = minLen T
```
* `Strips11.SumTask.minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_le {T : Task V} {π : List (Action V)} (h : T.Solves π) : minLen T ≤ π.length
```
* `Strips11.SumTask.minLen_eq_zero_of_not_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_eq_zero_of_not_solvable {T : Task V} (h : ¬ T.Solvable) : minLen T = 0
```
* `Strips11.SumTask.litInl_injective`
  * axioms: propext
  * statement:

```
    litInl_injective : Function.Injective (litInl (V₁
```
* `Strips11.SumTask.litInr_injective`
  * axioms: propext
  * statement:

```
    litInr_injective : Function.Injective (litInr (V₁
```
* `Strips11.SumTask.actInl_injective`
  * axioms: propext
  * statement:

```
    actInl_injective : Function.Injective (actInl (V₁
```
* `Strips11.SumTask.actInr_injective`
  * axioms: propext
  * statement:

```
    actInr_injective : Function.Injective (actInr (V₁
```
* `Strips11.SumTask.projL_apply`
  * axioms: none
  * statement:

```
    projL_apply (s : State (Sum V₁ V₂)) (x : V₁) : projL s x = s (Sum.inl x)
```
* `Strips11.SumTask.projR_apply`
  * axioms: none
  * statement:

```
    projR_apply (s : State (Sum V₁ V₂)) (y : V₂) : projR s y = s (Sum.inr y)
```
* `Strips11.SumTask.sat_litInl`
  * axioms: none
  * statement:

```
    sat_litInl (s : State (Sum V₁ V₂)) (l : Lit V₁) : s.Sat (litInl l) ↔ (projL s).Sat l
```
* `Strips11.SumTask.sat_litInr`
  * axioms: none
  * statement:

```
    sat_litInr (s : State (Sum V₁ V₂)) (l : Lit V₂) : s.Sat (litInr l) ↔ (projR s).Sat l
```
* `Strips11.SumTask.step_actInl`
  * axioms: propext, Quot.sound
  * statement:

```
    step_actInl (s : State (Sum V₁ V₂)) (a : Action V₁) : projL (step s (actInl a)) = step (projL s) a
```
* `Strips11.SumTask.step_actInr`
  * axioms: propext, Quot.sound
  * statement:

```
    step_actInr (s : State (Sum V₁ V₂)) (a : Action V₂) : projR (step s (actInr a)) = step (projR s) a
```
* `Strips11.SumTask.projL_step_actInr`
  * axioms: propext, Quot.sound
  * statement:

```
    projL_step_actInr (s : State (Sum V₁ V₂)) (a : Action V₂) : projL (step s (actInr a)) = projL s
```
* `Strips11.SumTask.projR_step_actInl`
  * axioms: propext, Quot.sound
  * statement:

```
    projR_step_actInl (s : State (Sum V₁ V₂)) (a : Action V₁) : projR (step s (actInl a)) = projR s
```
* `Strips11.SumTask.run_map_actInl`
  * axioms: propext, Quot.sound
  * statement:

```
    run_map_actInl (s : State (Sum V₁ V₂)) (π : List (Action V₁)) : projL (run s (π.map actInl)) = run
    (projL s) π
```
* `Strips11.SumTask.run_map_actInr`
  * axioms: propext, Quot.sound
  * statement:

```
    run_map_actInr (s : State (Sum V₁ V₂)) (π : List (Action V₂)) : projR (run s (π.map actInr)) = run
    (projR s) π
```
* `Strips11.SumTask.sum_init_inl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_init_inl (T₁ : Task V₁) (T₂ : Task V₂) (x : V₁) : (sum T₁ T₂).init (Sum.inl x) = T₁.init x
```
* `Strips11.SumTask.sum_init_inr`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    sum_init_inr (T₁ : Task V₁) (T₂ : Task V₂) (y : V₂) : (sum T₁ T₂).init (Sum.inr y) = T₂.init y
```
* `Strips11.SumTask.mem_goal_sum_left`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_goal_sum_left {T₁ : Task V₁} {T₂ : Task V₂} {l : Lit V₁} : litInl l ∈ (sum T₁ T₂).goal ↔ l ∈
    T₁.goal
```
* `Strips11.SumTask.mem_goal_sum_right`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_goal_sum_right {T₁ : Task V₁} {T₂ : Task V₂} {l : Lit V₂} : litInr l ∈ (sum T₁ T₂).goal ↔ l ∈
    T₂.goal
```
* `Strips11.SumTask.mem_acts_sum`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_sum {T₁ : Task V₁} {T₂ : Task V₂} {a : Action (Sum V₁ V₂)} : a ∈ (sum T₁ T₂).acts ↔ (∃ a₁,
    a = actInl a₁ ∧ a₁ ∈ T₁.acts) ∨ (∃ a₂, a = actInr a₂ ∧ a₂ ∈ T₂.acts)
```
* `Strips11.SumTask.splitL_nil`
  * axioms: propext
  * statement:

```
    splitL_nil : splitL ([] : List (Action (Sum V₁ V₂))) = []
```
* `Strips11.SumTask.splitR_nil`
  * axioms: propext
  * statement:

```
    splitR_nil : splitR ([] : List (Action (Sum V₁ V₂))) = []
```
* `Strips11.SumTask.splitL_actInr`
  * axioms: propext
  * statement:

```
    splitL_actInr (a : Action V₂) (t : List (Action (Sum V₁ V₂))) : splitL (actInr (V₁
```
* `Strips11.SumTask.splitR_actInl`
  * axioms: propext
  * statement:

```
    splitR_actInl (a : Action V₁) (t : List (Action (Sum V₁ V₂))) : splitR (actInl (V₂
```
* `Strips11.SumTask.splitL_actInl`
  * axioms: propext
  * statement:

```
    splitL_actInl (a : Action V₁) (t : List (Action (Sum V₁ V₂))) : splitL (actInl (V₂
```
* `Strips11.SumTask.splitR_actInr`
  * axioms: propext
  * statement:

```
    splitR_actInr (a : Action V₂) (t : List (Action (Sum V₁ V₂))) : splitR (actInr (V₁
```
* `Strips11.SumTask.splitL_map_actInl`
  * axioms: propext
  * statement:

```
    splitL_map_actInl (π : List (Action V₁)) : splitL (π.map (actInl (V₂
```
* `Strips11.SumTask.splitR_map_actInl`
  * axioms: propext
  * statement:

```
    splitR_map_actInl (π : List (Action V₁)) : splitR (π.map (actInl (V₂
```
* `Strips11.SumTask.splitR_map_actInr`
  * axioms: propext
  * statement:

```
    splitR_map_actInr (π : List (Action V₂)) : splitR (π.map (actInr (V₁
```
* `Strips11.SumTask.splitL_map_actInr`
  * axioms: propext
  * statement:

```
    splitL_map_actInr (π : List (Action V₂)) : splitL (π.map (actInr (V₁
```
* `Strips11.SumTask.exists_actInl_of_isL`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_actInl_of_isL {T₁ : Task V₁} {T₂ : Task V₂} {a : Action (Sum V₁ V₂)} (hm : a ∈ (sum T₁
    T₂).acts) (h : isL a = true) : ∃ a₁, a = actInl a₁
```
* `Strips11.SumTask.exists_actInr_of_not_isL`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_actInr_of_not_isL {T₁ : Task V₁} {T₂ : Task V₂} {a : Action (Sum V₁ V₂)} (hm : a ∈ (sum T₁
    T₂).acts) (h : isL a = false) : ∃ a₂, a = actInr a₂
```
* `Strips11.SumTask.length_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_split {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action (Sum V₁ V₂))), (∀ a ∈ π, a ∈ (sum
    T₁ T₂).acts) → (splitL π).length + (splitR π).length = π.length | [], _ => rfl | a :: t, hm =>
```
* `Strips11.SumTask.run_append`
  * axioms: none
  * statement:

```
    run_append {V : Type u} [DecidableEq V] (s : State V) : ∀ (l₁ l₂ : List (Action V)), run s (l₁ ++
    l₂) = run (run s l₁) l₂ | [], _ => rfl | a :: t, l₂ =>
```
* `Strips11.SumTask.valid_append`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_append {V : Type u} [DecidableEq V] (T : Task V) (s : State V) : ∀ (l₁ l₂ : List (Action V)),
    T.Valid s (l₁ ++ l₂) ↔ T.Valid s l₁ ∧ T.Valid (run s l₁) l₂ | [], l₂ =>
```
* `Strips11.SumTask.valid_mem`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_mem {T : Task V₁} : ∀ {s : State V₁} {π : List (Action V₁)}, T.Valid s π → ∀ a ∈ π, a ∈ T.acts
    | _, [], _ =>
```
* `Strips11.SumTask.actInl_ne_actInr`
  * axioms: propext
  * statement:

```
    actInl_ne_actInr (a : Action V₁) (b : Action V₂) : actInl (V₂
```
* `Strips11.SumTask.actInl_mem_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    actInl_mem_iff {T₁ : Task V₁} {T₂ : Task V₂} {a : Action V₁} : actInl (V₂
```
* `Strips11.SumTask.actInr_mem_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    actInr_mem_iff {T₁ : Task V₁} {T₂ : Task V₂} {a : Action V₂} : actInr (V₁
```
* `Strips11.SumTask.sat_actInl_pre`
  * axioms: none
  * statement:

```
    sat_actInl_pre (s : State (Sum V₁ V₂)) (a : Action V₁) : s.Sat (actInl (V₂
```
* `Strips11.SumTask.sat_actInr_pre`
  * axioms: none
  * statement:

```
    sat_actInr_pre (s : State (Sum V₁ V₂)) (a : Action V₂) : s.Sat (actInr (V₁
```
* `Strips11.SumTask.projL_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    projL_init (T₁ : Task V₁) (T₂ : Task V₂) : projL (sum T₁ T₂).init = T₁.init
```
* `Strips11.SumTask.projR_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    projR_init (T₁ : Task V₁) (T₂ : Task V₂) : projR (sum T₁ T₂).init = T₂.init
```
* `Strips11.SumTask.projL_run_map_actInr`
  * axioms: propext, Quot.sound
  * statement:

```
    projL_run_map_actInr (π : List (Action V₂)) (s : State (Sum V₁ V₂)) : projL (run s (π.map (actInr
    (V₁
```
* `Strips11.SumTask.projR_run_map_actInl`
  * axioms: propext, Quot.sound
  * statement:

```
    projR_run_map_actInl (π : List (Action V₁)) (s : State (Sum V₁ V₂)) : projR (run s (π.map (actInl
    (V₂
```
* `Strips11.SumTask.projL_run_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    projL_run_split {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁
    V₂)), (∀ a ∈ π, a ∈ (sum T₁ T₂).acts) → projL (run s π) = run (projL s) (splitL π) | [], _, _ => rfl
    | a :: t, s, hm =>
```
* `Strips11.SumTask.projR_run_split`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    projR_run_split {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁
    V₂)), (∀ a ∈ π, a ∈ (sum T₁ T₂).acts) → projR (run s π) = run (projR s) (splitR π) | [], _, _ => rfl
    | a :: t, s, hm =>
```
* `Strips11.SumTask.valid_splitL`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_splitL {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁
    V₂)), (sum T₁ T₂).Valid s π → T₁.Valid (projL s) (splitL π) | [], _, _ => trivial | a :: t, s, hv =>
```
* `Strips11.SumTask.valid_splitR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_splitR {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁
    V₂)), (sum T₁ T₂).Valid s π → T₂.Valid (projR s) (splitR π) | [], _, _ => trivial | a :: t, s, hv =>
```
* `Strips11.SumTask.solves_splitL`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_splitL {T₁ : Task V₁} {T₂ : Task V₂} {π : List (Action (Sum V₁ V₂))} (h : (sum T₁ T₂).Solves
    π) : T₁.Solves (splitL π)
```
* `Strips11.SumTask.solves_splitR`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_splitR {T₁ : Task V₁} {T₂ : Task V₂} {π : List (Action (Sum V₁ V₂))} (h : (sum T₁ T₂).Solves
    π) : T₂.Solves (splitR π)
```
* `Strips11.SumTask.valid_map_actInl`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_map_actInl {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action V₁)) (s : State (Sum V₁ V₂)),
    T₁.Valid (projL s) π → (sum T₁ T₂).Valid s (π.map actInl) | [], _, _ => trivial | a :: t, s, hv =>
```
* `Strips11.SumTask.valid_map_actInr`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    valid_map_actInr {T₁ : Task V₁} {T₂ : Task V₂} : ∀ (π : List (Action V₂)) (s : State (Sum V₁ V₂)),
    T₂.Valid (projR s) π → (sum T₁ T₂).Valid s (π.map actInr) | [], _, _ => trivial | a :: t, s, hv =>
```
* `Strips11.SumTask.mem_goal_sum`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_goal_sum {T₁ : Task V₁} {T₂ : Task V₂} {l : Lit (Sum V₁ V₂)} : l ∈ (sum T₁ T₂).goal ↔ (∃ l₁ ∈
    T₁.goal, l = litInl l₁) ∨ (∃ l₂ ∈ T₂.goal, l = litInr l₂)
```
* `Strips11.SumTask.solves_concat`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_concat {T₁ : Task V₁} {T₂ : Task V₂} {π₁ : List (Action V₁)} {π₂ : List (Action V₂)} (h₁ :
    T₁.Solves π₁) (h₂ : T₂.Solves π₂) : (sum T₁ T₂).Solves (π₁.map actInl ++ π₂.map actInr)
```
* *`Strips11.SumTask.minLen_sum`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_sum {T₁ : Task V₁} {T₂ : Task V₂} (h₁ : T₁.Solvable) (h₂ : T₂.Solvable) : minLen (sum T₁ T₂)
    = minLen T₁ + minLen T₂
```
* `Strips11.SumTask.minLen_sum_left`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_sum_left {T₁ : Task V₁} {T₂ : Task V₂} (h₁ : T₁.Solvable) (h₂ : T₂.Solvable) : minLen T₁ +
    minLen T₂ ≤ minLen (sum T₁ T₂)
```
* `Strips11.SumTask.minLen_sum_self`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_sum_self {T : Task V₁} (h : T.Solvable) : minLen (sum T (V₂
```


### `Strips11/TG.lean` (30 theorems)

* `Strips11.Cfg.set_apply_same`
  * axioms: propext
  * statement:

```
    set_apply_same (P : Cfg V) (l : Lit V) : P.set l l.var = some l.val
```
* `Strips11.Cfg.set_apply_of_ne`
  * axioms: propext
  * statement:

```
    set_apply_of_ne (P : Cfg V) (l : Lit V) {v : V} (h : v ≠ l.var) : P.set l v = P v
```
* `Strips11.Cfg.clear_apply_same`
  * axioms: propext
  * statement:

```
    clear_apply_same (P : Cfg V) (v : V) : P.clear v v = none
```
* `Strips11.Cfg.clear_apply_of_ne`
  * axioms: propext
  * statement:

```
    clear_apply_of_ne (P : Cfg V) {v w : V} (h : w ≠ v) : P.clear v w = P w
```
* `Strips11.Cfg.holds_set`
  * axioms: propext
  * statement:

```
    holds_set (P : Cfg V) (l : Lit V) : (P.set l).holds l
```
* `Strips11.Cfg.not_holds_twin`
  * axioms: propext
  * statement:

```
    not_holds_twin {P : Cfg V} {l : Lit V} (h : P.holds l) : ¬ P.holds (Lit.twin l)
```
* `Strips11.Cfg.agrees_set`
  * axioms: propext
  * statement:

```
    agrees_set (P : Cfg V) (s : State V) (l : Lit V) (h : P.agrees s) : (P.set l).agrees (s.set l)
```
* `Strips11.Cfg.agrees_clear_set`
  * axioms: propext
  * statement:

```
    agrees_clear_set (P : Cfg V) (s : State V) (a : Action V) (h : P.agrees s) : ((P.clear
    a.pre.var).set a.eff).agrees (s.set a.eff)
```
* `Strips11.Cfg.agrees_of_agrees_step`
  * axioms: propext
  * statement:

```
    agrees_of_agrees_step {R : Cfg V} {s : State V} {a : Action V} (h : R.agrees (step s a)) (he : ¬
    R.holds a.eff) : R.agrees s
```
* `Strips11.regress_of_holds`
  * axioms: propext
  * statement:

```
    regress_of_holds {P : Cfg V} {a : Action V} (h : P.holds a.eff) : regress P a = (P.clear
    a.eff.var).set a.pre
```
* `Strips11.regress_of_not_holds`
  * axioms: propext
  * statement:

```
    regress_of_not_holds {P : Cfg V} {a : Action V} (h : ¬ P.holds a.eff) : regress P a = P
```
* `Strips11.regress_holds_pre`
  * axioms: propext
  * statement:

```
    regress_holds_pre {P : Cfg V} {a : Action V} (h : P.holds a.eff) : (regress P a).holds a.pre
```
* `Strips11.regress_eff_free`
  * axioms: propext
  * statement:

```
    regress_eff_free {P : Cfg V} {a : Action V} (h : P.holds a.eff) (hne : a.pre.var ≠ a.eff.var) :
    (regress P a) a.eff.var = none
```
* `Strips11.move_back_same`
  * axioms: propext, Quot.sound
  * statement:

```
    move_back_same (P : Cfg V) (a : Action V) (he : P.holds a.eff) (hsame : a.pre.var = a.eff.var) :
    (((regress P a).clear a.pre.var).set a.eff) = P
```
* `Strips11.move_back_free`
  * axioms: propext, Quot.sound
  * statement:

```
    move_back_free (P : Cfg V) (a : Action V) (he : P.holds a.eff) (hn : P a.pre.var = none) :
    (((regress P a).clear a.pre.var).set a.eff) = P
```
* `Strips11.split_back`
  * axioms: propext, Quot.sound
  * statement:

```
    split_back (P : Cfg V) (a : Action V) (he : P.holds a.eff) (hne : a.pre.var ≠ a.eff.var) (hp :
    P.holds a.pre) : ((regress P a).set a.eff) = P
```
* `Strips11.agrees_regress`
  * axioms: propext
  * statement:

```
    agrees_regress {P : Cfg V} {s : State V} {a : Action V} (hP : P.agrees (step s a)) (hp : s.Sat
    a.pre) : (regress P a).agrees s
```
* `Strips11.tgStep_regress`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgStep_regress {T : Task V} {R : Cfg V} {a : Action V} {s : State V} (ha : a ∈ T.acts) (he : R.holds
    a.eff) (hagree : R.agrees (step s a)) (hp : s.Sat a.pre) : TGStep T (regress R a) a R
```
* `Strips11.regressAll_nil`
  * axioms: none
  * statement:

```
    regressAll_nil (Pg : Cfg V) : regressAll Pg [] = (Pg, [])
```
* `Strips11.regressAll_cons_of_holds`
  * axioms: none
  * statement:

```
    regressAll_cons_of_holds {Pg : Cfg V} {a : Action V} {t : List (Action V)} (h : (regressAll Pg
    t).1.holds a.eff) : regressAll Pg (a :: t) = (regress (regressAll Pg t).1 a, a :: (regressAll Pg
    t).2)
```
* `Strips11.regressAll_cons_of_not_holds`
  * axioms: none
  * statement:

```
    regressAll_cons_of_not_holds {Pg : Cfg V} {a : Action V} {t : List (Action V)} (h : ¬ (regressAll Pg
    t).1.holds a.eff) : regressAll Pg (a :: t) = regressAll Pg t
```
* `Strips11.regressAll_snd_length`
  * axioms: propext, Quot.sound
  * statement:

```
    regressAll_snd_length (Pg : Cfg V) (π : List (Action V)) : (regressAll Pg π).2.length ≤ π.length
```
* *`Strips11.tgRun_regressAll`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    tgRun_regressAll (T : Task V) : ∀ (π : List (Action V)) (s : State V) (Pg : Cfg V), T.Valid s π →
    Pg.agrees (run s π) → TGRun T (regressAll Pg π).1 (regressAll Pg π).2 Pg ∧ (regressAll Pg
    π).1.agrees s
```
* `Strips11.goalCfg_spec`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goalCfg_spec (T : Task V) (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit
    V) ∈ T.goal → b = b') (v : V) (b : Bool) : goalCfg T v = some b ↔ (⟨v, b⟩ : Lit V) ∈ T.goal
```
* `Strips11.goalCfg_agrees`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goalCfg_agrees {T : Task V} {s : State V} (hs : ∀ l ∈ T.goal, s.Sat l) : (goalCfg T).agrees s
```
* `Strips11.isGoal_goalCfg`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    isGoal_goalCfg (T : Task V) (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ :
    Lit V) ∈ T.goal → b = b') : IsGoal T (goalCfg T)
```
* *`Strips11.exists_tgRun_of_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_tgRun_of_solves {T : Task V} {π : List (Action V)} (h : T.Solves π) : ∃ (π' : List (Action
    V)) (P₀ : Cfg V), P₀.agrees T.init ∧ TGRun T P₀ π' (goalCfg T) ∧ π'.length ≤ π.length
```
* *`Strips11.solves_of_tgRun`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_tgRun {T : Task V} {P₀ Pf : Cfg V} {π : List (Action V)} (hstart : P₀.agrees T.init) (hrun
    : TGRun T P₀ π Pf) (hgoal : IsGoal T Pf) : T.Solves π
```
* *`Strips11.solvable_iff_tgRun`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solvable_iff_tgRun (T : Task V) : T.Solvable ↔ ∃ (π : List (Action V)) (P₀ Pf : Cfg V), P₀.agrees
    T.init ∧ TGRun T P₀ π Pf ∧ IsGoal T Pf
```
* *`Strips11.exists_plan_le_iff_exists_run_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_plan_le_iff_exists_run_le (T : Task V) (m : ℕ) : (∃ π : List (Action V), T.Solves π ∧
    π.length ≤ m) ↔ ∃ (π : List (Action V)) (P₀ Pf : Cfg V), P₀.agrees T.init ∧ TGRun T P₀ π Pf ∧ IsGoal
    T Pf ∧ π.length ≤ m
```


### `Strips11/TargetForm.lean` (12 theorems)

* `Strips11.Witness.isRelocB_compAct`
  * axioms: none
  * statement:

```
    isRelocB_compAct (base : State (Fin n)) (a : Action (Fin n)) : isRelocB (compAct base a) = isRelocB
    a
```
* `Strips11.Witness.countP_map_compAct`
  * axioms: propext
  * statement:

```
    countP_map_compAct (base : State (Fin n)) (π : List (Action (Fin n))) : List.countP isRelocB (π.map
    (compAct base)) = List.countP isRelocB π
```
* `Strips11.Witness.relocCount_map_compAct`
  * axioms: propext
  * statement:

```
    relocCount_map_compAct (base : State (Fin n)) (π : List (Action (Fin n))) : relocCount (π.map
    (compAct base)) = relocCount π
```
* `Strips11.Witness.holeBound_of_zeroInit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_of_zeroInit (C : ℕ) (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n →
    T.goal.card ≤ n - 1 → minLen T ≤ C * n * n) : HoleBound C
```
* `Strips11.Witness.holeBound_iff_zeroInit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_iff_zeroInit (C : ℕ) : HoleBound C ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init =
    allFalse n → T.goal.card ≤ n - 1 → minLen T ≤ C * n * n
```
* *`Strips11.Witness.holeBound_iff_canonical`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_iff_canonical (C : ℕ) : HoleBound C ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init =
    allFalse n → T.goal.card = n - 1 → minLen T ≤ C * n * n
```
* *`Strips11.Witness.holeBound_one_normalForm`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_one_normalForm : HoleBound 1 ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init =
    allFalse n → T.goal.card = n - 1 → minLen T ≤ n * n
```
* *`Strips11.Witness.relocGoalBound_of_zeroInit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGoalBound_of_zeroInit (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n → ∃ π
    : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card) : RelocGoalBound
```
* `Strips11.Witness.relocGoalBound_iff_zeroInit`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    relocGoalBound_iff_zeroInit : RelocGoalBound ↔ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init =
    allFalse n → ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card
```
* *`Strips11.Witness.holeBound_one_of_totalGoalBound_sq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    holeBound_one_of_totalGoalBound_sq (h : TotalGoalBound (fun m => m * m)) : HoleBound 1
```
* *`Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    totalGoalBound_sq_succ_of_holeBound_one (h : HoleBound 1) : TotalGoalBound (fun m => m * m + 1)
```
* *`Strips11.Witness.constant_sandwich`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    constant_sandwich : (TotalGoalBound (fun m => m * m) → HoleBound 1) ∧ (HoleBound 1 → TotalGoalBound
    (fun m => m * m + 1))
```


### `Strips11/TotalGoal.lean` (20 theorems)

* `Strips11.Witness.padTask_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    padTask_goal (T : Task (Fin n)) (t : State (Fin n)) : (padTask T t).goal = Sens.fullGoal t
```
* `Strips11.Witness.card_padTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    card_padTask (T : Task (Fin n)) (t : State (Fin n)) : (padTask T t).goal.card = n
```
* `Strips11.Witness.padTask_solves_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    padTask_solves_iff (T : Task (Fin n)) (t : State (Fin n)) (π : List (Action (Fin n))) : (padTask T
    t).Solves π ↔ T.Valid T.init π ∧ run T.init π = t
```
* `Strips11.Witness.solves_of_padTask`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    solves_of_padTask {T : Task (Fin n)} {t : State (Fin n)} (ht : ∀ l ∈ T.goal, t.Sat l) {π : List
    (Action (Fin n))} (h : (padTask T t).Solves π) : T.Solves π
```
* *`Strips11.Witness.exists_totalGoal_minLen_eq`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    exists_totalGoal_minLen_eq (T : Task (Fin n)) (h : T.Solvable) : ∃ t : State (Fin n), (∀ l ∈ T.goal,
    t.Sat l) ∧ (padTask T t).goal.card = n ∧ minLen (padTask T t) = minLen T
```
* `Strips11.Witness.partialGoalBound_of_holeBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    partialGoalBound_of_holeBound {C : ℕ} (h : HoleBound C) : PartialGoalBound (fun m => C * m * m)
```
* *`Strips11.Witness.polyPlans_of_totalGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_totalGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : TotalGoalBound p) : PolyPlans
```
* `Strips11.Witness.goal_card_le_of_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    goal_card_le_of_solvable (T : Task (Fin n)) (h : T.Solvable) : T.goal.card ≤ n
```
* `Strips11.Witness.isPoly_succ`
  * axioms: propext, Quot.sound
  * statement:

```
    isPoly_succ {p : ℕ → ℕ} (hp : IsPoly p) : IsPoly (fun m => p m + 1)
```
* *`Strips11.Witness.polyPlans_of_partialGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_partialGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : PartialGoalBound p) : PolyPlans
```
* *`Strips11.Witness.totalGoalBound_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    totalGoalBound_of_polyPlans (h : PolyPlans) : ∃ p : ℕ → ℕ, IsPoly p ∧ TotalGoalBound p
```
* *`Strips11.Witness.partialGoalBound_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    partialGoalBound_of_polyPlans (h : PolyPlans) : ∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p
```
* *`Strips11.Witness.polyPlans_iff_totalGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_totalGoalBound : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ TotalGoalBound p
```
* *`Strips11.Witness.polyPlans_iff_partialGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_partialGoalBound : PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p
```
* *`Strips11.Witness.inNP_of_totalGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_totalGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : TotalGoalBound p) : InNP (fun n => {T : Task
    (Fin n) | T.Solvable})
```
* `Strips11.Witness.inNP_of_partialGoalBound`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inNP_of_partialGoalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : PartialGoalBound p) : InNP (fun n => {T :
    Task (Fin n) | T.Solvable})
```
* *`Strips11.Witness.isPoly_add_id`
  * axioms: propext, Quot.sound
  * statement:

```
    isPoly_add_id {q : ℕ → ℕ} (hq : IsPoly q) : IsPoly (fun m => q m + m)
```
* *`Strips11.Witness.polyPlans_of_totalGoalPeelRelocPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_totalGoalPeelRelocPoly (h : TotalGoalPeelRelocPoly) : PolyPlans
```
* *`Strips11.Witness.totalGoalPeelRelocPoly_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    totalGoalPeelRelocPoly_of_polyPlans (h : PolyPlans) : TotalGoalPeelRelocPoly
```
* *`Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_totalGoalPeelRelocPoly : PolyPlans ↔ TotalGoalPeelRelocPoly
```


### `Strips11/TwoGoal8.lean` (13 theorems)

* `Strips11.TwoGoal8.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.TwoGoal8.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 25
```
* `Strips11.TwoGoal8.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.TwoGoal8.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.TwoGoal8.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.TwoGoal8.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.TwoGoal8.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 25
```
* `Strips11.TwoGoal8.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.TwoGoal8.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 25
```
* `Strips11.TwoGoal8.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 25 ≤ minLen T
```
* *`Strips11.TwoGoal8.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 25
```
* `Strips11.TwoGoal8.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 2
```
* `Strips11.TwoGoal8.T_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_n : Fintype.card (Fin 8) = 8
```


### `Strips11/TwoGoal8b.lean` (13 theorems)

* `Strips11.TwoGoal8b.encv_lt`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    encv_lt (s : State (Fin 8)) : encv s < 256
```
* `Strips11.TwoGoal8b.rho_init`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_init : rho (enc T.init) = 36
```
* `Strips11.TwoGoal8b.rho_goal`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0
```
* `Strips11.TwoGoal8b.rho_step`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre → rho (enc s) ≤ 1 +
    rho (enc (step s a))
```
* `Strips11.TwoGoal8b.length_lower_aux`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_lower_aux : ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π → (∀ l ∈ T.goal,
    (run s π).Sat l) → rho (enc s) ≤ π.length | s, [], hv, hg =>
```
* `Strips11.TwoGoal8b.plan_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan_solves : T.Solves plan
```
* `Strips11.TwoGoal8b.plan_len`
  * axioms: propext
  * statement:

```
    plan_len : plan.length = 36
```
* `Strips11.TwoGoal8b.T_solvable`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_solvable : T.Solvable
```
* `Strips11.TwoGoal8b.T_minLen_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_le : minLen T ≤ 36
```
* `Strips11.TwoGoal8b.T_minLen_ge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen_ge : 36 ≤ minLen T
```
* *`Strips11.TwoGoal8b.T_minLen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_minLen : minLen T = 36
```
* `Strips11.TwoGoal8b.T_goal_card`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_goal_card : T.goal.card = 2
```
* `Strips11.TwoGoal8b.T_n`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    T_n : Fintype.card (Fin 8) = 8
```


### `Strips11/VCRed.lean` (13 theorems)

* `Strips11.VCRed.mem_acts_iff`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    mem_acts_iff {a : Action (GVar V E)} : a ∈ acts ends ↔ (∃ u, a = srcAct u) ∨ (∃ f u, a = incAct f u
    ∧ (u = (ends f).1 ∨ u = (ends f).2))
```
* `Strips11.VCRed.wvars_cons`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    wvars_cons (a : Action (GVar V E)) (t : List (Action (GVar V E))) : wvars (a :: t) = {a.eff.var} ∪
    wvars t
```
* `Strips11.VCRed.step_Pset`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_Pset {s : State (GVar V E)} {W : Finset (GVar V E)} {a : Action (GVar V E)} (h : Pset s W) :
    Pset (step s a) (W ∪ {a.eff.var})
```
* `Strips11.VCRed.step_Pedge`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    step_Pedge {s : State (GVar V E)} {W : Finset (GVar V E)} {a : Action (GVar V E)} (ha : a ∈ acts
    ends) (hpre : s.Sat a.pre) (hps : Pset s W) (hpe : Pedge ends s W) : Pedge ends (step s a) (W ∪
    {a.eff.var})
```
* `Strips11.VCRed.inv_gen`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    inv_gen (π : List (Action (GVar V E))) (s : State (GVar V E)) (W : Finset (GVar V E)) (hval : (T
    ends).Valid s π) (hps : Pset s W) (hpe : Pedge ends s W) : Pset (run s π) (W ∪ wvars π) ∧ Pedge ends
    (run s π) (W ∪ wvars π)
```
* *`Strips11.VCRed.cover_of_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cover_of_solves (π : List (Action (GVar V E))) (h : (T ends).Solves π) : ∀ f, (vdV (ends f).1 ∈
    wvars π ∨ vdV (ends f).2 ∈ wvars π)
```
* *`Strips11.VCRed.lower`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    lower (π : List (Action (GVar V E))) (h : (T ends).Solves π) : Fintype.card E + (U π).card ≤
    π.length
```
* `Strips11.VCRed.ends3_zero`
  * axioms: propext
  * statement:

```
    ends3_zero : ends3 (0 : Fin 3) = ((0 : Fin 3), 1)
```
* `Strips11.VCRed.ends3_one`
  * axioms: propext
  * statement:

```
    ends3_one : ends3 (1 : Fin 3) = ((1 : Fin 3), 2)
```
* `Strips11.VCRed.ends3_two`
  * axioms: propext
  * statement:

```
    ends3_two : ends3 (2 : Fin 3) = ((0 : Fin 3), 2)
```
* `Strips11.VCRed.plan3_solves`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    plan3_solves : (T ends3).Solves plan3
```
* `Strips11.VCRed.cover3_two`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cover3_two (W : Finset (Fin 3)) (h : ∀ f : Fin 3, ((ends3 f).1 ∈ W ∨ (ends3 f).2 ∈ W)) : 2 ≤ W.card
```
* *`Strips11.VCRed.minLen_three`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    minLen_three : SumTask.minLen (T ends3) = 5
```


### `Strips11/Waste.lean` (9 theorems)

* `Strips11.M3Waste.valsOf_length`
  * axioms: propext
  * statement:

```
    valsOf_length (v : Fin n) (π : List (Action (Fin n))) : (valsOf v π).length = (π.filter (fun a =>
    decide (a.eff.var = v))).length
```
* `Strips11.M3Waste.cnt_cons`
  * axioms: none
  * statement:

```
    cnt_cons (g x c t) : cnt g x (c :: t) = (if x ≠ g ∧ c = g then ((cnt g c t).1 + 1, (cnt g c t).2)
    else ((cnt g c t).1, (cnt g c t).2 + 1))
```
* `Strips11.M3Waste.cnt_sum`
  * axioms: propext, Quot.sound
  * statement:

```
    cnt_sum (g : Bool) : ∀ (l : List Bool) (x : Bool), (cnt g x l).1 + (cnt g x l).2 = l.length
```
* *`Strips11.M3Waste.cnt_fix_le`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    cnt_fix_le (g : Bool) : ∀ (l : List Bool) (x : Bool), (cnt g x l).1 ≤ (cnt g x l).2 + (if x ≠ g then
    1 else 0)
```
* `Strips11.M3Waste.length_le_two_waste`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_two_waste (g : Bool) (l : List Bool) (x : Bool) : l.length ≤ 2 * (cnt g x l).2 + 1
```
* *`Strips11.M3Waste.length_le_of_waste`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    length_le_of_waste (T : Task (Fin n)) (π : List (Action (Fin n))) (gv : Fin n → Bool) : π.length ≤ n
    + 2 * ∑ v : Fin n, (cnt (gv v) (T.init v) (valsOf v π)).2
```
* `Strips11.M3Waste.polyPlans_of_polyWaste`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_of_polyWaste (h : PolyWaste) : PolyPlans
```
* `Strips11.M3Waste.polyWaste_of_polyPlans`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyWaste_of_polyPlans (h : PolyPlans) : PolyWaste
```
* *`Strips11.M3Waste.polyPlans_iff_polyWaste`
  * axioms: propext, Classical.choice, Quot.sound
  * statement:

```
    polyPlans_iff_polyWaste : PolyPlans ↔ PolyWaste
```

---

**Axiom summary.**  2268 theorems audited, 0 using an axiom outside the standard three (propext, Classical.choice, Quot.sound).
