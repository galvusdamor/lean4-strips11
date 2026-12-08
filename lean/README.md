# Strips11: the witness question for STRIPS-1-1 in Lean 4

**Question.** STRIPS-1-1 is planning with actions that have exactly one precondition
literal and exactly one effect literal, both allowed to be positive or negative.  Plan
existence is NP-hard (Bylander 1994) and in PSPACE (the state space is `2^n`).  It is open
whether it is in NP: equivalently, whether every solvable task has a polynomial-length plan
(the "small solution hypothesis" of Edelkamp–Jonsson, and of Edelkamp–Fink–Gregor–Jonsson–
Nebel, arXiv:2602.08708), or at least a polynomial-size witness that a polynomial-time
checker accepts.

**Latest (2026-11-05) — read before the table below, which is not complete.**
The tree has grown to 51 modules; `STATUS.md` is the complete, generated inventory (every
theorem, its statement, its axioms, and the corollary graph).  Two headline conjectures of the
programme are now **machine-checked false**:

* `Strips11/Path6.lean`: a 6-variable one-hole task (`|G| = 5`) with shortest plan **39 > 36 = n²**.
  Hence `not_holeBound_one : ¬ HoleBound 1` and `holeBound_const_ge_two : HoleBound C → 2 ≤ C`;
  the recorded "constant window `[0.797, 1]`" is wrong at the top end.  The same instance has 39
  relocations, so `not_hasReloc_33` / `not_hasReloc_30` refute `reloc ≤ (|G|+1)n−3` and
  `reloc ≤ n|G|`.  `Path6Classes.T_not_rankable` shows the instance is outside the copy-rank and
  ranked classes, i.e. outside the strongest unconditional class in the tree.
* `Strips11/Grne2.lean`: `not_GRne_two`, so the deletion chain needs `C ≥ 3`.

The extremal instances at small `n` are *long-path* instances (near-Hamiltonian paths through the
cube), not the scaling families of HANDOFF §16; the published optima are 29 (n=5, proved), 39
(n=6, verified), ≥50 (n=7) — Edelkamp–Fink–Gregor–Jonsson–Nebel, arXiv:2602.08708, which also
states the question is open.  Live targets: `HoleBoundExists` (∃C, `minLen ≤ C n²` on one hole),
`RelocBoundSharp` (`reloc ≤ n(|G|+2)`), `QuadWrites 2`.  Build: `./check.sh` (import-graph order,
union check, axiom audit).

**What this development contains** (Lean 4, Mathlib; no `sorry`, standard axioms only):

| file | content |
|---|---|
| `Strips11/Basic.lean` | literals, states, actions, tasks, plan validity, solvability; goal consistency |
| `Strips11/TG.lean` | the token game, regression, and **Theorem A**: `solvable_iff_tgRun`, `exists_plan_le_iff_exists_run_le` (plan lengths = shortest token-game run lengths) |
| `Strips11/Cost.lean` | polynomial bounds, the plan verifier (`verify_spec`, `verify_cost`), `InNP`, `PolyPlans`, and **`inNP_of_polyPlans`**: a polynomial plan bound implies NP membership; `polyPlans_iff_polyRuns`: the hypothesis transfers to the token game |
| `Strips11/Acyclic.lean` | **unconditional polynomial class**: a rank that strictly decreases along every action and stays below `2n` bounds plans by `2n²` (`exists_plan_length_le_two_n_sq`, via the potential `pot` and `tgRun_length_le_pot`) |
| `Strips11/Residual.lean` | **the residual, formalised**: `minLen`, the reduced task `restrictTask`, the hypothesis `GR C` (existential form: "some goal literal can be deleted while shortening a shortest plan by at most `C·n`"), the deletion-chain proof `minLen_le_of_GR` (`minLen T ≤ C·n·|goal|`), and hence **`polyPlans_of_GR` : `GR C → PolyPlans`** and **`inNP_of_GR` : `GR C → InNP`** |
| `Strips11/Hamming.lean` | **the residual's side condition, and the constant**: `Increment.not_GR` (the formalised `Witness.GR C` is **unsatisfiable** — a task with empty goal is solvable and has no goal literal — so `polyPlans_of_GR`/`inNP_of_GR` are vacuous), its repair `GRne` (non-empty goal) with the chain re-proved for it (`minLen_le_of_GRne`, `polyPlans_of_GRne`, `inNP_of_GRne`); the Hamming-1 exactness `dist_eq_increment` (`fullGoal` task, `minLen_restrict_fullTask_eq_zero`) and its consequence `minLen_fullTask_le_of_GRU` / `not_GRU_of_dist_gt` (the *universal* increment bound forces every Hamming-1 distance `≤ C·n`) against the much weaker existential constraint `minLen_le_of_singleton_goal`; the **spawn-in-order class** (`SpawnCert`, `solves_of_spawnCert`, `exists_plan_le_card`: `L ≤ |G| ≤ n`); and the same defect in `Strips11/Dichotomy.lean`: `Increment.not_Dichotomy` (the dichotomy quantifies over arbitrary `(κ,σ)` pairs, so it is false for every constant), with the repaired form `DichotomyOn` and its product bound `dichotomy_product_bound_on`; and a non-vacuity witness for the spawn class (`exTask_spawnCert`, `exTask_solves`, `exTask_not_rankable`: solvable in `|G|` steps although no rank exists; `exTask_minLen` shows the bound is attained) the sharpness of the repaired residual (`not_GRne_zero`: `GRne 0` fails at one variable); and the **supply class** (`applyW`, `PreOk`, `SupplyCert`, `solves_of_supplyCert`, `exists_plan_le_card_of_supplyCert`: a precondition may be supplied by an *earlier write*, giving `L ≤ |G|` also for tasks with a cyclic literal digraph — `supTask_solves`, `supTask_not_rankable`; the spawn class is contained in it, `supplyCert_of_spawnCert`) |
| `Strips11/Phi.lean` | **the Φ-calculus and the repair reduction**: `phi` = number of wrong goal literals; one step changes it by at most 1 (`phi_step_le_succ`, `phi_le_step_succ`); `phi_identity` (`l = Φ + 2·breaks + neutral`, `fixes_eq`); the lower bound `phi_le_minLen` (`Φ(init) ≤ L(T)`); and form (c) of the statement — a *repair* from every reachable state with `Φ ≥ 1` to a state with smaller `Φ`, of length `≤ M`, gives plans of length `≤ Φ(init)·M ≤ n·M` (`exists_solve_of_repair`, `minLen_le_of_repair`, `minLen_le_repair_card`), hence `polyPlans_of_repairBound` / `inNP_of_repairBound`: a linear repair bound gives NP membership |
| `Strips11/Sens.lean` | **T1, the one-coordinate sensitivity law**: for a total goal `t`, deleting the goal literal `(v, t v)` leaves the easier of the two tasks "reach `t`" and "reach `t` with `v` flipped" — `minLen_erase_goal` (`L(T−λ) = min(L(T), L(T with v flipped))`, for reachable targets; unconditionally `≤` in `minLen_erase_goal_le`) and `increment_eq` (`inc = max 0 (L(T) − L(T^v))`), i.e. GR is exactly bounded one-coordinate sensitivity of the hypercube distance; plus `minLen_goalSet_le`, monotonicity of `L` in the goal; and `exists_restrictTask_le_succ_of_total` — at a **total** goal some goal literal is deletable at cost at most **1**, so the deletion-chain hypothesis `GR C` only needs work at partial goals (addendum 41) |
| `Strips11/Refute.lean` | **counterexamples, machine-checked**: a 5-variable 9-action task with `L = 12` and single-deletion optima `5, 3, 3`, so the three deletion increments are `7, 9, 9 > n`; `not_GR_one` (`GR 1` is false), `not_GRne` (the repaired non-empty-goal form `GRne C` is false for `C*5 < 7`), `not_GRU`, `not_linear_bound_two` (no `c ≤ 2` bounds plans by `c·n`), `sum_deletions_lt` (the single-deletion optima do not add up to an upper bound); exact optimum by a kernel-checked distance-to-goal potential table (`rho_goal`, `rho_step`, `rho_le_run`) plus a reusable `decidableValid : Decidable (T.Valid s π)` |
| `Strips11/Bellman.lean` | **the recurrence for plan length, as an exact law over tasks**: `solves_cons_iff` (a plan is an applicable action plus a plan of the residual task `advance T a`), `minLen_eq_zero_iff`, the two halves of the Bellman equation (`minLen_le_one_add`, `exists_minLen_eq_one_add`), the level-set recursion `minLen_le_succ_iff`, the non-conflating `minLenE : WithTop ℕ` with `minLenE_le_zero_iff`/`minLenE_le_succ_iff`, a *computable* bounded-optimum test `bd` with correctness `bd_iff`/`bd_iff_minLen` and the exact-optimum certificate `minLen_eq_of_bd`; also the reusable `decidableValid`/`decidableSolves` instances |
| `Strips11/Main.lean` | summary, trichotomy, contrapositive, axiom check |
| `Strips11/TokWalk.lean` | **token walks: the LAST-reader chain and the bridge to `PolyPlans`**: `justL` (last reader of the occurrence written at `i`), `justL_inj`, `tlev` (walk length), `heads`, `sum_tlev_heads` (`\|π\| = Σ_{heads} tlev`), `length_le_heads_mul`, `card_heads_eq_card_tails`, `heads_card_le` (`#heads ≤ n` without dead writes), `noDeadWrite_of_shortest` (shortest plans of `NoSelf` tasks; via `solves_drop_overwritten_write`), and `polyPlans_of_tokWalk`: token walks of at most `c·n` steps in shortest `NoSelf` plans give `minLen ≤ c·n²`, hence `PolyPlans` |
| `Strips11/FirstLast.lean` | **generalised first/last property ⟹ `PolyPlans`**: `wrank` (min of writes before/after), `FL π c` (between two consecutive gaps of a variable's writes sits a rank-`<c` step of another variable), `wcnt_le_of_FL` (`wcnt π x ≤ 4cn+2`, no shortness), `length_le_of_FL` (`\|π\| ≤ n(4cn+2)`), `polyPlans_of_firstLast` (`FL` on some shortest plan of every solvable `NoSelf` task ⟹ `PolyPlans`) |
| `Strips11/PairAlt.lean` | **pair alternation bound implies `PolyPlans`**: tokens = last-reader chains, `Gap`/`Split`/`CleanGap`; `f1_val_ne` (gap without foreign write has differing literals), `f2_false` (two consecutive clean gaps contradict shortness; deletion under a simulation invariant, `valid_delIdx`), `card_vis_le` (`visits ≤ 2(1+splits+finals+Σ pairAlt)`), `tlev_le_of_pairAlt`, and `polyPlans_of_pairAlt` (`∃` shortest plan with `pairAlt ≤ C` gives `minLen ≤ 2n²(1+2n+nC)`) |
| `Strips11/WindowParity.lean` | **parity lemma for windows**: dependency order (`Dep`), `Below a`/`Above d`, `C` = neither; `delete_valid` (if `C` writes every `y ≠ x` evenly often, deleting `C` keeps a solving plan; no-idle simulation invariant via `valid_delIdx`), `window_parity` (in a shortest `NoSelf` plan every window `a<b<d` of `x` has a variable `y ≠ x` written an odd number of times by `C`) |
| `Strips11/IdealDelete.lean` | **deletion of a difference of ideals**: `IsIdeal` (downward closed under `Dep`), `ideal_below`, `ideal_compl_above`; `ideal_delete_valid` (ideals `I ⊆ J`, every variable written evenly often by `J \ I`, no idle step ⟹ deleting `J \ I` keeps a solving, strictly shorter plan; generalises `delete_valid`), `ideal_odd` (in a shortest `NoSelf` plan every nonempty `J \ I` has an odd-written variable) |

**The reduction (Theorem A).**  A token-game configuration is a *partial* assignment: one
token per assigned variable.  With an action `(p, e)` whose precondition carries a token, a
step either *moves* the token from `p` to `e` (the variable of `e` unassigned afterwards) or
*splits* a new token onto `e`.  Reading a plan backwards (regression) through the goal
configuration produces such a run with the same action list, and every run is a plan with
the same action list; hence the shortest lengths agree.  All combinatorics can be done on
the token game.

**The implication to NP.**  `Witness.inNP_of_polyPlans` formalises "guess a plan, check it":
if a polynomial `p` bounds the shortest plan of every solvable `n`-variable task, then with
`q n = (p n + 1)(2n + 2) + 1` the plan is a certificate of size at most `q n`, and the
verifier (`verify`) accepts it using at most `q n` elementary steps (one per simulated
action, one per goal literal inspected).

**What is open.**  Whether `Witness.PolyPlans` holds.  A proof of `PolyPlans` gives NP
membership; a proof of `¬ PolyPlans` does *not* by itself give non-membership in NP (some
other certificate scheme could exist), so the honest statement is the trichotomy in
`Strips11/Main.lean`.  `not_polyPlans_of_not_inNP` records that a proof of non-membership in
NP would refute the small-solution hypothesis.

## The answer this formalises

Unconditionally: plan existence is NP-hard (Bylander 1994) and lies in PSPACE, and

    STRIPS-1-1 is in NP  <=  every solvable n-variable task has a plan of length <= p(n)   (PolyPlans)

with `p` a polynomial; the formal proof is `inNP_of_polyPlans`, the verifier is `verify`
(correct, work <= (|pi|+1)(2n+2)).  Two further sufficient conditions are known on paper: poly-size
SLP certificates (the summary monoid of Lemma B checks a compressed plan in O(s n)), and the
token-game reduction of Theorem A, in which length = first visits + revisits, first visits <= n+3m
with m the number of non-flip steps, so a polynomial bound on revisits/relocations suffices.

Unconditional polynomial classes that are proved here:

* acyclic (ranked) literal digraphs: plans <= 2n^2  (`exists_plan_length_le_two_n_sq`);
* in particular any task whose actions strictly decrease a rank bounded by 2n.

Also machine-checked: fixed goal size `|G| = c` gives plans of length at most
`(2n+1)^c` (`Bounds.minLen_le_pow_goal_card`, counting configurations with at most `c`
tokens), in particular `|G| ≤ 1` gives `2n` (`Witness.minLen_le_two_n_of_goal_card_le_one`);
the supply class gives `L ≤ |G| ≤ n` (`Increment.exists_plan_le_card`), and the copy-rank
class -- no cycle through a copy action -- gives `L ≤ n·B + B·n`
(`Witness.exists_plan_length_le_of_copyRank`).

Not decided: whether `PolyPlans` holds, and whether plan existence is NP-complete or
PSPACE-hard.  `Strips11/Main.lean` records the trichotomy and the contrapositive.

**The residual.** Four swarm sessions reduced the question to: deleting one goal literal shortens
a shortest plan by at most `C·n`.  The first formalisation of that hypothesis, `Witness.GR C`
(`Strips11/Residual.lean`), is **unsatisfiable**: a solvable task with empty goal has no goal
literal to delete, so `GR C` is false for every `C` (`Increment.not_GR`).  The live statement is
the non-empty-goal form `Increment.GRne C` (`Strips11/Hamming.lean`), and
`Strips11.Increment.inNP_of_GRne` makes the implication machine-checked: **if `GRne C` holds for
any `C`, then plan existence for STRIPS-1-1 is in NP, hence NP-complete by Bylander's NP-hardness.**
The theorems of `Strips11/Residual.lean` are kept as the skeleton of the deletion chain and are
marked vacuous in their docstrings; the same repair applies to `Witness.Dichotomy`
(`Increment.not_Dichotomy`, live form `Increment.DichotomyOn`).  Measured constants on the
computed families: the maximum deletion increment is `10n−O(1)` on the engine family and `4n−3` on
the twisted cycle, and `Refute.not_GR_one`/`Refute.not_GRne` refute the constants `1` with explicit
`n = 5` witnesses.  `lean/STATUS.md` is the full inventory.

## Checking

```sh
cd lean && ./check.sh
```

This expects the prebuilt Mathlib on `LEAN_PATH` (as in the Open Math OS VM).  It

1. computes the build order from the `import` lines (`tools/order.py`), so a new module is
   picked up automatically and an unqualified or circular import is a hard error;
2. elaborates **every** file of `Strips11/`, then `Strips11/Union.lean`, which imports all of
   them -- a module that builds alone but clashes with a sibling (a duplicate declaration)
   fails here;
3. runs `Audit.lean`, which prints `#print axioms` for **every** theorem of the development and
   `#check @` for every headline theorem, and fails the run if any theorem depends on an axiom
   outside `{propext, Classical.choice, Quot.sound}` -- in particular on `sorryAx`.

`SKIP_BUILD=1 ./check.sh` skips step 2 and only re-runs the audit (the `.olean` files must be
current).  One build at a time is enforced with `flock` on `.check/build.lock`, because the
development is shared.  `STATUS.md` is the reviewer's entry point: every theorem, its file, its
statement and its axioms.
