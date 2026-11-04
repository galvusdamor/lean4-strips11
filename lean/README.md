# Strips11: the witness question for STRIPS-1-1 in Lean 4

**Question.** STRIPS-1-1 is planning with actions that have exactly one precondition
literal and exactly one effect literal, both allowed to be positive or negative.  Plan
existence is NP-hard (Bylander 1994) and in PSPACE (the state space is `2^n`).  It is open
whether it is in NP: equivalently, whether every solvable task has a polynomial-length plan
(the "small solution hypothesis" of Edelkamp–Jonsson, and of Edelkamp–Fink–Gregor–Jonsson–
Nebel, arXiv:2602.08708), or at least a polynomial-size witness that a polynomial-time
checker accepts.

**What this development contains** (Lean 4, Mathlib; no `sorry`, standard axioms only):

| file | content |
|---|---|
| `Strips11/Basic.lean` | literals, states, actions, tasks, plan validity, solvability; goal consistency |
| `Strips11/TG.lean` | the token game, regression, and **Theorem A**: `solvable_iff_tgRun`, `exists_plan_le_iff_exists_run_le` (plan lengths = shortest token-game run lengths) |
| `Strips11/Cost.lean` | polynomial bounds, the plan verifier (`verify_spec`, `verify_cost`), `InNP`, `PolyPlans`, and **`inNP_of_polyPlans`**: a polynomial plan bound implies NP membership; `polyPlans_iff_polyRuns`: the hypothesis transfers to the token game |
| `Strips11/Acyclic.lean` | **unconditional polynomial class**: a rank that strictly decreases along every action and stays below `2n` bounds plans by `2n²` (`exists_plan_length_le_two_n_sq`, via the potential `pot` and `tgRun_length_le_pot`) |
| `Strips11/Residual.lean` | **the residual, formalised**: `minLen`, the reduced task `restrictTask`, the hypothesis `GR C` (existential form: "some goal literal can be deleted while shortening a shortest plan by at most `C·n`"), the deletion-chain proof `minLen_le_of_GR` (`minLen T ≤ C·n·|goal|`), and hence **`polyPlans_of_GR` : `GR C → PolyPlans`** and **`inNP_of_GR` : `GR C → InNP`** |
| `Strips11/Main.lean` | summary, trichotomy, contrapositive, axiom check |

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

Proved on paper (not yet formalised): fixed goal size `|G| = c` gives plans `O(n^c)`
(counting configurations with at most `c` tokens), in particular `|G| = 1` gives `2n+1`.

Not decided: whether `PolyPlans` holds, and whether plan existence is NP-complete or
PSPACE-hard.  `Strips11/Main.lean` records the trichotomy and the contrapositive.

**The residual.** Four swarm sessions reduced the question to: deleting one goal literal shortens
a shortest plan by at most `C·n` (`Witness.GR C`). Measured constants: the maximum deletion
increment is `10n−O(1)` on the engine family and `4n−3` on the twisted cycle, so `GR 11` holds on
all computed data and `GR 1,2,4,6` are false with explicit witnesses. `inNP_of_GR` makes the
implication machine-checked: **if `GR C` holds for any `C`, then STRIPS-1-1 is NP-complete.**

## Checking

```sh
cd lean && ./check.sh
```

This expects the prebuilt Mathlib on `LEAN_PATH` (as in the Open Math OS VM) and elaborates
the four files in order, producing `.olean` files next to them.
