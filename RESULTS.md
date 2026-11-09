# STRIPS-1-1: where the question stands (2026-11-05)

**The question.** STRIPS-1-1: `n` Boolean variables, every action has exactly one precondition
literal and one effect literal, both signs free. Is plan existence in NP? Equivalently (all
machine-checked): does every solvable `n`-variable task have a plan of polynomial length
(`PolyPlans`), polynomially many relocations (`PolyReloc`), or is the directed diameter of a
unary-STRIPS reachability set from `0^n` polynomial? It is open; NP-hardness is Bylander 1994, and
the state of the art (Edelkamp-Fink-Gregor-Jonsson-Nebel, arXiv:2602.08708, Feb 2026) says so
explicitly.

**Machine-checked base.** `lean/` — 182 modules, `cd lean && ./check.sh` builds all of them, then
`Union.lean` (all in one file) and `Audit.lean`. Every theorem depends only on
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`. `lean/STATUS.md` is the generated
inventory (every theorem, statement, axioms, corollary graph).  Gate at the last commit:
**5841 theorems, 0 non-standard axioms.**

> ## STATUS AS OF ADDENDUM 281 — **read this block first; every block below it is superseded**
>
> Gate at the last commit: **6928 theorems, 0 non-standard axioms** (only `propext`, `Classical.choice`,
> `Quot.sound`); `cd lean && ./check.sh` builds and audits everything. `HANDOFF.md` §48 addenda **197–281** are the
> authoritative narrative; **addendum 178** lists which earlier addenda are FALSE, and addenda 268–281 carry
> corrections to 266's own text (see "Corrections since 266" below).
>
> ### The question
> `PolyPlans` — does every solvable `n`-variable STRIPS-1-1 task have a polynomial-length plan? —
> **is still open. Not proved, not refuted.** Confirmed against the literature (arXiv:2602.08708, Feb 2026): "no
> proof of containment in NP nor for PSPACE-hardness". `PolyPlans` is equivalent to `∃ p, IsPoly p ∧ ShortRunBound p`
> (`SCCReduction`), i.e. to bounding one intra-`D`-SCC run of a justification chain, and the case reduces to a single
> strongly connected `D`.
>
> ### What is settled (machine-checked)
> * Acyclic `D`: `minLen ≤ tri(|effVars|) ≤ n(n−1)/2` (`ACap`), widened to `Dep'`-acyclicity (`SelfRank`); this
>   dominates the literature's acyclic `δ n²` for every `δ ≥ 1/2`. `CoreRank` adds a polynomial class with cyclic
>   `D`, **vacuous without unipolar variables** (`M4Table`).
> * **The two-goal law: `minLen (T n) = n(n+1)/2` for all `n ≥ 4`, hypothesis-free** (`TwoGoalLaw`), with
>   `T n` certified `OneClass` (`M7OC`) and cross-checked against kernel-evaluated distances at `n = 4..9`
>   (`TwoGoalFinite`). It refutes every *linear* run parameter; it is calibration, not resolution.
> * `T n` is **not** the class maximum: over goals of the same action set it is `tri(n) + n − 3` (`M5Far`).
> * Exact laws: `RingT` `n(n−1)/2`; `gateT` `L(L+3)/2 + L + [L even]`; `quadT`; `T n`; `P_n ≤ n(n+5)/2` with the
>   `−3/−7` form corroborated to `n = 20`.
> * **`KFlip`: `minLen ≤ n(n+3)/2` for a closed track with ANY sign vector and one gate, all init and goals — one
>   theorem containing `gateT` (`k = 0`) and `flipT` (`k = 1`), ATTAINED at even `n`** (`KFlip`). `flipT`, not
>   `gateT`, is the extremal closed track.
> * **THE `G`-GATE LAW, UNCONDITIONAL FOR EVERY GATE SET** (`GatingG`): a closed track with a nonempty set `G` of
>   gating positions has `minLen ≤ 2n + (n−|G|)(n−|G|+1)/2`. `G = 1` gives `n(n+3)/2` (so `KFlip`'s constant is an
>   instance), `G = 2` gives `n(n+1)/2 + 1` (so `Sharp6`'s `22` is an instance). **No `c2` hypothesis**, and the
>   formula is attained at all four machine-checked extremal points (`Closed14` 14, `N6` 27, `N8` 44, `Sharp6` 22).
>   Reusable core: `sum_wcnt_le_of_cheap` — a per-position write bound `≤ c` on `k` positions gives
>   `Σ wcnt ≤ c·n + (n−k)(n−k+1)/2` with **no hypothesis on the other `n−k`**. This supersedes the `c2`-per-run
>   conditional `TwoGate.minLen_le_two_gate_runs`; the **two-sided Lipschitz law** on functional edges
>   (`TwoGate.wcnt_succ_le_wcnt_add_one`) remains as a technique.
> * **`TOGGLE-1` IS A THEOREM** (`DelFirst`): in every shortest toggle play some site is used **at most once**, hence
>   **`minLen ≤ n(n+1)/2` for EVERY solvable all-bijective closed track, unconditionally** (`minLen_le_of_bij`,
>   three hypotheses). No `c2` route was needed: `delFirst` (delete the first occurrence of every site) twice is
>   legal, strictly shorter and returns to the same endpoint. Combinatorial core `prv_mem_take`: a repeated site has
>   its predecessor earlier in a legal play.
> * **The licence trichotomy** (`SingleEffect`): every closed-track edge is single-effect, transport (copy/flip) or
>   gate; every extremal family is transports + exactly one gate.
> * **`c2` machinery**: the chain reduction `minLen ≤ n·c + n(n−1)/2` (sharp at `c = 2`, giving `n(n+3)/2`);
>   `c2` proved for single-effect / single-pre / gating edges, and **`c = 1` now PROVED for the all-bijective case**
>   (`DelFirst`, above) — it had been verified to `n = 10` with one family open. `c = 1` for the whole class is
>   **machine-checked FALSE** (`C1Refute`).
> * **`CHIP-CYCLE` is TRUE with constant 0** (`M5Exact`, `exists_unused_site_of_shortest`, `chipCycle_true`): every
>   shortest chip play leaves a site **unused**, hypothesis-free, for every instance. And its failure to imply `c2`
>   is **machine-checked**: the defect map is 2-to-1, so the chip game is a gauge quotient of the toggle game, and
>   the toggle statement is only available in the *goal-set* form (`toggle_unused_site_of_goal`).
> * **The exact chip distance, packaged** (`M5Exact`): the minimum over profiles is attained
>   (`exists_shortest_play`, `chipLen_eq_min_pval`); reachability is exactly counting (`reachable_iff`:
>   `B` reachable from `A` iff `|A| − |B| = 2q`); and the `2m`-cycle halves are at distance exactly `m²`
>   (`chipLen_half_exact`). Calibration: the chip diameter is `Θ(n²)`, so this route cannot decide `PolyPlans`.
> * **The `δ`/levels route is REFUTED at constant 1** (`LevMech`, a machine-checked negative): `Path6` has
>   `n = 6`, `minLen = 39 > 36`, so **no shortest plan has at most `n` levels** (`not_levelBound_one`,
>   `path6_levels_ge_seven`). The mechanism itself is `π.length ≤ depth π · (n · levMult π)` with the **plan's**
>   multiplicity, not a function `δ(D)` of the action graph; and `polyPlans_of_levelBound` shows a level bound is
>   an intermediate form of the frontier, not a way around it.
>
> * **`CoreRank`'s containment table is COMPLETE** (`ResetRank`): for every `U`, `T n` fails `CoreRank`'s
>   hypothesis (`T_coreRank_excluded`, `n ≥ 4`) — the sixth family, and the only one for which
>   `class_collapses_of_all_bipolar` does not apply, since `T n` HAS a unipolar variable. The same file
>   generalises the framework: `π.length ≤ (q+1)·Σρ + q` for an ARBITRARY set `S` and an ARBITRARY rank `ρ` of
>   the blocked task (no acyclicity, no unipolarity), and states the structural negative that an acyclic rank on
>   `V∖S` **cannot** bound `S`-writes (only `2^|S|` per maximal run, and the number of runs is invisible to the
>   rank).
> * **Two widenings of the profile technology, both CLOSED with machine-checked scope statements.** `M4Lip`: the
>   two-sided Lipschitz law is edge-local (`SrcAt` + `FunSrc` + `u ≠ v`, no `ClosedTrack`/`NoGate`/`NoSelf`/`NoIdle`),
>   but `SrcAt` fails at 9 of the 10 `D`-edges of `T 5` and on `Sharp6` (the sharp two-gate instance) the reverse
>   half fails by 3 — so no one-sided control at gates can be sharp. `ProfileGen`: under a functional read→write map
>   a single `D`-SCC makes the variable set ONE orbit (`effMap_singleSCC_orbit`), i.e. a closed track up to
>   relabelling; and `no_length_bound_from_balance` says nothing derivable from the balance system alone bounds a
>   plan length above `n`.
> * **The deletion chain is FALSE for every constant** (`KShape`): `¬ GRne C` for every `C`, so
>   `polyPlans_of_GRne` / `inNP_of_GRne` are vacuous and `Grne2.lean`'s "needs `C ≥ 3`" is superseded.
>   At `T n` every goal deletion costs exactly `n(n−1)/2` (`deletion_increment`) and deleting `x(n/2)=1`
>   is FREE (`exists_free_deletion`) — one literal carries the whole quadratic cost. Every sub-quadratic
>   `GRpoly f` is false; any polynomial price proves `PolyPlans` (`polyPlans_of_GRpoly`).
> * **The runs problem IS the write-profile problem** (`Runs`): `#S-writes ≤ #runs·2^|S|`
>   (`card_filter_le_runs`), and at a FEEDBACK VERTEX "polynomially many runs" and `wcnt π v ≤ poly(n)`
>   are the same inequality (`runs_length_eq_wcnt` + `length_le_of_feedback_vertex`). All three candidate
>   run-classes fail, machine-checked (`Ex4.class_A_fails`: a 4-variable task where every shortest plan
>   has 2 runs; an unread `S` is just `ACap`; re-preparation is a tally).
> * **`hjust` is free on shortest plans** (`M4Audit.hjust_of_shortest`), hence `Path6`: EVERY shortest
>   plan has `depth ≥ 7` (`path6_every_shortest_ge_seven`), and `DelFirst`'s bound holds for every `n`
>   (`M4Audit.Boundary.minLen_le_of_bij_all`).
> * **The chip diameter is exactly `⌊n²/4⌋` for EVERY `n`** (`Quarter`: `chipLen_le_quarter` for every
>   pair, `m²` at `n = 2m`, `m(m+1)` at `n = 2m+1`) — the first exact all-`n` law for the chip game, and
>   it is proved, not computed. It does NOT transfer to the toggle game: `not_every_sheet_flip` (from
>   all-false/all-false no move is legal), so the sheet correction is only available where the flip
>   exists.
> * **NO constant write-profile bound on the general single-`D`-SCC class** (`ProfBound`):
>   `no_uniform_profile_constant` for `C ≤ 4` at `n = 6`, witnessed by `Path6`, where EVERY solving plan
>   writes EVERY variable ≥ 5 times (`wcnt_ge_five`). The technique is new and dual to everything else
>   in the tree: `wcnt_ge_of_pot`, a LOWER-bound potential (rises by ≤ 1 per write of `v`, 0 at the
>   goal). So a profile theorem for the frontier must be a growing bound.
> * **The all-bijective class maximum is `⌊n²/4⌋ + n`** — *computation only* (addendum 273): toggle diameter
>   `= chip diameter + sheet cost`, both computed exactly. So `DelFirst`'s proved `n(n+1)/2` is the best proved
>   constant but is loose by a factor approaching 2.
>
> ### Corrections since 266 (each costs a stale sentence somewhere below)
> * **268(6)**: `ChipExact` already had the flow-realisability upper half at HEAD; the packaging, not the half, was
>   missing (now in `M5Exact`).
> * **270 (C10)**: `chain_L_le_one` is **not a declaration** at HEAD — addendum 178 cited it; the instance is now
>   machine-checked for `M4VCP.V8` (`chain_le_one_V8`) and the class-level reading is **FALSE**
>   (`class_chain_claim_false`: a solvable value-conserving 3-variable task with copy pairs `0→1` and `1→2`).
> * **270 (C1)**: `GateFree`'s `NoIdle` hypothesis is unused (`no_idle_droppable`).
> * **270 (C3, C4, C5)**: `minLen_le_one_arc` is dominated by `SharpChain` and inapplicable at `Closed14`; the
>   "`G` gate edges" formula was docstring-only (now a theorem, `GatingG`); `check_one_gate` prints the ceiling, not
>   `gateT`'s values (25 vs 27 at `n = 6`), and `SharpChain`'s header overstates the `flipT` match at odd `n`.
> * **271(2)**: 269(3)'s "the only remaining conditional constant is the two-gate one" was false —
>   `M3Arc.minLen_le_two_gate` (two distinct gating positions) was already unconditional in the tree.
>
> ### A framing correction: what "extremal" means
> * **The exact class maximum at `n = 2, 3, 4` is `3, 7, 15 = 2ⁿ − 1`** (`ClassMax`), i.e. the trivial
>   counting bound is ATTAINED at `n ≤ 4` (`minLen_le_two_pow_sub_one` is the matching upper bound, and
>   `classMax_four` pairs it with an attaining task). `N4.T` has `minLen = 15`, beating every family at
>   `n = 4` (`Closed14` = 14, `RingMax.N4` = 12, `T 4` = 10); it is single-`D`-SCC and its shortest plan
>   is a Hamiltonian path through all 16 states.
> * So **`n(n+3)/2` is FALSE at `n = 4` as a statement about all tasks**, and the six extremal families
>   are **not** extremal at `n = 4`. Every "the extremal families" sentence needs the qualifier "for the
>   family ladder"; the class maximum is a different object. The closed-track laws (`KFlip`, `GatingG`,
>   `DelFirst`) are class laws and are untouched by this.
> * The exponential does **not** continue: `Path6`'s optimum is 39 at `n = 6`, and the certified `n = 5`
>   value is 24. The ladder `3, 7, 15, (24…31), 39` is consistent with the falling `minLen/n²` ratio.
>
> ### Where the difficulty is NOT — four independent arguments
> 1. **Containment** (`M4Table`): every structural polynomial class excludes every extremal family.
> 2. **Path multiplicity** (addendum 218): `δ ≤ 6` on every extremal family, exponential on the cheapest.
> 3. **Elimination** (`Elim`): backward elimination gives lower bounds only; goal costs do not add up.
> 4. **Counting** (`FloorSharp`): the parity floor has zero slack — no count-based threshold can widen it; only
>    shortest-ness can.
>
> ### Retracted — do not reinstate
> `p n ≥ (n−1)/2` → **`n−1`**. "`minLen ≤ C n²` ⟺ `p` bounded" → **false**; constant `p` forces linear plans. Engine
> law `L(L+1)/2 + 10⌈L/2⌉ + 5` → `L(L+1)/2 + 15 + 20⌊L/2⌋`. "Every extremal family has `|G| = n`" → false. "Every
> extremal family is bipolar" → false for `T n`. "`ring_class_law` is FALSE" → true, with a gate hypothesis. Half the
> last-write order is false (`LastOrder`). `2·minLen (gateT L) = L²+5L+[L even]` → **`+2[L even]`**. The chip game's
> constant is **0, not 2**. `Provenance.Shaped` is defective — use `Barrier.Shaped2`.
>
> ### Standing rules
> "Machine-checked" means a declaration in `lean/Strips11/` whose `#print axioms` the gate has seen. **Cite by
> qualified name and hypothesis count** — `#print axioms` cannot distinguish conditional from unconditional, and bare
> `tri` is ambiguous (`M4Gate.tri` vs `Quad.tri`). Check every range, count and closed form against the **file** and
> against all its values by substitution. Label computation as computation. **A file whose `namespace` is not inside
> `Strips11` breaks the audit gate silently** — check after every integration. **Read the findings of abandoned
> directions before closing a round**: they have carried three of the last four rounds. **A `ClosedTrack` bound is not
> a `PolyPlans` bound**, and every brief must say so first.


## What is proved

* Theorem A: plans = token-game runs, equal shortest lengths. The token game is pebble motion on the
  *literal digraph*, one pebble per variable, splits add a pebble at a free variable.
* `PolyPlans` iff `PolyReloc` iff poly diameter from `0^n` iff `PolyWrites` iff "some polynomial
  bounds the cheapest single goal-literal deletion" (`Marginal.lean`), and `PolyPlans => InNP`
  (`Cost.lean`), so any proof settles the complexity.
* Unconditional classes: ranked/acyclic (`2n^2`), copy-rank/acyclic relocation digraph (`4n^2+2n`),
  supply (`|G|`), same-value effects (`n`), fixed goal size (`(2n+1)^{|G|}`), `|G| <= 1` exactly `n`.
* Normal form: self-flips are eliminable preserving the exact optimum (`minLen_ext`), so
  "relocations = length" is available WLOG.

## What is refuted (each with a machine-checked witness)

| statement | why it is false |
|---|---|
| `HoleBound 1` (one-hole tasks have plans `<= n^2`) | a 6-variable task with `|G| = 5` has `minLen = 39 > 36` (`Path6.lean`); every integral constant is `>= 2`, and the certified lower bound on the constant is now `52/64 = 0.8125` (`Record52.lean`, n = 8, `|G| = 7`, `minLen = 52`) |
| `reloc <= n*|G|`, `n*|G|+n`, `n^2+2`, `n(n-1)`, `(|G|+1)n-3` | the same instance needs 39 relocations (`Path6`, `M8RelocRefute`) |
| `GRne 2` | engine `n = 7`, `|G| = 4`: every deletion saves `>= 18 > 14` (`Grne2.lean`) |
| `Witness.GR`, `Witness.Dichotomy`, `RepairBound`, `(KE)` goal-deletion, `RelocOneHole`, `RelocHoleSq` | unsatisfiable hypotheses (see `lean/STATUS.md` §3/§4); several were advertised as live targets and are now marked refuted. `RepairBound` fails because it demands progress from every *reachable* state, and reachable is not live (3-variable witness `T3`) |
| `reloc`-currency: every surviving constant form | `n|G|`, `n|G|+n`, `n^2`, `n^2+2`, `n(n-1)`, `(|G|+1)n-3` all refuted by the same 39-relocation instance |
| `Rounds.QuadWrites 2` (a plan writing each variable `<= 2n` times) | **FALSE** (addendum 132): some variable of the engine is written 15 times at `n=7` against `2n=14`; in fact `QuadWrites C -> 3 <= C`, and the per-variable maximum is `~4n-13` |
| "the extremal instance is in a known class" | the `n = 6` refuting instance admits no rank at all (`Path6Classes.lean`) |

## Growth of the maximum (exact BFS; the number to watch)

Maximum of `minLen` over **all** `n`-variable tasks: 3, 7, 15, 29, then **certified in Lean** 39
(n=6, `Path6`), **49** (n=7, `Path7`), **59** (n=8, `Cert8b`), **65** (n=9, `EngCert9`), and by exact BFS
**80** (n=10, the engine's action set with the farthest state as goal -- addendum 146), 96, 113, 131, 150
at n = 11..13.  So `(n^2+11n)/2` is attained to within 25 at every n.

Addendum 146 also shows the engine's even/odd `(n^2+11n-50)/2` vs `-70)/2` split is an artefact of
`engine.py`'s alternating goal: with the farthest state as goal the law is uniform `(n^2+11n-50)/2`, which
I verified for n = 6..13.

The engine family is an exact quadratic family: `minLen = (n^2+11n-50)/2` for odd `n` and
`(n^2+11n-70)/2` for even `n` (16, 38, 41, 65, 70, 96, 103, 131, ...), so `minLen/n^2 -> 1/2` **from
above**.  A one-way track contributes at most `n^2/2`: on an acyclic read-to-write-functional set `C`,
`sum_C W <= |C|(|C|+1)/2`, and the engine saturates it -- so anything above quadratic needs a CYCLIC set
written super-linearly often.  The ratio `L/n^2` is 1.08, 1.00, 0.92 at n = 6,7,8 -- quadratic, with no upward bend.
Coverage of the cube: 100% (n=4), 62%, 34%, 20%, 12%, 7% -- but note the certified n = 8 record (`Path8`, 52) reaches
ALL 256 states, so the near-Hamiltonian picture is a small-n artefact (addendum 81). No super-quadratic instance exists anywhere in the search space
explored, and every mechanism that could give one is closed:

* alphabet: `k`-ary gives `Kn^2/2`, one-hot compilation gives `N^2/(2K)` — sub-quadratic (m10);
* doubling by break-and-repair: the repair cost cancels identically, so the plan makes the literal
  last (HANDOFF addendum 67);
* per-(literal,variable) / free-witness counting: the extremal plan has FREE = 0 (m10, verified);
* freezing/peeling: the order-free normal form is false on a 3-step witness, and every solving plan
  of the `n=6` record has a last-write phase `>= 25 = 4.17n` (m6, verified);
* functional and 2-regular literal digraphs: 17 and 27 at `n = 6` against the record 39.

## The one missing lemma, in five currencies (all machine-checked equivalences)

Every one of these is *equivalent* to `PolyPlans`, so a proof of any one of them settles the question:

| currency | quantity to bound polynomially | where |
|---|---|---|
| length | `|pi|` | `Witness.PolyPlans` |
| excess | `|pi| - |pairsAll|` = returning moves - start tokens | `Relax.polyPlans_iff_excessPoly` |
| repeats | `#REPEATS` = steps re-entering an occupied (token,var) pair | `ExcDecomp.polyPlans_iff_repeatBound` |
| waste | `sum_v waste(v)` = writes that do not fix `v` to a reference value | `Waste.polyPlans_iff_polyWaste` |
| good repair | `M_good`: steps to improve one wrong goal literal, staying on a solving path | `RepairGood.polyPlans_of_repairGood` |

The last is the most promising: its hypothesis is *satisfiable* on every instance in the tree, *local*
(one state, one short plan) and *measured* -- `M_good = 5.17n, 5.00n, 3.88n, 5.38n, 5.88n` on
`Path6/Path7/Path8/Cert8b/Record52`, `2n+9` on the engine, and `<= 1.5n` with zero failures over 857
random solvable tasks (addendum 121).  The excess constant and the `M_good` constant are the same number,
**6 per goal literal**, two independent parameterisations agreeing -- the strongest numerical signal in
the project.

## Three parameterised bounds, one picture (addenda 113/114/118)

`minLen` is polynomial whenever any one of these holds:

| parameter | bound | extremal instances have |
|---|---|---|
| `k` = #bipolar variables (writable both ways) | `minLen <= (n+1) 2^k` | `k = n-1` or `n` |
| `c*` = largest SCC class of the literal digraph | `minLen <= (2n^2+n+1)(K 2^c* + 1)` | `c* = n` (Path6), `5` (engine) |
| guard signs all mixed? | `minLen <= 2^k (2n+1)` | maximally mixed |

And two exact instances that show the difficulty is **not** indexed by the number of goal literals:
`Path6`-style records with `|G| = 5`/`7`, and `Strips11/TwoGoal8.lean` -- **two** goal literals with
`minLen = 25 > 3n` at `n = 8`.

So a counterexample needs `omega(log n)` bipolar variables, a large SCC class, and mostly sign-mixed
guards -- the hard instances must be maximally flexible-looking, which every record is.  The engine is
covered unconditionally by the middle row (`c* = 5`).

## The certificate branch is closed (addendum 117)

For every certificate notion proposed here, certificate length = plan length or worse: a chain of
subcubes has `minLen_eq_certMinLen` exactly; a compressed programme `A.B^k.C` is no weaker than a plan;
a generator-list/`SLP` certificate cannot leave the set it is valid on; an inductive invariant is
exponentially large.  So "short plans OR short certificates" is one question, not two.

## Where a counterexample would have to live (addendum 114)

Two variables are equivalent if some SCC of the literal digraph contains literals of both; `K` = the
number of classes, `c*` = the largest class.  **PROSE** (verified by re-simulating the transformed plan on
`Path6`, the engine `L = 1..5` and 3565 random tasks -- NOT machine-checked; see addendum 125):

    minLen <= (2n^2 + n + 1) * (K * 2^c* + 1),

so **`PolyPlans` would hold whenever `c* = O(log n)`**, and a counterexample needs `c* = omega(log n)`:
the difficulty must sit in **one growing SCC**.  It would cover the engine family (`c* = 5`, `K = L+1`,
`minLen = O(n^3)`) and leave `Path6` (`c* = 6 = n`) outside -- as it must be.  Only the commutation
lemmas are machine-checked (`Strips11/CoreComm.lean`: `Indep`, `step_comm`, `run_swap`, `valid_swap`,
`solves_swap`); the counting and the regrouping are prose, and **the window bound is the one proof
obligation left** to make the theorem machine-checked.

## The engine is fully explained, at every n, machine-checked (addendum 128)

`Strips11/EngineFamily.lean` gives, for the engine on `n = 5 + L` variables and EVERY `L >= 1`, an explicit
block-structured plan with `2|plan| = n^2 + 11n - 50` (n odd) / `n^2 + 11n - 70` (n even) — a machine-checked
upper bound for all `n`, matching the BFS optimum for `n = 6..14`.  The mechanism:

    hub   = 15 + 20 floor(L/2) = Theta(n)     (the CYCLIC core)
    track = L(L-1)/2           = Theta(n^2)   (the acyclic triangular cap, SATURATED)

so **the engine is quadratic purely through a fill-once acyclic shift register**.  The only quadratic
mechanism not yet exhibited is a *re-filled* one, i.e. a cyclic core traversed `omega(n)` times; and
`Strips11/ChainNoWaste.lean` shows that forced traversals are `O(n)` on every instance known (the engine's
2-cycle is used `~n/2` times; the records use no arc more than 5 times).

## Two new sufficient targets, independent of each other (addenda 133, 135, 137)

**(i) `QuadWrites C`** (`Rounds.polyPlans_of_quadWrites`): every solvable task has a plan writing each
variable at most `C n` times, then `minLen <= C n^2`.  Needs `C >= 4` (machine-checked refutation of
`C = 2`; `C = 3` fails from `n = 14`), and `C = 4` holds on the engine, where the per-variable maximum is
exactly `4n - 13`.

**(ii) `DepthBound`** (`Strips11/Justify.lean`, addendum 143): let `d_min(T)` be the minimum, over
**shortest** plans, of the plan's *justification depth*.  Every non-last write of a variable on a shortest
plan is witnessed by a read of it before the next write (delete the pair otherwise), so the steps split
into justification paths and `minLen <= n * d_min`; and `d_min <= minLen` trivially.  Hence
`PolyPlans <=> d_min <= poly(n)` -- an **equivalent currency**, and `inNP_of_depthBound` is machine-checked.
**The statement must be over shortest plans**: "some plan with small depth" is void, since the 1-variable
task has plans of every length with depth 0 (addendum 147).  Measured `d_min`: records `<= 3.25 n`; the
engine `1.17, 2.14, ... 3.33`; but a hub-cycle family (a `2k`-literal cycle ticked by a one-way chain of
length `L`) has depth `k(L+1)`, i.e. `Theta(n^2)` at `k = L = n/2` -- so no *constant* `C` is expected, and
`depth <= poly(n)` is the live target (`minLen <= n * depth` then gives `O(n^3)`).

The two targets are **logically independent**: the *negating ring* (`x_i = b -> x_{i+1} := 1-b` around a
cycle) has depth `Theta(n)` with every write count `<= 5`, while the engine has both large.  Neither
implies the other, and either settles the question.

## The highest known lower bound for a family (addendum 148)

`Strips11/QuadFamily.lean`, machine-checked for EVERY `n >= 2`:

    (n - 2)(n - 1) / 2   <=   minLen (quadT n)   <=   n (n + 1) / 2

(alternating goal on the first `n-1` variables driven by a one-way shift register; the lower bound is a
run-boundary potential that rises at most one per step).  Plus `quad_no_linear_bound`: for every `C` some
`n` has every solving plan longer than `C n`.  So `Theta(n^2)` with leading constant `1/2` is proved from
both sides, for all `n`, on a family solvable for every `n`.

Highest exact values (BFS, hence lower bounds at those `n`): the engine with the farthest-state goal gives
`(n^2+11n-50)/2` for `n = 6..20` -- **285 at `n = 20`**, growth `n^2/2 + 5.5n - 25`; `P_n` gives
`n^2/2 + 2.5n - O(1)` up to `n = 16`.  Highest Lean-certified value: **65 at `n = 9`** (`EngCert9`).
Literature: 29 at `n = 5`, 39 at `n = 6` optimal by SAT; `>= 50` at `n = 7`.

## The sharpened target: `minLen <= n^2/2 + C n` (addendum 126)

Every exact value known satisfies `minLen <= n^2/2 + 5.5 n`, and **all three known quadratic mechanisms
have leading constant exactly 1/2**:

| mechanism | exact law | where |
|---|---|---|
| one-way track (engine) | `n^2/2 + 5.5n - O(1)` | `n <= 22`, certified at `n = 9` (`EngCert9`) |
| single SCC (`P_n`, `K=1`, `c*=n`, `B=0`) | `n^2/2 + 2.5n - 3` (even) / `- 7` (odd) | BFS `n <= 16`, certified at `n = 7` |
| the ladder `seed6..seed10` | `minLen - n^2/2` in `[18,22]` | exact search |

So `minLen <= n(n+1)/2 + O(n)` is the sharp form of the question -- equivalently *the average number of
writes per variable is at most `n/2 + C`* -- and it implies `PolyPlans` at once.  A counterexample would
have to break the `1/2` leading constant, which no construction here has approached.  The engine's
quadratic cost is **entirely boundary** (`B = L(L+1)/2 + O(L)`, `I = O(n)`), so it probes nothing of the
open case; the single-SCC family is the mechanism that is genuinely intra-SCC, and it is also quadratic.

## Necessary conditions for a counterexample (the list so far)

A counterexample family to `PolyPlans` must have, simultaneously:

1. `omega(log n)` **bipolar** variables, i.e. writable both ways (add. 118);
2. a **large SCC class** `c* = omega(log n)` of the literal digraph (add. 114);
3. `omega(log n)` variables **outside any no-entry core** (add. 141);
4. a **single big cycle with a full copy core** (add. 141);
5. `omega(log n)` variables that are **both read and bipolar** — the *kernel* (add. 153), whose size `k`
   gives `minLen <= (n-k+1) 2^k`.

Every record satisfies all five; the engine violates 4 (its copy core is 5), which is why it is covered by
`CopyCore`.  Each condition comes with a machine-checked class on its complement.

## The A/C trade-off — the shape of the sharp bound (addendum 150)

Let `D` be the read→write dependency digraph (edge `v → w` when an action reads `v` and writes `w`), split
the variables into `A` (outside cyclic `D`-SCCs) and `C`, and the length into `L = L_A + L_C`.  Measured on
the engine `n = 6..21`, all five records and 1143 random tasks:

* `L_A <= n_A(n_A+1)/2` **always**, and the engine **saturates** it (its track is exactly `L(L+1)/2`);
* `L_A = 0` on every record — `Path6`, `Path7`, `Cert8b`, `Record52`, `SCC8` have every variable in a
  cyclic `D`-SCC — yet their lengths are only `6.5n`–`7.4n`: the whole length is cyclic and linear;
* a hub of `k` variables lapped `L` times costs `~kL`, so with `k + L = n` the total is `~kL + L^2/2`, whose
  maximum over the split is `n^2/2` (at `L = n`).  So `L_C` is **not** `O(n)` in general.

So the sharp conjecture was proposed as a **trade-off**:

    L  <=  n_A (n_A + 1)/2  +  n_C * laps ,      n_A + n_C = n,

which would give `PolyPlans` as soon as `laps <= poly(n)`.  **THE TRADE-OFF IS FALSE (addendum 154).**  The
closed-track ring (`minLen = (n^2 - 11n + 60)/2`) has `n_A = 0`, `n_C = n` and `laps = 4` on shortest plans,
so (AC) reads `n^2/2 - 5.5n + 30 <= 4n` and fails for every `n >= 16` (equality at `n = 15`); and a
4-variable negating ring has `minLen = 2`, `n_A = 0`, `laps = 0`, so (AC) gives the cyclic half *zero*
budget.  Machine-checked: `Strips11.M5Refute.ac_tradeoff_false` (`lean/Strips11/ACRefute.lean`) plus
`minLen_T4`, `every_var_on_cycle`, `laps_plan4`.  The reason: `laps` counts repeats along **one** chain of
the justification forest and cannot see that the cyclic core was traversed again — the ring's quadratic
length is spread over `n` short chains.  (Consistent with addendum 151: a lap bound is *equivalent* to
`PolyPlans`, so it is not a sub-goal either.)

What survives: `L_A <= n_A(n_A+1)/2` (saturated with equality by the engine at every `n = 6..29`, where
`n_A = n - 5`, `L_A = tri(n_A)`, `L_C = 10n - 35`), and the trivial `L_C <= n_C * W_max`.  The arithmetic
`sharp_bound_of_write_bound` turns those plus `2W <= n` into `2L <= n(n+1)` — but `2W <= n` is **false** on
every recorded family (engine `W_max = 4n - 13`), so that is a conditional, not a characterisation, and a
bound on `W_max` is *strictly stronger* than `PolyPlans`.  The live necessary condition is `W_max = ω(n)`
for a super-quadratic `L`, since `L = sum_v W_v <= n * W_max` — again an equivalent form, not a sub-goal.

## What is left

The upper bound, and only the mirror mechanism with many tokens.

**CORRECTION (addendum 102).**  The old sentence here -- "the token game contains general directed
pebble motion, so `PolyPlans` would settle the small-solution hypothesis for general diMAPF, which is
itself open" -- was **false**, on both halves, and m6 supplied the sources.  Nebel, *The Small
Solution Hypothesis for MAPF on Strongly Connected Directed Graphs Is True* (ICAPS 2023,
arXiv:2210.04590): Theorem 18 proves the hypothesis for strongly connected digraphs, the passage
after his Hypothesis 1 carries it to arbitrary digraphs by condensation, and Theorem 19 states that
diMAPF is NP-complete.  NP membership *is* the small-solution statement, so **every solvable diMAPF
instance has a polynomial-length plan -- published, not open.**  The implication `PolyPlans ⇒ diMAPF
poly` is therefore vacuous as evidence, and the converse fails because the token game is diMAPF minus
the condition "at most one literal per variable is occupied", with a gap of Theta(n) (relaxed optimum
`|G|` against 39 at `Path6`).  Nothing about this question is inherited from diMAPF, in either
direction.

**The target, in its sharpest form** (`Strips11/ExcessLocal.lean`, machine-checked):
`excess = #(returning moves) - #(start tokens)`, where a *returning move* is a token moving into a
variable it has already occupied (splits never repeat, so every repeat step is a move).  Hence
`PolyExc C` is exactly "every solvable task has a legal run whose number of returning moves is at most
`#(start tokens) + C n`" (`polyExc_iff_repeat`) -- a per-step counting question.  The original form,
`PolyExc C` (`Strips11/Laps.lean`): every solvable `n`-variable task has a legal
labelled token-game run with `length <= (distinct (token,variable) incidences) + 6n`.  Machine-checked:
`polyPlans_of_polyExc` (giving `p n = n^2 + 6n`) and `inNP_of_polyExc`.  The constant is **sharp**
(the engine family's excess is `6n-28`/`6n-34` as a minimum over *all* plans, exhaustively at
n = 6,7,8 by three independent implementations, and by a theorem for the whole hub+track class:
min excess `= rho_H * L + O(1)` with `rho_H = 6` for the engine -- addendum 107; attained at `n = 7`
by a Lean-certified run, `Strips11/Engine7.lean`):
the engine family has `excess = 6n - 28` (n odd) / `6n - 34` (n even), exact for n = 6..17, so
`excess/n -> 6` and no smaller constant works.

**CORRECTION (addenda 97/99, machine-checked, `Strips11/RegUnique.lean`).**  There is no "regression
decomposition" to minimise.  A legal labelled step is determined by its action and its *conclusion*
(a move leaves the precondition's variable free, a split leaves it occupied), so peeling a run from
its end shows: **for a fixed action list and a fixed end configuration there is at most one legal
labelled run** (`run_unique`), and it has a determined split count, length and incidence count
(`no_decomposition_space`, `excess_determined`).  Since `IsGoal T P` pins `P` to `goalCfg T` -- the
configuration of the goal literals and nothing else -- `PolyExc C` quantifies over **plans only**:
every solvable `n`-variable task has a plan `pi` whose regression run from `goalCfg T` satisfies
`length <= |pairsAll| + C n`.  Hence addendum 92's "(Reg-min) the regression minimises the number of
SPLITs" was an optimisation over a subsingleton, and the searches behind addenda 88/92/95 enumerated
runs that were not legal (they regressed from the full final state, not from `goalCfg`; m4 traced
addendum 88's `26` to exactly that).

The constant 6 is nevertheless a **genuine lower bound**.  A longer plan *can* beat a shortest one in
general (first witness at `n = 5`, addendum 100), so a proof of `PolyExc` may use a longer plan; but
for the engine family the excess is `6n - 28` / `6n - 34` as a minimum over **all** legal labelled
runs, all initial configurations and all lengths (addendum 101: an exact labelled hub automaton,
1.2M states at `n = 6`, with the projection lemma in both directions; `C = 5` fails from `n = 29`).
A refutation of `PolyExc 6` therefore needs a **lock of length `>= 7`**, not a longer chain: splits
are free in this currency, so chains never cost.

Older, weaker targets, kept for the record: **(R')** `laps <= sum_v D_v + n` (every repeat entry charged to a first entry, up to `n` slack).
Note: (R') gives `L <= 2n|G| + n <= 2n^2 + n` -- HoleBound-2 strength, NOT `n|G|+n`; the form without
the slack, `laps <= sum_v D_v`, is **FALSE** (n = 6 witness, laps 20 against 19 first entries,
`HANDOFF` addendum 76), and `L <= n|G|+n` is itself false (`Path6`: 39 > 36); **(C)** the capacity-2 to capacity-1
conversion (every relaxed run of length m yields an honest run of length `<= q(n,m)`);
`HoleBoundExists` (`exists C`, `minLen <= C n^2` on one hole); `RelocBoundSharp`
(`reloc <= n(|G|+2)`); `QuadWrites 2`; `RepairBoundLive` with any polynomial; and `GRne C` for a
large enough constant.
