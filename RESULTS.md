# STRIPS-1-1: where the question stands (2026-11-05)

**The question.** STRIPS-1-1: `n` Boolean variables, every action has exactly one precondition
literal and one effect literal, both signs free. Is plan existence in NP? Equivalently (all
machine-checked): does every solvable `n`-variable task have a plan of polynomial length
(`PolyPlans`), polynomially many relocations (`PolyReloc`), or is the directed diameter of a
unary-STRIPS reachability set from `0^n` polynomial? It is open; NP-hardness is Bylander 1994, and
the state of the art (Edelkamp-Fink-Gregor-Jonsson-Nebel, arXiv:2602.08708, Feb 2026) says so
explicitly.

**Machine-checked base.** `lean/` — `cd lean && ./check.sh` builds every module in computed
dependency order, then `Union.lean` (all of them at once) and `Audit.lean`. Every theorem depends only
on `propext`, `Classical.choice`, `Quot.sound`; no `sorry`. `lean/STATUS.md` is the generated
inventory (every theorem, statement, axioms, corollary graph). Gate at the current commit
`97c8a5e`: **7419 theorems, 0 non-standard axioms.** Do not trust a recorded count — measure it
(`python3 lean/tools/theorems.py Strips11 | wc -l`); this number has moved twenty times.

> ## STATUS AS OF ADDENDUM 297 — **read this block first; every block below it is superseded**
>
> Gate at the last commit: **7419 theorems, 0 non-standard axioms** (only `propext`, `Classical.choice`,
> `Quot.sound`); `cd lean && ./check.sh` builds and audits everything. `HANDOFF.md` §48 addenda
> **197–297** are the authoritative narrative; **addendum 178** lists which earlier addenda are FALSE;
> **193** carries the standing rules; **268–297** carry corrections to the text of 266 and of each other
> (a correction against the record outranks any new result).
>
> ### The question
> `PolyPlans` — does every solvable `n`-variable STRIPS-1-1 task have a polynomial-length plan? — **is still
> open. Not proved, not refuted.** The literature agrees (arXiv:2602.08708, Feb 2026): no proof of
> containment in NP and none of PSPACE-hardness. No polynomial plan bound, no counterexample.
>
> ### Both remaining questions are per-variable counting statements (the shape of the last five rounds)
> The campaign has narrowed to two statements about **how often a single variable moves**. Neither is proved.
>
> **(I) `PolyPlans` ⟺ `max_v wcnt ≤ 4n`** on shortest plans of `NoSelf` tasks. Since `Σ_v wcnt π v = |π|`,
> a bound on one variable's write count is a length bound rescaled by `n`
> (`FlipProfile.profile_imp_length : (∀ v, wcnt π v ≤ p) → minLen ≤ n·p`). The constant cannot be lowered:
> the farthest-goal engine's exact profile is `(n−4, 2n−7, 2n−7, n−4, 4n−13, n−5, …, 1)`, so
> `max_v wcnt = 4n − 13` on that family. `P2n` (`≤ 2n`) is **FALSE**, refuted three independent ways at
> `n = 7` (`M3Eng7`, `P2nRefute`, and a third member-verified copy); at `n = 6` it is *attained*
> (`N6Attains.two_n_attained_at_six`), so the crossing is bracketed. `M3Eng7.T_minLen : minLen T = 38` is
> the first machine-checked **optimality** for the engine. Profile ladder (corrected in 295):
> **`2, 3, 5, 9, 12` at `n = 2..6`**; worst observed ratio `max_v wcnt / n` is **3.0**.
> Known structure: `wcnt π v ≤ |π| + 1 − #(distinct v-erased projections)`, hypothesis-free
> (`M4Profile.wcnt_le_length_sub_card`); `2·wcnt ≤ |π|+1` (`FlipProfile.two_mul_wcnt_le`); `wcnt ≤ 2^{n−1}`
> (`FlipProfile.wcnt_le_two_pow_sub_one`); and from 297 the **sandwich** `wcnt ≤ #doubled ≤ #keys`, which
> **proves the mirror route dead** — bounding the projection count cannot yield any `c·n` bound with
> `c ≤ 4`. `M3Rep.profile_four_n_of_minLen` reduces (I) to **tasks with `8n ≤ minLen`**: it is automatic
> below that. The exact interface a proof must fill is `M3Rep.minLen_le_of_repeats :
> (∀ v, |π|+1 − #projKeys v ≤ c) → minLen ≤ n·c`, whose `c = 4n` instance gives `minLen ≤ 4n²`.
>
> **(II) `minLen = 2ⁿ − 1` is unattainable for every `n ≥ 5`** — the trivial diameter bound is the
> conjecture's target, and it is **attained only at `n ≤ 4`** (addendum 281, machine-checked:
> the exact class maximum at `n ≤ 4` is `2ⁿ − 1`). `HamCrit.exists_minLen_top_iff` makes this a
> **Hamiltonian-path criterion, both directions**, so the `n = 5, 6, 7` exhaustive negatives are citable
> (`minLen_ne_top_of_no_geodesicEnum`: 703 646 / 11 518 417 / 193 746 932 nodes). Since `K·n ≥ 2ⁿ − 1`
> fails for `n ≥ 7` once `K ≤ 18`, (II) follows from: **each variable flips at most 18 times in a geodesic
> Hamiltonian enumeration** — computed 7 for `n ≤ 22` (392 967 007 nodes at `n = 22`), unproved. Guard
> counting on this route is **PROVED vacuous** (`M8Concentration`, addendum 296).
>
> ### The reduction, and it is the campaign's main structural gain
> **`PolyPlans` ⟺ the directed diameter of a machine-checked digraph on `2ⁿ` states is `poly(n)`.**
> `BlockDict.blocked_iff_vars` + `exists_task_digraph`: a toggle `v := c` is enabled at `S` iff `S` lies
> outside the subcube blocked by the action's precondition literals. **CORRECTION 289: the correspondence
> is an INCLUSION, not an interchange** — `exists_no_cfg_dictionary` exhibits a task whose effect literal is
> enabled everywhere and which is therefore not a `Cfg` image, since a `Cfg` is a *consistent partial
> assignment*. The exact criterion is `exists_blocking_cfg_iff_disjoint`, and the proposed repair is
> **FALSE** (`cfgify_is_not_monotone`: dropping the duplicated polarity can drop `minLen` from 1 to 0). The
> dictionary is sound for witnesses, not for negatives.
> `M6SelfFree.classMax_at_zero` is the **search-space theorem**: the class maximum over all tasks equals the
> maximum over **action sets alone**, at `init = 0ⁿ`, total goal. **Gauge trap, record it beside every
> normalisation: `ecc(0ⁿ)` is not gauge-invariant** — quotient by the gauge, OR pin `init = 0ⁿ`, never both.
>
> ### What is settled (machine-checked, all axiom-clean)
> * **The two-goal law is now a DECLARATION, not a composite**: `M2B.two_goal_law :
>   minLen (T n) = n(n+1)/2` for every `n ≥ 4`, and `M2B.tail_law : minLen (Tail n) = n(n−1)/2`,
>   both with no hypothesis beyond `n ≥ 4`. This **supersedes the older record entries that describe it as
>   assembled-but-undeclared**; it refutes every *linear* run parameter and is calibration, not resolution
>   (a quadratic lower bound is consistent with `PolyPlans` being true).
> * Acyclic `D`: `minLen ≤ tri(|effVars|) ≤ n(n−1)/2` (`ACap`), four independent proofs; widened to
>   `Dep'`-acyclicity (`SelfRank`). `CoreRank` adds a polynomial class with cyclic `D` but is **vacuous
>   without unipolar variables** (`M4Table`), and `T_coreRule_excluded` shows no `U` works on `T n`.
> * Exact laws: `T n`/`Tail n` (all `n ≥ 4`); `RingT` `n(n−1)/2`; `gateT` `L(L+3)/2 + L + [L even]`;
>   `quadT`; `KFlip`; the `G`-gate law; `P_n` at `n = 8, 9, 10` only (**no all-`n` theorem**); the chip
>   diameter `⌊n²/4⌋` for every `n` (addendum 278).
> * **A new LINEAR class `Mix`** (`M4Profile.minLen_le_of_mix`, addendum 293): `∀ v`, either nothing reads
>   `v` or every writer of `v` writes the same value ⟹ `minLen ≤ n`. Strictly contains `NoCross` and
>   `DetEffect.EffectsDetermined`. Linear classes never settle the question but they are what a proof would
>   extend.
> * **Two-goal bound `minLen ≤ 2n² + 2n + 1`** (`M2TwoGoal.minLen_le_two_goal`), improved from `4n²+4n+1`
>   because a token-game configuration is a **partial assignment**, so the count is `Σ_{k ≤ c} C(2n,k)`
>   rather than `(2n+1)^c`. The general goal-card bound is `M2TwoGoal.minLen_le_goal_card :
>   minLen T ≤ Σ_{k ∈ range (|G|+1)} C(2n,k) = Σ_{k ≤ |G|} C(2n,k)`. **It improves on `(2n+1)^|G|` only
>   for `|G| ≥ 2`** — at `|G| = 1` the two are EQUAL (`M6Audit.one_goal_no_gain`) and at `|G| = 0` the
>   choose-sum is worse, so the earlier phrasing "strictly smaller at every `c`" / "improved at every
>   goal size" (addenda 291(1), 300) is **false at `|G| ≤ 1`**; corrected in addendum 306.
> * Class maxima at small `n`: `3, 7, 15, 29` at `n = 2,3,4,5`, all four machine-checked (`29` needs
>   `M5Cert.T_minLen` plus three independent exclusions of 30). `OneClass` ladder `29, 39, 49, 59, 62, 77`
>   at `n = 5..10`.
> * **The literature ladder, checked against arXiv:2602.08708v1 itself**: `n = 5` — 29 is optimal
>   (computer-assisted); `n = 6` — 39, with a SAT proof that no longer shortest plan exists (≈2 weeks on
>   one core, no DRAT check reported here); **`n = 7` — 50 actions found, no matching upper bound**, which
>   is **above the tree's record of 49**. So the class-maximum ladder is `3, 7, 15, 29, 39, ≥50` at
>   `n = 2..7`, and **`n = 7` is the live gap: the tree does not contain the 50-action instance.** The
>   `OneClass` ladder's 59 at `n = 8` is a different quantity (one `D`-class), not a class maximum.
>   The paper's own "LLM generated proof attempt" of a polynomial bound is **disowned by its authors**
>   ("not convinced that its proof is complete") and is not citable; the record's target (I) is the same
>   statement their appendix attempt runs through.
> * **A real restriction, not a normalisation** (addendum 288): one action per effect literal gives class
>   maxima `3, 6, 14, 24` at `n = 2..5` against the general `3, 7, 15, 29`. Every brief must say which
>   convention it is in.
>
> ### Corrections carried by 282–297, in one place
> * 287: the `n = 5` class maximum is **29**, not 24 (the tree had it first).
> * 286 → 295: the profile ladder is **`2, 3, 5, 9, 12`**, not `2, 3, 5, 7, 10`; the `n = 5` rung is 9.
> * 294 → 295: `4n − 13` is the **engine's** exact profile over all its shortest plans, **not the class
>   maximum** — at `n = 8` the class reaches 19 where `4n − 17 = 15`. What survives is only
>   "`c ≥ 4` is necessary".
> * 289: the dictionary is an inclusion, not an interchange; its repair is false.
> * 293: `minLen ≤ n²/2 + 3n` is false (93.5 < 96 at `n = 11`) — read it as "the constant 3 is refuted at
>   `n = 11`", not as a lower bound.
> * 278/297: **a `ClosedTrack` or single-family bound is not a `PolyPlans` bound.** Every extremal family
>   here is a family law; none is a class law.
>
> ### What is left, stated honestly
> One research problem, in two equivalent-counting forms. (I) is the main line and every round since
> twenty-one has been a reduction of it; (II) is the independent family question. Neither has a proof
> sketch that survives. No equivalent form of `PolyPlans` may be added — seventeen exist, and
> `polyPlans_iff_profile` is a **rescaling**, not an eighteenth (addendum 286).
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
| excess | `|pi| - |pairsAll|` = returning moves - start tokens | `M4Relax.polyPlans_iff_excessPoly` |
| repeats | `#REPEATS` = steps re-entering an occupied (token,var) pair | `M2Exc.polyPlans_iff_repeatBound` |
| waste | `sum_v waste(v)` = writes that do not fix `v` to a reference value | `M3Waste.polyPlans_iff_polyWaste` |
| good repair | `M_good`: steps to improve one wrong goal literal, staying on a solving path | `Witness.polyPlans_of_repairGood` |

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
