# STRIPS-1-1: what works, what does not, and where a proof has to live

Written after ~200 judged reports across nine swarms and this session's own work.  Everything
marked "killed by" has a machine-checked or exactly-computed witness; see `HANDOFF.md` addenda
62-83 and `lean/STATUS.md`.

## 1. What actually works

* **The token game (Theorem A).** Plans are exactly pebble-motion runs on the literal digraph, with
  equal shortest lengths.  Every result in the tree is a corollary of working in that language.  It
  is the only representation change that has ever paid.
* **Exact-optimum certificates.** A `rho` table (exact distance of all `2^n` states to the goal set)
  plus an explicit plan proves `minLen T = L` by `decide`.  This is what turned the record from
  folklore into numbers (39, 49, 59, 51, 52) and it is cheap: minutes per instance up to `n = 9`.
* **Reductions in the right currency.** `PolyPlans <=> PolyReloc <=> PolyWrites <=> exists poly GRpoly
  <=> poly diameter from 0^n`.  The relocation currency is the one the extremal data actually speak.
* **Measurements that localise.** The lap/token accounting (`L - sum_v D_v`), the phase caps
  (`>= 4.17 n` at the n=6 record), the twin gap (relaxation 6 vs honest 39), the free/mirror split
  (FREE = 0 at the extremum).  Each of these killed a route *with a number*, which is worth more
  than a proof sketch.
* **The right search neighbourhoods.** Toggling actions from a cold start; REWIRING one field of one
  active action when refining a good seed (m3: 51 -> 52 at n=8 in 200 s, 54 at n=9); simulated
  annealing seeded from the previous dimension's winner (monotone ladders).

## 2. What does not work, and the datum that kills it

| route | killed by |
|---|---|
| per-token charging | 2 root tokens carry 65 steps (engine n=9) |
| per-(token, literal) constants | multiplicity 3 at n=6; FREE = 0 at the extremum |
| per-goal-literal charging | 65 > 7*9 |
| "walks are simple" | engine n=6 needs a 3rd visit |
| "each emission must cost" | a legal 5-emission run of the engine hub has cost 0 (`free_phase.txt`); the 12-per-2-emissions is the price of GOAL COMPATIBILITY, not of emitting |
| "lengthening a chain adds excess" | a SPLIT child has an empty visited-set, so a walk of length <= m from it is free: chains never cost, only cycles do |
| ranks / additive potentials <= 2n | certify <= 2n against a truth of ~0.8 n^2 |
| acyclic literal digraph (ranked class) | 2n^2 bound, but the extremal admits NO rank (`Path6Classes`) |
| copy-rank / acyclic relocation digraph | same instance is outside it |
| functional or 2-regular literal digraphs | 17 and 27 at n=6 against the record 39 |
| Hamiltonian / 2^n - 1 picture | attained only for n <= 4; at n=8 the record reaches ALL 256 states |
| "the extremal is a long path" | true at n = 5,6 only (addendum 81) |
| path doubling / amplification | no vertex of an induced path of length >= 2 has a private literal |
| break-and-repair doubling | the repair cost cancels identically against the G-g plan |
| MAPF / pebble-motion transfer | relaxation solves Path6 in 6 where the token game needs 39 |
| Nebel inverse move | 3-variable witness: a slide into a config with no applicable action at all |
| SCC condensation | same witness; the game has deadlocks |
| flow / transshipment | Path6: min-cost flow 3 against minLen 39 |
| freezing / peeling | order-free form false on a 3-step witness; every phase >= 4.17 n |
| goal deletion at the configuration level (KE) | infeasible at |G| = 2 on a solvable task |
| alphabet (k-ary) axis | K n^2/2 becomes N^2/(2K) after one-hot, sub-quadratic |
| SAT search for the optimum | misses the known n=6, L=39 instance in 5 min (two independent encodings) |
| (L') with C <= 5 | engine family: E = 6n-c exactly, E/n = 4.13 at n=15, -> 6 |
| witness GR / Dichotomy / RepairBound / RelocOneHole | unsatisfiable hypotheses (vacuous) |
| regression extremality ("(Reg-min)") | **vacuous**: a fixed action list + fixed end configuration admits at most ONE legal labelled run (`RegUnique.run_unique`); its split count, length and incidence count are determined (`no_decomposition_space`). Addenda 88/92/95 enumerated runs that were not legal |
| "the decomposition of the plan is the free parameter" | it is not: fixing (plan, goal config) fixes the run; the free parameter is the goal configuration (a MOVE and a SPLIT of one action from one start leave different ends, `two_runs_same_start`) |

## 3. What the data say

* Maxima over ALL n-variable tasks: 3, 7, 15, 29, **39, 49, 59** (certified, n = 2..8), and 62, 72
  (exact search, n = 9,10).  Ratios to n^2: 1.08, 1.00, 0.81 at n = 6,7,8.
* `L - sum_v D_v` divided by n: **at most 4.35** over the data computed here, and it is **not bounded by
  a small constant**: on the engine family `E = 6n - 28` (n odd) / `6n - 34` (n even) exactly for
  n = 6..17, so `E/n -> 6`.  Any universal constant in (L') is therefore **>= 6**, and 6 is attained
  asymptotically.  (Earlier versions of this file said 3.88 / C = 4 -- that read only n <= 10.)
* The engine family (laps 65 at n=15) and the long-path records (laps 28 at n=7) reach n^2 by
  OPPOSITE splits of the same ledger, so no argument may assume either shape.

## 4. Where a proof has to live

The only unconditional inequality is `sum_v D_v <= n|G| <= n^2`.  So a proof of PolyPlans must bound
the excess `L - sum_v D_v`, and by the table above it cannot use connectivity, ranks, alphabets,
freezing, flow, MAPF, algebraic structure, or plan-shape assumptions.  The two candidate statements
that survive every datum are

* **(L') `L - sum_v D_v <= C n`** (data: C = 4), giving `L <= n^2 + C n`;
* **(R') `laps <= sum_v D_v + n`** (weaker; gives `2 n^2 + n`).

Both need an injection between repeat entries and some linear-size resource.  The natural candidate
resource is the number of *splits* (<= |G| <= n) plus the number of variables (n): a revisit of v by
token t is separated from t's previous visit by a write of v by another token, and the only way a
token reaches a variable it has not been to is a split or a first entry.  That is the shape of the
missing argument; nothing in the tree proves it.
