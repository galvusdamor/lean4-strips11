# AGENDA: closing the STRIPS-1-1 gap (merged plan, 2026-11-23)

Two independent lines of work exist in this repository:

* **Strips11** (`lean/`, branch `strips11-lean-answer`, HANDOFF §48–§49): plan-level, per-variable
  write/read counting, justification chains and laps, extremal families, ~313 modules.
* **MX** (`lean-mx/`, HANDOFF §1–§47, copied from the former `lean4-strips/` at commit `1863d2a`):
  token-level, the private-track token model MX, exchange/rescheduling arguments, ~160 modules.

Neither line knew the other's Lean (§48 opens by noting the MX sources were missing).  This file
states the one open hypothesis, translates between the two vocabularies, and fixes the order of work.

---

## 1. The open hypothesis

**Complexity status.**  STRIPS-1-1 plan existence is NP-hard (Bylander 1994) and in PSPACE.
Nothing better is known (arXiv:2602.08708 says so explicitly).

**Hypothesis H (= `Witness.PolyPlans`, `lean/Strips11/Cost.lean`).**  There is a polynomial `p`
such that every solvable STRIPS-1-1 task with `n` variables has a plan of length `≤ p(n)`.

* `H ⟹ STRIPS-1-1 ∈ NP`, hence NP-complete (`Witness.inNP_of_polyPlans`, machine-checked).
* `¬H` would not by itself decide the complexity (another certificate could exist), but all
  evidence points to `H`: every known family is quadratic (best: the engine, `(n²+11n−50)/2`;
  literature maxima 29/39/≥50 at n = 5/6/7), 28M+ search evaluations found nothing larger, and
  every exponential *deletion-free* candidate (Ch_K, §34 necklaces) collapses for *shortest* plans.
  The two hardness routes that were analysed are closed in Lean: holds have no fan-out
  (`MX.HardProbe.coupling`), and no zero-player (forced) run is long (`MX.Parallel.zp_dist_general`).

**So the work is to prove H.**  H is equivalent to many packaged forms in Strips11; the sharpest
*primitive* sufficient condition there is

* **T4** (`polyPlans_of_cyclic_steps_bound`, `polyPlans_of_cycPos_linear`): on shortest plans of
  `NoSelf` tasks, the number of steps writing a variable that lies on a cycle of the dependency
  graph `Dep'` (read-variable → write-variable) is `≤ poly(n)` (any polynomial suffices).

From the MX line we add a second, finer currency (see §3): **consumer switches**.

---

## 2. Dictionary

| Strips11 (plan level) | MX / token game (run level) |
|---|---|
| step `i` writes `v`; `justR i` = first later read of `v` before `v` is rewritten (the *consumer*) | token on literal `l` moves out of `l` by the consumer action |
| justification chain `chainVars π i` (iterate `justR`) | the forward trajectory of one token (Theorem A) |
| `lev`, `laps` (repeats of a variable along a chain) | walk length, revisits/laps of a token |
| `wcnt v` (writes of `v`), `rcnt v` (reads) | entries into the two literals of `v` (the "lock" `{s, twin s}`) |
| payment law `wcnt ≤ rcnt` (+1 at goal literals, `M6Hole`) | lock alternation (`lock_exact`, `reent_card`, `rep_card`) |
| `Dep'`-cycle / hub variables | cycle tokens, routers, choice tokens |
| `NoSelf` normal form | no self-flips |
| fixed `|G|`: `minLen ≤ (2n+1)^c` | Theorem C′: ≤1 goal per component = MX |

One important difference: **MX is the special case "≤ 1 goal literal per weak component"** of the
token game (Theorem C′).  In MX every variable is shared by at most two tokens (a twin *matching*);
in the general token game one variable may be used by many tokens and a component may carry many
tokens.  MX lemmas that use the unique twin owner do not transfer verbatim.

---

## 3. The merged currency: consumer switches

For a plan `π` and a literal `l`, list the steps that write `l` in order, and for each the action
of its consumer (`justR`, if any).  A **consumer switch** is a consecutive pair whose consumer
actions differ.  `Sw(π)` = total number of consumer switches.  (In MX this is exactly the number of
*re-made choices* `R`: a token leaves a state towards a different target than at its previous
departure.)

* Trivially `Sw ≤ |π|`, so `H ⟹ (Sw poly on some shortest plan)`.
* MX (Lean): `remade_reduce`: every cheapest MX run has `≤ (R+1)·m(2k+3)` moves; `fun_shortest`:
  `R = 0` gives `≤ m(2k+3)`; `zp_dist_general`: forced runs are `≤ (k+1)(k+2)^5(m+1)^6`.
* `Sw ≤ laps` (a switch needs a revisit), so **Sw is a weaker target than T1/T4**: periodic,
  choice-free traffic (which makes laps `Θ(n)` on the engine) costs nothing in `Sw`.

**Hypothesis H_sw.**  Every solvable `NoSelf` task has a shortest plan with `Sw ≤ poly(n)`.
**Bridge B.**  `Sw(π) ≤ S` for a shortest plan `π` ⟹ `|π| ≤ (S+1)·poly(n)`.
`H_sw ∧ B ⟹ H`.  B is proved for MX; it is open for the general token game.

---

### Decision after step B (data, `ro/sec50/`, 2026-11-23)

Consumer switches are **not** a smaller currency on the extremal families: on the certified engine
`Sw = 7n − 30` on every shortest plan sampled (n = 7..14), equal to the maximal lap sum; on `P_n`,
Path6/7/8 it is about `n`.  Bridge B is consistent with all data (even `|π| ≤ 0.83·(Sw+1)·n`), but
since `Sw = Θ(laps)` there is nothing to gain from it, and the laps/T4 route needs **no bridge**
(`polyPlans_of_sum_laps_poly`, `polyPlans_of_cyclic_steps_bound` already close `H`).

**Therefore: step C is dropped; the target is T1/T4 (laps, cyclic writes), and D is redone against
laps.**  The MX charging lemmas transfer directly: a lap of a chain is either a re-made choice or a
repeat (`charge_cases`), re-made choices are charged by `remade_gain`, repeats by `rep_card`.  The
data shape to be explained: on the engine `Σlaps ≤ 7n − 30`, cyclic writes `10n − 35`,
`max wcnt = 4n − 13` — all *linear*, i.e. the conjectured truth is `Σlaps = O(n)`.

### Second decision (data, `ro/sec51/`, 2026-11-23): the token-walk hypothesis

Strips11's justification chains follow the **first** reader of a write, so they run into spawned
tokens and can be `Θ(n²)` long.  The token-game token instead continues at the **last** reader of
its literal (earlier readers are splits).  Measured on all shortest plans examined:

| family | tokens k | max token walk | max visits of one token to one variable |
|---|---|---|---|
| certified engine n = 6..12 | n | **4n − 14** | 2n − 7 |
| `P_n`, n = 6..12 | n | **n + 2** | 2 |
| Path6 / Path7 / Path8 | 5–8 | 15 / 15 / 18 | 6 / 5 / 4 |

Revisits of one token to one variable are *not* bounded (engine: `2n − 7`, paid by other tokens
occupying the twin), and they are not paid by the token's own splits.  But every token's **whole
walk is linear**.

**Hypothesis H_tok (the merged target).**  There is a constant `c` such that every solvable
`NoSelf` task has a shortest plan in which every token walk (chain of *last* readers) has at most
`c·n` steps.  Data: `c = 4` on every family.

**Bridge — FORMAL** (`Strips11.TokWalk.polyPlans_of_tokWalk`, commit e0189b6: token walks `≤ c·n` on
all shortest `NoSelf` plans ⟹ `minLen ≤ c·n²` ⟹ `PolyPlans`; heads `≤ n` because chains are injective
and, without dead writes, tails inject into variables).  Original sketch:  In a plan without dead writes (every write is read
later or is a final goal write — true for shortest plans, `M6Hole.solves_drop_hole_write`), the
number of chain heads is `≤ 2n`: a non-last reader raises the number of *live* variables (whose
current value will still be read) by one and nothing lowers it below 0 or raises it above `n`;
last readers of initial values are at most `n`.  Hence `|π| ≤ 2n · (max token walk)`, and
**`H_tok ⟹ minLen ≤ 2c·n² ⟹ H`**.  This is the right size: every known family is `≈ n²/2`.

**Why it merges the two lines.**  Token walks are the MX objects (in MX the walk of a token is its
run); Strips11's per-variable counts are the lock side.  The MX charging lemmas bound walks of one
token by the twin traffic of others (`remade_gain`, `rep_card`, `group_moves_card`); the engine is
exactly one heavy token (walk `4n`) paid by `n` light ones (walk `O(1)` through the hub).  The
research core becomes: **a heavy token's laps are paid by light tokens, and heavy tokens cannot
pay each other** (the gear/stacking question, now with a quantitative target).

### Current target (2026-11-23): the generalised first/last property FL_c

**FL_c(π)**: between any two consecutive same-value returns of a variable `x` (writes `w_k, w_{k+2}` of
`x`), some other variable makes one of its first `c` or last `c` writes.  **Formal:**
`Strips11.FirstLast.wcnt_le_of_FL : FL π c → wcnt π x ≤ 4cn + 2` (no shortness needed) and
`polyPlans_of_firstLast : (every solvable NoSelf task has a shortest plan with FL c) → PolyPlans`
(`minLen ≤ n(4cn+2)`: quadratic, the size of every known family).
**Data** (`ro/sec58`): `C* = min over shortest plans of the needed c` is ≤ 3 on all 69 saved instances
(0:2, 1:25, 2:28, 3:14), engine (n ≤ 14) 2, `P_n` (n ≤ 16) 2–3, two-goal family (n ≤ 14) 1;
adversarial annealing (n = 5..9) found nothing above 3 (weak search).  Random plans need much more
(engine up to n−3): FL is a property of a well-chosen plan.  The carousel obstruction of §18 (c = 1)
is absorbed because carousels must start and end, which shows up within c = 3 of an end.
**Open: prove ∃ shortest plan with FL_3** (or any constant / polynomial c).
**Trace refinement (`ro/sec59`):** FL depends on the plan only through its linearisation: the dependency
partial order (shared variable written by one of the two steps) fixes the windows and all ranks.  On all
data, EVERY shortest plan has a re-linearisation with FL_3 (Trace-FL_3), and every window has a
schedulable rank-≤3 witness (PW_3).  Proof architecture: (1) PW from shortness (exchange/deletion on one
window), (2) a scheduling lemma giving one linearisation with distinct witnesses for disjoint windows
(Hall-type on intervals of concurrent windows), (3) `polyPlans_of_firstLast`.

### Correction (2026-11-23, `ro/sec55`): linear walks are FALSE; the targets are polynomial

Two-goal tasks have at most two tokens (tokens never disappear; the run ends with `|G| = 2` of them),
and `TwoGoalAll` / `TwoGoal10` have shortest plans of length `n(n+1)/2` (TwoGoal10: unique shortest
plan, walks 33 + 22).  So some token walk is `≥ n(n+1)/4`: **H_tok with `c·n` is false**, and pair
alternation grows on that family (2, 3, 3, 4 at n = 8, 8b, 9, 10).  Both bridges have polynomial forms
(`polyPlans_of_tokWalk_poly`, `polyPlans_of_pairAlt_poly`), so the live target is **PAB_∃ with a
polynomial bound** (expected: pair alternation `O(n)`, walks `O(n²)`, plans `O(n⁴)` by the counting).
Adversarial search (n ≤ 8) found nothing above 2; stored instances max out at 4 (TwoGoal10).

### Third decision (2026-11-23): reduction to pair alternation (PAB)

Facts (token semantics; **formal**: `Strips11.PairAlt`, `f1_val_ne`, `f2_false`, `card_vis_le`, `polyPlans_of_pairAlt`):
1. **Same-literal return needs another writer.**  If token `z` re-enters the literal `x` of `v` it held
   at its previous visit, some other token wrote `v` in between (otherwise the re-entry is idle).
2. **Unforced double flips are deletable.**  If `z` goes `x → … → ¬x → … → x` on `v`, no other token
   writes `v` in between and `z` makes no split in between, deleting `z`'s steps in that window keeps a
   valid plan (every read of a literal held by `z` is `z`'s move or `z`'s split).
3. **Counting.**  With `g(z,w,v)` = number of gaps between consecutive visits of `z` to `v` containing a
   write of `v` by `w`: `visits(z,v) ≤ 2(1 + splits(z) + Σ_w g(z,w,v))`, so if all `g ≤ C` then every
   walk is `O(n(1 + splits(z) + C k))`, and with `#splits ≤ n`, `k ≤ n` and the formal bridge,
   `minLen = O(C n³)`.  A polynomial `C` suffices.

**PAB_∃ (pair alternation bound).**  Every solvable `NoSelf` task has SOME shortest plan in which any
two tokens alternate on any variable at most `C` times.  Data (`ro/sec53`): min over shortest plans is
2 on the engine (n = 6..12), 1 on `P_n`, 2/3/1 on Path6/7/8; the ∀-plan version fails (engine ~ n/2).
PAB_∃ is the current open hypothesis: local (two tokens, one variable), existential (a normal form).
**`PAB_∃(C) ⟹ PolyPlans` is machine-checked** (`polyPlans_of_pairAlt`: `minLen ≤ n²·2(1+2n+nC)`; a third
excused class of gaps — chain steps that are final writes of their variable — is counted like splits, `≤ n`).
Normal-form lead (`ro/sec54`): the schedule "prefer the action whose effect variable was written least
recently, then whose precondition variable was written least recently" attains the minimum on all data.

## 4. Plan of work (in order; each step ends with Lean + commit)

**A. Merge infrastructure** (no research).
1. `lean-mx/` builds as its own Lake project (`lean-toolchain` v4.35.0, its own Mathlib); record the
   build command; integrate `MXGear`, `MXHoldGraph` (currently not imported; their full build was
   killed for memory — build them one at a time).
2. A Strips11 module `Switch.lean` defining `Sw` on plans (via `justR`), with `sw_le_length` and
   `sw_le_sum_laps`.  Trivial Lean; may be delegated (Sonnet).

**B. Data: choose the currency** (Sonnet subagent, data analysis only).
On the stored extremal tasks (certified engine n = 6..14, `P_n`, Path6/Path7, `engTask`, the
refutation instances) and on exhaustive small `n`: compute `|π|`, `max wcnt`, Σlaps, cyclic writes
and `Sw` over shortest plans.  Decision: if `Sw` is `O(1)` or `O(n)` where laps are `Θ(n)`, `Sw` is
the currency and steps C–D target it; if `Sw` tracks laps, fall back to T4 directly.  Also test B
empirically (is `|π| ≤ (Sw+1)·c·n²` on all shortest plans?).

**C. Bridge B for the general token game** (Lean).
Transfer lap deletion (`fun_threshold`, `fun_shortest`, `lap_shortest`) from twin locks to
variables with several users.  The only MX-specific ingredient is the *final partner* (owner of
the twin of a final state); its general replacement is "the last token to enter `var(l)` during the
window", with lock alternation replaced by the payment law `wcnt ≤ rcnt + [goal]` (`M6Hole`).
Splits are at most `n` (`#spawns ≤ |G|`), so they cut the run into `≤ n+1` pure-move phases and cost
only a factor `n+1`.

**D. Bound the switches** (the research core).
Known mechanics (MX, Lean): a re-made choice needs traffic of the twin owner inside its loop
(`remade_witness`, `remade_charge`); `R(z,p) ≤ 1 + R(w,p') + Rep(w,p')` (`remade_gain`); repeats are
paid by visits of the next partner (`rep_card`); counts transfer 1:1 through a lock
(`lock_exact`).  Multiplicative growth therefore needs a *gear*: a token forced through two laps per
upper event, which requires a joint hold (`eight_holds`).  Excluded in Lean: full-cycle gears
(`pair_delete`), periodic switch/hub gears (`mutual_once`, `hub_pin_once`), bare hub stacks
(`cover`).  The one surviving pattern is *split teeth* (HANDOFF §47 round 21, UB-43/44).
1. **D1 (no-stacking lemma).**  In a shortest run, a gear level's doubling must be paid by an
   upper token lapping twice through its downward tooth; show that pin types of successive
   levels close a mutual hold (`exc_off` + `mutual_once`), so each level has factor 1 except
   `O(1)` mutual configurations per pair.  Result: `Sw ≤ poly(k, m)` in MX.
2. **D2 (lift to general).**  Redo D1 with the dictionary of §2: holds become "a token sits on
   `var(l)`"; the twin owner becomes the set of tokens using `v`, bounded per window by the
   payment law.  Strips11's extremal data (max writes 4n−13, hole sharpening) are the test cases.
3. **D3 (assemble).**  `H_sw` (D2) + B (C) ⟹ `H` ⟹ NP-complete, all in Lean.

**E. Exit criteria.**
* If B fails on data (step B), the currency is laps/T4 and D is redone against `laps` with the
  same charging (Strips11 already has `laps_le_cycPos`, `sum_laps_le_cyclic_steps`).
* If D1 fails, the failure is a concrete split-teeth gear; certify it with `decide +kernel`
  (pattern `sgI`, `frI` in `MXGear`, `MXRepeat`) at two levels.  A certified 2-level stack with
  factor 2 is the first real evidence against H and moves the effort to the hardness side.

**Rules** (user): no new subagents except Sonnet at medium effort for data analysis and
implementation / trivial Lean; theory before experiments otherwise; every result in Lean.

## 5. Plan after the literature rounds (2026-11-24; LITERATURE-ANALOGUES A–C)

**What the literature settles.**  Brafman–Domshlak (JAIR 18, 2003) bound value changes by the recursion
`MaxReq(v) ≤ 1 + Σ_{u ∈ succ(v)} MaxReq(u)` (Eq. 1; Lemma 3: paths count, exponential in general for
multi-prevail operators).  For **1-dependent** binary operators the sum becomes a **max**: two readers'
alternating demand sequences on `v` merge with `1 + max` alternations (interleave them), so
`MaxReq(v) ≤ 1 + max_{u ∈ succ(v)} MaxReq(u) ≤ depth + 1` — this is our acyclic `2n²` class.
The domain-3 exponential (Domshlak–Dinitz) breaks the other half: one demand costs two moves.
`ro/sec63`: in binary, one demand costs ≤ 1 write, and no gadget (m ≤ 5 per level) recreates a 2:1 gear.
Petri / automata-network view (Process Hitting, IO nets, Chatain–Paulevé): same class, open there too.

**Consequence: the whole problem is the MERGE step on cycles.**  In the acyclic case readers of `v` can
be interleaved freely because their demand histories do not depend on `v`.  On a cycle a reader's
demand sequence depends on `v`'s own history, so the interleaving is constrained; the only constraint
mechanism available in binary single-precondition systems is **twin exclusion** (a variable cannot hold
both values), i.e. negative demands.  Targets, in order:

1. **M1 (demand identity) — DONE, `Strips11.DemandAlt.wcnt_le_alt_reads`: `wcnt π x ≤ alt (rdSeq π x) + 2`.**  In a shortest NoSelf plan, `wcnt π x` = 1 + number
   of value alternations in the sequence of reads of `x` (+ goal), from `noDeadWrite_of_shortest`.
   (One demand costs ≤ 1 write: the binary half of the dichotomy, formal.)
2. **M2 (forced-alternation lemma) — DONE in Lean, `Strips11.ForcedAlt.forced_alt`** (three consecutive writes `b<c<d` of `x`; `Dep'` drops only the *reason* "i writes x, j reads x", not the whole edge — an edge `b → r` can also be a genuine anti-dependency through `b`'s precondition).  Paper version:
   `w_1 < … < w_k` the writes of `x`, `R_j` the reads of `x` strictly between `w_j` and `w_{j+1}`
   (all read `v_j`; `v_j` alternates).  Let `Dep'` be `Dep` restricted to steps in the window
   `(w_{i+1}, w_{i+3})` with (a) the edges `w_j → r` (r reads x) removed and (b) `w_{i+2}` removed.
   **Claim.**  If `i + 3 ≤ k`, then some step of `R_{i+1} ∪ {w_{i+1}}` lies in the `Dep'`-past of `R_{i+2}`.
   *Proof.*  Otherwise let `A` = `Dep'`-past of `R_{i+2}` inside the window (so `A ∩ R_{i+1} = ∅`,
   `w_{i+1}` not below `A`).  Build `π'`: move `A` (in order) to just before `w_{i+1}`, delete `w_{i+2}`
   and `w_{i+3}`.  Every moved step commutes with the steps it jumps over (any `Dep` edge into `A` from
   the jumped steps is either inside `A` by closure, or an x-value edge — and the moved reads of `x` now
   read `v_i = v_{i+2}` from `w_i`), `R_{i+1}` and `R_{i+3}` still read `¬v` from `w_{i+1}` (x stays `¬v`
   until `w_{i+4}`), no other step reads `x` in the window, the deleted writes are only read through
   `x`, and `x`'s final value is unchanged (two writes deleted).  `π'` solves `T` with `|π'| = |π| − 2`. ∎
   *Meaning.*  Every alternation of `x` (beyond the last two) is FORCED by a dependency chain, avoiding
   `x`'s own write→read edges, from the previous opposite-value slot into the current one: readers of `x`
   cannot be merged across slots unless such a chain exists.  This is the 1-dependent merge principle
   in trace form; the gear question becomes how often one chain can be reused (M3).
3. **M3 (where merging fails) — OPEN, framing after M1/M2.**
   * M1 + M2 hold for EVERY shortest plan; the data (`ro/sec53`, `ro/sec58`) say the bounds we need hold
     only for a WELL-CHOSEN shortest plan (∀-plan pair alternation ~ n/2 on the engine).  So M3 must
     combine M2 with a length-preserving exchange that decreases a potential (normal form), as in
     Brafman–Domshlak's plan *construction* (merging is a choice, not a property of all plans).
   * Forced chains of M2 for alternations `i` and `i+2` live in disjoint windows, so each alternation
     consumes at least one non-x event; that alone only gives `alt ≤ 2|π|`.  M3 needs the chain's
     FIRST step to be charged: (a) the chain starts at `b` and goes through `b`'s precondition variable
     (an ancestor flips inside the window: "pushed from above"), or (b) it starts at a reader `s ∈ R1`
     writing `y` (a child's demand pattern: "pulled from below", the Brafman–Domshlak case).
   * Acyclic sanity check (next): in a potential-minimal shortest plan, remove case (a) by an exchange and
     charge case (b) to `alt(y)` with gain 1, recovering `alt ≤ depth + 1` from M1 + M2.
   * Cyclic case: case-(b) charging can loop back to `x`; the loop must pass through a twin exclusion
     (the `ro/sec63` mechanism), which is what FL_3 / PAB measure.

**M3 status after `ro/sec64` (data on 78 instances, 3.05M triples) and analysis (2026-11-24).**
* M2 holds on every triple (0 failures; sanity of the Lean statement).  Forcing chains are SHORT
  (79% length 2, max 7).  Starts: from `b` the first edge is always RW (an ancestor `p` flips —
  "pushed from above"); from `R1` mostly WW (the reader's variable `y` writes again, reading `x` with the
  opposite value — "pulled from below"), sometimes WR.
* Charging to low-rank writes along the chain FAILS: the min rank over `Past ∪ {b}` grows with `n`
  (engine 6..11 for n = 9..14, ∃ = ∀), i.e. it only tracks `wcnt`.  The FL_3 witnesses of sec58/59
  are CONCURRENT with the chain, never on it.
* Analysis: the length-2 WW charge maps an alternation of `x` injectively to a pair of consecutive
  writes of a reader `y` whose reads of `x` differ; each `y`-pair is charged to ONE `x` (1-dependence).
  Even on acyclic causal graphs this yields only `wcnt(x) ≤ 2 + Σ_{y reads x} wcnt(y)` —
  Brafman–Domshlak's SUM recursion (path counts, exponential), not the max.  So chain charging ALONE
  cannot give polynomial bounds even in the acyclic case; the known acyclic proof (`Acyclic.IsRank`,
  token potential on literals) uses a global potential instead.
* **Decision.**  M3 must combine M2 with a global potential, not with local charging: either (i) the
  token-game potential (`Acyclic.pot`) with laps handled on literal cycles, where M2 says each lap of
  a token on `x` is forced by a short chain; or (ii) a normal-form choice of the shortest plan
  (merging = choice), with M2 as the exchange lemma.  The FL_3 witnesses being concurrent with the
  chains favours (ii): the scheduling/Hall step of the trace-FL architecture (§3) is where the
  witness is placed.

## 6. Both M3 routes (2026-11-24)

**(i) Global potential.**  The quadratic two-goal family (`ro/sec57`, unique shortest plan, n = 10, L = 55)
is a shrinking sweep: round `r` fills and erases an interval of length `n − r` and freezes ONE more variable
(its last write) at the end of the interval.  The only potential that decreases is lexicographic:
`(#variables not yet finished, position in the current sweep)` — range `n²`.  So the global potential
for cyclic instances is "finished variables first", which is exactly the progress measure counted by
FL_c (between two same-value returns some variable makes a first/last write).  Route (i) and route
(ii) meet in the PHASE LEMMA:

> **Phase lemma (target, ⇔ FL_c).**  Cut a shortest plan at the first/last `c` writes of every variable
> (≤ 2cn cut points).  In some shortest plan, inside each phase no variable returns to a value
> (≤ 2 writes per variable per phase).  Then `wcnt ≤ 2(2cn+1)` and `minLen = O(c n²)`.

**(ii) Charging inside a phase, using M2.**  A return of `x` (triple `b, c, d`) inside a phase has a
forcing chain (M2) of one of two kinds:
* *pulled from below* (WW start, `s ∈ R1`, `s' ∈ R2` consecutive writes of a reader `y`): the image is
  `y`'s triple `(y_prev, s, s')`, which ENDS EARLIER (`s' < d`).  By 1-dependence `s, s'` both read `x`,
  so the pair `(s, s')` is charged by at most one triple of `x`: **the downward charge is injective.**
  Iterating it gives disjoint charge paths of strictly earlier-ending returns; a path leaves the phase
  only through a return that straddles the phase start (≤ 2 per variable), so the number of paths per
  phase is O(n) once all charges are downward.
* *pushed from above* (start `b`, RW: `b`'s precondition variable `p` flips inside the window): the image
  is `p`'s pair around `b`; one flip of `p` can push several readers (branching) — this is where the
  Brafman–Domshlak sum (and any gear) lives.
What remains: (1) path LENGTH (paths can ping-pong between two variables on a cycle), (2) the
pushed-from-above branching.  Data question for a well-chosen plan (`ro/sec65`): can the pushed charges
be avoided or are their branchings bounded; are charge paths short?

**Data `ro/sec65` (78 instances) and the resulting reduction (2026-11-24).**
* Pushed-from-above triples cannot be avoided by plan choice (engine: ~half of all triples in every plan;
  two-goal family: all triples).  So both charge types are needed.
* Downward (WW) charge: injective on every plan (0 collisions; also immediate from 1-dependence).
  Pushed charge `(p_prev, e)`: branching ≤ 2 everywhere (2 only on VCP9; 1 on engine and two-goal).
* Both images END EARLIER (`e, s' ∈ (b, d)`), so the combined charge map is acyclic; WW charge paths have
  length ~2n−4 on `P_n`, ~n−7 on the engine, 1 on two-goal; paths end at triples whose charge would use a
  FIRST write of the image variable (no `y_prev` / `p_prev`) or have only long chains.
* **Reduction (target).**  If the combined charge map has bounded branching `B` with paths of polynomial
  length ℓ and O(n)-many terminal triples (charged to first writes), then #triples ≤ O(n)·ℓ·(branching
  effect) and PolyPlans follows (M1).  With `B = 1` (injective): `Σ_x wcnt(x) ≤ 2n + O(n)·ℓ`.
  Open pieces: (P1) injectivity / bounded branching of the pushed charge (why can one flip of `p` force
  returns of at most one reader?), (P2) collisions between the two charge types, (P3) path length.

**Correction and refinement (`ro/sec66`, 2026-11-24).**
* *Correction.*  The pushed image must be a TRIPLE of `p`, not the pair `(p_prev, e)`, to iterate the map;
  take the triple of `p` that ENDS at the chosen write.  Then both images end strictly before `d`.
* *Interval lemma (elementary).*  For a b-only triple, `b`'s Dep'-successors in the window are exactly the
  later p-writes (`b` writes `x`, so the WW and WR reasons are unavailable/excluded), and consecutive
  p-writes are WW-dependent.  Hence `Past ∩ Wp = Wp ∩ (b, e*]` with `e* :=` the LAST p-write in Past.
  sec65's key "first p-write in Past" was therefore just the p-phase of `b`, and the right key is `e*`.
* *P1 refined (data: injective).*  With image := p's triple ending at `e*`, the pushed charge is
  injective on all 78 instances, all plans (VCP9's branching 2 disappears: its two readers have
  `e* = 43` and `e* = 49`).
* *P2 is real.*  The combined map has collisions (one WW + one pushed preimage, in-degree ≤ 2), growing
  ~n−5 on the engine; none on P_n / two-goal.
* *Two-goal family explained.*  All triples are pushed; the combined map has n−2 paths of lengths
  1, …, n−2 — the quadratic is exactly "O(n) paths of length O(n)".
* *Remaining work, sharpened.*  (P1') prove last-write pushed injectivity; (P2') bound collisions or
  re-route the pushed preimage of a collided target; (P3) path length; (P4) charge the `other`
  triples (neither WW-forced nor b-only; ~2n on the engine).
* **P1' is FALSE in general** (`ro/sec66/gadget.py`, BFS-checked for k = 1, 2, 3): a single flip of `p`
  pushes `k` readers with the same `e*` in every shortest plan (`L = 7k + 1`).  The zoo's injectivity is
  an artifact.  What survives (data, all instances + gadget): PER-READER injectivity — for fixed `x`, at
  most one b-only triple per `(p, e*)`.  With it, both charges give only the linear system
  `#tri(x) ≤ Σ_{y reads x} #tri(y) + Σ_{p pre of x} #tri(p) + O(1)`, i.e. the Brafman–Domshlak SUM in both
  directions, which bounds nothing on cyclic graphs.  **Conclusion: charging (route ii) cannot close
  M3 by itself;** the missing ingredient is the B–D MERGE (sum → max), i.e. a re-linearisation that
  groups the reads of `x` by different readers.  Next: formulate the merge as a statement about
  `alt (rdSeq π x)` over the trace of a shortest plan (M1 bounds `wcnt` by it).
* **Additive merge is false too** (`ro/sec67`): `min over plans of max_x [alt(rdSeq x) − max_y alt_y(x)]`
  grows linearly (engine 2n−7, two-goal n−2).  A per-variable "max + C" recursion therefore cannot be
  the mechanism; the excess must be paid globally (it is consistent with O(n) excess per variable and
  O(n²) total).  Remaining: route (i), a GLOBAL potential.  Concrete next target: bound
  `Σ_x [alt(rdSeq x) − max_y alt_y(x)]` (the total merge loss) by O(n²) in some shortest plan, and
  separately bound `max_y alt_y(x) ≤ wcnt(y)` chains by the phase structure.
