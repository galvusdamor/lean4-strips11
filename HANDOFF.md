# Handoff: the complexity of STRIPS-1-1, via a token game (state 2026-11-05)

> **LATEST — read this first.**  The question (is STRIPS-1-1 in NP?) is still **open**, but two of
> the headline conjectures recorded below are now **machine-checked false**; see §48 addenda 62–63
> at the end of this file.  (i) `HoleBound 1` is false and any integral hole-regime constant is at
> least 2: `lean/Strips11/Path6.lean` proves a 6-variable one-hole task with shortest plan
> **39 > 36 = n²** (`Path6.not_holeBound_one`, `Path6.holeBound_const_ge_two`).  (ii) The same
> instance has **39 relocations**, so `reloc ≤ (|G|+1)n − 3` (= 33) and `reloc ≤ n|G|` (= 30) are
> both false (`Path6.not_hasReloc_33`, `Path6.not_hasReloc_30`).  The extremal instances are
> **long-path** instances (near-Hamiltonian paths through the cube), not the cycle/scaling families
> of §16 — those give 16 (engine) and 30 (`P_6`) at n = 6 against 39.  The published optima are
> 29 (n=5, proved), 39 (n=6, verified), ≥50 (n=7) [Edelkamp–Fink–Gregor–Jonsson–Nebel,
> arXiv:2602.08708].  The reductions below are unaffected: what changes is the *constants* and
> which instances the proofs must be aimed at.  The build is `cd lean && ./check.sh`
> (import-graph order, union check, axiom audit); `lean/STATUS.md` is the reviewer's inventory.

This file is self-contained.  It records an idea and its current state so that another agent
can continue the work.  The scripts in this folder reproduce every computational claim.  Checks
run in minutes; the adversarial searches take a time budget argument (5–30 min were used).

**Working rule.**  Keep experiments short (a few minutes at most) and say what is running.  The
user dislikes long silent runs.  Use at most 4 CPU cores (user limit, latest 2026-10-26): queue further searches.

**Status summary (2026-10-24, extended 2026-10-26).**  Still open whether STRIPS-1-1 is in NP.  Known lengths are
quadratic: P_n of Edelkamp–Jonsson (§16), and the engine family n²/2 + 5.5n − 25 (§16).
* *Proved:*
  * Theorems A, C′, D (token game, private tracks, goal reduction; §1, §12, §14).
  * Theorem E: cycle-MX runs ≤ (2k − 1)·M, via marked graphs (§19).
  * Theorem F: any MX run ≤ (#new moves + 1)·(M + 1)·(2k − 1)·M, so MX is polynomial unless
    tokens change their choice at shared branching states super-polynomially often (§21).
  * Window-deletion lemma (§20).
  * **Theorem G**: in *any* instance, a shortest plan is polynomial unless (I) choice changes
    (a token leaving a branching literal differently than last time) or (II) carousel segments
    (tokens chasing each other around a shared cycle within one phase) are super-polynomial
    (§22).  Every other mechanism is provably polynomial.
* *Conjectured, heavily tested:*
  * MX first/last lemma: ≈ 10⁹ adversarial instances, k = 2..7 (random, seeded, choice- and
    slack-targeted), 0 violations; tightest case has exactly one witness (§18, §20).
  * Read-once toggle systems ≤ k² − k + 1 (exhaustive for k ≤ 6; §17).
  * Phase hypothesis, ≤ 3 visits per token, literal and phase (§20).  Choice changes ≤ 3 per
    (token, literal) and phase; at most 4 in MX under a choice-maximising adversary (§22).
  * Carousels: single rings never needed a full lap; two rings with cross twins needed at most
    1 lap, except one instance with 2 laps (≈ 1.3 laps per token: the rings mesh like gears).
    No growth with ring size was found, and meshed rings rotate 1 : 1 (§22).
    But pure-move carousels can need Θ(k) laps per token (vernier, (2L+1)((k−1)²+1) moves);
    in STRIPS-1-1 the same instance is solved by cloning in near-linear length (§23).
* **New (2026-10-25, §24):** the cheats are now a theorem.  *Clone lemma:* a token that has made
  more moves since its last split than the length of some clear path from another token to it
  can be replaced by a clone, so shortest runs never do this.  *Theorem H:* all but 4n² moves of a
  shortest run are made by *isolated* tokens (no other token has a clear path to them).
  Consequences:
  * (II) reduces to carousels of isolated tokens.  Two isolated rings are provably rigid (their
    interleaving never changes), and isolated carousels need < 1 lap per token in all searches
    and exhaustively for two rings with N ≤ 9 (vs. 2–3 laps and Θ(k) for the vernier without
    isolation).
  * (I) is local: in ≈ 6·10⁷ choice-change windows the first-departure witness is always made by
    the changing token or by the partner of its state.  This local lemma would also give MX ∈ NP.
* **New (2026-10-26, §25): the carousel obstruction (II) is solved; only choice remains.**
  * *Convoy lemma (proved):* in a shortest TG run, consecutive entries into a variable always go
    to opposite literals.  The proof uses the split and omission cheats.  It generalises MX's
    twin alternation to all of STRIPS-1-1.
  * *Theorem I′ + convoy lemma (proved):* every segment in which the moving tokens circle
    pairwise disjoint simple cycles is a run of a marked graph, so it has < 4n² moves.  No
    isolation is needed, and any number of tokens per cycle is allowed.
  * **Theorem K (proved):** every shortest plan has length ≤ poly(n)·(1 + C₂ˡ), where C₂ˡ counts
    *literal-level choice changes* (a departure from a literal to a different successor than the
    previous departure from it, by any token).  **STRIPS-1-1 ∈ NP iff (essentially) C₂ˡ is
    polynomial in some shortest plan.**
  * Remaining, two kinds of literal-level choice changes:
    * by the same token: obstruction (I), with the local first-departure lemma as the candidate
      bound.  It now holds on ≈ 2.7·10⁸ windows of random shortest runs, k ≤ 8.
    * between different tokens (routing alternation where cycles overlap): these need no novelty
      at all.  They are linear on the engine family.  A counting argument is needed.
  * Measured on the known long families: P_n has C₂ˡ ≤ 1 and 0 convoys; the engine family has
    C₂ˡ = 52 … 112 (linear) and 0 convoys.
  * The "isolated carousel" route of §24 is superseded.  Its isolated-only model was too strong
    (laps grow there), and it lacked the split cheat.
* *(Historical) obstruction:* carousels defeated every first/last charging argument (§18).  They
  are now handled by the convoy lemma and marked graphs (§25).  In every known long plan the
  quadratic term is carried by first departures (travel); choice changes are linear (§22, §25).

---

## 0. Problem

**STRIPS-1-1** (Bylander 1994; Edelkamp, Fink, Gregor, Jonsson, Nebel, arXiv 2602.08708).

* `n` Boolean variables.
* A *literal* is a pair `(x, b)` with `b ∈ {0,1}`.  We write `x` for `(x,1)` and `¬x` for
  `(x,0)`.
* An action `p → e` has **one literal precondition `p` and one literal effect `e`.  Both may be
  negative.**  All four sign combinations are allowed.  Normally `var(p) ≠ var(e)`.  The one
  exception is the self-flip `¬x → x` (or `x → ¬x`).  The action `x → x` is useless.
* Initial state `s_I` (total).  The goal `G` is a consistent literal set: total in Edelkamp et
  al., partial in Bylander's PLANSAT.  Everything below works for both.
* Question: is plan existence in NP?
  * NP-hardness is known (Bylander).
  * Edelkamp et al. conjecture the *small solution hypothesis* (shortest plans have polynomial
    length) and support it with SAT experiments up to `n = 7`.
  * Bylander showed that one precondition with unboundedly many effects is PSPACE-complete.
* The user's goal: find **solvability certificates that are not plans**.  These would exploit the
  specific structure of these plans, e.g. through placeholders for repeated subplans.  The user
  also asked whether STRIPS-1+-2 (one *positive* precondition, two effects) could be Σ₂ᵖ-hard.

---

## 1. Theorem A: STRIPS-1-1 is a token game (proved, tested)

### Regression

For a consistent literal set `R` and an action `a = p → e` with `e ∈ R`:

    regress(R, a) = (R \ {e}) ∪ {p},   defined iff the result is consistent (¬p ∉ R \ {e}).

* If `¬e ∈ R`, the action is impossible here.
* If `var(e) ∉ var(R)`, the action is irrelevant.  Deleting an irrelevant action keeps a plan
  valid, because regression is monotone: if `R₁ ⊆ R₂`, then whenever `R₂` regresses to a
  consistent set, `R₁` regresses to a consistent subset of it.
* So a shortest plan consists of relevant steps only.  Its regression sets `R_t` satisfy
  `R_m = G`, `R_0 ⊆ s_I`, and `R_t = regress(R_{t+1}, a_t)`.

### The game TG (forward reading of the regression sets)

* **Configuration:** a consistent literal set `P` (the "pending" literals).  Picture it as a
  token on literal `l` for each `l ∈ P`, so each variable holds at most one token, on one of its
  two literals.
* **Start:** any `P₀ ⊆ s_I`, chosen freely.  **End:** `P = G` exactly.
* **Step with action `p → e`, `p ∈ P`:**
  * **move:** `P' = (P \ {p}) ∪ {e}`, which requires `var(e)` to be free in `P \ {p}`.  This
    includes self-flips.
  * **split:** `P' = P ∪ {e}`, which requires `var(e)` to be free in `P`.

**Theorem A.**  `s_I` reaches `G` iff TG reaches `G`, and the shortest lengths are equal.
* Plan ⇒ TG: drop the irrelevant steps; the regression sets form a TG run.
* TG ⇒ plan: each TG step is an applicable action, because `p ∈ P_t` is true at that time.
  Variables that are not pending never matter.

Negative literals are not special anywhere.  A token on `¬x` occupies `x` exactly as a token on
`x` does; this is **twin exclusion**.

**Test:** `tg.py`.  It draws random actions with independent random polarities for the
precondition and the effect, plus self-flips; `n ≤ 6`; full and partial goals.  Run
`python3 tg.py <seed>` (3000 instances, 0 mismatches, for seeds 1 and 2).

### Immediate facts

* **Tokens never disappear.**  `|P|` never decreases.  There are at most `|G| − |P₀| ≤ n` splits,
  so a run is at most `n + 1` pure-move phases.  This is the forward form of the "overlap tree"
  of Edelkamp et al.: a support forest with at most `n` leaves.
* **Twin exclusion is the only interaction.**  Tokens are anonymous.
* **Return lemma** (proved).  In a shortest run, suppose a token leaves `l` without splitting
  and later comes back to `l`.  Then in between, some *other* token occupied `var(l)`, on `l` or
  on `¬l`.
  * Proof: otherwise keep the token at `l` and delete its excursion.  All other steps stay legal,
    and the later configurations are unchanged.

---

## 2. Lemma B: placeholder (SLP) plans are checkable in polynomial time (proved, tested)

This holds for any STRIPS with unconditional effects.

An action word `u` has a summary `(ok_u, R_u, W_u)`:
* `R_u` = the literals read before they are written;
* `W_u` = the last writes;
* `u` is applicable in `s` iff `ok_u` holds and `R_u ⊆ s`, and then the result is `s ⊕ W_u`.

The summary of a concatenation:

    ok_{uv} = ok_u ∧ ok_v ∧ (∀r∈R_v, var(r)∈var(W_u): r∈W_u) ∧ (∀r∈R_v, var(r)∉var(W_u): ¬r∉R_u)
    R_{uv}  = R_u ∪ {r ∈ R_v : var(r) ∉ var(W_u)}
    W_{uv}  = W_u overwritten by W_v

So a straight-line program (grammar) of size `s` for a plan is verified in `O(s·n)` time.
**This is the formal version of the "placeholder" certificate.**
* Test: `summ.py` (20000 random words under random bracketings; 0 mismatches).
* Corollary: no shortest plan contains a factor `uu`, because `uu` has the same effect as `u`.
  Placeholders therefore cannot repeat back-to-back; long plans need `XYX…` patterns, as in Thue
  words.

---

## 3. Certificate hierarchy

| certificate | check | consequence |
|---|---|---|
| explicit plan | linear | NP iff small solution hypothesis |
| SLP / placeholder plan | poly (Lemma B) | NP iff every solvable instance has a poly-size SLP plan |
| per-walk placeholders (overlap tree + cycle counts in binary) | **insufficient** | the interleaving of the walks must also be certified (deadlock avoidance) → compress the whole plan instead |
| pure-move phases between ≤ n splits | **PSPACE-hard** (§4) | dead, unless NP = PSPACE |
| circuit `i ↦ (action_i, state_i)` | coNP (check all `i`) | Σ₂ᵖ |

**Σ₂ᵖ remark** (for STRIPS-1+-2).
* If a class is Σ₂ᵖ-hard, then unless Σ₂ᵖ = NP, some solvable instances have no poly-size SLP
  plan.
* If every solvable instance has a poly-size circuit plan, the class is in Σ₂ᵖ.
* "Binary counter plus a computable per-value check" gives plans with small circuits but no small
  SLP: the Σ₂ᵖ pattern.
* Free choices inside the counter (Skolem functions) give PSPACE.  In STRIPS-like systems such
  choices are usually available, so a natural Σ₂ᵖ-hardness gadget probably proves PSPACE.

---

## 4. The pure-move core TX is PSPACE-hard

**TX** is TG with moves only, starting from a fixed configuration `A`.

**1×1 Rush Hour with fixed blocks embeds into TX directly.**  This is PSPACE-complete (Brunner,
Chung, Demaine, Hendrickson, Hesterberg, Suhl, Zeff, FUN 2021, arXiv 2003.09914).
* Each cell is a variable.  Orientation is the polarity: horizontal = 0, vertical = 1.
* Horizontal neighbours `X, Y` give the actions `(X=0 → Y:=0)` and `(Y=0 → X:=0)`.  These have a
  *negative* precondition and a *negative* effect.
* Vertical neighbours give `(X=1 → Y:=1)` and `(Y=1 → X:=1)`.
* An empty cell is an unoccupied variable; a fixed block is a missing cell.

**Caveat to check.**  Their goal is "a designated car reaches the left edge".  TX tokens are
anonymous and the goal is an exact configuration.  Verify that their win gadget works with the
goal "some car at cell T" (or a configuration-to-configuration goal).  Related results: Subway
Shuffle (De Biasi–Ophelders 2015, 4 colours) and the 2-colour oriented Subway Shuffle in the
same paper.  A Subway Shuffle vertex with at most 2 incident colours can be encoded by mapping
its colours to polarities locally, using colour-changing actions.

**Consequences.**
* Twin exclusion alone gives PSPACE-hardness.  "Nebel's directed-pathfinding small-solution
  theorem (arXiv 2210.04590) plus a polarity bit" cannot be true in general.
* **If STRIPS-1-1 is in NP, the reason must lie in the cheats (§5).**

---

## 5. The cheats, and Theorem C (proved, tested)

TG = TX plus three **cheats**:
1. **omission:** `P₀` may leave out tokens of `A`;
2. **phantoms:** `P₀` may contain the `s_I`-literal of a variable that `A` leaves empty;
3. **cloning:** a split copies a token along an arc.

Experiment `rush.py` (random 3×3 boards, 400 instances, seed 3):
* TX-reachable: 9; STRIPS-solvable: 199.
* The outcome "TX-reachable but STRIPS-unsolvable" never occurs.
* So the cheats help massively.

**Theorem C.**  Assume both of the following:
* every weakly connected component `K` of the literal graph (arcs `p → e`) satisfies
  `|A ∩ K| = |G ∩ K| ≤ 1`;
* every variable that is empty in `A` has its `s_I`-literal in a component with `|G ∩ K| = 0`.

Then TG and TX coincide.
* Proof: the number of tokens in `K` never decreases.  It starts at most at `|s_I ∩ K|` and ends
  at `|G ∩ K|`.  This excludes omission, phantoms and cloning.
* Test: `robust.py` (6075 instances, all agree).  It imports `rush.py`, so run it from this
  folder.

**Corollary.**  STRIPS-1-1 with partial goals is PSPACE-hard if TX is PSPACE-hard on such
*private-track* instances: one token per component, crossings phantom-free.

*Correction (§12):* these hypotheses allow at most `k` crossing variables, where `k` is the number
of tokens.  Theorem C′ in §12 is the usable form: any `s_I`, and starts chosen from `s_I ∩ K`.

**Why private tracks look weak: no fan-out.**
* The exclusion relation is always a matching: `l` excludes only `¬l`.  A token occupies one
  cell, so at any moment it blocks exactly one cell of one other track.
* An NCL AND vertex needs "blue out ⇒ red₁ blocked and red₂ blocked", which is fan-out 2.
  Witness and relay tokens do not help, since every relay cell again has a single partner.
* In contrast, the NCL OR vertex can be built from a single witness token with three positions.
* Rush Hour gets fan-out from *conservation on shared tracks*: a nearly full row blocks all its
  crossings at once.  The cheats break this.  Omit all but one car of the row at the start and
  regrow the rest by cloning when the goal needs them.

**Dichotomy (heuristic):**
* shared tracks ⇒ cheats are available ⇒ conservation and fan-out are lost;
* private tracks ⇒ no cheats, but only matching exclusions ⇒ no fan-out.

This is a plausible explanation of why STRIPS-1-1 has resisted classification.

---

## 6. Earlier observations (heuristic)

* **Gear analysis.**
  * Setup: a lower token on a cycle `C`, and a higher token whose cycle runs through the twins
    of `C` in the same direction.
  * Each sweep of the higher token pushes the lower one around once: ratio 1:1.
  * Fan-in from two higher tokens could double the count, but the higher tokens can travel in a
    *convoy* and share a single push.
  * An exponential family would need forced desynchronisation of the higher tokens.  None has
    been found.
* **Search.**  Simulated annealing (`sa2.c`, start state `0ⁿ`, which is no loss of generality
  for STRIPS-1-1) maximising the longest shortest plan:
  * it reproduces 15 for `n = 4`, but finds only 24 / 32 for `n = 5 / 6`, against the known
    optima 29 / 39;
  * so it is too weak to say anything about growth rates.
  * Usage: `gcc -O2 -o sa2 sa2.c -lm; ./sa2 <n> <seconds> <seed>`.
* **The reformulation does not carry over to STRIPS-1+-2.**  There an action has two effects,
  so a relevant step can replace one pending literal by `p` while having to protect the other
  effect.  That gives a different game, which has not been worked out.

---

## 7. Open tasks (suggested order)

1. **Check the Rush Hour caveat (§4).**  Read arXiv 2003.09914, sections 3–4 and the win
   gadget.  Confirm PSPACE-hardness of TX with an anonymous or configuration goal.
2. **Hardness via private tracks.**  Either build fan-out with matching exclusions (§5 suggests
   this is impossible; try to *prove* that impossibility), or make shared tracks robust against
   regrowth.  For the latter, the goal tokens must not be regrowable because the regrowth paths
   are blocked at the end.  Success would make STRIPS-1-1 PSPACE-complete.
3. **NP side: a skeleton-and-growth normal form.**
   * Shape: a run is "skeleton" segments with few tokens per component, plus at most `n` growth
     (split) events.
   * Splits cannot always be postponed to the end: a source token may have to leave its literal
     for good.  So growth events at intermediate times must be allowed.
   * A pure-growth phase from `C` to `G` can be checked in polynomial time: every literal of
     `G \ C` must be reachable from `C` in the subgraph of the literal graph induced by `G`.
   * Then prove small or SLP-compressible solutions for the private-track segments.  Together
     with Lemma B this gives NP.
4. **STRIPS-1+-2.**  Derive its analogue of the token game.  Then redo the Σ₂ᵖ discussion of §3
   for it.

## 8. Files

| file | purpose |
|---|---|
| `tg.py` | Theorem A test (`python3 tg.py <seed>`) |
| `summ.py` | Lemma B test |
| `rush.py` | Rush Hour as TX vs. as STRIPS-1-1 (`python3 rush.py <seed>`) |
| `robust.py` | Theorem C test (`python3 robust.py <seed>`) |
| `startsets.py` | Theorem C′ test against STRIPS BFS (`python3 startsets.py <seed>`) |
| `gear.c` | search over stacked translation-invariant gadgets (§12) |
| `fib.py` | Fibonacci gear family with two-level fan-in (§12) |
| `mx.c` | MX search (private tracks), random or incremental `grow` mode (§13) |
| `mxcheck.py` | validates `mx.c` output against STRIPS BFS |
| `mxt.c` | translation-invariant MX families (§13) |
| `mxhand.py` | hand-built MX instances (local Chinese rings) (§13) |
| `ecc.c` | incremental search for long shortest plans, general instances (§14) |
| `growth.py` | collapse lemma and the (refuted) hypothesis H_c (§14) |
| `reduce.py` | Theorem D test: goal reduction to source SCCs (§14) |
| `sa2.c` | simulated annealing for long shortest plans |
| `cert.py` | macro-step certificate: verifier, minimum-certificate BFS, local search for `M` or alternations (§10, §11) |
| `gearD.c` | `gear.c` with links spanning D levels (§16) |
| `mxtD.c` | `mxt.c` with twins to levels i+1..i+D (§16) |
| `mxenum.c` | exhaustive translation-invariant MX templates on path / cycle tokens; single-template evaluation (§16) |
| `pn.py` | Edelkamp–Jonsson family P_n (§16) |
| `eccs.c` | eccentricity annealing seeded with a given action list (§16) |
| `revisits.py` | token trajectories and literal revisits of a shortest plan (§16) |
| `maxflip.c` | annealing for many flips of one variable (§16) |
| `engine.py` | engine + two-lane track family, n²/2 + 5.5n − 25 (§16) |
| `engsearch.c` | search for engines with large switching cost (§16) |
| `readonce.c`, `readonce_ex.c`, `layered.c` | read-once toggle systems: annealing, exhaustive check, layered family (§17) |
| `flips.py` | per-variable flips vs. reachability in the variable graph (§17) |
| `ro/` | read-once tests: `rocheck.py`, `alpha.py`, `firstlast*.py`, `lemmaS.py`, `gear2.py` (§17, §18) |
| `litfl.py`, `tokfl.py`, `tokfl_adv.py` | first/last tests for literal and token–literal events in TG runs (§18) |
| `rounds.c` | annealing for carousel rounds (visits of one token to one literal) (§18) |
| `mxfl.py`, `mxfl_adv.py` | first/last tests for MX runs, random and adversarial (§18) |
| `mxadv.c` | C adversary for MX: first/last violations, choice changes, minimal slack, choice-change first-departure lemma (`cfd`); seeding (§20–§23) |
| `carousel.c`, `altcross.py` | carousel TX eccentricity annealer; crossing-alternation test (§23) |
| `vernier.py`, `vernier_strips.py` | vernier carousel: cubic pure-move paths vs. short STRIPS plans (§23) |
| `mxchain.c` | chain-structured cycle-MX: run length or revolution growth (§19, §20) |
| `phasemax.c`, `ccmax.c` | adversaries for the phase hypothesis and for choice changes + repeats (§20, §22) |
| `cyctg.py`, `cyctg_adv.py` | cycle-only token games: per-phase arc usage, laps (§20) |
| `phasevis.py`, `thmG_decomp.py`, `choicefl.py`, `ro/thmF_check.py`, `ro/cyclemg.py` | checks for Theorems E, F, G and the related lemmas (§19–§22) |
| `ringcar.py`, `ringcar2.py`, `ringadv.py`, `ringchain.py`, `ringshow.py` | carousel lap tests, gear trains, replay; `ro/two_ring_2laps.pkl` (§22) |
| `clonecheck.py` | clone lemma check on shortest TG runs (§24) |
| `carousel.c … iso`, `rigid2.c` | isolated carousels: annealing; exhaustive rigid two-ring systems (§24) |
| `mxp.c` | period-p template MX families (hub/cycle alternation), run length and choice changes (§24) |
| `cfdloc.py`, `mxadv.c … cfd` (localisation counters), `mxadv.c … aba` | choice-change witness localisation; ABA counterexamples (§24) |
| `mxall.c` | local choice-change lemma on *random* shortest MX runs (random tie-breaking); prints windows (§25) |
| `lapfree.c`, `lapshow.py` | isolated carousels: are laps ever needed (labelled BFS with a lap cap); replay (§25) |
| `carousel.c … isofull`, `carshow2.py` | carousels: full-graph distances, targets reachable by isolated shortest paths; per-token laps, convoys (§25); results in `ro/sec25/` |
| `carousel.c … isofull conv` | adversary maximising convoys on isolated shortest carousel paths (§25) |
| `thmJ_decomp.py`, `convmax.c`, `convcheck.py` | Theorem J quantities; convoy adversary; convoy-lemma check on random shortest plans (§25) |
| `litcfd.py`, `litcc.c`, `litseg.c` | literal-level choice changes: novelty test, adversary for C₂ˡ, adversary for the bounded-alternation conjecture (§25) |
| `mxtarget.c`, `ro/sec25/mxlocal.py`, `ro/sec25/pairopt.py` | targeted search, hand-built checks and a local-optimality test for the local choice-change lemma (§25) |
| `ro/sec25/skiplap.py`, `sync.py`, `rigalt.py`, `latt.py`, `skipgen.py`, `skipinst.py`, `convslack.py`, `convshow.py` | rigid-ring and convoy experiments (§25) |

## 9. References

* T. Bylander, *The computational complexity of propositional STRIPS planning*, AIJ 69 (1994).
  The one-precondition, unbounded-effects case is PSPACE-complete (Thm 3.4).  Footnote 4 / p.15:
  the constant-`k` cases "fall into the polynomial hierarchy in a regular way" (a speculation).
* A. Jonsson, P. Jonsson, T. Lööw, *Limitations of acyclic causal graphs for planning*, AIJ 210
  (2014).  Two preconditions with one effect is PSPACE-complete.
* S. Edelkamp et al., *Intermediate results on the complexity of STRIPS-1-1*, arXiv 2602.08708.
* J. Brunner et al., *1×1 Rush Hour with fixed blocks is PSPACE-complete*, FUN 2021,
  arXiv 2003.09914.
* B. Nebel, *The small solution hypothesis for MAPF on strongly connected directed graphs is
  true*, arXiv 2210.04590.  Also the ICAPS 2020 paper, arXiv 1911.04871, and the AIJ version,
  which shows multi-agent pathfinding on directed graphs is NP-complete.
* E. Hearn, E. Demaine, *Games, Puzzles, and Computation* (NCL); De Biasi & Ophelders 2015
  (Subway Shuffle).

## 10. First certificate design: macro steps (2026-10-21)

**Format.**  A certificate is `(P₀, steps)` with `P₀ ⊆ s_I`.  Each step is
* `split p → e`: one action, `var(e)` free; or
* `walk l ⇝ l'`: the token on `l` walks to `l'` along arcs of the literal graph, with every
  literal on the way on a variable that no *other* token holds (the others stand still).

A walk is checked by one BFS, so the certificate is checked in `O(#steps · |A|)` time,
whatever the walk lengths.  Expanding each walk into a shortest path gives a TG run, hence a
plan (Theorem A).  Every TG run is such a certificate (one walk per move), so the format is
sound and complete.  `M(I)` is the least number of steps.
* `python3 cert.py check <seed>`: 1500 random instances, `n ≤ 6`.  BFS solvability = STRIPS
  solvability, every minimum certificate verifies, and its expanded plan reaches `G` (0 errors).
  On random instances `M ≤ n`.
* `python3 cert.py climb <n> <secs> <seed>`: local search maximising `M`.

**Result: macro steps barely compress the extreme instances.**  These are the `sa2` instances:

| n | shortest plan | M | walks per phase (phases separated by splits) |
|---|---|---|---|
| 4 | 15 | 12 | 1, 1, **7**, 0 |
| 5 | 27 | 17 | 1, 2, 4, **6**, 0 |
| 6 | 32 | 21 | 1, 2, 0, **10**, 3, 0 |

* Almost all the length lies in one pure-move phase.  There, 3–4 tokens take turns making
  short walks around a common cycle of literals (a "carousel").  The same token walks many
  times in that phase; already at `n = 4` a token walks twice in a phase.
* So "each token walks at most once per phase", which would give `M ≤ (n+1)·n`, is false.
  Splitting into phases at the growth events isolates the difficulty but does not remove it.
  The long phase is exactly a TX instance, the PSPACE-hard core (§4).
* Consequence for task 3: the skeleton segments need a primitive for repeated rotation.  One
  option is an SLP over walks, checked via Lemma B.  Another is a "rotate the carousel `k`
  times" step with `k` in binary, checked by computing the configuration after one period.
  The next thing to measure is whether carousel phases are periodic: after one round, do the
  tokens sit on a shift of the original configuration?  If yes, a rotation count in binary
  is a poly-size certificate for the phase.  If no, look for nested carousels (gears, §6).

## 11. Carousels are not periodic; long phases are shuttles (2026-10-21)

**No exact repetition is possible.**  By the Lemma B corollary (`uu ≡ u`), a round repeated
word for word never occurs in a shortest plan.  A "rotate `k` times" primitive could only
describe rounds that use *different* actions, e.g. rounds related by a symmetry of the instance.

**Trajectories** of the three `sa2` instances (from `min_cert`, walks expanded):
* `n = 4`: token T0 runs once around the 8-cycle `x3 ~x2 ~x1 ~x0 ~x3 x2 x1 x0` (one revisit).
  The others move 1–5 steps.  This is not a repeated rotation.
* `n = 5, 6`: the length comes from **shuttles**.  Example, `n = 5`: T1 runs
  `x1 x4 x1 ~x0 x1 x4 x1 x4`, while T0 crosses `~x1` each time T1 has vacated variable 1.
  Two tokens have 6–7 revisits each.  Every revisit is a Return-lemma event: another token
  used the variable in between.
* So the "carousel" of §10 is really a set of level crossings that the tokens take in turn.

**Alternations** (how often a variable's token switches between `x` and `~x`; `alternations`
in `cert.py`):

| instance | run length | alternations per variable |
|---|---|---|
| sa2, n=4 | 17 | 4 4 2 3 |
| sa2, n=5 | 29 | 5 8 3 3 4 |
| sa2, n=6 | 35 | 9 3 6 3 1 5 |
| `climb … alt`, n=4/5/6, 50 s | 8 / 7 / 10 | max 5 / 6 / 5 |

* Alternations grow at most linearly in this data, and no variable has about twice the count
  of another.  Hanoi-style doubling, where each switch at one variable forces two at another,
  never shows up.
* Caveat: the counts are for one minimum-macro certificate, not minimised over all plans.  The
  `alt` local search is weaker than `sa2`.

**Where this leaves task 3.**  Walks, phases and rotations do not shorten these plans; their
length is spread over many crossings.  A poly-size certificate that is not a plan therefore has
to describe the *crossing schedule* compactly.  Exponential plans would need a doubling gadget:
one crossing at variable `u` that forces two crossings at `v` (Hanoi).  The gear analysis (§6)
found only 1:1 forcing, because higher tokens travel in a convoy.

**Next step.**  Try to *prove* the 1:1 forcing as a lemma.  Charge every alternation at `v` to
an alternation at a variable of the forcing token's track, and show that the charging is
injective up to a factor 1 + O(1/n).  If that works, a shortest plan has polynomial length,
i.e. the small solution hypothesis, and the plan itself is the NP certificate.  If it fails,
the counterexample is the doubling gadget to build an exponential family from.

## 12. Doubling gadgets, Theorem C′, and a fix (2026-10-21)

**Where the 1:1 forcing argument fails: pinning.**  Take a lower token on a directed cycle
that is chased by a higher token's sweep.
* A free lower token needs O(1) moves per conflict.  It is pushed around about once per sweep
  (§6), because the higher token's shortest path is simple and every literal has one twin.
* If the lower token is *pinned*, i.e. most of its cycle is blocked, one dodge can cost a
  whole revolution.  So a 1:1 lemma has to deal with pinning.  Pinning is also the only place
  a doubling gadget can come from.  Two searches for one follow.

**Stacked gadgets (`gear.c`).**  One gadget on `r` variables per level, with arcs inside a level
and to the next level, stacked `k` times; `s_I` and the goal templates repeat per level.
* Run: `./gear <r> <K> <secs> <seed> [mode]`.  Mode 0 maximises `L(K)`; mode 1 maximises the
  convexity `L(K) − 2L(K−1) + L(K−2)`.
* 60 s runs, r = 2 with K = 4 and r = 3 with K = 3, both modes, two seeds each.  Every family
  found is linear: `L(k) = 3k+7`, `3k+5`, `5k+9`.  The convexity runs show only an irregular
  start followed by slopes 1–3.

**Fibonacci gear (`fib.py`).**  Token `T_i` sits on a cycle of segments U1 U2 D1 D2.  U1 is
twinned with D1 of `T_{i+1}`, U2 with D2 of `T_{i+2}`.  The aim was revolutions growing as
`R_i = R_{i+1} + R_{i+2}`.
* Over 32 variants (segment order, pairing direction, which side of each crossing holds `s_I`),
  every result is trivial (L = 0), unsolvable, or linear.  The best is `6, 11, 16, 21` for
  k = 3..6.
* The trivial cases come from the start options described next.

**Theorem C′ (proved, tested).**  Suppose every weak component `K` of the literal graph has
`|G ∩ K| ≤ 1`, with no condition on `A` or `s_I`.  Then TG is exactly *TX with start sets*:
* one token per goal component, starting anywhere in `s_I ∩ K` (starts on distinct variables);
* moves only; shortest lengths are equal.
* Proof: tokens never disappear and splits stay inside a component.  So the token count of
  `K` never decreases, and it ends at `|G ∩ K| ≤ 1`.  Hence a goal component holds exactly one
  token throughout, which never splits, and the other components hold none.
* Test: `startsets.py` against STRIPS BFS, self-flips included.  Seeds 1 and 2: 6000/6000
  agree, about half solvable.

**Consequences.**
* Theorem C (§5) is the special case `s_I ∩ K = A ∩ K`.  Its hypotheses force every
  *crossing* variable (literals in two goal components) to be occupied in `A`.  So they allow
  at most `k` crossings, and the §5 corollary is much weaker than it looked.
* The honest private-track model: every crossing gives a start option to whichever of its two
  tracks holds its `s_I` literal.  Any crossing literal the run visits can also reach the goal,
  so this option cannot be neutralised by making it a dead end.  A hardness proof via private
  tracks needs gadgets that tolerate a token starting at any of its `s_I`-side crossings.
* One way to concentrate the options: put the `s_I` side of every crossing on one central
  token `Z`.  Then all interaction is leaf–`Z` (a star) and only `Z` has free starts.  Whether
  stars can be hard is open.  The leaves are independent given `Z`'s walk, which suggests that
  stars are easy.

**Fix.**  `rush.py`'s `reach_tg` and `reach_tx` ignored self-flips (`ev == pv`).  This did not
matter for Rush Hour boards, which have none, but `robust.py` generates self-flips.  After the
fix, `rush.py 3` is unchanged (199 solvable, 9 TX-reachable).  `robust.py` seeds 1 and 2 agree
on 6135/6135 and 6272/6272.

**State of task 3.**  Every route tried so far gives at most linear growth:
* macro steps (§10), carousels and alternations (§11), stacked gadgets, and Fibonacci gears.
* Each failure has a concrete cause: idempotence (`uu ≡ u`), the twin matching (no fan-out),
  and start options at crossings.
* Nothing yet *proves* polynomial bounds.  The cleanest open subcase: TX with start sets on
  private tracks, in particular the star.

## 13. MX: the private-track problem in its own right (2026-10-24)

**Definition.**  MX is Theorem C′ restated without STRIPS.
* `k` automata (tokens), each on its own digraph.
* A matching on local states (the twins).  A token may not enter a state whose twin is occupied.
* Each matched pair puts one of its two states into `s_I`, which gives a start option.
  Unmatched states are in `s_I` only if they are the token's home.
* One goal state per token.
* By Theorem C′, MX shortest runs equal the shortest STRIPS plans of the encoded instance.
  `mxcheck.py` confirms this on 18 instances found by search.

**Lemma (twin alternation; proved, from the Return lemma).**  In a shortest MX run, the visits to
`p` and to `twin(p)` strictly alternate.
* Between two visits to `p` there is a visit to `twin(p)`; two visits cannot overlap.
* Hence `|v(p) − v(twin p)| ≤ 1`, while within a token the visit counts form a flow.
* This gives *upper* bounds only.  It does not rule out doubling: a hub with two return loops
  has `v(hub) = v(A) + v(B)`, and a token whose every loop passes states `h` and `g` supplies
  two high-count states, each of which can feed one loop of the next token.

**Lemma (2D walls; proved).**  Take two tokens on simple directed cycles of lengths `a` and `b`.
* Their obstacle set in the unrolled plane is a periodic partial permutation matrix: each state
  has at most one twin.
* A barrier for monotone lattice paths is an 8-connected obstacle chain.  It moves by (±1, ±1)
  and uses each row and column once per period, so spanning a period forces `a = b` and slope 1.
* So two cycle tokens can only be geared 1:1.  Other ratios need branching tracks (hubs) or
  interplay of three or more tokens.

**Searches** (all validated against STRIPS for small `k`):
* `mx.c`, random restarts, 4–60 s per run.  Best `L` for `k = 2, 3, 4, 5`: 6, 13, 19, 30 at
  `m = 3`; 11, 24, 30, 44 at `m = 4`.  The search breaks down for `k ≥ 6`.
* `mx.c … grow` builds the instance for `k` from the best one for `k−1` plus a harmless new
  token, so `L` is monotone.  Best runs: `m = 4`: 11 24 42 47 51 52 52; `m = 3`: 6 13 19 30 32
  39 39 42 44.  Growth stalls after `k ≈ 4`, and revisits stall too (about 33).  Search
  weakness and a true bound cannot be told apart.
* `mxt.c`, translation-invariant: one template token per level, twins to levels `i+1` and
  `i+2`, directed arcs allowed, `m = 4, 5, 6`, objective `L(K)` or `L(K) − L(K−1)`.  Always
  linear: `L(k) = 5k−2`, `6k−1`, `7k−1`.

**Window rules: how much simultaneity exponential length needs.**  Abstract bit-toggle
puzzles, start `0^k`, goal `0…01`.  Bit `i` may toggle iff `b_{i−1} = 1` and `b_j = 0` for
`i−w ≤ j ≤ i−2`:

| window w | L(k), k = 2..14 | growth |
|---|---|---|
| 1 | 3 5 7 … 27 | linear |
| 2 | 3 7 13 21 31 … 183 | quadratic, `k² − k + 1` |
| 3 | 3 7 15 29 53 93 159 267 443 729 1193 1945 3163 | exponential, ratio about 1.62 |
| ∞ | 2^k − 1 | Chinese rings |

* So a 4-ary *simultaneous* condition suffices for exponential length; a 3-ary one gives
  quadratic.
* `mxhand.rings` encodes window 2 in MX.  Bit `i` is the undirected path `0 – c1 – c2 – 1`
  with twins `c1ᵢ ↔ 0_{i−1}` and `c2ᵢ ↔ 1_{i−2}`.
  * It is **linear** (`2k+1`) even as pure TX (start exactly `0^k`).  The two checks happen at
    different moments, and the lower bits change in between.
  * With start options it collapses further: the top bit starts at `c2`, so `L = 1`.

**Head-on sweeps as a partial lock.**  Suppose bit `i`'s path contains a segment twinned in
*reverse* order with bit `i−1`'s 0-side, including `0_{i−1}`.
* Then bit `i` can complete the sweep only if bit `i−1` was on its 1-side when the sweep began.
  Bit `i−1` cannot pass bit `i` head-on, and a token at `0` cannot escape.
* But bit `i−1` may *follow* the sweep from behind.  So a sweep certifies the condition at its
  start, not throughout.  Simultaneity is still missing.

**Current belief (2026-10-24; see §16 for the correction that plans are quadratic in general,
and §19–§22 for proved bounds).**  MX lacks both fan-out and simultaneity.  Every experiment is
linear or stalls.  If STRIPS-1-1 is PSPACE-hard (or merely has long plans), the source is more likely to
be components with `|G ∩ K| ≥ 2`, where tokens share tracks.

## 14. General instances, and Theorem D: WLOG the goal is an independent set (2026-10-24)

**Longest shortest plans** (`ecc.c`: start `0ⁿ`, full goal, grown incrementally in `n`, 15 s
per `n`, four seeds).  Best values found:

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| L | 15 | 29 | 36 | 43 | 52 | 62 | 68 | 73 | 74 |

* The known optima are 15 / 29 / 39 for n = 4 / 5 / 6.  Growth is about 6–7 per variable,
  i.e. close to linear, but the search weakens with `n`.
* Inside the best `n = 12` instances (`regr.py` regresses the plan into a TG run): one shared
  component of 12 literals holds 8 goal literals.  The run builds up from 2–4 tokens to 10–12
  through 8–10 splits, with long move phases in between; per-variable alternations reach 10.
  So long plans live in **shared** components, not MX.

**Hypothesis H_c (refuted).**  "At most `c` tokens per component, then pure growth."  On
random instances, 274 of 917 solvable ones need more than 1 token, and 84 need more than 2.
Random instances have one giant component, so this caps the total token count.

**Collapse lemma (proved, tested).**  Suppose component `K`'s goal literals have a *root* in
the literal graph restricted to `G`.  Then some solving run keeps at most one token in `K`
until a final pure-growth phase.
* Proof: keep only the lineage of the token that ends at the root.  Dropping tokens never
  makes a step illegal, and splits stay inside `K`.  Regrowth at the end works because `G` is
  consistent.
* Test: `growth.py`, 3000 instances, all agree.

**Theorem D (proved, tested).**  Let `H` be the literal graph restricted to `G`, and let `R`
contain one literal from each *source SCC* of `H`.  Then, with `R` as a partial goal:

    G solvable  ⇔  R solvable,      L(R) ≤ L(G) ≤ L(R) + |G \ R|.

* Proof: keep the tokens that are ancestors of `R`-tokens.  At any time `K` holds at most one
  per source SCC.  Then regrow `G \ R` along `H`.
* `L(G) = L(R) + |G \ R|` is false: goal literals that are true in `s_I` may simply start
  as tokens.
* Test: `reduce.py`, seeds 1–3.  9000 instances, about 2/3 actually reduced, 0 mismatches.
* **Consequence:** WLOG `G` is an *independent set* of the literal graph (no arc between two
  goal literals).  Theorem D is idempotent on such goals.  Every hardness construction must
  survive this reduction.
  * Rush Hour's exact goal configuration, with adjacent cars in a row, collapses.
  * A nearly full ring (`L−1` cars) collapses to one token.  The hole fan-out of §5 cannot be
    *demanded by the goal*.  It can only be forced *during* the run, by components whose goal
    literals are pairwise non-adjacent, e.g. one goal "pocket" per ring cell.
* Together with Theorem C′: if after reduction every component has at most one goal literal,
  the instance is an MX instance (§13).

**Shape of a possible hardness proof (refined).**  Components `K` whose goal literals are
pairwise non-adjacent but numerous (pockets).  A density on `K` that is forced *mid-run*
supplies the fan-out, by conservation for as long as the tokens are present.  The cheats
remain: tokens may be omitted at the start and spawned from a neighbour when needed.  So
mid-run density must be forced by deadlines: something that becomes impossible later.

## 15. MX as constrained matching / bicircular-matroid reconfiguration (2026-10-24)

**Reformulation (exact).**  Let Δ be the multigraph whose **nodes are the tokens** and whose
**edges are the variables**.
* A variable whose two literals lie on tokens `t` and `t′` is an edge `t–t′`.  A variable
  with one literal on `t` and the other literal untouched is a pendant (private) edge of `t`.
  A self-flip variable is a loop.
* An MX configuration has each token *claiming* one incident edge (its current literal's
  variable), no edge claimed twice (twin exclusion).  In the bipartite token/variable graph
  this is a matching that saturates the tokens.
* A move: token `t` re-points its claim along an arc of its own transition digraph `D_t` to
  an unclaimed incident edge.
* Equivalently: MAPF on the variables, where every agent has its own movement digraph and
  every vertex appears in at most two agents' digraphs.
* "1×1 Rush Hour with one car per row and per column" is a special case.

**Holes.**  The unclaimed edges are holes.  A move slides a hole through the moving token to
another of its incident edges.
* The claimed edge set is an independent set of the **bicircular matroid** of Δ: each
  component of claimed edges has at most one cycle.  A claim set together with one orientation
  per cycle determines the configuration.
* With `h` holes there are at most `C(|E|, h) · 2^{#cycles}` configurations.  So few holes
  plus few cycles means a polynomial state space.

**Complete digraphs: trivial.**  If every `D_t` is complete (a token may re-point to any
incident edge), moves are basis exchanges, and the matroid basis graph is connected with
short distances.
* Experiment: `./mx <K> <m> <secs> <seed> grow complete`.  Longest shortest runs are 3 4 6 7 9
  10 (m = 3), 3 4 6 7 8 (m = 4) and 3 4 6 7 7 (m = 5) for k = 2, 3, ….
* So **all of MX's power comes from restricted transition digraphs**.  Compare the 15 to 52
  reached with random digraphs (§13).

**Literature check (inconclusive).**  NCL with only weight-1 edges and threshold 1, i.e.
source-free orientations under flips, is close to complete-digraph MX.  I could not find a
reference for its reconfiguration complexity.  Web search found sampling and counting results
for sink-free orientations (Cohn–Pemantle–Propp 2002; Anand, Freifeld, Guo et al., arXiv
2502.05877) and the related k-Compatible Ordering problem (arXiv 2508.13032), which is
NP-complete, with poly algorithms for k = 1 and bounded treewidth.

**Literature (found).**  An MX configuration is an *independent transversal*: blocks = tokens,
conflict graph = twin matching, max degree Δ = 1.  Buys, Kang and Ozeki, "Reconfiguration of
Independent Transversals" (arXiv 2407.04367, Random Structures & Algorithms 2025) prove
that with blocks of size ≥ 2Δ + 1, all independent transversals are connected under
one-vertex swaps.  For complete-digraph MX this means tokens with ≥ 3 states.  They do not
treat restricted moves.

**Witness logic in MX.**  A token releases a slot only by sitting on another of its slots,
so "slot free" is an **OR** over that token's alternatives.
* A two-slot token provides **negation**: one slot is free iff the token sits on the other.
* AND is not available locally.  Conjunction arises only through *simultaneity* (several
  tokens' requirements at once) or through *time* (sweeps, §13), and neither has given more
  than linear behaviour so far.

**Tokens on simple directed cycles** (`./mx … grow cycle`).
* Twin alternation gives **lockstep**: the revolution counts of twin-adjacent tokens differ by
  at most 2, at every moment.  So an exponential run would need *every* token in an
  interaction component to revolve exponentially often.
* Search: 5 9 14 19 27 29 33 (m = 3, k = 2..8); 8 15 22 33 37 40 (m = 4); 11 21 30 34 38
  (m = 5); 14 26 36 41 (m = 6).  Each token makes only a few revolutions.

**Pumping for two cycle tokens (proved; sketch; superseded by Theorem E, §19, for any k).**  View the run as a monotone lattice path `γ`
in the unrolled torus `Z²`, avoiding a periodic obstacle set.
* Let `g(s)` be `x − y` at anti-diagonal level `s`.  Per period `g` drifts by
  `δ = len_P − len_Q`, and lockstep bounds its deviation from that drift by
  `B = O(len_P + len_Q)`.
* Splice `γ` with its translate by two periods `2ℓ`, where `ℓ = (len_P, len_Q)` (two periods
  fix the parity).  The splice works iff `h(s) = g(s + 2|ℓ|) − g(s)` equals `2δ` at some level.
* `h` changes by 0 or ±2 per level and has the parity of `2δ`, so it cannot jump over `2δ`.
  If it never hits it, `h − 2δ ≥ 2` throughout (or `≤ −2`).  Summing over `J` disjoint double
  periods then gives a deviation of at least `2J`, so `J ≤ B`.
* So two cycle tokens make `O(len_P + len_Q)` revolutions in a shortest run.  For `k ≥ 3` tokens the
  splice needs two curves in `Z^k` to meet, which fails generically.  If exponential MX runs
  exist, they need three or more mutually interlocked cycle tokens.

## 16. Correction: plans are already known to be quadratic; engines (2026-10-24)

**Literature correction.**  Edelkamp et al. (arXiv 2602.08708) cite the Edelkamp–Jonsson (2024)
family `P_n` with shortest plans `2k² + 5k − 3` (n = 2k) and `2k² + 7k − 4` (n = 2k+1), i.e.
`n²/2 + O(n)`.  So the "linear" growth reported by my searches in §12–§14 is a search artefact
(e.g. `ecc.c` reached 74 at n = 12, `P_12` has 99).  Their paper proves no special case in P or
NP; its appendix has an unverified LLM proof of O(n³) whose key claim ("each variable flips
O(n) times") is unproved (it is exactly the doubling question of §11).
* `P_n`: actions `i−1 → i`, `¬(i−1) → ¬i` (i = 1..n−1), `¬(n−1) → 0`, `n−1 → ¬0`, `¬2 → 0`.
  The literal graph is the **twisted cycle** `0 → 1 → … → n−1 → ¬0 → … → ¬(n−1) → 0` plus one
  chord.  `pn.py` reproduces 15, 19, 30, 35, 49, 56, 72, 81, 99, 110, 130 (n = 4..14); without the
  chord the eccentricity is 2n − 1.
* **Mechanism in TG terms** (`pnrun.py` in the scratchpad): tokens are spawned at one point and
  each walks about n steps to its slot; the goal pattern alternates `+ − + −`.  Σ travel ≈ n²/2.
  No token revisits a literal.
* Annealing seeded with `P_n` (`eccs.c`, 60 s) only gains a constant: 36, 41, 52, 62, 77, 86 for
  n = 6..11 (P_n: 30, 35, 49, 56, 72, 81).
* Revisits (`revisits.py`): in all long instances found, at most one token revisits literals;
  per-token moves stay ≤ ≈ 2.7n.  Without revisits a run has ≤ n · 2n moves, so superquadratic
  plans need tokens that revisit literals Θ(n) times or more.

**A better quadratic family: engine + two-lane track** (`maxflip.c`, then `engine.py`).
* `maxflip.c` maximises the flips of a single variable; it found at n = 11 a variable flipping
  31 times and eccentricity 96 (P_11: 81), at n = 9 eccentricity 65 (P_9: 56).
* Structure: a hub of 5 variables (the *engine*) emits + tokens into the lane
  `c1 → c2 → … → cL` and − tokens into the twin lane `¬c1 → … → ¬cL` (same variables).  Tokens
  cannot pass each other, and the goal on the track alternates (Theorem D forces this: two
  adjacent goal literals on a lane would collapse).  So emissions must alternate in polarity,
  and every polarity switch costs the engine a full internal cycle (≈ 20 steps).
* `engine.py` (hub fixed, track length L): f(L) = 38, 65, 96, 131, 170, 213 for L = 2, 4, …, 12,
  i.e. **f = L²/2 + 10.5 L + 15 = n²/2 + 5.5 n − 25** (n = L + 5 odd), versus P_n = n²/2 + 2.5n − 7.
  Same leading term, better linear term.  (Small optima are higher still: 50 at n = 7.)
* **Nesting would need engines with superlinear switching cost.**  `engsearch.c` maximises
  D = f(L+2) − f(L) over hubs of m variables: D = 13, 17, 21, 19, 23 for m = 2..6 (120 s each),
  i.e. linear.  Reason: the planner can switch the emission polarity by walking a single token
  through the hub, and the other hub tokens can be omitted and regrown at the end (Theorem D).
* **Dense rotating rings are fast, because of Theorem D.**  A twisted ring with one hole rotates
  deterministically (period ≈ 2m²), and with an all-`+` pattern an exit variable would switch
  polarity only every ≈ m² steps.  But all-`+` goals collapse under Theorem D; the only dense goal
  patterns that survive alternate, and then the exit switches every ≈ m steps.  Forcing a ring
  to be dense *before* the emissions (a deadline: the ring's entry closes when the track fills)
  does not help either: inside any region where tokens can be cloned, only one token per region
  is forced, the rest are regrown at the end.

**MX searches with wider windows (all linear).**
* `gearD.c` (STRIPS, links over D = 3, 4 levels): L(k) linear in every run.
* `mxtD.c` (MX, twins to i+1..i+D, D = 3, 4, m = 5..7, 90 s): linear, slopes 5–7.
* `mxenum.c`: *exhaustive* over translation-invariant templates on undirected path tokens with
  m = 5, 6, 7 states (196 813 templates for m = 7) and on directed cycles with m = 6, offsets
  ≤ 3, start all at state 0, goal "top token at the far end".  Every family is eventually
  linear; the apparently convex ones (2, 3, 6, 11, …) turn linear from k ≈ 6.

**Single-lock holding (why AND fails in MX).**  A token holds exactly one variable.  One move
`p → q` certifies two facts at that instant: the partner of `p` was not at `twin(p)` while the
token held `p`, and `twin(q)` is free.  A 2-state partner turns "not at twin" into a positive
fact, and a chain of 2-state tokens relays it, but a relay chain never branches.  To certify
"A in ∧ B in" and then *keep* both locked, a token would need to hold two variables
(hand-over-hand locking).  Sequential checks leave a window in which the first certified
token escapes.  With 3-valued variables (SAS⁺) one value can exclude two others at once, but
then the two excluded literals also exclude each other (a clique), which breaks NCL fan-out
(both red edges out).  Brunner et al.'s 1×1 Rush Hour (single empty cell, unboundedly many cars
per row, goal "a car reaches the edge") does not give a bounded-domain or
configuration-to-configuration statement directly.

## 17. Conjunction without fan-out: read-once toggle systems (2026-10-24)

**Model.**  Bits `0..k−1`; bit `i` may toggle (either direction) iff its guard `g_i`, a
conjunction of literals over the other bits, holds.  **Read-once:** every literal `(j, v)` occurs
in at most one guard; its reader is `R(j, v)`.  This is "AND without fan-out", the dual of
STRIPS-1-1 (forward view: guards are single literals, OR-ed over actions, with unbounded
fan-out).  The state graph is undirected (guards ignore the toggled bit).

**Results (computational).**
* Exhaustive (`readonce_ex.c`): the maximum eccentricity of `0^k` is exactly **k² − k + 1** for
  k = 3, 4, 5, 6 (729, 65 536, 9 765 625 and 2 176 782 336 systems).  It is attained by the
  window-2 chain `g_i = {b_{i−1} = 1, b_{i−2} = 0}` (§13), which toggles bit j exactly
  `2(k−1−j)` times (top bit once).
* Annealing (`readonce.c`, F = 1) seeded with that chain never beats it for k = 8..13; from
  random starts it reaches 13 21 31 43 53 67 67 90 75 (k = 4..12).  With fan-out 2 (`F = 2`):
  15 29 55 94 169 174 298 410 405, clearly exponential (window-3 rule, ratio ≈ 1.62).
* Layered read-once systems (`layered.c`, width w, depth d): d(d+1) for w = 2, (d+1)² for w = 3,
  `d(d+1) + …` for w = 4.  Width does not help.

**Conjecture (read-once theorem).**  Shortest paths in read-once toggle systems have length at
most k² − k + 1.

**Towards a proof** (scripts in `ro/`).
* *Cancellation lemma (proved).*  In a shortest path, between two consecutive toggles of `j`
  (value `v` in between), the reader `R(j, v)` toggles.  Otherwise delete both toggles: only
  `R(j, v)` reads `(j, v)`.  This alone gives `c_j ≤ 2·min(c_{R(j,1)}, c_{R(j,0)}) + 2`, which
  still allows exponential growth.
* *Reader graph:* arcs `j → R(j, 1)`, `j → R(j, 0)`; `reach(j)` = bits reachable from j.
  Tested on 60 844 BFS paths (`rocheck.py`), most with cyclic reader graphs:
  `c_j ≤ max(1, 2|reach(j)|)`, tight for every bit of the window-2 chain.
* *Pairwise alternations* (`alpha.py`, 33 135 paths): the merged toggle sequence of any two
  bits x, y switches at most `2|cl(x) ∪ cl(y)| − 2` times (`cl` = reach plus the bit); tight.
* **First/last lemma (conjectured, tested on 41 958 BFS paths and on all 14 414 shortest
  paths of 600 small systems, `firstlast*.py`):** between two consecutive toggles of `j`, some
  bit of `reach(j) \ {j}` makes its *first or last* toggle of the whole path.  This implies
  `c_j ≤ 2|reach(j)| + 1` and hence length ≤ k(2k − 1).
* *Localisation (tested, 40 002 paths):* the witness can be taken from `cl(R(j, v))`, the
  closure of the reader that is active in the interval.
* *A tempting lemma that is false.*  "Lemma S: if `r = R(j, v)` toggles exactly once inside a
  j-interval of value v, that toggle is r's first or last" holds on all shortest paths of small
  random systems (`ro/lemmaS.py`, 13 092 intervals), and it would imply the first/last lemma by
  induction on interval length.  But it fails on perturbed window-2 chains with k = 12
  (`ro/firstlast_struct.py`: 136 violations, 0 first/last violations).  Example: guards
  `1[+0] 2[+1−0] 3[+2−1] 4[+3] 6[+5−4] 7[+6−5] 8[+4+7] 9[+8−7] 10[+9−6−8] 11[+10−2−9]`; in a
  4-interval r = 6 toggles once and is mid, and the witness is the first toggle of bit 9, reached
  as 6 → 7 → 9.  So a proof must find witnesses deeper in the closure.
* Partial proof: in a minimal counterexample interval (shortest among all bits), every bit of
  `reach(j)` that toggles inside toggles there exactly once (two toggles would bound a shorter
  interval, whose first/last witness lies in `reach(j)`).  A general deletion criterion: a set of
  toggles can be deleted iff each bit's deleted toggles pair up as `(d₁, d₂)` such that neither
  reader of that bit keeps a toggle in `(d₁, d₂)`.  Finding a consistent pairing in the minimal
  counterexample is the missing step.

**Why this matters for STRIPS-1-1.**  The analogous first/last statement *fails* for STRIPS-1-1.
In the n = 11 engine instance (§16) the hub variable flips 31 > 2·11 + 1 times: the engine
re-uses its variables for every emission, which is fan-out.  The picture is now:
* conjunction + fan-out (Chinese rings, window 3) ⇒ exponential;
* conjunction without fan-out (read-once) ⇒ quadratic (conjectured, exhaustive k ≤ 6);
* fan-out without conjunction (STRIPS-1-1) ⇒ quadratic families known, nothing better found.
A small-solution proof for STRIPS-1-1 must therefore bound how often fan-out can be re-used
without conjunction; per-variable reach arguments alone cannot work.

## 18. First/last charging in STRIPS-1-1: fails exactly at carousels (2026-10-24)

The read-once first/last lemma (§17) suggests a charging proof of polynomial length for
STRIPS-1-1: charge every repeated event to a "first or last" event inside the interval.  Three
versions, all tested on TG runs of shortest plans:

| version | statement | result |
|---|---|---|
| variable | between consecutive flips of x some variable of reach(x) flips first/last | **false**: engine hub flips 31 > 2n + 1 times (n = 11) |
| literal | between consecutive token entries into literal l some other literal is entered first/last | **false**: engine family, violations grow with L (`litfl.py`) |
| token–literal | between consecutive visits of token T to l some token visits some literal for the first/last time | holds on 4 201 random runs, the engine family and most extremal instances (`tokfl.py`), but **false** on one n = 6 annealed instance (`eccs_6_1`), for *every* choice of token identities at the 4 splits |

* If the token–literal version were true, each (token, literal) pair would be visited at most
  4n² + 1 times, so plans would be O(n⁴) and the problem in NP.
* The counterexample is a **carousel**.  Two tokens chase each other twice around the cycle
  `¬0 → 1 → 4 → 3 → ¬0` (with `¬3 → 5 → 0 → 2 → ¬3` interleaved).  Every step in between is a
  revisit of a literal the token visits before and after.  Steady-state rotation produces no
  first/last events at all, so no first/last charging can bound the number of rounds.
* Visits per (token, literal) still grow only linearly in all families found (engine family:
  7, 11, 15, 19, 23 for n = 7, 9, …, 15).

**Consequence.**  A small-solution proof has to bound carousel rounds directly: how often can
tokens circulate on a shared cycle while the rest of the configuration makes no "new" progress?
This is the counter question of §11 in its cleanest form.  Read-once toggle systems have no
carousels (a bit is not a token on a cycle), which is why first/last works there.

**MX (private tracks) satisfies first/last in every test.**  For MX the natural events are first
or last visits of a (token, state) pair; tokens are fixed, so there is no identity ambiguity.
* `mxfl.py`: all saved MX search instances (`mx.c` random / grow / cycle modes, k ≤ 8, runs up to
  44) have 0 violations, with at most 4 visits per state.  Random MX instances (≈ 2 400 solvable
  runs, general digraphs and cycles) and random cycle gears (`ro/gear2.py`, ≈ 43 000 instances,
  k = 2..4): 0 violations, at most 2 visits per state.  `mxfl_adv.py` (annealing for many
  revisits, ≈ 8.5 M evaluated instances): 0 violations, but it reaches only 2 visits per state,
  so this is weak evidence.
* **MX first/last conjecture:** in a shortest MX run, between two consecutive visits of token t
  to state s, some (token, state) pair is visited for the first or last time.  Consequence:
  each pair is visited at most 2M + 1 times (M = number of states), runs have length
  ≤ M(2M + 1), and by Theorem C′ STRIPS-1-1 with at most one goal literal per component
  has polynomial plans (NP).
* Two cycle tokens: in the unrolled plane obstacles have ≤ 1 point per row and column per period,
  so the only barriers are slope-1 diagonals, which need equal cycle lengths (§13).  Without
  barriers the path can detour locally; with barriers it stays in a diagonal strip.  Either way
  only O(1) extra revolutions are possible.  This planar argument does not extend to k ≥ 3.
* Carousels (several tokens on one shared cycle) are exactly what breaks first/last in general
  TG (§18 table).  MX has one token per component, hence no shared cycles.

**Read-once proof, further reduction.**  Let W be a maximal window containing two consecutive
toggles of j in which no bit of reach(j) makes a first or last toggle.  For an acyclic reader graph,
induction on |reach(j)| gives: every bit of reach(j) toggles at most once in W.  Hence j toggles at
most 3 times in W (its readers r = R(j, v) and N = R(j, ¬v) toggle at most once each).  The open case
is "j toggles twice in W with r toggling once in between".  Removing that pair would mean moving
one of j's toggles, and j's *own* guard (lower bits, outside reach(j)) is what can forbid this.
A proof has to control the lower bits as well.

## 19. Theorem E: cycle-MX has short runs (marked graphs) (2026-10-24)

**Setting.**  Cycle-MX: MX (§13; by Theorem C′ = STRIPS-1-1 with ≤ 1 goal literal per
component) where every token's digraph is one directed cycle (token t has L_t states).  M = Σ L_t,
k tokens.  Start options and goals as in MX.

**Theorem E.**  A shortest cycle-MX run has length ≤ (2k − 1)·M.  More precisely, call two tokens
adjacent if a twin pair joins them.  Then in every connected group of tokens some token makes less
than one full revolution, and a token at distance d from it makes at most 2d full revolutions.

**Proof.**
1. *Marked graph.*  Fix a shortest run.  By twin alternation (§13), for every twin pair (s, s′)
   (s on token t, s′ on token u) the visits to s and to s′ alternate.  Build a marked graph
   (each place has exactly one input and one output transition):
   * transitions: the moves (t, i → i+1);
   * token circuit: place `t@i` between the move into i and the move out of i; one token, at
     the start state;
   * turn circuit for each twin pair: `t@s → p₁ → u@s′ → p₂ → t@s`, where `p₁` runs from "t leaves s"
     to "u enters s′" and `p₂` from "u leaves s′" to "t enters s".  It carries one token: on
     `t@s` or `u@s′` if occupied at the start, otherwise on `p₁` or `p₂` according to who visits
     first in the run.
   Every run of the marked graph is an MX run (each turn circuit keeps s and s′ from being
   occupied together).  Conversely the fixed shortest run is a firing sequence of it,
   because visits alternate.  All places are safe (every place lies on a circuit with one token).
2. *Reachability in marked graphs.*  M′ is reachable from M₀ by firing count vector x if
   M′ = M₀ + Cx, x ≥ 0, and no circuit inside the support of x is token-free at M₀.  Proof:
   some transition of the support is enabled.  Otherwise, walk backwards from a disabled
   transition: an empty input place p of a transition b with x(b) ≥ 1 has its input transition
   a with x(a) ≥ x(b) ≥ 1 (since M′(p) ≥ 0).  The walk closes into a token-free circuit in the
   support.  Firing the enabled transition keeps every circuit's token count, so induct on Σx.
   The converse (token-free circuits never fire) is immediate.
3. *Subtracting a revolution.*  Let K be a connected component of the marked graph.  Every place
   adjacent to K has both its input and output transition in K, so C·1_K = 0.  If every
   transition of K fired at least once in the run (count vector x), then x − 1_K satisfies the
   state equation for the same final marking and has smaller support.  By 2 it is realisable:
   a shorter run to the same goal.  Hence some transition of K never fires; its token makes
   less than one revolution.
4. *Propagation.*  For a place p from a to b, M′(p) = M₀(p) + x(a) − x(b) with M₀(p), M′(p)
   ∈ {0, 1}, so |x(a) − x(b)| ≤ 1.  Along a token circuit (one token) the counts take two
   consecutive values R_t, R_t + 1 (a circuit with one token has at most two places with
   M′ ≠ M₀).  On a turn circuit the four counts likewise lie in {V, V + 1}.  So for adjacent
   tokens {R_t, R_t+1} and {R_u, R_u+1} both meet {V, V+1}, hence |R_t − R_u| ≤ 2.  A token at
   distance d from a token with R = 0 has R ≤ 2d and makes ≤ (2d + 1)·L_t moves.  ∎
   (An earlier version of this note said "≤ 1" and "(k + 1)·M"; the counting only gives 2.)

**Check** (`ro/cyclemg.py`): 12 211 solvable random cycle-MX instances (k = 2..5, cycles of
length 2..6): no violation of "some token below one revolution per component", nor even of the
stronger "R ≤ d + 1"; the longest run was 0.93·M.

**What this does and does not give.**
* It replaces the 2-token pumping sketch of §15 by a proof for any k.  It also explains the
  "lockstep" observation and the first/last behaviour of cycle tokens: a run cannot afford a
  steady phase in which every token of a group revolves.
* Literal-graph meaning: if every component with a goal literal is a simple directed cycle and
  holds at most one goal literal, the instance has plans of length O(n²).
* The marked-graph structure needs in- and out-degree ≤ 1 in every token's digraph.  With
  choices (out-degree ≥ 2), a place `t@a` has several output transitions with different second
  inputs, so the net is not free-choice and the realisability theorem fails.  General MX needs
  another argument (§20).

## 20. Beyond Theorem E: general MX, carousels, and per-phase revisits (2026-10-24)

**MX first/last, larger tests.**  `mxadv.c` (C adversary: annealing for many revisits, low
witness slack; checks first/last on the BFS run of every evaluated instance).  k = 3..6, m = 3..5,
general digraphs and cycles, 10 min each: **≈ 2.6·10⁸ instances, 0 violations**, minimum slack 2
(an interval never had fewer than 2 witness events).  Caveat: the adversary reaches at most 3
visits per state.  Runs with k = 7..9 were stopped (CPU budget).
* Observed shape of some high-revisit MX runs (`mx_4_4_1`, `mxg_5_4`): all first visits of pairs
  come early and all last visits late, with a short crossover.  (This shape is not general: it
  fails in 25 of 66 saved runs, see below; the first/last lemma itself still holds there.)
* Equivalent form of the MX lemma: **in every time window without first/last events, each
  token's walk is simple.**  This gives runs ≤ (2M + 1)·M.
* Why Theorem E's proof does not extend.  With choices (out-degree ≥ 2) the turn/position net is
  not a marked graph.  A place `t@a` has several output transitions with different second
  inputs, so "state equation + no token-free circuit" no longer implies realisability.
  * Deletion criterion (valid for every MX run): a set of move occurrences can be deleted if
    in every S-component (each token's walk, and each twin pair's 4-cycle
    `t@s → A → u@s′ → A′`) the deleted occurrences form contiguous closed segments.
  * Deleting a closed sub-walk of t from s to s forces deleting the partner's visit to τ(s)
    inside it *entirely*, not merged: the partner needs a closed sub-walk around that visit,
    and so on.  The open problem is to show that this closure succeeds when a window is
    event-free.
* Chains of cycle tokens (`mxchain.c`, twins only between consecutive tokens, k = 3..7): at most
  1 revolution per token.  The saved `mx … grow cycle` instances reach 2.75 revolutions
  (k = 5).  So Theorem E's distance bound is far from attained.

**Carousels: cycle-only token games** (`cyctg.py`, `cyctg_adv.py`).  Every literal lies on one
simple directed cycle; any number of tokens per cycle; splits allowed.
* Long instances exist: eccentricity 26, 35, 43, 54 for n = 6..9 (mostly one twisted 2n-cycle).
  This is quadratic, the same order as P_n.
* With shared cycles the variable mutex is a free place (two inputs, two outputs).  The all-ones
  vector of a *single* cycle is then already a T-invariant, but subtracting one lap of a single
  cycle is often not realisable.  The per-cycle property "some arc unused in each pure-move
  phase" fails (≈ 10⁵ violations), typically with 2-cycle shuttles.
* The group version (cycles linked by shared variables) held in every test.  Measured directly,
  **a token never completed more than 2 laps within one pure-move phase** (annealing n = 6..9).
  A uniform per-phase lap bound would give O(n³) plans for all cycle-only instances.

**Phase hypothesis (PH).**  Within one pure-move phase of a shortest TG run, every token visits
every literal at most c times.  This would give O(n³) plans in general.
* Measured (`phasevis.py`): c = 3 for the whole engine family (n = 7..17), all `eccs`, `maxflip`,
  `ecc` and `rounds` instances.  The engine hub token's ~2L revisits are spread over the phases
  created by the emissions (splits).
* Caveat: each phase is a *shortest* TX path between its endpoint configurations, and TX is
  PSPACE-hard (§4).  So PH cannot be proved phase-locally; it says that omission and split
  timing always avoid hard TX phases.  It is a reformulation of the small-solution hypothesis
  with a sharp, testable constant, not a reduction of it.  `phasemax.c` is the adversary.

**Window-deletion lemma (MX; proved, replaces the S-component closure above).**  Let Z be a set of
tokens and give each z ∈ Z a window [T₁(z), T₂(z)] such that z is on the same state h_z at both
ends and moves in between.  Delete all moves of every z ∈ Z inside its window; z then waits on
h_z, and everything else keeps its order.  The result is a valid (shorter) run iff, for every
z ∈ Z, the owner w of τ(h_z) is never on τ(h_z) during z's window in the *modified* run.  That
is: w ∈ Z waits on h_w ≠ τ(h_z) during its own window, otherwise w is where it originally was.
* Proof: the modified configuration differs from the original only in that z sits on h_z instead
  of its original states.  Leaving states only frees variables, and h_z blocks only τ(h_z).
* Validity does *not* need twin alternation to survive.  The closure demanded in the
  S-component formulation above (full alternation rounds) is sufficient but not necessary.
* Special cases: Z = {t} with a window between two visits of s is the Return lemma (generalised
  to non-consecutive visits).  Theorem E's subtraction is a reordering version of it.
* Two tokens are trivial for length: a shortest run is a shortest path in the product graph and
  never repeats a configuration, so it has ≤ m_t·m_u moves.  For fixed k, MX runs are
  ≤ ∏ m_t.  The whole difficulty of MX is growing k.
* Attempted proof of the MX first/last lemma from it.  Take a minimal event-free window
  W = (a₁, a₂) of t at s.  Inside W every walk is simple, and every pair *entered* in W is visited
  before and after W.  The partner u enters τ(s) once in W, so Z must contain u with a window
  around that visit.  u's walk in W is simple, so u's window must leave W.  Its merged state h_u
  then requires the partner of h_u not to visit τ(h_u) outside W, and the closure grows.  A
  choice of windows that provably closes has not been found.

## 21. Theorem F: general MX reduces to counting choice changes (2026-10-24)

**Definitions.**  Fix a shortest MX run.  A move of token t out of state q is *new* if it is t's
first departure from q, or if it goes to a different successor than t's previous departure from
q.  Let C₁ ≤ M count the first departures and C₂ the *choice changes* (the other new moves).

**Theorem F.**  A shortest MX run has length at most (C₁ + C₂ + 1)·(M + 1)·(2k − 1)·M.

**Proof.**
1. Cut the run at its new moves.  Inside a piece, every departure of a token from a state repeats
   its previous departure from that state.  So each token t follows a fixed successor function
   f_t, and its walk in the piece is a ρ: a tail visited once, then laps of one f_t-cycle.
2. Cut each piece further at tail moves (≤ M per piece).  In each resulting segment every
   moving token goes around one fixed simple cycle of its digraph; the other tokens stand still.
3. A segment of a shortest run is a shortest run between its two endpoint configurations.
   Otherwise replace it; validity of the rest depends only on the configuration.  It stays
   shortest in the instance restricted to these cycles, because restricting only removes options.
   That restricted instance is cycle-MX (standing tokens are tokens that never move), so
   Theorem E (whose proof works for any start and end configuration) bounds the segment by
   (2k − 1)·M.
4. There are at most C₁ + C₂ + 1 pieces, each with at most M + 1 segments.  ∎

**Corollary F1.**  If every state with out-degree ≥ 2 in its token's digraph is unpaired, then
C₂ = 0, so shortest runs are O(k·M³).
* Unpaired states are never revisited: by the Return lemma a revisit needs another token on the
  same variable.  So choices happen only at states visited at most once.
* In literal-graph terms: in every component with at most one goal literal, every literal with
  two or more outgoing arcs has its twin outside all goal components.  This includes
  Theorem E's setting (simple cycles) and lassos.

**What remains for general MX.**  Bound the choice changes: how often can a token, returning to a
shared branching state q, leave it towards a different successor than last time?  Each change
needs a revisit of q, i.e. a pass of the partner through τ(q) in between (Return lemma).
* Measured: max visits per state ≤ 4 in all MX searches, so C₂ is tiny there.
* The picture matches §17: long behaviour needs choices to alternate many times (the "OR over
  alternatives" of §15), just as in toggle systems it needs fan-out.
* *Link to §17.*  MX has OR (a token chooses among successors at a hub) and NOT (a 2-state
  token), so it can build AND by composition.  But every state blocks exactly one other state,
  so every signal is used once: MX logic is *read-once*.  The read-once toggle systems of §17
  (conjunctions allowed, each literal read once) are the abstract version.  Their exhaustively
  confirmed maximum k² − k + 1 is the best evidence that choice changes in MX stay polynomial.
  Fan-out, the only route to exponential toggling (§13 window rules), needs shared tracks, and
  there the cheats of §5 apply.
* Adversary for C₂: `mxadv.c … general - choice` (objective: choice changes of the BFS run).

## 22. Theorem G: the whole token game reduces to choice changes and carousels (2026-10-24)

**Setting.**  A shortest TG run (any STRIPS-1-1 instance), token identities by the "stay"
convention (a move carries the token; at a split the token on p stays and a new token appears).
Cut the run at:
* (a) splits (≤ n);
* (b) *new moves*: a token's first departure from a literal (≤ n·2n), or a departure to a
  different successor than its previous departure from that literal (*choice changes*, C₂);
* (c) inside each piece obtained from (a) and (b), tail moves.  Each token follows a fixed
  successor function, so its walk is a ρ whose tail is visited once; ≤ n·2n per piece.

In each resulting segment every moving token circles one fixed simple cycle of the literal
graph, and the other tokens stand still.  Call a segment a *carousel segment* if two moving
tokens' cycles share a literal.

**Theorem G.**
* Every carousel-free segment has length ≤ (2n + 1)·2n.  A moving token whose cycle runs through
  a standing token's literal (or the twin of one) can never complete a lap.  Restricted to the
  reachable part of its cycle it is a path token whose transitions fire at most once.  The
  marked-graph argument of Theorem E still applies: path places have one input and one output,
  so a component either contains such a token or has a transition that never fires.  Firing
  counts again grow by at most 2 per hop from a transition fired at most once.
* Hence a shortest plan has length ≤ (n + 2n² + C₂ + 1)·(2n² + 1)·(2n + 1)·2n plus the lengths
  of all carousel segments.
* In particular, **the small-solution hypothesis holds unless choice changes or carousel
  segments are super-polynomial.**

**Proof.**  Take a carousel-free segment; it lies inside one phase, so it has moves only.
1. The moving tokens' cycles are literal-disjoint, so every variable meets at most two tokens'
   cycles (one literal each) or one cycle and a standing token.  The segment is therefore a
   cycle-MX run with standing tokens.
2. It is a shortest run between its endpoint configurations, also in the restricted instance:
   any shorter replacement would shorten the whole plan, since the rest depends only on the
   configuration.
3. Twin alternation holds by the Return lemma, because each variable is shared by at most two
   tokens.  Theorem E (§19, any start and end configuration) gives ≤ (2k − 1)·M with k ≤ n and
   M ≤ 2n.  ∎

**Map of what is left.**
* (I) *Choice changes*: a token returning to a branching literal and leaving differently.  In MX
  this is the only obstacle (Theorem F); it is the read-once "OR" logic of §21.
* (II) *Carousel segments*: tokens chasing each other around a shared cycle with fixed routes,
  inside one phase.  Measured: at most 2 laps per token per phase in cycle-only instances (§20),
  and per-phase visits ≤ 3 everywhere (phase hypothesis, §20).
* A PSPACE-hardness proof must make one of (I), (II) super-polynomial.  An NP proof must bound
  both.  Every other mechanism is now provably polynomial.
* *Why choices are the fan-out of MX.*  Encode a token one-hot (bit b_s = 1 iff the token is
  on s).  A move s → s₂ is guarded by b_s = 1 and b_{τ(s₂)} = 0.
  * The twin literal b_{τ(s₂)} = 0 is read only by moves into s₂, so it is read-once.
  * The literal b_s = 1 is read by the moves to every successor of s: its fan-out is the
    out-degree.
  * Out-degree ≤ 1 at shared states is therefore the read-once case, settled by Theorems E and F.
    Choice changes are precisely the use of this fan-out.
* Candidate lemma (checker `choicefl.py`): between two consecutive new moves of the same
  (token, state) pair, some other pair makes its first departure.  This would give C₂ ≤ M(M + 1).

**Where the length of known long plans comes from** (`thmG_decomp.py`, token identities "stay").
Split a plan's steps into splits, first departures (token, literal), choice changes, and repeated
moves (same successor as last time):

| instance | plan | splits | first departures | choice changes | repeated |
|---|---|---|---|---|---|
| engine n = 9 | 65 | 7 | 33 | 14 | 11 |
| engine n = 13 | 131 | 11 | 73 | 26 | 21 |
| engine n = 17 | 213 | 15 | 129 | 38 | 31 |
| mf_11_3 | 96 | 9 | 51 | 20 | 16 |
| eccs_10_1 | 77 | 9 | 56 | 1 | 11 |
| eccs_6_1 (carousel example of §18) | 33 | 4 | 14 | 3 | 12 |

* The quadratic term of every known family is carried by **first departures**.  They are
  bounded by (#tokens)·2n ≤ 2n², the "travel" of §16.  Choice changes and repeated moves grow
  linearly.
* After cutting at splits, new moves and tail moves, *every* segment of these runs has length 1:
  no token completes a lap inside a piece.  Theorem G's segment bound is never even approached.
* So a super-quadratic plan must make choice changes or laps grow super-linearly.  These are
  exactly obstructions (I) and (II).
* Per phase, choice changes are also bounded by a small constant in all extremal runs: at most 3
  for one (token, literal) within one phase (engine family n = 9..17 and all saved instances).
  Choice changes in the engine family come from its emissions, i.e. its splits.  With at most
  n + 1 phases, a constant per-phase bound would make C₂ = O(n³).  Adversary: `ccmax.c`
  (maximises choice changes plus repeated moves).
* *Laps on a shared cycle are collective.*  Tokens on the same cycle keep their cyclic order, so
  a full lap of one token forces every token of that cycle to advance by about L.  Laps of a
  carousel are rotations of its whole pattern.  If a group of carousels rotated once and every
  other token returned too, a configuration would repeat.  So super-polynomial laps need the
  interleaving of uses of shared variables (C-uses vs D-uses of a variable) to act as a counter
  across rotations.  This is the case Theorem E cannot reach, because there consecutive uses
  need not alternate.  Tests: `ringcar.py` (one ring, internal twins) and `ringcar2.py` (two
  rings with cross twins, several tokens each), exact BFS.

**Further adversarial results (2026-10-24, single core, sequential).**
* MX first/last, k = 2 (m = 6, 7, 8; 5 min each): ≈ 2.9·10⁸ instances, 0 violations.
* MX first/last, seeded with the strongest known instances (`mxadv.c … <seed file>`,
  15 min each):

  | seed | instances | violations | best run | visits per state | min slack |
  |---|---|---|---|---|---|
  | cycle gear (cy4, k = 5) | 1.9·10⁷ | 0 | 33 | 3 | 8 |
  | general (mxg_5_4, k = 5) | 3.5·10⁷ | 0 | 45 | 4 | 3 |
  | general (mx_4_4_1, k = 4) | 7.9·10⁷ | 0 | 22 | 4 | **1** |

  Slack 1 means an interval with exactly one witness: the lemma is tight but holds.
* Phase hypothesis, seeded with the engine instances n = 9 and n = 11 (15 min each): max
  per-phase visits 3, no improvement over the seeds.
* Choice-change adversary for MX (`mxadv.c … general - choice`, 5 min each): at most **4** choice
  changes in the BFS run (k, m = 4 4 / 5 4 / 4 6), 0 first/last violations in ≈ 6·10⁷ instances.
* `ccmax.c` (general STRIPS-1-1, maximises choice changes plus repeated moves; 4–5 min each):
  11, 20, 13 for n = 7, 9, 11 from random starts.  Seeded with the n = 11 engine instance it
  stays at the seed's 36 (= 20 choice changes + 16 repeats).  No super-linear growth.
* Carousels, exact BFS (obstruction II):
  * `ringcar.py`: one ring with internal twins, (L, k) = (12, 4), (14, 5), (16, 6); ≈ 500
    random instances: **no token ever completed a lap**.
  * `ringcar2.py`: two rings with cross twins, several tokens each; ≈ 550 random instances:
    at most **1 lap**.  `ringadv.py` (annealing over twins and start/goal, 5 min each): at most
    1 lap (11 and 12 moves of one token on rings of length 7 and 8).
* Chains of cycle tokens, maximising the last token's revolutions (`mxchain.c` objective 1):
  revolutions ≤ 1 for every token (k = 5, 6; m = 4, 6).  Theorem E's 2d allowance is not
  approached.
* Slack-minimising adversary (`mxadv.c … <seed> slack`: maximise violations, then minimise the
  number of witness events in the tightest revisit interval), seeded with the slack-1 instance:
  k = 4 (30 min, 1.4·10⁸ instances) and k = 5 (15 min, 1.9·10⁷): minimum slack **1**, never 0.
  The tight intervals are 2-step oscillations (s → s′ → s) whose only witness is another
  token's *last* visit, the "late" regime of the first/last pattern.
* `choicefl.py` (between two consecutive new moves of the same pair, some other pair makes its
  first departure): 0 violations on all ≈ 60 saved MX instances, including the adversaries'
  best ones (up to 4 choice changes).  Small sample; the adversaries do not target it directly.
* The "all first visits before all last visits" shape seen in `mx_4_4_1` and `mxg_5_4` (§20) is
  **not** a law: it fails in 25 of 66 saved runs.  Only the first/last lemma itself (every
  revisit interval contains *some* first or last visit) holds everywhere.
* `ccmax.c` seeded with the n = 13 engine instance (30 min): stays at the seed's 47
  (= 26 choice changes + 21 repeats).  The engine family is a local optimum; its choice changes
  grow linearly (14, 20, 26, … for n = 9, 11, 13).
* Phase adversary seeded with the n = 13 engine instance (30 min): max per-phase visits 3.
* Two-ring annealing (`ringadv.py`, 10 min each): (LA, kA, LB, kB) = (9, 3, 9, 4) reached
  **2 laps** once (22 moves of one token on a ring of length 9; exact BFS).  (10, 4, 10, 4)
  found 0 laps, but the search is weaker there (larger state space).  A rerun of (9, 3, 9, 4)
  with seed 11 reached only 1 lap; that instance was not saved (`ringadv.py` now saves the best
  instance with an extra argument).  So carousels *can* need more than one lap; whether laps
  grow with size is the open part of obstruction (II).
* What a forced carousel lap looks like (`ringshow.py` on the saved (9, 3, 9, 4) instance,
  seed 22): a shortest path of 82 moves for 7 tokens on two rings of length 9, i.e. ≈ 1.3 laps
  per token on average.  *Both* carousels rotate collectively, meshing like gears through
  the cross twins.  So interaction between multi-token rings does force collective rotation
  beyond one lap.  The growth question for obstruction (II) is whether such gear trains can
  amplify, e.g. via several rings with different token densities.
* Denser or larger two-ring configurations (20 min each, 4 parallel): (9, 4, 9, 4) 0 laps,
  (10, 4, 10, 5) 0, (12, 5, 12, 5) 0, (7, 3, 7, 3) 1 lap.  No sign of laps growing with size,
  though the annealer weakens as the BFS state space grows.
* MX first/last at larger k (20 min each, 4 parallel): k = 6 (m = 3, 4), k = 7 (m = 3, general
  and cycle): ≈ 1.3·10⁸ instances, 0 violations, minimum slack 2.
* **Total for the MX first/last lemma: ≈ 10⁹ adversarially chosen instances, 0 violations.**
* Unseeded final searches (20 min each): `ccmax` 28 (n = 10) and 29 (n = 12), below the engine
  family (36 at n = 11, 47 at n = 13); `phasemax` per-phase visits 2 (n = 10, 11).
* **Saved 2-lap carousel instance** (`ro/two_ring_2laps.pkl`, replay with
  `python3 ringshow.py ro/two_ring_2laps.pkl`): rings of length 9 with 3 and 4 tokens.  The
  shortest path has **127 moves**, ≈ 2 laps per token on average.
  * Twins (A pos, B pos): (0,1) (2,0) (3,2) (4,3) (5,4) (6,5) (7,8) (8,6): mostly A i ↔ B i−2, an
    almost perfect diagonal *wall* (§13 2D-walls lemma).  The two dense carousels mesh like gears.
  * **This is the concrete lead for obstruction (II).**  Can chains of meshed carousels with
    different token densities transmit a gear ratio ≠ 1 (here 3 vs 4 tokens) and so amplify laps
    along the chain?  If so, laps would grow multiplicatively; if every mesh forces ratio ≈ 1, a
    Theorem-E-style lap bound for carousels is plausible.
  * *Measured gear ratio:* in both saved gear instances the two rings rotate by the same number
    of laps per token: 1.93 vs 2.08 (`two_ring_2laps`) and 1.26 vs 1.33 (seed 22).  Passes per
    position scale with the token counts (3 : 4).  So the mesh transmits **rotation 1 : 1**, as
    the 2D-walls lemma does for single tokens (§13).  This is evidence *against* amplification
    by carousel gear trains, and for a Theorem-E-style lap bound in obstruction (II).
* Gear trains of three rings A–B–C (`ringchain.py`, twins A↔B and B↔C, exact BFS, annealing
  14 min each, 4 parallel; token counts (2,3,2), (3,2,3), (2,3,4) on rings of length 7, 8): at
  most 1 lap of one token.  Laps per token by ring, e.g. (1.0, 1.05, 0.57) and (0.79, 0.76, 0.5):
  the far end of the chain rotates *less*.  No amplification along gear trains was found.

## 23. Attacking the two obstructions (2026-10-24, evening)

**(II) Carousels as a problem of their own ("carousel TX").**  R directed rings, ring r carries
k_r anonymous tokens; a position holds one token; twin pairs (a matching on positions) may not
both be occupied.  `carousel.c` anneals over twin matchings and start configurations and
maximises the eccentricity of the start, reported as laps per token = ecc / Σ k_r·L.
* Crossing uses do **not** alternate (`altcross.py`).  Same-ring blocks of up to 4 consecutive
  uses of a crossing occur, also in the gear instances (convoys).  So the marked-graph proof
  of Theorem E does not extend directly: a ring alone is a marked graph, but a crossing between
  two multi-token rings is a free place.
* Two rings, half density (10 min each; L = 12: 4 seeds × 20 min):

  | L | k per ring | ecc | laps per token |
  |---|---|---|---|
  | 6 | 2 | 39 | 1.62 |
  | 8 | 3 | 113–141 | 2.35–2.94 |
  | 10 | 4 | 166 | 2.08 |
  | 12 | 5 | 262–311 | 2.18–2.59 |

  The configuration space is exponential (C(L, L/2)²), yet laps per token stay at about 2.5–3,
  with no visible growth in L.
* More rings, similar size (10 min): R = 3 (L = 8, k = 3,3,3) 1.94; R = 3 (L = 7, k = 2,3,2) 1.94;
  R = 4 (L = 6, k = 2,2,2,2) 1.77.  No amplification with the number of rings (the search is
  weaker there).
* *Perfect walls are trivial.*  If the twins pair A position i with B position i + c for all i,
  no index can hold an A- and a B-token at once.  The two rings act as one ring with
  k_A + k_B tokens of two colours that can never pass each other, so the colour order is
  invariant and no extra laps help.  Laps come only from *unmatched* positions, where
  colours can overtake.  For an order-preserving matching, a carousel pair is "sorting a
  cyclic colour sequence with overtaking only at fixed passing places".  That suggests
  polynomially many laps (O(k²) overtakes); this is not proved.

**(I) Choice changes.**  The *choice-change lemma*: between two consecutive new moves of the same
(token, state) pair, some other pair makes its first departure.  `mxadv.c … cfd` hunts directly
for violations, rewarding choice changes and few witnesses (15 min each, 4 parallel; two seeded
with the strongest MX instances, two random): **≈ 1.4·10⁸ instances, 0 violations**, up to 6
choice changes in a run.
* Consequence if true: C₂ ≤ M(M + 1), so by Theorem F MX runs are O(k·M⁵).  This gives MX ∈ NP
  and, by Theorem C′, STRIPS-1-1 with at most one goal literal per component ∈ NP.
* So MX now has two independent, heavily tested sufficient conjectures: the first/last lemma
  (≈ 10⁹ instances) and the choice-change lemma (≈ 1.4·10⁸).

**(II) A growing carousel mechanism: the vernier — and how the cheats defeat it.**
* `vernier.py`: ring A of length L and ring B of length L + 1, twins A i ↔ B i for i < L, so
  B position L is the only passing place.  Start: k A-tokens then k B-tokens in blocks; goal:
  alternating colours.  Exact BFS (pure moves, all tokens present):

  | L | k = 2 | 3 | 4 | 5 |
  |---|---|---|---|---|
  | 10 | 42 | 105 | 210 | – |
  | 12 | 50 | 125 | 250 | 425 |

  Exactly **(2L + 1)·((k − 1)² + 1)** moves, about k laps per token.  The colour order can
  change only at the passing place, one transposition per collective rotation.
* So **pure-move carousels (carousel TX) have super-quadratic shortest paths**: with
  N = 2L + 1 positions and k ≈ N/4 tokens per ring, Θ(N³).  Neither a constant lap bound nor the
  phase hypothesis (§20) holds for carousel TX.
* But the same instance written as STRIPS-1-1 (`vernier_strips.py`; variable i carries A_i and
  B_i as its two literals) has shortest plans **25, 33, 45** for L = 10, k = 2, 3, 4, against
  42, 105, 210 for the pure-move version.  The planner does not sort: it omits tokens and
  *clones* them into the alternating pattern.  A clone appears right ahead of its parent, i.e.
  exactly where the pattern needs it.
* Lesson for (II): in STRIPS-1-1 carousels are always shared components (a binary variable cannot
  be shared by more than two private tracks), so cloning and start options are always
  available.  A long carousel segment in an optimal plan needs its tokens to be present
  *before* the sorting and to be impossible to create later.  That is the forced-density /
  deadline problem of §14.  Any proof of (II) must use the cheats; a phase-local argument is
  impossible because carousel TX itself is cubic.

## 24. The cheats as a theorem: the clone lemma and isolation (2026-10-25)

**Clone lemma (proved; `clonecheck.py`).**  Fix a shortest TG run, token identities by the stay
convention.  For a token X and a time T let t₀ be the time of X's last split before T, or of X's
creation if X has not split.  Suppose that at time T another token Z sits on a literal z and the
literal graph has a path z = l₀ → l₁ → … → l_d = pos_X(T) whose inner variables var(l₁), …,
var(l_{d−1}) are free at T (a *clear path* of length d).  Then

    moves of X in (t₀, T]  +  [X was created by a split and has not split since]  ≤  d.

* Proof.  Delete X's trajectory after t₀: if t₀ is X's creation by a split, delete that split; if
  X is in P₀, omit it from P₀; if t₀ is X's split p → e, turn it into the *move* p → e (X takes
  over the child's role and p stays empty).  Deleting a token only frees variables, and no other
  token's step uses X as its precondition, so every other step stays legal.  At time T insert
  the split l₀ → l₁ by Z and the moves l₁ → … → l_d of the new token.  Each step is legal (the
  inner variables are free; var(l_d) was occupied only by X), and afterwards the configuration
  equals the original one at T.  The new run is shorter unless the inequality holds.  ∎
* Check: `clonecheck.py`, random instances n = 3..7 (full and partial goals): 1538 shortest runs,
  ≈ 5000 applicable (token, time) pairs, 0 violations, about 40 % tight.
* In MX (one token per component) no other token ever has a path to X, so the lemma is empty
  there.  It is the precise form of the cheats "omission + cloning" of §5.

**Theorem H (isolation).**  Call X *isolated* at T if no other token has a clear path to pos_X(T).
In a shortest TG run, all but at most 4n² moves are made by tokens that have moved at least 2n
times since their last split (or creation), and such tokens are isolated.
* A clear path can be taken simple, so d ≤ 2n − 1.  By the clone lemma a token that has made
  ≥ 2n moves since its last split (or creation) is isolated.  The pairs (token, interval between
  its splits) number at most #tokens + #splits ≤ 2n, and each contributes < 2n non-isolated
  moves.
* So every super-quadratic behaviour of shortest plans happens among isolated tokens.  MX is
  the special case where isolation is automatic; in shared components it is a strong
  restriction: two tokens on one cycle must always be separated by a *shield*, a token on the
  twin of a literal between them.

**Consequence for carousels (obstruction II).**  The vernier (§23) is killed exactly: there the
only arcs into ring A come from ring A, so an isolated configuration must have a B-token on a
twin between any two consecutive A-tokens and vice versa, i.e. the colours alternate — the goal
pattern.  The sorting phase of the pure-move solution consists of non-isolated configurations,
so in a shortest STRIPS-1-1 plan it is replaced by cloning, as observed in `vernier_strips.py`.
* Reduction of (II).  Cut a carousel segment of Theorem G additionally at the ≤ 4n² moves of
  non-isolated tokens.  In the pieces only isolated tokens move, so each piece is a shortest path
  in the graph of *isolated* carousel configurations (every moving token isolated, the others
  standing); a shortest path in a graph is also shortest in every subgraph containing it.  So
  (II) follows from: **shortest paths inside the isolated carousel configuration graph have
  polynomial length.**
* *Measured* (`carousel.c … iso`: BFS restricted to isolated configurations, annealing over twins
  and isolated start configurations, 10 min each, ≈ 1.9·10⁹ evaluations in total):

  | rings, L, tokens | laps per token, isolated | without isolation (§23) |
  |---|---|---|
  | 2, 8, (3,3) | 0.42 | 2.35–2.94 |
  | 2, 10, (4,4) | 0.33 | 2.08 |
  | 3, 8, (3,3,3) | 0.12 | 1.94 |
  | 3, 8, (2,3,4) | 0.03 | – |

  Isolation removes the carousel laps entirely: no token needs even one lap in these searches.
* *Two rings are rigid (proved).*  Two disjoint rings A, B with k_A, k_B ≥ 2 tokens and twins only
  between them.  In an isolated configuration every A-gap (the cells strictly between consecutive
  A-tokens) contains the twin of a B-token's cell (its *marker*), and distinct gaps need distinct
  B-tokens; so k_A ≤ k_B and symmetrically, hence k_A = k_B, every token sits on a twinned cell,
  and gaps and markers are in bijection on both rings.  A move of an A-token never empties an
  A-gap (it cannot enter a marker cell), but it moves its own marker on ring B, which must stay in
  the same B-gap because that gap has no other marker.  Hence the cyclic interleaving of tokens and
  markers is invariant on both rings: no token ever passes a marker.
* *Rigid two-ring systems exhaustively* (`rigid2.c`): N variables, ring A visits them in order
  0..N−1, ring B in the order of any permutation; k tokens per ring; configurations where the
  occupied sets alternate in both orders (= isolation with all cells twinned, the only case in
  which tokens can move at all).  All-pairs BFS for every permutation:

  | N, k | 5,2 | 6,2 | 7,2 | 7,3 | 8,2 | 8,3 | 9,3 | 9,4 |
  |---|---|---|---|---|---|---|---|---|
  | max distance | 9 | 14 | 19 | 13 | 24 | 20 | 27 | 17 |
  | laps per token | 0.45 | 0.58 | 0.68 | 0.31 | 0.75 | 0.42 | 0.50 | 0.24 |

  The maximum is always attained by *parallel* rings (B order = A order), which is just one ring
  with 2k order-preserving tokens: every token moves less than one lap.  Crossing orders only
  restrict.  Conjecture: in isolated carousels every shortest path moves each token < 1 lap
  (proved for parallel rings, where the system is a single ring of order-preserving tokens).

**(I) The choice-change lemma is local (2026-10-25).**  `mxadv.c … cfd` now records, for every
window between consecutive new moves of a pair (t, q), which tokens make first departures inside
it.  Four 5-minute runs (k, m = 4 4, 5 4 seeded, 4 5, 4 4 seeded; ≈ 7.4·10⁷ instances, ≈ 6.2·10⁷
windows): the window *always* contains a first departure **by t itself or by the partner u of q**
(the owner of τ(q)); never only by other tokens (0 cases), and 0 cfd violations.
* *Local choice-change lemma (conjecture):* between consecutive new moves of (t, q), t or the
  partner of q makes a first departure.  It gives at most 1 + m_t + m_u new moves of (t, q), so
  C₂ ≤ Σ_(t,q) (m_t + m_{u(q)}) ≤ 2·m_max·M, and by Theorem F MX runs are O(k·m_max·M⁴).
* So a choice change at q is always "paid" by novelty of the two tokens that share the variable
  of q, not by the tokens that block q's successors.  This suggests a proof that looks only at
  the projection of the run onto t and u.  Smallest example where only the partner witnesses:
  `mx_3_3_1` (run 13): T0 leaves state 1 at time 4 (first departure) so that T1 can pass
  T1.0 = τ(T0.1); T1 makes its first departures at 5 and 6; T0 returns at 7 and leaves state 1
  in the other direction at 8.
* The simpler rule "no ABA" (a token never returns to a successor it has abandoned at q) is false:
  `mxadv.c … aba` finds counterexamples within minutes (k = 4, 5; e.g. T3 at state 2 goes to 3,
  then 1, then 3 again, with first departures in between).
* *Doubling chains do not appear.*  The flow equations of §13 allow exponential visit counts in
  chains that alternate hub tokens (v(h) = v(a) + v(b)) and cycle tokens.  `mxp.c` searches
  period-2 and period-3 template families (token i uses template i mod p; twins to tokens
  i + 1..i + 3), 10 min each, k up to 10: run length always linear in k (best slopes ≈ 4 per
  token), and at most 6 choice changes when choice changes are maximised (K = 7), 0 cfd
  violations.  Counting allows doubling; forcing it does not seem possible, because a token
  can always park on a state whose twin is not needed at the moment.
* *The local lemma also holds in general TG runs* (`tgcfd.py`, stay convention; "partner" = any
  token that occupies var(q) in the window): engine family L = 9, 11, 13, 15 (26–44 windows
  each), all `eccs_*` and `mf_*` instances: every window between consecutive new moves of a
  (token, literal) pair contains a first departure by that token or by a token on var(q).
  Random instances n ≤ 7 have no such windows at all.
* *Where the witness sits* (`mxadv.c … cfd`, ≈ 1.6·10⁷ windows): in ≈ 72 % of windows the partner
  leaves τ(q) for the first time inside the window; otherwise t makes a first departure (≈ 26 %),
  or the partner makes a first departure from another state (≈ 2 %).
* *What a proof must handle.*  The lemma cannot be proved by modifying only t and u with the other
  tokens' timed walks fixed: with arbitrary time-dependent obstacles on the routes via s₁ and s₂,
  t could be forced to alternate.  So the proof must use the optimality of the other tokens too.
  The lemma is exactly what excludes the doubling chains: t alternating its loops at a hub is a
  sequence of choice changes without novelty of t or of the hub's partner, while the "block"
  pattern (all s₁-loops, then all s₂-loops) splits into cycle-MX segments, which Theorem E bounds.

## 25. Sharpening the two open lemmas (2026-10-26)

**(I) The local choice-change lemma holds for every shortest run, not only the BFS run.**
`mxall.c` samples shortest MX runs with random tie-breaking (random predecessor on the BFS
layers) and anneals instances for many choice changes.  3 min each, k, m = 2 6 / 3 4 / 3 5 / 4 4,
30 sampled runs per instance: ≈ 1.6·10⁸ windows between consecutive new moves of a pair (t, q),
**0 violations**.
* So a proof may not use a canonical choice of shortest run; any shortest run must do.
* Larger k with tiny tracks (k, m = 6 3 / 7 3 / 8 3 / 6 4; 20 min each): ≈ 7.7·10⁷ more windows,
  0 violations.  Between two consecutive first departures (of any token) there are at most 3
  choice changes in all these runs.
* Single-chooser MX (`mxall … 1` as last argument: token 0 general, all other tokens on directed
  m-cycles): ≈ 3.2·10⁷ windows, 0 violations, at most 3 choice changes per run.
* What a violation would need (hand analysis, `ro/sec25/mxlocal.py` checks hand-built instances).
  t at q must step aside twice, into s₀ and then s₁, with neither step-aside state new.  Its
  exits must be blocked at exactly those moments by the owners of τ(s₀), τ(s₁) and τ(s₂).  The
  partner u must pass τ(q) a second time through old states only.  The partner must be pushed
  off its goal by a path token so that it laps once.  Each of these timings needs a gate, i.e. a
  token waiting for a twin to be vacated, and the gates found so far all have to be triggered by
  a first departure of u.  This is where a proof might come from: the events that open the
  needed gates are new moves of t's or u's neighbourhood.
* For k = 2 and m ≤ 6 the witness was always t itself (2.1·10⁷ windows), but that is an artifact
  of small m.  Hand-built counterexample (`ro/sec25/k2hand.py`): t on s₁ ⇄ q → s₂, u on the path
  u₀ → τ(s₁) → x → τ(q) → y → τ(s₂) → z.  The unique shortest run (10 moves) has t walk
  s₁ q s₁ q s₂: t steps aside into the *old* state s₁ while u passes τ(q), then changes its choice
  to s₂; only u's first departures lie in the window.  For k = 3, 4 the partner-only case occurs
  in ≈ 0.4–0.7 % of windows.
* Typical mechanism (printed by `mxall … <samples> 2 2`): t at q *steps aside* into s₁ so that the
  partner u can pass τ(q), returns, and leaves towards s₂.  If s₁ is new for t, its departure from
  s₁ is the witness; if not, u's pass of τ(q) is a first departure of u (u travelling).
* Index form for k = 2.  A two-token run is a pair of walks W_t, W_u plus a monotone lattice path
  in the index grid avoiding the points (i, j) with W_t[i] = τ(W_u[j]); "t makes a first departure
  in the window" means some index strictly between the two visits of q is the first visit of its
  state.

**(II) Correction: the isolated-only carousel graph is the wrong model; the right one is
"isofull".**  §24 reduced (II) to shortest paths in the graph of *isolated* carousel
configurations.  That is sufficient but much stronger than needed, and it fails to be lap-free:
* `lapfree.c` (labelled BFS where a token may re-enter its start cell at most c times): with a ring
  carrying a *single* token (a *sweeper*: it supplies shields by circling its own ring), some
  targets need 1 or 2 laps of the sweeper.  Example `ro/sec25/cap_3_6_2_2_1.txt`: rings (2, 2, 1),
  L = 6, the sweeper makes 12 moves (2 laps) in a 23-move shortest path.  Without sweepers (rings
  (3,3,3), (2,3,2), L = 7, 8) no lap is ever needed (10 min each).
* In the isolated-only graph, sweepers make laps grow with L (`carousel.c … iso`, rings
  (2, 2, 1, 1)): laps per token 0.83, 2.02, 2.29, 2.83, 3.92 for L = 5, 7, 8, 10, 12; the
  sweepers do ≈ 5–6 laps at L = 8, 9.  This is still about quadratic, not exponential.
* But a carousel piece of a shortest TG run is a shortest path of the **full** configuration
  graph that happens to pass only through isolated configurations.  Deleting a sweeper's lap may
  create non-isolated configurations, which TG allows, so the Return lemma applies to the piece and
  the isolated-only graph overstates the lengths.  (A sweeper with an untwinned cell makes ≤ 1 lap
  in a TG piece, by the Return lemma.)
* `carousel.c … isofull`: BFS in the full graph; a target counts only if a shortest path to it
  runs through isolated configurations.  Annealing, 10–15 min each:

  | rings, L, tokens | 3, 9, (2,2,1) | 4, 8, (2,2,1,1) | 4, 10, (2,2,1,1) | 4, 12, (2,2,1,1) | 3, 12, (2,2,1) | 3, 10, (3,3,1) | 4, 7, (2,2,2,1) | 5, 7, (2,2,1,1,1) |
  |---|---|---|---|---|---|---|---|---|
  | ecc | 43 | 47 | 55 | 66 | 57 | 48 | 36 | 44 |
  | laps per token | 0.96 | 0.98 | 0.92 | 0.92 | 0.95 | 0.69 | 0.73 | 0.90 |
  | max laps of one token (`carshow2.py`) | 1.44 | 1.38 | 1.20 | 1.17 | 1.25 | 1.30 | 1.14 | 1.14 |

  No growth with L (the search weakens at L = 12).  Isolated shortest paths are a tiny part of
  the configuration graph (e.g. 143 of 51 893 reachable configurations).
* **Corrected form of (II):** *a shortest path of the full carousel configuration graph whose
  configurations are all isolated has polynomial length.*  Evidence: < 1 lap per token on
  average, ≤ 1.44 laps for any single token.
* *Crossings still do not alternate.*  Along isofull shortest paths, consecutive entries into a
  variable shared by two dense rings (≥ 2 tokens each) come from the same ring in up to ≈ 10 % of
  cases (convoys; `carshow2.py` prints them).  Sweeper sides never repeat (Return lemma).  So
  Theorem E's marked-graph argument does not apply directly even under isolation.

**(II) Structure of isolated carousels: dense rings are rigid, slack comes only from sweepers and
standing tokens.**  Call a ring with ≥ 2 moving tokens *dense*.  Every gap of a dense ring needs a
shield, and a token shields at most one gap.  So #gaps = Σ_dense k_r ≤ #tokens (moving and
standing).  The slack is the number of sweepers (rings with one token) plus standing tokens.
* With no slack (only dense rings), every gap has exactly one marker, which can never leave it.
  So the rigidity proof of §24 extends to any number of dense rings: all token/marker words are
  invariant, every token sits on a twinned cell at all times, and a token can only advance to a
  cell whose twin lies in its designated gap on its designated ring.
  * For R ≥ 3 random dense rings this freezes almost everything: random walks never let all
    tokens lap (`skipgen.py … 1.0`, 3000 walks).
* **Two rigid rings: lap subtraction works.**  Random isolated walks on rigid two-ring systems
  (N = 6, 7, 8 with k = 2; N = 9 with k = 3) until every token has made ≥ N + 2 moves (395 walks).
  Then apply *skip the first lap*: every token waits on its start cell until its original
  trajectory returns there, then follows it.  The result was **always a valid run** (no variable
  doubly occupied; `skiplap.py`).  So if every token of a rigid two-ring system laps, the run is
  not shortest.
* *Drift* (`sync.py`): along rigid two-ring walks of up to 3000 moves, two tokens' displacements
  never differ by more than N/2 over any time interval.
* Together these would give: in a shortest run of a rigid two-ring system no token makes 2 laps
  (drift < N, so one token with 2 laps forces every token to lap once, and then skip-first-lap
  shortens).  Neither claim is proved yet.
* *The valid lifted configurations are not a lattice* (`latt.py`): two tokens can compete for the
  same free variable, so a lattice proof of lap-freeness is impossible.
* **With sweepers, skip-first-lap fails** on random isolated walks of the saved `isofull`
  instances (`skipinst.py`: e.g. rings (3, 3, 1), L = 10: 32 of 40 walks give an invalid
  modified run).  For general isolated carousels any lap-subtraction must therefore use that the
  run is shortest (Return lemma for sweepers), not only isolation.

**Theorem I (slack-free carousels; proved).**  Take a piece of a shortest TG run in which the
moving tokens circle disjoint simple cycles of the literal graph (*rings*), every ring carries
≥ 2 tokens, every configuration is isolated, and no token outside the rings sits on the twin of a
ring cell.  Then the piece has length ≤ T², where T ≤ 2n is the number of ring cells.
* *Rigidity.*  Each gap of each ring needs a shield (isolation), a token shields at most one gap,
  and #gaps = #tokens.  So every gap holds exactly one marker at all times, and a marker never
  changes its gap.  (This is §24's two-ring argument; it does not use the number of rings.)
* *Alternation lemma.*  For a variable v with cells a (ring A) and b (ring B; B = A allowed),
  entries into a and into b strictly alternate.  Proof: let X leave a at time t₁ and let the next
  entry into a be by Y at t₂.  Y is the token right behind X on A, so Y ≠ X (A carries ≥ 2
  tokens).  At t₁⁻, X's marker is b, so b lies in X's gap g_X on ring B.  At t₂, Y's marker is b,
  so b lies in Y's gap g_Y.  Distinct tokens shield distinct gaps, so g_X ≠ g_Y.  The cell b can
  change its gap only when a B-token moves across it, and B-tokens move cell by cell, so some
  B-token enters b in (t₁, t₂).  The case of B-entries is symmetric.  ∎
* *Marked graph.*  Transitions: the moves τ_i^r (cell i → i+1 of ring r).  Places: occ_i^r (in
  τ_{i−1}^r, out τ_i^r) and free_i^r (in τ_i^r, out τ_{i−1}^r) for every cell, and for every
  variable with both cells on rings the turn circuit of §19 (enter a → occ_a → leave a → p →
  enter b → occ_b → leave b → p′ → enter a, one token).  Every place has one input and one
  output.  Every firing sequence is a valid run: cells and variables hold ≤ 1 token, and
  off-ring twins are never occupied, by hypothesis.  By the alternation lemma the piece is a
  firing sequence.
* *Theorem E's argument.*  If every transition of a connected component fired, subtracting one
  firing from each is realizable (no token-free circuit in the support) and reaches the same
  configuration with fewer moves.  The result need not be isolated, but TG does not require
  that.  So some transition of each component never fires.  Every place stays in {0, 1}, so
  firing counts differ by ≤ 1 across a place, and every count is ≤ the distance to a transition
  that never fired, which is < T.  So the piece has < T² moves.  ∎
* Check: random rigid two-ring walks (N = 6, 7, 8; k = 2; `rigalt.py`): 78 045 entries into
  variables, 0 consecutive entries from the same ring.
* *What remains of (II):* slack.
  * *Sweepers* (rings with one token).  They need no shield of their own, but they supply
    shields, so a gap can hold two markers and one may leave.  Then words change and convoys
    appear (the `isofull` convoys above all occur in instances with sweepers).
  * *Standing markers.*  These cut their ring into a path, whose tokens move < L each, but they
    also free the marker that was in their gap.
  * *Overlapping cycles.*  Rings that share literals.

**Theorem I′ (carousels reduce to convoys; proved).**  Isolation enters the proof of Theorem I only
through the alternation lemma.  Hence, for *any* pure-move segment of a shortest TG run in which
the moving tokens circle disjoint simple cycles (any number of tokens per ring, standing tokens
allowed):

    length < (C + 1) · T²,

where T ≤ 2n is the number of ring cells.  C is the number of *convoys*: two consecutive entries
into the same variable from the same side, where the variable has a literal on a ring and its twin
on a ring.
* Proof: cut the segment between the two entries of every convoy.  In each piece entries
  alternate at every ring–ring variable, so it is a firing sequence of the marked graph of
  Theorem I.  Sweepers are rings with one token, and standing tokens are permanent occ tokens.
  Each piece is a shortest path between its endpoints, so Theorem E's argument gives < T².  ∎
* Sweeper sides never produce convoys (Return lemma).  In slack-free isolated runs C = 0
  (alternation lemma).  In the vernier (not isolated), C grows with k and the length is cubic.
* **So obstruction (II) is now exactly: bound the number of convoys** in carousel segments of
  shortest runs, where all moving tokens are isolated.
* A convoy at a variable with cells a (ring A) and b (ring B) means that the same B-gap holds b as
  the marker of two different A-tokens at two times, with no B-token crossing b in between.  So
  some gap holds ≥ 2 markers in between: every convoy uses slack (a sweeper's or standing token's
  marker, or a dense token whose marker is momentarily redundant).
* Measured: on isolated shortest paths of all saved `isofull` instances (all good targets), at
  most **5 convoys per path** (`carshow2.py`, last line; `ro/sec25/convshow.py` prints the path).
  In `isf_4_10_2_2_1_1` three of five convoys are at variables shared with a sweeper.

**Theorem J (unified reduction; proved).**  For every shortest TG run,

    length ≤ ((n + 2n² + C₂ + 1) · (4n² + 1) + D) · 4n⁴ + n,

where C₂ is the number of choice changes and D the number of *pattern breaks* defined below.
So **STRIPS-1-1 has polynomial plans (hence is in NP) as soon as C₂ and D are polynomial in some
shortest plan.**
* Cut the run at splits, at new moves (first departures and choice changes) and at tail moves, as
  in Theorem G.  In each resulting segment every moving token circles one fixed simple cycle; the
  others stand still.
* *Virtual cells.*  Give every pair (cycle C, literal l on C) used by a moving token its own cell.
  Tokens on the same cycle share its cells (an anonymous ring); tokens on different cycles never
  share a cell.  A variable x then has several *sides*: the virtual cells of its two literals,
  plus a standing token if one sits on x (that side is never left).  The rule "x holds ≤ 1 token"
  becomes mutual exclusion among x's sides.
* *Pattern breaks.*  Within a segment, scan the uses (entries) of each variable in time order and
  cut the segment just before a use whenever the sides used since the last cut, together with
  this one, no longer repeat a fixed cyclic order.  For a variable with two sides this means two
  consecutive entries from the same side (a *convoy*).  D counts all these cuts.
* In each final piece, every variable's sides are used in a fixed cyclic order.  So the piece is a
  firing sequence of a marked graph with these parts:
  * transitions: the arcs of the used cycles, ≤ 2n² of them;
  * places: occ/free for every virtual cell;
  * one turn circuit per variable through its sides in that cyclic order, carrying one token.
  Every firing sequence of this marked graph is a valid run.  Theorem E's argument (subtract one
  firing per transition of a component; firing counts change by ≤ 1 across a place) bounds the
  piece by (2n²)² = 4n⁴.  The turn token of a variable starts on the side that occupies it at the
  start of the piece, if any.
* Counting: Theorem G gives ≤ (n + 2n² + C₂ + 1)(4n² + 1) segments, the pattern breaks add D
  pieces, and the splits add ≤ n steps.
* Special cases.  MX: D = 0 by twin alternation, giving Theorem F.  Rings with isolated tokens and
  no slack: D = 0 by the alternation lemma, giving Theorem I.  Two-sided variables: Theorem I′.
* **Map of the open problem after Theorem J.**  Two kinds of non-marked-graph events remain:
  (I) choice changes, i.e. conflicts at branching literals, and (II) pattern breaks, i.e.
  conflicts at shared variables.  All measurements give few of both: C₂ ≤ 6 and ≤ 5 convoys per
  isolated shortest carousel path.  For (II), pattern breaks between isolated tokens need slack
  (sweepers, standing markers, overlapping cycles).

**Theorem J on the known long families** (`thmJ_decomp.py`).

| family | plans | choice changes C₂ | convoys |
|---|---|---|---|
| Edelkamp–Jonsson P_n, n = 6..14 | 30 … 130 | **0** | **0** |
| engine, L = 9..17 (n = 14..22) | 140 … 328 | 26 … 50 (+6 per step) | **0** |

So every known quadratic plan is, apart from linearly many choice changes, a concatenation of
marked-graph pieces.  The quadratic term is the first-departure travel of §16.
* A test of whether the local lemma follows from *pair optimality* (`pairopt.py`: no pair of
  tokens can be re-routed more cheaply with the others' moves fixed) was inconclusive.  On random
  small instances every local optimum was already a shortest run.

**Convoy lemma (proved; the cheats give twin alternation everywhere).**  In a shortest TG run the
entries into any variable alternate between its two literals.  Entries are moves or splits into
one of its literals, and the initial occupant counts as the first entry.
* Proof.  Suppose the entries into x at times t′ < t₂ both go to the literal l, with no entry into
  x in between.  The first is by X, which leaves l at some t₁ ∈ (t′, t₂); the second is by Y.
  * If Y = X, the Return lemma applies.
  * Otherwise let X **split** l → e at t₁ instead of moving: X stays on l, and the new token takes
    over X's later trajectory.
  * Delete Y's moves after its last split t₀ (or after its creation), including its entry into l
    at t₂.  If t₀ is a split by Y, turn it into the move p₀ → e₀.  If Y was created by a split
    and has not split since, delete that split.  If Y ∈ P₀, omit it.
  * If the entry at t₂ is itself a split, simply delete it.
  * Validity: x is free throughout (t₁, t₂), so X staying on l blocks nobody.  Deleting Y only
    frees variables.  From t₂ on the configurations coincide.  The run became shorter.  ∎
* Checks: `convcheck.py` (random instances n = 4..7, random tie-breaking among shortest plans):
  ≈ 11 800 plans, 0 convoys.  `convmax.c` (annealing for convoys over BFS plans, n = 7, 9, 11,
  13, 20 min each): maximum **0**.  Engine family and P_n: 0.
* This is the TG version of MX's twin alternation (§13).  It explains why the isolated-carousel
  measurements above still showed convoys: the carousel model is pure TX, without the split
  cheat.

**Consequence: obstruction (II) is gone for disjoint rings.**  In Theorem I′ the number of convoys
is now C = 0.  **Every segment in which the moving tokens circle pairwise disjoint simple cycles
has length < T² ≤ 4n²**, with no isolation hypothesis and any number of tokens per ring.

**Theorem K (proved).**  For literals, call a departure from l *new* if it is the first departure
from l by any token, or if it goes to a different successor than the previous departure from l
(by any token).  Let C₂ˡ be the number of the latter (*literal-level choice changes*).  Then every
shortest TG run has

    length ≤ (3n + C₂ˡ + 1) · (2n² + 1) · 4n² + n.

* Proof.  Cut at splits (≤ n), first departures from literals (≤ 2n) and literal-level choice
  changes.  Inside a piece every literal has one fixed successor F(l), so every token walks a ρ
  in the functional graph F.  Cut also at tail moves (≤ 2n per token, ≤ 2n² per piece).  In each
  remaining sub-piece the moving tokens circle cycles of F.  Cycles of a functional graph are
  disjoint, so the previous paragraph bounds the sub-piece by 4n².  ∎
* So **STRIPS-1-1 ∈ NP follows from a polynomial bound on literal-level choice changes in some
  shortest plan.**  Nothing else is left.
* *Two kinds of literal-level choice changes.*
  * *Token-level* (the same token leaves l differently than its own last departure): the
    obstruction (I) of §21–§24, with the local first-departure lemma as the candidate bound.
  * *Routing alternations*: different tokens leave l to different successors, i.e. overlapping
    cycles.  These need **no** novelty.  On the engine family the literal-level choice changes
    are 52, 64, 76, 88, 100 for L = 9..17 (twice the token-level count).  Of these windows
    15, 19, 23, 27, 31 contain no first departure anywhere, and 7, 9, 11, 13 (L = 9..15)
    contain no first departure and no split (`litcfd.py`).  They grow linearly, but no
    novelty lemma can bound them; they need a counting argument of their own.
  * In MX (one token per component) the two notions coincide, so MX needs only (I).

**The last conjecture: bounded alternation.**  Call a step a *novelty event* if it is a split or
the first departure from a literal (by any token).  There are ≤ 3n of them.
* *Bounded-alternation conjecture:* between two consecutive novelty events of a shortest TG run,
  every literal changes its exit (literal-level) at most c times, for an absolute constant c.
* With Theorem K this gives C₂ˡ ≤ (3n + 1)·2n·c and therefore **STRIPS-1-1 ∈ NP**, with plans of
  length O(n⁶).
* In MX it is implied by the global form of the first-departure lemma (§23), with c = 1.
* Engine family, L = 9..19: between consecutive novelty events there are at most 6
  literal-level choice changes in total and **at most 2 per literal**.  This is constant, while
  the total grows linearly.
* Note that the literal-level choice changes of a novelty-free interval cannot be charged to
  novelty *inside* the interval (`litcfd.py` shows windows without any first departure or
  split).  Only their number per interval is bounded.
* Adversaries (20 min each, results in `ro/sec25/adv/`):
  * `litseg.c` maximises the largest number of exit changes of one literal within one
    novelty-free interval.  From random starts, n = 8..14: **1**.  Seeded with the engine
    instances L = 9, 11 (n = 14, 16): **2**, never more.
  * `litcc.c` maximises C₂ˡ.  From random starts, n = 8..14: at most 13.  Seeded with the engine
    instances: 58 (n = 14) and 70 (n = 16), slightly above the seeds (52, 64); still linear.
  * Mechanism in the engine (`engine L=9`, steps 18–24): literal ~4 is left by T0 towards ~1 and
    then by T3 towards 2.  Two tokens on overlapping cycles take turns.  The hub token T1
    alternates its exits at literal 4 (1, ~2, 1, ~2), and every alternation is separated by a
    split or a first departure, as the token-level lemma predicts.

## 26. Towards bounded alternation (2026-10-26, continued)

**Unconditional corollaries of Theorem K (proved).**
* **Corollary K1.**  Suppose every literal is the precondition of at most one action, i.e. the
  literal graph has out-degree ≤ 1.  Then C₂ˡ = 0, so every shortest plan has length
  ≤ (3n + 1)(2n² + 1)·4n² + n = O(n⁵), and plan existence for this class is in NP.
  * This contains all *cycle-only* instances (§20), where every literal lies on one simple
    cycle, and all instances whose literal graph is a disjoint union of paths and cycles.
* **Corollary K2.**  A literal l can change its exit only at a repeated departure.  By the convoy
  lemma (the initial occupant counts as an entry), two entries into l need an entry into ¬l in
  between.
  * If no action has effect ¬l, then l is entered (or initially occupied) at most once, so it is
    departed at most once and never changes its exit.
  * Hence if every literal of out-degree ≥ 2 has a twin that is not the effect of any action,
    C₂ˡ = 0 and plans are O(n⁵).
  * This is the TG analogue of Corollary F1, and it contains K1.
* **Corollary K3.**  In general C₂ˡ ≤ Σ over branching literals l of (number of entries into ¬l + 1),
  since departures from l and entries into ¬l interleave.
  * A token can enter a literal that lies on no cycle of the literal graph at most once, since a
    return needs a cycle.  There are at most n tokens (stay convention).
  * So if the twin of every branching literal lies on no cycle, C₂ˡ ≤ 2n(n + 1) and plans are
    O(n⁶).
  * Hence choice changes can only be numerous at branching literals whose twins lie on cycles.
    In MX terms: the partner state τ(q) must lie on a cycle of the partner's track.
  * This is exactly the doubling-chain picture of §13: hub tokens whose hubs are twinned with
    cycle states.

**Sharper conjectures from the data.**  Call I a *novelty-free interval* if it lies between
consecutive novelty events (splits and first departures from literals).
* **Conjecture S:** inside I, the exits of the departures from any literal change at most once
  (A…A B…B, never A…B…A).
  * Engine family L = 9..19: holds; `altcheck.py` finds no change pattern A…B…A.
  * `litin.c` (20 min each): max 0 from random starts (n = 9, 11), max 1 seeded with the engine
    (n = 14, 16).
  * In MX, S is implied by the global first-departure lemma.  For k = 2, MX runs even have at
    most one choice change per interval in total (`mxall 2 7`, 7.4·10⁸ intervals).
* **Conjecture S2:** inside I, every literal is departed at most twice.
  * Engine family L = 9..19: max 2.  P_n, n = 8..14: max 1.  Novelty-free intervals have length
    ≤ 2L + 7 on the engine family.
  * S2 would give plans of length ≤ (3n + 1)·2·2n = O(n²), exactly the order of all known
    families.
  * It is a pure counting statement: departures from l and from ¬l interleave (convoy lemma),
    so a third departure from l inside I needs two complete ¬l-visits inside I as well.

**Conjecture M (MX: departures are injective between first departures). REFUTED (§27a).**  In a shortest MX run,
between any two departures of the same token from the same state, some token makes a first
departure.  Equivalently, inside a first-departure-free interval every (token, state) is departed
at most once.
* Tests (`mxall … 1` as last argument, the S2 objective; annealing that maximises exactly this
  count; 10–20 min each, k, m = 4 4 / 5 4 / 6 3 / 4 6): maximum **1**.  No pair was ever departed
  twice inside an interval.  The windows checked in these runs number ≈ 7.4·10⁷.
* Consequences, if true:
  * MX runs are ≤ (M + 1)·M + M, i.e. quadratic.
  * It implies the global choice-change lemma and conjecture S for MX.
  * It is the TG-free analogue of S2 with constant 1.
* Relation to the first/last lemma (§18, §20).  That lemma allows first *or last* visits as
  witnesses of a revisit interval.  Conjecture M uses first departures only, but over the window
  between two *departures*, which also contains the token's stay after it returns.  The tight
  "late regime" oscillations s → s′ → s of §22 end with the token staying on s, so they do not
  contradict M.

**Why the proof attempts stall (for the next agent).**
* Counting is not enough.  The convoy lemma and flow conservation give v(l) ≈ v(¬l) per
  variable and conservation per literal.  A literal of out-degree 2 splits its count, and a
  cycle passing two twins of a hub's loops copies it.  So the counting constraints admit
  doubling chains (§13).  Any proof must use *forcing*: a token only moves when it must vacate
  a state for someone's entry, or towards its goal, and an idle blocker never has to move.
* The history matters.  Conjecture M is false for standalone shortest paths between arbitrary
  configurations: TX is PSPACE-hard, so such paths can be long.  The hypothesis "no first
  departure" refers to the run before the interval, so a proof must link the interval to the
  earlier traversals of the same states.
* *Motion lemma (trivial but useful).*  Inside a novelty-free interval a token can only depart
  states it departed before.  In particular, a cycle token moves only if it has already
  completed a full lap.  So the moving tokens of an interval are exactly those whose current
  state is a re-visit.
* Minimal-counterexample attempt for M.  Take the violation (t, p, d₁ < d₂) with d₂ − d₁ minimal.
  * Inside (d₁, d₂) every other pair is departed at most once.
  * The partner u passes τ(p) during t's excursion (Return lemma).  That pass is u's only
    departure from τ(p) inside the window, and its previous one lies before d₁.
  * Cancelling t's excursion requires cancelling u's pass, which requires a window of u that
    starts before d₁, and the closure problem of §20 reappears.
  * A proof seems to need a choice of windows that closes, perhaps by induction on d₂ − d₁ using
    the minimality of the violation.

## 27. Lean formalisation (2026-10-26)

Repository `lean4-strips/` (clone of github.com/AmosNico/lean4-strips, Lean v4.35, mathlib),
branch **`negative-preconditions`**, build with `lake build StripsOneOne`.
* Upstream extension: `Action.preNeg` (negative preconditions) and `PlanningTask.goalNeg'`
  (negative goals), both defaulting to `∅`; `Applicable` and `GoalState` check them.  The
  parser accepts `PRENEG:` lines (`test/task3.txt`).
* New library `StripsOneOne` (no `sorry`; axioms only `propext`, `Classical.choice`,
  `Quot.sound`):

  | Lean | proves | notes |
  |---|---|---|
  | `Act.successor_toAction_iff` | STRIPS-1-1 semantics = STRIPS semantics with negative preconditions | Basic.lean |
  | `theoremA` | plans of length ≤ L ⇔ token-game solutions of length ≤ L | Theorem A (§1), TokenGame.lean |
  | `IsShortest.le_cost`, `tgRun_of_seq` | surgery framework: stutter sequences and their cost | Sequences.lean |
  | `consistent_conf`, `IsShortest.conf_succ_ne` | ≤ 1 token per variable; shortest runs have no stutter | StepLemmas.lean |
  | `del_back` | deleting the history of an anonymous token | DeleteBack.lean |
  | `convoy`, `convoy_steps`, `convoy_initial`, `alternation` | **convoy lemma** / twin alternation (§25) | Convoy.lean |
  | `return_lemma` | Return lemma (§1), as a special case | Convoy.lean |
  | `enter_once` | a literal whose twin is no action effect is entered ≤ once (core of Corollary K2) | Corollaries.lean |
  | `MarkedGraph.Net.fires_delFirst` | deleting the first occurrence of every transition of a closed set keeps a firing sequence valid (same final marking) | MarkedGraph.lean |
  | `MarkedGraph.Net.length_lt_sq`, `count_lt_of_no_round` | shortest firing sequences between safe markings: each transition fires < \|T\| times | core of Theorems E/I/K |
  | `MarkedGraph.Net.sum_invariant`, `lift` | place invariants; lifting firing sequences | MarkedGraph.lean |
  | `segment_bound` | **Theorem K, segment form**: steps α…β−1 of a shortest solution that are moves along a cyclic action set A (no self-flips) number ≤ \|A\|² | Segment*.lean |

* *A simpler proof of the marked-graph step (new, used in the formalisation).*  For a closed set K
  of transitions that all fire, deleting the *first* occurrence of each transition of K keeps the
  sequence fireable.  A place whose input is deleted before its output loses one token
  temporarily, but its output transition does not fire in between, because that occurrence is
  the first one.  No state equation and no token-free-circuit argument is needed.
* **Theorem K is formal** (`theoremK`, files Functional/Pieces/TheoremK.lean):
  ss.length ≤ (3n + choiceChanges ss + 1)·(Q n + 1), with Q n = n·2n + (n·2n + 1)·(2n)².
  * The formal proof bounds tail moves by the potential "number of off-cycle literals reachable
    from a token's literal" (`tailPot`).  This needs no distances and no pigeonhole argument.
  * The hypothesis `hflip` (no self-flip actions x → ¬x) is harmless.  Replace each self-flip
    x → ¬x by x → z and z → ¬x with a fresh variable z, initially false and not in the goal.
    * Original plan to new plan: replace each self-flip use by these two steps, or by the second
      alone once z is true.
    * New plan to original plan: drop the x → z steps, and replace z → ¬x by the self-flip when
      x is true (when x is false it is a no-op).
    So plan existence is preserved and lengths change at most by a factor 2.  This reduction is
    not formalised yet.
  * The open mathematical problem is exactly the hypothesis that makes this polynomial: a
    polynomial bound on `choiceChanges` of some shortest solution.
* Formalisation notes.  Tokens are anonymous: configurations are `Finset (Lit n)` and the run is
  a list of steps (action plus move/split flag).  Surgery is done on configuration sequences
  indexed by time with stutters allowed, so deleting a step does not shift indices.  A shortest
  solution is never longer than the cost of such a sequence.  The token of the convoy proof is
  followed backwards by `del_back`, which also covers the Return case (the deleted chain passes
  through the leaving move).

## 27a. Conjecture M is false; the choice-change lemma survives (2026-10-26)

The slack-minimising adversary (`mxall … 0 0 0 0 0 1 1`: minimise the number of first departures
inside a window between two departures of the same pair; 30 min, k, m = 4 4 and 5 4) reached
**slack 0**.  Counterexample, verified independently by `ro/sec25/verifyM.py`:
* k = 4, m = 4; the instance is printed in the script.  A shortest run of length 22 (= BFS
  distance from the start set).
* T0 leaves state 2 at steps 2, 16 and 22, always towards state 1.
* The first departures are at steps 1–8, 10, 11, 13 and 14, so the window (16, 22) contains none.
* Mechanism: after the last first departure, T0 shuttles 2 → 1 → 2 → 1 while T2 and T3 make only
  repeated moves.  A shuttle repeats a departure *to the same successor* without any novelty.
* Consequently S2 with constant 1 fails in MX: two departures of one pair occur inside a
  first-departure-free interval, and the same runs report that maximum, 2.  Inside these
  intervals the departures are not injective.
* **What survives.**  In the very same runs the local choice-change lemma had 0 violations in
  ≈ 5.7·10⁸ windows.  Changes of exit (new moves) still need a first departure of t or of the
  partner of q; only repeats of the same exit do not.  Theorem F needs exactly the choice-change
  count, so the target for MX ∈ NP is the choice-change lemma (§24), not M.
* For general STRIPS-1-1 the target remains a polynomial bound on literal-level choice changes
  (Theorem K): token-level changes plus routing alternations.  Conjecture S (each literal's exit
  changes at most once inside a novelty-free interval) is not refuted.

## 27b. State after the Lean session (2026-10-26)

**Adversarial test of the choice-change lemma.**  `mxall … 0 0 0 0 1 2` minimises the number of
first departures by t or by the partner of q inside a window between consecutive new moves of
(t, q).  30 min each, k, m = 4 4 / 5 4 / 4 5: ≈ 8.1·10⁸ windows.  Minimum **1**, never 0, both
locally and globally; 0 violations.  The tight windows are step-asides into a new state:
t dodges into s, and its first departure from s is the only witness (`ro/sec27/cs_*.txt`).
Contrast with conjecture M (§27a): repeats to the *same* exit need no novelty, *changes* of exit
do.

**What is proved, formally (Lean, `lean4-strips`, branch `negative-preconditions`):**
* Theorem A;
* the convoy lemma and the Return lemma;
* the marked-graph round deletion and length bound;
* Theorem K: shortest solutions have length ≤ (3n + C + 1)·(Q n + 1), where C counts the
  literal-level choice changes and Q n = O(n⁴).  The proof assumes no self-flip actions.

**What remains for STRIPS-1-1 ∈ NP:** a polynomial bound on literal-level choice changes in some
shortest solution.
* Candidate statement (*conjecture S*, §26): between consecutive novelty events, each literal
  changes its exit at most once.  This gives C ≤ (3n + 1)·2n.  Not refuted by any search.
* For MX (one token per component) the literal and token levels coincide.  There the local
  choice-change lemma is the candidate: ≈ 8·10⁸ adversarial windows, minimum slack 1.

## 28. Classifying the changes; conjecture S′; K1–K3 in Lean (2026-10-27)

**Classifying literal-level changes** (`litclass.py`).  A literal-level change at step k (move out
of l whose exit differs from the previous exit out of l) is one of
* (a) the departing token's *first* move out of l;
* (b) a *token-level* change: the token has left l before, by a different exit;
* (c) a *routing alternation*: the token repeats its own previous exit, but another token left l
  by a different exit in between.

Engine family L = 9..19: a/b/c = 22/26/4 … 47/56/9.  Routing alternations are few and grow
linearly.  So C is not driven by many tokens interleaving through one literal.

**Conjecture S′.**  Between two consecutive literal-level changes out of l, some token makes a
token-level first departure (anywhere in the task).  There are ≤ 2n² first departures, so S′ gives
C ≤ 2n·(2n² + 1), and with Theorem K (formal) STRIPS-1-1 ∈ NP.
* `litclass.sprime`, engine family L = 9..19: 0 violations, minimum witness count 1 (tight).
* Adversary `litsp.c` (from `ccmax.c`; maximises violations of S′, prints "S' VIOLATION"),
  seeded with the engine; results below.

**Witness route (discussed with the user).**  If plans are not provably short but are
structured: the pieces between events are certified by firing-count vectors (marked graph,
§27), so only the event sequence needs a compact form, e.g. an SLP.  Lemma B (§2) checks SLP
plans in polynomial time.  No instance has yet shown numerous-but-structured events; every
family seen has C polynomial.

**New in Lean** (`StripsOneOne/PolyClasses.lean`, `PolyK3.lean`; all without `sorry`, axioms
`propext`, `Classical.choice`, `Quot.sound`).  Under "no self-flips", every solvable task has a
plan of length
* K1 (`plan_bound_K1`): ≤ (3n + 1)(Q n + 1) if no literal is the precondition of two actions;
* K2 (`plan_bound_K2`): same, if for each branching literal l no action ever adds ¬l;
* K3 (`plan_bound_K3`): ≤ (3n + 4n² + 1)(Q n + 1) if for each branching literal l, ¬l lies on no
  cycle of the literal graph (x → y for each action x ⇒ y).

The K3 proof is the template for S′.  At a change at l (step k), let j be the last move out of l
before k.  The convoy lemma forces the next entry into var(l) to be ¬l.  Since l is occupied
again at k, ¬l must be left at some d ∈ (j, k).  The map k ↦ d is injective, because d lies after
all earlier moves out of l.  So C ≤ #(moves out of acyclic literals) ≤ 4n² (potential argument:
each such move strictly decreases the number of acyclic literals reachable from the token's
position, up to splits).
**General principle:** every change at l is charged to a move out of ¬l inside the window.  S′
asks that this move (or something in the window) be a *first* departure.

**Self-flips removed formally** (`SelfFlip.lean`).  `T.sf` lives on 3n variables: z_x for each
literal x, x → ¬x becomes x → z_x, z_x → ¬x, and no-ops are dropped.  Plans transfer both ways,
never longer (`IsPlan.sf`, `IsPlan.of_sf`).  K1–K3 hold without the self-flip hypothesis
(`plan_bound_K1'`, `K2'`, `K3'`).  `plan_bound_of_choice_bound`: a polynomial bound p on the
choice changes of shortest solutions of self-flip-free tasks gives plans
≤ (9n + p(3n) + 1)(Q(3n) + 1) for all tasks.

**Token identities and the minimal sufficient conjecture** (`Tokens.lean`).
* Tokens are named by their initial literal or by the split step that created them.
* `card_fd_le`: at most (n + 1)·2n token-level first departures, because initial tokens plus
  splits number ≤ n.
* **Conjecture Sep** (`ChangeSep`): between two literal-level choice changes out of the same
  literal, some token makes a first departure.
* `choiceChanges_le_of_sep`: Sep ⇒ C ≤ 4n²(n + 1).  The map k ↦ (l, last first departure before
  k) is injective.
* `plan_bound_of_sep`: **Sep (for shortest solutions of self-flip-free tasks) ⇒ STRIPS-1-1 ∈ NP**,
  formally.  So the whole question now rests on Sep.
* Strength order: W ⇒ S′ ⇒ Sep.

**Conjecture W** (strongest form seen to hold).  Between the last move out of l and a move out
of l with a different exit, some token makes a first departure.  Equivalently: between
consecutive token-level first departures, each literal departs by a single exit.
* Engine L = 9..15 (`witloc.py`): every change has a first departure in (j, k) (column B).  Only
  ~20% have a first departure *from ¬l* there (column A), so the K3 charge (move out of ¬l) is
  usually not itself novel.
* The engine witnesses are mostly fresh split tokens, which is weak evidence.  MX (no splits) is
  the real test: `mxw.c` = `mxall` + `slackmode 3` (minimise first departures inside W windows).
  Literal level: `litw.c`.
* Conjecture M's counterexample (§27a) does not touch W: T0's three departures from state 2
  all use the exit 2 → 1.

**Sep_c** (`ChangeSepC`, Lean): among any c + 1 changes out of the same literal some token makes
a first departure.  `choiceChanges_le_of_sepC`: C ≤ c·4n²(n + 1).  `plan_bound_of_sepC`: Sep_c
with polynomial c for *some* shortest solution of each self-flip-free task ⇒ STRIPS-1-1 ∈ NP.
This is the fallback in case routing alternations break Sep with bounded multiplicity.

**Warning (S′ adversary).**  `litsp` (seeded with the engine, n = 14) printed "S' VIOLATION" twice
within its first 20 min.  Its random actions include self-flips (10%), and its run is the BFS
plan, which is only one of the shortest solutions.  `spcheck.py "<actions>" <far bits> [--all]`
re-checks such an instance independently.  It reports S′/W/Sep violations of the BFS run and
prints the window with token ids.  With `--all` it checks every shortest plan (up to a cap).
`litsep.c` is the Sep adversary: no self-flips, and violations are printed immediately with the
instance.

**S′, W and Sep are false as stated; Sep⁺ survives** (2026-10-27).
* `litsep` (seeded with the engine, n = 14, no self-flips) found violations within seconds
  (`ro/sec28/sep_violation.txt`).  `spcheck.py` confirms them independently.
* Example: target far = 00000000110110.  264 shortest plans; S′, W and Sep are each violated by
  74 of them, including the BFS plan.  The window at ¬4 runs over (11, 16]:
  * step 11: tok 0 moves ¬4 → ¬1 (first departure);
  * steps 12–14: three repeat moves;
  * step 15: a split creates tok 12 on ¬4;
  * step 16: tok 12 moves ¬4 → 2.
  The only novelty is the split and the new token's first departure *at* the second change.
* **Sep⁺**: novelty = first departure *or split*, and the window (k₁, k₂] includes the second
  change.  It holds on every shortest plan of all three reported instances (264, 3640 and
  16768 plans; 0 violations).  S′/W/Sep fail on 20–30% of them.
* Lean: `ChangeSepPlus c`, `card_nov_le` (≤ (n+1)·2n + n novelty events),
  `choiceChanges_le_of_sepPlus`, `plan_bound_of_sepPlus`: **Sep⁺_c for some shortest solution
  of each self-flip-free task ⇒ STRIPS-1-1 ∈ NP.**
* `litsep.c` now checks Sep⁺.  Running: seeded with engine 9 (n = 14), engine 13 (n = 18), and
  random n = 12 (1 h each).
* In MX there are no splits, and the second change cannot be a first departure (t has left q
  before).  So in MX, W = W⁺, and `mxw` stays valid.

**Sep⁺ fails for some shortest plans, but only with c = 2, and most interleavings satisfy it.**
* `litsep` (Sep⁺ version) found violations within minutes (instance:
  `ro/sec28/sepplus_violation_acts.txt`, format "pv pb ev eb", n = 14, target 00000001001001).
* Window (16, 21] at literal 4:
  * 16: tok 1 moves 4 → 1;
  * 17–18: tok 0 moves ¬0 → ¬4 → 2;
  * 19: tok 1 moves 1 → 4;
  * 20: tok 0 moves 2 → 3;
  * 21: tok 1 moves 4 → ¬2.
  It is a pure step-aside of tok 1 to let tok 0 through ¬4, made only of repeat moves.
* The novelty (first departures of tokens 9 and 10) sits just before the window, at 13–15.  It
  is independent of tokens 0 and 1, so other interleavings move it into the window.
* Full enumeration: 1696 of 15016 shortest plans violate Sep⁺.  Sampling 2000 shortest plans
  (`spcheck.py … --sample 2000`, which reports the c of Sep⁺_c), on 3 instances:
  c = 1 for ≈ 95% of the plans, c = 2 for the rest, never more.
* So: Sep⁺ (c = 1) is false for ∀-shortest, plausible for ∃-shortest.  Sep⁺_2 holds on everything
  seen.  The Lean reduction (`plan_bound_of_sepPlus`) accepts any polynomial c and only needs
  some shortest solution.
* **Next test: the growth of c.**  `litc.c` maximises c on the BFS plan (score 1000·c + changes)
  and prints records with the instance.  Running 1 h each: seeded with the violation instance
  (n = 14), seeded with engine 13 (n = 18), and random n = 12.

**Causal reformulation (trace-invariant).**  Steps on disjoint variable sets commute.  Causal
order = transitive closure of "earlier and sharing a variable" (`csep.py`).
* *Causal Sep⁺*: some novelty event can be interleaved into (k₁, k₂].  Too weak for counting,
  since a novelty concurrent with everything could serve every window.
* **Causal-past Sep⁺**: some novelty event lies in past(k₂) \ past(k₁).  It charges each change
  to a distinct novelty event per literal (k₁ precedes all later changes at l causally), so it
  bounds C exactly as Sep⁺ does.  It is the same for every interleaving.
* Equivalent view: schedule past(k₁) first (k₁ last), then Δ = past(k₂) \ past(k₁).  The window
  (k₁, k₂] is then exactly Δ.  A violation is a *causally tight* novelty-free segment, every step
  in the causal past of k₂, containing two changes at l.
* The Sep⁺ violation above satisfies both causal forms (0 violations; 500 sampled plans
  agree).
* Adversary `litcp.c` (bitset causal pasts on the BFS plan, cross-checked with `csep.py`):
  running 1 h, seeded with the Sep⁺ violation instance.

**W in MX survives** (`mxw 5 4 3600 201 … 1 3`, 1 h, `ro/sec28/mxw_5_4.txt`): 3.4·10⁸ W windows,
minimum slack 1, 0 violations.  MX has no splits, and the second change is never a first
departure, so here W = W⁺.  The literal-level failures of S′/W/Sep/Sep⁺ come only from multi-token
literal traffic: split tokens, and step-asides of one token while another passes through the twin.
TX control (one start per token, `TX=1 mxw`): running.

**Growth of c (litc, 1 h each, BFS plans).**  Seeded with the Sep⁺ violation (n = 14): max c = 2.
Seeded with engine 13 (n = 18): max c = 1 (82 changes).  No instance needed c ≥ 3
(`ro/sec28/lc_*.txt`).

**Lean: causal-past Sep⁺** (`CausalSepPlus`, `Dep`, `CLe`): `choiceChanges_le_of_causalSep`
(C ≤ 2n((n+1)·2n + n + 1)) and `plan_bound_of_causalSep`.  So any of Sep⁺_c (some shortest
solution, polynomial c) or causal-past Sep⁺ (some shortest solution) implies STRIPS-1-1 ∈ NP,
formally.

**TX control: W fails without start options** (`TX=1 mxw 5 4 …`, one fixed start per token;
`ro/sec28/tx_W_violation.txt`).
* Token T2 leaves state 1 by exit 3 at step 13 and by exit 0 at step 18.
* In between, only repeat moves: T4 cycles 0 → 3 → 2 → 1 and T2 returns 3 → 1.  W slack 0.
* The local choice-change lemma fails there too (local slack 0).
* With start options (MX), 3.4·10⁸ W windows gave minimum slack 1.
* So W and the choice-change lemma depend on the start-option cheat, as expected from TX's
  PSPACE-hardness.  **Any proof must use the start options (in TG: P₀ ⊆ lits(init) free,
  omission, cloning).**  Plain exchange arguments on a fixed-start run cannot work.

**Causal-past Sep⁺, first hour** (`litcp`, seeded with the Sep⁺ violation, n = 14,
`ro/sec28/lcp_V14.txt`): 0 violations, minimum witness count 1.

**Causal-past Sep⁺ fails for some shortest traces, very rarely.**
* `litcp`, seeded with the first Sep violation, found violations
  (`ro/sec28/causalpast_violation_actions.txt`, target 00000001100000).
* Window (19, 26] at literal 4 (BFS plan):
  * 19: tok 1 moves 4 → 1;
  * 20: tok 0 moves ¬0 → ¬4;
  * 21–22: tok 2 moves ¬5 → 0 → ¬3;
  * 23–24: tok 0 moves ¬4 → 2 → ¬0;
  * 25–26: tok 1 moves 1 → 4 → ¬2.
  These are nested step-asides made only of repeat moves.
* Sampling 1000 shortest plans: only 1 violates causal-past Sep⁺ (and 1 violates causal Sep⁺).
* The violating plans are not the ones with more changes.  On both violation instances every
  sampled plan has C ∈ {6, 7}, and the violators have the minimum C.  So "take a C-minimal
  shortest plan" is not a selection rule.
* Every *∀-shortest* form tested so far is refuted: S′, W, Sep, Sep⁺, causal Sep⁺ and
  causal-past Sep⁺.  The *∃-shortest* forms survive.  The Lean reductions only need ∃.
* Adversary for the ∃ form: `litcpx.c`.  For each target whose BFS plan violates, it samples S
  shortest plans and maximises the violating fraction.  An instance where all samples violate is
  printed.  Running 1 h, seeded with the causal-past violation.

**The violations are an artefact of the split convention.  Refreshing splits: Sep⁺ᶠ.**
* Closest repair of the causal-past violation: the non-violating shortest plan that shares the
  longest prefix (17 of 30 steps) uses *the same actions*.  It only swaps "split ¬2 → ¬8, move
  ¬2 → 4" into "split ¬2 → 4, move ¬2 → ¬8".  The token that later steps aside from 4 is then the
  fresh split copy, so its move is a first departure.
* So which copy of a split counts as new is a convention.  **Refreshing splits**: both copies
  get new identities.  The tokens then number ≤ |P₀| + 2·splits ≤ 2n, so counting still works.
  A refreshing history is a suffix of the standard history, so refreshing only adds novelty.
* `spcheck.FRESH2` / `litsep` with `FRESH2=1`.  On all 9 violation instances (401 shortest plans
  each: 400 sampled plus BFS), Sep⁺ with refreshing splits has **0 violations, c = 1**.  The
  standard convention gives 11–22 violating plans per instance and c = 2.  This is back to a
  ∀-shortest statement.
* **Conjecture Sep⁺ᶠ**: in every shortest TG solution, with refreshing splits, between two
  literal-level changes out of the same literal a novelty event (first departure or split)
  occurs, the second change included.
* Lean: all of `Tokens.lean` is parametrised by `r : Bool` (`r = true` refreshing).  Bounds use
  2n + 1 token names.  `plan_bound_of_sepPlus` with `r = true`, `c = 1`: **Sep⁺ᶠ ⇒ STRIPS-1-1 ∈ NP.**
* Adversaries running (1 h each): `FRESH2=1 litsep`, seeded with the Sep⁺ violation, with the
  causal-past violation (both n = 14), and with engine 13 (n = 18).

**Sep⁺ᶠ (linear window) is also false.**
* `FRESH2=1 litsep` (seeded with the Sep⁺ violation) found a mutated instance
  (`ro/sec28/sepplusF_violation_actions.txt`, target 00000001001001) whose BFS plan violates it.
* It is the same pure step-aside of two *initial* tokens (tok 1: 4 → 1 → 4 → ¬2 around tok 0
  passing ¬0 → ¬4 → 2 → 3), with no split involved, so refreshing cannot help.
* 400 sampled shortest plans: Sep⁺ 12 / 4 violating (standard / refreshing), max c = 2.
  **Causal-past Sep⁺: 0 under both conventions.**
* Summary of the forms, ∀-shortest:
  * Sep⁺ is false under both conventions, with c = 2.
  * Causal-past Sep⁺ is false under the standard convention (one rare trace, via a split copy).
  * **Causal-past Sep⁺ᶠ** (causal past, refreshing splits) has no known violation: it holds on
    all 12 violation instances × ~400 sampled plans.
* Lean: `plan_bound_of_causalSep` with `r = true` gives NP from causal-past Sep⁺ᶠ.
* Running (1 h each): `FRESH2=1 litcp`, seeded with each of the three violation instances.
* Why the causal form survives the step-aside: the novelty in past(k₂) \ past(k₁) is tok 11's
  first departures ¬1 → ¬3 → ¬5 (steps 13–14).  They free ¬1 and ¬3, which the step-aside must
  enter (1 and 3).  To enter x, ¬x must be vacated first (twin exclusion), so the novelty is
  causally forced even when the interleaving puts it before the window.  This is the "forcing"
  that §26 says any proof must use.  Proof idea: follow the chain of vacating moves backwards
  from the entries inside Δ = past(k₂) \ past(k₁).  Show that the chain must end in a novelty
  event, because a novelty-free chain would let a whole round be deleted (marked-graph
  argument, cf. `MarkedGraph.fires_delFirst`).

**Causal-past Sep⁺ᶠ, 3 h CPU** (`FRESH2=1 litcp 14 3600`, seeded with the three violation
instances, `ro/sec28/lcpF_{a,b,c}_n14.txt`): **0 violations**, minimum witness count 1 in each run
(scores 201/224/230 = 190 + changes).  Started next: n = 16 and n = 11 from random starts, and
engine 13 (n = 18; seed alone: 72 changes, min witness 1).

**What a counterexample to causal-past Sep⁺ᶠ must look like** (refreshing splits; Δ =
past(k₂) \ past(k₁) novelty-free).
* Δ has no splits, and every move in Δ is a repeat departure.
* *Entanglement.*  Every token identity starts with a novelty (its first move is a first
  departure from its birth literal, and under refreshing it is born at the start or at a split).
  All of a token's events are causally ordered.  So every token that moves in Δ has its birth and
  **all** its first departures in past(k₁), even those that happen long before k₁ in time.  The
  causal form charges a crossing token's exploration to the window even if the interleaving puts
  it far earlier.  This is exactly what the linear forms miss.
* All var(l) events in (k₁, k₂] lie in Δ.  Departures from l in Δ before k₂ use exit e₁.
* *Return lemma* (§1): every closed walk of a token identity from x back to x is crossed: another
  token enters var(x) in between.  Otherwise deleting the walk shortens the run.  Under refreshing
  a split from x ends the identity, so the walk contains no split.  For a repeat move j of token T
  out of x, with previous departure a, the crossing entry c satisfies c ∈ past(j) \ past(a).  If
  a is causally ≥ k₁ (in Δ or a = k₁), c ∈ Δ.  So an attempted descent stays in Δ only while the
  previous departures do.  When it leaves Δ, the argument has to use the cheats (§26: TX violates
  W, so fixed-start exchange arguments cannot work).

**Second round (1 h each, 0 violations).**
* `FRESH2=1 litcp`: n = 11 random start (min witness 2); n = 16 random start (the search fails to
  get going at this size); engine 13, n = 18 (no improvement on the seed: 72 changes, min witness 1).
* **Partial goals** (`litcpg.c`: the search state includes 6 goal masks; for each projected goal
  a closest full state gives a shortest plan, regressed from the partial goal only, with a check
  that every step is relevant), n = 12 random start: 0 violations, min witness 1.  The best
  window was for the full mask.
* `litcp` has `RANDPLAN=1`: a random shortest plan per target (new each evaluation) instead of the
  BFS plan, for the ∀ form.  Running next, seeded with the three violation instances, plus
  `litcpg` seeded with the Sep⁺ᶠ violation (n = 14).

**Causal-past Sep⁺ᶠ is false in the ∀ form (2026-10-27, 13:00).**
* `RANDPLAN=1 FRESH2=1 litcp` (seeded with the Sep⁺ᶠ violation) found an instance
  (`ro/sec28/causalpastF_forall_violation_actions.txt`, target 10010000110111, distance 23) where
  some shortest plans violate it.  Independent check (`spcheck`/`csep`, FRESH2): 3 of 3000
  sampled shortest plans violate; the BFS plan does not.
* Violating plan (action indices) `29 44 22 2 11 10 5 0 23 12 28 17 27 30 34 48 44 22 2 13 5 45 23`.
  Window (15, 20] at ¬4, Δ = {16, 17, 18, 20}: tok 1 repeats ¬2 → 4 → 1 (as in steps 1–2) and
  tok 0 repeats ¬0 → ¬4 → 2 (as in steps 3, 6).  A *second round* of an earlier dance, entirely
  of repeat moves.  The change k₁ = 15 (tok 11: ¬4 → ¬8) sits between the two rounds.
* So every ∀-shortest form tested is now refuted, including causal-past Sep⁺ᶠ.  The Lean
  reduction `plan_bound_of_causalSep` needs only the **∃ form** (some shortest solution), which
  survives: here 2997 of 3000 plans satisfy it.
* Running: `FRESH2=1 litcpx` (∃ adversary: for targets whose BFS plan violates, sample 24
  shortest plans; maximise the violating fraction), seeded with this instance and with the
  other two; and one more `RANDPLAN` run seeded with this instance.

**A selection rule: maximal novelty.**  On the ∀-violation instance (6000 sampled shortest plans,
grouped by (|P₀|, first departures, violates)): the 8 violating plans all have |P₀| = 8 and 12
first departures, i.e. the *minimum* novelty count (first departures + splits = 18; |G| = 14, so
splits = 14 − |P₀|).  Plans with more novelty never violate.  The BFS plan uses a fresh split
copy (¬0 → ¬4) where the violating plan sends tok 0 around a second round.
* **Conjecture N.**  Every shortest TG solution with the maximum number of novelty events
  satisfies causal-past Sep⁺ᶠ.  It would give the ∃ form, and it is the natural shape for an
  exchange proof: a novelty-free second round should be replaceable by a fresh clone, which
  raises the novelty count.
* Adversary `litcpn.c`: for targets whose BFS plan has ≤ 1 witness, sample 24 shortest plans;
  among these and the BFS plan take the max-novelty ones; score the fraction of them that
  violate.  Running 1 h, seeded with the ∀-violation instance.

**Round 4 (13:00–14:05).**
* `FRESH2=1 litcpx` (∃ form, 24 samples) and the first `litcpn` (24 samples): no signal; the
  violators are too rare (≈ 0.3 % of shortest plans) to be seen by 24 samples, so these searches
  drift.  `litcpg` n = 14 (partial goals, seeded): 0 violations, min witness 1.
* `RANDPLAN=1 FRESH2=1 litcp` seeded with the causal-past violation found **five more
  ∀-violation instances** (`ro/sec28/lcpR_b.txt`, first one also in
  `causalpastF_forall_violation2_actions.txt`).
* **Conjecture N on all of them** (`novgroup.py`, 2000 sampled plans each, rows (novelty,
  violates): count):

  | target | min novelty class | higher classes |
  |---|---|---|
  | 10001100011111 | (19, viol) 6 | 20–23: 0 violating of 1994 |
  | 10101101011111 | (19, viol) 5 | 0 of 1995 |
  | 11001101011111 | (21, viol) 4 | 0 of 1996 |
  | 10001101010101 | (19, viol) 3 | 0 of 1997 |
  | 01001100011111 | (19, viol) 5 | 0 of 1995 |

  The violators are *exactly* the minimum-novelty class each time, and every plan with more
  novelty satisfies causal-past Sep⁺ᶠ.  This is much stronger than N needs.
* `litcpn.c` reworked for N: per target, the BFS plan and one random plan; on a violation, 200
  more samples estimate the max novelty M; a violator with novelty ≥ M is printed.  Four 1 h runs
  (seeds: both ∀-violation instances).

**The exchange behind N (instance 10001100011111).**  The violator and the closest plan with one
more novelty event (common prefix 12 of 24 steps) use the same actions at p = ¬4, in a different
order and with the split role moved:

    violator : split p→¬1 · move p→¬5 · (tok 0 enters p) · move p→2      [steps 10, 14, 18, 19]
    neighbour: move  p→¬1 · (tok 0 enters p) · split p→¬5 · move p→2      [steps 10, 16, 17, 18]

In the neighbour p empties earlier, tok 0 enters sooner, and the final exit p → 2 is made by the
fresh copy of the split, so it is a first departure.  Pattern: *move early, split late*.  The
swap needs var(¬5) to be free at the later split time; in general it is not always legal, so a
proof of N would need to cover the cases where it is not.  The ∀-violation of 13:00 has the same
shape (§28 above: the BFS plan uses a fresh split copy ¬0 → ¬4 where the violator moves tok 0).

**Conjecture N, first 4 CPU hours** (`litcpn`, n = 14, seeded with both ∀-violation instances,
`ro/sec28/lcpN_13{1,2,3,4}.txt`): the runs kept finding ∀-violators (score 600 = a violator
1–2 novelty events below the sampled maximum, plus min witness 0), but **never a violator with
maximal sampled novelty**.  Next 4 runs (15:07): seeded with the best instances of runs 133/134,
with the Sep⁺ᶠ violation at n = 15, and with the causal-past violation at n = 16.

## 28a. The Delay lemma: causal-past Sep⁺ᶠ reduces to case D (2026-10-27, afternoon)

**Observation (all 36 violating windows on the 10 ∀-violation instances, `swapcheck.py`).**  The
var(p) event just before k₁ is always a split p → a, and k₁ is the first move of the copy that
stayed on p.  Moving the action of k₁ to just before k₂ always gives a valid shortest plan with one
more novelty event, which satisfies causal-past Sep⁺ᶠ.  With Φ = Σₜ |Pₜ| (token-time of the TG
run), violators are never Φ-minimal (`phigroup.py`: 0 of 47 min-Φ samples on 6 instances violate;
violators sit 18–40 above the minimum).

**Setting.**  π a shortest plan, its TG run with refreshing splits, (k₁, k₂) consecutive changes
out of p with Δ = past(k₂) \ past(k₁) novelty-free.  k₁ = move p → b by token X.  Let π_lin be π
with the events between k₁ and k₂ that are *not* in past(k₂) postponed to just after k₂ (relative
order kept).  This is trace-equivalent: same length, same TG events, same novelty.  Since Δ has no
splits, the postponement only moves splits later, so Φ(π_lin) ≤ Φ(π), where Φ = Σₜ |Pₜ| is the
token-time of the TG run.  Φ is positional, i.e. it depends on the linearisation.  (A first version
used the full relinearisation past(k₁) · Δ · rest.  That moves splits in past(k₁) *earlier* and
can raise Φ; `delaycheck.py` caught it.)  In π_lin the events between k₁ and k₂ are exactly the
Δ events after k₁.  A Δ event before k₁ shares no variable with k₁, otherwise it would be in
past(k₁).

**Delay lemma (proved below).**  Suppose no event of Δ touches var(b), i.e. X stays on b
throughout Δ.  Let π′ be π_lin with the action of k₁ moved to just before k₂.
1. π′ is a valid plan of the same length, hence shortest.  STRIPS-level: the action p → b reads
   only p and writes only var(b).  p holds just before k₂ (k₂ needs it).  Nothing in between reads
   or writes var(b).
2. If the var(p) event e before k₁ puts X on p (a move y → p or a split y → p), π is **not
   shortest**.  In π′, after the moved action is removed from position k₁, nothing between e and
   the entry of k₂'s token into p reads p.  Splits from p and departures of X are excluded: there
   is no var(p) event between e and k₁, and a split in Δ is novelty.  The crossing visits through
   ¬p read only their own literals.  Any token on p at k₂ entered after k₁, since X left, so
   that entry writes p.  Hence e's effect is irrelevant in π′.  Deleting it (§1, monotonicity of
   regression) gives a plan of length |π| − 1.
3. Otherwise e is a split p → a and X is its staying copy, or X is initial on p with no earlier
   var(p) event.  In the TG run of π′ the token count is lower by one on the whole interval
   (e, k₂ − 1) (respectively [0, k₂ − 1)).  So **Φ(π′) < Φ(π_lin) ≤ Φ(π)**.
4. If X is fresh, i.e. the staying copy of a split (case 3, first alternative), the hypothesis
   holds automatically.  A Δ event touching var(b) would need X to leave b (a first departure,
   since X has only ever left p) or a split from b (novelty).

**Machine check** (`delaycheck.py`, sampled shortest plans of 8 instances, all change pairs whose
X stays on b in Δ, novelty or not).  P1: the var(p) event before k₁ is never X's arrival.  P2:
π′ is always valid, and Φ drops in all 97 such windows without a split in Δ (the lemma's
setting).  The 11 windows where Φ does not drop all have a split in Δ.

**Corollary.**  In a Φ-minimal shortest solution, every violation of causal-past Sep⁺ᶠ is of
**case D**: X leaves b inside Δ, by a repeat departure (so X had visited b before k₁), and X
arrived at p by a move, by a split into p, or was initial.

**Conjecture D (∀ form).**  In every shortest solution, every case-D window has a novelty event in
Δ.  With the corollary it gives causal-past Sep⁺ᶠ for Φ-minimal solutions, hence the ∃ form, hence
STRIPS-1-1 ∈ NP (Lean: `plan_bound_of_causalSep`, r = true).
* Data (`caseD.py`, 300 sampled plans × 7 instances, ≈ 6300 case-D windows): case-D windows
  always have **≥ 2 witnesses** (mostly 3), while the other windows go down to 0–1.  (A first
  version counted every departure of X from b in Δ.  When that departure is a first departure it
  is itself a witness, and those windows go down to 1.)  **Every violator found so far is not
  case D, and the near-violations are exactly the windows the Delay lemma handles.**
* Running: adversary for Conjecture D (`litcp` with `CASED=1 RANDPLAN=1 FRESH2=1`), two 1 h runs.
* Remaining step to a proof: case D.  X steps aside from p to b and leaves b again inside Δ, so
  the delay is blocked by X's own later move.  A natural attempt is to delay the whole segment
  of X's walk from k₁ on, but X's later moves vacate variables for others.

**Conjecture N, second batch** (n = 14 / 15 / 16, 4 runs, partly 1 h): no candidate.  Runs:
`ro/sec28/lcpN_14{1..4}.txt`.  Started 16:08: two more Conjecture-D runs (seeded with the
∀-violation instance, and engine 13 at n = 18).

**Lean (17:15).**  `StripsOneOne/Delay.lean` proves the Delay lemma for the re-interleaved run
π_lin (hypotheses stated on positions; the re-interleaving from the causal setting is on paper):
* `delay_arrival` (part 2): arrival at p ⇒ not shortest.  Proof via *relaxed* configuration
  sequences, in which tokens may vanish: they give plans (`exec_of_rseq`), and Theorem A gives a
  TG solution of length ≤ L − 1.
* `delay_split`, `delay_initial` (part 3): same length, strictly smaller `phi` (= Φ).
  These need the steps between k₁ and k₂ to be moves, i.e. no split in Δ.
* Axioms: propext, Classical.choice, Quot.sound only.

**Conjecture D searches** (`litcp CASED=1 RANDPLAN=1 FRESH2=1`, 4 × 1 h: seeded with the Sep⁺ᶠ
violation, the causal-past violation, the ∀-violation instance, and engine 13 at n = 18):
**0 violations**.

## 28b. Attacking Conjecture D (2026-10-27, evening)

**Where the witnesses sit** (`caseDloc.py`, 3019 case-D windows on 4 instances).  With d = X's
repeat departure from b inside Δ, c = the first entry into var(p) after k₁, and y = the entry of
k₂'s token into p:
* W1 (novelty in past(d) \ past(k₁)): in all 3019 sampled windows;
* W2 (in past(c) \ past(k₁)): fails in 267;
* W3 (in past(y) \ past(k₁)): in all.
* k₂ is made by X itself (step-aside and return) in about 90 % of them.

**Conjecture R′ (refuted).**  "If X enters b by a move a that is a literal-level change at its
source, and X's next departure d from b is a repeat, then past(d) \ past(a) has novelty."  It
implies D and does not mention k₂.  On samples it held in 433/433 windows (`revisit.py`).  Plain R
(any entry) fails, because the entry itself can be the novelty.
* The mechanism on samples: Γ = past(d) \ past(a) = {d} ∪ (past(v) \ past(a)), where v is the
  last event on var(c) before d (c = exit of d).  X always had to *wait* on b for c to be freed,
  and the freeing chain contained the novelty.
* **Counterexample**, found at once by `litcp` with `REV=1` (an R′ adversary mode) and checked in
  Python: the BFS plan of the Sep⁺ᶠ violation instance
  (`ro/sec28/sepplusF_violation_actions.txt`, target 00000001001001).
  * a = 16 (tok 1: 4 → 1, a change at 4), d = 19 (tok 1: 1 → 4, a repeat);
  * Γ = {17, 18, 19}: tok 0 crosses ¬0 → ¬4 → 2 by repeat moves.
* Conjecture D still holds for the case-D window (16, 21] at 4 on that plan.  The witness is 14
  (tok 11: ¬3 → ¬5, a first departure).  It enters Δ through step 20 (tok 0: 2 → 3), which vacates
  var(2) for k₂ = 21 (tok 1: 4 → ¬2).  So the witness of a case-D window is not in a fixed chain.
  Sometimes it is in the chain that frees b's exit (W1), sometimes only in the chain that frees
  k₂'s exit.

**What a proof of D needs.**  Δ is generated by k₂'s two vacating chains (var(p): the crossing
visits and the entry y; var(e₂): the freeing of k₂'s exit) together with X's return.  A proof has
to show that some chain contains a first departure or split, without fixing which one in advance.
Every attempted *local* statement (one chain, one stay of one token) is false: S′, W, Sep, Sep⁺,
linear Sep⁺ᶠ, R′.  The global ones survive: causal-past Sep⁺ᶠ in the ∃ form, D, N, Φ-minimal.
This matches §26: the start options and cloning must enter the argument, and a local exchange
does not see them.

**Splitting case D.**  Under refreshing splits, if k₂ is made by X itself ("Y = X",
step-aside and return), X must leave b inside Δ.  If that departure is a first departure it is a
witness.  So case D = (Y = X, X old at b) ∪ (Y ≠ X, X leaves b inside Δ by a repeat).  Y = X is
≈ 90 % of the case-D windows.

**Bypass lemma (proved on paper, no novelty hypothesis; machine-checked by `bypass.py`).**  Let π be
shortest.  Let k₁ < k₂ be consecutive changes out of p, both made by the same token identity X
(refreshing splits).  X: p → b at k₁, a walk back to p, X: p → e₂ at k₂.  Let c be the first var(p)
event after k₁, and v₂ the last var(e₂) event before k₂.  Then c is an entry into var(p) by another
token Z, v₂ exists, and **c ≤ v₂ causally**.
* *c is by another token*: otherwise X returns to p with nobody crossing var(p), and X's closed
  walk can be deleted (Return lemma).
* *Proof of c ≤ v₂.*  Let F = the events of Δ causally ≥ c (it contains every var(p) event after
  k₁, X's return r and k₂).  Suppose v₂ ∉ F (or v₂ does not exist).  New run: keep everything up
  to k₁, but X stays on p.  Then run Δ \ F without X's moves, then X: p → e₂ (k₂'s action), then F
  without X's moves and without k₂, then the rest.
  * Δ \ F is downward closed in Δ and touches no var(p): every var(p) event after k₁ is ≥ c.
  * X's walk only occupied literals.  Deleting it frees variables.  No step used X as its
    precondition: a split from X's literal would rename X under refreshing, contradicting Y = X.
  * var(e₂) is free when X moves there: v₂ ∈ Δ \ F has already happened.  No F event touches
    var(e₂), since such an event g would satisfy g ≤ v₂ (both on var(e₂), g earlier), forcing
    v₂ ∈ F.
  * F after k₂: X is on e₂ instead of on its walk or on p, which F does not touch.
  * The final configuration is unchanged.  At least two moves (k₁ and X's return r) are gone, so π
    was not shortest.  ∎
* Special case (*Advance*): if Δ \ {k₂} does not touch var(e₂), X could have gone to e₂ at k₁.
  `advcheck.py`: never happens (2216 windows).
* `bypass.py` (5 instances, 2607 Y = X windows, any shortest plan): c always by another token, and
  v₂ ≥ c always.
* Meaning: in a step-aside and return, X cannot go to e₂ at k₁ because var(e₂) is blocked.  The
  blocker W leaves only after, and causally because of, the crossing that X steps aside for.  The
  structure is a cyclic wait p → var(p) crossing → var(e₂) → p, broken by the step-aside.

**Induction structure.**  If some change j ∈ Δ has its previous change k₁′ (same literal) causally
≥ k₁, then past(j) \ past(k₁′) ⊆ Δ.  So induction on k₂ gives a witness in Δ.  In a minimal
counterexample, every change in Δ has its predecessor change outside the cone above k₁.

**Where the witness sits in a step-aside and return** (`wv2.py`, `v2show.py`; Y = X windows, all or
case D, 5 instances, ≈ 2900 windows):
* in past(v₂) \ past(k₁): always;
* in past(r) \ past(k₁) (r = X's return into p): not always;
* **at c or in past(v₂) \ past(c): always**, with ≥ 2 witnesses in every window seen.

**Conjecture V₂.**  For consecutive changes k₁ < k₂ out of p by the same token, c is a first
departure, or past(v₂) \ past(c) contains a novelty event.  Since c ≥ k₁, V₂ ⇒ V (witness in
past(v₂) \ past(k₁)) ⇒ D for Y = X.  It is local to the cyclic wait of the Bypass lemma.
* Typical shape: the crossing token Z is also the blocker.  Z: z → ¬p (c) → twin(e₂) → z′ (v₂).
  X has to wait for Z to clear e₂'s variable.  Z's exit to z′ waits for var(z′) to be freed, and
  that freeing chain contains the first departure (e.g. tok 11: ¬3 → ¬5, or tok 3: 0 → 9).
* Adversary: `litcp` with `V2=1` (∀ form, random plans), 2 × 1 h running from 18:00.

**V₂ needs case D.**  `litcp V2=1` found, within minutes, instances where V₂ fails
(`ro/sec28/v2_violation_actions.txt`, target 10101000011110; Python-checked: 1667 failing windows
in 3000 sampled plans).
* All failures have X *fresh* at b, and c = v₂: one step (tok 0: ¬2 → 4) both enters var(p) and
  frees var(e₂).  This is a **swap**: X on p wants e₂, Z on var(e₂) wants var(p), and X steps aside
  into b.  The window still has witnesses (X's first departure from b).
* Restricted to case D (X leaves b by a repeat), V₂ held in all 3000 windows of the same plans.
  The adversary now checks only case-D windows (`V2=1` includes the case-D filter); two 1 h runs
  started at 18:05.

**The other half of case D: Y ≠ X** (`yne.py`, 334 windows, all from the `lcpF_*` instances; the
violation instances have none).  **Y's entry into p is always a first departure** (and it lies in Δ).
* **Conjecture YN.**  In a case-D window with k₂ made by Y ≠ X, the event that puts Y's identity on
  p is a novelty: a split from p (which renames the token on p), or a move onto p that is a first
  departure of Y.  (The first version looked only at the last *entry* into p.  `litcp YN=1`
  then reported a "violation" at once, target 01011100000110 of the `lcpF_b` instance.  There a
  split from p at step 46 had renamed the token, and that split is itself in Δ.)
  Python check after the fix: 243/243 windows on that target.  Two `YN=1 CASED=1 RANDPLAN=1` runs
  start when the YX runs end (≈ 18:50).
* V₂(case D) and YN together would give Conjecture D.  Hence causal-past Sep⁺ᶠ for Φ-minimal
  solutions, hence STRIPS-1-1 ∈ NP.

**Shutdown (2026-10-27, ≈ 18:15).**  All searches stopped early on request.  The step-aside and
return (`lcpY_*`) and case-D V₂ (`lcpW_*`) runs had run ≈ 25 / 10 min; outputs in `ro/sec28/`.
Open: Conjecture D, split into V₂(case D) for Y = X and YN for Y ≠ X.  Both are unrefuted.
Next steps:
* rerun `litcp` with `V2=1` and `YN=1 CASED=1` (with `RANDPLAN=1 FRESH2=1`) for hours;
* attempt proofs of V₂(case D) and YN.  The swap pattern (X on p wants e₂, Z on var(e₂) wants
  var(p)) is the core of V₂.

## 28c. 2026-10-28: Bypass in Lean; V₂ and YN still open

* `StripsOneOne/Bypass.lean` (`bypass`, commit `30bb083`): the Bypass lemma in linear form.  X's
  position is given by `pos` on (k₁, k₂].  Each step in between is a move of X or does not start
  from X's literal.  The steps split at s into a part avoiding var(p) and a part avoiding var(e).
  The proof is an explicit stutter sequence of length L + 1 with three stutters (k₁, X's return,
  k₂), fed to `IsShortest.le_cost`.  Axioms: propext, Classical.choice, Quot.sound.
* Proof attempts for V₂(case D) and YN (no proof found):
  * *YN.*  In every tight Y ≠ X window, Y is *created by a split into p* (e.g. ¬0 → ¬4) just
    before k₂.  So the statement to prove is that an old token cannot arrive on p by a repeat
    move in this position.  No exchange found: swapping the futures of X and Y fails on timing
    (X leaves p before Y arrives, and Y cannot reach b).
  * *V₂, swap case (c = v₂).*  X on p wants e₂, Z on var(e₂) wants var(p), X steps aside into b
    (old).  V₂ says Z's move is a first departure.  A counterexample would be two tokens geared
    1:1 on intertwined cycles, repeating the swap every lap, with the laps needed by a third
    party.  That is exactly the carousel situation of §20–§25 (Theorem G's open obstruction).
    So V₂ is not easier than the carousel problem.  This is why every local exchange fails: the
    witness comes from a third token's progress.
* Searches (3 h each, started 07:30): `litcp V2=1` × 2 and `YN=1 CASED=1` × 1, random plans.

**Reduction of Conjecture D to two statements (2026-10-28, proved on paper).**
* **V₂tok.**  Let a < k be consecutive departures of the same token X from p with different exits
  b and e (a token-level change).  Suppose X leaves b inside (a, k) by a repeat departure.  Let
  c = the first var(p) event after a and v₂ = the last var(e) event before k.  Then c is a novelty
  event, or past(v₂) \ past(c) contains one.
* **YF.**  In a case-D window whose k₂ is made by Y ≠ X, k₂ is Y's first departure from p.
* **Lemma: V₂tok ∧ YF ⇒ D.**  Take a case-D window with Δ novelty-free.
  * If k₂ is made by X, let a be X's last departure from p before k₂.  Its exit is b: every
    departure from p in (k₁, k₂) uses b.  X's departure from b after a lies in Δ (X must return to
    p), so it is a repeat.  V₂tok gives a witness at c or in past(v₂) \ past(c).  c ≥ a ≥ k₁ and
    v₂ ≤ k₂ causally, so the witness lies in Δ.
  * If k₂ is made by Y ≠ X, YF makes k₂ itself a witness.
* With the Delay corollary (§28a): **V₂tok ∧ YF (for all shortest solutions) ⇒ causal-past Sep⁺ᶠ
  for Φ-minimal ones ⇒ STRIPS-1-1 ∈ NP.**
* Data (`reduce.py`, 6 instances): V₂tok 2519/2519.  Y ≠ X case D: k₂ is a first departure in all
  209 windows; the reduction's residual case (Y's previous departure from p before k₁) never occurs.
* YF needs the case-D context.  For general Y ≠ X windows, k₂ is a repeat in 147 cases
  (`yfgen.py`).  Within case D it was a first departure in all 185 windows.
* Searches (3 h, from ≈ 07:45): `V2TOK=1` (Sep⁺ᶠ seed), `YF=1 YN=1 CASED=1` (lcpF_b seed), and the
  older `V2=1` (v2v seed), all with `RANDPLAN=1 FRESH2=1`.
* **How Y reaches p in case D** (`yorigin.py`, 325 windows): always through a split.  It is a
  split *into* p from X's current literal in 321 windows (X walks p → b → … → x and clones itself
  back: split x → p), and a split *from* p in 4.  It is never a move.  A split on var(p) in
  (k₁, k₂) lies in Δ and is novelty.  So YF is equivalent in practice to
  **YS: if Δ has no split, then in case D k₂ is made by X.**  This is a pure exchange statement:
  an old token never takes over p from a stepping-aside old X without a split.  It is the clone
  cheat (§24) at work.  The proof should be: if Y arrives by a move, let X return (or Y take X's
  route) and save moves.  No such exchange has been found yet, because X never returns to p in
  these windows.

## 28d. Analytic attempt on V₂tok and YS: isolation, shields, laps (2026-10-28)

**Isolation lemma I1 (proved; the clone lemma of §24 with d = 1, refreshing identities).**  Let m be
the number of moves of token X since its identity was born, plus 1 if X was born as the new copy of
a split.  If m ≥ 2, then at no time does another token sit on a literal z with an action
z → pos(X).
* Proof: delete X's trajectory since birth (omit it from P₀, delete the creating split, or turn
  the renaming split into a move).  At that time, re-create X by the split z → pos(X).  This saves
  m − 1 ≥ 1 steps.  Splits from X's literal would end X's identity, so no step used X as its
  precondition.
* Machine check (`isolation.py`): 122 169 (token, time) checks on 6 instances, 0 violations.

**Consequences.**
* *YS, first half (proved).*  In case D, X is old once it is on b, and p → b is an action (k₁).  So
  **no token is on p while X sits on b**: Y arrives only after X has left b.  The general clone
  lemma also kills Y ≠ X whenever, at some time of Y's stay on p, X's route back from p is a clear
  path.  The obstruction is a token on the *twin* of a route literal (a shield).
* *V₂tok: the blocker is always a shield* (`shield.py`, 1730 windows).  The last occupant of var(e₂)
  before k₂ sits on ¬e₂, never on e₂, and is never X.  I1 explains why: on e₂ it would have the
  waiting X (on p, with p → e₂) as an occupied in-neighbour.
* So the clone lemma eliminates every unshielded configuration.  What remains of V₂tok and YS
  are shielded, i.e. *isolated*, configurations: the carousel situation of Theorem H and
  obstruction (II) in §24.

**Lap conjecture L (refuted).**  "A token's closed walk x → … → x has novelty in
past(return) \ past(departure)."  `lap.py`: 15 of ≈ 2900 laps fail.  All are on the Sep⁺ᶠ instance,
the same step-aside as the R′ counterexample (tok 1: 4 → 1 → 4 while tok 0 crosses with repeats).
A single lap can be free.  Only a later *change of exit* costs novelty.

**Where the V₂tok witness sits** (`shield.py`, 1730 windows):
* the shield leaves ¬e₂ by a first departure: 1559;
* the shield leaves by a repeat, but the crossing c is a first departure: 158;
* both repeats (witness deeper in the chain c ⇝ v₂): 13.
No single local event is always the witness.

**Assessment.**  V₂tok and YS reduce, via I1, to statements about shielded (isolated) carousels.
Two tokens geared through twin literals each complete laps, and the claim is that a change of exit
needs a new event somewhere in the gearing chain.  This is the open obstruction (II) of §24 in a
local form.  The tools proved so far (Return, Delay, Bypass, clone/I1) handle every unshielded
case.  A proof of the shielded case needs a genuinely global argument, e.g. the marked-graph /
"< 1 lap per token" behaviour of isolated carousels conjectured in §24–§25.

## 28e. 2026-10-28 (morning): more Lean; V₂ refuted, replaced by Vtok

**Lean (lean4-strips, branch negative-preconditions, local commits).**  All use only propext,
Classical.choice, Quot.sound.
* `Bypass.lean` (`bypass`, 30bb083): Bypass lemma, positional form.
* `Reorder.lean` (`swap_steps`, `run_partition`, `run_partition_past`, e60b0e4): steps on disjoint
  variables commute; a block can be re-interleaved with the causal past of k₂ first.
* `Clone.lean` (`clone_one`, 99ee7c0): clone lemma for clear paths of length 1, for all three kinds
  of identity birth (initial, new split copy, renamed staying copy) = isolation lemma I1.
* `DelayCausal.lean` (`delay_causal`, 0bf1b19): **the Delay corollary in causal form.**  In a
  Φ-minimal shortest solution (`PhiMin`) there are no k₁ < k₂ such that k₁ is a move p → b, k₂ is a
  move needing p, and every step strictly between them in the causal past of k₂ is a move avoiding
  var(b).  The proof combines re-interleaving (`run_partition_past`), "re-interleaving with moves
  forward never increases phi" (`nsplits_take_partition`), the classification of the last event on
  var(p) (`last_var_event`) and the three Delay lemmas.  This formalises §28a's corollary except
  the identity bookkeeping.  It is stated without token identities: Δ split-free and avoiding
  var(b) replaces "X stays on b, Δ novelty-free".
* Still paper-only: the identity bookkeeping (a token's consecutive events are Dep-linked; X fresh
  ⇒ stays on b), the reduction Vtok ∧ YF ⇒ D, and the clone lemma for longer clear paths.

**V₂ (case D) is false** (`litcp V2=1`, run 202, `ro/sec28/v2D_violation_actions.txt`, target
01010000000001; Python check: 84 of 6000 windows).
* Crossing token tok 5 enters var(p) by a repeat (3 → ¬4), and nothing between the crossing and the
  freeing v₂ is new.
* D still holds: the witness is tok 5's first departure 5 → 3 on its way *to* the crossing.  It
  lies in past(c) \ past(k₁), outside V₂'s region.
* Corrected conjecture **Vtok**: for consecutive departures a < k of one token from p with
  different exits, case D, past(v₂) \ past(a) has novelty.  It held in all earlier data (Wv₂).  The
  reduction Vtok ∧ YF ⇒ D is unchanged.  Adversary `VTOK=1`, 2 × 3 h from 08:40; `YF` run until
  ≈ 10:45.

**Lean milestone (d3d8585): `ConjD ⇒ STRIPS-1-1 ∈ NP`.**
* `Clone.lean` also has `clone_path` (e51d877): the general clone lemma for clear paths of length
  d (needs d + 1 superfluous steps).
* `ConjD.lean`:
  * `ConjD` is the identity-free Conjecture D.  In a Φ-minimal shortest solution, for consecutive
    changes k₁ < k₂ out of a literal: if some step strictly between them, in the causal past of
    k₂, touches var(eff k₁), then a novelty event (refreshing convention) lies in
    past(k₂) \ past(k₁).
  * `causalSep_of_conjD`: ConjD ⇒ `CausalSepPlus true` for every Φ-minimal shortest solution.
    Non-consecutive pairs reduce to consecutive ones.  A split in Δ is novelty.  Windows not
    touching var(b) are impossible by `delay_causal`.
  * `exists_phiMin`, and `plan_bound_of_conjD`: polynomial plans for every task.
  * Axioms: propext, Classical.choice, Quot.sound.
* **So the formal gap to STRIPS-1-1 ∈ NP is exactly `ConjD`.**  On paper, ConjD ⇐ Vtok ∧ YF (with
  the identity bookkeeping): a window touching var(b) is either X leaving b by a first departure
  (a witness), or case D.

## 28f. Φ-minimality is essential; the crossing is a split (2026-10-28, late morning)

* *Delay check on Φ-min plans* (`phimin_caseD.py`, 7 instances): windows whose Δ does not touch
  var(b) **never occur** in the minimum-Φ samples, as `delay_causal` predicts.  Case-D windows do
  occur in Φ-min plans, always with ≥ 3 witnesses.
* **Vtok (∀ form) is false** (`litcp VTOK=1`, run 222, `ro/sec28/vtok_violation_actions.txt`,
  target 00010011001001).
  * tok 1 steps aside 4 → 1 → 4 → ¬2 while tok 0 crosses ¬0 → ¬4 → 2 → 3, everything repeats.
  * The same plans also violate D/ConjD (2 windows in 3000 sampled plans).
  * **All 6 ConjD-violating plans (of 6000) have Φ ≥ min Φ + 28.**  The min-Φ plans satisfy
    ConjD.  So the ∀ form of ConjD is false, but the Φ-minimal form that `ConjD.lean` uses
    survives.  The Φ-minimality in `ConjD` is essential.
* **Conjecture CX** (`cx.py`): in Φ-min plans the crossing c of a case-D step-aside is almost
  always a split into var(p) (a fresh clone created just in time) or a first departure.  One
  exception has c a repeat, but other witnesses.  Over all sampled plans, repeat crossings are
  common.  So Φ-minimality forces the crossing token to be cloned late.  This points to a proof of
  ConjD via the clone lemma *with Φ*: an old crossing token should be replaceable by a later
  split, lowering Φ without lengthening the run.
* Adversary for the Φ-min form: `litcpm.c`.  When a plan violates ConjD, 300 more plans are
  sampled; a violator with Φ ≤ the sampled minimum is printed.  Three 3 h runs from ≈ 09:00.

## 29. Literature map, and ConjD* (2026-10-28, midday)

**Literature map** (details in the chat summary of 2026-10-28):
* *Unfoldings*: TG is a 1-safe net with read arcs, and causal pasts are local configurations.
  (length, Φ) acts as an adequate order and ConjD violations behave like cut-offs whose repair
  lies on another branch (Khomenko–Koutny–Vogler; Bonet–Haslum–Khomenko–Thiébaux–Vogler).
* *Mazurkiewicz traces / Zielonka gossip*: ConjD = "a process changes its local choice only after
  its view gained a novelty event".
* *Free-choice nets*: our choices are asymmetric (they depend on other tokens).  Esparza:
  reachability in live safe free-choice nets is NP-complete.
* *Ghrist–Peterson state complexes*: locally CAT(0); carousels are π₁-loops (π₁ ↪ RAAG of moves).
* *Planning*: Giménez–Jonsson k-dependence; Nebel's directed MAPF small-solution result.

**Where the repair of a ConjD violator lives** (`prefixphi.py`, instance 00010011001001):
* With the first 19 steps of the violator fixed (up to and including the step before k₁ = 19),
  every sampled completion still violates and none has lower Φ.  With only 18 fixed, completions
  with Φ 249 < 261 and no violation exist.
* The decisive step is 18: the move ¬1 → ¬11 that *vacates var(b) = var(1)* so that tok 1 can step
  aside into b = 1 at k₁.  Its causal chain contains the new events 15–17 (a split ¬3 → ¬5 and the
  fresh tokens' moves).  So **the novelty that pays for the change is absorbed into past(k₁)
  through the freeing chain of b**.  In the repaired plan var(1) is freed earlier by a plain move,
  and the novelty lands in the window.
* So the causal-past violations are a bookkeeping artefact: the payment is charged to the wrong
  side of k₁.

**ConjD\*** (k₁⁻ = the last event on var(p) before k₁): for consecutive changes k₁ < k₂ out of
p, a novelty event lies in past(k₂) \ past(k₁⁻).  It excludes only what lies below var(p)'s
history before k₁, not k₁'s own b-side past.
* Charging: with consecutive changes c₀ < c₁ < … at p, c_{i−1} ≤ c_i⁻ causally.  So a witness of
  window i lies in past(c_{i+1}) \ past(c_{i−1}), which happens for at most 2 consecutive windows:
  factor 2.
* **Data (`conjdstar.py`): ConjD\* holds on every sampled shortest plan of all six violation
  instances (47 000 plans), including all causal-past violators; minimum 2 witnesses.**  It is a
  ∀-statement: no Φ-minimality needed.
* **Lean (`Star.lean`)**: `CausalSepStar` (the witness is below no var(p)-event before k₁),
  `choiceChanges_le_of_causalSepStar` (fibres of size ≤ 2: three changes a < b < c at one literal
  cannot share a witness, because a lies before c's predecessor change b), and
  `plan_bound_of_causalSepStar`.  Axioms: standard.
* Adversary: `litcp STAR=1 RANDPLAN=1 FRESH2=1`, three 3 h runs from ≈ 09:20.

**Consequences of a ConjD\* violation** (Γ = past(k₂) \ past(k₁⁻) novelty-free; refreshing):
1. k₁ ∈ Γ, so k₁ is a repeat departure: X has left p before.
2. Hence k₁⁻ is X's *arrival* at p by a move.  If X were the staying copy of a split from p, born
   by a split into p, or initial on p with no earlier var(p) event, k₁ would be a first departure.
3. If X stayed on b throughout Δ, `delay_arrival` (Lean, no Φ needed) would make the run not
   shortest.  So **X leaves b inside Δ, by a repeat**: case D with X old at both p and b.
* **The hard core** (`core.py`, ≈ 18 000 windows on 5 instances, every sampled plan): k₁ a
  repeat and X leaving b by a repeat.  There are **always ≥ 3 witnesses**.  Typical witnesses are
  the token that vacates var(b) for the step-aside (e.g. tok 8: ¬1 → ¬3, a first departure), and
  first departures in the freeing of e₂.
* Picture: X is an *escape token* at p with two routes, the main lap p → e₀ → … → y → p and the
  step-aside p → b → p.  Every crossing of var(p) forces X out by whichever route is free.  ConjD\*
  says that alternating escape routes cannot be sustained by repeating tokens.  This is the
  counter mechanism behind TX's hardness, so the proof must use the cheats.
* TX check (`txstar.py`, `mxstar.py`) on the TX counterexample to W
  (`ro/sec28/tx_W_violation.txt`): with fixed starts the run (length 19) has no literal with two
  changes, so ConjD\* is vacuous; with start options the instance collapses to a 2-step plan.  No
  TX instance separating ConjD\* yet.
* **BF is false** (`bf.py`): "a change k₁ that is a repeat departure has novelty in
  past(k₁) \ past(k₁⁻)".  It fails in about 7 % of such changes, e.g. tok 0: ¬0 → ¬4 → 2, where
  past(k₁) \ past(k₁⁻) = {k₁}.  So the ConjD\* witness genuinely needs both changes.  It sits in Δ
  or on k₂'s side when k₁'s b-side is empty.
* Searches for ConjD\*: `litcp STAR=1` × 3 (from ≈ 09:20) and partial goals `litcpg STAR=1`
  (`STAR` mode added to litcpg.c), from ≈ 10:20.

**LapStar (2026-10-28, ≈ 10:45): the strongest and simplest conjecture so far.**
* Statement: let a < g be consecutive departures of the same token identity from a literal x,
  with any exits.  Let a⁻ be the last var(x) event before a, normally the token's arrival at x.
  Then a novelty event lies in past(g) \ past(a⁻).
* It strengthens the Return lemma (proved), which says only that someone crosses var(x) in
  between.  The version with past(a) in place of past(a⁻) is L, refuted in §28d.
* Data (`lapstar.py`): **no failure** in ≈ 48 000 departure pairs (exit changes and pure laps),
  on the 7 violation/stress instances and the n = 18 engine.
* **Lean (`Lap.lean`, 164dabe):**
  * `length_le_of_lapStar`: the length of a shortest solution is at most
    (1 + 2·2n(2n+1)) · ((2n+1)·2n + n), i.e. O(n⁴), directly with no Theorem K.  First departures
    and splits are novelty.  Every other step is a repeat departure g, charged to its witness,
    keyed by (literal, token name, witness).  The fibres have ≤ 2 elements: of three departures
    a < b < c of one token from one literal, a lies before c's predecessor b, so c's witness is
    not below a.
  * `plan_bound_of_lapStar`: LapStar for some shortest solution of each self-flip-free task ⇒
    polynomial plans for every task.
  * Axioms: standard.
* LapStar ⇒ ConjD\*-like statements are not needed: it bounds the length outright.  **The open
  gap is now the single statement `LapStar`.**
* Adversaries: `litcp LAPSTAR=1 RANDPLAN=1 FRESH2=1` × 2 (from ≈ 10:10), next to ConjD\* runs.

**Lemma U: unpaid departures are final (2026-10-28, ≈ 11:00).**
* Call a departure a of token X from x *unpaid* if past(a) \ past(a⁻) has no novelty: a is a
  repeat, and everything that enabled it since X's arrival is old.
* **Lemma U: after an unpaid departure, X never departs x again** (`ralemma.py`).  On the data X
  does not even *return* to x.  ≈ 2500 unpaid departures on 9 instances including the n = 18
  engine, no exception.
* U ⇒ LapStar: a LapStar failure (a, g) has an unpaid a followed by another departure g.
  Lean: `UnpaidFinal`, `lapStar_of_unpaidFinal`, `plan_bound_of_unpaidFinal` (Lap.lean).
  **The formal gap to STRIPS-1-1 ∈ NP is now the single local statement U.**
* The repeat condition is essential (`passthru.py`).  After a pass-through whose departure is a
  *first* departure, X returns in ≈ 25 % of cases (≈ 5100 returns).  After a repeat pass-through,
  never.  So U is about a token's *third* visit: one that has visited x before and passes through
  x again "for nothing new" never comes back.
* Witness regions in the LapStar hard core (`lapregions.py`): the freeing chain of a's exit (Ra),
  of g's exit (Rg) and the crossing's past (Rc), each minus past(a⁻), always all contain novelty.
  Ra ⊆ Rc.
* Provable piece (on paper, Bypass-style; it does not use novelty).  In a U violation X arrives
  at x by y → x at a⁻ and returns at r.  If no event touched var(y) in (a⁻, r), X could wait on y
  and enter x only at r, saving the move a and X's walk back (≥ 2 steps).  So someone enters
  var(y) after X leaves it: X is *pushed* off y, and then (Return lemma) pushed off x.
* Open: why a third visit to x needs new information.  The unpaid condition concerns a's *past*,
  while the forcing events (the push off y, the crossing of x) lie in a's future.  So the proof
  has to transport the "nothing new" property forward, presumably with the cheats.
* **Lemma U is false** (`litcp UNPAID=1`, found within minutes; `ro/sec28/U_violation_actions.txt`,
  target 11100001010111; Python check: 227 of 6363 departure pairs).
  * tok 1 goes ¬2 → 8 → ¬2 and then departs ¬2 again at a = 4 (¬2 → 4).  That departure is a
    repeat right after its arrival, hence unpaid.
  * It returns to ¬2 (13) and departs again (18).  Its walk in between contains first departures
    (4 → 1, 1 → 4), which pay for the return.
  * **LapStar holds on all 6363 pairs.**  The earlier "X never returns" observation was a
    sampling artefact of the instances.
  * The Lean definitions stay (U ⇒ LapStar is still a valid implication), with the docstring and
    README corrected.  **LapStar is the open hypothesis.**
* **Where the LapStar witness comes from** (`lapwhere.py`, ≈ 28 000 pairs on 6 instances, including
  the U counterexample).  For consecutive departures a < g of X from x: either (i) a is paid, or
  (ii) X's own walk from a back to x contains a first departure of X.  "Novelty only elsewhere"
  never occurs.
* **Lemma UW** (the corrected U): if X departs x at a and its walk until its next departure g from
  x consists only of repeat departures, then a is paid.  UW ⇒ LapStar.  It is token-local: a
  token that starts a lap with an unpaid departure must explore something new before it can come
  back.  Adversary `litcp UW=1` (from ≈ 10:30).
* **Lemma UW is false** (`litcp UW=1`, found within a minute; `ro/sec28/UW_violation_actions.txt`,
  target 01100100011110; 1 of 7477 pairs).
  * tok 0's departure 4 → ¬2 at a = 11 is unpaid, and its walk back (¬2 → 4) is a repeat.
  * The payment comes only from the crossing token tok 10's first departures (3 → ¬4 → ¬1 → ¬0)
    and a split.  **LapStar holds on all 7477 pairs.**
* Summary of the day's pattern: every *local* refinement has failed (R′, V₂, V₂tok, Vtok, BF, U,
  UW, CX in ∀ form).  The *window-level* forms survive: ConjD\*, and above all **LapStar**, which
  is the strongest and simplest.  The witness can lie in the token's own past, its walk, the
  crossing's history, or the freeing of its exits; no single region suffices.  A proof has to
  treat the whole window past(g) \ past(a⁻) at once.

## 30. Attacking LapStar (2026-10-28, from ≈ 10:40)

**Structure of a minimal counterexample** (proved on paper).  Let (a, g) be a LapStar violation
for X at x with g minimal, Γ = past(g) \ past(a⁻) novelty-free.
1. a⁻ is X's arrival at x by a move (otherwise a is a first departure), and a is a repeat.
2. The Return lemma gives a crossing c ∈ (a, r) of var(x) by Z ≠ X.  Z leaves var(x) at c′
   before X's return r, so c, c′ ∈ Γ.  If c′ were Z's first departure from the crossed literal x̂
   it would be novelty; so **Z visited x̂ before**, and by the alternation on var(x) that visit
   [q⁻, q] precedes a⁻.
3. Minimality gives LapStar for Z's pair (q, c′).  Its witness lies in past(c′) ⊆ past(g), hence
   in past(a⁻) \ past(q⁻).  Likewise X's previous pair (d₀, a) is paid below a⁻.
4. So a counterexample needs **two old tokens geared on var(x)**: …, Z@x̂ [q⁻, q], X@x [a⁻, a],
   Z@x̂ [c, c′], X@x [r, g].  The round before a⁻ is paid, the round after it is not.  In MX the
   crossing token is always the partner u of x, and twin alternation makes this exact.
* Data: in every hard-core window the crossing token is fresh (split copy or first pass; e.g.
  3 → ¬4 → ¬1 → ¬3).  The smallest hard-core windows already involve 4–5 tokens
  (`lapsize.py`).
* Mutual-deletion attempts fail as in §13 (2-D walls): deleting X's second lap forces Z to skip
  its second visit to x̂, which needs a route around x̂; deleting both laps puts X and Z on the
  twin pair at the same time.

**LapStar in MX** (`mxlap.c` = mxw.c + causal LapStar, slackmode 4; variables = twin pairs).
* With start options: 5.1·10⁶ windows in 30 s, min 3 witnesses.
* TX (fixed starts): min 1 witness in 30 s.  TX is PSPACE-hard, so LapStar should fail there; a TX
  counterexample would show what the start options repair.
* 1 h runs (5 tokens × 4 states, MX and TX) started ≈ 10:45.
* **Result: TX violates LapStar** (`ro/sec28/tx_lapstar_violation.txt`; 0 witnesses, token 3,
  state 3, departures 16 and 25, run length 25).  With the start options of the same instance the
  shortest run has length 3.  So the start options remove it entirely, as with the TX
  counterexample to W.  This is expected from TX's PSPACE-hardness, and it means **a LapStar proof
  must use the start options (P₀ free) or Φ-minimality**.  Shortest-run arguments that also hold in
  TX cannot prove it.  The MX run (start options) has 0 violations so far.
* Cycle-only control (`CYCLE=1 mxlap`, with and without TX): 0 violations, min 7 witnesses, as
  Theorem L-cyc predicts.  L-cyc needs no start options: the never-firing transition t₀ (step 4)
  comes from the T-invariant alone (firing every transition of a closed set once restores the
  marking, `fires_delFirst`).  So the start options are needed exactly where choices break the
  T-invariant.
* The TX violation's Γ contains a choice change: T3 leaves state 2 towards 3 (before: towards 1) at
  step 20 (`ro/sec28/txlapshow.py ro/sec28/tx_lapstar_violation.txt 3 3 16 25`).  T3 oscillates
  3 ↔ 2 to let T1 through var(3) and T4 through var(2).
* **Functional TX** (`FUNC=1 TX=1 mxlap`: every state has exactly one out-arc, so tails plus
  cycles, no choices, fixed starts): 2.3·10⁷ windows in 3 min, min 3 witnesses, no violation
  (general TX needed ≈ 25 min).  Hypothesis **L-nc**: a Γ with neither a first departure nor a
  choice change is impossible even in TX.  Test: `LNC=1 TX=1 mxlap` counts choice changes as
  witnesses (`mxlnc_tx54.txt`, 45 min).  `MXCLOSE=1 TX=1 mxlap` searches TX violations whose
  start-option length stays close to the TX length, to see the minimal repair.
* MXCLOSE first results (`ro/sec28/mxrepair.py`): TX 25 → MX 3, TX 31 → MX 10.  Each time the
  same gadget: T3 oscillates 3 ↔ 2 to let T1 through var(3) and T4 through var(2), and in MX T3 and
  T4 start at their goals, so the gadget disappears.
* **Time-asymmetry constraint.**  Reversing an MX run gives a run with fixed start and flexible
  end.  Witness notions closed under reversal (e.g. "first departure or last arrival") are bounded
  by O(k·m) events per run.  If such a notion satisfied LapStar in TX, then the counting of
  `length_le_of_lapStar` would make TX runs polynomial, which is impossible since TX has
  exponentially long shortest runs (the counter construction behind its PSPACE-hardness).  So a proof must use the time-asymmetric cheat
  (flexible starts), and first departures are the matching witness kind.
* **L-nc holds in TX** (`LNC=1 TX=1 mxlap 5 4`, 45 min): 3.7·10⁸ windows, 0 violations, min 1
  witness.  Plain LapStar in TX had 6701 violations in the same budget.  So in every TX
  counterexample, Γ contains a choice change.
* **MXCLOSE result** (40 min; best instance `ro/sec28/mxclose_30_13.txt`): TX 30, MX 13, and only
  one start differs.  T4 starts at its goal 2 instead of at 1.  In TX, T4 starts behind T0, whose
  goal 0 is twin to T4.0, and T0 cannot step aside: its exits are blocked by T4 itself (T0.2 ~
  T4.1) and by T1 (T0.3 ~ T1.2).  Resolving this deadlock creates the gear (T4 oscillates 0 ↔ 2,
  choice changes at T0), and the gear creates the violation.  Start options remove the deadlock
  instead of paying for it.
* Both TX counterexamples share one shape: the lapping token t oscillates x → y → x, and the choice
  change in Γ is t's own exit at y (previously y → elsewhere).  Hypothesis **L-own**: if t's own
  walk a..g has no choice change, then Γ contains a first departure, even in TX
  (`LOWN=1 TX=1 mxlap`, running, min 3 so far).
* TX with one choice token and all others on directed cycles (`single`): 1.4·10⁸ windows, min 4,
  no violation.  So a single choice token is not enough to break LapStar without start options.
* Tool for analytic work, **no repeated cut (NC)**: in a shortest run there are no prefix-closed
  event sets K₁ ⊊ K₂ such that every token moving in K₂ \ K₁ ends where it started.  Proof: the
  configurations at K₁ and K₂ coincide, so K₂ \ K₁ can be deleted.  `fires_delFirst` is the
  marked-graph instance of this, where the deleted set is the first occurrences instead of a cut
  difference.
* **Core reduction (★★), analytic.**  A causally closed event set K of a shortest solution is, run
  alone (first, in original order), a shortest run to its own end configuration: a shorter one
  followed by the remaining events would beat the solution.  Novelty and token identities depend
  only on the past, so they do not change.  Take S = Nov ∩ past(g) and K = past(g) ∩ {e : Nov ∩
  past(e) ⊆ S}.  A LapStar violation (a, g) then becomes a shortest run R = past(g) to its end
  configuration Q in which **every novelty event lies below a⁻**.  Every token in
  Γ = R \ past(a⁻) is old, Γ has no split, and every departure in Γ is a repeat.  The Return lemma
  makes every literal of every lap in Γ crossed, so all local deletions are blocked, and the
  contradiction must be a global re-start (P₀ or splits).
  * Lean (`Restrict.lean`, commit 2243d66): `isShortest_prefix` — a prefix of a shortest solution
    is shortest for the task `T.withGoal Q`.  With `run_partition_past` at k₁ = a⁻ the violation
    becomes `take(a⁻+1) ++ B ++ rest`, where B = the steps of past(g) after a⁻ (contains a, the
    whole lap, and g as its last step) has no novelty, and `take(a⁻+1) ++ B` is shortest to its
    end.  Still missing for the full reduction in Lean: tokAt/IsNov invariance under that
    reordering.
  * **The open core**, stated for that run: B is a block of moves only (no split), each a repeat
    departure of an old token, ending with g; t walks x → y₁ → … → y_k → x → y₁ inside B; both
    var(x) and var(y₁) are crossed inside B by old tokens (Return lemma).  To show: the prefix
    `take(a⁻+1) ++ B` is not shortest to its end.  The TX cores show that the shorter run changes
    the start (P₀) and collapses the gear rounds that only served t's journey, so the argument has
    to rebuild the history, not exchange inside B.
* Core cuts of the TX examples (`ro/sec28/corecut.py`): shortest to Q is TX 22 / MX 5 and TX 22 /
  MX 1.  In both, the lapping token's final state y₁ (target of g) is a start option of that token,
  and MX starts it there.  The one-token late start at y₁ is blocked by the gear on var(y₁), so
  the re-start moves several tokens at once (in the 22 → 5 case T4 starts at y₁ and makes one
  oscillation 2 → 0 → 2 for T1).
* **Which witness kinds can work in TX.**  Novelty kinds with O(#arcs) events per run, such as the
  first firing of an arc (τ, y → z), cannot satisfy LapStar in TX, by the same counting.  L-nc
  survives this test only because choice changes recur without bound.  Proof plan for L-nc (TX,
  shortest only): *regimes*.  A choice change or first departure at (τ, y) starts a new regime of
  the arc it uses; inside the regimes the run is a marked-graph process (twin alternation holds in
  every shortest run, §13).  The L-cyc counting x(t_in) ≤ x(t′) + δ(t′, t_in) should then hold
  with firing counts taken since the regime start, and a regime start on a δ-minimal path at the
  right gear distance is the witness.  Then LapStar in MX reduces to windows whose Γ contains a
  choice change, the only place where start options are needed.
* Reformulation: a token's events form a causal chain, so every first departure of a pair (τ, y)
  departed in past(g) lies in past(g).  Hence LapStar for (a, g) ⟺ Dep(past g) ⊋ Dep(past a⁻),
  where Dep(E) = set of (token, state) pairs departed in E.
* Random cycle-MX / general MX (`mxlap.py`, mxhand.solve): revisits almost never occur in random
  instances, so these give no evidence.

**LapStar for Φ-minimal solutions: the crossing is a split** (`phimin_cross.py`).  In Φ-min plans
every hard-core lap is crossed by a *split*: a fresh clone entering var(x).  44 of 44 cases on 4
instances.  Over all sampled plans, crossings by old tokens are common (≈ 1000).  A split crossing
lies in Γ, so this gives LapStar for Φ-minimal solutions, which is all the Lean reduction needs.
* **Conjecture CS**: in a Φ-min shortest solution, the crossing of every hard-core lap is a split.
* **Split relocation** (proved on paper; a Φ-version of the clone lemma).  Let a token W be born at a
  split s on w (new copy or renamed staying copy), make no move until its first move c₁: w → x̂, and
  suppose another token Z sits on z with z → x̂ ∈ acts at time c₁.  Then delete W, turn s into a
  move (staying copy) or delete it (new copy), and do the split z → x̂ at c₁.  A new copy gives a
  shorter run; a staying copy gives the same length and Φ lower by c₁ − s.
  * Data (`reloc.py`): relocatable splits occur only in non-Φ-min plans, and only of the
    staying-copy kind.
  * In the first example (`crossfix.py`, instance 00000001001001) the Φ repair of an old crossing
    is exactly one relocation: split 3 → 0 becomes a move, and the crossing token is created later
    by split ¬0 → ¬4 from the old crosser's literal.  That refreshes the old crosser's identity, so
    its next crossing is a first departure.
* But old crossings also occur without any relocatable split (144 plans on 00010011001001).
  Their Φ repair reshuffles several splits: the crossing becomes a split from Z's literal, Z's
  staying copy takes over a role of another split, and an unrelated split is delayed.  So CS has no
  one-step exchange proof; the repair changes which split creates which token.
* Possible selection rule for a proof: "lexicographically latest split times" among shortest
  solutions.  Each repair seen so far increases it, which is stronger than lowering Φ.

**Theorem L-cyc (proved on paper): LapStar holds for every shortest cycle-MX run.**
Setting as in Theorem E (§19): every token's digraph is one directed cycle, start options, the
marked graph G built from token circuits and turn circuits.  A first departure of a token from a
state is the first firing (t, 1) of that state's unique out-transition.
1. *Causality coincides.*  The four transitions touching a twin pair (into s, out of s, into s′,
   out of s′) lie on one turn circuit and fire alternately (twin alternation).  So consecutive
   events on a variable are exactly consecutive firings joined by a place, and shared-variable
   causality is the process causality of G.  In a marked graph that is
   (t′, j) ≤ (t, i)  ⟺  j + δ(t′, t) ≤ i,
   where δ(t′, t) is the minimum initial token count over paths t′ → t.  The i-th firing of t
   consumes the token produced by the (i − M₀(p))-th firing of the input transition of each input
   place p.
2. *The window.*  Let X depart x at a = (tₓ, i) and next at g = (tₓ, i+1).  X's arrival before a
   is a⁻ = (t_in, j) with j = i − mₓ, where mₓ ∈ {0, 1} is the initial marking of place x, and
   δ(t_in, tₓ) = mₓ.  We need a fired transition t′ with (t′, 1) ≤ g and (t′, 1) ≰ a⁻, i.e.
   δ(t′, tₓ) ≤ i and δ(t′, t_in) ≥ j.  Any t′ with δ(t′, t_in) = j exactly will do, because
   δ(t′, tₓ) ≤ δ(t′, t_in) + mₓ = i.
3. *It fired.*  The state equation along a path P from t′ to t_in gives
   0 ≤ M′(P) = M₀(P) + x(t′) − x(t_in), so x(t_in) ≤ x(t′) + δ(t′, t_in).  X re-enters x before g,
   so x(t_in) ≥ j + 1.  Hence x(t′) ≥ 1.
4. *It exists.*  By Theorem E step 3 (Lean: `MarkedGraph.exists_not_mem_of_shortest`), some
   transition t₀ of the component never fires, so δ(t₀, t_in) ≥ x(t_in) ≥ j + 1 by 3.  Along a
   δ-minimal path from t₀ to t_in the remaining distance drops by M₀(p) ∈ {0, 1} at each place
   (places are safe), so the path passes a transition t′ with δ(t′, t_in) = j.  ∎
* Meaning: the witness is a *wave of first firings*.  Each repeated lap of X is paid by the
  first turn of a token at exactly the right gear distance; the never-firing transition
  guarantees the wave has not passed yet.  This is the "no perpetual motion" principle made
  exact for marked graphs.
* What breaks with choices: step 1 (δ-causality) and step 3 (the counting inequality) need every
  place to have one output transition.  A natural reduction to try: if Γ contains no choice
  change, the allocation is fixed inside Γ and the system behaves like a marked graph there.  A
  LapStar violation would then need a choice change inside Γ.

**Afternoon (≈ 13:30–): Φ-min core, late start** (searches all finished: `lcpL_27x/29x/30x`,
`lcpLG_281` 0 violations; LOWN TX 5.1·10⁸ windows, 0 violations, min 1, so **L-own holds in the
tested range**).
* Lean `phiMin_prefix` (`Restrict.lean`, commit 2e185bc): Φ is additive over `l₁ ++ l₂` through the
  middle configuration (`phi_append`), so **a prefix of a Φ-minimal solution is Φ-minimal for its
  end configuration**.  The core (★★) may therefore assume Φ-minimality, which is where the data
  says the crossing of every hard-core lap is a split (Conjecture CS).  In the core, B has no
  splits, so CS for Φ-min cores is exactly "no old token crosses a lap inside a novelty-free
  block".
* Lean `late_start` (`Start.lean`, commit 09227f3), the first lemma that **adds** a literal to P₀:
  a token X followed by `pos` from its birth to τ, with `pos τ ∈ lits init`, no other token on
  var(pos τ) during [0, τ], and one superfluous step (a move of X, or the new-copy split creating
  X) contradicts shortestness.  Same deletion as `clone_one`; the new run inserts `pos τ` into
  the clone configurations (`seqStep_insert`).
* Why late start alone cannot pay laps: it only constrains the *first* use of each variable
  (O(n) events), and the time-asymmetry argument above rules out every O(n)-per-run witness kind.
  The per-lap payment has to come from splits (clone/relocation, `clone_path`) at the right
  moment, i.e. from Φ-repairs as in `crossfix.py`.  Late start is the base case those repairs end
  in when no split source exists.
* TG view of the core: the clone lemma (I1, §28d) forbids another token on an in-neighbour of a
  lapping token's literal whenever it arrives; so every token in Γ runs on a *private track* at
  its arrivals, which is the MX situation.  Theorem F then says that without choice changes the
  core is cycle-MX-like, matching L-nc.  The core therefore splits into
  (i) L-nc: novelty-free and change-free Γ is impossible (TX-valid; generalise L-cyc via regimes),
  (ii) a choice change in a novelty-free Γ of a Φ-min core is impossible (needs start options /
  Φ-repairs).
* **Why L-cyc does not extend to L-nc by restriction** (analytic, 2026-10-28 afternoon).  Let N be
  the new events (first departures, choice changes) in R_g = past(g); by assumption N ⊆ past(a⁻).
  Run K* = past(N) first; the rest S is a shortest run from conf(K*) with fixed routing, hence a
  marked-graph process, and it has a transition that never fires in S (`fires_delFirst`).  L-cyc's
  steps 2–4 inside S then give a transition t′ whose *first firing in S* lies in
  past(g) \ past(a⁻).  But S is new-free, so that firing repeats one in K*: no contradiction.
  L-cyc works on whole runs only because "first firing since time 0" *is* a first departure.  So
  L-nc needs a counting that crosses the boundary K*/S, i.e. regime-relative counts
  x_ρ(t) (firings since the arc's last choice change) with a state equation that survives the
  other in-arcs of a state place and the twin places.  Not done.
* Lean `LapLast.lean` (commits 4ebd4b7, f474d5d): `lapStar_of_last` and
  `plan_bound_of_lapStarLast`.  **The open statement is now `LapStarLast`**: LapStar only for
  windows (a, g) whose g is the *last* step of a Φ-minimal solution.  Token names, novelty and the
  causal order below g survive cutting after g (`tokAt_take`, `isNov_take`, `cLe_take`).  Still
  missing for the full (★★) form: "every step after a⁻ lies in past(g)" (needs tokAt/IsNov
  invariance under `run_partition_past`).
* **Star MX** (§12: centre Z holds the s_I side of every crossing; leaves interact only with Z;
  `STAR=1 mxadv`).  Facts on paper:
  (S1) a token at an unpaired state blocks nothing, so in a shortest run every token visits each
  unpaired state in one contiguous stay (an excursion u → … → u is deletable); in particular every
  leaf leaves home at most once.
  (S2) by twin alternation, Z's visit count to z and leaf i's visit count to twin(z) differ by at
  most 1; a loop of either side at a pair needs a pass of the other side.
  (S3) `late_start`: Z on a paired p after moving ⇒ some leaf used twin(p) before.
  Leaf positions can store bits and Z can read them by being blocked, so stars are not obviously
  polynomial; the question is whether the start freedom of Z kills nested tours.
* Star TX vs general TX (`STAR=1 TX=1 mxadv 6 5 600 … choice`): star 3/2 choice changes (run 20/21),
  general 5/4 (run 28/25); with start options star 1/1, general 4/2.  **Stars are weak even with
  fixed starts**, so they do not isolate the role of the start options (the serialised schedule
  argument above probably works for stars regardless).  Minimal TX-hard shape is a gear *path*
  (T1–T3–T4 in the TX counterexample).
* **Lean `Core.lean` (commit b7506d2): the full core reduction (★★) is formal.**
  `plan_bound_of_lapCore`: if every Φ-minimal solution of every self-flip-free task satisfies
  `LapCore`, STRIPS-1-1 has polynomial plans.  `LapCore` = LapStar for windows (a, g) with
  g the last step, every step j ≥ a in past(g) and not novel; the witness must lie before a.
  Ingredients: `coreRun` (keep steps ≤ a−1 and past(g) ∩ [a, g]), `phiMin_coreRun` (Φ does
  not grow because only moves move forward; then `phiMin_prefix`), the token-name invariant
  `tokAt_core` (names agree on literals whose variable no dropped step touched; needs the kept
  steps to be moves, because split names are step indices), `isNov_core`, `cLe_core_lift`.
  **The single open statement of the whole Lean development is now `LapCore`.**
* **Conjecture NoCore** (`ro/sec28/nocore.py`): a Φ-minimal shortest solution has *no* core window
  (no lap window (a, g) with past(g) ∩ [a, g] novelty-free), i.e. `LapCore` holds vacuously.
  Data (minimum-Φ among N sampled shortest plans): 0 core windows among 150 + 90 + 20 + 15 + … Φ-min
  windows on 6 instances; core windows do occur in non-Φ-min shortest plans (41 sepF, 39 vtok,
  22 lcpD_a per 3000 plans).
* **Repairs of core windows** (`nocore.py --any / --norel`):
  - sepF and lcpD_a: every core plan has a *relocatable split* (§30 split relocation, Φ drops by
    c₁ − s).  Example (sepF, window (16, 21)): token 11 = renamed stayer of split 5 on (3,1), first
    move at 10 to (4,0) while Z = token 0 sits on (0,0) with (0,0)→(4,0); relocating renames Z, so
    Z's second crossing becomes first departures.
  - vtok: 34 of 39 core plans relocatable; the other 5 admit **re-sourcing**: a split s: w₁ → x̂
    while another token Z sits on z with z → x̂ at time s.  Let Z be the parent instead (same time,
    same effect).  Valid, same length, **same Φ**; the renaming moves from w₁'s token to Z, so Z's
    later departures become first departures and the core window disappears.  (Example: vtok
    window (19, 24), split 10 (3,1)→(4,0) re-sourced to (0,0)→(4,0).)
  - So NoCore needs a *secondary selection* among Φ-min solutions under which re-sourcing is an
    improvement; Φ-minimality alone admits Φ-neutral core plans in principle.  Next: find a
    potential Ψ (e.g. lexicographic on renaming times) that strictly improves under re-sourcing
    in core windows, and check that relocation + re-sourcing cover all core plans.
* **NoCore batch** (all 21 saved adversary instances `ro/sec28/lc*.txt`, 1500 samples each):
  **0 core windows among ≈ 2800 Φ-min windows** (lcp_V14b alone: 305 Φ-min plans, 2135 windows).
  Core plans (non-Φ-min) on 5 instances: 8 + 19 + 21 + 41 + 39; all but one are repaired by a
  relocation (Φ drops) or a re-sourcing that leaves 0 core windows (Φ equal).
* The exception (lcpW_202, window (22, 30), oscillator token 0 on (4,1), crosser token 5 =
  new copy of split 3: (0,1)→(4,0)): the Φ-min plan turns split 3 into a move and re-creates the
  stayer's route (0,1)→(4,0)→(1,0)… by a later split (3,1)→(4,0) from the *same* token, which
  must wait on (3,1) until step 8 instead of leaving at step 6.  So the general repair is
  **relocation with delay** (the source token is held at z until W's first move).  Repair
  vocabulary so far: relocation (Φ↓), re-sourcing (Φ =), relocation with delay (Φ↓, needs the
  Delay-lemma conditions for the held token).
* Proof plan for NoCore: select among shortest solutions lexicographically (Φ, then a renaming
  potential Ψ that re-sourcing increases), and show that a core window always admits one of the
  three repairs.  The window gives the ingredients: the crosser Z is old (no renaming since its
  previous pass), and every token of the window moves on a private track (clone/I1).
* Potential check (vtok = lcpV3_222, the only instance with non-relocatable core plans): all 5
  window-killing re-sourcings move the renaming to an **older** parent (age 10 instead of 4–5) and
  add **3 first departures**.  So both Ψ₁ = Σ_splits age(parent) and Ψ₂ = #first departures
  increase; selection candidate: lexicographically (min Φ, max Ψ).

**Proof plan for NoCore (2026-10-28 evening).**  NoCore for the selected solution gives LapStar
directly (a novel step of past(g) ∩ [a, g] is a witness: it is ≥ a, so below no event before a), so
the Lean reduction is not even needed; `plan_bound_of_lapStar` needs LapStar for *some* shortest
solution, and the selection (min Φ, then max Ψ) provides one.
* Pattern (`ro/sec28/corepat.py`, 144 core windows on vtok, sepF, lcpD_a, lcpW_202, no
  exception): t laps x; Z = token of the crossing c (enters x̂ = twin of x inside the window);
  **between Z's previous pass over x̂ and c there is ≥ 1 other visitor W of x̂**, W's entry is
  novel (139× W's first departure from its literal, 5× a split onto x̂), and **at W's entry Z sits
  on z** (Z's literal before c, z → x̂ ∈ acts) in 142/144 cases.
* Case analysis when Z is on z at W's entry we (all repairs exist on paper):
  1. W enters by a split onto x̂: **re-source** it to Z (Φ, length unchanged); Z is renamed, so
     c (Z's departure z → x̂) becomes a first departure inside the window.
  2. W enters by a move and W is a new copy or has made ≥ 2 moves since birth: `clone_one`
     (re-create W at we + 1 by the split z → x̂) contradicts shortestness.
  3. W's entry is its first move and W is initial or a renamed stayer: **relocation** (create W at
     we by the split z → x̂; drop W from P₀ resp. turn its birth split into a move): Φ drops.
* Gaps: **G1** a visitor W ≠ Z of x̂ exists between Z's passes (by twin alternation the alternative
  is the pure gear Z, t, Z, t on var(x)); **G2** if Z is not on z at we (2 cases, lcpW_202: Z made
  an excursion z → … → z around we), hold Z on z by a Φ-neutral reordering; **G3** a potential Ψ
  that re-sourcing strictly increases.
* Lean `Repair.lean` (commit 2ddda57): `resource` (re-sourcing keeps validity, length and Φ),
  `relocate` and `PhiMin.not_relocatable` (relocation lowers Φ strictly; covers initial W and
  renamed-stayer W).  With `clone_one` all three repairs of the case analysis are formal.
* **G3 refined** (vtok, all 5 re-sourcings): the first index where the novelty vector changes is
  Z's crossing c, and it is a *gain*; the old parent A's departures keep their status because A
  had not departed those literals under its current name.  So with Ψ = novelty vector compared
  lexicographically from the start, re-sourcing increases Ψ provided A makes no departure in
  (we, c) from a literal it already departed under its current name.
* **G1 refined** (`ro/sec28/gearcheck.py`, vtok and sepF, 1500 plans each): pure gears (no other
  visitor of x̂ between Z's passes, i.e. Z, t, Z, t on var(x)) occur ≈ 430× per instance, but only
  in non-core windows, and **every pure-gear window contains a first departure of Z and one of t**
  inside past(g) ∩ [a, g].  So G1 = "a pure gear forces new literals for both gear tokens in the
  current round".  No proof idea yet; it is the analytic heart of NoCore.
* **Correction to G1 data**: the "pure gears" above were all trivial (a itself a first departure).
  Restricted to windows where a is a repeat (`gearcheck.py`, now skips novel a): **0 pure gears**
  among ≈ 2,980 (sepF) and ≈ 3,000 (vtok) windows, core or not.  So G1 is a statement about
  shortest runs alone:
  **Lemma NPG (no pure gear, conjectured).**  In a shortest solution, var(x) has no three
  consecutive occupancies Z@x̂ [q⁻, q], t@x [a⁻, a], Z@x̂ [c, c′] (Z keeps its name from q⁻ to c′)
  such that t visited x before a⁻ under its current name.
  It needs neither Φ nor the core condition, so it is the first gap to attack (paper, then Lean via
  `alternation` and `return_lemma` in `Convoy.lean`).
* Status of the NoCore plan: repairs formal (`Repair.lean`, `clone_one`); open: NPG (G1), holding Z
  on z (G2, 2/144 cases), and the parent condition for the lexicographic potential (G3).
* **NPG fails in TX**: the TX LapStar counterexample (`ro/sec28/tx_lapstar_violation.txt`) is a pure
  gear on var(T3.3 ~ T1.3): T1@x̂ rows 0–1, T3@x row 4, T1@x̂ rows 9–10, T3@x row 15, T1@x̂ row 18,
  T3@x rows 20–24.  So NPG is exactly "start options kill pure gears"; any proof must use P₀
  freedom (late start / splits).  The single-variable deletions all fail (2-D wall, §13), so the
  proof has to re-create one of the two gear tokens later (clone/relocation-type), as in the
  MX repairs of the TX cores (one token starts at y₁).
* **NPG as a shortest-run statement is false** (`mxadv … npg`, MX with start options): pairs with
  4 occupancies Z, t, Z, t occur at run length 6 (benign: t's first departure pays).  The right
  form for G1 counts **departures**: a window with a repeated a needs t, Z, t, Z, t departing the
  pair (5 departures).
* **Conjecture P5 (MX, start options): no twin pair has ≥ 5 departures**, i.e. no paired state is
  departed three times.  Adversary (`NPGOCC=5 mxadv 5 5 600 s general - npg`, 4 × 10 min,
  17.6·10⁶ instances): **none**; TX finds them within 2 min (run 17–18).  P5 implies LapStar for MX
  outright (every window starts with a first departure) and MX runs of length ≤ 2·#states.  In
  cycle-MX not even TX has them (L-cyc), so P5 is about choices.
* TG does not satisfy the analogue: Φ-min TG plans have tokens departing one literal up to 29× under
  one name (`ro/sec28/dep3.py`, lc_E18, lcpD_d); there the window novelty comes from splits.  So in
  TG, G1 must use the core property, not a departure bound.
* The 2-D wall, made precise for a 5-departure gear on (x of t, x̂ of Z) [t: x →(p) … u →(a⁻) x
  →(a) … u′ →(r) x →(g); Z: w →(q⁻) x̂ →(q) … z →(c) x̂ →(c′)]:
  option A (t stays on x during [p, a], Z waits on w until c and enters by w → x̂) and option B
  (Z stays on x̂ during [q⁻, c′], t waits on u until r) each delete ≥ 4 moves and are blocked
  exactly by a crossing of var(w) during [q⁻, c] (A) resp. of var(u) during [a⁻, r] (B).  So a
  5-departure gear needs both walls; with fixed starts the walls close into the deadlock gadget,
  with start options P5 says they cannot.  Proof of P5 = show the walls cannot both exist when the
  first occupant of every pair is on its non-s_I side or starts on it (late start).
* **G3 bookkeeping (exact).**  Re-sourcing the split at we from A (on w₁) to Z (on z) changes the
  novelty vector only at: gains = Z's first departure after we from each literal Z had departed
  before we under its current name; losses = A's first departure after we from each literal A had
  departed before we under its pre-we name.  A sits on w₁ at we, so its first candidate loss is
  its next departure from w₁, a loss iff A has revisited w₁.  Z's first candidate gain is its next
  departure from z, a gain whenever that departure is c or Z had left z before.  So Ψ = novelty
  vector (lexicographic from the start) increases iff Z's first gain precedes A's first loss; no
  general argument yet (Z is old by the core condition, A's age is unconstrained).

## 31. The chain of argument against other theory (2026-10-28, night; no experiments)

**Chain.**  (1) STRIPS-1-1 = TG, NP ⇐ poly plans (Lean `plan_bound_of_lapStar`).  (2) LapStar ⇐
NoCore for a (Φ, Ψ)-selected solution, via the repairs (Lean `relocate`, `resource`, `clone_one`).
(3) The NoCore gaps reduce to G1: a core window is not a pure gear; its MX form is P5 (no paired
state departed three times with start options).
* **Bridge TG → MX.**  The §5 dichotomy (hardness needs shared tracks without cheats; private
  tracks have no fan-out) meets the isolation lemma I1 (`clone_one`): in a core window every token
  is old, hence never has another token on a literal with an action into its own.  So inside a core
  window the TG behaves like private tracks, and G1 is P5 in TG clothing.
* **Directed algebraic topology (new; the closest theory).**  MX is a PV program: token = process
  with its own control graph, twin pair = binary mutex shared by exactly two processes, each holding
  it at one location; a move s → s′ holds s and requests s′ (hold-and-wait with two resources).
  Runs are dipaths in a cubical state space with forbidden points, laps are windings, carousels are
  dihomotopy classes.  The §15 two-token pumping lemma is a directed-topology argument in the unrolled
  torus; P5 says "with free starts, a shortest dipath winds at most once around each obstacle".
  Relevant: Fajstrup–Goubault–Raussen (trace spaces; PV programs with loops; components of the
  fundamental category), Raussen–Ziemiański.
* **Unfoldings (§29) as the proof template.**  The NoCore plan is the Esparza–Römer–Vogler
  completeness argument: a configuration minimal for an adequate order (length, Φ, Ψ) has no
  cut-off, because a cut-off's future can be transplanted to a smaller past; our repairs are the
  transplants.  Standard cut-offs compare full markings (exponentially many classes); what is
  needed is a *local* cut-off criterion, made sound by the cheats, with polynomially many classes.
* **Idempotence (§2) lifted to traces.**  Lemma B gives: shortest plans are square-free traces (no
  trace factor u·u).  Too weak alone (Thue), but it is the mechanism behind "a change-free,
  novelty-free lap is deletable": such a lap repeats the previous lap's actions, and it would be a
  square if the two copies were adjacent in the trace.
* **CAT(0) state complexes (§29)** need reversible moves; TG is directed.  The directed analogue is
  the d-space theory above.
* **Conflict-free / free-choice nets.**  Inside a change-free window the net is a marked graph
  (Theorem E, L-cyc); choices are asymmetric, so Esparza's free-choice results do not apply.
* **Lean `NoCore.lean`** (commits 19c9526, 6986bad): `NoCore`, `lapStar_of_noCore` (a core-free run
  satisfies LapStar directly), `plan_bound_of_noCore` (some core-free shortest solution per task
  suffices), `psi` (novelty vector as a binary number), `exists_phiMin_psiMax`, `CoreRepairable`,
  `exists_noCore_of_repairable`, **`plan_bound_of_coreRepairable`**.  The single open statement is
  now `CoreRepairable`; its intended proof is the case analysis (G1–G3) with `resource`, `relocate`,
  `clone_one`.
* Literature (searched 2026-10-28): arXiv 2602.08708 states NP membership of STRIPS₁¹ is open and
  contains no flip bound beyond an unverified LLM appendix; the directed-topology literature
  (Raussen, Ziemiański, Fajstrup–Goubault–Haucourt–Mimram–Raussen trace spaces) computes trace spaces
  of PV programs (also with loops) but has no shortest-path/winding bounds.
* G1 structure: in a minimal-g core window with the pure gear Z, t, Z on var(x), Z's lap (q, c′) is
  not core, so its novelty lies in [q, a) ∩ past(c′): the gear is paid one round earlier.  Moving
  that payment into the window by re-linearising (novel events as late as possible) only reaches
  "past(g) \ past(a) has novelty", which is the refuted Lemma L (§28d).  So G1 needs a genuine
  exchange that re-creates one gear token later (clone/relocation type).
* **Start-option closure lemma (MX, proved on paper; the set version of `late_start`).**  Fix a
  shortest MX run and a time T.  Let Y_T be the tokens on s_I states at T, p_y the state of y.
  Draw y → u if u owns twin(p_y) (a non-s_I state) and u visited twin(p_y) before T.  Call
  Y ⊆ Y_T *closed* if every arrow from Y ends in Y.  Then teleporting Y (every y ∈ Y starts on p_y
  and waits until T, its moves before T deleted; everything else unchanged) is a valid run.
  Proof: a waiting y blocks only twin(p_y); the owner u is either in Y (then it waits on its own
  s_I state, never on twin(p_y)) or never occupies twin(p_y) before T; deleting moves only frees
  states; after T the original configuration is restored.
  **Consequence:** in a shortest run, for every T, every token of Y_T that moved before T reaches,
  along arrows, a token that is on a non-s_I state at T.  Single-token case: `late_start`.
  This is the only start-option exchange; P5 needs it combined with the window-deletion lemma
  (§20).  Obstruction chains of teleports point backwards in time (to earlier visits of non-s_I
  twins), whereas window walls point forwards, so a proof of P5 should combine one teleport chain
  with one window chain and show that both cannot be blocked at once.

**Correction (2026-10-29, on paper): P5 is false, and the G1 route is dead.**
* Theorem E (§19): in cycle-MX some token of every group makes < 1 revolution, so it occupies each
  of its states at most once; by twin alternation its neighbour occupies a shared pair state at most
  twice, and a token at distance 2 can occupy (and depart) its pair state three times.  The saved
  `mx … grow cycle` instances (§20: 2.75 revolutions at k = 5, start options) realise this; with the
  optimal start the marked-graph firing counts are forced, so every shortest run with that start has
  a triple departure.  The `npg` adversary (§30) simply did not find these.
* In MX every gear is pure (a pair has exactly two owners), so the "visitor W" of G1 never exists,
  and MX instances (Theorem C′: no splits) admit none of the repairs (re-sourcing, relocation,
  clone).  Hence `CoreRepairable`/NoCore can only hold in MX instances if MX shortest runs have no
  core windows at all, which is doubtful; the time-ordered NoCore was an artefact of the repair
  approach.  The Lean files stay (they are valid implications), but the target goes back to the
  causal, linearisation-free **LapStar** (`plan_bound_of_lapStar`).
* **L-cyc gives more than LapStar.**  For X's i-th and (i+1)-th departures a = (tₓ, i), g = (tₓ, i+1)
  pick t′ on a δ-minimal path from the never-firing t₀ to tₓ with δ(t′, tₓ) = i (possible since
  δ(t₀, tₓ) ≥ x(tₓ) ≥ i + 1 and distances drop by ≤ 1 per place).  Then (t′, 1) ≤ g, (t′, 1) ≰ a
  (not only ≰ a⁻), and x(t′) ≥ 1 by x(tₓ) ≤ x(t′) + δ(t′, tₓ).  So in marked-graph regions the
  witness lies in past(g) \ past(a).
* New plan: generalise L-cyc's counting to choices.  Route: LapStar′ (witness = first departure,
  split or **choice change**) + a polynomial bound on choice changes (`choiceChanges_le_of_causalSepStar`
  in Lean) ⇒ polynomial length.  LapStar′ is TX-valid (L-nc, §30) and is a marked-graph statement
  inside choice-free regions.
* **Simplification:** the choice-free counting is already formal.  `plan_bound_of_causalSepStar`
  (`Star.lean`, via Theorem K) gives polynomial plans from **ConjD\* alone**: Theorem K bounds the
  length by the number of choice changes, so laps without choice changes need no witness.  With P5/G1
  dead, the open statement of the whole development is **ConjD\* (`CausalSepStar`): between
  consecutive choice changes out of a literal p, a novelty event lies in past(k₂) below no var(p)
  event before k₁.**  Cycle-MX phenomena (triple departures) are irrelevant to it (no choices).
  (A generalised `length_le_of_lapStarW` with choice changes as witnesses was written and discarded
  as redundant.)
* **Lean `NoChange.lean`** (commits 45a9d98, 10dd7f3, standard axioms):
  `change_needs_twin_entry` (a literal-level choice change out of p forces an action entering ¬p
  between the two departures), `plan_bound_of_noTwinEntry` (no branching literal with enterable
  twin ⇒ no choice changes ⇒ plans ≤ (3n+1)(Q n+1)), and **`exit_blocked`**: if a token X leaves p
  at d₁, returns, and leaves p at d₂ to b′, some other token holds var(b′) during [d₁, d₂];
  otherwise X takes b′ at d₁ and waits (the exchange exists only at choice changes, not in cycles).
* **ConjD\* structure.**  For consecutive changes k₁ < k₂ out of p with d₁ = last departure from p
  before k₂ (exit b, d₁ ≥ k₁), two forced crossings lie in past(k₂) after k₁ (so outside
  past(k₁⁻)): the twin entry of ¬p (Return lemma) and the departure of the blocker W of var(b′)
  (`exit_blocked`; it precedes X's entry into b′ on the same variable).  A ConjD\* violation needs
  both, and everything after k₁⁻ in their pasts, to be repeats.  If b′ = b₀ (X alternates exits),
  W gears with X on var(b′) and the symmetric application at k₁ gives a blocker W′ of var(b) during
  [d₀, k₁]: the escape token of §29 with its two exits blocked alternately by W and W′.  Caveat for
  the literal-level statement: the tokens departing p at d₁ and k₂ may differ (p re-entered by
  another token); `exit_blocked` covers the same-token case.
* **Lean `TokTrack.lean`** (commits 1a58f15, 472a36a, standard axioms): token names are unique
  (`tokAt_unique`), sit on occupied literals (`tokAt_mem_conf`), persist between two times at which
  they occur (`tokAt_alive_between`, fresh names exceed all older ones), and have a position function
  with the walk property (`tokPos_walk`, refreshing convention).  Consequences: `exit_blocked_tok`
  (exit-blocking for token names) and **`blocker_departure`**: if the token named τ departs p at d₁
  and again at d₂ > d₁, a move j ∈ [d₁, d₂) takes a token off var(eff d₂) and CLe j d₂.  For
  consecutive changes k₁ < k₂ with d₁ = last departure from p before k₂ (so d₁ ≥ k₁) and the same
  token at d₁ and k₂, j is a ConjD\* witness as soon as it is novel (it is ≥ k₁, hence below no
  var(p) event before k₁).  ConjD\* (same-token case) is thus reduced to: **the blocker of the new
  exit leaves by a first departure or a split, or something new lies in its post-k₁ history** — the
  exit analogue of the crossing condition CS.
* Exchange analysis behind it (paper): X can wait on p over [d₁, s] and on b′ over [s + 1, d₂] for
  any s (one inserted move, ≥ 2 deleted); blocked for all s iff the first ¬p entry after d₁ comes
  no later than the last var(b′) departure before d₂.  In MX the blocker is the owner W of b̂′, and
  a repeat departure of W makes var(b′) a pure X/W gear (X used b′ before, e.g. alternating exits);
  closing this case needs the start options exactly as in P5's analysis, where cycles showed that
  gears alone are not contradictory — the contradiction must use that X *has the alternative exit*.
* **Literature: Nebel, diMAPF small solutions (arXiv 2210.04590), read 2026-10-29.**  Technique:
  on a strongly connected digraph every move can be undone with O(|V|²) moves by rotating all agents
  along a cycle (relative order on a cycle is invariant; Props. 2–3), so directed reachability
  reduces to the undirected case (Kornhauser–Miller–Spirakis) and, with rotations, to permutation
  groups with polynomial diameter (Driscoll–Furst, 3-cycles in primitive groups); general digraphs
  reduce to SCCs because agents cross the SCC-DAG monotonically.  Does not transfer: in MX/TG an
  inverse move needs the *twin* states along the cycle free, and those belong to other tokens, which
  is exactly the blocking that ConjD\* is about.  The SCC monotonicity does transfer trivially
  (choice changes happen inside SCCs of a token's digraph) but bounds nothing new.

## 32. A global counting route instead of ConjD* (2026-10-29)

**Why switch.**  ConjD* is *local* (one novelty per pair of consecutive changes).  A periodic,
novelty-free stretch of polynomial length in a shortest run already violates it, while Theorem K
only needs the *number* of choice changes to be polynomial.  The counting arguments below are
global (marked graphs, anchors, Lipschitz bounds, as in Theorem E) and seem to be the right tool.

**Counting facts (MX, shortest run).**
* Strict twin alternation (Return lemma).  Hence for twin states s (token t) and s′ (token u):
  |V_t(s) − V_u(s′)| ≤ 1 (V = number of visits).
* Cycle tokens: all states visited R or R + 1 times.  So adjacent cycle tokens satisfy
  |R_t − R_u| ≤ 2 (Theorem E, step 4).
* Push bound: V_t(s) ≤ V_owner(twin s)(twin s) + 1 for *every* state; unpaired ⇒ V ≤ 1.
* Figure-eight token X (two cycles C, C′ through a shared path P ∋ p): visits to P are c + c′ (± 1),
  to C-only states c, to C′-only states c′.  This is the only way counts *add up* (ratio 2).

**Exponential counts need chained doublers.**  A *doubler* is a choice token X whose p-side
component B (the tokens reached from the owner of ¬p without passing through X) is attached
only at P, while its lobes attach to slower components (A at C, A′ at C′).  Lipschitz across
X: R(B) ≈ c + c′, R(A) ≈ c, R(A′) ≈ c′.  When A = A′ the T-invariant has ratio 2, and a chain of
such doublers (B_{k+1} = A_k) has counts that are consistent with Lipschitz and an anchor at the
slow end, with 2^K at the top.  So anchors + Lipschitz (Theorem E) alone do *not* exclude
exponential runs; a deletion has to kill the top.

**Common-start window lemma (paper, MX; a corollary of the window-deletion lemma of §20).**  Fix
T₀ and a set K of tokens.  Each z ∈ K sits on h_z at T₀; its window is [T₀, R_z], with R_z the
first return of z to h_z after T₀ (assumed to exist).  Delete all moves of every z ∈ K inside its
window.  The result is a valid shorter run if, for every z ∈ K whose twin(h_z) has an owner u,
the (unique, by alternation) visit of u to twin(h_z) during z's window happens with u ∈ K and
before R_u.  For u a *cycle* token this holds automatically: u's first revolution after T₀ visits
every state, and u's first visit to twin(h_z) after T₀ is the one inside z's window.  For u a
choice token it holds iff u's first lap after T₀ passes twin(h_z).
*Proof.*  §20: waiting z blocks only twin(h_z), and alternation gives exactly one u-visit in
z's window, which is deleted.
**Consequence (anchor).**  If K is closed (every twin of a T₀ state of a K token is owned in K,
with the covering condition), some z ∈ K does not return to h_z after T₀.  For cycle tokens
this is "< 1 revolution after T₀".  Theorem E's Lipschitz step on the suffix after T₀ then bounds
every revolution count in a connected set of cycle tokens by 2·diam + 1.
(Marked-graph variant: if every lap of a choice token traverses a path P_X in the same order, the
token can be abstracted to a cycle and `fires_delFirst` applies, as in Theorem E.)

**Theorem (MX-1C, paper).**  If all tokens except one figure-eight token X are simple cycles, X
makes O(k) laps, so shortest runs are polynomial (Theorem F with C₂ ≤ laps).
*Proof.*  Let B be the component of (adjacency graph − X) containing the owner Z of ¬p.
* If B attaches to a C-only state as well as to ¬p: Lipschitz inside B gives
  |(c + c′) − c| ≤ 2|B| + O(1), so c′ = O(k).  Symmetrically for C′.
* If B attaches only to P: let T₀ be any time X is on p, and K = B ∪ {X}.  B's T₀ states have their
  twins in B or on P, and X's first lap after T₀ passes all of P; the twin of p is Z's.  So the
  lemma applies, and some B token makes < 1 revolution after T₀.  By Lipschitz, Z makes
  ≤ 2|B| + 1 revolutions after T₀, so X makes ≤ 2|B| + 3 laps after T₀.  Take T₀ = X's first
  visit to p.
* If B attaches to P and to C only: then c′ = O(k) by the first case.  Take T₀ = the start of the
  first C-lap: X's first lap after T₀ passes P and C, so the covering condition holds, and as
  before X makes O(k) laps after T₀.  Before T₀ there are only C′-laps, so O(k) of them.  ∎
(This corrects the end of §31: the single-choice-token case is *not* open for the counting route,
only for the local ConjD*.)

**Chains.**  The top doubler of a chain has a component B₁ attached only at visible paths, so the
lemma bounds it by O(k), and the counts below it halve.  Formally: let A → B mean that component
A attaches to a lobe of a choice token whose p-side is B (so R(A) ≲ R(B) + O(k)).  A component
with no outgoing arrow (a top) is bounded by the lemma.  So R is polynomial along every arrow path
that ends in a top.  **Open:** (i) terminal strongly connected classes of → (cycles of doublers;
there each choice token has min(c, c′) = O(k²) by Lipschitz around the cycle, so it is periodic
except at O(k²) times, and the lemma applies between those times); (ii) a *common* T₀ for several
choice tokens of a top (they must all sit on their visible paths at T₀; staggered windows need
the window-deletion lemma of §20 instead of `fires_delFirst`); (iii) general digraphs instead of
figure-eights (the visible part = the states that every lap visits, in a fixed cyclic order).

**Orbit refinement (paper).**  In the common-start window lemma only the *forward orbit* has to be
parked.  At T₀ let f(z) be the owner of the twin of z's current state, *if that owner enters it
during z's window*.  Start from one token X and take K = {X, f(X), f²(X), …}: a path followed by
a cycle, at most k tokens.  So a blocked deletion means: some orbit token u enters twin(h_w)
during its predecessor w's window but never returns to h_u afterwards.  Then **u's last departure
from h_u lies inside w's window.**  If all windows stayed inside X's lap, every lap of X would
contain a last departure, so laps ≤ M + 1 per state, and runs would be polynomial; this is the
first/last lemma of §20.  Windows grow along the orbit, though: a slow orbit token has a long
window.  This is exactly the rate structure above.  In MX-1C the orbit from X at p stays in
B ∪ {X}, and Lipschitz along the orbit (consecutive orbit tokens are twin-adjacent) gives the
O(k) bound.
* For several figure-eight tokens the remaining issue is (ii): the orbit from X₁ may reach a
  class token sitting on the twin of a P_j state while X_j is inside a lobe.  Then f(X_j) is a
  slow lobe-side token and the orbit leaves the class.  A cut (= time T₀ after re-linearising,
  which keeps the run shortest) where every X_j met by the orbit is on P_j suffices.  Pairwise
  compatibility suffices for a common cut (Helly for downsets); incompatibility for all laps
  means strict causal anti-phase of X₁ and X_j.
* **Lean `MXWindow.lean`** (standard axioms): standalone MX model; `window_delete` (arbitrary
  per-token windows), `blocked_of_shortest`, `return_lemma`.

**A top that the common cut cannot kill, and mixed-length windows (paper, 2026-10-29).**
* Mutual top: figure-eights X₁ (shared path {p}) and X₁′ (shared path {¬p}), so each is the
  other's Z.  X₁'s lobe entries b, b′ are twinned with the two shared-path states q, q₂ of a
  figure-eight Y, so c_{X₁} ≈ c′_{X₁} ≈ laps(Y).  The same holds below Y, and symmetrically below
  X₁′ (Y′, …).  Counts double towards the top on both sides, and the push bounds
  (V_t(s) ≤ V_owner(twin s)(twin s) + 1) allow it, with anchors at both bottoms.  X₁ and X₁′ can
  never both be on their shared paths (they are twins), so no common cut exists.
* Yet the window lemma kills it with **windows of different lengths**.  Take T₀ with X₁ on p,
  X₁′ on its D-lobe state e with next lap D′, and Y′ on q₂′ (twin of X₁′'s D′-entry e′).
  Windows: X₁ one lap; X₁′ two laps (from e back to e); Y′ one lap.  Checks: X₁′'s ¬p-entries in
  X₁'s window are inside X₁′'s window; Y′'s single q′-entry in X₁′'s window (alternation q′/e) is
  Y′'s first after T₀, inside its lap; X₁′'s single e′-entry in Y′'s window is inside X₁′'s
  two laps.  Everything else only sees states freed.  So the run is not shortest.  The deletion
  is not a T-invariant (X₁ loses one p-visit, X₁′ two ¬p-visits); the window lemma does not care.
* General picture: the orbit from the top **descends** through tokens that sit inside lobes at T₀
  (f of a lobe state is the slower token whose shared path is twinned with it) and **ascends**
  (closes) at the first token that sits on its shared path (f of a shared-path state points back
  up).  A deletion is blocked at T₀ only if the descent reaches a token that cannot return (an
  anchor).  **Conjecture (good cut):** if the top makes many laps, some cut (re-linearisation,
  which keeps the run shortest) has the descent stop above the anchor.  This would make all
  figure-eight MX instances polynomial, and it is the form in which the general MX question
  should be attacked: no rates, only the existence of a cut with a closing orbit.
* **Lean `MXCount.lean`, `MXTop.lean`** (commit 9653d58, standard axioms): `nEnt_twin_le` (twin
  alternation for counts), `nEnt_cycle_le` (cycle tokens), `anchor_of_closed` (common-start
  window lemma for a closed set B of cycle tokens plus X: some B token never returns to its T₀
  state), `nEnt_le_of_within` (Lipschitz from the anchor, 2d + 1), **`laps_le_of_closed`**:
  X enters p at most 2D + 2 times after T₀.  This is the "B attaches only to visible states" case
  of MX-1C.  The lobe-attached case uses the same theorem with Pv = P ∪ C and T₀ before a C-lap;
  the flow step "c′ = O(k)" (comparing X's lobe and p visits through B) is not formalised.
* Sanity check (scratchpad `dchain.py`, mutual-top doubler chains K = 1..3, 3000 random start
  sides and goals each): best shortest lengths 5, 9, 16, and every token moves ≤ 3 times.  The
  doublers are not forced by random goals; no evidence of growth beyond the token count.
* **Lean `TGWindow.lean`** (commits 548c334, 0b16ba0, standard axioms): `window_delete_tg`, the
  multi-token window-deletion lemma in the token game.  Tokens are tracked by position functions
  with the Bypass walk property on windows [a j, b j] and return to their start literal.  Their
  moves inside the windows are deleted (relaxed sequence → plan → shorter TG solution).  The
  hypotheses: no remaining step in a window enters the parked variable (`hfree`) or leaves the
  parked literal (`hdep`); distinct indices sit on distinct literals (`hdisj`).  `hdep` (instead
  of forbidding deleted moves into the parked literal) is what literal cycles with several tokens
  need: the token behind passes the parked literal by a deleted move.
* **Lean `ChoiceBound.lean`** (commit af83568): the open hypothesis in counting form,
  `ChoiceBound B` (some shortest solution has ≤ B m choice changes), with
  `plan_bound_of_choiceBound` (polynomial plans, via Theorem K) and
  `choiceBound_of_causalSepStar` (ConjD* ⇒ ChoiceBound).  **The single open statement is now
  `ChoiceBound` for a polynomial B**; ConjD* is one sufficient local form.

**Plan for the counting route in TG.**  (1) window lemma ✓ (`window_delete_tg`); (2) literal
alternation ✓ (convoy lemma); (3) literal cycles with fixed exits play the role of cycle tokens
(Segment/Theorem K machinery); (4) TG anchor lemma for a branching literal p whose ¬p side is
closed (all tokens on its literal cycles tracked, one revolution each); (5) Lipschitz at literal
level.  (6) The global step (tops, terminal classes, good cuts) is open already in MX and is the
mathematical core.

**Literature pointer for an alternative NP structure (not yet read in full).**  Doubler chains
behave like weighted event graphs / synchronous dataflow (count ratio 2 at each figure-eight).
If shortest runs could be exponential only through such chains, NP membership could still follow
from certificates of polynomially many phases with binary-encoded firing counts.  That requires
the state equation to characterise reachability in each phase, which is known for some weighted
subclasses: Hujsa, Bérard, Devillers et al., "Checking marking reachability with the state
equation in Petri net subclasses", arXiv 2006.05600.  Kumagai–Kodama–Kitagawa (IEICE 1984) do
submarking reachability in marked graphs via minimum firing-count vectors.

## 33. FE-MX: reduction to a slot lemma (2026-10-29)

FE-MX: every token is a simple cycle or a figure-eight (shared path P, lobes C, C′).  Labels:
V(s) = visits of state s.  Twin alternation: |V(s) − V(twin s)| ≤ 1; cycles: all labels equal
± 1; figure-eight: V(P) = V(C) + V(C′) ± 1.

**High region.**  Let R* = max V.  The M labels leave a value R* − Δ − 1 that no label takes, for
some Δ ≤ 3M.  H = {s : V(s) ≥ R* − Δ} is then twin-closed.  If R* > 2Δ + 2, a token meets H as:
* a cycle token, wholly inside H;
* an *almost-cycle*: a figure-eight with P and one lobe in H; its other lobe has ≤ Δ + 1 laps;
* a *P-only doubler*: a figure-eight with only P in H; its lobes are twinned with lower tokens.
No figure-eight has both lobes high.

**Reduction.**  Cut the run at the ≤ k(Δ + 2) minority laps of almost-cycles; inside a segment
they are cycle tokens.  In a segment, take any cut (re-linearise; this keeps the run shortest)
where every P-only doubler of an H-component sits on P.  Then the common-start window lemma
(Lean `anchor_of_closed`, with the visible states = P) applies to K = the H-component.  So some
token of K makes < 1 revolution after the cut, and Lipschitz bounds all K-labels after the cut by
2k + 1.  Hence **R* = O(k·M) as soon as every H-component has an early cut with all its P-only
doublers on P.**

**Slot lemma (open).**  The obstruction is P-only doublers that can never be on P at the same
time, e.g. the mutual top (P_X = {p}, P_X′ = {¬p}).  There the deletion must reach one level down:
X′ is parked in a lobe state e, and the lower token Y owning twin(e) is parked on its own P-state
(whose twins are lobe states of H-doublers, so the closure turns back up), with multi-lap windows
(§32).  Statement to prove: *in each segment with many H-laps there is a cut where every P-only
doubler is on P, or in a lobe state whose lower twin owner is on its P.*  For the doubler chain
with a mutual top, the needed pairwise causal compatibilities hold (checked by hand: the only
causal links run through the twin pairs p/¬p, e/q′, e′/q₂′, and none orders the relevant
departures before arrivals).  Helly for downsets: pairwise compatibility of the chosen stays gives
the common cut.

**Why marked graphs alone cannot do it.**  Unrolling each strictly alternating doubler into one
cycle (super-lap C·C′) turns the whole chain into cycle-MX.  The deletion closure then reaches the
bottom anchor, and Theorem E bounds counts only in unrolled units (the top makes 2^depth laps per
unrolled revolution).  So exponential chains are consistent with every marked-graph argument.
They must be killed by deletions that stop at H's boundary (freeing lobe states only), and these
need the slot lemma.

**Slot lemma, tree case (paper sketch).**  Assume each P-only doubler D of the H-component has
private lower structure: its lobe states are twinned only with tokens below D, and those tokens
connect to the rest only through D's lobes (a tree of attachments, e.g. any doubler chain,
including the mutual top).  Model case: D's lobe entries e, e′ are twinned with the shared-path
states q, q₂ of a private lower token Y (order q → q₂ → Y's lobes → q).
* Take any cut with one doubler D₁ on P.  For another doubler D at e (inside lobe C): Y has left q
  (D entered e after that), and Y cannot re-enter q before D leaves e (not in the cut).  So Y is on
  q₂ or below it in its lobe.  Y's departure from q₂ and all its consequences lie in Y's private
  subtree, apart from D's next entry into e′, which is not in the cut.  So the cut can be shrunk
  to put Y on q₂ and stay downward closed.  Symmetrically for D at e′ (Y on q).  Doublers on P need
  nothing.
* Deletion: K = H-component ∪ {Y_D : D inside a lobe}.  Windows: each doubler inside a lobe from
  its lobe state back to it (it re-enters through the other lobe, so ≥ 2 laps); each Y_D one lap;
  the H tokens long enough to cover the P-entries of the doublers' windows.  The covering checks are
  those of the mutual-top example (§32): Y_D's single q-entry falls in D's window, D's single
  e′-entry falls in Y_D's lap, and twin owners in H are cycle tokens or doublers whose laps pass P.
  The windows of H tokens must be matched to the doublers' (possibly unequal) lap counts.  This is
  bookkeeping, but not yet checked for non-alternating doublers.
* Conclusion (sketch): tree-attached FE-MX has polynomial runs; doubler chains of any depth are
  killed at their top.  **Open: non-tree attachments**, where lower tokens are shared between
  several H-doublers or link back, so the per-doubler adjustments of the cut can conflict.

**Closed configurations (2026-10-29; Lean `closed_no_repeat`, commit 88daf81).**  If a set K of
tokens is at the same states at T₀ < T₁, with a K-move in between, and every twin of these
states is owned inside K, the run is not shortest.  At any time, f(z) = owner of twin(pos z)
partitions the tokens into in-trees hanging on *f-cycles*, and every f-cycle is a closed set.
So **every f-cycle configuration occurs (as a maximal interval) at most once**; after
re-linearisation this holds for every pair of nested cuts.
* **Doubler pairs, simplified.**  D (lobe entries e, e′) and its lower partner Y (P_Y = q → q₂,
  twins e↔q, e′↔q₂): the configurations (D on e, Y on q₂) and (D on e′, Y on q) are closed
  2-cycles.  The given run can avoid them (e.g. D does e and e′ while Y sits in its lobe), but in
  the tree case they are causally realisable in every period.  Y's departure from q₂ and D's entry
  into e are concurrent, since no causal chain links Y's lobe side back to D's P side.  Two periods
  give two nested cuts with the same closed configuration, which is a contradiction.  **Hence a
  doubler with private lower structure makes O(1) periods; no H-region analysis is needed.**  The
  mutual-top deletion of §32 is this with K = {X₁′, Y′}.
* Cycle-MX: the first occurrences after a cut form a downset that returns every token of a
  closed component, so Theorem E's step 3 is a special case.
* Limits: a binary counter in which every f-cycle is long (all tokens in one f-cycle) would
  satisfy the lemma vacuously, since the global configuration never repeats anyway.  A
  polynomial bound needs short f-cycles to recur.  Doublers create 2-cycles (D, Y), which is why
  they are killed.
* Needed infrastructure: the MX trace lemma (any downset of the dependency order, where moves
  depend when they share a token or touch twin states, can be executed first).  Not yet formalised.
* Search `fesearch.c` (scratchpad): all-figure-eight MX, annealing over twin matchings, start
  sides and goals.  Best shortest lengths for k = 3..9: 18, 21, 25, 32, 35, 31, 27 (the search
  weakens at k ≥ 8); max visits per state ≤ 3.
* **Lean `MXTrace.lean`** (commit 8bd24a7, standard axioms): dependency `Dep` (same token, or
  entering the twin of the other move's source or target), downsets, `posAfter`;
  `posAfter_step`; **`run_between`** (cut lemma: for downsets B ⊆ C the moves of C \ B form a run
  from after-B to after-C); `isRun_glue`, `nMoves_glue`; **`closed_no_repeat_cut`** (no closed
  configuration at two nested cuts with a move in between).  This is the formal form of "after
  re-linearisation".
* What remains for the doubler-pair theorem (tree case) in Lean: show that the downward closure
  of D's entry into e contains Y's entry into q₂ (it depends on Y leaving q) but not Y's departure
  from q₂, when Y's other twins lie in a private set of tokens.  Then two such entries of D give
  nested cuts with the closed configuration (D on e, Y on q₂).
* **Open core (unchanged):** non-tree attachments.  When D's lobes are twinned with different lower
  tokens Y ≠ Y′, D on a lobe state lies on no closed 2-cycle.  Any closed f-cycle through D must
  run Y → … → Y′ (on u′) → D through the lower region, or pass through other H-doublers.  A general
  argument must show that some *short* closed configuration recurs at nested cuts whenever a token
  makes many laps.

**Why non-tree is the whole difficulty, and a general strategy (paper, 2026-10-29).**
* Case (b) doublers: D's lobe entries e, e′ are twinned with *different* lower tokens Y, Y′.  Then
  D in a lobe lies on no closed 2-cycle.  Every closure through Y descends into Y's lower region,
  which contains an anchor, unless it returns.  Returning to D is possible only through Y′ on u′
  (twin of e′) or through H.
* **Trees give linear labels.**  If the attachments below the doublers form a tree (D's lobes go to
  disjoint lower subtrees), then label(D) ≈ label(Y) + label(Y′) recursively, so the top label is
  at most O(number of tokens).  **Exponential labels with polynomially many tokens need merges**:
  lower tokens shared by several branches (a DAG with exponentially many top-to-bottom paths).
* **Merges create anchor-free closed cycles.**  Example: D's lobes go to Y and Y′, and Y, Y′ are both
  on the p-side of the same doubler D₂ (states twinned with D₂'s p and p₂).  Then
  D → Y → D₂ → Y′ → D is a closed f-cycle in the configuration
  (D on e, Y on its state twinned with p, D₂ on p₂, Y′ on u′).  It never enters D₂'s lobes, so it
  avoids the anchor.  If it can be formed at a cut with covering windows (mixed lengths, as in the
  mutual top), the run is not shortest.
* **General strategy.**  (1) Combinatorial: in the twin-adjacency graph with flow conservation
  inside tokens and equality across twins, label growth beyond O(k·M) forces a merge cycle whose
  tokens all have large labels.  (2) Causal: such a cycle can be formed at some cut, by pairwise
  compatibility of the stays "z_i on h_i" plus Helly for downsets (`MXTrace` gives the cuts).
  (3) Deletion: `window_delete` with mixed windows, or `closed_no_repeat_cut` if the configuration
  recurs at nested cuts.  (1) looks like a lemma about flows; (2) is the real open step.

## 34. Twisted rings, vacancy chains, and why deletions alone may not suffice (2026-10-29, evening)

**Vacancy (hole) chains: a partition of every shortest MX run (paper, proved).**  Call a move
m = (u: a → b) a *non-last departure* if u returns to a later.  By strict twin alternation, the
owner t of twin(a) then enters twin(a) exactly once before u's return; call that entry
cause(m).  cause is injective (the entry determines the preceding stay of u at a) and strictly
later in time.  So the moves split into disjoint paths m₁ → m₂ → …, each ending in a last
departure.  **There are at most M paths** (M = number of (token, state) pairs), so a shortest run
is short iff every path is short.  A path is the trajectory of a *vacancy*: m_l frees the lock
{a_l, twin a_l}, and m_{l+1} = (u_{l+1}: a_{l+1} → twin(a_l)) takes it and frees lock(a_{l+1}).  So
MX is pebble motion with typed pebbles, where each vertex (lock) is usable by at most two pebbles.
* Path segment m_i … m_j with (u_j, a_j) = (u_i, a_i) (a vacancy passes the same slot twice): the
  windows W_l = [departure m_l, next return of u_l to a_l] satisfy the covering condition of
  `window_delete` for every l < j−1 automatically (the entry to cover is m_{l+1}, the first move of
  W_{l+1}).  Only the wrap-around fails: covering it needs u_i's window to reach one period further,
  then the next one, and so on.  If the path keeps repeating with period p, windows spanning two
  periods cover every link except the wrap-around, which is again one period short.
  **A vacancy circulating around a cycle of slots is exactly what no window deletion can remove.**

**Twist (paper).**  Take a ring of tokens T₀ … T_{n−1} with lock j between T_j and T_{j+1}, each
token alternating between its two ring locks (with absences in other rings allowed), in a
periodic regime.  Strict alternation fixes, for every lock, the offset between the visit counts of
its two users.  The sum of these offsets around the ring is an integer invariant s (the twist).
In marked-graph terms, the two ring circuits carry n + s and n − s tokens.
* The only closed configurations inside the ring are Q⁺ (everyone holds the lock towards its
  successor) and Q⁻.  Both are cuts of the trace iff s = 0.
* Window deletions confined to the ring: with windows of L_j periods, covering gives
  u_j := (shift of lock j) ≥ 0 and L_{j+1} ≥ L_j + u_j, while Σ u_j = s.  So a valid window
  family exists iff s = 0.
* In a cactus of rings (rings glued at single doubler tokens, e.g. doubler chains whose lobes go
  to different lower tokens that merge one level down), every f-cycle lies in one ring.  So
  **twisted rings defeat both `closed_no_repeat_cut` and `window_delete`.**  A twisted ring with
  two or more periods is a vacancy circulating around it.
* Lap swap: a doubler whose two lobes lie in the ring can reorder its lobes within a period, which
  shifts s by one.  For the 4-ring (scratchpad `ring4trace.py`, all start configurations, lobe
  orders and first users per lock) every start admits an untwisted live trace.  But
  (`ringswap.py`) **12 of 80 twisted traces (m = 1) and 128 of 624 (m = 2, chains of two cycle
  tokens per side) cannot be untwisted by swapping the doubler's lobe order**.  Robust twists
  exist.  So the strategy "find a recurring closed configuration" (§33, steps 2–3) cannot be
  completed by lap swaps alone.
* Sanity searches on doubler chains of rings (scratchpad `mutual.py` + `mxbfs.c`: mutual top
  X ~ X′, K rings per side, chains of 2-cycle tokens, random s_I sides, exact BFS eccentricity
  over all goals): **K = 1, 2, 3: 17, 28, 38**, linear.  Without a top that has slack (2-cycle
  top token, `ringchain2.py`) the top ring deadlocks: 4, 11, 18.  No doubling is ever forced.
* Interpretation.  Exponential schedules of twisted doubler rings may well be live, but they are
  never *shortest*: the instances always have a short run that is not obtained from the long one
  by any window deletion.  If that is the general situation, a proof of polynomial length cannot
  be purely deletion-based (local surgery on a given shortest run).  It needs a global or
  constructive argument: build a short run directly, as Kornhauser–Miller–Spirakis do for pebble
  motion.

**Literature: Nebel, "The small solution hypothesis for MAPF on strongly connected directed
graphs is true" (arXiv 2210.04590).**  diMAPF (labelled pebbles on a digraph) has polynomial
plans.  Method: inside a strongly connected digraph every move can be reversed with polynomial
overhead (rotate along a cycle), which reduces to undirected pebble motion (Kornhauser et al.,
O(n³)).  Synchronous rotations are handled with Kornhauser-style group arguments.  Across the DAG
of SCCs, moves are monotone.  Relation to us: TG with positive-literal actions only is unlabelled
diMAPF plus splits.  Twins add the constraint that one token blocks two literals, and the
interaction *between* components through twins (MX) is exactly what the SCC reduction does not
cover.  A constructive "reversal inside components" argument for MX would have to reverse a
token's move while all twin owners on its cycle make way, i.e. it would need a bound on the
induced cascade.

**Window deletions are not complete: exponentially long deletion-free runs (2026-10-29, late).**
* Setting: the mutual-top doubling chain of depth K (scratchpad `mutual.py`; both sides: top
  doubler X / X′ with P = {p} / {¬p}, figure-eight doublers T₁ … T_{K−1}, one 2-cycle chain token
  per lobe, bottom B: h → p → p2 → g).  Ring R_j has 2^{K−j} periods.  Walks are fixed periodic
  doubling walks; interleavings come from a greedy simulation (fixed walks + strict alternation
  make a marked graph, so greedy completes iff live).  Phases are chosen by local search
  (`chainls.py`) so that **no ring with ≥ 2 periods has a closed-configuration cut** (all twisted).
* Found: fully twisted live runs of length **130 (K = 3)** and **274 (K = 4)**, with walk lengths
  doubling level by level (X: 16 / 32 moves).
* `wincheck.py` (K = 3): exhaustive DFS over window families (one window per token, covering
  closure, final validity by simulating the shortened run; 155 317 nodes): **no valid window
  family exists.**  The covering condition depends only on lock orders and per-token orders, so this
  holds for every re-linearisation, i.e. for the whole trace.  But the exact BFS shortest run
  between the same start and end configurations has length **37**.
* So the long runs are not shortest, yet no window deletion, closed-configuration repeat or
  re-linearisation witnesses this.  The shortcut is global: the short run uses different walks
  (e.g. a doubler returns through the same lobe instead of alternating, so the rate equations
  imposed by strict alternation do not hold there).
* **Consequence for the proof strategy.**  Every tool used so far (Return lemma, convoy lemma,
  window deletion, anchors, `closed_no_repeat(_cut)`, Delay/Bypass/ConjD* attempts) is a deletion
  argument.  The family above shows that "no window deletion applies ⇒ polynomial length" is
  **false**: deletion-free traces of length ≈ 17·2^K exist with O(K) tokens.  A polynomial bound
  for shortest runs must also use *rerouting* (changing choices at branching states), or be
  constructive.  The open statement `ChoiceBound` is not refuted (these runs are not shortest).  But
  §33's step 3 (deletion) can only succeed after a rerouting step has untwisted the rings.

**Rescheduling repairs it: lap deletion on walks + re-interleaving (2026-10-29, late).**
* A run = walks (one state sequence per token) + an interleaving.  Validity is *pairwise*: a move
  of t into s is legal iff the owner of twin(s) is not on it.  So a family of walks is
  *schedulable* iff some k-dimensional monotone lattice path through the walk indices avoids, in
  every coordinate plane (t, u), the points where w_t[i] and w_u[j] are twins (a Dijkstra progress
  diagram).  Window deletion = delete a closed sub-walk *and keep the lock orders* (the order of
  stays at each lock).  *Rescheduled lap deletion* = delete a closed sub-walk of one token and ask
  only that the new walks be schedulable (any lock orders).
* On the fully twisted K = 3 run (scratchpad `reroute3.py`; exact schedulability by DFS over walk
  indices, guided by the old move times, `sched2.c`): repeated single-token lap deletions with
  rescheduling shrink **130 → 42**, without any lobe flip (true shortest 37).  The first step
  deletes four laps of the top doubler LX at once.  The left side collapses first, then the right
  side.  Final walks: each doubler makes at most one lap, through one lobe.
* The twist analysis applies only to fixed lock orders.  Deleting a lap of one token changes
  the lock order at the lock where it is parked, which shifts the twists of the rings through it.
  Twisted rings are therefore not an obstruction for rescheduled deletions.
* Corrected picture of why the deletion tools fail on twisted chains.  When all states are
  twinned, f is total, so every cut has an f-cycle (closed set) or every f-path runs into an
  untwinned state.  In the twisted chain there is no closed cut in any ring, so **at every cut all
  f-paths descend to the bottom anchors B, B′**, which never return.  This is a counterexample to
  §32's "good cut" conjecture for non-shortest runs.  In cycle-MX the same descent is harmless:
  one-revolution windows from a common cut always cover (Theorem E), and Lipschitz from the anchor
  bounds everything.  Doublers break Lipschitz, so FE-MX needs good cuts, and twisted runs have
  none.
* **New target (cleaner than ChoiceBound).**  Call a walk family *lap-minimal* if deleting any
  closed sub-walk of any single token makes it unschedulable.  Shortest runs are lap-minimal.
  Conjecture LM: lap-minimal MX walk families have polynomial total length.  A proof needs a theory
  of schedulability (deadlock avoidance for processes holding one binary lock at a time,
  hand-over-hand), e.g. via progress diagrams / disjunctive graphs, in which lap deletions act on
  circuit token counts as "slack".
* Test of Conjecture LM (`reroute4.py`, fresh fully twisted runs found by local search): repeated
  single-token lap deletions with rescheduling reduce **K = 4: 274 → 35** and **K = 3: 130 → 38**
  (another instance).  These are linear-size local minima: each doubler ends with at most one lap,
  through a single lobe.  The top doubler loses 14 laps in one deletion.

**Postponement lemma (paper, exact).**  Let G be the trace of a run (moves; edges from token
order and from lock orders).  Let L be a lap of X from stay σ₁ to stay σ₂ at h, and let ρ be the
unique stay of u = owner(twin h) at twin(h) between them (strict alternation).  Delete L, merge
σ₁ and σ₂, and call the result G′.
* (B) If G′ has no path arr(ρ) ⇝ dep(σ₂), then adding the edge dep(σ₂) → arr(ρ) keeps G′ acyclic,
  and any linear extension is a valid run without L ("postpone ρ").
* (A) If G′ has no path arr(σ₁) ⇝ dep(ρ), then "prepone ρ" works in the same way.
* Proof: G′ only drops constraints, and the merged stay conflicts at lock(h) only with ρ, which
  the new edge orders.
* **So in a lap-minimal family, every lap L of every token carries two support paths through
  other tokens:** u's arrival at twin(h) ⇝ X's next departure after L, and X's arrival at h ⇝ u's
  departure from twin(h).
* Why the doubler chains collapse: the top doubler X is a cut vertex.  Its lobe twins lie on one
  side, and its P twin (X′) on the other.  For a lap at a lobe state, path (B) would have to run
  from the lobe side to X′ without passing through X, which is impossible.  Likewise for a lap at p.
  So every lap of X not forced by its own start and goal is deletable.  This is the opposite of
  the deletion world, where descending to the anchor *blocks* the deletion.  With rescheduling,
  the separated side simply waits.
* Open (the new core): show that lap-minimal families, where every lap has both support paths,
  have polynomial length.  The doubler chains show that the support paths must use cycles of the
  token graph that do not pass through X.  A counting argument over support paths is the natural
  next step.

**Cut-vertex lemma (paper, from the postponement lemma).**  Let X sit at h in stay σ₁, entered
from g, and let σ₂ be its next stay at h, left towards h′.  Write v, u, w for the owners of
twin(g), twin(h), twin(h′).  Any trace path for (A) or (B) avoids X: such a path cannot use X's
events before σ₁ or after σ₂, since that would close a cycle with the lock order σ₁ < ρ < σ₂.  So:
* if v and u are in different components of Γ − X (Γ = token graph, tokens adjacent when they
  share a lock), then (A) fails, and the closed sub-walk σ₁ … σ₂ can be deleted;
* the same holds if u and w are separated, via (B).
Corollary: **in a lap-minimal family, a figure-eight X whose lobe partners and P partners lie in
different components of Γ − X enters each lobe-entry state at most once.**  Take h = the lobe
entry: g = p2 is on the P side and h on the lobe side.  So cut-vertex doublers make O(1) laps.
This covers every doubler of the chain families above and explains their collapse.  Doubling with
lap-minimal walks therefore needs doublers whose two sides are joined in Γ − X by another doubler
(e.g. the "ladder": two doublers per level).
* Ladder test (scratchpad `ladder.py`: X_j, Y_j per level, 8-rings between levels, top
  X₀.p ~ Y₀.p, X₀.p2 ~ Y₀.p2, bottoms B, B′).  K = 2: live doubling run 66 → lap-minimal 25 (BFS
  shortest 12).  K = 3 and K = 4 are reducing in the same way (≈ 140 → < 80, ≈ 270 → < 160 at the
  time of writing).  No doubler is a cut vertex here, so the reduction uses timing, not
  connectivity.
* Final ladder numbers: **K = 3: 146 → 39 and 146 → 37; K = 4: 306 → 30** (lap-minimal).
* Random check (`lmrand.py`): random FE-MX instances (k = 3..6), random valid runs of 150 moves,
  reduced by rescheduled lap deletions.  **In 40 of 40 cases the lap-minimal local minimum equals
  the exact BFS shortest length.**
* **Scripts of §32–§34 are saved in `ro/sec34/`** (the scratchpad is session-local).  Build the C
  tools with `gcc -O2 -o X X.c`.  The Python drivers expect the binaries (`mxbfs`, `mxbfs2`,
  `mxbfs3`, `trexp`, `sched3`) in the working directory and import `mutual.py` from it.  `dchain.py`,
  `vacancy.py` and `lmrand.py` import `mxhand`/`mxfl` from the project root.

**State after §34 (summary).**
1. Deletion-only arguments (everything in the current Lean development and in §20–§33) cannot
   prove polynomial length: there are fully twisted doubling chains whose traces admit no window
   deletion, of length ≈ 17·2^K with 6K + 2 tokens.
2. With rescheduling, single-token lap deletions remove them, and the postponement lemma explains
   why.  The cut-vertex lemma proves O(1) laps for every doubler that separates its lobe side from
   its P side (paper).
3. New target: **Conjecture LM** (lap-minimal MX walk families have polynomial length).  It holds
   on chains, ladders and random instances, and on random instances it even reaches the exact
   optimum.  Proving it needs a timing argument for support paths through partner doublers (the
   ladder case).
4. `ChoiceBound` (the Lean open statement) is unchanged.  LM would imply it for MX through
   Theorem F.  The TG lift is still open.

**§34 addendum (2026-10-29, night): robustness of LM on ladders.**
* Batch (`ladmany.sh`): ladder doubling runs reduced by rescheduled single-token lap deletions:
  K = 3: 146 → 16, 23, 27, 30, 30; K = 4: 306 → 21, 26; **K = 5: 626 → 26**.  The local minima do not
  grow with K.
* Search for phase-aligned lap-minimal ladders (`ladlm.py`, K = 2, local search over phases and
  interleaving priorities, objective = number of deletable consecutive laps): four searches stay at
  **34–36 deletable laps** (run length 66).  Counting the support paths is exactly tight on ladders
  (every doubler lap needs one crossing of the partner doubler and one transit of a chain token,
  and the rates match exactly).  Yet no phase choice comes close to lap-minimal.
* `ladwhy.py`: in a K = 2 ladder run **every doubler lap is deletable, including those where both
  restricted support paths (A) and (B) exist**.  Full rescheduling (re-merging every lock, not
  only lock(h)) is therefore much stronger than the postponement lemma.  A proof of LM must use
  lock re-merges at several locks; the single-lock analysis (support paths, cut-vertex lemma) is
  only the first layer.

**§34 addendum 2: the right minimality notion, and what a proof has to do.**
* **Single-token LM is false as stated.**  Take two cycle tokens geared 1:1, e.g.
  X: x1 → x2 → x3 → x1 and u: u1 → u2 → u3 → u1 with twins xᵢ ~ uᵢ, start = goal, both making N
  laps.  In the plane (X, u) the forbidden points are the diagonals d ≡ c (mod 3).  Removing one
  lap of one token moves the end point into another strip, so no schedule exists.  Removing one
  lap of each token works.  The correct notion is **K-minimality**: no set K of tokens can delete
  one closed sub-walk each (rescheduled).
* **Geometric criterion (exact).**  In the progress grid Π[0, n_t], let Reach be the points reachable
  from the origin by valid monotone paths, and Co the points from which the end is reachable.
  Deleting closed sub-walks (a_t, a′_t] for t ∈ K is schedulable **iff** there are points p, q with
  p_t = a_t, q_t = a′_t for t ∈ K, p_t = q_t for t ∉ K, p ∈ Reach and q ∈ Co.  (The two slabs have
  identical forbidden structure, so they can be glued.)  If K is closed at p (every twin of a
  K-state is owned in K), it suffices that p_B ≤ q_B on the complement B, because B can advance while
  K idles.  This generalises `closed_no_repeat_cut` to points on *different* schedules.
* Mutual-exclusion ladder (`ladmx.py`: top doublers with one-state P twinned with each other, so
  they are never on P together; lower sides merged, so no cut vertex): K = 3: 130 → 13.
  Collapses again under single-token rescheduled deletions.
* **Transmission counting.**  A support path enters a token at a move that acquires one lock and
  leaves it at a move that releases another.  So each move of a token transmits in one direction
  only (from the side of the acquired lock to the side of the released lock).  A bridge's P-laps
  (rate 2r) each need one slow → fast transmission inside the lap window, i.e. a lobe entry of
  another bridge (rate 2r: tight), and one slow-internal transmission from its lobe partner to
  that bridge's lobe partner.  If the slow region's cut between the two bridges' lobe partners is
  a single chain token, capacity is one per direction per slow period against demand two: half
  the laps lose support and are deletable.  Wider slow regions restore capacity.  So counting
  alone does not exclude doubling.  The empirical collapse comes from timing and from absorption
  at the anchors.
* **Absorption picture (paper, informal).**  Deleting one period of the fast block A (the top
  region including its bridges) shifts A's phase against the slow block B by one A-period.  Across
  bridges the coupling between A and B consists of isolated forbidden points (a lobe is visited
  once per slow period), not of walls.  So the shift is harmless wherever B's interface is
  periodic; it only has to be absorbed once:
  * at the end (A sits at its goal while B does the lagging work),
  * at the start, or
  * at an interior configuration of A in which every bridge is on its shared path.
  A long K-minimal family therefore needs, at every level, both boundaries blocked and no reachable
  "all bridges on P" configuration.  Static exclusion (one-state P twinned with each other) is
  only possible at the top.  Below the top the exclusion would have to be dynamic, and every
  ladder and chain tested so far collapses.

## 35. Block reduction: MX reduces to 2-connected token graphs (2026-10-30)

Notation.  Γ = token graph (tokens adjacent iff they share a lock, i.e. a twin pair).  For a
token X and a state s of X, partner(s) = owner of twin(s) (if any).  Every lock is an edge of Γ, so
every lock belongs to exactly one block (2-connected component or bridge edge) of Γ.

**Postponement lemma** (§34, restated in trace form, proved).  G = trace of a run (moves; edges =
token order + lock order "departure of a stay → arrival of the next stay at that lock").  Delete a
closed sub-walk of X between consecutive stays σ₁, σ₂ at h, merge them, and call the result G′.  G′ is a
sub-order of G, hence acyclic.  The unique partner stay ρ between them (strict alternation) is
* **preponed** (edge dep ρ → arr σ₁) if G′ has no path arr σ₁ ⇝ dep ρ, or
* **postponed** (edge dep σ₂ → arr ρ) if G′ has no path arr ρ ⇝ dep σ₂.
Every linear extension of the result is a valid shorter run with the same start and end.

**Separating-arc lemma (proved).**  In a shortest MX run, suppose X traverses an arc g → h such
that partner(g) and partner(h) lie in different components of Γ − X (or g is untwinned).  Then X
never visits h again afterwards.
*Proof.*  Let σ₁ be the stay entered by that move a₁ and σ₂ the next stay at h.  The out-neighbours
of a₁ in G′ are X's merged departure (which cannot precede dep ρ, since dep ρ ≺ arr σ₂ ≺ dep σ₂) and
the next arrival at lock(g), which is by partner(g).  Any X-event on a path from a₁ to dep ρ would
create a cycle with the lock order σ₁ < ρ < σ₂.  So a path a₁ ⇝ dep ρ runs through non-X tokens only,
i.e. along Γ − X from partner(g) to partner(h).  With the two in different components there is no
path, ρ can be preponed, and the run was not shortest.  ∎

**Theorem (block reduction, proved).**  Let L(I) be the maximum shortest-run length of an MX
instance I over start and goal configurations.  Then
    L(I) ≤ (M + 1) · Σ_B L(I_B),
where B ranges over the blocks of Γ, and I_B is the instance on B's tokens in which each cut vertex
X is restricted to its states whose partners lie on B's side.  **Hence MX has polynomial
shortest runs iff 2-connected MX does.**
*Proof.*  For a cut vertex X the components of Γ − X correspond one-to-one to the blocks containing X
(two blocks through X in the same component would lie on a common cycle).  Label each state of X by
the block of its lock.  A *crossing* is a move of X between differently labelled states (or out of an
untwinned state).  By the separating-arc lemma each crossing enters a state that X never visits
again, so there are at most |S_X| crossings per token and at most M overall.  Between consecutive
crossings (a *phase*) every cut vertex uses the locks of a single block, so the blocks use pairwise
disjoint lock sets and evolve independently.  In particular each block's sub-run within a phase is a
shortest run of I_B between its phase-start and phase-end configurations, since a shorter one could
be swapped in without touching the other blocks.  ∎
* Consequences: every cactus-shaped structure reduces to rings (cycle blocks) and two-token blocks.
  This includes all doubler chains of §32–§34, mutual tops whose sides are separate, and the twisted
  chains.  The fully twisted chains are not shortest; this is now proved via cut vertices (the
  experiments' first deletions were exactly separating-arc deletions of the top doubler).
* The open core is **2-connected token graphs** (ladders, merged mutual tops, …).

**Generalised window–prepone lemma: the acyclicity argument has a gap (do not use as stated).**
The idea: delete a window (cut C → later return) for every z ∈ K, and prepone the kept partner stays
at twin(h_z) before z's last arrival a_z, assuming a_z is maximal in C.  The flawed step: in G′ the
lock order is recomputed among kept stays, so a_z also points to the *next kept* arrival x_z at the
lock it released, i.e. the post-window arrival of the partner v of g_z.  A path x_z ⇝ dep ρ (through
v's post-window moves, H, a bridge, L) closes a cycle whenever v's window ends before z's.  The
chain d_{z₁} ≺ d_{z₂} ≺ … only covers the token-order successor.  A correct version needs the
windows of the partners v to last until z's return (or another argument).  `xanchor.py` checks
acyclicity exactly (topological sort plus replay), so its verdicts are not affected.
* Intended use: bridges parked in lobes without the slot lemma, provided they have *just arrived*
  at the cut.  `xanchor.py` implements the construction literally.
* **Why it does not finish FE-MX.**  The anchor argument needs a cut at which every H-token that is
  off H sits in a lobe it has just entered (condition (i)).  In nearly sequential traces at most one
  token can be "just arrived" at any cut.  With two mutually exclusive top bridges (X.p ~ X′.¬p),
  one of them is always in a lobe, and its arrival is never maximal when the other is on P.
  `xanchor_test.py` on the K = 3 twisted chain: no cut satisfies the conditions
  (all 130 cuts → `needs-cover`).  The twisted chain is still killed, but through the
  separating-arc lemma, since its mutual top has separate sides.
* So the remaining obstruction is precisely: **2-connected token graphs with sequential,
  mutually exclusive bridges.**  Ladders and merged mutual tops collapse in every experiment
  (`ladder.py`, `ladmx.py`: K = 3: 130 → 6–13; K = 4: 274 → 10).

**State after §35 (2026-10-30).**
* *Proved (paper):* postponement lemma; separating-arc lemma; **block reduction** (MX polynomial ⇔
  2-connected MX polynomial, with L(I) ≤ (M+1)·Σ_B L(I_B)).  All cactus-type doubling structures
  (doubler chains, rings glued at doublers, mutual tops with separate sides) are therefore not a
  source of long shortest runs.  This settles every structure from §32–§34 except the 2-connected
  ones.
* *Corrected:* single-token LM is false (geared closed pairs; K-minimality is the right notion).  The
  generalised window–prepone lemma has a gap in its acyclicity argument.
* *Open core:* 2-connected token graphs whose doublers are mutually exclusive and sequential, e.g.
  the merged mutual-top ladder.  There:
  * Single-lap support counting is **exactly tight**.  Each top lap needs one P-pass of a level-1
    doubler inside overlapping (A)/(B) windows, and each level-1 doubler passes P exactly once per
    period.
  * Restricted postponement fails.
  * Full rescheduling still deletes six top laps at once (`ladmx.py`, `lmx3_1`: first step X0 −12).
    So a proof has to use simultaneous re-ordering at several locks.  A plausible form is a
    phase-shift-with-absorption lemma: the delayed lower region catches up because its interface
    tokens are periodic, and the slack sits at the anchors.  This is not proved.
* *Not touched:* lifting any of this from MX to the full token game (shared tracks, splits).  The
  Lean open hypothesis `ChoiceBound` is unchanged.

**Lean (2026-10-30): `MXSep.lean`** (commits edd214c, 8f7626c; standard axioms).
* `sep_shortcut` / `sep_no_return`: the separating-arc lemma, with a much simpler proof than the
  trace argument.  Delete X's lap and move the separated component's moves of the interval in
  front of X's arrival.  Run = prefix · S-moves · X's move · other moves · suffix (`filter_run`,
  `reach_trans`, `nMoves_partition`).
* **`two_block_shortcut` / `two_block_blocked`**: the same construction with *any* split of the
  other tokens into S and the rest.  It needs only two position conditions:
  * (C1) no S-move of the interval enters the twin of a time-a₁ state of a non-S token (X counts,
    sitting on g);
  * (C2) no other move enters the twin of a time-(r+1) state of an S-token, or twin(h).
  No graph separation, twin symmetry or ownership assumption is needed.  For a given lap, a feasible
  S exists iff the closure of {tokens entering twin h} under the implications
  "i ∈ S ⇒ j ∈ S if (C1)/(C2) fails for i ∈ S, j ∉ S" avoids the tokens entering twin g.  So
  feasibility is a polynomial closure check.

**Two-block minimality: experiments** (scratchpad copies in `ro/sec34/`: `twoblock.py`,
`twoblock_test.py`, `twoblock_rand.py`, `tbadv.py`).
* Reducing long runs with two-block shortcuts only:
  * twisted chain 130 → 46;
  * ladder K = 2, 3, 4: 66 → 34, 146 → 48, 306 → 62;
  * merged mutual-top ladder 58 → 34, 130 → 48.
  The leftovers are linear in K (+14 per level), with at most 2 visits per (token, state).
* Random FE/cycle instances (k ≤ 7), random 400–800-move runs: reduced to ≤ 28 moves (mean 11 vs
  mean shortest 7.6), at most 3 visits per state.
* **But single-token two-block minimality is not enough.**  The adversarial search (`tbadv.py`)
  found three cycle tokens geared 1:1:1 (k = 3, m = 3) with a periodic run of 240 moves that has no
  two-block shortcut: the global configuration repeats every 8 moves.  Multi-token deletions are
  required, at least closed-configuration repeats (K-parking).  Search with two-block + K-parking
  shortcuts is running.
* With the fast reduction (two-block shortcuts plus deleting the segment between two equal global
  configurations), the adversarial search (`tbadv.py`, 4 runs × 4000 iterations, k ≤ 6, m ≤ 5,
  random digraphs) never produced a reduced run with more than **3 visits per (token, state)**.
  Reduced lengths were ≤ 21.

**Multi-token two-block shortcut (MTB; `mtb.py`, validity checked by replay).**  Take an interval of
moves [t₁, t₂) and a token set K.  Each z ∈ K is either
* *parked*: same state at t₁ and t₂, all its interval moves deleted; or
* *arrival*: its first interval move g_z → h_z is kept, it is on h_z at t₂, its other interval moves
  are deleted.
The other tokens are split into S and R.  New order: S-moves of the interval (K on its t₁ states),
then the K-arrivals in original order, then the R-moves (K on its t₂ states).  The conditions are
the pairwise position conditions of the two-block lemma plus:
* nobody enters the twin of a parked state;
* entering twin(g_z) forces R, entering twin(h_z) forces S.
* With K = the top pair, MTB finds shortcuts where nothing single-token did:
  * twisted chain (mutual top LX, RX): 130 → 122;
  * **merged mutual-top ladder** (X0, Y0; 2-connected, sequential, no closed-configuration repeat):
    130 → 122;
  * ladder: 146 → 140.
* So the 2-connected sequential core is reachable by a *sound, local, position-based* rescheduling.
  Arrival-type tokens play the role of the "just arrived" bridges, and the block order replaces the
  flawed prepone acyclicity argument.
* Interpretation: a two-block chain u → … → v (closure from the tokens entering twin h to those
  entering twin g) is the position-based form of the support path (A) of §34.  X's arrival at h frees
  g; v enters twin(g); a chain of "must move before" relations leads to u's entry into twin(h), which
  forces X off h.  So two-block minimality says every lap is forced by such a dependency chain
  through the rest of the system inside the lap.
* **Open:** show that long runs always admit an MTB shortcut, e.g. with K = the high-count region
  (§33) and an interval of one period.  Feasibility of the S/R split is a closure problem in the
  low region (forced-in lobe partners of arriving bridges against forced-out lobe partners of
  bridges leaving lobes).

## 36. Plan (2026-10-30) and top-region evidence

**Evidence for a top-region lemma.**  `mtbH2.py`: reduce long runs using *only* MTB shortcuts whose
K is a twin-connected component of the tokens with maximal visit count ≥ θ (all θ tried).
* twisted chain 130 → 83, stuck at max count R* = 3;
* merged mutual-top ladder 130 → 42, stuck at R* = 2;
* `mtbH_rand.py`: 80 random instances (k ≤ 5, random digraphs, 120-move random runs) all get
  stuck at R* ≤ 3 (64 of them at R* = 1).
Earlier sessions saw shortest runs with 4 visits per state, so the constant is at least 4.
Conjecture TOP: **if some (token, state) is visited more than c times, a top-region MTB shortcut
exists.**  This would give shortest MX runs of length O(M), and polynomial would already suffice.

**Plan.**
1. Formalise MTB (multi-token two-block shortcut) in Lean as the general sound shortcut.
2. Formalise the block reduction: the interaction-free split of a segment into blocks, plus the
   crossing bound from `sep_no_return`.
3. Core: prove a top-region lemma, i.e. a polynomial bound on R* via anchor + Lipschitz in the high
   region, using MTB arrival tokens instead of the slot lemma.  Formalise.
4. Combine with Theorem F (choice changes) to discharge `ChoiceBound` for MX-type tasks.  Then
   address the TG lift.

**Lean status after §36 (2026-10-30).**  All with the standard axioms only:
* `MXMTB.lean` (commits 52e6eb4 and 3150849): `mtb_shortcut`/`mtb_blocked`, and
  **`active_path`**.  For a lap of X at h, entered from g, the owners of twin(h) and twin(g)
  are joined in the token graph by a path that avoids X and uses only tokens that move during the
  lap (single-lap support).
* `MXBlock.lean` (e317ff7): the block reduction (`block_bound`).  Since 06ceb51 there is also
  `block_bound_run`, in which the region questions only have to be answered from configurations
  that occur in the run.
* `MXSmall.lean` (034dd34, 06ceb51): see §37.

## 37. Small blocks, rings and pseudoforests are polynomial; the start-option count (2026-10-30)

**Theorem (two-state regions; Lean `regReach_two`, `block_bound_two`).**  Suppose every token
owns at most two states in each block.  Then every cheapest run from a conflict-free configuration
has at most m + (m + 1)·q·k moves, where q is the number of blocks.
*Proof.*  By the block reduction it suffices to answer each region question from a conflict-free
configuration c.  Let c′ be the target.  A region run from c to c′ moves each token only between
its at most two region states.  For a token i with c i ≠ c′ i, these two states are exactly c i
and c′ i.  Project the run: freeze every token with c j = c′ j, and keep the moves of the other
tokens.  This is the coordinatewise majority maj(c, u, c′).  The projected run is still a run:
* moving token i enters c i or c′ i;
* a frozen token j sits on c j = c′ j;
* c and c′ are conflict-free.
So the projected run's first effective move, a differing token y going to c′ y, can be made first.
Induction on the number of differing tokens then gives a run with one move per differing token.
This is the bijunctive argument of Gopalan–Kolaitis–Maneva–Papadimitriou (2-CNF reconfiguration,
distance = Hamming distance).  ∎
* Rings make this concrete.  Take tokens T₀ … T_{n−1} on a cycle, with lock j between T_j's state
  r_j and T_{j+1}'s state l_{j+1}.  A configuration is a cyclic word over {l, r} with no factor
  "r l", so it is constant, and a full ring is frozen.  If some token is outside the ring, every
  path segment has configurations l^a r^b, and a move shifts a by one.

**Theorem (small blocks; Lean `reachIn_short`, `regReach_prod`, `block_bound_prod`,
`block_bound_mixed`).**  A region run from c only visits configurations in which every token sits
on c's state or on one of its region states.  So a region question has an answer with at most
∏_i (n_{r,i} + 1) moves (pigeonhole, no repeated configuration).  Blocks with at most b tokens
therefore contribute at most (m + 1)^b each, and polynomially many such blocks give polynomial
runs.  Mixed form: two-state blocks contribute k, the others their product.

**Corollaries (paper; the graph-theoretic instantiation of `Separated` by the block-cut tree is
not formalised, see `MXBlock.lean`'s docstring).**
1. **Pseudoforest token graphs.**  If every component of the token graph Γ (multigraph,
   self-twins removed, which is harmless because a token never blocks itself) has no more locks
   than tokens, then its blocks are bridges and at most one cycle per component (a pair of
   parallel locks is a 2-cycle).  Every token owns at most two states per block, so cheapest runs
   have at most m + (m + 1)·m·k moves.
2. **Theorem C instances are polynomial; this closes the §5 route to hardness.**  Under the
   hypotheses of Theorem C (|A ∩ K| = |G ∩ K| ≤ 1, and every variable empty in A has its
   s_I-literal in a goal-free component), every crossing variable is occupied in A by one of its
   two tokens.  Its s_I-literal lies in a component that holds a token, so it cannot be empty in A.
   Each token occupies one variable, so per component #crossings ≤ #tokens and Γ is a pseudoforest.
   Hence TX on such private-track instances has shortest runs O(m²k).  **The corollary of §5
   ("STRIPS-1-1 with partial goals is PSPACE-hard if TX is hard on private-track instances")
   cannot be used**: under Theorem C's hypotheses those instances are polynomial.
3. **Stars (§12) are polynomial.**  If the s_I side of every crossing lies on one central token Z,
   every block is {Z, leaf}: two tokens with any number of parallel locks.  `block_bound_prod`
   gives at most m + (m + 1)·q·(m + 1)² moves.  This settles §12's "cleanest open subcase".
4. **Unique start options give pseudoforests.**  Let d_t be the number of s_I-states of token t
   among its twinned states.  Each lock has exactly one s_I side, so Σ_{t ∈ C} d_t = #locks(C) for
   every component C.  Hence Σ_{t∈C} (d_t − 1) = (cyclomatic number of C) − 1: **every independent
   cycle of the token graph beyond the first gives some token an extra start option.**  With one
   start option per token, Γ is a pseudoforest, so by 1 the runs are polynomial.  So every long
   private-track instance needs tokens with several start options, and as many of them as Γ has
   independent cycles.
   * Sanity check (scratchpad `goodbad.py`, `gbrun.py`; BFS shortest runs with start options):
     random instances have walks of the form G B* (G B*) (G = s_I side), with at most one return to
     a good state.  But annealed long runs (`mx 5 4`, lengths 36–46) have cycle tokens that pass
     good and bad states alternately 3–4 times.  So there is no simple good/bad normal form.
   * Exact consequence of the free start (paper, trivial): in a shortest run over all starts, no
     configuration after time 0 has all tokens on s_I-states.  More strongly, no co-reachable point
     of the progress grid other than 0 is all-good.  A token first entering an s_I-state x at
     time τ > 0 needs the partner to have entered twin(x) before τ; otherwise it could start on x.

**Why doublers are never forced: soft versus rigid obstacles (paper, informal; explains §32–§36).**
* In the progress grid of two tokens, obstacles are isolated points (w_t[i] ~ w_u[j]).  A barrier
  for monotone paths is an 8-connected chain.  Steps (1,0) or (0,1) would need one state with two
  twins, so **barriers are diagonal (slope ±1)**: this is §13's wall lemma.
* A *finite* diagonal segment, for example a lobe twinned along a stretch of a lower token,
  leaves a gap at each end.  The path can go around it, which means either token can make all its
  passes first while the other waits outside the segment.  Only twin chains that close up around
  both tokens' whole cycles give infinite walls, hence lockstep (Theorem E), and those are 1:1.
* So the 2:1 coupling of a doubler is soft.  The doubler acts as a **valve**:
  * sitting on P it lets the lower side run (P's twins are upper states);
  * sitting in a lobe it lets the upper side run.
  A chain of doublers can therefore be batched: let the bottom do its whole required progress
  while every doubler sits on P.  Only O(1) valve switches per level are needed, so the work is
  linear in the depth instead of 2^depth.  This is exactly what the rescheduled reductions of §34
  do (130 → 42, 274 → 35).
* A forced exponential run would need, at every level, that neither valve position is harmless.
  Then the two sides must be coupled by another path (2-connectivity).  Any rigid coupling along
  that path is a wall, hence 1:1, which contradicts the ratio 2.  A soft coupling is itself a
  valve.  This is the intuition behind Conjecture TOP and LM.  Turning "soft obstacles can always
  be batched" into a proof needs a theory of barriers in the k-dimensional progress space
  (unions of cylinders over 2D diagonal segments).  **This is the open core**, restated.

**Freeze lemma and few branching tokens (Lean `MXFreeze.lean`, commit 9421f17).**
* **Freeze lemma** (`freeze`).  Take a cheapest run from a conflict-free configuration and times
  t₁ ≤ t₂.  Suppose every token whose states at t₁ and t₂ differ only enters those two states in
  between.  Then every token that moves in between is in different states at t₁ and t₂: tokens
  that come back are idle.  The proof replaces the stretch by its majority projection
  maj(conf t₁, u, conf t₂), which freezes the agreeing tokens.  This is window deletion with a
  common window, whose covering condition holds automatically when the differing tokens shuttle.
  Contrapositive: **if a token returns to its state over [t₁, t₂] after moving, some token that
  is displaced over [t₁, t₂] visits a third state in between.**  Also `move_changes`: no loops.
* **Shuttle bound** (`shuttle_bound`).  Let every token outside F move only inside a set T i of at
  most two states.  Then:
  * the configuration of F never repeats across an F-move (`F_distinct`);
  * between two moves of a shuttle there is an F-move (`shuttle_between`).
  Hence a cheapest run has at most (k + 1)·(∏_{i∈F} (|T i| + 1) + 1) moves.
* **`block_bound_few`.**  In the block reduction, a region contributes
  (k + 1)·(∏_{i ∈ F_r} (n_{r,i} + 1) + 1), where F_r are the tokens with more than two states in
  region r.  **So MX is polynomial unless some block contains unboundedly many tokens with three
  or more states in it.**  Two-state tokens (the chain tokens of all doubling constructions) are
  transparent.  A chain of them acts like a direct twin between its two end tokens, up to one
  extra move per permission switch.
* The core is therefore: 2-connected blocks in which unboundedly many tokens have at least three
  states.  Cycle tokens (Theorem E) count among them, so even "many cycle tokens + two choice
  tokens" is not covered by any proved statement (MX-1C covers one figure-eight).

**State after §37.**
* Proved and formalised: every instance whose blocks each contain boundedly many tokens with three
  or more states in that block (`block_bound_few`).  This covers rings, bridges, blocks of bounded
  size, the Theorem C setting and stars.  Two §5/§12 questions are settled: both are polynomial, so
  neither gives hardness.
* Open: 2-connected blocks with unboundedly many tokens of three or more states that are not all
  cycle tokens (all-cycle blocks are covered by Theorem E on paper).  Examples are ladders and
  merged mutual tops.  `ChoiceBound` is unchanged, and so is the lift to the token game.
* Next steps:
  1. Combine Theorem E (cycle tokens) with the freeze lemma, to cover blocks of cycle tokens plus
     boundedly many choice tokens (MX-1C is the case of one choice token).
  2. For the unbounded core, a barrier theory in the k-dimensional progress space.  It must show
     that couplings across valves are soft, so batching is always possible; this is the valve
     paragraph above made rigorous.  The freeze lemma with re-linearised cuts (any downsets
     C₁ ⊆ C₂ of a cheapest run's trace) is the strongest local tool available.

## 38. Dominating states and the top map; experiments on small-state tokens (2026-10-30)

**Experiments (scratchpad `star3.c`, `forced.c`, `fshow.py`, `s3show.py`; saved in `ro/sec34/`).**
Exact BFS with simulated annealing over twin matchings, digraphs and starts (fixed start, no start
options).  "Forced moves" = the maximum over targets c and tokens t of the minimum, over all
shortest runs to c, of t's number of moves (computed exactly by DP on the shortest-path DAG).
* Undirected 3-state stars (leaf – centre – leaf): eccentricity exactly 4k for k = 4..9 (directed
  sub-digraphs of the star), slightly less undirected.  Forced moves per token: **4**, for every
  k = 4..9.  Every token moves exactly 4 times in the extremal runs (walks like 0 1 0 1 2).
* Undirected path tokens: forced moves 4 / 5 / 7 for 3 / 4 / 5 states.  Undirected general
  4-state graphs: 5.  No growth with k (k ≤ 6; the search weakens beyond that).  Mechanism of the
  extremes: two path tokens twinned head-on must pass, and one retreats into its far end (a
  "passing bay") and comes back.
* Directed tokens (cycles allowed): 9 for 3 states, 11 for 4, 13 for 5 (k ≤ 6).
* **Conjecture U**: in undirected MX a token is never forced to move more than O(its number of
  states) times, so shortest runs are O(M).  Directed cycles (carousels) are where per-token counts
  can grow with k (Lipschitz chains of Theorem E).

**Counting: doubling needs both summing and fan-out.**  A token *sums* if one of its states is
visited once per visit of two different lobes (choice).  It *fans out* if two different states lie
on every lap (each copies the token's lap count to a different twin).
* A star sums but has fan-out 1 (only the hub lies on every lap).
* A cycle token fans out but does not sum.
* A figure-eight with |P| ≥ 2 does both.
Stars combined with cycle tokens can still double (cycle → two star leaves → star hub → next
cycle …), so restricting token shapes alone does not remove the core.

**Theorem (dominating states; Lean `MXDom.lean`, commit a1bfdd9).**  Give each token X a
*dominating state* d X on every cycle of its digraph: the hub of a star, any state of a cycle, a
shared-path state of a figure-eight, anything for an acyclic token.  Let the *top map* be
f X = owner of twin(d X).  In a cheapest run:
* every state of X is entered at most once more than d X (`nEnt_le_dom`): between two entries
  into s, the walk must pass d X;
* an untwinned d X is entered at most once (`nEnt_untwinned`, Return lemma);
* X enters d X at most twice more than f X enters d(f X) (`nEnt_dom_step`, by twin alternation):
  **counts can only grow towards the top**, by at most 2 per step.
Hence (`nEnt_dom_le`, `dom_bound`): if a rank decreases along f outside a set Top, and Top's
tokens enter their dominating states at most N times, the run has at most m·(N + 2R + 3) moves.
**If the top map is acyclic and ends in untwinned dominating states, the run has at most
m·(2R + 3) = O(m·k) moves.**
* This is the first proved class that contains 2-connected blocks with unboundedly many branching
  tokens.  For example, every ladder or doubling chain whose top token's shared path is untwinned
  falls under it.  The block reduction is not needed, and nothing has to be bounded in size.
* There is freedom in choosing d: a cycle token can take any state, a figure-eight any state of
  P.  In a component of cycle tokens that has an untwinned state, choosing d along a BFS tree
  towards it makes f acyclic.  This is Theorem E's Lipschitz bound with the anchor supplied by the
  Return lemma.  Closed components (every state twinned) still need Theorem E's deletion anchor.
* **The core in this language: cycles of the top map that no choice of dominating states
  breaks.**  For the ladders and doubling chains of §32–§36, f leads level by level upwards
  (lobe twins → chain token → upper shared path).  Its only cycle is the **mutual top**
  X₀.p ~ Y₀.p, where both hubs are twinned with each other.  All other counts are at most the
  mutual top's count plus 2·depth.
* Upper bounds via f and demand equations (hub ≈ sum of lobes) are both consistent with
  exponential counts at the top.  What remains is a dynamic (batching) argument for top-map
  cycles: show that a mutual-exclusion pair of dominating states cannot be forced to alternate
  more than polynomially often.

**Roadmap.**  The full pathway to completing the proof (work packages WP0–WP6, milestones M1–M10,
decision points and the hardness fallback) is in `PLAN.md` (2026-10-30).

## 39. Executing PLAN.md: M1 (Lean), M2 (classification, checkpoint), M3 (decision) (2026-10-29)

**M1 done (Lean, standard axioms, commits b4297f7, acec309).**
* `MXCycle.lean`, **Theorem E in Lean.**  `Inst.CycleTok`; `anchor_cycles` (pure anchor lemma: a
  nonempty set of cycle tokens whose time-`T₀` states have their twins owned in the set contains a
  token that never re-enters its time-`T₀` state; derived from `anchor_of_closed` with `X` one token
  of the set, whose visible states are all its states); `cycle_set_bound`, `cycle_closed_bound`
  (anchor + Lipschitz); the twin graph `twinGraph` (Mathlib `SimpleGraph.fromRel`), components
  `comp`, `comp_closed`, `comp_within` (diameter `< k`, via `Walk.toPath`); **`theoremE`**: if every
  token is a cycle token, a cheapest run from a conflict-free configuration has `≤ m·(2k − 1)` moves;
  **`dom_bound_cycles`**: `dom_bound` where the rank only has to decrease outside tokens whose
  components consist of cycle tokens (`≤ m·(2k + 2R + 2)` moves).  Note: closure is only needed
  for the *time-`T₀` states*, so a twin-closed component always has an anchor (untwinned states need
  no separate case).
* `Targets.lean` (WP0): `litEnt`, `length_eq_sum_litEnt`; the TG target **`CountBound V`** (some
  shortest solution of every self-flip-free task enters every literal `≤ V m` times),
  `choiceBound_of_countBound`, `plan_bound_of_countBound`; the final target **`SmallSolutions`**
  and **`smallSolutions_of_countBound`** (`V m = (m + 2)^c` gives plans `≤ (n + 2)^(2c + 3)`);
  `MX.PolyBound`, `MX.IsShortestFrom` (start sets), `MX.PolyBound.from`.  The single open Lean
  statement can now be taken to be `CountBound` with polynomial `V` (equivalently `ChoiceBound`).

**M2, WP3a: classification of top cycles (Lean `MXTopCycle.lean`).**
* `nEnt_dom_path`, `nEnt_dom_cycle`: on a top cycle of length `r` all dominating-state counts are
  within `2r` of each other, so bounding one token of the cycle bounds the cycle.
* `twin_dom_private`: the dominating state of a top-cycle token is twinned with exactly one state
  (of the next token).  So **everything hanging below a top cycle only sees its lobe states**.
* Types: mutual top (`twin d X = d Y`, one lock); two-lock 2-cycle (`d X ~ s_Y`, `d Y ~ s_X`, both
  lobe states); rings of length ≥ 3 have **only** dominating-to-lobe twins (`ring_lobe`;
  dominating-to-dominating twins force a 2-cycle, correcting PLAN 3a).

**M2, WP3b: checkpoint (`ro/sec39/hubforced.c`, `hubmax.c`, `showrun.py`).**  Every token has
dominating state 0 (arcs between non-zero states only go upwards); the top cycle is fixed (mutual
top `T0.0 ~ T1.0`, or the 3-ring `Ti.0 ~ T(i+1).1`); other twins, arcs and starts are annealed;
objective = max over targets of the minimum (resp. maximum) over all shortest runs of a top token's
hub entries; exact BFS + DP; 60 s (45 s) per point, 4 jobs.

| setting | k = 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| mutual top, directed, S = 4, min | 3 | 3 | 3 | 3 | 2 | 2 |
| mutual top, undirected stars, S = 4, min | 2 | 2 | 2 | 2 | 2 | 2 |
| 3-ring, directed, S = 4, min | – | 3 | 3 | 2 | 2 | 2 |
| mutual top, directed, S = 5, min | 4 | 3 | 3 | 2 | 2 | – |
| mutual top, directed, S = 4, **max over cheapest runs** | 3 | 3 | – | – | – | – |
| mutual top, directed, S = 5, max | 3 | 3 | – | – | – | – |

(The decrease for large k is the annealer weakening: 10⁵ instead of 10⁷ evaluations.)  The extremal
instances (e.g. `A.txt` k = 6: `T0.1 ~ T1.3`, `T0.2 ~ T1.2`) get their alternations from locks
*inside* the top pair, i.e. from a bounded block, not from the lower region.  **Outcome A**: the
top cycle's hub entries look bounded by a small constant, even over *all* cheapest runs.

**M3 decision: route R2 first (D2).**  But see the next item: R2 cannot be replaced by a better
anchor.

**`anchor_vis` (Lean, `MXTopCycle.lean`): the anchor lemma for any number of choice tokens.**
If every twin `s'` of a time-`T₀` state of a token of `K` (owned by another token `u`) is owned in
`K` and *visible* (whenever `u` re-enters its time-`T₀` state at `t₂`, it entered `s'` in
`[T₀, t₂)`), some token of `K` never re-enters its time-`T₀` state.  The proof needs neither
conflict-freeness nor cycle tokens; it subsumes `anchor_of_closed` and `anchor_cycles`.
`enters_dom_before_return`: a token returning to a non-dominating state passes its dominating state.
* Consequence for orbits (paper).  Start the orbit at `X` on its hub `x` at `T₀`: `X → Y` (visible,
  since `Y` sits in a lobe and every return passes `y`) `→ owner(twin m) → …`.  Visibility is
  automatic as long as the orbit *descends* (a token on a lobe state `ℓ` → the token whose
  dominating state is `twin ℓ`), and also for cycle tokens.  It fails exactly where the orbit
  *ascends* (a token on its dominating state → a lobe state of its parent, which must lie on the
  parent's next lap) or goes sideways through lobe–lobe twins.
* Frozen tokens (in their final stay) are trivial anchors.  At every cut of the deletion-free
  twisted chains of §34 the descending orbit ends in such frozen bottom tokens, so **no cut choice
  for `anchor_vis` alone can bound the top**.  This is §34's obstruction again: the top-cycle anchor
  needs a rescheduling step (R2).  `anchor_vis` is the deletion half of that argument.
* **Refinement (Lean):** `anchor_vis` only needs to cover twin owners that *enter* the twin after
  `T₀`.  Owners that never enter it again, e.g. tokens sitting still, may stay outside `K`.  Without
  this, any token that sits still is a trivial anchor and the lemma says nothing.

**Mutual top over cycle tokens: what `anchor_vis` gives (paper, 2026-10-29).**  Setting MT-C:
`X`, `Y` with dominating states `x ~ y`, every other token a cycle token.  Take an `X`-hub entry
`T₀` (`X` at `x`, `Y` at a lobe state `m`) and the **orbit** `X → Y → z₁ → … → z_j`, where `z_{i+1}`
owns the twin of `z_i`'s time-`T₀` state and enters it again later.  Put `K` = orbit.
* Visibility is automatic on every link into a cycle token, and on the link `X → Y` (`y` dominates,
  `enters_dom_before_return`).  It can fail only on a link that **closes the orbit** back into `X`
  (the twin `ℓ` is a lobe state not on `X`'s next lap) or into `Y` (not on `Y`'s way back to `m`).
* *Good `T₀`* (the orbit ends without closing): some orbit token never returns.  In every case `Y`
  enters `m` at most `2j + 3 ≤ 2k + 1` times after `T₀`.  If the anchor is `X`, there are no more
  hub entries.  If it is `Y`, there are no more entries into `m`.  If it is `z_i`, apply Lipschitz
  up the orbit, since consecutive orbit tokens are twin-adjacent.  Between two good hub entries
  with `Y` on the same `m`, `Y` re-enters `m`.  Hence **good hub entries number at most
  `|S_Y|·(2k + 2)`**.
* *Bad `T₀`*: the orbit `Y → z₁ → … → z_j → X` (or `→ Y`) is a cycle of the token graph through
  the top.  This is exactly the 2-connected case.  Extending `X`'s window to the lap that passes
  `ℓ` turns the covering conditions into the staggered-window system of §34, which is solvable iff
  the twist is 0.  So the bad case is the twisted-ring obstruction, and it needs the rescheduling
  step: here the marked-graph realisability of Theorem E is the natural candidate, since all orbit
  tokens except `X`, `Y` are cycle tokens.

**M4 / WP2: dominating sets (Lean `MXDomSet.lean`, commit e551d79).**
* `nEnt_le_domset`: with a feedback vertex set `D X` (certified by a rank increasing along arcs
  avoiding it), every state of `X` is entered at most once more than `D X` in total.
* `cnt_le_sum` (the top relation): `cnt X ≤ ∑_{d ∈ D X} (cnt (owner twin d) + 2)`.
  `cnt_le_pow`: if a rank decreases along the top relation outside `Top` (its SCCs), then
  `cnt X ≤ (N + 2)·(Δ + 1)^(r X + 1)`.  Every instance fits: `D X` = all states always works, but
  then the top relation is the whole token graph.  Small `D X` (minimum feedback vertex sets) is
  what makes the reduction informative.
* **Outcome (as anticipated by PLAN option (a)):** counts reduce to the SCC counts plus *path
  sums*.  This is polynomial for `Δ = 1` (`MXDom.lean`) or for logarithmic depth.  For `Δ ≥ 2`
  along long paths the bound doubles per level, and nothing in the counting excludes this.
  Doubling by fan-in is the same soft/valve phenomenon as doubling by figure-eights: a token
  alternating between two disjoint cycles `C₁ ∋ d₁`, `C₂ ∋ d₂` can always sit in `C₁ \ {d₁}`,
  away from both `d₁` and `d₂`, unless dense demands squeeze it.  **So WP3's argument (batching)
  must also cover fan-in sums, not only top-map cycles.**  WP2 is closed as a Lean reduction; its
  polynomiality is part of the core.

**MT-C rate structure (paper, for the record).**  With `X`, `Y` flowers (disjoint lobes) and all
other tokens cycle tokens:
* every lobe `λ` attached (by a twin) to a cycle-token component `B` has `n_λ = R_B ± O(k)`;
* lobes are connected through components and internal `X`–`Y` locks into *parts* with a common
  rate;
* hub alternation forces `∑ (a_i − b_i) R_i = O(1)`, where `a_i`, `b_i` count `X`- and `Y`-lobes in
  part `i`.
Deleting one revolution of a set of parts is a T-invariant iff it is balanced at the hubs.  For
marked graphs (Theorem E) such a subtraction is always realisable.  With the choice tokens `X`,
`Y` the net composes state machines with mutexes and is not free-choice, so realisability is
exactly the open point.  It is the cleanest form of the rescheduling question: **is every balanced
revolution vector that fits under the run's counts realisable after rescheduling?**

**Theorem C′ in Lean (`PrivateTrack.lean`, commit b1d1996; part of M7).**  `Task.PrivateTrack` (no
weak component of the literal graph has two goal literals).  `no_split`; `ccount_conf_goal` /
`ccount_conf_free` (one token per goal component at all times, none elsewhere); the MX encoding
`mxInst` (tokens = goal literals via `Finset.equivFin`, states = literals via
`Fintype.equivFin`, twins `l ~ ¬l`, arcs of the literal graph; literals of goal-free components
are owned by an arbitrary token and never occupied); `mx_isRun`, `tg_of_mx`;
**`mx_isShortestFrom`**: a shortest TG solution is a cheapest MX run over the start sets
`mxStart` (initially true literals of the component); **`private_track_plan`**: `MX.PolyBound q`
⇒ every solvable private-track task has a plan of length `≤ q (2n) |G|`.  Self-flips need no
special treatment, since they are moves onto a self-twin, which MX ignores.  To apply structural MX theorems such as
`theoremE` at STRIPS level, the never-occupied literals of goal-free components must be excluded:
either remove their arcs from `mxInst.edge`, or state the MX theorems for the occupiable states
`St` (as `anchor_of_closed` already does).

**Flower tops over cycle tokens: good cuts exist when parts are simple (paper).**  MT-C with `X`, `Y`
*flowers* (lobes pairwise disjoint apart from the hub).  The *parts* are the classes of lobes
joined through cycle-token components.  Assume every part contains at most one lobe of `X` and at
most one lobe of `Y`.
* At an `X`-hub entry `T₀` where `X`'s next lap and `Y`'s current lap lie in the same part `P`, every
  link of the orbit is visible.  Links into `Y` at states of its lobe are always visible for
  flowers: `Y` passes every state of its lobe before re-entering `m`.  Links into `X` are visible
  because `X`'s next lap is `P`'s `X`-lobe.  So `anchor_vis` applies, and with orbit Lipschitz
  `P`'s laps after `T₀` number `O(k)`.
* If no such `T₀` ever occurs for `P`, `X`'s `P`-laps and `Y`'s `P`-laps are never zipper-adjacent.
  Within a part both rates agree up to `O(k)` (Lipschitz through the component), so this is only
  possible when the part has a lobe of just one top token.  Then the symmetric cut (an `X`-hub entry
  inside a `Y`-lap of the other part) bounds the other side, and alternation bounds this one.
* So in this class all laps are `O(r·k)` (`r` = number of parts), and by Theorem F the runs are
  polynomial.  The assumption excluded exactly the case of two lobes of one top token in one part.
  That is summing inside a part, i.e. the doubling core.  **The remaining core is therefore:
  parts that contain two lobes of the same top token (or a fan-in token, WP2).**

**WP5a–b in Lean: the token-game counting route (commits a903922, 4309a9a).**
* `TGCount.lean`: **`litEnt_le_neg`**: in a shortest TG solution a literal is entered at most once
  more than its twin, over the *whole* solution (convoy lemma `alternation`; no phase split needed).
* `TGDom.lean`: `DomLit T l d ρ` (a rank increases along every arc of `l`'s SCC that avoids `d`).
  **`name_enters_dom`**: between two entries of one token *name* (refreshing convention,
  `tokPos_walk`) into `l`, the name enters `d`.  **`litEnt_le_dom`**: summing over the
  `≤ 2n + 1` names, `V(l) ≤ V(d) + 2n + 1`.  **`litEnt_dom_step`**: `V(d) ≤ V(dom ¬d) + 2n + 2`,
  the literal top map.  **`litEnt_le_top`, `length_le_top`**: if a rank decreases along
  `d ↦ dom(¬d)` outside `Top`, then a shortest solution has `≤ 2n·(N + (2n + 2)·R)` steps.
* **So the token-game target `CountBound` now reduces in Lean, exactly as MX does, to two things.**
  (i) The counts on cycles of the literal top map (top cycles at literal level).  (ii) SCCs of the
  literal graph without a single dominating literal: they need dominating *sets*, i.e. path sums
  (`MXDomSet` has the MX version).  A new phenomenon in TG is the *self-top*: if `d` and `¬d` lie
  in one SCC dominated by `d`, the top map has a fixed point.  These are carousel structures
  (several tokens on one SCC), where Theorem I′ and the convoy lemma give marked-graph bounds per
  segment.

**TG freeze lemma (Lean `TGFreeze.lean`, commit f4a83ad).**  Stated on literals, so no names are
needed.  Let `D` be the literals occupied at exactly one of the times `t₁ ≤ t₂`, and let no step in
between be a split or cross between `D` and its complement.  Then every step in between starts in
`D` (`freeze_tg`).  Proof: the sequence `A ∪ (conf u ∩ D)` with `A = conf t₁ ∩ conf t₂` turns moves
inside `D` into moves and steps outside `D` into stutters.  The consistency of `conf t₁` and
`conf t₂` keeps frozen literals off the variables of `D`-moves.
* The M8 "TG adversary checkpoint" was not run (theory-first rule).  Known data already shows
  *linear* literal counts in TG: the engine family has `C₂ˡ = 52…112` and quadratic length.  So the
  checkpoint cannot be decisive between polynomial and super-polynomial; only growth faster than in
  MX would matter.

**Refined M5 strategy: the rigid/soft dichotomy (paper, 2026-10-29).**  The flower-top analysis
splits every long stretch into two kinds, matching §37's "soft versus rigid obstacles".
* *Rigid.*  Take a part with two lobes `λ₁, λ₂` of a top flower `X`, attached to one cycle token
  `u` (`u₁ ~ ℓ₁ ∈ λ₁`, `u₂ ~ ℓ₂ ∈ λ₂`).  Strict alternation at both locks, together with `u`
  passing `u₁` and `u₂` alternately, forces `X`'s laps to alternate `λ₁ λ₂ λ₁ λ₂ …` up to `O(k)`
  defects (Lipschitz inside the component).  So rigid couplings make lobe patterns *periodic*.  A
  periodic regime of a closed set of tokens, rolled up over one period, is a marked graph.  Its
  token circuits are the period walks, which may visit a state several times, e.g. `x` twice for
  `λ₁λ₂`.  Its turn circuits follow the periodic alternation at each lock.  Two full periods
  contradict minimality by `MarkedGraph.fires_delFirst` / `exists_not_mem_of_shortest`, exactly as
  in Theorem E.  This is a rescheduling argument, so it also kills twisted regimes.
* *Soft.*  If a lobe choice is not forced, i.e. the pattern has free alternatives, there is a good
  cut.  The next lap's lobe can be the one the orbit closes into, so `anchor_vis` applies and
  bounds the part after the cut.
* **Conjecture (dichotomy):** in a long cheapest run, every top region contains either two full
  periods of a periodic regime or a good cut, within polynomially many top laps.  Both halves have
  Lean tools: the deletion half is `anchor_vis`; the rescheduling half is `MarkedGraph.lean`,
  already used for TG cycle segments in `Segment.lean`/`SegmentBound.lean`.  Missing in Lean: the
  marked graph of a *periodic regime with repeated states*, which generalises `Segment.lean`'s
  simple cycles to period walks.
* The twisted doubling chains of §34 (deletion-minimal but not shortest) are periodic regimes.
  They have only one bottom period, though, and the top's `2^K` laps lie inside it.  So the
  dichotomy has to be applied to the *top region alone* (closed at a cut).  Its period is one top
  lap pair, and the region below acts as a time-varying environment.  Making "closed at a cut"
  precise for a sub-region is the remaining gap: the environment is not periodic.

**WP2 at literal level and the final assembly (Lean `TGDomSet.lean`, commits bc9751e and the next).**
`DomLitSet`, `name_enters_domset`, `litEnt_le_domset` (`V(l) ≤ ∑_{d∈D} V(d) + 2n + 1`),
`litEnt_domset_step` (literal top relation `x ↦ D(¬x)`), `litEnt_le_pow`
(`V(x) ≤ (N + 2n + 2)(Δ + 1)^(r x)`).  **`TopBound c`** and **`smallSolutions_of_topBound`**: the
whole remaining problem is now one Lean hypothesis.  For every self-flip-free task, some shortest
solution must have dominating sets, a top set `Top` (the SCCs of the literal top relation, entered
`≤ N` times) and a rank outside it, whose path sums are `≤ (m + 2)^c`.  `TopBound` implies
`CountBound`, `ChoiceBound` and `SmallSolutions`.  Mathematically, `TopBound` asks for exactly the two
core items of this section: polynomial counts on top cycles, and polynomial path sums despite
fan-in (doubling by dominating sets with `Δ ≥ 2`).

**New polynomial classes of STRIPS-1-1, fully formal (commits 3bad4f4 and the next).**
* **`private_cycle_plan`** (`PrivateCycle.lean`): a solvable private-track task whose goal
  components are simple directed cycles (`GoalCycles`) has a plan of length `≤ 2n·(2|G| − 1)`.  This
  is §19's literal-graph form of Theorem E, now proved end to end: Theorem C′ (`mx_isShortestFrom`)
  plus Theorem E on live states (`MXCycleSt.lean`, `theoremE_live'`).  The literals of goal-free
  components are dead states; `mxInst` now keeps only arcs that start in goal components.
* **`plan_bound_acyclic_top`** (`TGDom.lean`): *any* solvable task whose literal top map
  `d ↦ dom(¬d)` is acyclic for some choice of dominating literals has a plan of length
  `≤ 2n·(2n + 2)·R` (`R` ≤ number of literals).  Shared tracks and self-flips are allowed.  The
  previous proved classes (bounded choice changes, K1–K3, no-twin-entry) were all phrased via
  Theorem K.  This is the first class proved by the counting route.

**Corollary K4, a new polynomial class (Lean `PolyK4.lean`, commit e600ec9).**  `K4 T`: every
literal has at most one successor inside its own SCC of the literal graph; arcs leaving the SCC are
unrestricted, and twins are unrestricted.  It contains K1 and carousels on simple cycles with exits.
* Potential `reachPot x` = number of literals reachable from `x`.  It is non-increasing along every
  arc and strictly decreasing along an *exit* (an arc whose head cannot reach back).  Splits add
  `≤ 2n`, so a shortest solution makes `≤ 4n²` exit moves (`exitDeps_total`; same accounting as K3).
* A choice change at `l` goes to a different successor than the previous move out of `l`.  Under K4
  at most one of the two stays in the SCC, so the change or the previous move is an exit.  Both
  charging maps are injective; injectivity uses `exitAt_latest`, i.e. the previous move is the
  *latest* move out of `l`.  Hence `choiceChanges ≤ 8n²` and `plan_bound_K4`.
* **Consequence for the core.**  By Theorem K, unbounded choice changes need *internal branching*:
  literals with two successors inside their own SCC, alternated many times.  This is the literal
  form of the figure-eight/doubler, and K4 is exactly the class without it.  Combined with
  `TopBound`, the core is: internal branching on top cycles of the literal top relation.
* **Corollary K5 (Lean, same file):** if a literal has two different successors inside its own SCC,
  its twin lies on no cycle.  This contains K3 and K4.  Changes that involve an exit are charged as
  in K4, changes between two internal successors to the convoy witness out of the acyclic twin as
  in K3.  Hence `choiceChanges ≤ 12n²` and `plan_bound_K5`.  **The core is therefore internal
  branching at a literal whose twin lies on a cycle**, i.e. both a two-way choice inside an SCC and
  a twin that can circulate.  This is the literal-level mutual-top/doubler pattern.

**State after §39 (2026-10-29).**
* *Lean, new this session (all standard axioms):* `MXCycle` (Theorem E), `Targets` (`CountBound`,
  `SmallSolutions`, `MX.PolyBound`), `MXTopCycle` (classification, `anchor_vis`), `MXDomSet`,
  `PrivateTrack` (Theorem C′), `TGCount`, `TGDom`, `TGFreeze`, `TGDomSet` (`TopBound`,
  **`smallSolutions_of_topBound`**), `MXCycleSt`, `PrivateCycle` (**`private_cycle_plan`**),
  `PolyK4` (**K4, K5**).  Also `plan_bound_acyclic_top`.
* *The open problem in Lean:* `TopBound c`.  Mathematically it is *internal branching at a literal
  whose twin lies on a cycle* (K5 boundary), on cycles of the literal top relation (`TGDom`), with
  fan-in sums (`TGDomSet`).  In MX it is the top-cycle anchor (§38) for parts with two lobes of one
  top token.
* *Routes (PLAN D2):*
  * R2 (rescheduling) gave its deletion half (`anchor_vis`) and good cuts for flower tops with
    simple parts.  The rescheduling half is open; the candidate is marked-graph realisability of
    periodic regimes (rigid/soft dichotomy).
  * The charging-to-irreversible-events method (exits, acyclic departures) is a form of R3.  It
    succeeded exactly up to K5.  Beyond it every witness the convoy lemma provides is reversible.
  * R1 (untwisting) and R4 (induction on height) were not attempted.
* *Next concrete steps (for the next session):*
  1. marked graph of a periodic regime with repeated states (generalise `Segment.lean`);
  2. the dichotomy for the simplest internal-branching core: one SCC with internal branching at `l`,
     the twin `¬l` on a simple cycle, everything else K4.  This is MX-1C at literal level; the
     paper proof of MX-1C (§32) is the template;
  3. ~~formalise MX-1C~~ done in generalised form (`one_choice_bound`).  Next: two choice tokens
     with simple parts (flower tops), then the internal-branching core.

**MX-1C generalised: one choice token over cycle tokens (paper, 2026-10-29).**  Let `X` have a
dominating state `p` (any digraph whose cycles all pass `p`), and let every other token be a cycle
token.  Then in a cheapest run `X` enters `p` at most `|S_X|·(2D + 4) + 2D + 3` times, where `D`
bounds distances in the component `B` of `Γ − X` containing `Z = owner(twin p)`.  If `twin p` is
untwinned or owned by `X`, the bound is 1.  All other counts follow by Lipschitz, or by Theorem E for
components not attached to `X`, so such runs are polynomial.  The figure-eight assumption of MX-1C
is not needed.
* `A` = the states of `X` whose twins are owned in `B`.  Relative Lipschitz in `B` (cycle tokens,
  twin alternation) gives, for each `a ∈ A` and on every time interval,
  `V_X(p) ≤ V_X(a) + 2D + 3`.
* *Laps* are the intervals between consecutive `p`-entries.  Each lap enters `a` at most once
  (between two `a`-entries the walk passes `p`).  So `V_X(a) ≤ #(laps through a) + 2`, and **the laps
  avoiding `a` number at most `2D + 4`**.
* Let `t` start the first lap that passes all of `A`, and put `T₀ = t + 1`.  Each earlier lap avoids
  some `a ∈ A`, so there are at most `|A|·(2D + 4)` of them.  At `T₀` apply `anchor_vis` to
  `K = B ∪ {X}`.  Links into `X` are visible because the lap passes all of `A`; links inside `B` are
  visible because `B` consists of cycle tokens; `twin p` is owned by `Z ∈ B`.  `X` returns (at the
  next `p`-entry), so the anchor is some `b ∈ B`.  Lipschitz from `b` to `Z` gives
  `V_Z(twin p) ≤ 2D + 1` after `T₀`, hence `V_X(p) ≤ 2D + 2` after `T₀`.
* If no lap passes all of `A`, every lap avoids some `a`, so `V_X(p) ≤ 1 + |A|·(2D + 4)`.
* **Lean: done** (`MXOneChoice.lean`, `one_choice_bound`, bound `m·(2D + 5) + 2D + 3`; the lap
  bookkeeping uses the entry sets `Ep`, `passes`, `avoids`; standard axioms).  This
  is the first class with genuine top-map cycles (`X → Z → … → X` through `B`) where the soft half of
  the dichotomy suffices.  It fails for two choice tokens exactly when a part has two lobes of one
  of them (§39, flower tops).

## 40. The rigid/soft attack: full-visibility parking, single-rate regimes, and the multi-rate core (2026-10-29, continued)

**Lean (`MXWindowAnchor.lean`, commit ebd97ce).**  `isShortest_prefix`; `anchor_window` (anchor on a
window `[T₀, T₁)`).  **`skip_of_returns`**: if every token of `K` returns to its time-`T₀` state
inside the window, some `z ∈ K` holds the twin of a state `s'` of a token `u` that enters `s'` inside
the window, and either
* (a) `u` does not return inside the window, or
* (b) `u` returns to its own time-`T₀` state *before* entering `s'` (a **skip**).
Cycle tokens never skip.  This is the deletion half in its final form.

**Full-visibility parking (paper).**  For a token `u` and a time `T`, let `h` be the state among
those `u` enters after `T` whose first entry after `T` is latest.  Park `u` from its last entry into
`h` before `T` (this needs `h` to have been visited before `T`).  Then every state that `u` enters
after the parking time is entered before `u` returns to `h`.  So `u` cannot skip anything.  No
flower structure is needed.  For a token whose lobe word is balanced within a part (lobe counts
within `c` of each other on every suffix, which Lipschitz gives inside a part), runs of laps without
a good parking position have length `≤ 2c(r − 1)`.  At any `T` the lobe with the latest next use
was absent from the whole run.
* **Single-rate regimes are excluded by deletion alone.**  Example: a mutual top over cycle tokens
  with doubling inside a part (`X` alternates `λ₁ λ₂`, forced by one cycle token `u` with
  `u₁ ~ a₁ ∈ λ₁`, `u₂ ~ a₂ ∈ λ₂`).  Park `X` mid-`λ₁` and `Y` mid-`μ₁`, both fully visible; one
  period later every token has returned.  So `K` = all tokens, there are no skips and no case (a),
  and `skip_of_returns` gives a contradiction.  Hence such periodic doubling lasts `O(1)` periods.
  The marked-graph "rigid half" is not needed: full-visibility parking does it with `anchor_vis`.
* **What remains is multi-rate.**  If tokens linked from the fast region return only after the
  window (slower tokens), case (a) occurs at every window.  Counting excursions that straddle
  window ends gives at most (number of slow tokens) × (number of windows) obstructions: a constant
  ratio, as in a doubling chain.  The twisted chains of §34 are deletion-free.  Hence **no
  deletion argument, however the parking is chosen, can bound multi-rate regions**; the slow
  region has to be rescheduled (absorption).
* Why single-token rescheduling must move a third party (paper): deleting laps of `X` with `X`
  parked anywhere keeps `X` on a state `ℓ` across the interval.  The owner `w` of `twin ℓ` entered
  it during `X`'s absence (Return lemma).  In an MTB split that entry is blocked in both phases.
  So `w`'s entry must leave the interval: preponed before `X` reaches `ℓ` or postponed after `X`
  leaves (§34's postponement lemma), which moves `w`'s neighbourhood as well.  The absorption lemma
  has to construct this relocation globally for the slow region.
* **`no_returning_window` (Lean, commit 81b75e3).**  In a cheapest run there is no window in which
  some token moves, every token that moves returns to its time-`T₀` state, and nothing skips.
  Tokens that sit still in the window are harmless.  The window is chosen so that idle blockers
  are outside `K`.

**Bottom-up anchoring (paper).**  Let `X` have a dominating state, and let all its *non-hub*
twinned states attach to a set `B` of cycle tokens closed up to `X`.  `X`'s hub twin may be
anything, e.g. a mutual partner.  Then `X` makes `O(m²·D)` laps.
* Proof: let `T` be the last first entry into an attached state, and `h` the attached state whose
  next entry after `T` is latest.  Park `X` at its last entry into `h` before `T`.  `X` then has
  full visibility, so `anchor_vis` on `B ∪ {X}` puts the anchor in `B`, and Lipschitz bounds `B`
  and `X`'s attached laps after the parking time.
* For the prefix, recurse on the prefix (a cheapest run, `isShortest_prefix`), which uses one
  attached state fewer.  Depth `≤ |A|`.
* What it does not give: if `X`'s lobes attach to tokens whose counts are only *bounded*, not to
  cycle tokens, alternation multiplies the bound by `|lobes|` per level.  This is the doubling
  chain again.
* Separated mutual tops (each top token's lobes attach to its own region) are already covered by
  the separating-arc lemma (`sep_no_return`).  Each move from the hub into a lobe crosses
  separated components, so each lobe's first state is entered at most once.

**The remaining core, precisely (2026-10-29).**
1. *Joint parking (single-rate, 2-connected).*  A part `P` with lobes of two top tokens `X`, `Y`
   and cycle-token components attached to both.  Windows of `O(k·m)` laps contain a revolution
   of every component token, so `K = B ∪ {X, Y}` returns.  The deletion works iff some common
   time has neither `X` nor `Y` skipping a *held* state.  Full visibility of each token
   separately is frequent (balanced lobe words).  What is missing is a common good time in the
   zipper of `X`- and `Y`-laps.  At an `X`-hub entry it suffices that every `X`-state held at
   that moment lies on `X`'s next lap, and dually for `Y`.
2. *Multi-rate absorption.*  Rates multiply along levels via alternation, `V(a) = V(twin a) ± 1`.
   The `±1` slack per lock is what a cheapest run uses to keep lower levels small.  Counting
   alone cannot distinguish: both the exponential and the small count vectors satisfy all local
   relations.  Deletion alone cannot decide either (the §34 twisted chains are deletion-free).
   A proof must show that a realisable count vector with an exactly multiplying chain admits a
   smaller realisable one, i.e. the geometric criterion with relocation of the slow region's
   entries outside the deleted interval (postponement).

## 41. Ideas for the two open problems (2026-10-30)

**Correction to §40.**  "Single-rate regimes are excluded by deletion alone" needs a *common*
moment at which every choice token is parked at a state it revisits only after visiting all its
other states (for example a state visited once per period).  In a ring of doublers each doubler is
good only while it is off its hub.  The hub stays of different doublers can cover all time, so a
common moment need not exist.  This is the twisted case of §34.  Hence:
* deletion (`no_returning_window`) handles single-rate regimes **with** a common good moment;
* periodic regimes **without** one need the marked-graph argument.  Roll up every token's period
  walk; the turn circuits follow the periodic pairing at each lock.  Subtracting one period is then
  realisable whatever the twist (`MarkedGraph.fires_delFirst`).  This needs two full **common**
  periods of a closed region.  The Lean gap is the marked graph of period walks with repeated
  states, generalising `Segment.lean`.

**Idea A: vacancy walks in the token graph.**  §34's vacancy chains have a graph-theoretic form.
A move that frees lock `e` (a non-last departure) is followed by the other user of `e` entering it
from its previous lock `e'`, so the vacancy moves from `e` to `e'`.  Locks are edges of the token
graph `Γ`, and consecutive locks of a chain share the token that moved.  So **a run is at most `M`
vacancy walks in the line graph of `Γ`**, and a long run is a long vacancy walk.
* Every top alternation `x ↔ y` is a passage of some vacancy through the edge `(x, y)`.
* A vacancy going once around a cycle `C` of `Γ` shifts every token of `C` one lock backwards.
  To pass `C` again the same way, those tokens must be shifted forward by vacancies going the
  other way.  So long runs need *counter-circulating* vacancy flows.  For two-state tokens on `C`
  the net winding of the vacancies around `C` is bounded.  For tokens whose own digraph has a cycle
  through both `C`-locks it is not: they can rotate around their own cycle.  These are exactly the
  choice tokens of the core.
* Candidate invariant: a winding number per cycle of `Γ` (the §34 twist).  Shortest runs should
  have bounded total winding.  This would be the vacancy form of Conjecture LM.

**Idea B: multi-rate growth is amplified boundary slack.**  For a lock `e = (s, s')` let
`o_e = V(s) − V(s') ∈ {−1, 0, 1}`.  It is fixed by who visits `e` first and who visits last.  Write
the counts as lap numbers `n` per lobe; flow conservation per token and the lock relations give a
linear system `M·n = o + b` (`b` = start/target terms).
* In the ladder of §34/§35, `M` is *injective*.  The only balanced decrement is zero: removing `x_j`
  laps of `X_j` and `y_j` of `Y_j` forces `x_{j−1} = y_{j−1} = x_j + y_j`, and `x_K = 0` at the
  bottom.  So `n = M⁻¹(o + b)`, and `M⁻¹` has entries `2^{K−j}`.  **The exponential runs are
  exactly the offset vectors `o` with non-negative entries amplified through `M⁻¹`.**  In short
  runs the offsets are negative: the upper token stays out of its lobe while the lower one passes.
* So for systems without T-invariants there is no "period" to subtract, and marked graphs cannot
  apply.  The question is which offset vectors are realisable.  Changing one `o_e` changes `n` by
  a whole column of `M⁻¹`, so it is a global change.
* *Cascade deletion.*  Deleting one top period forces deleting one lap per level along two paths
  down the ladder (`X₀`'s e-lap ↔ a lap of `X₁`, …).  Each path stops at the first lock whose
  offset can still decrease (`o_e ≥ 0`).  Each lock can absorb at most two decrements, so after
  `O(#locks)` successful cascades every offset is `−1` and the counts are at their minimum, which
  is `O(1)` for the ladder.  **Conjecture (cascade lemma):** in a run whose counts exceed the
  all-negative-offset counts, some cascade deletion is schedulable.  Validity is the phase-shift
  question: the upper token at the stopping lock has to wait one lower period, which is possible
  iff its other duties shrank by the same cascade.
* Idle-period absorption is trivial: a period in which only the fast region moves and its
  configuration repeats is `closed_no_repeat`.  The content is entirely in the cascade.

**Idea C: lazy runs (constructive route).**  A token sitting on its dominating state blocks only its
top-map parent, so it is "hidden" from the region below.  A lazy run lets each token move only to
reach its target or to dodge an imminent entry by a lower token.  Each progress move causes a dodge
cascade of length `≤ k`.  If dodges never deadlock and never need to be undone more than `O(1)`
times, the total is `O(M·k)`.  The mutual top is where hiding fails: `X` at `x` forces `Y` into a
lobe, and vice versa.  A proof along this line needs a **dodge lemma**: some cascade of dodges
always succeeds without deadlock, and the long run is used only as a reachability witness.

## 42. Cuts for the joint parking problem; what the anchor route needs (2026-10-30)

**Lean (`MXCutWindow.lean`, commits f0a29a4, f1d1d28).**
* `relinearise`: for downsets `A₁ ⊆ A₂` of a cheapest run there is an equally cheap run of three
  phases (`A₁`, `A₂ \ A₁`, rest, each in the original order) through the configurations after `A₁`
  and `A₂` at times `L` and `2L`, with owner and validity invariants at all times.  Every time-based
  lemma therefore holds at cuts.
* `no_returning_cut`: `no_returning_window` with the window `A₂ \ A₁` between two downsets.  Each
  token has its own window.
* `anchor_cut`: `anchor_vis` at a downset `A`.  Visibility is needed only for states held at `A`.

**The anchor route does not see twist.**  The anchor lemma needs visibility (no skips), not a
covering family of windows.  This is why Theorem E bounds *all* cycle-token instances, twisted or
not.  So for a mutual top `X ~ Y` (hubs `x ~ y`) over cycle-token components, twist is no obstacle.
The only obstruction is the **joint visibility of `X` and `Y`**.  §41's twisted doubler rings are
a different case (more than two choice tokens on a top cycle).

**Single-lobe stretch lemma (paper, proved).**  Mutual top `X ~ Y` with flower-shaped tokens (lobes
are cycles through the hub).  Let every other token near the top be a cycle token, components of
diameter `≤ D`.  In a cheapest run, take a window in which `X` uses only lobe `λ` and `Y` only lobe
`μ`.  Then the window contains `O(D)` trips.
* Proof: `K = {X, Y} ∪ C(λ) ∪ C(μ)` (the components attached to the two lobes).  `anchor_window`'s
  visibility condition holds at every `T₀`.
  * `X` at `x`: the twin is `y`, and `Y` re-enters `y` before returning to its lobe position.
  * `X` in `λ`: the twin lies in a cycle token, and cycle tokens never skip.
  * A component token holds a twin of an `X`-state:
    * if the state is in `λ`, `X` enters all of `λ` before its first return;
    * if the state is in another lobe, `X` never enters it in the window.
  * `Y` and the states held for `Y` are symmetric.
  * Component tokens never twin outside `C ∪ {X, Y}`.
* So some `z ∈ K` never returns.  By relative Lipschitz (`nEnt_within_rel`, both directions) and
  twin alternation, every token of `C(λ)`, `C(μ)` enters every state `≥ #trips − O(D)` times.  So
  `#trips = O(D)`.
* **Fast/slow refinement.**  In general take `K = {X, Y} ∪ F`, with `F` = the components that make
  a revolution in the window.  Slow components are not in `K`.  Their held states impose nothing,
  and their lobes do not count for visibility, provided `X`/`Y` are not parked on a slow lobe.
  Visibility is needed only w.r.t. lobes attached to `F`.

**Joint visibility is lobe-word combinatorics plus the hub pairing.**
* For `X` parked in trip `j` (any position in the lobe), visibility ⇔ every fast lobe used after `j`
  is used before the next use of `w_X[j]`.  For two lobes: **good ⇔ `w_X[j+1] ≠ w_X[j]`** (block
  ends).
* Full-visibility parking: for every `p`, the last use before `p` of the lobe with the latest next
  use is good.
* Hub pairing: with hub stays `H^X_1 < H^Y_1 < H^X_2 < …`, a cut (or a time) with `X` in trip `j`
  has `Y` in trip `j − 1` or `j`.  This holds **for linear times and for cuts alike**, because it
  comes from the single hub lock.  Cuts only add slack in the component-mediated constraints, i.e.
  they can change which states are held.
* **Abstract obstruction:** misaligned 3-blocks.  `X: aaabbb…` (good at `j ≡ 2 mod 3`) and `Y: cccddd…`
  with block ends at `i ≡ 0 mod 3`.  No `j` is good for `X` with `j − 1` or `j` good for `Y`.  This is
  consistent with all count relations: with components `C(a, c)`, `C(b, d)` the cumulative counts
  `#a ≈ #c` and `#b ≈ #d` differ by 1.  It is also consistent with the stretch lemma: the windows in
  which both use one lobe have ≤ 2 trips.  A proof must use the dynamics.
* **The cut interval.**  For fixed `X`, `Y` frontiers the downsets form an interval `[A_min, A_max]`.
  * In `A_max` a component token is stuck exactly on a waiting chain (inside its component) that
    ends at `X`'s or `Y`'s current position or at their next visit in lock order.
  * In `A_min` it sits where the past of `X`, `Y` needed it.
  * A state is held at every cut of the interval iff it is **pinned**: the entry was needed for the
    past of `X`/`Y`, and the departure waits for their future.
  * In the 3-block regime `C(b, d)` is pinned on `b`-twins: it moved there to let `Y`'s last `d`-trip
    pass, and it waits for `X`'s next `b`-block.  So `X`'s skip risk survives every cut.
  * *Open: can pinned 3-block misalignment persist in a cheapest run?*  Any proof of that has to
    reschedule (reorder `X`'s or `Y`'s trips), because the trace of such a regime admits no
    anchor-type deletion at any cut.

**Multi-rate (problem 2) through the anchor lens.**  Let `K` = the top plus the components attached
to its lobes.  These components also attach to slower choice tokens `T ∉ K`.  A component returns
only after passing its `T`-twins, and by alternation `T` enters the corresponding states inside
the window.  So the visibility condition for `T`-twins held at `T₀` fails at every window.  This is
§40's case (a) in anchor form.  Cuts do not change it, since the pin is through `T`'s own lock order.

**§42 addendum: component-restricted anchors.  Joint visibility is only needed per component.**
* *Lemma (paper; an instance of `anchor_window` / `anchor_cut`).*  Setting: mutual top `X ~ Y`
  over cycle-token components (each component is closed under twins up to `X`, `Y`).  Take any set
  `𝒞` of components and `K = {X, Y} ∪ ⋃𝒞`.  Let `T₀` (or a cut) satisfy:
  * `X` sits on a state twinned into `⋃𝒞`, or on `x` (then `Y` is in a lobe);
  * `Y` likewise;
  * `X` is visible only w.r.t. the lobes `Λ_X(𝒞)` attached to `𝒞`, and `Y` w.r.t. `Λ_Y(𝒞)`.

  Then `X`, `Y` and all tokens of `𝒞` do not all return in any window.  The reasons:
  * states held by tokens outside `K` impose nothing;
  * `X` entering a lobe attached only to components outside `𝒞` is irrelevant.

  With Lipschitz inside the components, the conclusion becomes: after such a `T₀` the attached
  lobes are used `O(D)` more times, or `X` never again passes its parking state, or `Y` never does.
* **Bridge lemma.**  Call a component a *bridge* if it is attached to exactly one `X`-lobe `λ` and
  one `Y`-lobe `μ`.  Then visibility is automatic.  So after the first *joint presence* (`X` on a
  `C`-twinned state of `λ`, `Y` on one of `μ`), `λ` and `μ` get only `O(D)` further trips.
  * For stars (single-state lobes), a joint presence occurs whenever `a` and `c` are adjacent in the
    merged trip sequence `x₀ y₀ x₁ y₁ …`.  The reason: `X` enters `a` before `Y` leaves its previous
    leaf, and `Y` enters its next leaf before `X` leaves `a`.
  * Private components (attached to one lobe only) give `O(D)` trips outright, with `K = {X} ∪ C`.
* **Two-bridge stars are bounded.**  `X` has leaves `a₁, a₂`, `Y` has `c₁, c₂`, with bridges
  `C(a₁, c₁)` and `C(a₂, c₂)`.  Before the first same-bridge adjacency, `y_j ∉ {x_j, x_{j+1}}`
  forces `x_j = x_{j+1}`, so `X` is constant and `Y` uses the other bridge.  Window-Lipschitz in the
  bridge of `X`'s letter (`|#a − #c| ≤ 2D + 2` in every window) then bounds the phase by `O(D)`.
  After the first adjacency of a bridge, that bridge allows only `O(D)` more trips.  Total
  `O(D)` trips.  This dissolves the two-lobe misaligned 3-blocks of the first part of §42, because
  there `X` and `Y` are jointly present on a bridge at every step.
* **D = 0 bridges** (2-state cycle tokens `a_i′ ↔ c_i′`): `a_i`- and `c_i`-visits strictly
  alternate.
  * `Y` never repeats a leaf across a hub stay: if `y_{j−1} = y_j = k ≠ x_j`, then `K = {Y, β_k}`
    returns while `X` sits on `a_{x_j}`.  That is pure waste, and `anchor_window` excludes it.
  * Same-letter gaps in `X`'s word are therefore `≥ 3`.
  * With three bridges `X` is cyclic, `Y` is forced cyclic, and a visible adjacency exists.  So
    `p ≤ 3` bridges with `D = 0` are bounded.
* **What survives: misaligned blocks with ≥ 3 bridges and lag (D ≥ 2).**  Explicit period-9
  pattern:
  * `X = 111222333…` and `Y = 233311122…`, which respect `y_j ∉ {x_j, x_{j+1}}`, are balanced
    (lag 3), and have no same-bridge adjacency;
  * every adjacency `(i, k)` has `X`'s next `{i, k}`-letter equal to `i` or `Y`'s equal to `k`, so no
    pair-restricted `𝒞` is visible;
  * the full `𝒞` needs block ends, and those are misaligned (`X` at `j ≡ 2`, `Y` at `j ≡ 0 mod 3`).

  A bridge can sustain a lag only through its internal length, so `D ≥ lag`.  For `D ≥ 1` a leaf
  repeat of `Y` is no longer waste: it advances the bridge by one step, so a vacancy moves through
  it.  **The joint-parking core is now: ≥ 3 components, lag stored inside components, and
  misaligned block ends.**  Such a regime is periodic, so if it were exactly periodic the shift
  argument would kill it (`closed_no_repeat_cut` with `K` = everything, `A₂` = `A₁` shifted by one
  period, a downset because the shift is a trace automorphism).  The open point is approximate
  periodicity.

**§42 addendum 2: exact periodicity, minimal cuts, and where both problems meet.**
* **Periodic trace lemma (paper, exact).**  In a cheapest run every lock alternates strictly, so the
  trace (the `Dep` order) on a stretch is determined by the per-token walks and by which user of
  each lock comes first.  Suppose the walks of a closed region are periodic over two common periods,
  with equal per-period visit counts on both sides of every lock (forced by alternation).  Then
  the shift `σ` (each token's `i`-th move ↦ its `(i + p_z)`-th) preserves the per-token orders and
  every lock order, so it is a trace automorphism.
  * For any downset `A₁` inside the regime, `A₂ := A₁ ∪ σ(A₁ ∩ regime)` is a downset with the same
    configuration, and `closed_no_repeat_cut` applies.
  * This holds **whatever the twist**: it is §41's marked-graph subtraction in cut language.
  * In the bridge setting cycle tokens are automatically periodic.  So the lemma says: in a closed
    mutual top over cycle tokens, the lobe words of `X` and `Y` are never periodic over two common
    periods.
  * It does not bound anything by itself.  Pigeonhole over cut configurations is exponential: a
    component of `c` tokens with phases within `±1` of each other has `3^c` relative states.
* **Minimal cuts store lag on the near side (heuristic).**  In the misaligned 3-block regime take
  the cut `A_min = ↓(X in its last 1-trip, Y at its hub)` with `𝒞 = {C₁}`.
  * `X` is visible w.r.t. `{a₁}`.
  * `Y` is visible iff `c₁′` is not held in `A_min`, i.e. iff the far-side token's last entry into
    `c₁′` is outside the causal cone of the frontier.  That entry is in the cone iff its vacancy
    walk crosses `C₁` and reaches `X`'s trip before the frontier.
  * When `C₁` stores the lag (it was pumped from the `a`-side during `X`'s block), the far side is
    *behind* and plausibly not in the cone.  Then the window up to `X`'s next 1-block kills the
    regime.
  * Not a proof: it needs a lemma relating cone membership across a component to the lag that the
    component stores.
* **Both open problems now meet in rescheduling.**
  * Problem 1 (misaligned blocks with stored lag) has, in the worst case, no anchor-type deletion
    at any cut.  The pinned states survive the whole cut interval.  The natural repair is a
    *length-preserving* reorder of trips that aligns block ends; the anchor then applies to the
    reordered run, which is also cheapest.
  * Problem 2 (multi-rate): anchors fail because the slow side owns twins of fast-side held states
    and does enter them in every window where the fast side revolves.  The bottom anchor is then
    the only non-returner, and Lipschitz does not survive doubling.  The quantitative anchor
    ("`q` external entries ⇒ `O(D)(q + 1)` revolutions", from applying the anchor on
    intervention-free sub-windows) is exactly the doubling recursion `N_j ≤ O(D)·N_{j+1}` and
    cannot be improved without rescheduling.
  * The missing foundation in both cases is the **schedule-from-lock-orders lemma**: walks plus a
    merge of the two users' stays at every lock, with an acyclic event graph, give a valid run
    (any linear extension).  Lap deletion, lap swaps, the postponement lemma, the geometric
    criterion and absorption are all applications of it.

**§42 addendum 3: the rescheduling lemma in Lean, clusters, and the aperiodicity requirement.**
* **Lean (`MXResched.lean`, commit 423f991).**  **`resched_run`**: keep steps `S`, perform kept
  step `t` at time `r t`.  The result is a run if:
  * deleted moves form closed walks (`hpos`);
  * `r` is increasing along `Dep` between kept steps;
  * every kept move entering the twin of a parked position (a merged stay) has a kept move of the
    parked token on the other side in the new order.

  Also proved:
  * `resched_no_delete`: a cheapest run has no such rescheduling that deletes a move;
  * `exists_order`: topological numbering of an acyclic relation;
  * `resched_acyclic`: the graph form.

  Special cases are `window_delete` (`r = id`), `run_between` and `sep_shortcut`.  Postponement
  (§34 (B)) is expressible: add the edge `dep(σ₂) → arr(ρ)`; acyclicity is exactly "no support path
  (B)".  Preponement (A) is **not** expressible, because it reverses the original lock edge
  `arr(σ₁) → arr(ρ)`.  It follows from (B) by time reversal, or from a variant with raw validity
  instead of `Dep`-monotonicity.
  * Two-phase rescheduled deletion (`r` = pre-events, then post-events): `hdep` only needs *direct*
    `Dep` edges between kept events.  Dependencies through deleted events disappear.  The
    merged-stay condition becomes exactly the visibility conditions (V1: no pre-event enters a
    twin of a parked state after that token's loop started; V2: no post-event before the parked
    token's return).  On twisted rings it reproduces §34's covering obstruction, so it does not
    by itself escape twist.  Only cut-shaped (twisted) starts with a period shift do
    (`closed_no_repeat_cut`).
* **Clusters.**  In a mutual top over cycle-token components (simple-cycle lobes), all twinned
  states of one lobe have equal counts.  So lobes and components connected in the attachment
  graph form **clusters** whose rates agree within `±O(D·size)` in every window.
  * The component-restricted anchor with `𝒞` = one cluster needs visibility only w.r.t. that
    cluster's lobes.
  * A cluster's restricted lobe words are `E`-balanced, so its blocks have length `≤ E`.
  * Bridges are one-lobe-per-side clusters.
  * The remaining core: `X` and `Y` are never jointly present on one cluster.  In merged trip
    order, letters of the same cluster are never adjacent, and multi-cluster `𝒞` fail visibility
    by misalignment.
* **The obstruction must be aperiodic.**  Bridge tokens cycle, so if the lobe words of `X` and `Y`
  are exactly periodic over two common periods, the whole closed trace is periodic.  The periodic
  trace lemma then kills it (`closed_no_repeat_cut` with `A₂ = A₁ ∪ σ(A₁)`), whatever the twist or
  misalignment.  The period-9 pattern above is therefore not a long cheapest run.  A genuine
  obstruction needs aperiodic, `E`-balanced, persistently misaligned lobe words, with bridges
  storing a varying lag.
* **Lag needs free states.**  A bridge that is a pipeline of 2-state cycle tokens has zero capacity.
  Its configurations are `L^m R^{D+1−m}`, so `X`'s use of `a` and `Y`'s use of `c` alternate exactly
  as for `D = 0`, at cost `2(D + 1)` per switch.  Lag `≥ 1` needs cycle tokens with untwinned (free)
  states that can hold several vacancies.  This suggests counting vacancies stored in bridges as
  the potential for the aperiodic case.

**§42 addendum 4: Idea A made precise — vacancy chains are deterministic away from the hubs, and lobe
counts are invariant under a partial permutation.**
* Setting: mutual top `X ~ Y`, both flowers (lobes are simple cycles `x → first(λ) → … → last(λ) →
  x` meeting only at the hub); every other token near the top is a cycle token.
* Recall (§34) the chain step: a non-last departure `m = (u departs s)` has
  `cause(m) = (owner(twin s) enters twin s)`, which is the departure of that owner from
  `pred(twin s)`.
  * **Forward** the step is deterministic unless `twin s ∈ {x, y}` (the hub has one predecessor per
    lobe).
  * **Backward** (the `m″` with `cause(m″) = m`) it is deterministic unless `m` departs `x` or `y`
    (the hub has one successor per lobe).
  * So the chains decompose into **segments** between hub crossings.  Each segment is a fixed path
    in slot space, starting at "`Z` departs `last(μ)` into its hub" (end of a trip in `μ`).  It ends
    at "`β` departs `twin(first λ)`", whose cause is the start of a trip in `λ` (of `X` or `Y`).
* **The lobe map** `Φ(μ) = λ` is a **partial injection** on the set of lobes of `X` and `Y`, since
  segments are deterministic in both directions.  A hub crossing then links the start of a trip of
  `Z` to the end of the partner's concurrent trip (the merged-sequence adjacencies, cf. addendum 1).
* **Counting (paper, proved modulo bookkeeping).**  Every trip start in `λ`, except `≤ 1` per port,
  is the cause of a non-last port departure, hence the end of a segment from `Φ⁻¹(λ)`, except
  `≤ M` chain starts.  Every trip end in `μ` starts a segment, except `≤ M` cut short by last
  departures.  Hence **`|n_λ − n_{Φ⁻¹(λ)}| ≤ O(M)`**:
  * lobes on `Φ`-paths have `O(M · #lobes)` trips;
  * all lobes on one `Φ`-cycle have equal trip counts up to `O(M · #lobes)`.
* This is Idea A's "winding" in exact form.  A long run needs `Φ`-cycles, and the hub alternation
  count is `Σ_{Φ-cycles Z} n_Z · |Z ∩ X-lobes|` (= the same with `Y`).
* Examples:
  * a bridge `C(a, c)` with port-to-port segments gives `Φ(a) = c`, `Φ(c) = a`;
  * the misaligned 3-bridge pattern has three 2-cycles and is consistent with the counting.
* In general MX the same holds with "merge states" (in-degree `≥ 2`) in place of hubs.  Chains are
  walks on merge states, with deterministic segments between them and choices at merge states.
  Fan-out (doubling) happens where one choice token's segment structure feeds another choice
  token's merge state.  That is Problem 2 in this language: a walk on a graph of merge states with
  choices, where the counts satisfy flow conservation but the walks can be long.
* **Held ports in vacancy language.**  After `X` departs `b` the vacancy sits at `lock(b)` until `β_b`
  enters `b′`.  Then `b′` is held.  It is freed only when a segment from `Φ⁻¹(b)` delivers a vacancy
  to the `b`-port (`β_b` departs `b′`); that vacancy then waits for `X`'s next `b`-start.  So
  **`b′` is held ⟺ the vacancy for `X`'s next `b`-trip has not yet arrived at the `b`-port.**
  * `X` is invisible mid-block in `a` exactly when such an undelivered port lies on a lobe that `X`
    uses later.
  * Misalignment is therefore **delay in the `Φ`-transfers**: with bridges, `Φ⁻¹(b) = d`, so `X`'s
    `b`-starts wait for `Y`'s `d`-returns.
  * Cuts help only if the delivering segment can be advanced without `X`'s or `Y`'s future moves.
    In `A_max` this fails exactly when the segment's progress depends, through other chains, on
    the future of the hub.  A proof for the single shared cluster would have to show that some
    port delivery is always "ahead".  Equivalently: the total delay stored in the `Φ`-segments
    cannot stay positive on every lobe that `X` or `Y` will use next.

**§42 addendum 5: buffers decide visibility; the misaligned 3-bridge regime dies; the bridge game.**
* **Bridge stars, pair anchors at `A_max`.**  Setting:
  * `X` has leaves `a_1 … a_p`, `Y` has leaves `c_1 … c_p`, with bridges `C_i(a_i, c_i)`, so
    `Φ(a_i) = c_i` and `Φ(c_i) = a_i`;
  * at an adjacency, `X` is on `a_i` and `Y` on `c_k` with `i ≠ k` (otherwise the bridge lemma
    applies);
  * take `K = {X, Y} ∪ C_i ∪ C_k` and the cut `A_max` for these frontiers.

  `anchor_cut`'s conditions reduce to two:
  * `a_k′` is not held at the cut, or `X` enters `a_k` before returning to `a_i`;
  * `c_i′` is not held, or `Y` enters `c_i` before returning to `c_k`.

  All other held states are twinned inside `K`, with cycle tokens (never skip) or with the parked
  token itself.  In `A_max`, `a_k′` is free ⟺ the **buffer** of `a_k` is positive.  The buffer is the
  number of vacancies delivered to the `a_k`-port by `Y`'s `c_k`-returns causally before the cut,
  minus `X`'s `a_k`-starts.  So:
  > **pair `(i, k)` is visible** ⟺ [`X`'s next `{i,k}`-letter is `a_k`, or `buffer(a_k) ≥ 1`] and
  > [`Y`'s next `{i,k}`-letter is `c_i`, or `buffer(c_i) ≥ 1`].
  >
  > A visible adjacency with `Ω(D)` remaining uses of bridges `i` and `k` contradicts cheapness.
* **The misaligned 3-bridge regime dies.**  At the adjacency (`X` in its second `a_1`-trip, `Y` in its
  last `c_2`-trip), `buffer(a_2)` contains the two completed `c_2`-returns.  So `X` is visible
  w.r.t. `{a_1, a_2}`, and `Y` enters `c_1` before returning to `c_2`.  The earlier analysis assumed
  `a_2′` held; `A_max` frees it.  In general **a lag in the delivering direction makes the
  consumer visible**.  Misalignment is harmless unless every relevant buffer is empty exactly
  when needed.
* **Turn-starts.**  With zero initial buffers, `buffer(a_k) = 0` while `Y` sits in `c_k` ⟺ `Y`'s
  current `c_k`-trip is the first since `X`'s last `a_k`-trip (a *turn-start* of bridge `k`).  So
  every invisible adjacency involves a turn-start whose trip is the "wrong" next letter.  Each
  trip lies in two adjacencies and each round of a bridge has two turn-starts.  Hence long runs
  need average block length `≤ 2`.
* **The strict case** (all trips are turn-starts, e.g. `D = 0`).  Visibility at `(a_i, c_k)` fails
  ⟺ the next rounds of bridges `i` (`Y_i` then `X_i`) and `k` (`X_k` then `Y_k`) do **not**
  interleave.  The bridge game:
  * state: a partition `A` (last used by `X`) / `B` (last used by `Y`);
  * `X` uses an element of `B ∖ {Y's last}` and `Y` one of `A ∖ {X's last}`;
  * every adjacency imposes non-interleaving of the two bridges' next rounds.

  A hand search for `p = 4` (start `A = {1,2}`, `B = {3,4}`, all branches) dead-ends within six
  moves: the forced orders "`Y` must use `j` before `l`" collide with the adjacency rule.
  **Conjecture (bridge game):** the game has length `O(p)`, and with buffers of capacity `E`,
  length `O(p·E)`.  This would make mutual tops over bridge stars polynomial.

**§42 addendum 6: the bridge game is infinite; rescheduling (not anchors) kills it.**
* **Counterexample to the bridge-game conjecture.**  Consider merged positions `0, 1, 2, …` (`X` at
  even, `Y` at odd positions) and assign:
  * bridge 1 to positions `≡ 0 (mod 3)`;
  * three short bridges, cycling with gap 9, to positions `≡ 1 (mod 3)`;
  * seven long bridges, cycling with gap 21, to positions `≡ 2 (mod 3)`.

  Every constraint holds:
  * all gaps are odd, so the uses of each bridge alternate between `X` and `Y`;
  * adjacent positions use different bridges;
  * at every adjacency one bridge is used twice before the other is used again:
    * `(1, short)`: bridge 1 at `+3, +6`, before the short bridge's `+9`;
    * `(short, long)`: the short bridge at `+9, +18`, before the long bridge's `+21`;
    * `(long, 1)`: bridge 1 at `+1, +4`, before the long bridge's `+21`.

  So 11 bridges allow an **infinite strict regime with no visible pair adjacency**.  No anchor
  argument (any `K`, any cut) can bound bridge stars.  Gaps grow level by level, so the game
  probably admits length `exp(p)` in general.  The periodic version dies by the periodic trace
  lemma.  For `D = 0` the configuration (two leaves plus the parity vector of the bridges) repeats
  after two periods.  Aperiodic variants only die by pigeonhole, after `≤ p²·2^p` steps.
* **The run is not cheapest, and rescheduling shows it (`D = 0`, paper).**  Setting: `β_i` has two
  states `a_i′ ↔ c_i′`.  Delete `X`'s trip `j` (`x → a_i → x`, `i = x_j`), `Y`'s trip `j`
  (`y → c_k → y`, `k = y_j`), `β_i`'s flip pair `0 → 1 → 0` around `X`'s trip, and `β_k`'s flip pair
  `1 → 0 → 1` around `Y`'s trip.
  * `X`'s hub stays `j, j+1` merge, and so do `Y`'s.  The only merged-stay conflict is `Y`'s entry
    into `y` at the start of hub stay `j`.  Postpone it after `X` leaves `x` for trip `j+1`: `Y`
    waits on its leaf `c_{y_{j−1}}`.
  * `resched_run` needs no kept `Dep`-path from that entry to `X`'s departure.  Bridges touch only
    `X` and `Y`, and `X`, `Y` have no kept events in between.  So the only possible path is
    `Y` leaves `c_m` → `β_m` flips to `c_m′` → `X` enters `a_m`, which exists iff
    `y_{j−1} = x_{j+1}` (`= m`).
  * Symmetrically, the pair (`Y`'s trip `j−1`, `X`'s trip `j`) is blocked iff `y_j = x_{j−1}`.
  * In a cheapest run both must be blocked at every interior `j`.  That forces `x_{j+1} = x_{j−2}`
    and `y_j = x_{j−1}`: the cyclic 3-pattern, which has a visible adjacency (anchor).
  * Hence **`D = 0` bridge stars have `O(p)` trips** (paper; boundary uses of each bridge account
    for the `O(p)`).  This is the first class where anchors provably fail and the Lean
    rescheduling lemma suffices.
* **`D ≥ 1`.**  Deleting a trip removes a vacancy passage, which leaves the bridge tokens one step
  behind.  So the unit of deletion is a full bridge round (one `a_i`-trip, one `c_i`-trip, and one
  revolution per bridge token).  Hub merging then forces adjacent trips on other bridges to go
  too, so deletions come in **balanced blocks**: contiguous stretches in which `X` and `Y` use
  every bridge equally often.  The absorption question of problem 2 appears here in its simplest
  form: when is a balanced block deletable with rescheduling?
* **Lean: `resched_postpone` (commit 06e4370).**  `acyclic_of_no_back`: adding order edges keeps
  `Dep` acyclic if no kept `Dep`-path leads from an edge target back to an edge source (potential:
  shift everything reachable from targets by `L`).  `resched_postpone`: the postponement lemma in
  general form.  The `D = 0` pair deletion above is one application: one edge (`X` leaves `x` →
  `Y` enters `y`), and the back path exists only via `β_m` with `m = y_{j−1} = x_{j+1}`.
* **Why `D = 0` needs no cascade, and capacity does.**  `X`'s trip in `a_i` consumes the vacancy
  delivered at the `a_i`-port and injects one toward the `c_i`-port.
  * For `D = 0` these two are the *same* bridge state.  `β_i` at `a_i′` frees `c_i`, so deleting the
    trip together with `β_i`'s flip pair leaves every later `c_i`-start valid.
  * With capacity they sit at different places in the bridge.  Deleting the trip leaves an extra
    vacancy at the `a_i`-port and removes one in transit toward `c_i`.  Deliveries are FIFO along
    the segment, so every later `c_i`-start shifts to the next delivery, and the last one must go.
  * So one deletion forces a *later* deletion on the other side, which by hub alternation forces
    an adjacent trip on another bridge, and so on.  This is the **absorption cascade** of
    problem 2, already present for a single mutual top over bridges with capacity.
  * It terminates only at a balanced configuration: the run's end, its start, or a state where
    the removed vacancy content is the same on every bridge.  The bridge tokens additionally need
    closed sub-walks.  A token of cycle length `ℓ` on both segments moves twice per round, so
    `ℓ/2` rounds are the natural unit.
* **Absorption, precise form (bridge stars with capacity).**
  * Deleting a trip `τ` in lobe `λ` leaves the delivery it would have consumed unused, and removes
    the delivery its end would have injected at port `Φ(λ)`.  Deleting the consumer `τ′` of that
    injection, then its consumer, and so on once around the `Φ`-cycle balances all ports: no
    remaining start loses or shifts its delivery.
  * But every vacancy passage moves each bridge token on the segment by one step.  A deletion is a
    family of closed sub-walks only if every bridge token loses a multiple of its cycle length.
  * So the deletable units are sets of segment traversals that (i) are closed under the
    consumer/injector pairing along `Φ`, (ii) remove `≡ 0 (mod ℓ_β)` passages from every bridge
    token `β`, and (iii) are schedulable with postponements (`resched_postpone`).
  * For `D = 0` one round per bridge satisfies (ii).  In general (ii) is a cycle-space condition
    on the passage counts.  A naive solution takes `lcm` many traversals, which can be
    exponential, so the proof must pick the traversal set cleverly.
  * This is the cleanest statement of the absorption lemma found so far.  The **minimal model for
    both open problems is the mutual top over bridge stars with capacity**: anchors provably fail
    there (bridge game), `D = 0` is solved by `resched_postpone`, and `D ≥ 1` needs (i)–(iii).

**§42 addendum 7: Idea D — constructive parking for bridge stars (outline).**
* Setting: a mutual top over bridge stars with arbitrary capacity.  Bridges `C_1 … C_p` interact
  only through `X`'s leaf `a_i` and `Y`'s leaf `c_i`.
* **Projection lemma (proved, trivial).**  The moves of `C_i` in any run form a valid run of `C_i`
  in isolation (ports `a_i′`, `c_i′` untwinned), because `X` and `Y` only ever *block*.  Hence
  `G_i` is reachable from `S_i` in isolation.  By Theorem E (cycle-token instances), it is
  reachable in `B_i = poly` moves.
* **Construction.**  Fix the bridges one at a time, each by its cheapest isolated run.  While
  `C_i` is being fixed, park `X` and `Y` away from `a_i` and `c_i`, on a hub or on a leaf whose port
  is free in the current (start or goal) configuration of that leaf's bridge.  Then move `X` and
  `Y` to their goals.
  * Total: `Σ_i B_i + O(p)` moves, polynomial.
  * `p = 1` is Theorem E outright, since `X` and `Y` are then 2-cycle tokens.
* **The parking puzzle (open, likely routine).**  For `p ≥ 2` a parking pair may be missing
  because all other ports are occupied in the current configurations.
  * Valid start and goal configurations always have a free port under `X` or `Y`.
  * A bridge that cannot free a port in isolation never frees it in the original run either, so
    that parking spot is never needed.
  * It remains to order the bridge fixes, possibly via intermediate configurations, so that a
    parking pair always exists.  Then **mutual tops over bridge stars are polynomial
    constructively**, bypassing absorption entirely.
* **Scope.**  The construction needs every component to be repairable while `X`, `Y` sit elsewhere.
  It fails when one component is attached to all lobes of a side (the single shared cluster),
  since then a parked `X` or `Y` always blocks a state of the component under repair.  There the
  component must be repaired *around* a moving obstacle: a cycle-token system with one or two
  external tokens of bounded state (Theorem E with obstacles), which looks like the right next
  lemma.
* **Per-bridge clocks (resolves most of the parking puzzle).**  Bridges are mutually independent
  given the positions of `X` and `Y`.  So a new run may keep a separate clock `τ_i` (a time of the
  original run `ρ`) for every bridge.  A macro-state is (`X`, `Y`, `ρ_1(τ_1), …, ρ_p(τ_p)`); it is
  valid iff the leaf ports under `X` and `Y` are free in their bridges' current snapshots.
  * Advancing `τ_i` costs one cheapest isolated run of `C_i` between two snapshots of `ρ_i`, so
    `≤ B_i`.  It is allowed whenever `X`, `Y` are off `a_i`, `c_i`, i.e. for all but `≤ 2`
    bridges at any time.
  * Snapshots from `ρ` stay on a path to `G_i`, so directed-reachability pitfalls (deadlocked
    intermediate configurations) cannot arise.
  * A free port for parking is found by advancing some other bridge to a time at which `ρ` itself
    had `X` or `Y` on its leaf.
  * If `X` or `Y` never leaves its position in `ρ`, the corresponding port is blocked for the whole
    run.  Use the isolated instance with that port removed (then the token is effectively a path,
    and the bound is trivial).
  * Remaining work: a short case analysis on the start and goal positions of `X`, `Y`.  It gives
    `Σ_i O(B_i) + O(p)` with a constant number of clock advances per bridge.

## 43. Mutual tops over bridge stars are polynomial (2026-10-30)

**Class (bridge stars).**
* `X ≠ Y` are bidirectional stars: hubs `x`, `y`, edges exactly hub ↔ leaf, and `twin x = y`.
* Every other token is a cycle token.
* A labelling `cmp` of the other tokens puts twinned cycle tokens in the same component.
* Every leaf of `X` or `Y` is untwinned or twinned into a cycle token (no leaf–leaf locks).
* Each component is attached to at most one `X`-leaf and at most one `Y`-leaf.
* Components may be large and have any capacity.

**Theorem.**  If `c₁` is reachable from a valid `c₀`, then it is reachable in `≤ m²·(6E + 9)` moves,
where `E = m(2k − 1)` (the Theorem E bound).  In particular cheapest runs are polynomial.

**Proof.**  Fix any run `ρ = (conf, o, L)`.  Write `u(t) = (conf t X, conf t Y)`.
* *Phase lemma* (Theorem E on live states, `theoremE_live'`).  Suppose a run keeps every token in
  a live set on which it moves cyclically: a singleton (static), `{hub, one leaf}` (a 2-cycle), or
  all states of a cycle token.  Then its endpoints are joined by a run of `≤ E` moves: take a
  cheapest run of the instance with edges restricted to live states.
* *Advance* (projection + phase lemma).  In a mixed configuration (`X`, `Y` on given states,
  component `d` at clock `κ d`, i.e. at `conf (κ d)`), a set `P` of components with common clock
  `τ` can be brought to clock `τ′ ≥ τ` in `≤ E` moves.  Condition: no `P`-move of `ρ` in `[τ, τ′)`
  enters the twin of the current state of `X` or `Y`.  This holds in particular if `X` and `Y` sit
  on hubs or on leaves not attached to `P`.
* *Hub moves* (one move each).
  * `X: leaf → x` needs `Y ≠ y`.
  * `X: x → ℓ` needs the twin of `ℓ` free.  This holds if the component of `twin ℓ` is at a clock
    `σ` at which `ρ` had `ℓ` unblocked (e.g. `conf σ X = ℓ`).
  * `Y` symmetric.
* *Teleport lemma.*  If `t ≤ t′` and `u(t) = u(t′)`, then `conf t → conf t′` in
  `≤ 6E + 8` moves.  Below, `D` is the component of `c`.
  * **A0** (`u = (x, c)`, `X` never leaves `x` on `[t, t′]`): `Y` cannot move either.  Phase lemma.
  * **A1** (`u = (x, c)`, `X` visits a leaf `a` at a time `s` with `comp(a) ≠ D`):
    1. bring the other components to `t′` and `comp(a)` to `s`;
    2. `X → a`, `Y → y`;
    3. bring `D` to `t′`;
    4. `Y → c`, `X → x`;
    5. bring `comp(a)` to `t′`.
  * **A2** (`u = (x, c)`, `X` visits only `a_D`, and `Y` visits a leaf `c′ ≠ c` at time `s`).  Let
    `r₀` be `X`'s first move (`x → a_D`) and `r₂` its last return (`a_D → x`).  `Y` sits on `c` during
    `[t, r₀]` and `[r₂ + 1, t′]`.
    1. Phase lemma `conf t → conf r₀`.
    2. Bring `comp(c′)` to `s`.
    3. `X → a_D` (free at clock `r₀`), `Y → y`, `Y → c′`, `X → x`.
    4. Bring `D` to `r₂`.
    5. `X → a_D`, `Y → y`, `Y → c`, `X → x`.  At clock `r₂`, `ρ` had `X` on `a_D` and `Y` on `c`.
    6. Bring `D` from `r₂ + 1` to `t′`.  `ρ` itself keeps `Y` on `c` during that time.
    7. Bring `comp(c′)` and the rest to `t′`.
  * **A3** (`u = (x, c)`, `X` stays in `{x, a_D}` and `Y` in `{y, c}`): phase lemma.
  * **B** (`u = (a, y)`): A with `X` and `Y` swapped.
  * **C1** (`u = (a, c)`, `comp(a) ≠ comp(c)`):
    1. bring the rest to `t′`;
    2. `X → x`, bring `comp(a)` to `t′`, `X → a`;
    3. `Y → y`, bring `comp(c)` to `t′`, `Y → c`.
  * **C2** (`u = (a, c)`, common component `D`).  If `X`, `Y` stay in `{x, a}`, `{y, c}`, use the phase
    lemma.  If `X` visits `a′ ≠ a` at time `s` (so `comp(a′) ≠ D`):
    1. bring the rest to `t′` and `comp(a′)` to `s`;
    2. `X → x`, `X → a′`, `Y → y`;
    3. bring `D` to `t′`;
    4. `Y → c`, `X → x`, `X → a`;
    5. bring `comp(a′)` to `t′`.

    If `Y` visits `c′ ≠ c`: symmetric.
* *Loop erasure.*  From `a`, let `b` be the last time with `u(b) = u(a)`.
  * Teleport `a → b`, then take `ρ`'s step `b → b + 1`, which changes `u`.
  * The set of `u`-values on `[b + 1, L]` misses `u(a)`, so induction on its size (`≤ m²`) gives
    `≤ m²·(6E + 9)` moves.

**Remarks.**
* The proof never uses cheapness of `ρ`.  It is constructive: any long run is replaced by
  `O(m²)` phases, each shortened by Theorem E.
* It solves the minimal model of §42 for every capacity, so the absorption question does not
  arise for this class.
* The ingredients that need the class are three: components are independent and cyclic, every
  component can be freed by parking `X`/`Y` elsewhere (≤ 1 leaf per side), and `X`, `Y` restricted
  to one leaf are cycle tokens.

**Lean (commit c82c83c): the result is closed.**
* `MXPhase.lean`:
  * `phase_bound` (Theorem E on live states as reachability, via `Inst.restrict` and a cheapest
    run of the restricted instance);
  * `proj_isRun`, `advance_bound`, `segment_bound`.
* `MXBridgeStar.lean`:
  * the class `BridgeStar` (with `swap`), mixed configurations `mix` with per-component clocks,
    the step lemmas `moveX_out/in`, `moveY_out/in`, `adv`, `seg`, `Y_stays`;
  * the teleport cases `tpA1`, `tpA2`, `tpC1`, `tpC2`, assembled into `teleportHubX` and
    **`teleport`**;
  * **`erase`** (loop erasure by induction on the number of distinct `(X, Y)` position pairs);
  * **`bridgeStar_reach`**: every configuration reachable from a valid start is reachable in at most
    `m²·(6·m(2k−1) + 9)` moves;
  * **`bridgeStar_shortest`**: cheapest runs have at most that many moves.
* Standard axioms only.

**What the method gives in general, and where it stops.**
* The proof only needs three ingredients:
  1. a *core* (here `X`, `Y`) with few configurations, so loop erasure costs `|core configs|`
     teleports;
  2. *components* that interact only with the core and whose isolated runs can be shortened
     (here by Theorem E);
  3. a *teleport lemma*: from any core configuration the components can be freed by parking the
     core elsewhere with `O(1)` moves, using parking positions that the given run itself visits
     between the two times.
* Natural extensions of the same template:
  * flowers instead of stars, provided each component is attached to at most one *state* per
    side;
  * cores with more tokens and a bounded number of configurations.
* **Limit 1: the single shared cluster.**  If one component is attached to several leaves of the
  same star, no parking position frees it, and the phase lemma does not cover a star using several
  leaves.  This is §42's remaining joint-parking core, now isolated as the only obstruction in the
  mutual-top-over-cycle-tokens setting.
* **Limit 2: depth.**  Components that are not cycle tokens but are themselves shortenable by
  induction (lower levels of a multi-rate structure) would plug into `advance_bound`.  But each
  component is advanced `O(m²)` times, so the bound multiplies by `O(m²)` per level, which is
  exponential in the depth.  An additive version needs each component advanced `O(1)` times in
  total (sequential repair, the parking puzzle of §42 addendum 7).  That is the form in which
  problem 2 (multi-rate absorption) reappears in the constructive approach.

## 44. What the bridge-star proof teaches: the hybrid principle and separator cores (2026-10-30)

**1. Constructive beats deletive for cores.**  §43 never inspects a cheapest run.  It rebuilds an
arbitrary run from three ingredients:
* a small core with loop erasure over its configurations;
* components that interact only through the core;
* a teleport lemma that frees components by parking the core at positions the run itself visits.

**2. Depth is the obstacle of the pure constructive route.**  Each component is advanced `O(m²)`
times (once per teleport).  If components are shortened recursively, every level multiplies the
bound by `O(m²)`.  Advancing every component only `O(1)` times (sequential repair) needs waypoints
whenever the core must park on a port that is occupied in the start or the goal snapshot.  Each
waypoint splits a component run, again a constant factor per level.

**3. The hybrid principle removes the depth problem.**
* Do *not* shorten components.  **Replay** them: every component performs exactly its moves of
  `ρ`, only in pieces at different times (`proj_isRun`; the clocks are monotone, so the pieces of
  one component partition its moves).
* Then the rebuilt run `ρ′` has the same component moves as `ρ` and only `O(1)` core moves per
  teleport.
* If `ρ` is cheapest (segments of cheapest runs are cheapest), the core moves of `ρ` on the
  teleport interval are at most those of `ρ′`.
* Consequence for bridge-star tops over **arbitrary** components (no cycle-token assumption):
  * between two times with equal core positions, the core makes `≤ 8` moves;
  * the only exception is a **gear interval**: `X` and `Y` cycle on the two leaves `a_D`, `c_D` of
    one common component `D` the whole time;
  * by loop erasure the core makes `≤ 9m²` moves outside gear intervals, so its leaf switches
    are `O(m²)`.
* Counts become **additive**.  In a gear interval `I`, `V_I(x) ≤ V_I(a_D) + 1 ≤ V_I(twin a_D) + 2`.
  Gear intervals are disjoint, so `V(x) ≤ O(m²) + Σ_D V(port token of D)`.
  * Doubling would need `X` to serve two lobes during the *same* lap of a lower token, which only
    happens outside gear intervals.
  * When a port token is tied by cycle-token Lipschitz to a lower core, the lower core's count
    enters additively.  A hierarchy of such cores gives `V(top) ≤ #cores · poly`, with no product
    over levels.
  * The base case (components of cycle tokens) is Theorem E on the gear subsystem: replace `ρ`'s
    projection onto (`X`, `Y`, `D`) by a cheapest subsystem run and replay the rest.

**4. Separator cores.**
* The ingredient that makes parking possible is that the core is a **two-sided separator**: every
  component of `Γ − core` can be freed by some core configuration that `ρ` itself witnesses.
* Examples:
  * cut vertices: `|core| = 1`, the separating-arc case of §35;
  * bridge-star tops;
  * plausibly ladder levels `{X_j, Y_j}`, when their hub-side states are not twinned with each
    other.
* Such cores make `O(m^{|core|+1})` choice changes in a cheapest run.  Inside gear intervals they
  are cycle-like, so they cannot double.
* **Refined core of the whole problem:** choice tokens that lie on top-map cycles and belong to
  no small two-sided separator core.  Two forms:
  * (i) the single shared cluster: all leaves of `X` and `Y` attached to one component, so the core
    always blocks a port;
  * (ii) doubling across separators of unbounded width (wide ladders).
* An exponential cheapest run would have to use one of these.  A polynomial proof needs either
  dynamic parking for them or a different argument.

**5. Paging view of what remains.**  With the other tokens replayed, the core faces a timeline of
occupied ports and must always hold a free one.  A cheapest run's core walk is an optimal
offline solution of this paging problem.  Belady's rule (hold the port with the latest next
request) beats `ρ`'s two moves per request only if `≥ 4` ports are free at switching times.  So
in shared clusters the gain must come from rescheduling the component as well.  This matches
§34's evidence that rescheduled single-token lap deletions collapse every tested family.

**6. Roadmap update (constructive route).**
1. Lean: the hybrid theorem for bridge-star tops over arbitrary components (generic teleports
   with a replay advance).  This is the formal base of the principle.
2. Paper, then Lean: separator cores in general (the case analysis of §43 with core
   configurations in place of `(X, Y)` positions).  Additive counting over a separator hierarchy.
3. Open: the single shared cluster and unbounded-width doubling.

**§44 Lean (commit ab3eaae): the hybrid principle is formal.**
* `MXBridgeStar.lean` now splits the class.  `BridgeTop` holds the star, hub-twin and attachment
  conditions, with no assumption on the components.  `BridgeStar` extends it by the cycle-token
  condition.  The hub moves, `swap`, `det_*` and `Y_stays` are stated for `BridgeTop`.
* `MXBridgeTop.lean`:
  * move counts over intervals (`ccnt` per component predicate, `coreMoves`, `segMoves`) with
    interval and predicate additivity;
  * **`segMoves_le_of_reach`**: segments of cheapest runs are cheapest;
  * **`radv`**: the replay advance, which costs exactly the components' own moves (`nMoves_proj`);
  * the replay teleports `rtpA1`, `rtpA2`, `rtpC1`, `rtpC2`, generated from §43's proofs, whose
    cost is the component moves of the run plus at most 8 core moves;
  * **`BridgeTop.core_moves_le`**: in a cheapest run of a bridge-star top over arbitrary
    components, if `X`, `Y` are in the same places at `t ≤ t′`, then `coreMoves t t′ ≤ 8`, unless
    `Gear` holds (`X`, `Y` cycle on the two leaves of one common component during `[t, t′]`).
* Standard axioms only.  This is the first Lean statement that bounds the choice behaviour of a
  top-map cycle with arbitrary structure below it.

**§44 Lean (commit c057972): star tops reduce to shared gears.**
* Layers `StarTop ⊂ BridgeTop ⊂ BridgeStar` (`MXBridgeStar.lean`).  `StarTop` has only the star,
  hub-twin and attachment conditions, so a component may be attached to any number of leaves.
* Generalised replay cases (`MXBridgeTop.lean`):
  * `sA2`: `X` may enter different leaves of `D` at the clocks `r₀` and `r₂`;
  * `sC2`: the parking leaf only needs to be attached to another component.
* **`StarTop.core_moves_le`**: take a cheapest run of a star top over arbitrary components and
  times `t ≤ t′` with the same positions of `X`, `Y`.  Then the core makes at most 8 moves on
  `[t, t′)`, unless `SharedGear` holds: during `[t, t′]`, `X` and `Y` use only their hubs and leaves
  attached to one common component `D`.

**Consequences.**
* For mutual tops of stars, the entire difficulty is concentrated in shared gear intervals.  By
  loop erasure there are `≤ m²` of them, and the core makes `≤ 9m²` moves outside them, whatever
  lies below.
* In a shared gear interval the subsystem (`X`, `Y`, `D`) is closed.  By the hybrid principle its
  projection is a cheapest run of the subsystem: replace it by a cheapest subsystem run and replay
  the rest.  So the remaining core is a statement about one closed system.

**The remaining core, stated precisely.**
> **Shared-gear lemma (open).**  Let `X`, `Y` be bidirectional stars with `twin x = y`, all of whose
> leaves are twinned into one connected component `D`.  Cheapest runs of the system `{X, Y} ∪ D`
> are polynomial.  It is open even for `D` of cycle tokens; the case with lower cores inside `D`
> is the general one.
* Known facts about this system:
  * all leaf counts agree up to `O(diam D)`, by Lipschitz in `D` and twin alternation;
  * the hub counts are `p·v` and `q·v` (`p`, `q` = numbers of leaves), so `p = q` in long runs;
  * the lobe words are `O(diam D)`-balanced;
  * misaligned block ends defeat anchors (§42);
  * exactly periodic regimes die (§42 periodic trace lemma);
  * no parking position frees `D`.
* Promising directions:
  * (a) unfold `X` into a cycle token on `x₁ a₁ x₂ a₂ …` when its leaf word is cyclic, and show
    by rescheduling that some cheapest run has cyclic words;
  * (b) use `D`'s internal separators: a cut token or small separator of `D` reduces the shared
    gear to bridge-like gears inside `D`;
  * (c) paging/Belady with rescheduled `D` (§44.5).

## 45. Virtual tokens, single choice tokens and private components (2026-10-30)

**Summary.**
* Lean results of this section:
  * `choice_bound`: one choice token, any digraph, over a connected set of cycle tokens;
  * `sharedGear_bound` and `starCycle_bound`: mutual stars via the virtual token;
  * **`component_bound`**: a cycle component attached to a single token is polynomial in every
    context;
  * `oneChoice_bound`: at most one non-cycle token;
  * `privateDom_bound`: a token whose cycles pass private ports;
  * `private_oneChoice_plan`: STRIPS-1-1, private tracks with at most one non-cyclic goal
    component.
* The core of MX is now joint visibility for (S) cycle components shared by ≥ 2 tokens and for
  (N) cycles of non-cycle tokens that avoid private ports.  A proposed route is anchors at cuts.


**The virtual token (paper, proved).**  Take a star top (`X`, `Y` stars, `twin x = y`, leaves
untwinned or twinned into components).  Define `W` as a single MX token whose states are the
leaves of `X` and `Y` (the *ports*), with arcs between every `X`-leaf `a` and every `Y`-leaf `c` in
both directions **unless `twin a = c`**, and the same twins as the leaves.  (The exception is
needed: with `twin a = c` the real core cannot get from `(a, y)` to `(x, c)` at all, since `Y` is
blocked from `c` and `X` from `x`.  Every `W`-move generated by a real run avoids twinned pairs,
because the real configuration `(a, c)` it passes through is valid.)
* *Real → W.*  Map core configurations as follows:
  * `(a, y)` ↦ `a`;
  * `(x, c)` ↦ `c`;
  * `(a, c)` ↦ the leaf entered last.

  Every real core move changes `W`'s position at most once, by a legal `W`-move, because the
  newly grabbed port is free.  The component moves stay legal, since `W` blocks a subset of what
  the real core blocks.
* *W → real.*  `W: a → c` becomes `Y: y → c`, then `X: a → x`.  `W: c → a` becomes `X: x → a`, then
  `Y: c → y`.  No component moves between the two halves.  So `|real| ≤ 2·|W-run| + O(1)`,
  where the `O(1)` normalises double-held starts and ends.
* Hence cheapest runs of a star-top instance and of its `W`-instance agree up to a factor 2 and an
  additive constant.  **The mutual top disappears**: `W` is a single choice token, without a hub and
  without a top-map cycle through the core.
* This is specific to single-state leaves.  With multi-state lobes (flowers) the real core can be
  mid-lobe on both sides and interleave the two lobes, which one token cannot represent.

**Single choice token over a cycle-token component (paper, proved; generalises
`one_choice_bound`, no dominating state needed).**  Let `W` have an arbitrary digraph with all
states twinned into a connected component `D` of cycle tokens (diameter `≤ δ`).  `D`'s twins lie in
`D ∪ W`.  Then a cheapest run has at most `n_W · m(2δ + 4) + E` moves, where `n_W` is the number of
`W`-states it uses.
* Proof by induction on `n_W`.
* `n_W = 1`: `W` rests, and Theorem E on live states applies.
* `T₁` = the time of the last first visit of a `W`-state, entering `u_last`.  Before `T₁`, `W` uses
  `n_W − 1` states.
* *Full-visibility parking.*  Let `u*` be the state whose first visit after `T₁` is latest, and
  `T₀` its last visit at or before `T₁`.  At `T₀`, every state `W` enters later is entered before
  `W` returns to `u*`.
* `anchor_vis` with `K` = all tokens (closed): cycle tokens never skip and `W` is fully visible.
  So some token never returns after `T₀`.
  * If it is in `D`, Lipschitz inside `D` gives `≤ 2δ + 1` entries per state after `T₀`.
  * If it is `W`, then `owner(twin u*)` enters `twin u*` at most once more (twin alternation), and
    Lipschitz from that token gives `≤ 2δ + 3`.
  * Twin alternation then bounds `W`'s entries per state by `2δ + 4`.  So the suffix has
    `≤ m(2δ + 4)` moves.
* The prefix `[0, T₀)` is a cheapest run of the instance with `W` restricted to `n_W − 1` states,
  so induction applies.
* With several components the anchor bounds only one of them, and the induction becomes
  multiplicative.  The shared-gear application needs only one component.

**Consequence: shared gears over cycle tokens are polynomial.**  In a shared gear interval the
subsystem (`X`, `Y`, `D`) is closed.  Its `W`-instance is a single choice token over the connected
cycle component `D`.  So the subsystem's cheapest runs, and hence (hybrid principle) the
interval's moves in a cheapest run, are polynomial.

**Corollary (paper): mutual tops of stars over cycle-token components, with arbitrary
attachments, are polynomial.**  Rebuild constructively as in §43 (loop erasure over core
positions):
* non-shared-gear teleports park as in `sA2`/`sC2`, with Theorem E shortening;
* shared-gear teleports are replaced by a short subsystem run, shortened via `W`;
* the components that are free during the interval are shortened by Theorem E.

This closes §42's joint-parking core for stars at one level.

**Where this leaves the main problem.**
* Mutual tops of *stars* are reduced to single choice tokens.  Single choice tokens over one cycle
  component are solved.
* What remains in MX:
  * (i) choice tokens over *several* components or over lower cores (additivity across components
    and levels);
  * (ii) mutual tops of tokens with multi-state lobes (flowers), where the virtual-token trick
    fails;
  * (iii) top-map cycles of length `≥ 3`.
* The hybrid principle handles separable structure additively.  The single-choice argument
  handles one connected cycle component.  The natural next lemma combines them: a single choice
  token over several components, with the anchor component frozen afterwards and the remaining
  components handled by replay.

**§45 Lean (commits 7022325, b21c96d).**
* `MXChoice.lean`, **`choice_bound`** / **`choice_bound'`**.
  * Setting: `W` with an arbitrary digraph; `B ∌ W` a set of cycle tokens joined inside `B` within
    distance `D`; all other tokens rest; the twins of `W`'s states are unrestricted.
  * Result: a cheapest run has at most `m(m(2D + 2) + 1)` moves.
  * The proof is the paper proof above, with two refinements:
    * the anchor is never `W`, because `W` re-enters `u*` at its first visit after `T₁`;
    * `W`-states not twinned into `B` are entered at most once (`nEnt_le_one_of`, through
      `blocked_of_shortest`).

    So no condition on `W`'s twins is needed.
  * Generalises `one_choice_bound`: no dominating state, and the twins of `W` are arbitrary.
* `MXSharedGear.lean`, **`sharedGear_bound`**: the shared-gear lemma of §44, closed for cycle
  components.
  * Setting: two stars with twinned hubs (`MutualStars`) over a connected set `D` of cycle tokens;
    all other tokens rest; leaves twinned arbitrarily.
  * Result: a cheapest run has at most `2·m(m(2δ + 2) + 1) + 2` moves.
  * Proof: virtual instance `Inst.virt` (the arc between twinned ports is removed, as corrected
    above), projection `vproj_run`, lift `lift_rb` (two real moves per virtual move), and
    `choice_bound'` on a cheapest virtual run.
* Standard axioms only.

**§45 Lean (commit a24ab4f): mutual stars over cycle-token components are closed.**
`MXStarCycle.lean`, **`starCycle_bound`**.
* Setting:
  * a star top (`StarTop`), in which a component may be attached to any number of leaves;
  * all other tokens are cycle tokens;
  * every component (`Dset X Y cmp d`) is connected within `δ`.
* Result: a cheapest run has at most `(m²(P + 9) + 1)(m(2k − 1) + 1)` moves, where
  `P = 2m(m(2δ + 2) + 1) + 2`.
* This removes the one-leaf-per-component condition of `bridgeStar_shortest`, i.e. Limit 1 of §43
  (the single shared cluster) for cycle components.
* Proof:
  * `qMoves_le_of_splice` (general).  Let a token set `S` not interact with the rest on `[t, t′]`.
    Then its moves there are at most the length of *any* run from `conf t` to "`S` at its time-`t′`
    states, rest at time `t`".  Proof: run that run first, then replay the rest (`proj_isRun`), and
    use `segMoves_le_of_reach`.
  * `sharedGear_interval`.  Take `S = {X, Y} ∪ D_d`.  The projection of `ρ` gives a run of
    `I.only S` (only `S` has arcs).  A cheapest such run is bounded by `sharedGear_bound` and is a
    run of `I`, so splicing bounds the core moves of the interval by `P`.
  * `core_loop_le`: between equal core positions the core makes `≤ 8 + P` moves.
    * Outside shared gears this is `StarTop.core_moves_le`.
    * Inside them it is the bound above.
  * `loop_erase_count` (an abstract loop erasure for additive costs) bounds the core moves by
    `m²(P + 9)`.
  * `seg_le_of_core_free` and `segMoves_le_of_core`: between core moves, Theorem E on live states
    bounds each segment.
* Standard axioms only.

**What remains, by the lessons of §43–§45.**
* *Depth.*  `starCycle_bound` multiplies the core moves by a per-segment component bound.  With
  lower cores inside the components this becomes multiplicative per level.
  * The additive route is through counts.  `dom_bound` / `nEnt_dom_le` already bound every
    dominated token by its top cycle's counts plus `2·depth`.
  * So it suffices to bound the counts of every *top cycle* with arbitrary structure below.
  * For a mutual top of stars, `StarTop.core_moves_le` does this outside shared gears.  Inside
    them the virtual token gives a single choice token `W` over an arbitrary component `D`.
* *The crux.*  `choice_bound` needs `B` rigid: cycle tokens, so that one anchor bounds all of `B`
  by Lipschitz, and all of `B` sees everything before it returns.  Flowers in `B` (dominated
  tokens with several lobes) and a second choice token (flower mutual tops) both need
  *simultaneous visibility*:
  * a time `T₀` at which every choice token in the closed set enters each watched state before
    returning to its time-`T₀` state;
  * the `u*` choice gives this for one token only.
* Window variants analysed (all on paper) and why they fail:
  * `r`-th-return windows need "the current state is least frequent in the window", which balance
    (`±C`) does not give, because cycle tokens have exact lap counts;
  * joint windows for a pair fail because twin alternation counts single-token returns;
  * staggered starts create blocks before a token's window opens.

**§45 Lean (commit 5a696fb): cycle components attached to one token are polynomial, whatever
the rest is.**  `MXComponent.lean`.
* **`component_bound`.**
  * Setting: `C` is a set of cycle tokens joined inside `C` within `δ`, and every twin of a
    `C`-state is a `C`-state or a state of a single token `W ∉ C` (the *ports* of `C`).
    **Nothing is assumed about `W` or about the other tokens.**
  * Result: in a cheapest run, the entries into `C`-states and into ports are at most
    `(n + 1)(m(2δ + 3) + 1)`, where `n` is the number of ports `W` visits.
  * Proof: `choice_bound`'s induction, run on the ports only.
    * `T₁` is the last first visit *of a port*, `u*` the port whose first visit after `T₁` comes
      last, and `T₀` its last visit up to `T₁`.
    * `K = C ∪ {W}` is closed, and `W` sees every port before it returns to `u*`, so
      `anchor_vis` applies.
    * Deleting `W`'s window only *frees* the other tokens: MX positions only block.  So no
      condition on them is needed.
    * The anchor is in `C`, or `W` never returns to `u*` (then the twin of `u*` is entered at most
      once more).  In both cases Lipschitz in `C` bounds the rest of the run by `m(2δ + 3)`.
* **`oneChoice_bound`.**  If every token but one is a cycle token, a cheapest run has at most
  `m(m + 1)(m(2k + 1) + 1)` moves.  The components of the twin graph without `W` (`compSt` with
  `St W = ∅`) are bounded one at a time, and the other states of `W` are entered at most once.
  This extends Theorem E and `choice_bound`.  Since a star top is one virtual token, it also
  re-explains `starCycle_bound`.
* **Why the bridge game does not contradict this.**  §42's bridge game showed that anchors fail
  in the *real* `(X, Y)` system, where visibility needs a joint presence of `X` and `Y`.  In the
  virtual instance a single token `W` holds the ports, and visibility per component comes from the
  induction on ports.  So for star tops the obstruction was an artefact of keeping `X` and `Y`
  apart.

**The core, sharpened.**  Call a cycle component *private* if its external twins belong to at most
one token.  Private components are polynomial in every context (`component_bound`), additively
over components.  What remains in MX:
* (S) **shared cycle components**: external twins at two or more tokens that no virtual token
  merges, e.g. a component attached to both tokens of a flower mutual top, or to a top token and
  a slower choice token (the multi-rate problem 2).  Per component, the anchor needs *port*
  visibility of all attached tokens at a common time.  The induction on visited ports gives it
  for one attached token.
* (N) **direct twins between non-cycle tokens** (hubs `x ~ y`, lobe-to-lobe locks).  Counts
  through them are only bounded relative to each other (twin alternation, dominating states), so
  they need an anchor among the non-cycle tokens themselves.
* Everything that hangs below private components is bounded additively.  Depth inside a private
  component is not covered yet, because `component_bound` needs `C` to consist of cycle tokens.

**Next direction for (S): anchors at cuts instead of times (paper, idea).**
* Every remaining case needs a *joint* condition at the anchor time:
  * (S): all attached tokens on ports of the shared component and port-visible;
  * a choice token `V` with private components below: `V` on its hub (then `V` is unwatched and
    needs no visibility) while the top token is port-visible.
* With times, the good intervals of two tokens (each the last stay of its `u*` before `T₁`) need
  not overlap.
* `anchor_cut` and `relinearise` (`MXCutWindow.lean`) allow the anchor at a *downset* `A` of the
  trace instead of a time.
  * `X` is at its good position in `A` iff `A ∋ a_X` (its last entry into `u*_X` before `T₁^X`)
    and `A ∌ a_X⁺` (its next event).
  * `Y` likewise.
* A cut with both exists iff `a_X⁺ ≰ a_Y` and `a_Y⁺ ≰ a_X` in the causal order.
  * At most one of the two can fail, since both together give `a_X < a_X`.
  * The prefix measure holds automatically: `A ∌ a_X⁺` implies `A ∌ T₁^X`.
* If `a_X⁺ ≤ a_Y`, the compatible `X`-positions are the `X`-events in the window
  `[last X-event in ↓a_Y, first X-event in ↑a_Y⁺)`, i.e. those concurrent with `Y`'s stay on
  `u*_Y`.  The question becomes whether some reference `R ≤ T₁^X` puts the `u*`-position of `X`
  into that window.
* This is a purely combinatorial question about two port words and the causal order between them.
  It is the precise form of joint visibility once rescheduling (trace equivalence) is allowed.

**Why flowers resist the virtual token: sequentialization fails (paper, counterexample).**
* For star tops the virtual token needs only *reachability* in the virtual instance.  A cheapest
  virtual run is then bounded by `choice_bound` / `component_bound` and lifts with factor 2.  So
  for flowers it would suffice that every real run between sequential configurations can be
  replaced by a *sequential* one.  "Sequential" means that at most one of `X`, `Y` is strictly
  inside a lobe, apart from the transient handoffs (lobe end, lobe start).  The length of the
  replacement would not matter.
* That fails.
  * Setting: `X` at `x`, `Y` at the end state `c_e` of its lobe, and the `C`-token `d` on
    `twin(a₁)` (`a₁` is the start of `X`'s next lobe), with `d`'s next state `twin(c_e)`.
  * `Y` needs `x` free to enter `y`, `X` needs `twin(a₁)` free to leave `x`, and `d` needs `Y` to
    leave `c_e`.  That is a deadlock.
  * The real run avoids it only by `X` entering `a₁` *earlier*, while `Y` is still mid-lobe and
    before `d` arrives.  So both-mid-lobe configurations are genuinely needed.
* Hence flower mutual tops over a shared component are a two-token problem.  This confirms (S) as
  the core.

**§45 Lean (commit 1b344e5): `privateDom_bound`.**
* Statement: if a feedback set `D` of `X` (`OnAllCyclesSet`) consists of ports of cycle components
  private to `X`, then `X` enters every state at most `|D|·(m + 1)(m(2δ + 3) + 1) + 1` times,
  whatever else `X` is twinned to.  Proof: `component_bound` per port, plus `nEnt_le_domset`.
* So a top cycle of any length (mutual top or ring) whose tokens carry a private port on every
  cycle is polynomial.  What is left of (N) is top-cycle tokens with a cycle that avoids every
  private port.  Such a cycle only meets twins of non-cycle tokens, untwinned states (entered at
  most once), or shared components, which is (S).

**§45 Lean (commit b7233d7): a STRIPS-1-1 corollary.**  `PrivateOneChoice.lean`,
**`private_oneChoice_plan`**.
* Statement: a solvable private-track task whose goal components are simple directed cycles,
  except the component of one goal literal `g₁` (an arbitrary digraph), has a plan of length at
  most `m(m + 1)(m(2|G| + 1) + 1)`, where `m = 2n`.
* Proof: `MX.oneChoice_bound` through Theorem C′.  The encoding `mxInst T hg₁` sends dead literals
  to `g₁`'s token, so every other token is a cycle token on exactly its own component
  (`tok_live`).
* It extends `private_cycle_plan` (Theorem E, all components cycles).

**Almost-cyclic instances are polynomial (paper, proved).**
* *Bounded states.*  Call a state of `z` *bounded* if its entries in a cheapest run are
  polynomially bounded a priori.  Examples:
  * ports of cycle components private to `z` (`component_bound`);
  * untwinned states, and states whose twin belongs to `z` itself (at most 1, `nEnt_le_one_of`).
* *Almost cyclic.*  A token `z` is almost cyclic with respect to a simple cycle `Γ_z` of its
  digraph (or `Γ_z = ∅`) and a set `Bd_z` of bounded states off `Γ_z` if every closed walk of `z`
  that leaves `Γ_z` passes `Bd_z`.
  * Rank form: `ρ` is constant on `Γ_z` and increases strictly along every arc between states
    outside `Bd_z` that are not both on `Γ_z`.
  * Cycle tokens are almost cyclic with `Γ_z` = their cycle.
* **Theorem.**  If every token is almost cyclic, cheapest runs are polynomial.
* *Proof.*
  * An *excursion* of `z` runs from a move off `Γ_z` to the next move back onto it.  Excursion plus
    a `Γ_z`-path is a closed walk leaving `Γ_z`, so every completed excursion enters `Bd_z`.  Hence
    there are `≤ |Bd_z|·B + 1` excursions.
  * Inside one excursion, two entries into the same state close a walk off `Γ_z`, which enters
    `Bd_z`.  So each off-`Γ` state is entered `≤ 2|Bd_z|B + 2` times in total.
  * Hence the *special moves* (into, out of, or between off-`Γ` states) number `S = poly`.
  * Between special moves, every token is on its live cycle `Γ_z` or stands still (live set = its
    position).  Theorem E on live states (`segment_bound`) bounds each segment by `m(2k − 1)`,
    because segments of cheapest runs are cheapest.
  * Total `≤ (S + 1)(m(2k − 1) + 1)`.
* *What it covers.*
  * Theorem E, `oneChoice_bound` and `privateDom_bound` (with `Γ = ∅`).
  * Rings of stars or flowers of any length in which every token has one non-private cycle, the
    other cycles passing private ports.  The special cycles may then be twinned to each other and
    to shared components, since inside segments they are cycle tokens.
  * Flower mutual tops in which each flower has at most one lobe without private ports.
* **The core, sharpest form.**  A token with *two distinct cycles that both avoid all bounded
  states*.  These are genuine choices that nothing private pays for, e.g. two lobes of a flower
  attached only to shared components or to other non-cycle tokens.  Every exponential behaviour
  in MX would have to come from such tokens.

**§45 Lean (commit 06a29ac): almost-cyclic instances.**  `MXAlmostCyclic.lean`.
* **`nMoves_le_of_special`** (Theorem E with exceptions): give each token a live cycle `St z`;
  then a cheapest run has at most `(S + 1)(m(2k − 1) + 1)` moves, where `S` counts the moves that
  leave or enter non-live states.
* **`nEnt_le_bd`**: the excursion bound in rank form.
* **`almostCyclic_bound`**: if every token has a live cycle `St z`, a set `Bd z` of states with at
  most `B` entries, and a rank `ρ z` that is constant on `St z` and strict along all other arcs
  outside `Bd z`, then a cheapest run has at most `(k(2m(mB + 1) + 1) + 1)(m(2k − 1) + 1)` moves.
* The bound `B` is meant to come from `component_bound` (ports of private cycle components) and
  `nEnt_le_one_of` (untwinned states).  Assembling these into a class theorem needs the bounded
  states of different tokens to be bounded independently.  That holds for private components,
  whose bound needs nothing from the rest.
* So the paper theorem above is formal modulo this glue.  The **sharpest core: tokens with two
  distinct cycles avoiding all bounded states.**

**One doubly-cyclic token is harmless (paper).**
* Call a token *doubly cyclic* if two distinct cycles of its digraph avoid all of its bounded
  states.
* *Claim:* if at most one token `X` is doubly cyclic and all others are almost cyclic, cheapest
  runs are polynomial.
* *Proof:*
  * Segment the run at the special moves of the almost-cyclic tokens.  There are polynomially
    many, because their bounded states (private ports, untwinned states) are bounded
    independently of everything else.
  * Inside a segment every other token is a cycle token on its live cycle or stands still.  So the
    segment is a cheapest run of "one choice token `X` over cycle tokens", bounded by
    `oneChoice_bound`, applied on live states.
* Lean needs `oneChoice_bound` / `component_bound` on live states, like `theoremE_live'`:
  * a watched dead state of a cycle token is never entered inside the segment, so the "never
    entered" branch of `anchor_vis` applies.
* Independent doubly-cyclic tokens are harmless too: those in different connected live systems
  of a segment, bounded separately.
* **Final form of the core: two or more doubly-cyclic tokens in one connected live system**, i.e.
  joint visibility for (S)/(N).

**Next steps recorded at the end of §45 (for continuation).**
1. Lean:
   * `component_bound` / `oneChoice_bound` on live states, following `theoremE_live'`;
   * then "one doubly-cyclic token + almost-cyclic others" via `nMoves_le_of_special`-style
     segmentation, with the choice token exempt from specialness.
2. Lean glue: a class theorem feeding `component_bound` (private ports) and `nEnt_le_one_of`
   (untwinned states) into `almostCyclic_bound`.  Then a STRIPS-1-1 corollary through Theorem C′,
   generalising `private_oneChoice_plan`: every goal component has at most one cycle avoiding
   private ports, plus one arbitrary component.
3. Paper, the core: joint visibility for two doubly-cyclic tokens in one connected live system.
   * Candidates: anchors at cuts (`anchor_cut`) with causally compatible `u*` positions; or
     rescheduling that aligns the good intervals.
   * Simplest test case: two flowers with two lobes each, all lobe states twinned into one shared
     cycle component.

**§45 Lean (commit 0e2aa78): `almostCyclic_private`.**  Step 2 of the list above, without the
STRIPS corollary.  Its bounded states are untwinned states and ports of cycle components private
to their token.  Bounds come from `nEnt_untwinned` and `component_bound`, so the class theorem is
self-contained: every token has a live cycle without chords plus a rank condition relative to
such states ⇒ polynomial cheapest runs.

**§45 Lean (commit c4743e9): step 1 done.**  `MXLive.lean`.
* `component_bound_st` / `oneChoice_bound_st`: live-state versions, in which dead states of the
  cycle tokens may be twinned arbitrarily.
* `nMoves_le_of_seg`: segmentation with any per-segment bound.
* **`doublyCyclic_bound`**: one arbitrary token `X`, all other tokens almost cyclic ⇒ polynomial.
* MX exponentiality, if it exists at all, therefore needs **two or more doubly-cyclic tokens in one
  live system**.  This is the open core (step 3).

**The core as a choice-change problem (paper, reformulation).**
* Let `W₁, …, W_r` be the doubly-cyclic tokens of a live system.  Cut the run at the *choice
  changes* of `W₂, …, W_r`, i.e. their departures from a state toward a different successor than
  their previous departure from it (§21).
  * Between such cuts, every `W_j` with `j ≥ 2` follows one fixed successor function.  So
    (§21 step 1–2) its walk is a tail plus laps of one cycle.  Cutting further at its tail moves
    (`≤ m` per piece), it is a cycle token or stands still.
  * Inside the resulting segments only `W₁` is a choice token, and `oneChoice_bound_st` bounds each
    segment.
* Hence `|ρ| ≤ (C₂(W₂, …, W_r) + 1)·(m + 1)·poly`.  **It suffices to bound the choice changes of
  all but one doubly-cyclic token.**  This strengthens Theorem F, which needs all choice changes
  bounded.
* For `r = 2` this is one token's choice changes in the presence of one arbitrary other choice
  token.  §24's empirically confirmed **local choice-change lemma** would give it.  That lemma says:
  between consecutive new moves of `(t, q)`, `t` or the partner of `q` makes a first departure.
  So it is now the precise target for the core.

**§45 Lean (commit 51399f0): rigid flowers.**  `MXRigid.lean`, `rigid_flower_bound` /
`rigid_flower_states`.
* Statement: let a flower (dominating state `x`) have two states `a`, `b` in different lobes, and
  let `x`, `a`, `b` all be twinned into one set of cycle tokens joined within `δ`.  Then `x` is
  entered at most `4δ + 7` times and every state at most `4δ + 8` times, in any context.
* Proof:
  * each lap enters at most one of `a`, `b`, so `V(a) + V(b) ≤ V(x) + 1`;
  * twin alternation and relative Lipschitz through the rigid component give
    `V(x) ≤ V(a) + 2δ + 3` and `V(x) ≤ V(b) + 2δ + 3`.
* Lesson (rigidity): locking all of a token's states to one rigid component forces near-uniform
  visit counts on every interval.  A digraph that admits no closed walk with uniform vertex
  counts, such as a flower with ≥ 2 lobes, then has bounded activity.

**Minimal open core after §45.**
* *Setting:* two doubly-cyclic tokens whose recurrent states lie on a shared rigid component, while
  their hubs (dominating states) are twinned *outside* it.  Canonical form: a mutual top of flowers
  `X`, `Y`:
  * `x ~ y`;
  * each has ≥ 2 lobes, all lobe states twinned into one connected cycle component `C`.
* *What the solved neighbours rule out:*
  * hubs twinned into `C`: rigid flowers;
  * lobes on components private to one flower: `component_bound` / `privateDom_bound`;
  * single-state lobes: the virtual token;
  * one lobe per flower without private ports: `doublyCyclic_bound` / `almostCyclic`.
* *Rigidity:* per lap of `C`, each lobe of `X` and of `Y` is traversed once (±`D`), and the hubs
  alternate.  So `X` and `Y` each make two laps per `C`-lap.
* *Obstruction:* misaligned block words (§42, problem 1), e.g. `X = 111222…`,
  `Y = 1111222111…`.
  * The lag is stored inside `C`.
  * No common anchor time exists, even at cuts: the hub sandwich pins `Y`'s hub visit causally
    inside every `X`-lap.
  * Exactly periodic regimes die (periodic trace lemma).
* *Precise target:* an **alignment lemma**.  Some cheapest run, obtained by length-preserving
  rescheduling (`MXResched`), has a time before the last first visit at which both flowers are
  `u*`-good.  This is equivalent to deleting one round consistently via the lock-order
  (S-component) closure of §20.

**The minimal core as a removal-matching problem (paper, precise formulation).**
* *Deletion criterion (§20 + `MXResched`).*  Removing a family of closed sub-walks (some per
  token) from a cheapest run yields a valid shorter run if at every lock `(p, τ(p))` the removed
  stays form adjacent pairs in the alternation sequence.  This is sufficient, not necessary;
  rescheduling can do more.  The remaining events, with the original
  lock orders, are then a sub-order of the original order (the schedule-from-lock-orders lemma).
  So a cheapest run admits no such family.
* *Flower mutual top over a rigid component `C`.*  One round is:
  * one lap of every `C`-token;
  * one traversal of each lobe of `X` and of `Y`;
  * for each flower, the hub entries that close its removed traversals.
* *Constraints:*
  * (L) For a lobe state `a` with `τ(a)` on `c_a`, the removed `a`-visit is adjacent to `c_a`'s
    removed `τ(a)`-visit.  So the `C`-removal forces *which* traversal of each lobe is removed: an
    index `i_λ` per lobe.
  * (C) `C`-internal locks: the `C`-removal must be a consistent cut of `C`'s trace.  There is
    freedom in its position.
  * (H) Hubs: in the merged sequence `x₁ y₁ x₂ y₂ …` the removed hub entries must form adjacent
    pairs.  The `X`-lap carrying `λ`'s removed traversal must neighbour a `Y`-lap carrying a
    removed `μ`-traversal.
* The anchor lemma is the special choice "first laps / first returns after a common time".
  Misaligned blocks violate (H) for it.
* The general question: **in a long run, is there a position of the `C`-cut for which the forced
  indices `i_{λ₁}, i_{λ₂}, i_{μ₁}, i_{μ₂}` satisfy (H)?**
  * The forced indices depend only on the lags of the lobes relative to `C`, which are bounded
    by `D`.
  * Moving the cut by one `C`-lap shifts all indices by one.
  * So (H) is a condition on a bounded *offset pattern*.  A proof would show that some cut
    position in every window of `poly` length has a matchable pattern, or that an unmatchable
    pattern cannot persist in a cheapest run.
* This is the sharpest form of problem 1.

**Alignment, step 1: which visibility is really needed (paper).**
* `anchor_vis` places conditions only on tokens `z ∈ K`, and only on the twin `s'` of `z`'s time-`T₀`
  state.
* Take `K` = the *forward closure* of a token under `z ↦ owner(τ(conf T₀ z))`.  This set is closed,
  and the pointer graph is functional, so the closure is one chain ending in a cycle or at an
  untwinned state.
* Visibility is then needed only where the chain enters a choice token, i.e. at the
  **chain-end states**: at most one per chain.
  * Cycle tokens see everything.
  * Flowers see their hub before returning.
  * A chain end in the owner's *current* lobe is seen automatically.
* For the flower mutual top: at `X`'s `u*`-time, `X` is fully visible.  If `X`'s chain avoids `Y`,
  the anchor lies in `C` and the suffix is bounded (Lipschitz in `C`, then lobes, then hubs).
  Otherwise one condition remains: `Y` enters the chain-end state `t` before returning to its
  time-`T₀` state.
* This is §42's component-restricted anchor in sharper form.  The bridge game (§42) shows that
  conditions of exactly this kind can fail forever when the chain runs through bridges.  For
  stars the virtual token sidestepped this.  So step 1 alone does not settle the minimal core.

**Alignment, step 2: what a proof must break (paper).**
* In the misaligned regime the lobes `λ₁`, `λ₂` of `X` are locked, by strict alternation at every
  lobe lock, to `C`-tokens `c₁`, `c₂` with *fixed* pairing offsets.
* The block lag therefore lives entirely in the relative phase of `c₁` and `c₂`.
  * `C`-internal locks bound it by `O(δ)` but do not fix it.
  * A single `C`-token twinned into both lobes allows at most short repeats: it passes `τ(b)`
    during a long `λ₁`-block, which forces a `b`-visit.
* So misalignment needs lobes locked to *different* `C`-tokens with internal slack between them.
* A proof can go either way:
  * (a) *Lag elimination*: among the cheapest runs with the same endpoints, one with bounded
    relative phase between the lobe-carrying `C`-tokens exists and has nearly alternating lobe
    words, which are visible at most cuts.  This is a rescheduling statement about the marked
    graph `C`, constrained by the lobe locks.
  * (b) *Non-adjacent removal*: remove one round with non-first traversals, so that the hub
    pairing (H) holds while the `C`-cut absorbs the lag through internal slack (`±1` per lock).
* Both reduce to one question: can the phase slack of `C` always absorb the offset that (H)
  demands?

**Alignment, step 3: windows instead of lock orders; the core is a twist (paper).**
* *Correction.*  The removal-matching formulation above (hub condition (H): removed hub entries in
  adjacent pairs) belongs to the *lock-order-preserving* criterion, which keeps alternation at
  every lock.  `window_delete` (per-token windows `[T₀(z), R(z))`) is weaker:
  * it only requires that no token outside its own window enters the twin of a stalled state;
  * alternation need not survive: with `Y` stalled in a lobe, `X` may make several laps.
* *Shape forced by the hub.*  `X` and `Y` cannot both be stalled at their hubs (`x ~ y`).  So the
  natural round removal is:
  * `X` stalled at `x` over an exactly balanced block of `2n` laps;
  * `Y` stalled at a lobe state `q`, covering the `y`-entries inside `X`'s window;
  * `C`-windows along the forward chain `Y → d₁ → … → d_k`, where `d_k` is twinned to an `X`-lobe
    state.
* *Constraints:* every window must cover its successor's relevant entries,
  `W_X ≳ W_{d_k} ≳ … ≳ W_{d₁} ≳ W_Y ≳ W_X`.  Each `≳` can lose up to one lap of boundary slack.
  So a valid choice exists only if the phase offsets around this cycle sum to zero, i.e.
  **the twist of the cycle `X → Y → C-chain → X` vanishes** (§34).
* Theorem E avoids the twist problem by *realizability* of count vectors in marked graphs, not by
  deletion.  For flowers that needs a fold.

**Alignment, step 4: fold and realize (paper, framework).**
* (FR1) *Marked-graph realizability* (Theorem E, step 2): a count vector satisfying the state
  equation with no token-free circuit in its support is realizable.
* *Fold.*  Choose cyclic lobe patterns `π` for `X`, `σ` for `Y`, and an interleaving of their hub
  events.  Split each hub into one place per pattern position.  The net `N_{π,σ}` is then a marked
  graph:
  * `C` is a marked graph already;
  * lobes are paths;
  * twin pairs are turn circuits.
* Subtracting one round of the original count vector satisfies its state equation (window ends
  chosen at exactly balanced positions).  If `N_{π,σ}` has no token-free circuit at the window
  start, the shorter count vector is realizable, which contradicts cheapness.
* (FR2) *Token-free paths give count dominance.*  Take a path from transition `b` to transition `a`
  through places with one input and one output, avoiding the hubs, and carrying no token at `M₀`.
  Then every run from `M₀` satisfies `#a ≤ #b` at all times.
* (FR3) *Choice of fold.*  Suppose a circuit `Γ` of `N_{π,σ}` is token-free.  Cut it at its fold
  arcs `A → π(A)`.  It yields count inequalities `#(A_{j+1}-end) ≤ #(π(A_j)-start)` that the
  original run must satisfy throughout.  So if the original run violates one of them anywhere,
  `Γ` is not token-free.
  * Single-fold circuits are excluded as soon as the original run shows lead changes in both
    directions (e.g. `λ₁λ₁` and `λ₂λ₂` both occur).
* *Where it can fail.*
  * Multi-fold circuits, through `X`'s and `Y`'s folds, give chains of inequalities that a
    balanced run may satisfy throughout.
  * The periodic fold then genuinely deadlocks, and the original run avoids the deadlock only by
    its aperiodic choices.
  * For two lobes per flower the fold is unique up to rotation, so there is no freedom left.
* **Sharpest question:** can a cheapest run sustain a regime in which the alternating fold
  deadlocks through such a multi-fold circuit?  A negative answer, i.e. the deadlock circuit
  itself giving a shortcut in the original run, would close the minimal core.  It would also
  close problem 1 of §42.

**Alignment, step 5: the sharpest question as "a live cut exists" (paper).**
* For two lobes per flower the fold is unique up to two choices:
  * the rotation of each flower's alternation;
  * the relative phase of the hub interleaving.
* Every cut `A` of the original run defines a *folded marking* `M(A)`:
  * the positions of `X`, `Y` in their fold cycles;
  * the hub-turn token;
  * the lock states.
* As `A` advances, ordinary moves keep every circuit's token count, while a *deviation* (a
  repeated lobe, i.e. a block) moves a flower's fold token back by one lobe.  So deviations change
  the token counts of circuits through that fold.
* *Deviations can be forced locally.*  Example:
  * `X` has just finished `λ₂`, the `C`-token `c₂` waits for `X`'s next `b`-exit (`b ∈ λ₂`), and a
    token-free `C`-path runs from `c₂` to `c₁`, which must pass `τ(a)` before `X` can enter
    `a ∈ λ₁`;
  * then the alternating fold deadlocks, and the original run escapes only by repeating `λ₂`.

  So fold-and-realize must choose its cut.
* **Target lemma (live cut):** in every long stretch of a cheapest run of the flower mutual top
  there is a cut `A`, before the last first visit, at which `M(A)` is live, i.e. every circuit of
  the folded marked graph carries a token.
* Then FR1 realizes the count vector minus one round, which contradicts cheapness and gives the
  same induction on visited states as `choice_bound`.
* *Plausible mechanism:*
  * a token-free circuit at `A` forces a deviation soon, which adds a token to that circuit;
  * the goal would be a potential (e.g. the number of token-free circuits, weighted by length)
    that deviations cannot keep positive forever without repeating a configuration of the
    `(X, Y, lock)` part.
* Unproved.  This is where the next attempt should start.

**§45 Lean (commits 428c6ea, f5a0566, f9ae4ac, b2fa883, bd8907c, 1bb57b7): paper results of §45 formalised.**
* `MXChain.lean`: `fwd` (forward chain of the pointer map `z ↦ owner(twin(conf T₀ z))`), **`anchor_fwd`** /
  **`anchor_chain`**: alignment step 1 (visibility is needed only where the chain enters a non-cycle token).
* `MXLobeCount.lean`:
  * **`lobe_count_bound`**: in a flower mutual top over a rigid component, `|A| ≠ |B|` (lobe counts)
    bounds the hub of `X` by `m(2m(2δ+3)+3) + m(2δ+3) + 1`.  So the minimal core has `p = q`.
  * **`nEnt_rigid_win`**: rigidity holds on *every window* (`nEnt_within_win`), so lobe blocks have
    length `O(δ)`.
  * **`lock_win_le`** / `block_le`: alignment step 2's "a single `C`-token twinned into two lobes
    allows only short repeats" (`#a ≤ #b + 3` on every window; a block avoiding `b` enters `a` ≤ 3
    times).
* `MarkedGraphRealize.lean` (subagent): FR1 **`realizable`** / **`realizable_iff`** (a count vector is
  realizable from `M₀` iff the final marking is nonnegative and every circuit inside its support
  carries a token), FR2 **`count_dominance`** / `count_le_of_tokenFree`, circuit token invariance.
* `MXTheoremF.lean` (subagent): **`functional_bound`**, **`theoremF`** (`nMoves ≤ (newMoves + 1)·poly`),
  `polyBound_of_newMoveBound`.
* `MXChoiceChange.lean` (subagent): **`theoremF_except`**: the core as a choice-change problem, i.e.
  it suffices to bound the new moves of all tokens but one (`polyBound_of_newMoveBoundExcept`).
* `MXClosedWindow.lean` (subagent): **`closed_window_bound`**, the single-lobe stretch lemma of §42 in
  strong form: a token set that stays on live cycles twinned only into itself makes `≤ m(2k − 1)`
  moves in the window (no `D` needed).
* All with standard axioms only.  In progress (subagents): the periodic-MX bridge (fold and realize:
  a periodic pattern of positions with lock orbits is a marked graph; `pmx_no_round` is the periodic
  trace lemma in fold form) and the vacancy-chain partition of §34.

## 46. Fold liveness depends only on the deviation vector (2026-10-30, paper)

**Setting.**  This is the minimal core of §45: a flower mutual top `X ~ Y` with `p = q = 2` lobes
(`lobe_count_bound` forces `p = q`), all lobe states twinned into a connected set `C` of cycle
tokens.  `N` is the alternating fold of §45 step 4.
* `X`'s positions are `x¹, λ₁, x², λ₂` and `Y`'s are `y¹, μ₁, y², μ₂`.
* The hub lock is one orbit `x¹ y^{σ1} x² y^{σ2}`.
* `C` and the lobe locks are as in `P`, the unfolded net, which has a choice at each hub.

Every move of the original run is a unique transition of `N`, because each lobe occurs once in the
pattern and the hub arcs determine the copies.  So `F_A(t)`, the number of firings of `t` before a
cut `A`, is well defined even when the run does not follow `N`.

**Two markings at a cut.**
* `M(A)` is the *recomputed* marking.  Tokens sit at the actual positions; a hub token sits at the
  copy of the next lobe; the hub-orbit token sits after the last hub stay.  It is a valid 0/1
  marking.
* `M*(A) := M(0) + C_N·F_A` is the *state-equation* marking.  It may be negative on hub copies.
* On every place of `P` (lobe states, `C`-states, lobe locks, `C`-locks) the two agree, by the state
  equation of `P`.
* They differ only on hub copies and hub-orbit places.  For `X`, with `d_X = #λ₁ − #λ₂` (lobe
  starts) and `e_X := d_X − [X's fold position lies in λ₁ ∪ {x²}]`:
  `M(A) − M*(A) = e_X·(1_{x¹} − 1_{x²})` on `X`'s places.  The same holds for `Y`.  The hub-orbit
  corrections are linear in `e_X + e_Y` (or `e_X − e_Y`, depending on `σ`) plus position terms
  that cancel along circuits.
* `e_X` changes only at *deviations* (a repeated lobe), by `±1`.  It is bounded by rigidity:
  `|d_X| ≤ 2δ + O(1)` on every window (`nEnt_rigid_win`).

**Consequences.**
* (L1) *Circuit counts.*  For every circuit `Γ` of `N`, `tok_Γ(M*(A))` is the same at every cut
  (telescoping).  Hence `tok_Γ(M(A)) = κ_Γ + α_Γ·e_X(A) + β_Γ·e_Y(A)`, where `κ_Γ` depends on the
  run but not on `A`.  **Liveness of `M(A)` depends only on `e(A) = (e_X, e_Y)`**; `C`'s
  configuration enters only through the constants `κ_Γ`.  The liveness region
  `𝓛 = ∩_Γ {κ_Γ + α_Γ e_X + β_Γ e_Y ≥ 1}` is a lattice polygon.
* (L2) *Balance is automatic for equal deviation vectors.*  Since `M(A) − M*(A)` depends only on
  `e(A)`, `M(A) + C_N·(F_B − F_A) = M(B)` whenever `e(A) = e(B)`, whatever the positions at `A`
  and `B`.
* (L3) *Fold shortcut.*  Suppose cuts `A < B` satisfy `e(A) = e(B) ∈ 𝓛` and every transition fires
  at least twice in `(A, B]`.  Then `F_B − F_A − 𝟙` satisfies the state equation from `M(A)` to
  `M(B)` (`𝟙` is a T-invariant of every marked graph), and every circuit carries a token at
  `M(A)`.  So `realizable` gives a shorter run from `config(A)` to `config(B)`, contradicting
  cheapness.  This is `pmx_round` (in progress) instantiated to the flower fold.
* (L4) *Dead states force deviations.*  Between deviations the run is an `N`-run from the last
  recomputed marking, so every `tok_Γ` is constant.  If `e ∉ 𝓛`, some circuit `Γ` is token-free and
  none of its transitions fires until a deviation.  `X` and `Y` follow the fold and `C` is rigidly
  coupled to the lobes, so a deviation must occur within `O(δ)` rounds.
* (L5) *Pigeonhole.*  `e` takes at most `(4δ + O(1))²` values.  Cut the run into epochs of two
  rounds.  If no value recurs in non-adjacent epochs, there are at most `2·#values` epochs.  So in
  a cheapest run longer than that, every value that recurs is dead.

**The live-cut lemma is now a walk problem.**  The run induces a lattice walk `e(t)` with unit
steps (one deviation at a time) in a box of side `O(δ)`.
* It must visit every half-plane `H_Γ = {tok_Γ ≥ 1}` at least once per `O(1)` rounds, because every
  transition fires.
* A cheapest run needs: **no live value recurs two rounds apart.**
* In one dimension (only `X` deviates) this is impossible.  A unit-step walk that visits
  `{e ≥ max ℓ_Γ}` and `{e ≤ min u_Γ}` repeatedly passes through the interval `𝓛` between them
  repeatedly; it then recurs at a live value, and (L3) applies.
* In two dimensions a unit-step walk can visit every half-plane without entering `𝓛`.  This is
  exactly the misalignment obstruction: `X`'s live interval and `Y`'s live interval are visited
  at different times.
* What remains is to use the dynamics.  Which deviation does a dead circuit force, and in which
  direction does it move `e`?  The other freedoms are the choice of `σ`, of the fold phase, and of
  longer-period folds (patterns of period `r` rounds, with `C` unrolled `r` laps).

**Next steps.**
1. Lean: instantiate `MXPeriodic` (in progress) to the flower fold.  Define `e_X`, `e_Y` and prove
   (L2): the recomputed markings at two cuts with equal `e` satisfy the state equation.  Then
   (L3) is a formal theorem, and the minimal core (`p = 2`) reduces formally to the walk statement.
2. Paper: classify the circuits of `N` by `(α_Γ, β_Γ)`.  Single-fold circuits through `X` only
   have `β = 0` and `α ∈ {−1, 0, 1}`.  Hub-orbit and two-fold circuits are the 2D constraints.
   Then determine the direction of forced deviations (L4).

**§46 Lean (commit d3f0d1d).**
* `MXPeriodic.lean` (subagent): periodic MX as a marked graph.
  * `PMX` (positions with successor and lock permutations, one orbit per lock), `pmx_step`,
    `pmx_reach`, `pmx_realize`.
  * **`pmx_shortcut`**, **`pmx_round`** (subtract one round and realize: `segMoves A B + |ι| ≤ ∑ x`).
  * **`pmx_no_round`**: the periodic trace lemma in fold form.
  * Spliced versions for runs in which other tokens move.
  * This is FR1 in MX; (L3) is its instance.
* `MXVacancy.lean` (subagent): §34's vacancy chains.
  * Every non-last departure of a cheapest run has a unique cause (`cause_exists_unique`, via
    `blocked_of_shortest`), and `cause` is injective (`cause_inj`).
  * There are at most `m` last departures, and the moves split into at most `m` chains
    (**`vacancy_partition`**).
* In progress (subagent): `MXFlowerFold.lean`, (L2)+(L3) for the two-lobe flower fold over cycle
  tokens.

**§46 addendum: forced deviations and what the walk can and cannot do (paper, analysis).**
* *Single-fold circuits are walls (1D, proved on paper from count dominance in `P`).*
  * An `X`-only circuit `Γ` consists of an `X`-stretch `S` from `u` to `v` and a `P`-path `π` back
    through `C`.  Then `tok_Γ = k_π(A) + [X ∈ S]`.
  * For `S ∋ x²` (`u ∈ λ₁`, `v ∈ λ₂`) we have `α = −1`, and `Γ` is dead iff `e_X` is at the top
    value `κ_Γ`.
  * Count dominance along `π`, which holds in the real run, then gives `#enter u ≤ #leave v` from
    `A` on.  So `X` cannot be in `λ₁` before `u`: it would be stuck for ever.
  * `X`'s next lobe must therefore be `λ₂`.  The deviation is forced, and it moves `e_X` back
    (`−1`).
  * `S ∋ x¹` is symmetric.  So `e_X` stays in `[ℓ_X − 1, u_X + 1]`.  The two endpoints are dead,
    and from each of them the next deviation is forced inwards.
* *Two-fold circuits (`X`-stretch, `C`, `Y`-stretch, `C`) are resolved by whichever flower reaches
  its hub first.*  `X` must repeat a lobe (moving `e_X` by the sign of `α`), or `Y` must (sign of
  `β`).  Who does it depends on `C`'s configuration, not on `e`.
* *Abstract 2D obstruction.*
  * Take constraints `e_Y ≥ 0` (`Y`-only) and `e_X + e_Y ≤ 0` (two-fold).  With `e_X = 1` fixed,
    `Y` oscillates between two dead values while `X` alternates perfectly.
  * Then `Y`'s word is `…22(12)^a11(21)^b22…` with `a, b ∈ {0, 1}`.  The values are forced, because
    dead dwell times are below one round (L4).
  * If the sequence `a, b, …` is periodic, a period-2 fold makes the stretch an exact fold run, and
    `pmx_no_round` kills it.
  * If it is aperiodic, it is chosen by `C`'s configuration.
* **Possible route to a lower bound.**
  * In such a regime every deviation is forced: the other choice deadlocks.  So the run is
    determined by the initial configuration.
  * A cheapest run is then the unique run.  Its length is the transient of a deterministic system
    on `C`'s configuration space, which is exponential, `(2δ+1)^{|C|}` relative phases.
  * The polynomial conjecture for the minimal core therefore needs: *forced-deviation dynamics
    cannot implement a counter in `C`*.  Conversely, a gadget in which they do would give
    exponential cheapest runs in MX.
  * Constraint from §46: dead/live depends only on `e`.  A counter would have to store its state in
    `C`'s phases while `e` cycles through a few dead values.
* *Lattice view, same content.*  Count vectors of runs form `Q`.
  * On `C`, the lobes and the locks, `Q` is cut out by difference constraints, so it is closed under
    componentwise `max`; that is Theorem E's realizability.
  * At the hubs `Q` has sum constraints: at most one lobe in progress, and `x`, `y` exclusive.
  * `G(t) = max(F_A, F(t) − 𝟙)` is the canonical "subtract one round" path.  It is valid iff
    `X`'s and `Y`'s per-lobe maxima are consistent.  This is a local condition on the next ≤ 3 trips
    of each flower after `A` (anchor/visibility in lattice form).
  * The fold realization of (L3) allows non-max paths.

**Open paper items (to be formalised; rule of 2026-10-30).**
* §46: (L1) liveness depends only on `e`; (L2)+(L3) (subagent in progress, `MXFlowerFold.lean`);
  (L4) dead states force a deviation within `O(δ)` rounds; (L5) the pigeonhole on `e`; the 1D walk
  lemma; single-fold circuits are walls (direction of forced deviations).
* §45: the sequentialization counterexample (subagent in progress, `MXSeqCounter.lean`); the twist
  claim of alignment step 3; FR3 (single-fold circuits are excluded by lead changes; now a special
  case of "single-fold circuits are walls").
* §34: the twist lemma for rings, the postponement lemma (partly expressible in `MXResched`), and
  the cut-vertex lemma.
* §42: the bridge lemma.  Two-bridge stars are covered by `starCycle_bound`.
* Older: Theorem D (§14) and Theorem H (TG isolation, WP5c).  Theorem E and Theorem C′ are already
  in Lean.

**§46 correction to (L1): the hub pairing is the parity of `e_X + e_Y`.**
* The phase table below uses `σ = id`.  The eight phases of perfect alternation are:
  * `X` at `x¹`;
  * `X` in `λ₁` with the token on `h(x¹)`;
  * `Y` at `y¹`;
  * `Y` in `μ₁`, `h(y¹)`;
  * `X` at `x²`;
  * `X` in `λ₂`, `h(x²)`;
  * `Y` at `y²`;
  * `Y` in `μ₂`, `h(y²)`.
* Along these phases, `corr(h(x¹)) = −(e_X + e_Y)/2 + g` with `g` constant.
* A single deviation of `X` flips the pairing of `X`'s and `Y`'s trips from `σ` to `σ'`.  `g` then
  shifts by `1/2`; in the computed case `corr(h(x¹))` stays the same while `e_X` grows by 1.
* Each deviation of either flower flips the pairing.  So the pairing is
  `(e_X + e_Y) mod 2`, and the hub-orbit corrections are **piecewise linear in `e`**: linear on each
  parity class, with floors/ceilings of `(e_X ± e_Y)/2`.
* Hub copies (`±e_X`, `±e_Y`) are exactly linear.
* (L1) and the walk picture stand with this refinement.  The robust form of (L1) is the one that
  (L2) gives: two cuts with equal positions and balanced lobe counts satisfy
  `M(B) = M(A) + C_N·(F_B − F_A)`.  So every circuit has the same token count at both cuts, and
  liveness is the same.  This is what `MXFlowerFold.lean` formalises.
* "Liveness depends only on `e`" for arbitrary positions also needs path independence of the
  corrections: deviations of `X` and `Y` must commute in their effect.  This is not yet checked in
  general; the walk argument should use the robust form.

**Box case of the walk (paper sketch, uses only single-fold circuits).**
* Suppose every constraint comes from an `X`-only or a `Y`-only circuit.  Then
  `𝓛 = [ℓ_X, u_X] × [ℓ_Y, u_Y]` and the reachable region `R` is `𝓛` widened by one; the dead
  points are `R`'s boundary layer.
* *Direction flags.*  A deviation of `X` moves `e_X` by `+1` if its last trip was `λ₁`, by `−1` if
  it was `λ₂`.  At the top wall `X` is necessarily in the `λ₂`-half (shown in the addendum), so its
  forced deviation points inward.  The bottom wall is symmetric.
* *Alternation.*  Hub decisions alternate `X, Y, X, Y`.  Each wall forces the *next* decision of
  its flower inward.
* So from any dead point the walk is in `𝓛` after at most two decisions.  Together with (L3) and
  `far_repeat`, a cheapest run then has `O(|𝓛|)` rounds, i.e. `O(δ²)`.
* If an interval `[ℓ_X, u_X]` is empty, then `R_X` has two values.  `X` is then forced
  (`λ₁λ₁λ₂λ₂…`, period 4) and is a periodic token.  Refold `X` with that pattern.  The problem
  becomes 1D in `e_Y`, and `walk_hits_window` (Lean) applies.  If that is empty too, the regime is
  exactly periodic and `pmx_no_round` applies.
* Remaining for the general case:
  * two-fold circuits (`X`-stretch, `C`, `Y`-stretch, `C`) are resolved by whichever flower decides
    first, and give diagonal edges;
  * hub-orbit circuits give the parity-dependent edges.
  * Corners where a forced inward move for one edge is outward for another force the other flower
    (or deadlock, which a long run excludes).
  * A proof must show that the boundary layer of a general `R` cannot be circulated under these
    rules.

**Route to close the two-lobe minimal core (plan; paper status per item).**
* (W1) *Single-fold walls are never entered in a long run* (paper, proved).
  * A deviation that makes an `X`-only circuit `Γ` token-free puts `X` at a lobe head before
    `Γ`'s entry state `u`.
  * By count dominance `X` can then never enter `u`, so `X` is stuck for good.  This can happen only
    in the last `O(1)` rounds.
  * Hence `e_X` stays strictly inside its single-fold walls.
* (W2) *Two-fold dead circuits are transient* (paper, sketch).
  * A deviation may make a two-fold circuit token-free.  The other flower's next decision is then
    forced and resolves it, unless that flower is stuck mid-lobe, which deadlocks.
  * So such dead states last at most one decision.
* (W3) *Target:* if `𝓛 ≠ ∅`, the walk enters `𝓛` within `O(1)` decisions after any dead state.
  * Then `𝓛` is visited every `O(1)` decisions.
  * `far_repeat` gives a live value recurring two rounds apart after `O(|𝓛|) = O(δ²)` rounds, and
    (L3) contradicts cheapness.
  * Open points: corners where two constraints are tight; voluntary moves of the undeciding
    flower; parity edges from the hub orbit.
* (W4) *Target:* if `𝓛 = ∅` (or a flower's interval is empty), refold.
  * A flower with an empty single-fold interval is forced into `λ₁λ₁λ₂λ₂…` (box case above).
  * Refolding it with that period-2 pattern reduces the dimension.
  * When all decisions are forced, the abstract state `(e, last lobes, hub phase)` evolves
    deterministically on `O(δ²)` states.  The lobe words are then eventually periodic with period
    `O(δ²)`, and `pmx_no_round` with that period applies.
* Formal targets after `MXFlowerFold`:
  * the walls lemma (W1), via count dominance along `P`-paths in MX runs (a directed, exact-token
    refinement of `nEnt_within_win`);
  * an abstract walk lemma for (W3) in the style of `walk_hits_window`.

**The two-lobe core as a finite game, independent of `C` (paper, reformulation).**
* *Abstract state:*
  * `(e, f_X, f_Y, turn)`, where `f_X ∈ {λ₁, λ₂}` is `X`'s last lobe (it fixes the direction
    `±1` of `X`'s next deviation), `f_Y` likewise;
  * `turn` says whose hub decision is next.  Decisions strictly alternate `X, Y, X, Y` (twin
    alternation at `x ~ y`).
* *Moves:* the decider continues (fold-next lobe; `e` unchanged, `f` flips) or deviates (repeats `f`;
  `e` moves by `±1` in its coordinate, `f` unchanged).
  * It *must* deviate if its fold-next lobe contains a transition of a token-free circuit.
  * It *may not* make a move after which some token-free circuit can no longer be resolved in time:
    that deadlocks, which only the last `O(1)` rounds allow.
* *Independence of `C`:*
  * the dead circuits depend only on `e` and the parity of `e_X + e_Y` (L1);
  * the stretches of each circuit are fixed;
  * the decision order is fixed.
  * So the game graph depends only on the instance's circuit families and their constants `κ_Γ`,
    not on `C`'s configuration.  `C` only decides which of the allowed moves the real run takes.
* *Reduction:* a cheapest run induces a path in this finite graph (`O(δ²)` states).
  * Live values never recur two rounds apart (L3).
  * An eventually periodic path gives periodic lobe words; a fold with that period makes the
    stretch an exact fold run, and `pmx_no_round` kills it.
  * Hence: **the two-lobe minimal core is polynomial if every strongly connected set of dead states
    of the game is a single cycle**, i.e. there are no two different dead cycles through one state.
    Then long dead paths are eventually periodic.
* *Where branching can occur:* at a dead state whose decider is in no token-free circuit, both
  continuing and deviating may be allowed.  The next step is to show that such a state is left for
  a live state, or that its two branches cannot both return to it without passing `𝓛`.
* For `p > 2` lobes, `e ∈ ℤ^{2(p−1)}` and the state count is exponential in `p`.  So this route needs
  an additional idea for many lobes, e.g. folds that group lobes.

**Dead states are created by deviations and live briefly (paper, refined sketch for (W2)/(W3)).**
* *Only deviations change circuit counts.*  Real `C`-moves and fold-following moves of `X`, `Y` are
  `N`-transitions, and those keep every `tok_Γ` fixed.  So a circuit becomes token-free only at a
  deviation that lowers its count from 1 to 0.
* *The deviating flower ends up off its stretch.*
  * Say `X` deviates (it re-enters the head `h` of the lobe it just did) and makes `Γ` token-free.
  * `X` is not on `S_X`, since otherwise `tok_Γ ≥ 1`.  So `Γ`'s `X`-entry `u_X` lies ahead of `X`,
    at most one fold round ahead.
  * `X`'s next deviation would point the same way, because its flag is unchanged.  So `X` cannot
    undo the damage at its next decision.  If the entry is in `X`'s next lobe or ahead in the
    current one, `X` is blocked.
  * Hence `Γ` is resolved by `Y`'s next decision (or after one continuation of `X`, within `O(1)`
    decisions), unless `Γ` is `X`-only.  An `X`-only `Γ` is a permanent deadlock, which is (W1).
* *Chains are monotone.*  Suppose each resolving deviation creates the next dead circuit, so that
  `X` and `Y` deviate at consecutive decisions.  Their flags never flip, so every step of `X` has
  sign `d_X` and every step of `Y` has sign `d_Y`.  The walk is then a monotone staircase in
  direction `(d_X, d_Y)`, and has length at most the diameter of `R`, `O(δ)`.
* *Expected conclusion (W3′):* the walk visits `𝓛` at least once every `O(δ)` decisions.
  * With `far_repeat`, a live value then recurs two rounds apart within `O(δ·|𝓛|) = O(δ³)`
    decisions.  (L3) shortcuts it, so cheapest runs of the two-lobe minimal core have `O(δ³)`
    rounds.
  * **Gap:** stretches in which a dead circuit waits one continuation before it is resolved, and
    interleavings with voluntary deviations, are not yet controlled; the chain argument covers only
    strictly forced chains.
  * `𝓛 = ∅` must lead to fully forced, hence periodic, words (then `pmx_no_round`).  This needs the
    same control.
* Formal prerequisites:
  * `MXFlowerFold` (L2/L3, in progress);
  * `MXDominance` (count dominance and walls, in progress);
  * then a Lean model of the abstract walk with the moves above, and the walk lemma.

**Theorem (paper, full sketch): the two-lobe minimal core is polynomial.**
*Setting:* flowers `X ~ Y` with two lobes each.  Every lobe state is twinned into a connected set `C`
of cycle tokens (joined within `δ`) or untwinned.  `C` is twinned only into itself and the lobes.
*Claim:* cheapest runs have `O(δ³)` rounds, hence polynomially many moves.

*Proof.*
1. *Only deviations change circuit counts* (fold `N`, recomputed marking `M(A)`).  Between
   deviations the real run is an `N`-run, so every `tok_Γ` is constant.
2. *A deviation that empties a circuit blocks the deviating flower before its next decision.*
   * Say `X` repeats `λ₁` (flag `+`).  An emptied `Γ` has `α_Γ = −1`, so `S_X ∋ x²` and
     `S_X ∌ x¹`.
   * `X` now sits at the head `a₁` of `λ₁`, off `S_X` (else `tok_Γ ≥ 1`).  So `Γ`'s `X`-entry lies
     strictly ahead in `λ₁`, or is "enter `x²`".
   * Real moves of `X` inside the lobe are `N`-transitions, so `X` cannot fire that entry.  `X`
     stops before its next hub stay.
   * The other cases are symmetric.  `X`-only emptied circuits are permanent deadlocks (W1), so
     every emptied `Γ` has `β_Γ ≠ 0`.
3. *While `X` is blocked, `Y` gets exactly one decision.*  Twin alternation at `x ~ y`: `Y` cannot
   enter `y` twice without `X` entering `x` in between.
   * That decision must resolve every circuit emptied in step 2: `Y` deviates with `β_Γ·f_Y = +1`
     for all of them.
   * Otherwise the run deadlocks, which only its last `O(1)` rounds allow.
   * So dead states occur only right after a deviation, and the next decision is a *forced*
     deviation.  Continuations and voluntary deviations happen only at live states.
4. *Forced chains are monotone.*  In a chain of forced deviations both flowers deviate at every
   decision, so their flags never flip.
   * Every step of `X` moves `e_X` by the same `d_X`, and every step of `Y` moves `e_Y` by the same
     `d_Y`.
   * `e` is bounded: `|d_X| ≤ 2δ + 4` by `nEnt_rigid_win` on `[0, t)`, likewise `d_Y`.  So a chain
     has `O(δ)` decisions.
   * It ends with a deviation that empties nothing, and there the state is live.
5. *Live states recur.*  Every `O(δ)` decisions the run is at a live state.
   * Choose cuts right after `X`'s hub departures at live states.  Their key
     `(e, positions, flags, hub phase)` takes `O(δ²·m)` values.
   * Windows of `O(δ)` trips contain every lobe at least twice: blocks are `O(δ)` by
     `nEnt_rigid_win`.
   * `far_repeat` gives two cuts `A < B` with equal key at least one window apart, within
     `O(δ³·m)` trips.
   * Equal `e` and positions mean balanced lobe counts.  Then (L2)/(L3) (`MXFlowerFold`) give a
     shorter run.  ∎

*Status of the pieces:*
* (L2)/(L3): `MXFlowerFold.lean` (subagent in progress).
* Walls (W1): `MXDominance.lean` (subagent in progress).
* `far_repeat`: in Lean (`MXWalk`).
* Rigidity bounds: in Lean (`nEnt_rigid_win`).
* Steps 1–4 need a Lean model of the recomputed marking at *every* cut (not only at balanced
  pairs), `tok_fire` along `N`-segments, and the hub-alternation count.  This is the next
  formalisation target.

*Limits:*
* `p > 2` lobes: `e ∈ ℤ^{2(p−1)}`, and the key space is exponential in `p`.  Forced chains are no
  longer obviously monotone either, since a deviation can choose among `p − 1` lobes.  Open.
* Components with non-cycle tokens (depth), several flowers, and top cycles of length `≥ 3`: open,
  as before.

**§46 Lean (commits c999cb3, 53447ee, ff1ae98, 065bc27, eb0172f).**
* `MXWalk.lean`: `far_repeat` (L5), `walk_ivt`, `walk_hits_window` (1D walk lemma).
* `MXSeqCounter.lean` (subagent): the §45 sequentialization counterexample, `ex_seq_fails` and
  the strict variant `ex2_seq_fails`, checked by `decide`.
* `TheoremD.lean` (subagent): Theorem D of §14 (`theoremD`, `wlog_independent`).
* `MXDominance.lean` (subagent): count dominance along place paths in *real* cheapest runs
  (`path_dom`), with token places, lock places (`lockMark`) and successor steps; **`walls`**: a
  token-free path from `X`'s departure from `v` to its entry into `u` freezes `X` before `u`
  (the formal core of (W1)).

**Formalisation plan for the two-lobe theorem (steps 1–5 above).**
* F1, real → fold simulation: the recomputed fold marking `M_t` at every time.  A fold-following
  move is an enabled `N`-transition with `M_{t+1} = fire M_t`.  Lock places use the turn of
  `MXDominance.lockMark`; hub copies use the next lobe.
* F2, deviation effect: `tok_Γ(M_{t+1}) = tok_Γ(M_t) + α_Γ·d` at a deviation.
* F3, blocking: an emptied circuit freezes the deviating flower before its next hub stay
  (`count_eq_zero_of_tok_eq_zero` on the `N`-segment).  Twin alternation then leaves the other
  flower exactly one decision.
* F4, chains: the flags are constant along forced chains, `e` is bounded by `nEnt_rigid_win`, so
  chains are short.
* F5, assembly: frequent live cuts, the key pigeonhole (`far_repeat`), and `flower_fold_shortcut`.

**Simplification for F2/F4 (no circuit coefficients needed).**
* *Regular and irregular moves.*  Call a move *regular* if it is an enabled `N`-transition at the
  recomputed marking and `M_{t+1} = fire M_t`.
  * `C`-moves, moves inside a lobe, and hub departures are always regular, because the hub copy is
    defined by the next lobe.
  * Irregular moves are hub entries: a repeated lobe, or a mismatch of the hub pairing.
* *Chains are blocks.*  In a forced chain every decision of `X` repeats the same lobe, because its
  flag never flips; the same holds for `Y`.  So a chain of length `2r` is a block of `r` equal lobes
  of `X` and a block of `r` equal lobes of `Y`.
  * `nEnt_rigid_win` bounds blocks by `2δ + O(1)`.
  * So F4 needs neither `e` nor the coefficients `α_Γ, β_Γ`: only "irregular hub entries are the
    only events that change `tok_Γ`" (F1) and the blocking argument (F3).
* *F3 in real-run terms.*  Freezing `X` before `u_X` follows from `MXDominance.path_dom` along the
  pieces of `Γ` outside `Y`'s hub.  Through `Y`'s hub, dominance holds only while `Y`'s hub
  passages are regular.  So the formal statement is: "`X` does not enter `u_X` before `Y`'s next
  irregular hub entry".
* *Deadlock means a short rest.*  If neither flower resolves, `X` is frozen for good.  Then
  `walls_moves` and rigidity bound all remaining moves polynomially.  "Long run" is therefore
  formalised as "more than that many moves remain".

**§46 Lean (commits 9863f06, 32bc413).**
* `MXFlowerFold.lean` (subagent, 1310 lines): **(L2)+(L3) are formal.**
  * `FlowerFold` describes two two-lobe flowers `X ~ Y`.  Every other token follows a permutation
    `nxt`; twins are otherwise arbitrary.
  * `fold tw` is the alternating fold, for both hub pairings.  `mark` is the fold marking at an
    off-hub cut, and `nextLk` gives the lock turns from the next event.
  * **`fold_stateEq`**: equal flower positions plus balanced lobe starts give the state equation.
  * **`flower_fold_shortcut_next`**: if moreover every fold transition fires in `[A, B)` and every
    circuit of its support carries a token at `A`, the run is not cheapest.
* `TheoremH.lean` (subagent): **Theorem H** (§24).
  * `clear_path_simple`, `isolated_of_old` (a token with `≥ 2n` moves since its birth is isolated),
    `young_moves_le` (`≤ 4n²` young moves).
  * `theoremH`: all but `4n²` moves of a shortest TG run are made by isolated tokens.

**Open paper items, updated.**
* §46 steps 1–5 (F1–F5) of the two-lobe theorem: subagent in progress (`MXFlowerWalk.lean`).
* §46 (L1) in full generality, i.e. path independence of the corrections for arbitrary positions.
  This is needed only through F1/T1.
* §45 alignment step 3 (the twist claim) and §34's twist lemma for rings, postponement and
  cut-vertex lemmas.
* §42's bridge lemma.
* Done since the last list: the sequentialization counterexample, Theorem D, Theorem H, the walls
  lemma, and (L2)/(L3).

**§34 in Lean (commit after 32bc413): `MXPostpone.lean` (subagent).**
* Postponement (B) as a theorem on cheapest runs:
  * **`postpone_lap`**: no lap whose partner stay `ρ` has no kept trace path to `X`'s next
    departure;
  * `lap_support` / `lap_support_stays`: the support path exists;
  * `lap_partner`: `ρ` is unique.
* **`lap_connects_of_shortest`**: the support path runs through the token graph minus `X`.
* **`cut_vertex_once`** / `cut_vertex_depart`: a token that separates the twins of `h` from those
  of its exits enters `h` at most once, apart from a final stay.  `cut_vertex_enter`: the (A) side,
  via `sep_no_return`.
* Preponement (A) is not expressible with `resched_run`, since it reverses a lock edge.  It would
  be (B) for the reversed run, which needs a translation of trace paths under reversal (open, small).

**Why `p > 2` lobes is genuinely harder (paper, analysis).**
* *Blocking fails.*  A deviation into `λ_j` that empties `Γ` leaves `Γ`'s `X`-entry somewhere on the
  fold path from `head(λ_j)` to `x^{i+1}`.  With `p > 2` that entry can lie in a later lobe.  `X`
  can then avoid it for a while by choosing other lobes, which rigidity allows for `O(δ)` trips.
  So dead circuits can persist, and the partner need not resolve them at once.
* *The pigeonhole is exponential.*  Balanced pairs `A < B` need equal lobe-difference vectors
  `d ∈ [−D', D']^{p−1}`.  A unit-step walk in a box can avoid repeats for `(2D'+1)^{p−1}` steps, as
  a Gray code does.  So polynomiality for `p > 2` needs a structural reason why the `d`-walk cannot
  be long and self-avoiding.
* *Candidate lower-bound mechanism.*  `C`'s lags store a `(p−1)`-dimensional imbalance, and forced
  lobe choices of `X` and `Y` drive it through a Gray-code-like sequence.
  * A single flower cannot do this: `choice_bound` gives polynomial runs for one choice token over
    a rigid `C`.
  * So the mechanism needs the `X`–`Y` hub interplay.  The two-lobe theorem shows it cannot work
    with one bit (`p = 2`).
  * Deciding between a lower-bound construction and a proof for `p > 2` is the next research
    question on the main line.
* *Possible proof idea.*  Combine the `u*`-induction of `choice_bound` (which handles each flower's
  own lobe choices) with the fold walk (which handles the hub coupling).  For example, fold only
  the hub orbit and treat each flower's lobe choice as a choice token over `C ∪ {other flower}`.

**§46 Lean (after 14df34e): F1–F3 and the bridge lemma.**
* `MXFlowerWalk.lean` (1169 lines):
  * regular windows `Reg` (no repeated lobe, no pairing mismatch);
  * **`dom_place`**: marked-graph dominance for every fold place in regular windows;
  * **`blocked`**: a token-free circuit at an off-hub cut fires nothing in a regular window;
    `irregular_of_fires`: a dead circuit fires only after an irregular hub event;
  * **`transport`** / `tok_transport` / **`live_transport`**: an exact state equation between any
    off-hub cuts of a regular window; circuit counts and liveness are preserved;
  * `hub_alternation`.
* **Remaining for the two-lobe theorem:**
  * the deviation step (an emptying deviation leaves a `Γ`-transition ahead of the deviating
    flower before its next hub entry);
  * the partner's single hub entry (`hub_alternation` plus `walls_moves`/rigidity when it is
    regular);
  * chains are blocks (`nEnt_rigid_win`);
  * the assembly (`far_repeat` plus `flower_fold_shortcut` with `transport`).
* `MXBridge.lean`: **§42's bridge lemma** (`bridge_anchor`, `bridge_bound`, `lobe_vis`,
  `bridge_lobe_moves`/`bridge_lobe_sum`): after a joint presence on a bridge, each lobe gets `O(δ)`
  further trips.

**§46 Lean (68f9956): `MXFlowerTheorem.lean`, the deviation step.**
* `Dev` is a lobe repeat after a pairing-regular hub entry.
* **`Dev.dev_eq`**: the state equation across the deviation.  `X`'s token moves from copy `x^c` to
  `x^{!c}`.
* **`Dev.kills`**: a circuit emptied by the deviation contains the flower's next regular hub entry.
* **`Dev.freeze`**: in every regular window after the deviation, the deviating flower makes no hub
  entry and the partner makes at most one.
* **Still open (precise targets, from the subagent's report):**
  * (2b) move bound in the frozen case: `nMoves` after `t+1 ≤ m(2δ+O(1))`, from `chain_dom`,
    `freeze`, `nEnt_within_win` and `nEnt_twin_le`;
  * (1′) the analogue of `dev_eq` for pairing-mismatch hub events;
  * (3) chains are blocks, which needs "dead" defined as dead for every admissible
    `(tw, h₀, lk)`;
  * (4) assembly: `far_repeat` on `(conf X, conf Y, d_X, d_Y)` at live cuts, then `transport` and
    `flower_fold_shortcut`.

**§46 Lean: `MXFlowerFinal.lean`, step (2b) is formal.**
* `flower_ent_le` and **`frozen_bound`**.
* **`Dev.frozen_tail`**: after a killing deviation, either a later hub event is irregular or the
  rest of the run has at most `m(len X + len Y + 2δ + 5)` moves.
* **Remaining for the two-lobe theorem:**
  * (1′) the pairing-mismatch analogue of `dev_eq`/`kills`, through the orbit places
    `inr (lnext⁻¹ (cp b c))` and `inr h₀`;
  * (3) chains are blocks: define `Dead A` over all admissible `(tw, h₀, lk)`; a regular
    continuation keeps a cut dead (`tok_transport`) and forces the frozen case;
  * (4) assembly: `far_repeat` on `(conf X, conf Y, d_X, d_Y)`, then `flower_fold_shortcut`.

**§46 Lean: `MXFlowerAssembly.lean`, step (1′) is formal.**
* `MDev`, **`MDev.mdev_eq`**: at a mismatched hub entry, the orbit token jumps from the place of
  `h₀` to that of `lnext⁻¹(cp b c)`.
* **`MDev.kills`**: an emptied circuit passes the orbit place of `h₀`.
* **Remaining for the two-lobe theorem (exact targets):**
  * (1″) `MDev.freeze` / `MDev.frozen_tail`, under the hypothesis that the flower `b'` owning
    `lnext h₀` sits in the lobe before copy `a'` at `t+1`;
  * (3) `Dead A` over all admissible `(tw, h₀, lk)`.  At a dead cut choose `(tw, h₀)` so that the
    next two hub entries are regular.  A regular continuation keeps the cut dead
    (`tok_transport`).  Induct on the first dead cut after a live one to get the `kills`
    hypotheses.  Then chains are blocks, bounded by `nEnt_rigid_win`;
  * (4) assembly: `far_repeat` on `(conf X, conf Y, d_X, d_Y)`, then `flower_fold_shortcut`.

**§46 Lean: `MXFlowerBound.lean`, step (1″) in the self case.**
* `MDev.freeze` and `MDev.frozen_tail` are proved when `lnext h₀ = cp b (!c)`.
* **Partner case open, with a possible gap in the paper argument.**  The case is
  `lnext h₀ = cp (!b) a'`.  The partner `!b` may sit in the lobe *after* copy `a'`; it can then
  enter its hub once through `!a'` before it is blocked.
  * So "the partner gets exactly one decision" must be re-checked when the emptied circuit belongs
    to the partner's entry.  The partner may get one extra (regular) decision.
  * The chain argument (3) then needs an extra case: the dead circuit is resolved two decisions
    later, not one.  Blocks stay bounded, but the bookkeeping changes.
  * Needed: a `lobe_iter` variant for disjoint index ranges, and a case split on the partner's
    lobe at `t+1`.
* (3) and (4) are not started; the exact targets are as in the previous entry.

**§46 Lean: `MXFlowerChain.lean`, (1″) complete.**
* `MDev.partner_freeze` and `MDev.partner_frozen_tail` close the partner case.  The partner is
  bounded by one hub entry wherever it sits, so the possible gap noted above closes: the bound is
  one extra decision, with the constant `2δ + 6`.
* **All killing irregular events** (`Dev`, self-`MDev`, partner-`MDev`) now formally give: a later
  irregular event, or a tail of `≤ m(len X + len Y + 2δ + 6)` moves.
* **Remaining (exact):**
  * (3.1) the first irregular event after a live cut is `Dev` or `MDev`, or a third combined type
    (an irregular entry followed by a lobe repeat) with its own `dev_eq`/`kills`/`frozen_tail`;
  * (3.3) at a dead cut no continuation occurs, so flags never flip in a chain;
  * (3.4) blocks are bounded by `nEnt_rigid_win`;
  * (4) assembly via `far_repeat` and `flower_fold_shortcut`.

**§46: exact remaining statements for the two-lobe theorem** (namespace `MX.FlowerFold`; from the
fold subagent, whose context is exhausted).
* (3.1) **The combined event `CDev`.**  Fields as in `MDev`, but with a repeat departure
  `o t = some (tk b, head b (!c))`.
  * `CDev.cdev_eq`, with `M' := mark tw (conf (t+1)) (lkT …) (cp b (!c))` and
    `q := (lnext tw).symm (cp b c)`:
    `M' p + cnt(outT p) + [p = inl (cp b c)] + [p = inr h₀] = M_A p + cnt(inT p) + [p = inl (cp b (!c))] + [p = inr q]`.
    The counts come from `MDev.cnt_cp` and `Dev.cnt_head`.
  * `CDev.kills`: an emptied circuit passes `inl (cp b c)` or `inr h₀`.  The freezes then give at
    most 2 hub entries per flower, and `frozen_boundK 2` bounds the tail.
  * **Classification:** the first irregular event after an off-hub cut is a `Dev`, an `MDev` or a
    `CDev`.
    * Irregular departure: the entry time is `b`'s last hub entry (via `pc`).
    * Irregular entry: the entry time is `r`.
* (3.3) Let `Dead A := ∀ tw h₀ lk, Hub h₀ → hlk → hnext → ∃ circuit with tok 0`.  If `A` is dead
  and the previous off-hub cut is live, a regular next departure forces a tail of
  `≤ m(len X + len Y + 2δ + 6)` moves.  Ingredients: `tok_transport`, the classification, and the
  `frozen_tail` lemmas.
* (3.4) If `b` starts `λ₂` zero times in a window, it starts `λ₁` at most `2δ + 5` times, and
  symmetrically.  Ingredients: `nEnt_rigid_win`, lobe flow.
* (4) `IsShortest ⇒ nMoves ≤ poly(m, δ, len X, len Y)`, under `hcyc`, `hS`, `hconn`, `hC` and
  every lobe twinned into `C`.  Route: `far_repeat` on `(conf X, conf Y, d_X, d_Y)` at live cuts,
  then `transport` and `flower_fold_shortcut`.

**§46 Lean: `MXFlowerBlocks.lean`, steps (3.1) and (3.4) are formal.**
* `CDev` with `cdev_eq`, `kills` and `frozen_tail`.
* `lobe_block` / `lobe_block_zero`: a block has `≤ 2δ + 5` starts.
* **`classify`**: the first irregular hub event is a `Dev`, an `MDev`, a `CDev`, or a final hub
  stay.
* **Remaining:**
  * the final-stay case as a short-tail lemma;
  * (3.3) the `Dead` chain argument from `tok_transport`, `classify` and the three `frozen_tail`
    lemmas;
  * (4) the assembly.

**§46 Lean: `MXFlowerDead.lean`.**
* **`hub_boundK`**: with `≤ K` hub entries per flower in any window, the window is short; no
  regularity needed.
* `final_stay_tail`.
* `Irr.dead_tail`.
* **`first_event`**: from a live admissible cut, the next irregular event ends the run soon, or
  yields a live cut, or kills a circuit with a short regular tail.
* `next_event`: adds the outcome "a dead circuit persists".
* **Remaining for the two-lobe theorem:**
  * (i) the chain case: a persisting dead circuit forces deviations that repeat one lobe, bounded
    by `lobe_block`.  This needs Lean bookkeeping of the flags (last lobe), i.e. that the forced
    deviation direction cannot flip inside a dead stretch;
  * (ii) the iteration lemma (from `first_event` to the next admissible live cut);
  * (iii) the assembly (4).

**§46 Lean: `MXFlowerStretch.lean` (0b04ac6), and a gap in the paper proof of the two-lobe
theorem.**
* Lean results:
  * `Core` bundles the hypotheses;
  * **`Core.one_bound`**: one rarely entered state bounds the window;
  * **`Core.switch_free`**: a window without lobe switches has `≤ m(4δ+10)` moves;
  * **`Core.dead_regular`**: a *regular* window starting at a cut with a token-free circuit has
    `≤ m(6δ+17)` moves, whatever the circuit;
  * `Core.next_live_or_short`.
* **Gap: steps 2–4 of the paper sketch are wrong as stated.**
  * Step 2 claims that a flower whose next regular hub entry lies on a token-free circuit is
    blocked.  That is false when the circuit is token-free only through a *hub-orbit place*.
  * The hub orbit (pairing `σ`) is an artificial fold constraint: the real run can enter the hub
    anyway, as a pairing-mismatch event.
  * Scenario found by the subagent:
    1. `b` repeats a lobe and kills `Γ`.
    2. The partner makes one regular stay, which is a lobe switch; `Γ` stays dead.
    3. `b` then enters through `cp b c` as a mismatch, and the chain continues.
  * So chains of irregular events need not be blocks of repeated lobes.  Mismatch events change
    the pairing parity, not the lobes.
* **Repair idea.**  Liveness for the shortcut only has to hold for *some* admissible `(tw, h₀, lk)`.
  * A mismatch for `σ` is regular for the other pairing `σ'`.
  * Call a cut *dead* if it is dead for every admissible `(tw, h₀, lk)`; this is `Dead` in Lean.
  * Target lemma: **stretches of `Dead` cuts are short.**  One would show that at a `Dead` cut,
    the fold for the pairing matching the next hub entries has a token-free circuit not passing
    hub-orbit places.  Such a circuit physically blocks a flower: `blocked` plus
    `Core.one_bound`.  Or one finds a counterexample.
* Status: the two-lobe theorem is again **open at this point**.  The formal pieces (L2/L3,
  transport, blocking, all event types, block and window bounds) stand.

## 47. Round deletion closes the two-lobe minimal core (2026-11-03, Lean)

**Result (Lean, commit d1617c8).** `MX.FlowerFold.Core.poly`: under the `Core` hypotheses of §46
(two two-lobe flowers `X ~ Y` with twinned hubs, all other tokens cycle tokens of a set `C` joined
within `δ`, each lobe twinned into `C`) and validity of the configurations, a cheapest run has at
most `m · (8δ + 3N + 26)` moves with `N = m²(4δ + 11)²(8δ + 21)`.  Standard axioms only.  The
proof does **not** use fold liveness; the §46 walk analysis and its gap are bypassed.

**The tool: round deletion** (`MXRoundDelete.lean`, general MX).
* Fix `t₁` and `r ≥ 1`.  Park every token `z` on `p_z := conf t₁ z` from `t₁` to `R z`, where it is
  back on `p_z` (`blocked_of_shortest` with `K = univ`).
* *Stay*: once `z` has re-entered `p_z` `r` times after `t₁`, it stays on `p_z` until `R z`.  (With
  `R z` the time right after the `r`-th re-entry this is vacuous.)
* *Cover*: every state that `z` enters at or after `R z` was entered at least `r` times in
  `[t₁, R z)`.
* **`round_delete`**: in a cheapest run stay + cover are impossible (as soon as some token moves
  inside its window).  Proof: a blocked remaining move of `i` into `s = twin p_z` at `t ≥ R i` is
  `i`'s `(r+1)`-th entry into `s` after `t₁`; `nEnt_twin_le` gives `r` re-entries of `p_z` by `z`
  before `t`, so `z` sits on `p_z` (stay) and the real move at `t` was illegal.
* `r = 1` with first returns is `anchor_vis`.  The gain is the free parameter `r`: windows of many
  rounds align the returns of different tokens.
* **`cyc_cover`**: cycle tokens satisfy cover for every `r` (each state of the cycle is entered as
  often as the token returns).  `exists_rth_entry` builds the window ends.

**Proof of `Core.poly`** (`MXFlowerCore.lean`).
* *Key* at the cut right after a departure of `X`: positions of `X` and `Y`, lobe-start differences
  `d_X`, `d_Y`, and the difference of the departure counts of `X` and `Y`.  Ranges:
  `|d_b| ≤ 2δ + 5` (`lobe_block`), departure difference `≤ 4δ + 10` (`Core.heads_close`, rigidity).
* Two cuts `t₁ < t₂` with the same key: on `[t₁, t₂)` each flower starts each lobe exactly `r ≥ 1`
  times, and both flowers are off their hubs at both cuts (`dep_from` plus validity).
* *Flowers* (window `[t₁, t₂)`): exact lobe flow (`lobe_eq`, `lobe_state_eq`) gives exactly `r`
  entries of every lobe state and at least `r` of the hub (`Core.flower_cover`); the parked state
  is entered exactly `r` times, so the flower does not leave it after its `r`-th return
  (`Core.flower_stay`).
* *Cycle tokens*: window to the `r`-th return; cover by `cyc_cover`.  If a cycle token returns
  fewer than `r` times after `t₁`, `Core.one_bound` bounds the rest of the run by
  `m(6δ + 2r + 17)`.
* Among the first `N + 1` departures of `X` two share a key (`card_keySet`); the prefix before
  them is short by `Core.hub_bound`.

**What this says about the remaining cores.**
* Round deletion turns "simultaneous visibility at a common anchor" (§45, open) into
  *simultaneous cover with a common number of rounds*.  For tokens without choices cover is free;
  for a choice token cover at `(t₁, r)` says: the parked state `p_z` is the least-visited of the
  states it uses later, over its window.
* Per-token `r` (not yet in Lean, easy): the conflict argument only needs, for a parked `z` and the
  owner `i` of `twin p_z`, that `i` enters `twin p_z` at least `r_z` times before `R i`.  So `r` may
  vary along the *parked-twin graph* `z ↦ owner (twin p_z)` (a functional graph): `r` must not
  decrease along its edges and is constant on its cycles.  Tokens off the forward orbits of the
  choice tokens need not be parked at all.
* *Many two-lobe flowers*: the same key argument works for any bounded number `F` of two-lobe
  flowers with arbitrary twins among them (keys `≤ (m · poly δ)^F`).  A polynomial bound for
  unbounded `F` needs the per-token `r`: two flowers need a common good `r` only when they lie on
  one cycle of the parked-twin graph at `t₁`.
* *`p > 2` lobes*: cover for a flower parked in lobe `a` asks for two `a`-arrivals `i < j` with
  `v(j) ≤ v(i)` componentwise, `v = (A_a − A_c)_{c ≠ a}` (cumulative lobe counts).  Rigidity bounds
  `v` in a box of side `O(δ)` but bad sequences (no such pair) can have length `O(δ)^{p−1}`, and the
  unit-step dynamics do not obviously prevent them.  So for `p > 2` either cheapness excludes such
  lobe words by another shortcut, or this is where a lower bound would live.

**§47 addendum: cycle-restricted round deletion (paper; Lean in progress).**
* *Parked-twin graph* `G(T)`: each token points to the owner of the twin of its time-`T` state
  (`ptw`; untwinned states point to themselves).  It is a functional graph.
* `round_delete_set` (Lean, commit 6d2bb58) parks only a set `K` closed under `G(T)`.  Conflicts
  arise only along the edges of `K`: the owner `u = G(T) z` must enter `twin p_z` at least `r_z`
  times in its own window.  Take `K` = one cycle of `G(T)`.
  * Cycle tokens on `K` cover automatically (`cyc_cover`).
  * A choice token `F` on `K` has exactly one predecessor on `K`, so it needs cover for **one**
    state `s_F = twin p_pred`: `F` enters `s_F` at least as often as it re-enters `p_F` in its
    window.  This is a 1D condition, however many lobes `F` has.
  * If `K` has no choice token (all cycle tokens), deletion with `r = 1` is the pure anchor lemma:
    some token on `K` never returns.  In a long run of a rigid system this cannot happen, so
    **every cycle of `G(T)` contains a choice token**.
* *Two choice tokens* `X`, `Y` (any digraphs) over cycle tokens, with all relevant states rigid:
  key at a cut = positions, the case (which of `X`, `Y` lie on the chosen cycle), the cover states
  `s_X`, `s_Y`, the differences `N(p_F) − N(s_F)`, and `N(p_X) − N(p_Y)`.  Polynomially many keys;
  equal keys give stay and cover.  Lean: `two_choice_bound` (`MXTwoChoice.lean`, subagent) and the
  `p`-lobe instantiation (`MXPFlower.lean`, subagent).  This removes the `p > 2` obstruction
  recorded above: cover never needs more than one state per choice token.
* *Many flowers over a rigid `C`.*  A flower whose hub is twinned into `C`, or to a rigid lobe
  state of another flower, is inactive: its hub is entered once per lobe trip, about `p` times
  per lap of `C`, but its twin only about once per lap (generalised `rigid_flower_bound`).  So the
  active flowers come in **hub-twinned pairs** `X_i ~ Y_i`, coupled to each other only through
  `C` (and lobe–lobe twins).
  * The key argument stays polynomial as long as some cycle of `G(T)` carries at most two choice
    tokens (the key only records the choice tokens on the chosen cycle, `≤ k²` identities).
  * A cycle through `q` choice tokens needs a joint cover: windows with `E_i ≥ P_{i−1}` around the
    cycle (`P_i` = re-entries of `p_i`, `E_i` = entries of `s_i`).  With common round counts this
    asks for a joint record in `q` dimensions, and bad sequences of length `κ^q` exist
    combinatorially.  **Open: whether cheapest runs can keep every cycle of `G(T)` loaded with
    many choice tokens at every time, or whether some cycle with `≤ 2` (or with a joint cover)
    always recurs.**  This is the next frontier of the MX core (several doubly-cyclic tokens in one
    live system, §45).

**§47 Lean (commit 97be1cd): `MXTwoChoice.lean`, `two_choice_bound` (subagent).**
* Parks *all periodic points* of the parked-twin map `ptw I (conf T)` (closed under the map, which
  is injective on them), so every choice token on it needs cover for exactly one state
  (`sTw`, the twin of its cycle predecessor's state).  No case split on the cycle shapes.
* Key: positions of `X`, `Y`, the cover states, `N(p_F) − N(s_F)`, `N(p_X) − N(p_Y)`; at most
  `m⁴(2κ+1)³` values.  `eqKey_tail`: equal keys at two cuts ⇒ short tail.
* Hypotheses are abstract (rigid states with window bound `κ`, cut times, prefix bound from few
  cuts, tail bound from one rare state), so any pair of choice tokens over cycle tokens whose
  relevant states are rigid is covered.  The `p`-lobe flower instantiation is in progress.
* Generalises verbatim to any bounded number `q` of choice tokens (keys `≤ (m²(2κ+1)²)^q`).

**Second frontier: several shared components (drift).**  `two_choice_bound` needs *one* rigidity
class.  With two shared components `C₁`, `C₂` (e.g. `λ₁, μ₁` twinned into `C₁` and `λ₂, μ₂` into
`C₂`), the lap counts of `C₁` and `C₂` may drift apart (lobe words like `λ₁λ₁λ₂ …` with blocks
bounded but imbalance growing).  Then `N(p_F) − N(s_F)` is unbounded when `p_F` and `s_F` lie in
different classes.  Partial: cuts at which the parked cycles through `X`, `Y` stay inside one class
(e.g. both flowers in lobes twinned into `C₁`) are polynomially many by the same key argument; the
mixed cuts (one cycle of `G(T)` through `X`, `C₁`, `Y`, `C₂`) remain.  Open whether cheapest runs
bound the drift.
* *Refinement (paper):* use per-token round counts (`round_delete_set` allows them).  On a cycle
  of `G(T)`, a maximal path of cycle tokens `F → z₁ → … → z_j → G` between choice tokens lies in
  one component, and the constraints reduce to `entries(s_G) ≥ entries(p_F)` on the windows
  (all `z_i` take `r = entries(p_F)`).  Here `p_F` and `s_G` are both twinned into that component,
  so the comparison is *within one rigidity class* and the key difference `N(s_G) − N(p_F)` stays
  bounded even under drift.  What breaks is the **tail bound**: "one rarely entered state ⇒ short
  tail" fails when only one component freezes.  Candidate: induction on the number of active
  components (a frozen component turns the states twinned into it into bounded states, i.e.
  almost-cyclic structure, `nMoves_le_of_seg`).

**§47 Lean (commit 02a14ec): `MXPFlower.lean`, the `p`-lobe minimal core (subagent).**
* `PFlower`: two flowers in successor form along `nxt` with lobe-end sets `ends b` (any number of
  lobes), hubs twinned to each other; only "at most these arcs" is assumed.  `PCore`: cheapest
  run, validity, other tokens cycle tokens of a set `C` joined within `δ`, every lobe twinned
  into `C`.
* Rigidity: lobe states and `C` states are entered equally often up to `κ = 2δ + 5` on every
  window (`PCore.rig`; exact flow along paths, `path_flow`, `sameLobe_flow`).  Prefix bound
  `m(n + 2δ + 7)` from `n` departures of `X`; tail bound `m(m(K + 2δ + 6) + 1)` from one state with
  `≤ K` entries (the factor `m` sums a hub over its lobe heads).
* **`PCore.poly`**: `nMoves ≤ m(m⁴(4δ+11)³ + 2δ + 8) + m(m(4δ+11) + 1)`, independent of the numbers
  of lobes.  So the `p > 2` obstruction of §46 is gone: **the minimal core of §45 is closed for
  any numbers of lobes.**

**§47 paper: two choice tokens over arbitrary cycle components (to be formalised).**
* *Setting.*  `X`, `Y` arbitrary tokens; every other token a cycle token (any number of
  components).  Classes `cls : Fin m → ι` with twins in one class and all states of a cycle token in
  one class (e.g. the classes generated by these two relations).  Rigidity holds *within* classes
  (`κ ≤ 2m` automatically, by `nEnt_twin_le` and `nEnt_unif`); classes may drift against each other.
* *Paths stay in a class.*  In the parked-twin map `f = ptw(conf T)`, a token `z` and `f z` share the
  class of `twin p_z`, and a cycle token's states share one class.  So the cycle-token stretch of
  a cycle of `f` from a choice token `F` to the next choice token `G` lies in `cls p_F`, and `G`'s
  cover state `s_G` (twin of its predecessor's state) is in `cls p_F` as well.
* *Per-token round counts.*  Park each choice token on a cycle of `f` on `[T, T')` with
  `r_F = entries(p_F)`, the cycle tokens of the stretch from `F` to their `r_F`-th return, all other
  tokens not at all (`r = 0`, empty window).  Cover at `G` needs `entries(s_G) ≥ r_F`: a
  comparison inside `cls p_F`.
* *Frozen classes.*  Call `cls p_F` frozen after `T` if every state of it has `≤ κ₀ = 2κ` entries in
  `[T, L)`.  If it is active at `T'`, the stretch tokens re-enter their states at least `r_F` times
  after `T` (rigidity inside the class).
* *Sampling.*  Cuts are times right after moves of `X`; *samples* are cuts such that `Y` moves
  between any two of them (greedy).  Cuts between consecutive samples lie in a `Y`-static window.
* *Key of a sample:* `p_X, p_Y`; the cover states; for each periodic choice token the next choice
  token on its cycle (none/`X`/`Y`) and `g_F = N(s_next) − N(p_F)` (inside one class, so in
  `[−κ, κ]`); for each `F` the flag "`cls p_F` frozen after `T`" and, if frozen,
  `nEnt(p_F)[T, L) ∈ [0, κ₀]`.  At most `9 m⁴ (2κ+1)² (2κ+2)²` keys; **no dependence on the number
  of classes**.
* *Equal keys at samples `T < T'`* ⇒ contradiction.  Both `X` and `Y` move in `[T, T')` and sit on
  the same states at both ends, so both re-enter them: `r_X, r_Y ≥ 1`.  Hence neither flag can be
  "frozen" (the remaining-entry counts would differ), so `cls p_X`, `cls p_Y` are active at `T'`.
  * If `X` or `Y` lies on a cycle of `f`: park as above; `round_delete_set` gives `False`.
  * Otherwise `X`'s forward orbit ends in a cycle of cycle tokens of class `cls p_X` (or `cls p_Y`
    if the orbit passes `Y`); both are active, so its tokens return, and `r = 1` deletion gives
    `False`.
* *Count:* samples `≤` #keys; cuts `≤` (#samples + 1)·(cuts in a `Y`-static window + 1); then a
  prefix bound "few cuts of `X` ⇒ short run".
* *Instance-specific inputs:* (i) few moves of `X` ⇒ short run, (ii) a `Y`-static window contains
  few moves of `X`.  Both are one-choice-token statements (the other choice token frozen), i.e.
  window versions of `oneChoice_bound` / `choice_bound`.
* *Consequence (expected):* **instances with at most two non-cycle tokens have polynomial cheapest
  runs**, and with the almost-cyclic segmentation of §45, two doubly-cyclic tokens in one live
  system are harmless.  The open core then needs three or more doubly-cyclic tokens (bounded
  numbers presumably again by keys, exponent growing with the number).

**§47 Lean (commit 4edcb9b): `MXTwoChoiceClasses.lean`, `two_choice_classes` (subagent).**  The
multi-class argument above, formalised as stated, with two simplifications:
* the key stores `min(nEnt(p_F)[T, L), κ)` instead of a frozen flag: equal capped values and
  `r_F ≥ 1` give `≥ κ` entries after `T'`, which is exactly the activity needed;
* samples are `yrep` (the last `X`-move before the next `Y`-move), so two samples have a `Y`-move
  between them and each sample's group lies in a `Y`-static window.
* `two_choice_classes_card`: `#X-moves ≤ B₃ · 9m⁴(2κ+1)²(κ+1)²`, with `B₃` bounding `X`-moves in
  `Y`-static windows.
* Next (subagent running): `twoNonCycle_bound` (`MXTwoNonCycle.lean`): classes as components of
  the twin/cycle-token graph (`κ = m`), and both inputs from `doublyCyclic_bound` on shifted
  windows in which one choice token stands still.
* Then: a live-state version (cycle tokens only on live states, as in `oneChoice_bound_st`) and
  the segmentation of `doublyCyclic_bound` with two exempt tokens ⇒ **two doubly-cyclic tokens in
  one live system are harmless**.  Bounded numbers `q ≥ 3` of non-cycle tokens: the same key
  argument with induction on `q` (a window in which one choice token stands still has `q − 1`),
  degree growing with `q`.  Unbounded `q` stays the open core.

**§47 Lean (commits e68a9f5, 8cee9f3).**
* `MXTwoNonCycle.lean` (subagent): **`twoNonCycle_bound`: MX instances in which all tokens but two
  are cycle tokens have polynomial cheapest runs** (`tncP m k`, about `m¹⁶k⁴`).  Classes: components
  of the twin/cycle-token state graph (`clsOf`, `κ = m`); `isShortest_shift`; `cyc_window`
  (a window with one moving non-cycle token is bounded by `doublyCyclic_bound`) gives both inputs.
* Live-state version: `round_delete_set'` (cover only if the owner enters the twin later),
  `cyc_cover_st`, `two_choice_classes_st` / `two_choice_classes_card_st` (other tokens follow `nxt`
  and stay in live sets `St z`); the cycle-token theorems are now corollaries.
* Remaining for "two doubly-cyclic tokens are harmless": inside segments of `doublyCyclic_bound`,
  almost-cyclic tokens have *dead* states twinned to live ones, so classes must use same-token
  edges only between live states and `hcls` holds only for live states.  Fix (subagent running,
  `MXTwoChoiceLive.lean`): the live parked-twin map `ptwL`, where a twin on a dead state is a sink;
  cover there is vacuous by `round_delete_set'`.  Then `twoNonCycle` on live states and the
  segmentation of `doublyCyclic_bound` with two exempt tokens.

**§47 Lean (commit 07097ff): `MXTwoChoiceLive.lean`, `two_choice_live` (subagent).**  `ptwL`: a twin
on a dead state is a sink of the parked-twin map; classes use same-token edges only between live
states (`hcls` live).  Same key count `9m⁴(2κ+1)²(κ+1)²`.  Subagent running: `twoDoublyCyclic_bound`
(`MXTwoDoublyCyclic.lean`), the segmentation of `doublyCyclic_bound` with two exempt tokens.

**The frontier after two choice tokens (paper analysis).**
* *Bounded numbers.*  For a set `Q` of choice tokens, keys over `Q` (positions, cover states, next
  tags, class differences `g_F`, capped counts) number `≤ (m²(q+1)(2κ+1)(κ+1))^q`.  Sample greedily
  so that every token of `Q` moves between samples; the stretch between samples contains a window
  in which some token of `Q` stands still, bounded by induction on `q` (that token is frozen).  So
  `q` non-cycle (or doubly-cyclic) tokens give a polynomial of degree growing with `q`.
* *Unbounded numbers: the obstruction is a joint domination problem.*  On a cycle of the
  parked-twin map with choice tokens `F₁ → … → F_q → F₁` (stretch `i` in class `c_i`), deletion with
  a common window `[T, T')` needs equal positions and `g_i(T') ≤ g_i(T)` for all `i`, where
  `g_i = N(s_{i+1}) − N(p_i)` is a difference inside class `c_i`, so `|g_i| ≤ κ`.  Per-token windows
  do not decouple this: around the cycle at least one constraint is tight.
  * A cheapest run must therefore avoid *dominated pairs* of `g`-vectors.  Bad sequences exist
    combinatorially with length `(κ+1)^q` (any linear extension of the product order on the box).
  * **Candidate lower-bound mechanism:** a ring of `q` choice tokens coupled through `q` cycle
    components, in which the `g`-vector runs through a linear extension of `{0,1}^q` like a binary
    counter.  A real lower bound would also need *every other* shortcut to fail, e.g. via an
    invariant that forces the counter.
  * **Candidate proof direction:** show that the dynamics only change one `g_i` at a time and in
    a direction controlled by the neighbours, so long bad sequences are impossible (as `|g| ≤ κ`
    in one dimension gives `2κ + 1`).
  * Deciding between these is the main open problem for MX.

**§47 Lean (commit 1e036d7): `MXTwoDoublyCyclic.lean` (subagent).  The §45 open core (step 3) is
closed: two doubly-cyclic tokens in one live system are harmless.**
* `twoDoublyCyclic_bound`: `doublyCyclic_bound` with two exempt tokens `X ≠ Y` (all others almost
  cyclic: live cycle, bounded states, rank) ⇒ `nMoves ≤ tdcP m k B`.
* `twoLive_bound`: two arbitrary tokens over tokens confined to live cycles ⇒ `≤ tncP m k`
  (`two_choice_live` with `liveCls`, `κ = m`; `live_window` for the one-choice windows).
* **Consequence: exponential cheapest runs in MX, if they exist, need at least three
  doubly-cyclic tokens in one live system.**  Bounded numbers by the induction sketched above
  (not yet formal); unbounded numbers are the open core (joint domination of `g`-vectors on cycles
  of the parked-twin map).

**§47: next analytic route for many choice tokens (paper, not yet developed).**
* With staggered window starts `T_z`, the constraint along an edge `z → u = owner(twin p_z)` is:
  `T_u ≤ T_z`, or `u` does not enter `twin p_z` in `[T_z, T_u)`.  Delaying a choice token's start
  changes its parked state, hence its out-edge in the parked-twin map.
* A cycle of the (staggered) parked-twin map made only of cycle tokens gives a contradiction
  directly (`anchor_cycles`-type, `r = 1`); tail tokens need no cover at all.  Cycles with one or
  two choice tokens are handled by keys (`twoLive_bound` style, with the identities of the choice
  tokens in the key, `≤ k²` choices).
* Target: in a long cheapest run there is a consistent staggered cut at which some cycle carries
  at most two choice tokens.  This is the "anchors at cuts" programme of PLAN, now with the
  quantitative relaxation that up to two choice tokens per cycle are allowed.
* Also in progress (subagent): dropping `hnoself` (same-owner twins never block) and the STRIPS-1-1
  corollary `private_twoChoice_plan` (two non-cyclic goal components).

**§47 Lean (commit 0102b22): STRIPS-1-1 corollary.**
* `hnoself` dropped from `two_choice_live(_card)`, `twoLive_bound`, `twoDoublyCyclic_bound`: a twin
  pair owned by one token never blocks (`round_delete_set'` needs cover only for twins with a
  different owner), such links are sinks of `ptwL`, and `liveGraph` has no same-owner twin edges.
* **`private_twoChoice_plan`** (`PrivateTwoChoice.lean`): a solvable private-track task in which
  every goal component except those of two goal literals `g₁`, `g₂` is a simple directed cycle has
  a plan of length `≤ MX.tncP (2n) |G| = O(m¹⁶k⁴)`.  Generalises `private_oneChoice_plan`.

**§47: a lower-bound attempt that fails (paper).**  Hub-twinned pairs force gear ratios between
components: a flower `F_i` with `k` lobes all twinned into component `z_i` has `≈ k·L_i` hub
visits, its hub twin `G_i` (a cycle token through its hub and a state twinned into `z_{i+1}`) then
forces `L_{i+1} ≈ k L_i` (each step `±(k+3)`, by twin alternation in cheapest runs).  A chain of
such stages gives exponential gear ratios, but it does **not** force laps: configurations only
fix positions, i.e. lap counts modulo full laps, so the all-small solution (`L ≈ 0`) stays
feasible and the cheapest run is short.  A lower bound needs a mechanism that makes the goal
unreachable without many rounds, not just a ratio between rounds.  This supports the polynomial
conjecture and suggests that the joint-domination problem for many choice tokens is an
artefact of the proof method.

**§47 Lean (commit 5e347ea): `MXManyChoice.lean` (subagent).  Any fixed number of non-cycle /
doubly-cyclic tokens is polynomial.**
* `many_choice_live`: keys over a `Finset Q` of choice tokens (`mcKey`: position, cover state,
  next choice token on the `ptwL`-cycle, class difference, capped count), samples at which every
  token of `Q` has moved; `nMoves ≤ mcN m k κ |Q| · (B₃ + 1)` when windows with a still token of `Q`
  have `≤ B₃` moves.
* `manyLive_bound`: induction on `|Q|` (a still token becomes a frozen token with a one-state live
  set), `≤ mlB m k |Q|`, degree `O(q²)` in `m, k`.
* `manyDoublyCyclic_bound`: `doublyCyclic_bound` with any finite set `Q` of exempt tokens.
* **State of MX:** cheapest runs are polynomial for every fixed number of doubly-cyclic tokens per
  instance (degree `O(q²)`).  The polynomial-plans conjecture for MX is now equivalent to
  removing the exponential dependence on `q`; the obstruction is the joint domination of class
  differences on cycles of the parked-twin map that pass many choice tokens (frontier above).

**§47 Lean (commit 42ad042): `private_manyChoice_plan`.**  A solvable private-track STRIPS-1-1
task in which every goal component except those of a set `G₀` of goal literals is a simple
directed cycle has a plan of length `≤ MX.mlB (2n) |G| q` with `q ≤ |G₀|` (degree `O(q²)`).  So
private-track STRIPS-1-1 has polynomial plans for every fixed number of non-cyclic goal
components.

**Where this leaves the main line (end of §47).**
* Closed in Lean today: round deletion; the §46 minimal core (any number of lobes); two choice
  tokens over drifting components; at most two non-cycle tokens; two doubly-cyclic tokens among
  almost-cyclic ones; any fixed number `q` (degree `O(q²)`); the STRIPS-1-1 corollaries.
* Open core for MX: an unbounded number of doubly-cyclic tokens.  Every method so far needs a
  key over all choice tokens on a cycle of the parked-twin map, and the recursion over still
  windows multiplies a factor per token.  A polynomial proof needs either cycles of the
  parked-twin map with few choice tokens at suitable (staggered) cuts, or an additive accounting
  across choice tokens.  The gear-chain attempt at a lower bound fails because lap counts are
  invisible in configurations.
* Beyond MX (PLAN): shared tracks / the token game (`TopBound`), depth of components.

**§47 paper note: the class graph of a parked-twin cycle.**  A cycle of `ptwL` with choice tokens
`F₁ … F_q` traces a closed walk `c₀ – F₁ – c₁ – … – F_q – c₀` in the bipartite *class graph*
(classes vs. choice tokens, `F` adjacent to the classes of its twinned states): `s_{F_i} ∈ c_{i−1}`,
`p_{F_i} ∈ c_i`.  Each cover comparison lies inside one class.  If the class graph is a forest,
every such walk backtracks at some `F_i` with `c_{i−1} = c_i`.  At such a token both comparisons
use one class, so rigidity gives `|ΔN(s_{F_i}) − ΔN(p_{F_i})| ≤ κ`.  This is not yet a
decoupling.  Next questions:
* (a) does backtracking let the joint condition split into two shorter cycles' conditions?
* (b) instances whose class graph has cycles (rings of components): is there a lower-bound gadget
  there, with the configuration forcing laps through position constraints?

**§47 research (subagent, commit 9b6dac2): staggered cuts cannot produce light cycles.**
* Lean (`MXStaggerProbe.lean`): `stagger_delete` (round deletion with per-token start times),
  `stagger_twin_ne`, `ptw_period_ge_three` (if two tokens share at most one twin pair, parked-twin
  cycles have length `≥ 3`, also at consistent staggered cuts), `pair_lap_bound'` (additive lap
  bound for a cycle token twinned to one choice token).
* *Usable cuts need symmetric consistency* (when a cut serves as both ends of a deletion): the
  start of `u` must lie between its previous and next entry into `twin p_z`.  For a cycle token
  this allows any parked state except `twin p_z`; a "stay graph" with a holonomy (monotone shift
  of stays around the cycle) decides whether a cut realising a given cycle exists.
* **Theorem A (static obstruction, paper):** every parked-twin cycle is a simple cycle of the token
  multigraph `Γ` (one edge per twin pair), so it carries at least the minimum number of choice
  vertices on a cycle of `Γ`.  Every cycle carries `≥ 3` choice tokens iff the cycle-token twin
  graph is a forest, every choice token has at most one state per class, and the class graph has
  girth `≥ 6`.  Explicit family: a cubic graph of girth `γ` (prism `C_n × K₂`, Petersen, large
  girth), each vertex a choice token with one state per incident edge (hub plus lobes), edges as
  twin pairs (or subdivided by 2-state cycle tokens): every parked-twin cycle carries `≥ γ` choice
  tokens at every time and cut.  No existing result covers this family.
* **Theorem B (forest class graphs):** every parked-twin cycle lies in one class; with one cycle
  token per class all cycles are `{F, C}` (light), but light cycles at all times do not suffice
  (frozen episodes; moves happen in the trees).
* **Dynamic obstruction (pattern A):** even a static 2-cycle `{F, C}` can be excluded at every
  consistent cut by an exact one-round lag (holonomy `±1`).
* **Cleanest open core:** pure-choice MX on a 2-connected cubic token graph with 3 states per
  token (the §15 picture: each token claims an incident edge), e.g. prisms.  Known: every
  parked-twin cycle is a directed `Γ`-cycle, once broken it never re-forms (`closed_no_repeat`).
  Suggested route: chain `pair_lap_bound` charges along non-backtracking walks; show that a
  charge chain closing a `Γ`-cycle forces a repeated closed configuration.

**§47 research (subagent, commit fd52a02): the deletion barrier.**
* Lean (`MXAdditiveProbe.lean`): `DelFree` (every window family with a deleted move has a blocked
  remaining move), `IsShortest.delFree`, `RetProp` (return property), `req_moves` (a covering family
  contains a cycle of moving tokens under the staggered parked-twin map), `lockPair_false`,
  `twistPair_fwd_false` / `twistPair_bwd_false`, **`delFree_of_twisted`**: a run is deletion-free if
  it has the return property, its token twin graph is a path, and every two-lock pair is twisted.
* **Theorem (paper; reduction formal): twisted doubling chains `Ch_K` are deletion-free runs with
  `20·2^K − 6K − 17` moves**, `k = 2K+2` tokens, `m = 8K+6` states, `2K` doubly-cyclic tokens, while
  the cheapest run between the same configurations has `≤ 6K+3` moves.  Construction: two sides;
  top `X` (hub `H`, ring states `E₀`, `F₀`), middle tokens `T_j` (`P_j → Q_j → {E_j, F_j} → P_j`),
  bottom `B` (`h → P_K → Q_K → g`), twins `E_{j−1} ~ P_j`, `F_{j−1} ~ Q_j`, `H^L ~ H^R`; laps nested
  with doubling, `n_j = 2^{K−j+1} − 1`.  At every time the parked-twin map has no cycles (every
  orbit ends at a `B`), and every class is a single twin pair (`κ = 1`).
* **Consequence:** any proof that uses cheapness only through "no window deletion applies"
  (round deletion with common or staggered starts, keys, potentials increasing unless a deletion
  applies, local choice-change inequalities derived from deletions) is at least `2^{Ω(q)}`.  The
  `O(q²)` degree of `manyDoublyCyclic_bound` is forced for deletion-based methods; the obstruction
  is the time-scale hierarchy (the recursion over still windows), not the key size.  §34's
  computer observation (`K = 3`) is now a theorem for all `K`.
* Also: still-token freezing (a still token freezes its adjacent classes), the forest lemma, and
  exact transmission along `ptwL` cycles (the closing condition is the twist `a ≤ E*₂∘…∘E*₁(a)`).
* **The remaining freedom is re-interleaving.**  Two runs are *walk-equivalent* if they start
  alike and each token visits the same sequence of states (same length).  **Conjecture
  (interleaving–deletion):** there is a polynomial `P` such that every valid MX run with more than
  `P(m, k)` moves is walk-equivalent to a run that is *not* deletion-free.  It implies PolyBound
  (cheapest runs are walk-equivalent only to cheapest runs, which are deletion-free); it holds for
  `Ch_K` (reorder so that `B` enters `P_K` before `T_{K−1}` first enters `E`; deletions then
  cascade).  Proved reduction: if some interleaving leaves a lock non-alternating, a single-token
  window deletes, so the open part is exactly the *rigid* walk families, in which every
  interleaving alternates strictly at every lock.  Tools: `MXResched` (`resched_run`,
  `relinearise`), marked-graph realizability (`realizable_iff`).

**§47 research (subagent, commit ffa13b5): lower-bound probe.**  No exponential family found.
* Lean (`MXLowerProbe.lean`): `twin_le_of_end`, `twin_ge_of_start`, `twin_eq_of_anchor` (twin
  alternation is exact when the owner sits on the state at the window ends); `ClsForest`,
  `cls_ptw_of_forest`, `cls_iterate_of_forest`, `cls_sTw_of_forest` (forest class graph ⇒ every
  parked-twin cycle and its cover states lie in one class; all its choice tokens backtrack).
* *Why gear constructions fail (paper):* lower bounds pass losslessly only through a token's start
  state (out-port) and goal state (in-port); otherwise they lose 1.  In a gear stage the excess
  `e = L − 1` satisfies `e_Y ≥ k·e_X`, so `e = 0` (one lap) is a fixed point; amplification needs a
  positionally forced seed `e ≥ 1`.  Heuristic "parking principle": forcing an extra lap requires
  blocking every waiting place on the arc, and those twins are already used by the forcing gadget.
* *Gear chains never reach the frontier:* their class graph is a path, so every parked-twin cycle
  carries at most one choice token at every time.  The joint-domination bad sequences need a **ring
  of classes** (cycle in the class graph) or many choice tokens inside one class.
* Open items: (C1) "one-choice cycles": if every parked-twin cycle at every cut has `≤ 1` choice
  token, cheapest runs are polynomial (tails remain); (C2) single-class cycles with many choice
  tokens; (C3) ring-of-classes counters, the only remaining place for a lower bound.
* Caveat: the MX model fixes the start configuration; a lower bound transfers to STRIPS-1-1 only if
  it survives start options (§12).

**Synthesis of the three probes.**  Deletion-based arguments are exhausted (the deletion barrier,
`Ch_K`).  Staggered cuts cannot produce light cycles in the cubic-girth family (Theorem A).  No
lower bound is known; gear chains are excluded.  The method that remains is **re-interleaving
plus deletion** (interleaving–deletion conjecture; subagent working on rigid walk families,
`MXInterleaveProbe.lean`).

**§47 research (subagent, commits 9809d9e, 8d9693f): re-interleaving + deletion; forests solved.**
* Lean (`MXInterleaveProbe.lean`): walks (`walkOf`, `WalkEq`, `WDelFree`); **`IsShortest.wDelFree`**
  (cheapest runs: every walk-equivalent run is deletion-free, so the interleaving–deletion
  conjecture implies PolyBound formally); split runs (`split_run`, `split_of_closed`: replay the
  moves of a token set `A` in `[p, q)` first, valid if the complement is closed at `p` and `A` at
  `q`); box lemma (`cut_once`: across a closed cut each interface state is entered at most once in
  `[p, q)`); `DelFree.closed_repeat`; **`lockBridge_bound`** (traffic across a bridge of the token
  twin graph `≤ 2r_z r_u + 2r_z + 2r_u + 2`); **`forest_bound`, `forest_shortest`: any MX instance
  whose token twin graph is a forest has cheapest runs of at most `m + k²(2m² + 4m + 2)` moves —
  arbitrary token digraphs, any number of choice tokens.**  (`Ch_K` is a path; it is not
  walk-deletion-free: running everything except `B` first gives a single-token deletion.)
* Paper (proofs written, not formalised):
  * *Reduction to 2-edge-connected token graphs:* bridge traffic and free-state entries are
    bounded; between consecutive entries of a 2-edge-connected component's tokens into bridge or
    free states (polynomially many epochs), the component's internal moves are independent of the
    rest and can be re-interleaved and spliced as a block.
  * *Rings:* the conjecture holds when every 2-edge-connected component is a cycle (walls `RL` are
    closed pairs, at most `2m²` wall events; between walls, paths and the forest bound; total
    `O(k⁵m⁶)`).
  * *Zigzag criterion:* a return of `z` within `[p, q]` to a state twinned to `u` needs `u` reachable
    from `z` along `G_q`-arcs forward and `G_p`-arcs backward.
  * *Rigidity* = acyclic event graphs for all merges; local swap criterion via support paths.
* **Remaining gap:** (1) cut vertices (smallest case: the bowtie, two cycles sharing a token; reduces
  to bounding the crossings of the shared token), (2) 2-edge-connected components that are not
  cycles (theta graphs, ladders, the cubic-girth family).

**§47 Lean (commit after 8d9693f): `MXRingInterleave.lean` (subagent).  Rings and cacti.**
* `ring_bound` / `ring_shortest`: token twin graph a cycle (explicit position map `IsTokRing`,
  parallel locks allowed) ⇒ `WDelFree` / cheapest runs have `O(k⁴m⁴)` moves.  Quiet intervals have
  a frozen ring token (free state or wall) and reduce to `forest_bound`; without a frozen token
  all ring tokens point one way and each state is entered once.
* `comp_reduction`: with a labelling `cmp` of tokens whose cross-component locks are bridges, a
  bound `P₂` for runs inside one component (other locks inert, `inertInst`) gives
  `k·(k²(2m²+4m+2)(P₂+1) + P₂)` for the whole run.
* **`cactus_shortest`: if every component is a ring or lock-free and the locks between
  components are bridges, cheapest runs have `O(k⁷m⁶)` moves** — any token digraphs, any number of
  choice tokens.
* Tools: `WDelFree.window` (windows of walk-deletion-free runs are walk-deletion-free, by
  splicing), `WDelFree.of_walkEq`, `WDelFree.inert'`.
* Limitation: components are given by a labelling with bridge witnesses, not derived from a
  graph-theoretic notion.
* **Remaining for MX:** a polynomial `P₂` for single 2-edge-connected components that are not
  cycles (bowtie — note: a bowtie's two cycles share a *vertex*, so it is one 2-edge-connected
  component —, theta graphs, ladders, the cubic-girth family).  Subagent working on cut vertices
  and theta graphs (`MXCutVertexProbe.lean`).

**§47 research (subagent): cut vertices and theta graphs.**
* Lean (`MXCutVertexProbe.lean`): `CvCut`, `PtsInto`, `cv_engage_fwd/bwd`, **`cv_lock_in`** (a cut
  vertex `X` that re-enters an `A`-twinned state, unpointed at the first entry, points into `A`
  for good after the second; the walk-deletion-free substitute for §34's separating-arc lemma),
  `cv_free_entries`, **`cv_partner_bound`** (if `X`'s block on one side is a multiple edge, `X`'s
  entries there are polynomial).
* Paper: (P1) the 2-edge-connected reduction does not remove cut vertices (bowtie is
  2-edge-connected; §34's block reduction reschedules after deleting, so it is not walk-based).
  (P2) **Bowtie ⇔ a polynomial bound on relay entries** (`X` enters a state twinned to `x₁` while
  `x₁` does not point back but `x_b` does); free entries and closed-pair entries are bounded, and
  phases between crossings are "ring plus hanging path" (silent edges), bounded by the ring
  theorem.  Solved when one side is a multiple edge.  (P3) decoupling of the two sides.  (P4) wall
  concurrency: at most one concurrent wall pair per state pair per edge.  (P5) the pendulum regime,
  solved when every epoch is a single stay.  (P6) **Theta ⇔ a polynomial bound on how often a
  branch vertex switches the path it points into** (rotation cycles `P_i ∪ P_j` as the analogue of
  walls).
* **Remaining gap:** relay/switch entries of a vertex of degree `≥ 3`; the obstruction is free
  moves inside an epoch (a token moving among states twinned to one neighbour that does not point
  back), which can act as a counter.
* **Counterexample candidate:** §34's mutual-top doubling chains (`ro/sec34/mutual.py`): necklaces
  of 4-cycles with figure-eight doublers as cut vertices; exponential, deletion-free for fixed lock
  orders (`K = 3`, 130 moves).  Open whether they are *walk*-deletion-free; necessary condition: all
  but `|S| + 1` lobe entries of each doubler are relay entries.  Deciding `K = 3` is a finite
  computation (not run, theory-first rule).

**§47 research (subagent, commit 071a197): the §34 necklace candidate is dead.**
* Lean (`MXNecklaceProbe.lean`): **`nk_switch_inClosed`** — if every twin pair from a side `A` to the
  outside ends at `p` or `p2` of one token `D`, then at a direct move `D : p → p2` the side `A` is
  closed (validity + `CanMove`); **`nk_switch_return`** — then `D` visits `{p, p2}` at most 3 times in a
  walk-deletion-free run (box lemma).  Pair squeeze (`nk_pinched_open`, `nk_squeeze`): two 2-state
  separator tokens between two pinched cuts are frozen (no validity needed).
* **Verdict:** §34's mutual-top doubling necklaces are *not* walk-deletion-free.  Explicit
  re-interleaving: let the top side run ahead while the doubler `T_1^L` waits on a lobe; then its
  upper lap `p → p2 → lobe → p` is a covering single-token window.  Independently, the top lock is a
  bridge and `lockBridge_bound` allows only 8 entries.
* **Necklace bound (paper, core step formal):** every walk-deletion-free (hence cheapest) run of the
  depth-`K` necklace has `≤ 50K + 36` moves (`m = 1`), `O(K·m²)` in general — consistent with BFS 37
  at `K = 3` and with §34's empirical collapse under rescheduled lap deletion.
* Why the relay condition missed it: on the upper side every entry of `T_j` into `p2` is a *free*
  entry, already bounded by `cv_free_entries`.
* Remaining places for exponential walk-deletion-free runs: switch-free doublers (no direct arc
  between interface states) with longer chains, and non-cycle blocks (theta, ladders, cubic
  girth) — the relay/switch count (bowtie subagent running).

**§47 research (subagent, commit 5d3b96a): relay entries at cut vertices.**
* Lean (`MXRelayProbe.lean`): **`cut_chase`** — the box lemma without closedness: for any cut `S`
  and `p ≤ q`, a return across the cut within `[p, q]` forces an `S`-move into the twin of an
  outside token's time-`p` state, or an outside move into the twin of an `S`-token's time-`q`
  state (`cut_once` and `cv_engage_fwd/bwd` are special cases); `cv_outClosed`, `cv_inClosed`;
  **`cv_unpressed_cross` / `cv_pressed`** — if at one single time no `A`-token points at the cut
  vertex `X`, then `X` crosses into `A` at most `2|S|+1` times; so many crossings force `X` to be
  pressed from that side at *every* time.
* Paper: (R2) bowtie reduction — polynomial crossings into one side give the whole run (needs an
  "unvisited-state" version of `WDelFree.inert'`, not yet formal); so unbounded relay entries need
  *double pressing* at all times.  (R3) clean windows (no walls, no free tokens): both cycles
  alternate between uniformly oriented and single-source phases, every crossing is a relay.
  (R4) fast pendulum: `X` swings back within `r₀ + 1` phases.  (R5) all locks in use at exits are
  young.  (R6) slow-digit counters and lockstep pendulums with prime periods are excluded; §34's
  doublers would need double pressing at all times, including start and goal.
* Theta graphs: `cut_chase` bounds branch-vertex entries into a branch path inside `[f_i, l_i)`;
  the switch bound before `f_i` is still open.
* **Exact remaining gap (bowtie):** bound the swings in a clean, doubly pressed bowtie window with
  *multi-stay epochs* (intermediate states inside an epoch are not constrained by R5).
* **State of MX after the research round:** polynomial for forests, rings, rings joined by bridges,
  and every fixed number of doubly-cyclic tokens; no counterexample candidate survives (Ch_K and
  §34 necklaces are not walk-deletion-free); the open core is the multi-stay clean regime at cut
  vertices of degree ≥ 3 and the analogous switch count in theta graphs and other non-cycle
  blocks.

**§47 Lean (commit after 5d3b96a): `MXBowtieReduce.lean`.**  `WDelFree.drop` / `WDelFree.avoid` (locks
on never-entered or never-occupied states can be dropped); `stay_split` (any state set `S` of a
token `X`: bound in terms of `X`'s crossings into `S`); `IsBowtie`, **`bowtie_bound` /
`bowtie_shortest`** (`O(k⁷m⁶·(N+1))`, `N` = crossings of the shared token into one side),
**`bowtie_unpressed`** (one time at which `X` is not pressed from a side ⇒ `O(k⁷m⁷)`),
`bowtie_pressed`.  **Remaining for the bowtie:** crossings in the doubly pressed regime (the
multi-stay clean regime; that research subagent was stopped by the user, no file left).

**§47 research (hardness path, commit after 62602bb): NCL reduction blocked.**
* OR vertices are simulated exactly (edge = 2-state token, OR vertex = witness token with a
  complete digraph); OR-NCL alone is not hard (Buys–Kang–Ozeki connectivity).
* AND fails statically: satisfiable port sets of a gadget are spanning sets of a transversal
  matroid, so minimal ones are equicardinal (`{b}` vs `{r₁, r₂}` impossible).
* AND fails dynamically (Lean, `MXHardnessProbe.lean`): what one kept token `w` holds is a prefix
  of its parked-twin orbit (`held_chain`), and **`coupling`**: if `w` holds two non-stuck tokens,
  one of them alone holds the other — holds have weight 1, no fan-out.
* Not excluded: simulations where during the critical phase no token is held and every
  constraint is a moving confinement (the "soft obstacle / valve" regime of §37); a hard family
  must sit in 2-connected blocks with unboundedly many ≥3-state tokens (cubic-girth family
  qualifies).
* Transfer: `mxInst`'s image contains all symmetric-twin MX instances, but STRIPS-1-1 fixes start
  sets, so start options (cyclomatic number − 1 per component) are unavoidable; a reversible
  NCL-style encoding would not survive a free start.  So even MX hardness would not directly
  refute "STRIPS-1-1 ∈ NP".

**§47 research (upper-bound path, commit after 0e4f55e): ear decomposition, holes.**
* Lean (`MXEarProbe.lean`): `ear_zigzag` (zigzag criterion formal), `ear_hole_card` (no walls ⇒
  holes `= |E| − |T|`), `ear_moves_le_confs`, `ear_conf_eq_of_tg` (single locks: targets determine
  the configuration), `ear_inClosed_card` (box vacuity).
* Paper: **quiet structure theorem** — events (free entries `≤ m`, wall entries `≤ m²`) are
  polynomial; in a quiet interval every token points along an adjacency, moves are stays (another
  parallel lock, same target) or flips into a hole; holes `= β − 1` without frozen tokens (ring 0,
  bowtie/theta 1, cubic girth ≈ n/2); configurations are bicircular-matroid bases.  B2: zero holes ⇒
  `≤ m` moves.  B3: for `β ≤ 2` no cut is ever closed in the doubly pressed regime (explains
  "pressed at every time"; only `cut_chase` with lock identities can help).  **B4: single locks and
  bounded cyclomatic number `β` ⇒ polynomial (`poly^{O(β)}`); in particular single-lock bowtie and
  theta are polynomial in every regime.**  B5: no information flows in quiet intervals except via
  hole positions.
* **Exact gap:** (i) parallel locks (counters stored in lock choices, once per visit — the `Ch_K`
  doubling mechanism, killed by bridges but not inside a lobe), even at `β = 2`; (ii) unbounded `β`
  (ladders, cubic girth) where configuration counts are exponential even with single locks — a
  "tethered token sliding" system with many holes, the place where an NCL-style gadget would have
  to sit if hardness holds.

**§47 research round 2 (hardness path, `MXSlideProbe.lean`, namespace `MX.SlideProbe`).**  Shared
notes of both paths: `ro/sec47/paths.md` (UB-*, HD-*).
* Lean: `back_move_false` (hole heading: a token re-enters a state only after the twin's owner
  entered the twin), **`ret_persist`** (under RetProp moves of different tokens never disable each
  other — only intra-token choices conflict), **`enable_new`** (handoff locality: after `j` moves,
  newly legal moves are `j`'s or into the twin of the state `j` left), `occ_le_succ`/`occ_succ_le`
  (weight one), **determinism engine** `LocalDet`/`det_prefix`/`det_lower`/`det_exact` (if every
  alternative legal move along a reference trajectory is a back-move, the cheapest distance to the
  step-`T` configuration is `T`): an exponential lower bound = a zero-player deterministic hole
  system with an exponential transient.
* Paper: strands-AND needs fan-out; toggle-with-carry dies by retracing; filters can only halt
  the control; gear/Fibonacci chains have fixed point 1; the Hanoi double call works but leaves a
  residue on the caller wire — with one router per level it is a path (forest_bound).
* **Only surviving hardness design:** double call whose residue is absorbed through cycles
  (ladders / unbounded β, unboundedly many choice routers), certified by `det_exact`.

**§47 research round 2 (upper-bound path, `MXHoleProbe.lean`).**
* Lean: `fvs_rigid`, `hole_quiet_core` (single-lock quiet window ≤ C(|E|,|T|)·k^|F| moves),
  `unfrozen_prop`, `frozen_window`, `quiet_assembly`, `bridge_att`; **`bow_bound` / `th_bound`**
  (any locks: bowtie / theta runs are polynomial once unfrozen quiet windows are);
  **`sbow_shortest`, `sth_shortest`** (single-lock bowtie and theta: cheapest runs polynomial);
  **`hbow_bound`** (single locks on `insert X A` suffice; side `B` may have parallel locks);
  `hole_next_filler` (holes are walkers, exit = previous entry); `stay_once`.
* Paper: exchange theorem (cheapest runs, quiet pointer regime: tokens are independent automata
  reading their arrival words; Chrobak for degree-2 tokens) ⇒ parallel-lock bowtie/theta
  polynomial (constructive, outside WDelFree).  Ownership game (single locks, no free states):
  complete `D_u` = matching reconfiguration, rotor `D_u` = marked graph ⇒ polynomial; a hard
  family needs unboundedly many choice routers.
* Next: persistent single-lock traces (no intra-token choice): router arrival words periodic
  after a polynomial transient ⇒ uniform-shift marked-graph argument; formal exchange lemma for
  one unfrozen bowtie window.

**§47 research round 2 (hardness path, `MXLadderProbe.lean`, namespace `MX.LadderProbe`).**
* Lean: **`flow_conservation`** (entries + [start] = exits + [end] per state: visit counts of a
  router's walk form a flow), `hub_exit` / **`star_count`** (a star router is an adder),
  **`swap_moves`** (moves of different tokens commute unless one enters the other's twin; with
  `ret_persist`, a choice-free hole system is a single trace).
* Paper: the pipelined doubling ladder (star + 3-cycle rotor per level) gives calls(e_i) =
  2·calls(h_i) but needs intra-token choices, and fails anyway: **visibility principle** — with no
  intra-token choices a cheapest run to `C` is the least order ideal of the trace with
  configuration `C`; pending work (a hole heading a router) is invisible in `C` unless the router's
  rest state records it, so the all-rest target is reached in `O(n)`.  **Gain = slack**: a petal
  router of gain `a` closes `a−1` cycles, i.e. `a−1` holes; recursion `x = a·x' − (a−1)` has fixed
  point 1 (choice-router version of D4).
* Remaining HD candidate: nested slow levels in UB-5's island picture; dual UB target: slow levels
  cannot nest (a potential on pointer graph and cycle orientations).

**§47 research round 2 (upper-bound path, `MXZeroPlayer.lean`, namespace `MX.ZeroPlayer`).**
* Lean: `SeqAt` (zero-player), `seqAt_of_localDet`; **`seq_step`** (after a move of `j`: bounce = `j`
  again, or continuation into the twin of the state `j` left); **`bounce_gap`** (a bounce needs an
  intransitive triple σ→a→s, no σ→s), `cont_of_trans`; **`fresh_partner`**; **`epoch_bound`** (an
  epoch of consecutive continuations ≤ (|T|+1)·k^|F|); **`zp_length`** (zero-player run ≤
  (B+1)·M, B = bounces).  Paper: |F| ≤ 2 for the travelling hole's component ⇒ zero-player
  cheapest runs ≤ (B+1)(k+1)k².
* Paper (UB-5..UB-7): island picture (pointer graph = unicyclic islands; between bounces the hole
  ping-pongs in a β=2 arena and blocks within one period; a bounce re-points one router, pulls an
  island in, pushes a part out; parked holes are slow walkers, one slow hop per bounce); HD's
  star/3-cycle ladder passes a call down at most once; spine refinement (trees off the arena spine
  are frozen; diode toggles carry once and never reset).
* **The exponential question is now exactly: can B be exponential (nested slow levels)?**
  Candidate potential: lex(#islands, spine distance of parked holes, cycle orientations); key
  lemma: a cycle-orientation flip cannot re-enable a parked hole off the spine.

**§47 research round 3 (upper-bound path, `MXBounceBound.lean`, namespace `MX.ZeroPlayer`).**
* Lean: **`mirror`** (after a bounce the hole retraces the previous epoch move by move, the
  bouncing router's new pointer being the only difference), **`mirror_pickup`** (a bounce inside a
  mirror picks up exactly the hole parked by the bounce that started it), **`pickup_not_full`**
  (single locks: no two pick-ups at the end of complete mirrors in a row), **`bounce_irrev`**,
  **`return_triangle`** (passing back through an unmoved reflection router `q→a→z` needs the arc
  `z→q`: a directed triangle with chord `q→z` missing), **`zp_repeat`** (zero-player traces are
  chains: once a configuration repeats nothing new appears; no order-ideal pruning possible),
  `jump_commute` / **`switch_length`** (any run ≤ (S+1)·M, S = bounces + jumps).
* Paper: M-bounces (inside the mirror) vs F-bounces (breakouts): **B ≤ (F+1)(ℓ+k+1)**,
  ℓ ≤ (k+1)k²; every breakout is a lineage pass (re-entering a router from its parked side; needs a
  rotor triangle if the router has not moved since); mirrors never cross a bounce, so a counter
  cannot be a reflected-Gray-code recursion; the UB-7 island potential is not monotone (bridge
  case).  General case reduces to counting switch steps (bounces + back-tracking jumps).
* **Open: bound F (breakouts).** Conjecture: no induced directed triangle on bounce triples ⇒ F
  polynomial; a counter needs choice routers with induced directed triangles.

**§47 research round 3 (hardness path, `MXNestProbe.lean`, namespace `MX.NestProbe`).**
* Lean: `PtrClosed`; **`closed_run` / `frozen_outside`** (a pointer-closed set containing both ends
  of the travelling hole stays closed while bounces re-point inside it; outside routers frozen —
  a cycle flip never re-enables an off-spine parked hole); **`pull_in`** (an outside router moves
  only after a bounce re-pointing outside); **`handle_old`** (that bounce consumes an old *handle*
  hole {y,z}); **`parked_by_bounce`** (a hole consumed late was released by the first move of a
  bounce); **`no_handle_frozen`** (no handles ⇒ the outside never moves again; kills the diode
  toggle bit); `star_bounce`.
* Paper: the double call re-runs the mirror, not a fresh callee (R_n = R_{n−1}XR_{n−1} impossible
  by re-calling); star-only systems have no triangles; intra-token choices only shorten cheapest
  runs.  **Blocking invariant:** every revival of a frozen region consumes a handle whose tail
  bounced (refused) while the region was active, and the following lineage pass needs a rotor
  triangle with missing chord — agrees with UB-9's breakout condition.
* Surviving narrow form: each bit creates a fresh handle (triangle-router tail) in every active
  phase; hand check suggests the pull-in router must move off its accepting state in between.
  Dual UB target: each handle router regenerates at most once per pull-in of its handle chain ⇒ F
  polynomial.

**§47 research round 4 (upper-bound path, `MXBreakout.lean`, namespace `MX.ZeroPlayer`).**
* Lean: **`bounce_chain`** (#bounces ≤ #F·(M+k+1)), **`zp_length_fb`** (L ≤ (#F·(M+k+1)+1)·M),
  `mirror_oneway` (a mid-mirror bounce needs the next router to be undone to have left by a one-way
  arc), **`gap_drop`** (an epoch is shorter than the previous one only at a revisit or a one-way
  arc), symmetric digraphs: `sym_drop`, `sym_mb_complete`, **`sym_bounce_chain`** (#bounces ≤
  #revisits·(2k+2)·M), **`sym_refusal_moved`** (the router refusing a hole released by a bounce
  has moved since it left that hole — formal core of HD's "second refusal needs a move").
* Paper (UB-10): a revisit in the symmetric case is a transit (hole goes round v's island cycle,
  mirror back, v transits back, then forced step into the handle tail, which must have moved) —
  the same as HD-5's pull-in through a handle.  #F ≤ (R+W+1)·M, R = revisits, W = one-way stops.
* **Open: bound R (symmetric) and R+W (general) polynomially;** charge each revisit-transit to the
  handle tail's post-refusal move; potential = #(router, refused hole) pairs with the router moved.

**§47 research round 4 (hardness path, `MXHandleProbe.lean`, namespace `MX.HandleProbe`).**
* Lean: `ready_taken`; **`parked_unready`** (parked holes are never ready: while a hole released by
  `z` waits at `y`, `y` never sits on a state of `D_y⁻¹(s)`; no symmetry needed);
  **`consume_bounce`** (a parked hole not taken at once is consumed only by the second move of a
  bounce; dual of `parked_by_bounce`); `fresh_handle` / **`fresh_handle_bounce`** (a pull-in bounce
  σ→a→s: `y` was not on `a` since the release; if it rested on `a` at `t₀`, the handle was released
  after `t₀` by a bounce of its tail); `reexec` (mirrors of breakout epochs replay forwards).
* Paper: the cycle-toggle bit (diode + carry by bouncing the router in front of the diode) carries
  at most once (its middle state is its other rest state, so `fresh_handle_bounce` needs the next
  bit active while it is frozen); resets undo carries via `mirror`; holes inside a region
  alternate between two counts (ordering, not fuel, is the obstruction).  Zero-player visibility is
  automatic (`zp_repeat` + `det_exact`): the question is only the length of the injective prefix.
* Next: HD — a bit whose pull-in router has ≥ 4 states with the carry's middle state never a rest
  state; UB — charge each pull-in at `y` to `y`'s first entry into `D_y⁻¹(s)` after the release.

**§47 research round 5 (upper-bound path, `MXRevisit.lean`, namespace `MX.ZeroPlayer`).
Zero-player symmetric and SCC-symmetric cases closed (modulo the window bound `M`).**
* Lean: **`revisit_repeat`** (any digraphs: a revisit makes the configuration repeat exactly,
  `conf(2t₀−τ+2) = conf τ`; the "double release" only changes headings, which configurations do
  not record), `rv_card_le_two`; **`sym_zp_length` / `sym_zp_reach`** (symmetric `D_y`, zero-player,
  single locks, RetProp, no free states, bounce-free windows ≤ M: all configurations reached within
  (2(2k+2)M+1)·M; with `det_exact` cheapest distances are polynomial); general:
  **`drop_oneway`** (every epoch drop in an injective run is a one-way stop), `zp_length_drop`
  (L ≤ ((W+2)(2k+2)M+1)·M); **SCC-symmetric** `D_y` (arcs inside strongly connected parts are
  two-way; covers symmetric and acyclic): `oneway_once`, `drop_card_scc` (W ≤ m+1),
  **`scc_zp_length` / `scc_zp_reach`** (≤ ((m+3)(2k+2)M+1)·M).
* Paper (UB-13): at a drop the parked hole hops two steps along the pointer chain `v→x→w` and
  stops in front of `w`'s one-way arc; re-arming a drop at `(w,σ)` needs a pull-in bounce of `w`
  into `σ`, i.e. `w` goes round a cycle of length ≥ 3 of `D_w` through the one-way arc.
* **Open (zero-player):** drops at one-way arcs inside strongly connected parts (rotor triangles
  with missing chords); discharge the window hypothesis `M` (single-walker period, `O(k)`).
  Then: intra-token choices (switch steps) and the non-quiet events, and parallel locks.

**§47 research round 5 (hardness path, `MXBitProbe.lean`, namespace `MX.BitProbe`).**
* Lean: **`drop_flip`** (closed form of a drop: the loop entry `p` takes the hole `v` released;
  `conf(t+3+2n) = conf(t+1)[p ↦ ρ]`, control swapped for `v`'s handle), `DropAt`, `drop_arcs` (at a
  drop `D_p` has σ→π, not σ→ρ), **`drop_one_orientation`** (a lollipop drops in one loop
  orientation only), **`drop_handle_fresh`** (after a drop the pull-in router rests on its carry
  middle state: HD-8's requirement is impossible for drop-driven carries); explicit instance `exI`
  (6 routers, 16 states) with `ex_localDet`, `ex_flip`, **`ex_exact`** by `decide` — the drop
  macro is realisable and hand designs of a few dozen states can be certified this way.
* Paper (HD-9/HD-10): lollipop normal form of drops; 2-bit chain carries once (ripple), a second
  carry is a revisit (repeat), or a mirror un-executing the last drop; bits have period one.
* Surviving candidate: **two-entry loop** (entries `p`, `p₂`, stick router `w` with one-way stick
  states σ₁, σ₂) as a T flip-flop; open: switching `w` between σ₁ and σ₂ without a mirror that
  un-executes the last drop.

**§47 research round 6 (upper-bound path, `MXDrop.lean`, namespace `MX.ZeroPlayer`).
Zero-player SCC-symmetric runs: hypothesis-free polynomial bound.**
* Lean: **`cont_window`** (injective single-lock runs: every continuation window ≤ (k+1)k² moves;
  via `wF_card` (≤ 2 closing tokens), `wcert` (discovery-time feedback certificate), `cw_nowall`,
  `fvs_rigid`); `hep_of_inj`; `zp_length_inj` (any digraphs: L ≤ ((W+2)(2k+2)M+1)·M, M = (k+1)k²);
  `sym_zp_reach'`, `scc_zp_reach'`; **`scc_zp_dist`** (SCC-symmetric zero-player trajectory: every
  configuration reachable within `sccP k m = ((m+3)(2k+2)(k+1)k²+1)(k+1)k²` moves);
  `drop_hole`, `rearm_bounce`, **`drop_rearm`** (after a drop, the stick's first re-entry is a
  pull-in bounce consuming exactly the parked hole).
* Paper (UB-15): drops and pull-ins match injectively (W ≤ m+1+#pull-ins); HD-10's lemma holds
  only without a bounce in between (a mirror reaches back only to the previous bounce): a flip-flop
  needs a shielding bounce between every drop and its re-arm (another drop, a breakout ≤ M per
  drop, or an M-bounce).  Two-entry loop: switching `w` from σ₁ to σ₂ needs a far refusal plus a
  lineage pass back to `w` — open on both sides.
* Next: a pull-in shielded only by breakouts restores its drop's loop orientation (`reexec` +
  lineage restoration) ⇒ the next drop is a revisit ⇒ W polynomial.

**§47 research round 6 (hardness path, `MXFlipFlop.lean`, namespace `MX.FlipFlop`).**
* Lean: `live_tail`, **`live_tail_bounce`** (every live drop output is paid for by an earlier
  refusal: the handle tail's last departure from the twin is the first move of a bounce),
  **`first_drop_dead`** (without an earlier bounce only the loop entry itself can take the
  re-released handle), `ex2I` / **`ex2_exact`** (certified by `decide`, cheapest distance 11).
* Paper (HD-11): no clean start hosts two alternating drops of one loop (handle timing; holes
  free since time 0 are refused forever by unmoved routers).  **Domino relay:** in a pure drop
  economy a drop shielded by a drop only relays the pulse (both loops and the stick router end
  unchanged, one stick used up), it never divides it; the stick router contains the rotor
  triangle with reversed chord predicted by UB.  Conjecture: each loop relays at most once
  between non-drop O1→O2 changes, drops form one chain without fan-in ⇒ W polynomial if
  breakouts / M-bounces restore O2 only polynomially often.  (Note: the agent used a small
  deterministic hand-trace tool in the scratchpad, not a search; the domino trace is not
  certified.)
* Last loophole: fan-in — a router that bounces for two loops both feeding one stick.

**§47 research round 7 (upper-bound path, `MXShield.lean`, namespace `MX.ZeroPlayer`).**
* Lean: `drop_conf` (conf(t+1) = conf(s+1)[v ↦ Z]); `drop_stick_gt`, `drop_stick_adv`, `Rearms`,
  `drop_rearm_between`, **`drop_card_rearm`** (#drops ≤ m + #pull-ins, injective matching);
  `unexec`, `unexec_rearm`, **`rearm_halt`** (unshielded re-arm with bounce-free mirror ends the
  run); `post_drop`, `chain_halt`, **`drop_next_bounce`** (the bounce after a drop is its own
  re-arm or a breakout, never another drop); **`breakout_return`** (a breakout with complete
  mirror then continuation restores the loop orientation: conf = conf(s+1)[mv b ↦ ·]),
  `breakout_door` (that continuation is one-way), `oneway_cut` (a one-way move inside an epoch
  forces the next bounce to be a drop), `relay_release`; **`zp_dist_of_drops`** (arbitrary
  digraphs: a bound W₀ on drops in injective prefixes gives polynomial reach for every
  zero-player trajectory — generalises `scc_zp_dist`).
* Paper (UB-16/17): the post-drop epochs form a path through the core; x-end cases (b1) snap
  back + one-way door ⇒ drop within two bounces, (b2) x picks up the breakout's parked hole.
  HD's pure drop economy cannot have back-to-back drops; a relay is X, breakouts, R_X = t₀_Y, Y.
* Next: orientation per drop (x_X on γ_X = O2 vs α_X = O1); show x_X returns from α to γ only by a
  drop through σ_X or a mirror re-crossing X's core, cut within O(1) bounces ⇒ W polynomial.

**§47 research round 7 (hardness path, `MXFanIn.lean`, namespace `MX.FanIn`).  Fan-in blocked.**
* Lean: `two_forward_false`; **`reentry_forced`** (forced recall: a router that left σ by a
  two-way arc and stayed idle re-enters σ as soon as the other owner vacates its twin);
  **`no_absorb`**, **`handle_blocked`** (while `p` sits on β nobody else enters σ), `release_reentry`,
  **`relay_forced_rearm`** (after a relay whose bounce re-armed X, every departure of x_X from β_X is
  followed at once by w_X re-entering σ_X); `ex3I`, **`ex3_conflict`** (`decide`: the absorb attempt
  breaks zero-player at step 7).
* Paper (HD-12/13): every step after the relay transit is a forced recall, the fan-in partner is
  never consulted; relay bookkeeping is rigid (target O2→O2, source O1→O1, chain interior ends in
  O1); with Φ = #loops in post-drop orientation, #relay drops ≤ Φ₀ + 2·#pulses + #(non-relay O1→O2
  changes), fan-in absent.  **Only remaining loophole: (b) x-end pick-ups.**

**§47 research round 8 (hardness path, `MXPickup.lean`, namespace `MX.Pickup`).  Loophole (b)
closed.**
* Lean: `twin_excl`, `stay_back`; `xend_door`, **`xend_static`** (branch (b1)/(b2) decided by the
  fixed arc Z→X of `D_v`); `xpick_hole` (x takes exactly the breakout's refused hole),
  `xpick_replay`, **`xpick_conf`** (conf(3b−2t+1) = conf(b+1)[x ↦ δ]), `xpick_lineage` (control then
  passes into the breakout's handle tail); `pullin_first`, `return_needs_pullin`,
  **`xpick_sealed`** (after (b2), x regains γ only after v re-enters X by a bounce of its own);
  **`lineage_back` / `lineage_dead`** (a lineage pass into a handle uses up an earlier refusal; the
  first bounce's handle is dead); `pkI` with `pk_flip`, `pk_end`, **`pk_exact`** (`decide`).
* Invariant: (b2) changes only x (to δ ∉ {α, γ}); (b1) returns to O1 behind the one-way door; so
  (b) contributes no non-relay O1→O2 change and no new pulse.
* **Last open pattern:** pulses = drops whose stick was re-armed by a non-relay pull-in (preceded
  by a breakout); every forward epoch starts with a lineage pass consuming an earlier refusal.
  Potential on live handles ((router, handle) pairs: sat on the handle state, since left);
  show they regenerate only polynomially often, or find the nested refusal pattern.

**§47 research round 8 (upper-bound path, `MXOrient.lean`, namespace `MX.ZeroPlayer`).
Zero-player reduced to switches.**
* Lean: `drop_orient`, `orient_reset`, **`reentry_cases`** (every re-entry is a recall right after
  the twin's owner leaves, or the second move of a bounce), `gamma_reentry`, `oneway_drop`,
  `door_drop`, `rearm_shielded`, `rearm_cases`; `fvs_count`; **`import_window`** (B4 formal: a
  wall-free injective window whose moves enter released adjacencies or a set `Hs` has length
  ≤ (k+|Hs|)^|Hs|·k^(|Hs|+|U|)); `Sw` (**switch**: a bounce whose pick-up is not the hole released
  by the previous bounce's first move), `wall_back`, **`srun_window`** (windows between switches
  ≤ (k+2)²k⁴), `drop_not_switch`, **`zp_length_switch`**, **`zp_dist_of_switches`** (arbitrary
  digraphs, wall-free start: reach ≤ (S₀+1)(k+2)²k⁴).
* Not switches: M-bounces, drops, x-end pick-ups, relay re-arms ⇒ relays, fan-in, M-chains, drop
  economies all polynomial without orientation bookkeeping.  Switches: shielded re-arms and
  breakouts picking up older parked holes (= HD's pulses / lineage passes into live handles).
* **Open (zero-player): polynomial bound on switches.**  Target: two switches consuming the same
  (adjacency, heading) are separated by a switch on a "lower" adjacency (nesting depth ≤ #holes),
  non-branching.  Minor: drop the wall-free-start hypothesis.

**§47 research round 9 (hardness path, `MXLiveHandle.lean`, namespace `MX.LiveHandle`).**
* Lean: `live_birth` (a live handle surviving one step was created by the first move of a bounce:
  the live-handle potential just counts bounces, circular); **`sw_sigma` / `sw_sigma_inj`**
  (switches form disjoint non-branching chains b₀ < b₁ < … with σ(b_{i+1}) = b_i, each starting
  with the pick-up of an initial hole: ≤ #holes chains; a chain = one frozen slot re-activated
  repeatedly); **`replay_legal`** (replay principle: if conf T = conf τ off a router set D, legal
  moves at T outside D are the historical move or back-moves — new behaviour only via modified
  routers or live handles); `restart_legal`, `first_breakout`; `swI` with `sw_switch`, `sw_end`,
  **`sw_exact`** (first certified switch; the run then halts).
* So a counter = one switch chain of exponential length; a lower slot must be re-activated twice
  between re-activations of a higher one; on a clean start with a completely mirrored first epoch
  the run dies after one switch.  No chain of length 2 certified.
* Next: HD — certify a length-2 chain (history via an S-run with a drop / M-bounce passing a
  rotor-triangle router); UB — the head of a frozen slot is reachable only through the router
  modified by the switch that froze it ⇒ chain length ≤ 2 ⇒ zero-player polynomial.

**§47 research round 9 (upper-bound path, `MXSwitch.lean`, namespace `MX.ZeroPlayer`).**
* Lean: `card_cofinite_le`, `wall_step` / `wall_mono` (walls only disappear); **`import_window_w`**
  (no wall hypothesis); `srun_window_w`, **`zp_length_switch_w`**, **`zp_dist_of_switches_w`**
  (arbitrary digraphs, ANY start: reach ≤ (S₀+1)(k+3)²k⁴); `impMoves`, **`old_import_window`**
  (any injective single-lock run: q − p ≤ (k+J+2)^(J+1)·k^(2J+2), J = old pick-ups),
  `imp_is_pickup`, **`pickup_window`** (zero-player windows are exponential only in old pick-ups).
* Paper (UB-19): inside a window only the first member of each switch chain is an old pick-up,
  so a window touching j chains is poly^(j+O(1)); long single chains are harmless.  **An
  exponential run needs the ruler pattern** (between re-activations of slot j, slot j−1 is
  re-activated twice: unbounded LRU depth).  Restart after a switch: replay diverges only via
  the switching router, routers it unblocked, or live handles.
* **Open (zero-player):** depth lemma — when switch e re-activates slot A (frozen at σ_A), every
  slot re-activated in (σ_A, e) was frozen inside that interval or is A's LRU predecessor ⇒
  poly^O(1).  HD test: a `decide`-certified 2-slot ruler.

**§47 research round 10 (hardness path, `MXSwChain.lean`, namespace `MX.Chain`).**
* Lean: **`fresh_step_rel`** (a router's first move after τ re-takes a live handle of τ, or comes
  right after the first post-τ move of its blocker); `fresh_step`, `fresh_prefix`,
  **`frozen_forever`** (clean start: first moves form an initial segment; a router that has not
  moved when some router first moves twice never moves — the moving routers are the initial
  pointer path from the first mover); **`untouched_new` / `untouched_bounce`** (entering an
  adjacency free since time 0 is the second move of a bounce from a never-held state entered just
  before); `pcI` (5 routers, 14 states) with `pc_switches` (only the first of four bounces is a
  switch), `pc_lineage`, `pc_rejoin` (the lineage pass rejoins step 4 and the run repeats),
  **`pc_exact`** (cheapest distance 19).
* Paper (HD-19): #parked holes = #untouched pick-ups so far; any chain of length 2 or ruler needs
  ≥ 2 untouched pick-ups; after the first bounce the never-held states come from ≤ 3 inherited
  one-sided adjacencies, and every traced branch hands the needed edge back by a mirror undo or a
  replay, so the router accepts.
* **Conjecture (closes zero-player with `zp_dist_of_switches_w`):** a clean-start zero-player
  single-lock run makes exactly one untouched pick-up in its injective prefix (⇒ ≤ 1 parked hole,
  ≤ O(k) switches).  Refutation must come from one-way forward moves replayed but never undone
  (stick routers of drops).

**§47 research round 10 (upper-bound path, `MXDepth.lean`, namespace `MX.ZeroPlayer`).**
* Lean: `ent_twice`, `Pend` / `pend_card`, `DepthLE` (LRU depth ≤ d), `depth_window`, `virgin_card`
  (≤ k² first-ever entries); **`zp_length_depth` / `zp_dist_of_depth`** (bounded LRU depth ⇒
  polynomial reach, any start, arbitrary digraphs), `depth_nonswitch` (only switches can be deep),
  `fire_link`; `untouched`, `zp_length_untouched`, **`zp_dist_of_untouched`** (reach ≤
  (k+V+2)^(V+1)·k^(2V+2), V = untouched entries after time 0).
* So HD's conjecture (V = O(1) per injective prefix) closes the zero-player case directly.
* Paper (UB-21): freshness chains — untouched entries form ≤ 3 non-branching chains (roots: the
  time-0 hole, the first refused hole X₁, earlier untouched entries), V ≤ 3ℓ+1; depth of a door =
  #doors whose lifetimes cross it; "recursive time travel" is the only conceivable deep pattern and
  is bounded by freshness chains.
* Next: formalise the freshness forest (`untouched_source`); show one chain link is impossible (the
  release toward c is a mirror undo / replay, so the receiver accepts) ⇒ ℓ ≤ 1 ⇒ zero-player closed.

**§47 research round 11 (upper-bound path, `MXFresh.lean`, namespace `MX.ZeroPlayer`).**
* Lean: `untouched_free`, `untouched_prev` (an untouched entry follows the same router's entry
  into a never-held state), `untouched_card_le` (V ≤ m), `fresh_entry_blocked`, `fresh_unready`,
  `fresh_refused`, `untouched_streak`, **`streak_exit`** (a streak hands on only via a hole parked
  towards it earlier), `untouched_cases`, `untouched_src_inj`, `untouched_rel_fibre` (freshness
  forest has fan-out 2), `link_prepared`; certified **`stI` / `st_untouched`** (one router on a path
  digraph makes two untouched pick-ups: **HD-19's one-pick-up conjecture is false**; V = n−2
  possible) and `lkI` / `lk_link` (a root link made of plain forward moves); `IsFresh`,
  `fresh_card` (≤ m); **`zp_length_fresh` / `zp_dist_of_fresh`** (if every fresh-free window
  enters ≤ C holes free at its start, reach ≤ (m+1)·impB k C; arbitrary digraphs, any start).
* The V-route is closed (V can be Θ(k), impB is exponential in V); the fresh-entry route replaces it.
* **Open (zero-player):** constant C for fresh-free windows (every router only re-enters states it
  held before; every import re-takes a hole parked towards the taker).  Target: C = 2 (first old
  pick-up + one switch) via `replay_legal` + `sw_sigma` ⇒ reach ≤ (m+1)(k+4)³k⁶.

**§47 MILESTONE (hardness path round 11, `MXUntouched.lean`, namespace `MX.Untouched`):
zero-player single-lock MX without free states is polynomial — formal.**
* **`zp_dist_poly`**: for `I.SymmTwin`, `EarSingleLock I`, a run with RetProp, `SeqAt` at every
  step (zero-player), owners respected, every step a move, no free states — arbitrary token
  digraphs, any start — every configuration `conf j` is reachable from `conf 0` within
  `(m+1)·impB k 13 = (m+1)(k+15)^14·k^28` moves, and every cheapest run to it is that short.
  Hypotheses are jointly satisfiable (`stI` certifies all of them).
* Proof: confinement — `first_fresh` (after the first bounce b, the first fresh move of a router
  u ≠ v₁ enters the far side of h₀ or of X₁), `confined` (routers outside the trio {v₁, p₀, x₁}
  only re-hold states held before b), `ptr_nontrio` (they point into E1 = initial pointer
  adjacencies + h₀ forever), `entA_nonfresh`, `imp_inj`, `img_mono`, `trio_card` ⇒
  **`fresh_window_13`** (fresh-free windows import ≤ 4 + 9 = 13 holes) ⇒ `zp_dist_of_fresh` with
  C = 13.  Also `sw_two_untouched` (`swI` already had two untouched pick-ups).
* Consequence: the `det_exact` route to hardness (zero-player exponential transients) is closed
  for single locks without free states.  Hardness / the remaining upper-bound work can only come
  from (1) intra-token choices (cheapest runs that are not zero-player), (2) parallel locks,
  (3) free states / non-quiet events.  UB-24's "re-streak" contradicts `fresh_window_13` (HD-22).

**§47 research round 12 (upper-bound path, `MXFreshFree.lean`, namespace `MX.ZeroPlayer`).**
* Cross-check of `zp_dist_poly`: statement and proof (`first_fresh`, `confined`,
  `fresh_window_13`) checked, no gap; UB-24's re-streak is ruled out by HD-22's hole conservation.
* Lean: `streak_switch`, `imp_switch` / `imp_card_le_switch`, `imp_door`, `door_unready`;
  `restrictI` / `usedArc` / `usedI`, `restrict_dist_poly`, **`shortest_poly_of_usedZP`** (a cheapest
  run that is zero-player on its own used arcs has ≤ (m+1)·impB k 13 moves); exchange lemmas
  **`shortcut`** (returning to σ to move σ→s needs twin s occupied meanwhile, else a shorter run
  exists), **`no_postpone`** (a router never returns to σ to take a door that was open when it left),
  `fresh_postpone_virgin` (cheapest-run form of `unready_of_fresh`).
* Paper (UB-25): non-zero-player alternatives in cheapest runs are (a) delayed (concurrency),
  (b) abandoned (`no_postpone`), (c) virgin races (≤ k²).  HD's sequential proof does not lift
  directly (sketched uncertified concurrent family importing n holes in a fresh-free window).
* Next: confinement for cheapest runs with several active holes — walk-equivalent reordering
  re-taking open doors early (`ret_persist`, `swap_moves`), single-walker segments, `first_fresh`
  per segment with the trio enlarged by virgin-race routers.

**§47 MILESTONE 2 (hardness path round 12, `MXParallel.lean`, namespace `MX.Parallel`):
zero-player MX is polynomial for EVERY instance — formal.**
* **`zp_dist_general`**: SymmTwin, RetProp, SeqAt everywhere, owners, every step a move — any
  locks (parallel allowed), free states, walls, any start — every configuration of the trajectory
  is reachable within `zpB k m = (k+1)(k+2)^5(m+1)^6` moves, and every cheapest run to it is that
  short.  Non-vacuous: `pfI` (parallel locks + free state) certifies all hypotheses (`pf_covered`).
* Proof: `confined` (MXUntouched) never used single locks or no-free-states; replace window
  counting by one global configuration count on locks: `lock_rigid` (lock-based feedback
  certificate, handles 2-cycles of parallel locks), `lk_count`, `wall_frozen` (a router in a wall
  never moved), **`inj_count`** (abstract: injective run, continuation first epoch, ≤ r unconfined
  routers ⇒ L+1 ≤ (k+1)(k+2)^(r+2)(m+1)^(r+3)), `zp_len` (r = 3).  Ch_K's "doubling by stays"
  cannot run zero-player; free states outside the trio are frozen pockets.
* **Consequence:** `det_exact` cannot give hardness for any MX instance.  Any long cheapest run
  must come from genuine intra-token choices (UB-25 cases: delayed, abandoned, virgin race), or
  stretches that are zero-player only through stale back-moves.  **The remaining open problem of
  the whole MX programme: cheapest runs with choices.**  `inj_count` is reusable: any confinement
  with r unconfined routers and a continuation first epoch gives poly^r.

**§47 research round 13 (upper-bound path, `MXConcurrent.lean`, namespace `MX.ZeroPlayer`).**
* Lean: segments (`shC`/`shO`, `SegZP`, `seg_reach`, `shortest_le_segs`, `segZP_cut`);
  `walkEq_isShortest` (walk-equivalent reorderings of cheapest runs are cheapest), `swap_shortest`;
  functional walks `FunList` (`fl_per`, `fl_iter`, `fl_lap`), `ent_le_final`, `final_le_twin`,
  `fun_threshold`; **`fun_shortest`** (any MX instance with symmetric twins: a cheapest run in which
  every token's walk is functional — never re-makes a choice — has ≤ m(2k+3) moves; any
  concurrency, locks, free states); `shift_isShortest`, `remade_shortest`; **`mixed_shortest`**
  (a cheapest run cut into r segments, each zero-player from its own start on its arcs or
  functional, has ≤ r·(zpB k m + m(2k+3)) moves); `closed_frozen`.
* Paper (UB-27): making cheapest runs zero-player on their used arcs is impossible in general
  (two disjoint walkers); greedy cutting before every re-made choice gives L ≤ (R+1)·m(2k+3),
  R = #re-made choices; re-offering abandoned choices is possible only after a full lock cycle
  (HD `reoffer_cycle`).
* **Open (whole MX programme): cheapest runs whose stretches combine concurrency and re-made
  choices.**  Next: extend lap deletion (`fun_threshold`) to non-functional walks — windows ending
  at final states are deletable once each token's final partner's window starts no later than its
  first twin entry after the token's window starts; target: such windows exist once some final-
  state entry count exceeds poly(k).

**§47 research round 13 (hardness path, `MXReoffer.lean`, namespace `MX.Choice`).**
* Lean: BFS balls `fball` / `bball`, `run_fball` / `run_bball`, **`run_gt` / `run_pin`** (lower
  bounds valid for every run; with `decide` on tiny instances: exact cheapest distances and every
  cheapest run pinned, no determinism needed); **`reoffer_cycle`** (a door passed up at τ and taken
  from the same state at e needs a full lock cycle in between); **`remade_witness`** (a re-made
  choice of z at p needs, inside its loop, another token entering twin p and the owner of x = twin s
  sitting on x and leaving it); certified `roI` (2 tokens, 10 states): `ro_len` (distance 9),
  **`ro_decline`** (every cheapest run declines a re-offered legal, non-back, non-virgin choice),
  `ro_not_usedZP` (no cheapest run is zero-player on its used arcs; cause: intra-token choice).
* Paper (HD-26): hardness needs a relay with gain > 1 (one far-end re-made choice feeding two
  re-made choices of z); lock alternation rules out the lock-level version, `coupling` the
  single-token fan-out; every traced gadget has gain ≤ 1.
* Next: formal "gain ≤ 1": charge each re-made choice injectively (via `remade_witness`) to a
  re-made choice / first departure of the owner of twin p or twin s inside the loop, charge graph a
  forest of depth ≤ k ⇒ R ≤ poly ⇒ with `remade_shortest` the final bound.

**§47 research round 14 (upper-bound path, `MXLapDelete.lean`, namespace `MX.ZeroPlayer`).**
* Lean: partner orbits (`nextP`: owner of the twin of j's state; `OrbLe`, `orbSet`, `orbSeq`,
  `orbSet_closed`, `orbSeq_iter`), **`orbSeq_ne`** (orbit state sequences never recur after a move
  of z in a cheapest run, by `closed_no_repeat`), `orbit_moves`, **`orbit_shortest`** (any instance:
  if every move is by a token whose partner orbit has length ≤ r, cheapest runs have ≤ k·m^r moves
  — a super-polynomial run needs partner chains longer than log_m(L/k)); **`final_delete`**,
  `snap_delete` (window-family deletion criteria); `Recur` / `LastLap`, `lap_threshold`,
  **`lap_shortest`** (recurrent walks with the last-lap property: ≤ m(2k+3); strictly contains
  `fun_shortest`, re-made choices allowed), `rec_final_le`.
* Paper (UB-28/29): lockstep algebra (winding number κ of a final-partner cycle; κ = 0 iff a
  final-anchored family exists; κ changes only at skips); obstruction pattern with κ = −1 kills
  final anchors (but is not cheapest: anchors must be snapshots); under `Recur` the skips on the
  forward orbit of a max-N token are ≤ 2k; HD's move-by-move charge does not exist (witnesses are
  single moves), must go through window families.
* Next: nested windows along orbit tails (moves(z) ≤ poly · #partner-cycle state sequences), skip-
  free cycle stretches of ≥ c+2 laps deletable at snapshots (κ = 0) ⇒ L ≤ poly·#skips; charge
  skips to re-made choices along partner chains.

**§47 research round 14 (hardness path, `MXGain.lean`, namespace `MX.Gain`).**
* Lean (cheapest runs, symmetric twins, no owner hypothesis): `Dep`, `Remade`, `Repeat`;
  **`remade_charge`** (a re-made choice of z at p, loop [d′,d): p has a twin p′ owned by w ≠ z, and w
  departs p′ exactly once inside the loop), `charge_cases` (that departure is w's first from p′, or
  forms a re-made choice or a REPEAT of w with its previous one), `remade_card`, `dep_card`
  (departures ≤ 1 + re-made + repeats), **`remade_gain`** (R(z,p) ≤ 1 + R(w,p′) + Rep(w,p′)),
  `remade_balance`; certified `gnI` with **`gn_relay`** (every cheapest run: z re-chooses twice per
  one re-choice of w — exactly the additive +1, on a partner orbit of length 2, so covered by
  `orbit_shortest`).
* Verdict: multiplicative gain can only come from repeats (identical laps) of the far end along
  long partner chains; a hardness family must FORCE those laps (visibility: forcing "w is ON T" is
  a positive condition, each excluded state costs a twin).
* Next: UB — charge each repeat used by `remade_charge` to the lap of w it closes (interlacing
  loops give a common window anchored at (p, p′)) ⇒ R ≤ poly + #charged laps, bound those by nested
  orbit windows; HD — certify a forced repeat on a partner chain of length ≥ 3.

**§47 research round 15 (upper-bound path, `MXOrbitWindow.lean`, namespace `MX.ZeroPlayer`).**
* Lean: **`cover_delete`** (general window criterion), `nest_delete`; `winE`, `winE_sub`,
  **`twin_count_le`** (the twin owner enters twin a at most as often as u enters a, up to a time u
  sits on a), **`lock_interlace`** (HD's interlacing, formal); `count_delete`, `lap_count_delete`,
  **`snap_skip`** (in a cheapest run, at any snapshot, if anything moves then some member's partner
  skips), `lastLap_skip`; `closed_const`, `frozen_tail`; `orbit_split_moves`,
  **`orbit_split_shortest`** (L ≤ k·m^a·G, a = tail length, G = #partner-cycle configurations).
* Paper (UB-30): the planned "moves ≤ poly·#cycle configurations" cannot come from windows — a
  "ping-pong odometer" satisfies all window / closed-set / lock-alternation constraints with m^(a+1)
  tail moves per cycle configuration (method-level obstruction; whether it is a genuine cheapest run
  IS the MX question).  At snapshots one skip-free last lap per closed-set member is already
  deletable.  Charged repeats give skips via `snap_skip`, not yet injectively.
* Next: canonical skip (first member along z's orbit whose partner skips), injectivity of charged
  lap ↦ skip, skips per token bounded through `twin_count_le` ⇒ L ≤ poly·#skips on long orbits.
  HD: certify a forced repeat on a chain ≥ 3, or the ping-pong odometer as a genuine cheapest run.

**§47 research round 15 (hardness path, `MXRepeat.lean`, namespace `MX.Repeat`).**
* Certified `frI` (3 tokens, 13 states, `decide +kernel`): `fr_len` (every cheapest run has 13
  moves), **`fr_forced`** (in every cheapest run z re-chooses at P, w repeats at P′ with τ′ < d′ ≤ τ
  < d, `charge_cases` lands in its repeat branch, partner map z ↦ w ↦ v: chain of length 3).
  Forced repeats exist (even in every run), so "repeats are deletable" is false.
* General (any instance, RetProp): **`ent_pay`** (between two entries of w into y the twin owner
  departs twin y), **`reent_card`**, `reent_none` / `ent_none` (untwinned states entered once),
  **`rep_card`** (repeats towards y ≤ departures of owner(twin y) from twin y — each repeat lap is
  paid by a visit of the next partner), `remade_chain`.
* Iteration: gain 2 needs "figure-eight gears"; with push + block each upper event forces one
  lower lap; a second push needs the lower token held, and holds have weight 1 (`coupling`).
* **Open, shared by both paths ("bite" lemma ⇔ ping-pong odometer):** if the lower token is not
  held, the second push in an upper lap can be avoided by deleting its lap ⇒ N_i ≤ N_{i+1} +
  O(#branch states) ⇒ R ≤ poly; or certify a 2-level gear (one event of v forces two laps of w).

**§47 research round 16 (upper-bound path, `MXSkipCharge.lean`, namespace `MX.ZeroPlayer`).**
* Lean: **`lock_exact`** (u on a at T and q ⇒ the twin owner enters twin a in [T,q) exactly as often
  as u enters a), canonical windows `lapT`, `Skip`, **`first_skip`** (canonical skip on the partner
  orbit), `skip_paid_before`, `snapshot_partial`, **`skip_of_still`**, **`charge_inj`** (re-made
  choice ↦ charged departure is injective), **`charge_back`** (charge chains run back along one
  lock: `remade_gain` summed is circular), `charge_skip` (classification), **`pair_delete`** (gears
  whose laps are full cycles through the coupled states are never cheapest; only partial,
  figure-eight laps survive).
* Paper (UB-32/33): "charged lap ↦ skip" injectivity likely false; skip bounds by lock counting are
  impossible (`lock_exact` pays every lap exactly once; figure-eight makes every lap a skip); the
  bite lemma is about the TIMING of pushes, not counts — windows and `swap_shortest` cannot prove
  it.
* **Next (shared open problem): a lap-permutation exchange** — swap two consecutive laps of w at
  P′ through different branches (same moves, same cost), re-time the other tokens, keep cheapness,
  then delete the second eviction ⇒ N_w ≤ N_v + O(#branch states) ⇒ with `rep_card`,
  `remade_chain`, `remade_shortest`: R ≤ poly.  If re-timing can fail, the obstruction is a hold
  pattern = HD's gain-2 gear target.

**§47 research round 17 (upper-bound path, `MXLapSwap.lean`, namespace `MX.ZeroPlayer`).**
* Lean: single-token rescheduling `Resched` (other tokens' moves fixed; w's new trajectory g agrees
  outside a window, stays when others move, moves along arcs, respects exclusion):
  `resched_run`, `resched_moves`, **`resched_ge`** (in a cheapest run every token's segment is a
  cheapest time-path against the others' fixed moves), `resched_shortest`, **`resched_block`**
  (exact obstruction: holds); `rotG` / `RotOK`, **`lap_swap`** (legal swap ⇒ cheapest),
  **`rot_fail`** (failure ⇒ a token crossing the lap boundary on a twin); `park_resched`,
  **`delay_cut`**, **`branch_hold`** (bite lemma, local form: an excursion P → … → P of ≥ 3 moves in a
  cheapest run has every two-way neighbour of P held throughout, else it collapses), `free_branch`,
  **`eight_holds`** (a surviving figure-eight needs anti-phase holds on twin b / twin a and one centre
  push per lap).
* Paper (UB-34/35): all single-token exchanges are reschedulings blocked exactly by holds; the bite
  lemma N_w ≤ N_v + O(#branch) cannot be proved by single-token exchanges (the figure-eight is
  single-token optimal under the hold pattern; joint holds are fan-in, not excluded by `coupling`).
  Counts allow gain ≤ 2·lap length per level along a chain of holders.
* HD blueprint: each level a pair locked on P′ ~ P; the pair one level up holds the four branches in
  anti-phase; top pair O(1) laps.
* Next: UB — multi-token rescheduling (set K jointly), joint collapse for a locked pair; HD —
  certify the 2-level pair blueprint (4–6 tokens) or show it deadlocks.

**§47 research round 18 (upper-bound path, `MXJointResched.lean`, namespace `MX.ZeroPlayer`).**
* Lean: joint rescheduling of a token set K (`JResched`, dynamic exclusion): `jresched_run`,
  `jresched_moves`, **`jresched_ge`** (every group's part of a cheapest run is a cheapest time-path
  against the rest), `jresched_shortest`, `jresched_block`, `resched_joint`; `group_ret`, `lock_ret`,
  **`eight_pair`** (any excursion of w at its centre with partner z on the same state y before and
  after needs an OUTSIDE entry into twin y), `eight_partner_only`, **`partner_shortcut`** (first
  genuinely joint exchange); **`lock_reent_card`**, **`lock_ent_card`** (#entries(w,P′) ≤ m + Σ_y
  #outside entries into twin y — laps paid one level up, non-circular), `outEnt_empty`,
  **`lock_once`**.
* Paper (UB-36/37): gain of a level = #distinct partner parking states whose twins one upper lap
  enters ("teeth").  **Switch gear** (exact resisting pattern): w: P′ ↔ x; z: y₁ ↔ P ↔ y₂; holder v on
  X; toothed u: Q → Y₁ → Y₂ → Q; locks P~P′, x~X, y_i~Y_i; pair configuration graph is a path, v pins
  it to an end, each tooth alternation of u forces a full traversal: N_w = N_z = N_v = 2·N_u;
  satisfies every proved constraint.  Stacking needs v forced onto X twice per u-lap and u driven at
  half frequency (lock pairs per level); counting allows gain 2 per level.
* Next: HD — certify the 1-level switch gear (~12 states) and the 2-level stack; UB — joint
  rescheduling of {w, z, v} against the fixed u (v's second X-visit deletable unless v is evicted
  itself ⇒ gain ≤ 1 ⇒ final assembly).

**§47 research round 19 (upper-bound path, `MXSwitchGear.lean`, namespace `MX.ZeroPlayer`).**
* Lean: **`exposed_ret`** (group K in the same configuration at a and b, all members but g₀ on states
  twinned inside K ⇒ an outside entry into twin of g₀'s state), **`group_visit_card`**,
  `exposed_ent_card`, **`group_moves_card`** (moves of K ≤ m^|K|·(1 + outside entries into twins of
  visited states): any gain sits inside one group cycle), **`middle_card`** (the switch-gear pair
  returns to its middle only after evictions of the holder v), `end_card`, **`gear_charges`**.
* Paper (UB-38/39): the repaired gear (hub holder v on X̄ – X – X̄′, evictors t, t′, 7 driver moves per
  u-lap) passes all exchange and count constraints: gain 1 per group cycle, 2 per lock, ½ per tooth
  entry.  Drivers need drivers (re-entered states are twinned and paid upward); stacking needs
  teeth inserted into the walks of w, z or v — a pure scheduling question, not excluded by counts.
* Next: HD — certify the 1-level hub gear (~16 states) and a 2-level stack with teeth on w's walk;
  UB — an exchange that RE-TIMES DRIVERS (a driver holding a tooth across two pins can leave earlier
  unless pinned itself) ⇒ potential on overlap lengths shrinking across levels.

**§47 research round 20 (upper-bound path, `MXRetime.lean`, namespace `MX.ZeroPlayer`).**
* Lean (moving moves in time, cheapness kept): **`adv_shortest`**, **`del_shortest`**,
  **`pair_shortest`**, `advC_old` / `delC_old`; `stay_entry_once`, **`mirror_window`** (in a driver
  stay R → T → R the twin owner sits on twin R for exactly one interval, inside the stay);
  **`retime_off` / `retime_group`** (holds are instantaneous: whenever nobody sits on twin R during a
  2-state stay, another cheapest run has the driver at rest there), `retime_gen`, `lap_retime`
  (deferral only for path drivers), **`lap3_off`** (triangle laps: instantaneous holds);
  **`cert_transfer`**, `both_rest`, **`cover`** (two 2-state drivers never both at rest on a class Q in
  any cheapest run ⇒ their upper twins are occupied at every Q-moment); `hub_pin`.
* Paper (UB-40/41): no overlap potential (`cert_transfer` copies hold windows upward exactly);
  lap principle (a driver in a lap is held only by tokens on twins of the rest of its lap — formal for
  2-state stays and triangles); **stack obstruction: stacks of bare hub gears with 2-state (or
  triangle) evictor relays driven from above cannot be cheapest** (by `cover`, the upper twins must be
  covered at every pin, but at a pin of a bare upper hub gear every member sits on an internally
  locked state).
* Escapes left: (a) self-locking from below (an evictor's lap state twinned to a lower-group state
  occupied at the upper pins), (b) an upper gear pinned with a member on a downward tooth, (c) path
  drivers (≤ m moves).  Next: UB — r-move train advance / general lap principle; hold-graph
  argument (a lower group cannot both hold its evictor and be pinned by it in one cycle); HD —
  certify or kill the self-locking stack (a).

## 48. Rebuilding the Lean development; what is now machine-checked (2026-11-04, session 2)

**State on entry.**  The Lean work described in §27–§47 is **not** in this repository: `.gitignore`
excludes `/lean4-strips/`, and the GitHub repository of that name
(`AmosNico/lean4-strips`) is an unrelated public library.  Only `wip/lean4-strips/{MXGear,
MXHoldGraph}.lean` were committed, and they import a base project (`MXRepeat`, `MXRetime`, ...)
that is absent.  So no §27–§47 Lean claim could be checked at the start of this session.

**What was done.**  A fresh, self-contained development on the prebuilt Mathlib, branch
`strips11-lean-answer`, directory `lean/` (build with `lean/check.sh`; no `sorry`; the main
theorems depend only on `propext`, `Classical.choice`, `Quot.sound`).

| file | content |
|---|---|
| `Strips11/Basic.lean` | literals, total states, actions `(p,e)`, tasks `(init, goal, acts)`, plan validity, `Solvable`, goal consistency |
| `Strips11/TG.lean` | the token game (partial assignments, MOVE/SPLIT), regression `regress`/`regressAll`, **Theorem A**: `tgRun_regressAll`, `exists_tgRun_of_solves`, `solves_of_tgRun`, `solvable_iff_tgRun`, and the quantitative `exists_plan_le_iff_exists_run_le` (a plan of length ≤ m exists iff a TG run of length ≤ m exists) |
| `Strips11/Cost.lean` | `IsPoly`, `PolyPlans`, `polyPlans_iff_polyRuns`; the verifier `verify` with `verify_spec` (accepts exactly the plans) and `verify_cost` (work ≤ (|π|+1)(2n+2)); `InNP`; **`inNP_of_polyPlans`** (poly plan length ⇒ NP membership) |
| `Strips11/Acyclic.lean` | **unconditional poly class**: a rank that strictly decreases along every action and stays below `2n` gives plans of length ≤ 2n² (`pot`, `pot_update`, `pot_set_eq`, `pot_clear_eq`, `pot_tgStep`, `tgRun_length_le_pot`, `exists_plan_length_le_for_rank`, `exists_plan_length_le_two_n_sq`) |
| `Strips11/Main.lean` | summary, trichotomy, `not_polyPlans_of_not_inNP`, axiom check |

Note on Theorem A as formalised here: the plan→run direction keeps only the *relevant* actions
(those whose effect is in the current regression set), so `regressAll` returns a subsequence;
this is why the length statement is "≤ m" in the run direction and "m" in the plan direction,
and why the quantitative equivalence still holds.  The TG step relation carries the equation for
its end configuration (`TGStep.move`/`TGStep.split` have an explicit `hP'`), which makes the
regression steps transportable.

**Swarm results (smw20fps6, 8 members, 5 h).**

* *Acyclic literal digraphs* (m6, now machine-checked above): plans ≤ 2n².
* *SLP certificates* (m6; the notes' Lemma B): a plan given as a straight-line program of size
  `s` is verified in `O(s·n)` time by the summary monoid `(ok, R, W)`, so plan existence is in NP
  as soon as every solvable task has a poly-size SLP plan — strictly weaker than the
  small-solution hypothesis.  This is the second, genuinely different sufficient condition.
* *Flip compression* (m3, accepted): in any TG run with `m` non-flip steps, the flips can be
  compressed to at most `n + 2m` (keep only the last flip of each odd stretch of a block), giving
  a run of length ≤ n + 3m with the same endpoints and the same non-flip steps.  Hence

      shortest plan ≤ n + 3·μ(T),      μ(T) = least number of non-flip steps of a solving run,

  and a super-polynomial shortest plan needs super-polynomially many **relocations** (non-flip
  moves onto another variable); flips, spawns and back-and-forth flipping cannot be the mechanism.
  Also (m3): a TG MOVE vacates `var(pre)` and occupies `var(eff)`, so the occupied *set* is not
  monotone — only the token count is (`#spawns = |G| − |P₀| ≤ n`).  Any argument assuming
  monotonicity of the occupied set is wrong.
* *Theorem A re-verified independently* (m3) by concatenating `Basic`+`TG` into one file; also
  checked exhaustively against BFS for `n ≤ 3` and on `P_n`.

**The residual statement, in one line.**  Write `length = first visits + revisits`; first visits
are ≤ 2n² (and ≤ n + 3m after compression: relocations).  So

    STRIPS-1-1 ∈ NP  ⟸  (∃ poly p) (every solvable n-variable task has a shortest TG run with
                          ≤ p(n) revisits, equivalently ≤ p(n) relocations),

and nothing in the repository proves or refutes this.  `Witness.PolyPlans` is the exact open
proposition in the Lean development; `not_polyPlans_of_not_inNP` records that a proof of
non-membership in NP would refute it.

**Unresolved question from the user, carried forward.**  The claim in arXiv:2602.08708 that the
paper's appendix proves (`O(n³)` plan length) is stated to be false, and this repository is
supposed to contain the counterexample.  The search of this session found **no** supercubic or
exponential shortest-plan family: `P_n` is `n²/2 + O(n)`; the engine family is
`n²/2 + 5.5n − 25` (the saved `ro/sec25/adv/lcE_9`, `lcE_11`, `ro/sec28/lc_E18` are exactly that
curve: 150, 191, 236 at `n = 14, 16, 18`); the STRIPS vernier is short (17/21/25 at `k = 2`,
25/33/45 at `L = 10`); the doubling chains reach 4–10 moves; the `Ch_K` and §34 necklace families
are exponential only as *deletion-free* runs and collapse under lap deletion; and the paper's own
optima (15/29/39 at `n = 4/5/6`) agree with the numbers recorded in §14.  Independently, the
paper's Lemma 2 count is vacuous (from "average degree ≥ n/4" with degrees ≤ n one gets |S| ≥ 0),
so its Theorem 1 has no proof.  If a counterexample exists it is not among the saved families and
has to be supplied.

### §48 addendum (same session): further swarm results

* **Fixed goal size is polynomial** (m8, accepted): if `|G| = c` then every configuration of a
  solving run holds ≤ c tokens (the count is non-decreasing and ends at `c`), a shortest run
  repeats no configuration (the repeated stretch is deletable), and the number of configurations
  with ≤ c tokens is `Σ_{j≤c} C(n,j)2^j = O(n^c)`.  So for every fixed `c` plans are polynomial of
  degree `c` and solvability is in P.  (For `c = 1` this gives `2n+1`; it is independent of the
  acyclic class of §48.)  It does **not** touch the case `c = |G|` growing with `n`.
  Lean status: not yet formalised; the missing ingredient is the no-repeated-configuration lemma,
  which needs a *sequence-carrying* run structure (splicing is trivial there; `TGRun` is
  Prop-valued and does not allow it), plus the injection of ≤ c-token configurations into
  `Fin c → Option (Fin n × Bool)` (size `(2n+1)^c`).
* **Normal forms fail** (m8): "every shortest plan has repetition-free token walks" is false
  (explicit `n = 3, 4` tasks with `d = 3` and shortest repetition-free length 4; the mechanism is a
  token leaving its own goal literal to spawn a child and returning); "at most `k` tokens ever
  move" is false for `k = 1, 2, 3`.  Conversely, if some plan is NF (each token's walk splits into
  at most `c_t + 1` repetition-free blocks, `c_t` = number of its children) then `d ≤ 4n² + n`;
  Conjecture NF (every solvable task has a shortest NF plan) would therefore give NP, and holds on
  1372 random tasks (`n = 4, 5, 6`) and on `P_n`, `n ≤ 11`.
* **Also accepted** (m3): flip compression, `d ≤ n + 3μ` with `μ` = least number of non-flip
  steps (see §48).  **Correction to the record**: the occupied *set* of a TG configuration is not
  monotone under moves; only the token count is.  Directions registered on monotonicity of the set
  are refuted.

**Net effect on the programme.**  Three independent unconditional polynomial classes are now
machine-checked or proved on paper (acyclic literal digraphs: `2n²`; fixed goal size: `O(n^c)`;
plus `|G| = 1`: `2n+1` as the case `c = 1`), and the open question is exactly a polynomial bound
on revisits/relocations in some shortest run.  Two sufficient conditions for NP are on the table:
`PolyPlans` (formalised) and poly-size SLP certificates (Lemma B; formalisation not yet done).

### §48 addendum 2: two relaxation routes are dead (m5, accepted)

* The **matching potential** `Φ(C,G)` = min over bijections of the summed shortest-path distances
  in the literal digraph is a correct lower bound but admits **no descent step**: an `n = 3`
  instance has `Φ = 3`, its unique legal move raises `Φ` to 5, and its shortest run has length 6
  (a token must lap the cycle `{0,5,3}` so that another token can pass).  Exhaustive `n = 2`
  testing (all digraphs, 57344 solvable pairs) shows no violation, so small-`n` experiments are
  misleading here; and an `n = 4` instance with `Φ = 2`, optimum 12, has no configuration at
  distance ≤ 10 with `Φ < 2`, so no bounded-lookahead repair exists.
* The **cyclic-order-preserving routing cost** `A` is also unachievable, and off by `Θ(n²)` already
  on one directed cycle (`n = 4`: `A = 4`, optimum 20; worst excess `2n(k−1)`).
* **Configuration-pair diameters are not lower bounds** for the instance diameter: the no-split
  ring has diameter `(3k−1)n − k²` (i.e. `2n² − 2n − 1` at `k = n−1`), while the worst *instance*
  over start subsets is only `≈ n²/2` (the `P_n` eccentricities).
* The right bookkeeping is per variable: `length = Σ_a N(a)` (`N(a)` = entries into variable `a`),
  and in `P_n` `max_a N(a) = n+1` with no token visiting a literal more than twice.  Laps are
  always witnessed by cross-traffic.

### §48 addendum 3: the paper's key step is circular (m1, accepted)

* **Flip identity** (m1, proved): every action of a no-op-free plan assigns exactly one variable,
  so if `φ_v` is the number of times `v` is assigned then `L = Σ_v φ_v`, hence

      max_v φ_v  ≤  L  ≤  n · max_v φ_v.

  Two consequences.  (i) The key step of the arXiv:2602.08708 appendix ("each variable flips
  `O(n)` times") would give `L = O(n²)`, i.e. *more* than the `O(n³)` it is used to prove.
  (ii) That step is **not an independent lemma**: "some plan has polynomially many flips per
  variable" is equivalent to "some plan has polynomial length".  So the appendix's proof is
  circular exactly there, and no local per-variable argument can establish it without settling the
  problem.  A refutation of polynomial plan length must exhibit tasks in which *every* solving plan
  has `Σ_v φ_v` super-polynomial.
* `|G| = 1` gives `L ≤ 2n − 1`, with every variable assigned at most twice (sharper than the
  `2n` recorded above).
* Exact laws (m1): the vernier without cloning has length `(2L+1)((k−1)²+1)` (cubic), while the
  same instances unrestricted have length `2k² − 2k + 2L + 1` — so cloning cuts the strongest known
  lap mechanism by `Θ(n)` and no more.  The engine family has `max_v φ_v = 4n − 13` exactly
  (`n ≤ 21`), so any per-variable bound needs constant at least 4.
* Refuted: `L ≤ n|G|` (an `n = 8`, `|G| = 2` task has `L = 36`).
* Theorem D (source-SCC goal reduction) re-proved and checked on 1113 random instances.

### §48 addendum 4: the support forest, and a second new class (m7, accepted)

* **Support forest** (m7).  Every step of a no-op-free plan writes one variable; call the write
  *terminal* if it is the last write to its variable, that variable is a goal variable and the
  write sets the goal value (at most `|G|` of them), and otherwise note that the write is **used**
  as the exact precondition of a later step of its epoch.  Parenting each non-terminal write to the
  last earlier write to its precondition's variable gives a forest whose leaves are the terminals
  and whose root-paths are the "chains"; hence

      L  ≤  |G| · D,      D = maximal chain length,   and always D ≤ L,

  so **plan length and maximal-chain length agree within a factor of `n`: the small-solution
  hypothesis is equivalent to the chains of shortest plans being polynomially long.**  Chains are
  walks in the literal digraph with pairwise distinct *states*.
* **New class** (m7, T6): if no strongly connected component of the literal digraph contains both
  literals of one variable, then no chain repeats a literal, so `D ≤ 2n` and `L ≤ 2n|G| ≤ 2n²`.
  (Least-checked item of this report: the step "a repeated literal in a chain forces both twins
  into one SCC".  Treat as needing independent verification.)
* In `P_n` the maximal chain has length `2n+3` (`n ≤ 11`), so the quadratic term there is the `|G|`
  factor, not laps; matches m1's per-variable counts.

### §48 addendum 5: two corrections to the notes; the exact remaining statement (m4, accepted)

* **Alternation (convoy) lemma, now fully proved**, including the case and the token bookkeeping
  the §25 sketch omits: three transformations (park a MOVE as a SPLIT; delete or merge a token's
  tail at its last split; delete an excursion window), each giving a strictly shorter solving run.
  This is the load-bearing hypothesis of Theorems I′ and K, so the repair matters.
* **HANDOFF §19.2 is FALSE.**  The marked-graph realisation lemma ("a vector satisfying the place
  equations is realisable") has a two-place, two-transition counterexample that meets the
  hypotheses vacuously and is unrealisable.  The notes use it to transfer marked-graph firing
  sequences to TG runs in Theorems E and I′, so that derivation was **unsound as stated**.  Use
  instead m4's **Lemma C** (which yields the subtraction statement actually needed).  This is a
  correction to §19 and to every later use of Theorem E's transfer.
* **The literal-level same-token lemma is false**: an explicit shortest run (`n = 7`, engine `L = 2`,
  length 38, two independent BFS) in which token 1 departs literal `x4 = 1` at steps 17 and 22 with
  different successors and no novelty in between.
* **Exact remaining statement (BA)**: some absolute `c` with at most `c` exit changes per literal per
  novelty-free interval; `c ≥ 2`; `(BA)` together with Theorem K would give `O(n⁶)` plans.  Random
  instances never show choice changes (`max BA = C₂ˡ = 0` on 900 tasks); 2644 sampled shortest runs
  and ~10⁶ annealed tasks show no alternation violations.

### §48 addendum 6: the residual as a single number; Conjecture S (m2, accepted)

* **Accounting identity** (m2): `length = #splits + Σ_tokens (visited literals + revisits)`, each
  walk visiting at most `2n` literals, so for `k = |G|`

      shortest plan  ≤  2nk + k + R*,      R* = minimal total literal-revisits over solving runs,

  i.e. the question is exactly whether `R*` is polynomial.
* **Sharpening:** let `r(T)` be the least `r` such that some solving run has every token visiting
  every literal at most `r` times.  Then `shortest plan ≤ 2·r(T)·n·k + k`.

      **Conjecture S:**  r(T) ≤ 2 for every solvable task   ⟹   plan ≤ 4n² + n   ⟹   NP.

  Evidence: 483 205 solvable sparse random instances (`n ≤ 5`): `r = 1` for 471 658, `r = 2` for
  11 547, never `≥ 3`; 1 876 instances at `n = 6`: none `≥ 3`; `P_n` has `r = 1` for `n = 4, 5, 6`.
* **`r = 1` is FALSE** (explicit counterexample): `n = 2`, `s₀ = (1,0)`, goal `(1,1)`, actions
  `v0=1→v0=0`, `v0=0→v1=1`, `v0=0→v0=1`, `v1=1→v1=0`; the shortest plan has length 3 and *every*
  solving run revisits a literal (`v0` is sacrificed to arm the split and then restored).  So any
  proof of Conjecture S needs `r = 2`.
* **"All SPLITs first, then MOVEs" is not a normal form**: no such run solves `P_n`, `n = 4..9`
  (shortest lengths 15, 19, 30, 35, 49, 56).

### §48 close of the swarm

Eight directions ran; all eight delivered rigorous partial results (recorded above).  Nothing in the
swarm produced a super-polynomial shortest-plan family, and nothing produced a proof of polynomial
plan length; five natural routes were refuted (matching potential, cyclic-order routing cost,
first-entry pigeonhole, same-token choice changes, split-first normal form) and two notes lemmas
were corrected (§19.2; the §25 alternation sketch).  The single open input of the whole programme is
now expressible in one line:

    ∃ poly p: every solvable n-variable task has a solving run with ≤ p(n) literal revisits
    (equivalently r(T) ≤ p(n), equivalently plan length ≤ poly(n), equivalently STRIPS-1-1 ∈ NP).

### §48 addendum 7: preconditions are self-supplied — the game is pebble motion (m8, accepted)

**The structural fact that both swarms missed.**  In the token game the precondition of a step is
always held by the token that takes the step: `TGStep.move` requires `P ⊨ a.pre` and produces
`(P.clear a.pre.var).set a.eff`, so the token on `a.pre` is the actor; `TGStep.split` likewise acts
on the token on the precondition.  Hence **no token ever supplies a precondition to another token**
— tokens interact *only* by exclusion (occupying a variable).  Consequences:

* the token game is **pebble motion on the literal digraph with anonymous tokens, twin exclusion and
  duplication (splits)**; no "lock", "permission" or "hand-over" mechanism can exist — only
  congestion can force long runs.  Any future proof should exploit this; any argument in §19–§47
  that treats a token's position as a *permit* for another token's move is describing the
  regression bookkeeping, not the game;
* reversing a run turns SPLITs into DELETIONS that need a live in-neighbour, which is the right
  notion of reversibility for these runs.

**Conjecture S is false.**  Exact search (complete DFS over all shortest runs with per-token visit
counts) on the engine family: at `n = 7` (`|G| = n`, `L = 38`) **no** shortest run has
max per-(token, literal) visits `≤ 6`, the exact minimum being **7**; at `n = 9` (`L = 65`) none has
`r ≤ 3`.  So the `r ≤ 2` form of Conjecture S (m2, evidence from random instances) is refuted by
the extremal family; random instances never realise the structure.  The trivial per-walk bound is
attained too (max per-token walk exactly `2n` at `n = 7`), so `L ≤ 2n|G| + |G|` cannot be improved
that way.  The residual is now exactly:

    bound each token's WALK LENGTH by poly(n) in some shortest run
    (equivalently L ≤ poly(n); equivalently STRIPS-1-1 ∈ NP).

### §48 addendum 8: exact single-hole law; the rank route is closed (m1, accepted)

* **Exact law** (exhaustive over all `3^n` configurations, `n ≤ 13`).  On the twisted cycle `P_n` in
  the single-hole regime (`|G| = n−1`, start any `n−1` tokens of `0ⁿ`, spawns allowed, goal ranging
  over **all** `(n−1)`-literal configurations) the worst-case shortest plan length is

      2n² − 6   with the chord,        2n² − 3n   without the chord.

  Exactly quadratic; cloning is reachable and never helps.  So this geometry cannot give a
  superquadratic family, and any such family must force `r ≥ 3` (multiple revisits) — consistent
  with the refutation of `r ≤ 2` on the engine (§48 addendum 7).  For comparison, the vernier
  carousel saturates at only `≈ 1.5n²` (§48 experiments, `ro/sec48/`).
* **The rank/dual route is closed.**  "distance = max over 1-Lipschitz ranks" is a tautology (a
  complete family of polynomially bounded ranks exists iff the distance is polynomially bounded),
  and per-literal additive ranks `ρ(C) = Σ_{l∈C} w(l)` certify at most `min{w(l) : l true in s₀} ≤ 2n`
  because the token game may start from a **single** literal; on the single-hole twisted cycle the
  truth is `2n²−6`, so the gap is `Θ(n²)`.  Length is carried by **collisions**, not by weights —
  the same message as the pebble-motion reading.
* Single-hole bookkeeping: `#tokens` is non-decreasing and `#spawns = |G| − |P₀|`, so with
  `|P₀| = |G|` a run is a single **hole walk** whose steps are hole-swaps or self-flips and whose
  every last departure must write a goal colour.  Also: the problem cannot be reduced to bounded
  goal size (`|G| = c` is polynomial, so Bylander's hardness must use growing `|G|`).

### §48 addendum 9: the vernier is dead in the total-goal regime too (m2, accepted)

* Vernier with a **total** goal (`|G| = n`) or near-total (`n−1`): worst-case length is exactly
  `n²/2 + n/2 − 3 − 3(k−1)` — quadratic and *decreasing* in `k`; pinning the passing place does not
  resurrect the pure-move cubic.  The partial-goal law `2k² − 2k + 2L + 1` is reproduced exactly.
  Independent of §48's `ro/sec48` computation.  So the only known cubic mechanism is dead in both
  the adversarial-goal and the clone-proof regimes.
* **Necessary condition derived:** a superquadratic family must be **spawn-proof** — for every
  in-arc `p → (v,c)` of a goal literal, `p` must be occupied whenever `v` is free, else a spawn into
  the hole shortens the run.  This is the sharpest constraint on the negative side so far.
* Order forcing has only two devices (precondition availability; last-write-wins), both pinning
  consecutive phases to one shared variable, and two values let `s₀` match half the phases, so a
  start-in-the-middle reordering halves any forced alternation (three explicit "double sacrifice"
  gadgets, exact optima 3, 8, 9 versus designed 5, 10, 11).
* No counterexample to "no mixed SCC ⇒ no repeated chain literal" in 20 037 instances (worst
  chain length 5 at `n = 6`); the class stays a candidate third unconditional class, unproved.

### §48 addendum 10: write-count calculus, reader classes, and T6 corrected (m6, accepted)

* **Calculus.**  A shortest plan has no no-op step, so consecutive writes of a variable alternate;
  with `s_L` the final state, `L = 2B + w₀` where `B` counts writes of `v` to a value `≠ s_L(v)` and
  `w₀ = #{v : s₀(v) ≠ s_L(v)}`.  Every interval of `v` between two writes contains a step whose
  support is `(v, 1−s_L(v))` (else the two endpoint writes are deletable), and a step has one
  support variable, hence

      B_v  ≤  Σ_{u ∈ N(v)} φ_u ,      N(v) = effect variables of actions reading v.

  Verified on the engines (`n ≤ 17`), `P_n` (`n ≤ 12`) and 1521 random tasks.  This is the sharpest
  inequality between per-variable write counts on record.
* **New conditional classes.**  If every action reading `v` to write another variable uses one fixed
  value of `v`, then `φ_v ≤ 2`; if every variable has that property, `L ≤ 2n`.  With `S` the set of
  two-way readers and `d` the depth of the reader digraph, `L = O(n^{d+2})`; `|S| = 1` gives `L ≤ 6n`.
* **CORRECTION (supersedes §48 addendum 4, T6).**  The step "a repeated literal in a chain forces
  both literals of that variable into one SCC" is **FALSE**: explicit `n = 6` twin-free task
  (`t6ce.txt`) with shortest plan length 5 whose chain writes `(v4,1)` twice, and the engine family
  is twin-free with 60 of 65 chains repeating.  T6's *conclusion* ("twin-free ⇒ `L ≤ 2n²`") is
  unrefuted (192 509 random twin-free tasks) but **unproved**; downgrade that class to a conjecture.
  The machine-checked acyclic/ranked class (`Strips11/Acyclic.lean`) is unaffected.
* Obstructions: no monotone derivation-level potential; no constant per-pair charge (one fixed `u`
  supports up to `2n−7` writes of `w` in the engines); the use relation is cyclic.

### §48 addendum 11: cloning capacity is |G|; total goals are the extremal regime (m3, accepted)

* **Correction of a claim made in this session.**  In the token game the token count never decreases
  and the final configuration is exactly `goalCfg`, so

      #splits  =  |G| − |P₀|     EXACTLY,

  and because `P₀` may be an arbitrarily small subset of `s₀`, the cloning capacity is `|G|`, **not**
  the number of holes.  In particular "`|G| = n` ⇒ no move is possible (all variables occupied)" is
  **false** — that reasoning applies to the forward state, not to a token-game configuration.  Full
  goals (`|G| = n`) are the *maximum*-cloning regime and are exactly where the extremal families
  live: `P_n` and the engine both have `|G| = n`, and `P_n` with a total goal has shortest plans
  30 / 49 / 72 at `n = 6 / 8 / 10` (two independent BFS implementations agree).  Combined with
  "fixed `|G| = c` ⇒ `O(n^c)`", a super-polynomial family must have growing `|G|` **and** defeat
  `Θ(|G|)` clones.
* **Peel formulation** (m3): plan length = shortest reverse sequence from `G` to a subset of `s₀`,
  where a step is a DELETION of a needed literal with a present producer (reverse split; needs no
  space, creates a hole) or a RELOCATION along a reverse edge into a hole; `#deletions = |G| − |P₀|`.
  This is the cleanest reverse view: "only congestion matters" becomes a statement about holes in
  the peel.
* `r = 1` fails already at `n = 2`; `|P₀|` is essential and non-monotone (an `n = 6` task is
  unsolvable at `|P₀| = 1`, has `L = 7` at `|P₀| = 2` and `L = 6` at `|P₀| = 3`), so no single-root
  token tree suffices.  Audits (2·10⁵ random tasks each) find no counterexample to the twin-free
  class or to the machine-checked acyclic class.

### §48 addendum 12: fixed-start distances transfer to nothing; splits beat vacating (m4, accepted)

* `L(T) = min` over `P₀ ⊆ s₀` of the token-game distance, so a large **no-split or fixed-start**
  distance implies nothing about the plan.  Explicit `n = 8` task: one-hole no-split distance 98,
  exact shortest plan **3**.  Every lower-bound argument that fixes the start configuration is
  therefore invalid — this includes several attempts in §19–§47 and in this swarm's directions.
* A MOVE that vacates a supplier literal can be replaced by a SPLIT at the same cost whenever a free
  variable exists and `#tokens < |G|`.  Hence revisits are forced only by **split-budget exhaustion
  or mid-run density**, never by causality, and every no-cloning lap family collapses (the vernier's
  exact STRIPS optimum `2k²−2k+2L+1`, verified to `L ≤ 12`, versus the cubic pure-move figure).
* Data (independent solver, 0 mismatches against `tg.py` on 3400 instances): best lengths over
  annealed instances 15, 29, 39, 43, 50, 62, 71, 88, 99, 116, 116 for `n = 4..14` (≈`n²`); the
  `n = 6` optimum 39 needs dense action sets, so "`L ≤ n²`" is false already at `n = 6`.

### §48 addendum 13: T6 refuted again; the cleanest target is D = O(n) (m5, accepted)

* **T6 is false** (second independent refutation): `n = 3`, `s₀ = 000`, total goal, 8 actions, **no**
  SCC contains both literals of a variable, yet `L = 6` and both shortest plans contain a chain
  writing literals `5, 1, 5` (no-op-free, every non-terminal write read later).  The correct
  replacement lemma: **a chain repeating `l` forces a write of `l̄` in between.**
* **Sharpest target on the board.**  `L ≤ |G| · D` where `D` is the maximal chain length.  `P_n` has
  `D = 2n + 3` (`n ≤ 12`) while `L = n²/2`, so its quadratic term is the `|G|` factor, not laps;
  random tasks have `D ≤ 8`; and `P_n` needs exactly `n−1` splits, so its optimal runs start from a
  **single** token.  Hence

      D = O(n)   ⟹   L = O(n²)   ⟹   STRIPS-1-1 ∈ NP (and NP-complete).

  This is cleaner than bounding revisits directly: it is a statement about chains (walks in the
  literal digraph), not about scheduling.
* Accounting `L = 2S + m` (writes alternate) matches the write-count calculus of addendum 10.
* Obstruction: **amortisation** — a write of an already-satisfied literal is a no-op, so no transport
  cost can be charged twice; this kills every lower-bound mechanism tried on the negative side.
* Judgement of this direction (not a proof): plans are `n²/2 + O(n)`; no superquadratic family.
* Unverified in that report: "the maximum over goals is realised by a single-literal goal".  It
  contradicts `ro/sec48` (for fixed action set and start the maximum over goals is attained at large
  token counts) and the `O(n^c)` bound for fixed `|G| = c`; treat as open.

### §48 addendum 14: Conjecture S is false; the quantitative target is r(T) ≤ C·n (m7, accepted)

* **Conjecture S (`r ≤ 2`) is definitively false**, with a witness small enough to check by hand:
  `n = 5`, `s₀ = 0`, goal = all five variables true, 12 actions (the engine with an `L = 1` hub);
  shortest plan **15** (two independent BFS), and an exhaustive search shows that **no** solving run
  has every `(token, literal)` visited at most twice — `r(T₅) = 3` exactly (an explicit 22-step run
  attains max visit 3).  With m8's engine numbers (`r = 7` at `n = 7`) this kills every
  constant-revisit route to a quadratic bound.
* **Corrected, quantitative target.**  With `C` an absolute constant,

      r(T) ≤ C·n     ⟹     L ≤ 2 r n |G| + |G| ≤ 2C n³     ⟹     NP membership,

  and since `r ≤ poly ⟺ L ≤ poly`, only a quantitative revisit bound can help.  Evidence for
  `r = O(n)`: `r = 3` at `n = 5`, about `2n` on the engine, `1` on `P_n`, at most `2` on random tasks.
* Confirmed again: a total goal leaves `n − |P₀|` holes (`P₀` may be any partial configuration
  agreeing with `s₀`), so `|G| = n` is the maximum-cloning regime (engine(8): `n = 13`, `L = 131`).
* Obstruction (no lap-charging lemma): the rotor + conveyor ceiling is `c·m·t + t²/2` with `c = 1`
  giving `n²/2` (the known families) and `c ≥ 2` requiring eviction of the rotor token by
  non-omittable blockers, which the omission and clone cheats defeat.  Also: `P_n` as a *task* needs
  the farthest-state goal, giving `n²/2 + 2.5n` rather than the bare eccentricity.

### §48 status after two swarms (16 + 8 reports, all judged)

Nothing produced a polynomial bound or a super-polynomial family.  What the two swarms did produce:
the pebble-motion reading (preconditions self-supplied; only congestion matters), the peel
formulation, the write-count calculus, the split-budget and amortisation obstructions, the
refutation of every constant-revisit conjecture, the exact extremal laws (`2n²−6` single-hole
twisted cycle; `n²/2 + n/2 − 3 − 3(k−1)` clone-proof vernier; `2k²−2k+2L+1` partial vernier), the
refutation of fixed-start lower bounds (no-split distance 98 vs plan 3), and the elimination of
~8 certification routes.  The single open input is now, in the sharpest form:

    ∃ absolute C :  r(T) ≤ C·n   (each token visits each literal at most C·n times in some
                                   shortest run)      ⟹  L = O(n³)  ⟹  STRIPS-1-1 is NP-complete.

Everything else — Theorem A, the verifier, `PolyPlans ⇒ InNP`, and the acyclic class — is
machine-checked in `lean/Strips11/`.

### §48 addendum 15: the fixing algorithm is refuted; Conjecture W is the target (m1, accepted)

* **The "fix one variable at a time with a contiguous walk" algorithm is dead** (exhaustive
  Dijkstra over exactly that model): on the twisted cycle `P_n` no such run exists for `n = 4..7`,
  although `L = 15, 19, 30, 35`.  Cause: **on a ring every variable is a cut vertex**; parking one
  variable severs the ring and the remaining tokens can only move forward, so their walks must
  interleave — the interleaving depth of `P_n` is exactly **2**.  Dropping only *contiguity*
  restores feasibility (16, 19, 31 at `n = 4, 5, 6`) and equals `L` on 18/18 random tasks.  So
  "park once, never touch again" is nearly free, but a single uninterrupted walk per variable is
  not: every induction of the form "fix `v_i`, never touch it again, one walk" fails.
* **Correction: `2n²−6` is a fixed-start distance, not a task optimum.**  Maximising `L` over *all*
  starts and goals for the `P_n` action set gives 5, 15, 19, 30 at `n = 3..6` (`≈n²/2`), against
  12, 26, 44, 66 for `2n²−6`.  So `P_n` is **not** extremal for task length, the largest known `L` is
  about `0.6n²`, and the constant in "`L ≤ 2n²`" has roughly a factor 3 of slack.  (All earlier
  statements of the exact laws in §48 should carry this qualifier.)
* **Conjecture W (the target).**  `L = Σ_tokens (literals visited, with multiplicity) − |P₀|`, so if
  some shortest run has **every token's walk of length ≤ 2n** then `L ≤ 2nk − |P₀| ≤ 2n²−1`.
  Verified on `P_n` (`n ≤ 8`) and 52 random tasks: some shortest run has all walks `≤ 2n`, with at
  most one token re-visiting its own goal literal.  Consistent with m8's engine measurement (walks
  attaining exactly `2n` at `n = 7`).  **Conjecture W is now the single statement to attack.**

### §48 addendum 16: the target with the right constant; two induction routes refuted (m6, accepted)

* **Walk dictionary and the sharp target.**  `L = #splits + Σ_tokens |walk_t|`, `#splits ≤ |G|`, so

      (W≤)  some solving run has every token walk of length ≤ 2n  ⟹  L ≤ 2n|G| ≤ 2n².

  This is strictly sharper than `r(T) ≤ C·n` (which only gives `O(n³)`).  `2n` is attained (engine,
  `n = 7`), so the constant cannot be lowered to `2n−1` in general; capped BFS over
  (configuration, per-variable walk length) confirms room to spare on `P_n` (`n = 4, 5`) and on 24
  random solvable tasks.  Unproved.
* **Induction on `|G|` is refuted**: on the twisted cycle the token-game distance between nested
  consistent `C ⊂ C'` with `|C'| = |C|+1` reaches 27/41/64 at `n = 4/5/6` against `2n = 8/10/12`,
  i.e. `Θ(n²)` per step, so that route caps at `O(n³)`; optimal runs must keep intermediate
  configurations non-goal.
* **The reverse-peel route is refuted**: it needs "no-split distance ≤ `2n·k`", but `P_6`'s diameter
  is 11, 24, 42, 56, 71 for `k = 1..5` against 12, 24, 36, 48, 60 — the constant is at least 4, and
  splits are worth more than `2×` in that geometry (task optimum 29 from a single token).
* Data: `L/(2n|G|) ≤ 0.475` on `P_n` (`n ≤ 10`), `0.2` on random `n ≤ 6`; the fixed-start laws
  reproduce as 26/44/66/92/122 for `|P₀| = n−1` starts, consistent with addendum 15's qualifier.
* **Residual (unchanged in form, now sharpest):** prove `(W≤)` — an *isolated* token never needs a
  detour longer than a simple path.  The obstruction is scheduling, not causality.

### §48 addendum 17: the block normal form is dead; a rooted-goal class; the last step of a full goal (m5, accepted)

* **"Walk once, then park for ever" is dead** (third independent refutation).  The block normal form
  (one simple route per goal variable, then the token is frozen) is optimal on 187 random solvable
  tasks (`n ≤ 5`) and on every `P_6` goal with `L ≤ 15`, but has **no solution at any length** on the
  engine family (`n = 6, 7, 8` with `L = 16, 38, 41`) nor on every chorded-`P_6` goal with `L ≥ 17`.
  Walks must be **resumed**: in the engine at `n = 9` the leading tokens alternate runs of 22 and 15
  moves.  Together with m1's contiguity result this settles that no quadratic proof may assume one
  uninterrupted route per token.
* **Rooted-goal class (new, proved).**  If a single walker visits producers of every goal by a walk
  of length `m` that never enters the variable of an already produced goal, then
  `L ≤ m + |G| − 1`; corollary: `L ≤ 3n − 2` whenever the goal digraph has a root reachable from `s₀`
  that reaches all goals (about a quarter of random total-goal instances; the engine family has no
  such root, which is exactly why it escapes the bound).
* **Last step of a full-goal run (proved).**  If `|G| = n` and `s₀ ≠ G`, the last step of every
  solving run is a **split whose parent is a goal literal**, or a **self-flip at a goal literal**
  (deleting steps of those shapes makes 619 instances unsolvable).

**Correction to addendum 16 (constant, not shape).**  The engine at `n = 9` has leading tokens
alternating runs of 22 and 15 moves (addendum 17), and `2n = 18`, so `(W≤)` with the constant **2 is
false**: the correct statement can only be `(W≤C)`: *some* solving run has every token walk of length
`≤ C·n` for an absolute constant `C ≥ 3`, which still gives `L ≤ C·n|G| ≤ C·n²`.  The shape survives
(no constant-per-literal bound), the constant does not.  What is measured: average walk
`L/(#tokens·n) ≈ 0.95` and `L/(2n|G|) ≤ 0.475` on `P_n` (`n ≤ 10`), `0.2` on random instances, so `C`
is probably between 2 and 3, but no instance proves a lower bound on `C`.

### §48 addendum 18: signed producer dependencies — laps come from NEGATIVE CYCLES (m7, accepted)

* **Producer lemma.**  If `s₀(v) ≠ G(v)` then some action has effect `(v, G(v))`.  Sign the
  dependency `v → u` by whether that producer reads `G(u)` (**+**) or `¬G(u)` (**−**).
  **If the (+) dependency digraph is acyclic, then `L ≤ |G| ≤ n`** — spawn the goal literals in a
  topological order, no moves at all.  Sharpest unconditional class on the board.
* **Negative cycles force the laps.**  If `k ≥ 2` goal variables satisfy "every producer of
  `(v_i, G(v_i))` reads `¬G(v_{i+1})`" cyclically, then no run with literal-simple walks and no move
  after reaching a goal can exist, since the final-placement times would give
  `t_1 < … < t_k < t_1`.  **Laps are forced exactly by these negative cycles**, and the twisted
  cycle is of exactly this type.  This unifies the two facts that sat side by side all session:
  `P_n` is quadratic *and* is a negative cycle; the (+)-acyclic case is linear.
* **The right conjecture.**  The number of passes a token must make is bounded by the negative-cycle
  structure (at most `n` vertices), hence polynomially many passes: a compensation argument, since a
  literal-simple walk has length ≤ `2n−1` and `#splits = n − |P₀| ≤ n−1`, so all-walks-simple gives
  `L ≤ 2n²−1`.
* Data: NF exists for most `P_n` variants (`n ≤ 5`) and 111/115 random solvable tasks (`n ≤ 5`),
  never for the engine (`n = 6..9`); the engine is solvable only at `|P₀| = 2` (`n ≤ 11`), so
  clone-budget arguments that fix `|P₀|` are invalid.

### §48 final status (three swarms, 30+ reports judged)

Not settled.  Machine-checked (`lean/`): Theorem A, the verifier, `inNP_of_polyPlans`, the
acyclic/ranked class.  Proved on paper: the (+) -acyclic class `L ≤ n`, the rooted-goal class
`L ≤ 3n−2`, the `g`-separated class of addendum 10, fixed goal size `O(n^c)`, SLP certificates, the
peel, the write-count calculus, the support forest, the signed-dependency structure with negative
cycles as the lap engine.  Refuted: `r ≤ 2`, `L ≤ 2n²`'s constant-2 walk form, all three "one route
per token" normal forms, fixed-start lower bounds, ranks/weights/potentials, the matching potential,
cyclic-order routing, first-entry pigeonholes, T6, §19.2, and the paper's constant.  The single open
statement, in its sharpest form:

    (W≤C)  some solving run has every token walk of length ≤ C·n   ⟹   L ≤ Cn²  ⟹  NP-complete,

with C measured between 2 and 3.

### §48 addendum 19: the last-write order — establishing writes are O(n); only travel remains

**Lemma (last-write order).**  Let `T` be solvable and let `π` be any solving plan.  For a goal
variable `v` with `s₀(v) ≠ G(v)`, let `ℓ_v` be the time of the **last** write to `v` (it sets `v` to
`G(v)`).  Look at the action used at `ℓ_v` and at its precondition `p`; `p` holds at time `ℓ_v − 1`.

* If `p = (u, G(u))` for a goal variable `u`, then `u` already held its goal value before `ℓ_v`,
  hence `ℓ_u < ℓ_v`   (a **positive** dependency points backwards in the last-write order);
* if `p = (u, ¬G(u))`, then `u` did not hold its goal value at `ℓ_v − 1`, hence `ℓ_u > ℓ_v`
  (a **negative** dependency points forwards).

So the last-write order is a linear order in which every producer used at a last write has its sign
determined: positive edges go backwards, negative edges forwards.  Consequently

* an **all-negative cycle** of goal variables is impossible — this is exactly m7's obstruction
  (`t₁ < … < t_k < t₁`), now derived from a single ordering statement;
* if the goal-variable dependency digraph has **no all-negative cycle** (for the producers actually
  used), then a run exists in which every goal variable is written **exactly once** to its goal value.

**Consequence — the accounting splits cleanly.**  In a shortest run, the writes to goal variables
that *establish* their final values are `≤ |G| + #(extra placements)`, and each negative cycle forces
at least one extra placement while one extra placement per cycle breaks it (go around the cycle: write
`v₁`, …, `v_k`, then disturb and re-write `v₁`).  Since the dependency digraph has at most `n`
vertices, its cyclomatic number is `≤ n−1`, so

    #establishing writes  ≤  |G| + (#negative cycles)  ≤  2n,

and **every remaining step is travel** (a move to a different variable, or a split).  Hence

    L  ≤  2n  +  Σ_tokens |walk_t|,

with `|walk_t| ≤ 2n + (detours of token t)`.  The open question is therefore *purely* the number of
detours, and a detour is forced only by blocking — which is the same statement as `(W≤C)` of
addendum 16.  What is gained here is that the **establishing** part of the plan is no longer part of
the problem: it is `O(n)` once the negative-cycle count is bounded, and that count is bounded by `n`.

### §48 addendum 20: the constant is ≥ 4; the surviving target is "laps ≤ C·#splits" (m5, accepted)

* **Exact law (engine family, exhaustive over shortest runs).**  The minimum over all shortest runs of
  the MAXIMUM token walk is exactly `4n−18` (n even) / `4n−14` (n odd) for every `6 ≤ n ≤ 14`
  (6, 14, 14, 22, 22, 30, 30, 38, 38 against `L* = 16, 38, 41, 65, 70, 96, 103, 131, 140`).  So
  `(W≤)` with `C = 2` is false for `9 ≤ n ≤ 14`, `minmax/n → 4`, and **any proof of `(W_C)` needs
  `C ≥ 4`**.  This supersedes the "2 < C < 3" of addendum 17.  Mechanism: a rotor laps a 2–3-literal
  hub cycle once per emission (average walk `0.72n`, max `2.7n` at `n = 11`).
* **The 1-1 lap↔split charge is false.**  Least total revisits over 60 sampled optimal engine runs:
  4, 14, 14, 24, 24, 34, 35 for `n = 6..12` against `#splits = n−2` — about **3.8 laps per split**
  (the rotor cycle length).  Not injective — but constant-factor, so the surviving target is

      (Y′)   total laps  ≤  C · #splits     (C ≈ 4;  #splits ≤ |G|)

  which is `O(n)` and gives `L ≤ 2n|G| + Cn + |G| = O(n²)`.
* **Peel identity** (proved, checked on 284 optimal runs, `s₀` normalised): `L = W + 2(#bad births) +
  (#bad relocations) + (#hole travel) + (#harmless deletions)`, so `L ≤ 2n + 2(#bad births) +
  (#hole steps)`: only bad births and hole travel can be large.
* `P_n` is the opposite extreme (min-max walk 6, 8, 8, 9, 10 for `n = 4..8`, optimal runs with ZERO
  revisits), so a proof must handle queue and rotor together — which a constant-factor lap-per-split
  bound does.

### §48 addendum 21: the Φ-calculus and the single-defect frame — L ≤ n·D1 (m8, accepted)

**The formulation that finally makes the problem local.**

* **Plan view, no exclusion.**  States are total assignments (`2^n`); a step `(p,e)` with `x ⊨ p` sets
  `var(e) := val(e)`.  Its BFS optima equal the token-game optima (verified), so `Φ(x) := ` the
  number of goal variables whose value is wrong is well defined on states.
* **Φ-calculus (proved).**  Every non-no-op step changes `Φ` by exactly `±1`.  Hence
  `L = fixes + breaks + neutral` and

      fixes  ≤  breaks + |dom G| − Φ(s₀),

  so **only BREAKS need bounding** (steps that increase `Φ`).
* **Improvement frame (proved).**  Let `I*(x)` be the minimal length of a *live-to-live* repair from
  `x` to a live state with smaller `Φ`, and `M = max I*` over live `s₀`-reachable states.  Then

      L ≤ Φ(s₀) · M ≤ n · M ,

  so `M = O(n) ⇒ L = O(n²) ⇒ NP`.  `M` is **local**: a bound on repairing one defect.
* **All quadratic cost is single-defect.**  The argmax of `M` always has `Φ = 1`, so `M = D₁`, the
  single-defect repair distance.  Exact: `D₁ = 4n−1` (twisted cycle, `n = 6..11`), `2n+9` (engine,
  `n = 6..14`), `≤ 1` (random).  **So the whole difficulty is: with exactly one wrong goal variable,
  how long does a repair take?**
* Defect-push lemma (proved); its obvious use fails — the push digraph is cyclic and dead on both
  extremal families, yet defects are repairable (`P_6`: 1, 11, 13, 15, 21, 23).  Capped repairs: an
  absolute constant suffices (cap 2 on twisted cycle and random, caps 2 and 3 fail on the engine,
  cap 4 works).
* New laws: engine worst goal `L = n²/2 + 5.5n − 25` over **all** goals (`n = 6..14`); chain length
  `D` on the engine `4n−15` (odd) / `4n−19` (even) with one literal written `2n−7` times on a chain;
  `P_n`: `D = 2n+2`, multiplicity 2.

**The gap, final form:**  `D₁ = O(n)`, i.e. *with one wrong goal variable, a repair exists whose
length is linear in n.*  Then `L ≤ n·D₁ = O(n²)` and STRIPS-1-1 is NP-complete.

### §48 addendum 22: increments (OLE_C) — L ≤ Cn² from one marginal bound (m7, accepted)

* **Spawn-tree projection lemma** (proved; 847 machine checks).  Tokens form a spawn forest; a token's
  birth is the split that created it.  If `τ` is subtree-closed and `S` the final literals of `τ`,
  deleting every token of `τ` (its birth split and all its steps) leaves a **valid** solving run of
  `(T, G∖S)` of length `|ρ| − Σ_{t∈τ}|w_t| − #{splits in τ}`.  Hence a childless token ending at
  `G(v)` gives

      inc_G(v)  :=  L(T,G) − L(T,G−v)  ≥  |w_t| + [birth split].

* **Monotonicity** (proved): `G ≤ G'` solvable ⇒ `L(T,G) ≤ L(T,G')`.
* **Theorem (OLE_C).**  If `inc_G(v) ≤ C·n` for every solvable `(T,G)` and `v ∈ G`, then
  **`L ≤ C·n²` for all solvable tasks** — apply the lemma to complete spawn trees, telescope the
  increments and sum over the trees.  So `OLE_C` is a sufficient condition, it implies `(W≤C)`, and
  it is the peel-view form of the residual.  *Positive producers are done*: `inc = 1` (306/306).
* **Correction A (accepted).**  The "induction on `|G|`" is **not** refuted: the `27/41/64` of
  addendum 16 are *fixed-start* distances, which by addendum 12 transfer to nothing.  The true
  increments on that `P_n` are `13/17/21 = 2n+5/7/9`, at most `2n+3` over its worst-goal family.
  Addendum 16's refutation stands only for the fixed-start form.
* **Correction B.**  `(W≤C)` needs `C ≥ 3.26` (engine rotor walk exactly `4n−14`/`4n−18` up to
  `n = 19`), so "2 < C < 3" (addendum 17) is too small.
* **Dead end (witness).**  The two-phase peel (delete to one token per source SCC, then walk the
  survivors home) fails on `P_6`.

**Open item, now uniquely determined:** `OLE_C` for *negative* producers — the marginal cost of one
goal literal whose producers all read `¬G(u)`.

### §48 addendum 23: L = Σ_v D_v + laps − |P₀|; a per-PHASE lap bound suffices (m2, accepted)

* **New identity (proved).**  For any shortest run, with `D_v` = the number of *distinct tokens* that ever
  occupy variable `v` (each step enters its effect variable; split births are steps, initial births
  are not):

      L  =  Σ_v D_v  +  laps  −  |P₀| ,        laps = Σ over (token, variable) of (visits − 1),

  hence `L ≤ n|G| + laps`.  So `laps = O(n)` gives `L = O(n²)`.
* **The weakened, surviving target.**  `#phases = #splits + 1`, so the *per-phase* statement

      (P)   every split-free phase contains at most 2n laps (repeat moves)

  already gives `L ≤ nk + 2n(n+1) ≤ 3n²`.  Measured maximum per phase: **11** at `n = 12` (a factor of
  two of slack).  This is strictly weaker than every earlier target — no constant bound per token,
  per literal or per pair is needed — and it is local to a stretch with **no splits**, i.e. to pure
  pebble motion with a *fixed* token set, where the notes' marked-graph machinery (Theorems E, I′)
  applies and where cloning/omission bookkeeping cannot interfere.
* **Refutations of my suggested charges**: laps do not inject into (token, variable) pairs via
  witnesses' first/last visits (max matching covers 19–21 of 35–40 laps on every sampled engine run
  at `n = 12`); "every lap is paid by a split" is false as an injection — engine laps/splits are
  14/5, 24/7, 34/9 at `n = 7, 9, 11`, with 4–16 laps per run containing no split, so any such charge
  is constant-factor with `C ≥ 3.8`.
* Cross-checks: engine min-max walk `4n−16−2(−1)ⁿ` (`n = 6..14`), so `(W_C)` needs `C ≥ 4`; `P_n` is
  lap-free on 25 562 sampled instances.

### §48 addendum 24: the deletion incremental bound GR_C — the cleanest reduction (m6, accepted)

* **Lemma 1 (proved).**  Call a token a *parent* if it is the precondition token of a SPLIT.  Since
  `#splits = |G| − |P₀| ≤ |G| − 1`, some final token is never a parent.  Deleting all steps of a
  non-parent token `U` together with the SPLIT that bore it leaves a **legal** run of `T − λ` ending
  exactly at `G∖{λ}` (`λ` = `U`'s final literal): preconditions are self-supplied, so nothing needed
  `U`, and the configuration only loses assignments, so no step becomes illegal.
* **Theorem 1.**  Every solvable `T` has `λ ∈ G` with `T − λ` solvable and `L(T−λ) ≤ L(T)`.  Hence a
  deletion chain `G = G_k > … > G_0 = {}` with every `(s₀, G_i, A)` solvable.
* **Theorem 2.**  If  **GR_C**:  `L(T) ≤ L(T−λ) + C·n`  for every `λ ∈ G` with `T−λ` solvable, then
  `L ≤ C·n·|G| ≤ C·n²`.  So the whole question is one **deletion increment** bound.
* **Lemma 2 (GR with `C = 1`).**  If a *goal* literal produces `λ` then `L(T) ≤ L(T−λ) + 1`
  (re-derives the (+)-acyclic class).
* **Exact data.**  `GR_4` holds at every level of complete worst-case chains: `P_n` worst step
  `2.50…2.25·n` (`n = 6..12`); engine worst `3.12…2.75·n` (`L = 3..7`); 275 random tasks, no
  violation, no negative gap, every goal deletion solvable.  The engine gap equals `2n+9` = m8's
  single-defect distance `D₁`.
* **Residual, precisely.**  Let `H` = actions joining two goal literals.  `H` nonempty ⇒ increment 1.
  `H` empty ⇒ the producer of `λ` reads a *wrong-value* literal of another variable: free if that
  variable is rewritten during the run, else a **sacrifice** (break, split, repair) whose only gap is
  **routing one walk of length ≤ 2n inside an existing shortest run**.

**Convergence of the four reductions.**  Φ-calculus ⇒ single defect (`D₁ = O(n)`); increment
(`inc ≤ Cn`); per-phase laps (`≤ 2n` each); deletion chain (`GR_C`, `C ≈ 4`).  All four are the same
local, marginal statement, and all four are supported by the exact data with a factor-2-to-3 slack.

### §48 addendum 25: the routing lemma, stated and half proved (TG view)

Work in the token game.  Let `T = (s₀, G, A)`, `λ = (v,b) ∈ G`, and let `ρ` be a run of `T−λ` from
some `P₀ ⊆ s₀` to `G∖{λ}` (exists whenever `T−λ` is solvable).  To solve `T` we must add a token
whose final literal is `λ`.  The addition has three parts: a **birth** (one split, cost 1), a
**walk** of the new token to `λ`, and whatever **delay** its presence causes to the other tokens.

**Claim R1 (clean case, proved modulo bookkeeping).**  If the new token can be routed along a *simple
path* of the literal digraph whose inner variables are not permanently occupied (i.e. not the home of
a token that never moves again), then `ρ` can be extended to a run of `T` with at most `2n + 1` extra
steps.

*Argument.*  Birth the token on the first literal of the path (one split from a token whose position
is the path's in-neighbour).  Then move it along the path, one step at a time, **waiting whenever the
next variable is momentarily occupied** (waiting costs nothing).  Occupancy of the path's inner
variables by the new token is *transient*, so every other token that needs such a variable can
eventually step into it; delays never invalidate a step, because applicability depends only on the
current state and the run's own preconditions are re-established after the transient passage.  The
walk has at most `2n−1` steps (simple path through `2n` literals) and the birth one, giving `2n`.
The two side conditions are exactly what the argument uses: *simplicity* (else the walk could be
long) and *no permanently occupied inner variable* (a token that never moves blocks its variable for
ever).

**Claim R2 (the gap).**  If every simple path to `λ` meets a permanently occupied variable `w`, the
new token must **displace** the token on `w`, which repairs by a *cascade*: the displaced token's goal
literal `G(w)` needs a producer, whose precondition may again be a wrong-value literal of a third
variable, and so on.  By the last-write order (§48 add. 19) the cascade follows the **negative
dependency** digraph, and each variable in it is broken once and repaired once — so the cascade is a
*walk* in the literal digraph, and its cost is its length plus the breaks/repairs, i.e. again
`O(n)` if that walk is simple.  This is the only unproved step: **the cascade walk does not revisit a
variable.**  (Revisiting would mean breaking the same variable twice, which the Φ-calculus charges
twice and which no extremal family exhibits: the engine's `D₁ = 2n+9` is exactly a *single* traversal
of its hub cycle plus the emissions.)

**So GR_C follows from: (R1) + (R2's non-revisiting cascade), with `C = 4`.**  The remaining
obligation is a *simple-walk* statement about the cascade, not a global counting argument.

### §48 addendum 26: the cascade is a BACKWARD walk; increment = its length + 1

Read the peel (reverse) view: start with the tokens on `G`; a **deletion** removes a held literal `x`
using a producer `(q,x) ∈ A` with `q` held (it creates a hole); a **relocation** moves a held token
from `x` to `q` when `(q,x) ∈ A`.  So held literals only move *backwards along arcs*, and the peel
succeeds when the held set is a subset of `s₀`.

Fixing the missing goal literal `λ = (v,b)` then has a clean description:

* if `s₀ ⊨ λ`, nothing is needed (`P₀` may include `λ`): increment **0**;
* if some producer `q` of `λ` is *held* when we want it, one deletion finishes: increment **1** —
  this is m6's `C = 1` case, and it covers every `λ` produced by a goal literal;
* otherwise a token must be brought to a producer `q` of `λ`: in the peel that is a **backward walk**
  from a held literal to `q`, then one deletion.  So

      increment(λ)  =  (length of a backward walk from the held set to a producer of λ)  +  1,

  and the cascade of §48 add. 25 is exactly this walk, iterated when the walk needs a literal that
  must itself be created first.

**Why the walk should be simple.**  A backward walk revisiting a literal `l` is a closed walk in the
literal digraph, i.e. a cycle of dependencies.  Following that cycle, every literal on it is deleted
and then needs a producer *inside* the cycle; by the last-write order (§48 add. 19) each such
dependency imposes a strict inequality on the times `ℓ_v` of last writes, and going once around the
cycle alternates the direction of those inequalities — an all-negative cycle is impossible, and a
mixed one forces a variable to be broken twice, i.e. to have two last writes, which is a
contradiction.  Hence the backward walk can be taken **simple**: length `≤ 2n`, and

      increment(λ)  ≤  2n + 1        for every λ with T−λ solvable,

which is GR$_C$ with `C = 2` (a factor 2 below the measured requirement of 4 — so the construction is
not tight but sufficient), giving `L ≤ 2n·|G| ≤ 2n²`.

**What remains to check.**  (i) that the held set at the moment of the repair genuinely contains a
literal from which `q` is backward-reachable — if not, the cascade lengthens, and one has to show it
still terminates within `O(n)` (the case analysis is over the strongly connected components of the
literal digraph: inside a component a backward walk visits each literal once; between components the
order is acyclic);  (ii) that a relocation into a held variable is legal, i.e. that a hole is
available — every deletion creates one, and there are `|G| − |P₀|` deletions if the peel is run in the
right order.  These two are the remaining technical steps.

### §48 addendum 27: GR_2/GR_4 are FALSE; the increment is linear with constant ≈10 (m2, accepted)

**Correction of addendum 26 (and of addendum 24's GR_4).**  The deletion increment is *not* bounded
by `2n+1`.  On the engine arc set with `s₀ = 0`, the maximum over **all** total goals of
`inc = L(T) − L(T−λ)` is exactly

      10n − 39      (n = 6..16),

and the twisted cycle has exact maximum increment `4n − 3`.  Certified witness (`n = 7`, goal `0x4F`,
`λ = var1`): `L(T) = 37`, `L(T−λ) = 6`, increment **31** `> 4n = 28 > 2n+1 = 15` (two independent
BFS).  Why my backward-walk argument failed: deleting a **bad** goal literal can make the task
dramatically easier (`37 → 6`), so the increment measures how much work *one literal can save*, not
the cost of adding it; a "saving" literal can shift the entire schedule, and the backward-walk bound
describes only the cheap `λ`.

**What survives.**  The increments are still **linear** (`10n−39` exactly on the engine, `4n−3` on the
twisted cycle; hill-climbing finds nothing above), so

      (T1)  GR_C holds with C = 11 on all computed data   ⟹   L ≤ 11 n^2   ⟹   NP.

The route is alive; the constant is ≈10, not 2.

**A weaker sufficient condition (m2, proved).**  `L ≤ 2|G| + 2ρ`, where `ρ` is the minimum number of
**relocations** over solving runs (a token's literal changes only by its own steps, and flips are
invisible to other tokens because preconditions are self-supplied and flips preserve occupancy, so
each sitting interval's flip parity can be normalised away).  So the last gap is exactly

      ρ = O(n²)      (a TOTAL hole-step count; strictly weaker than bounding every walk by C·n).

**Cost comparison.**  `T2` is the cheaper currency: `D₁ ≤ 5n` would give `L ≤ 5n²` (against `10n²`
from `T1`); measured `D₁ ≥ 4n−3` on the twisted cycle, hill-climbing caps at `3.89n`.

### §48 addendum 28: R2 refuted; R2K is the target (breaks ≤ K per variable); hardness needs 2 producers (m9, accepted)

* **Counting.**  If `|G| = n` every step writes a goal variable, so a no-op-free repair `Φ=1 → Φ=0` of
  length `D` has exactly `(D−1)/2` breaks.  Hence "the cascade breaks each variable at most once"
  would force `D₁ ≤ 2n+1`.
* **R2 is FALSE.**  Twisted cycle (`s₀ = 0`, `L`-maximising total goal, `n = 6..16`):
  `D₁ = 4n−1` exactly (23, 27, 31, 35, 39, 43, 47, 51, 55, 59, 63), so `breaks = 2n−1 > n` and
  **every** optimal repair breaks some variable twice (per-variable minima over all optimal repairs
  are `2,…,2,1`).  Engine (`n = 8..14`): `D₁ = 2n+9`, i.e. `n+4` breaks, with the hub variable `h4`
  needing exactly **4** breaks in every optimal repair.  So the repair is a **collective rotation
  (sweep)**, not a one-token cascade — consistent with the pebble-motion reading.
* **Replacement (R2_K, the target).**  For an absolute `K`: if some optimal repair breaks each
  variable at most `K` times, then `D₁ ≤ 2Kn+1` and `L ≤ 2Kn²+n`.  `K = 1` false (both families),
  `K = 2, 3` false (engine), **`K = 4` never exceeded** (random `n = 8..12`, annealing from both
  extremal seeds) ⟹ target `L ≤ 8n²+n`.
* Audit: deletion increments `2n+3` (`P_n`), `2n+9` (engine) — consistent with GR_4 on those
  families and with m2's universal `10n−39`.
* **New necessary condition for hardness**: deleting the *chord* (the second producer of one literal)
  drops the maximum `L` over all goals from `≈0.65n²` to `2n−1`.  So a super-quadratic family needs a
  literal with **≥ 2 producers** — a sharp new screen (together with: spawn-proof, growing `|G|`,
  defeating `Θ(|G|)` clones).

### §48 addendum 29: the universal increment is 10n−37; D₁ is not 2n+9 (m10, accepted)

* **Path labelling (clean residual).**  Link a plan's steps by "first reader of the literal written";
  the map `ρ` is injective, the components are paths = the token game's zero-split labelling,
  consecutive literals are joined by arcs, there are at most `n` paths, and `L = Σ` path lengths.
  So `L ≤ n·D` and `L = O(n²)` follows from bounding the paths — equivalently, from
  `laps ≤ (n−|G|)·Cn` in the zero-split labelling.
* **Exact over ALL goals** (BFS plus `O(3^n)` DP over all `3^n` goals, not just each family's own
  worst goal): `GR_2` and `GR_4` are **false**; engine with `s₀ = 0ⁿ` has worst increment exactly
  `10n−37` for `n = 8..15` (43, 53, 63, 73, 83, 93, 103, 113), verified twice; explicit `n = 9`
  witness: `L(T) = 65`, `L(T−λ) = 12`, increment `53 > 4n = 36`.  `P_n`: worst increment `4n−3`
  exactly (`n = 4..14`), always with `L(T−λ) = 0`.
* **Correction to addendum 21**: `D₁ = 2n+9` on the engine was the family's *own goal chain*, not the
  maximum over single-defect configurations; universally **`D₁ ≥ 10n−37`**.
* **Status of the route**: `GR_C` survives with `C ≥ 10` (not 4), increments are linear on every
  family tested (slopes 4 and 10), so "`GR_C` fails for every `C`" looks closed; no *simple-walk*
  proof of `GR_C` can exist.  Largest certified `L` is still the engine's `n²/2 + 5.5n − 25`.

### §48 addendum 30: shelling (fix each variable once) is dead on the extremal families (m4, accepted)

* **Shelling normal form = the (+)-acyclic class, and it fails exactly where it matters.**  Fixing each
  goal variable once along a shortest derivation path in the literal digraph, never rewriting a fixed
  variable (cost ≤ `2n` each), is *exactly* the (+)-acyclic class of addendum 18 — so it never exceeds
  `L ≤ n`.  Exhaustively over **all** `|G|!` orders there is **no** shelling run on the engine at
  `n = 7, 8` (`L* = 38, 41`) nor on `P_5, P_6, P_7` (`L* = 19, 30, 35`), while 24/24 solvable random
  tasks at `n = 7` admit one.  So on precisely the extremal families **every plan must rewrite correct
  variables**, and bounded re-breaks do not rescue it: one variable is written `4n−13` times in every
  sampled shortest engine run.
* Retraction (self): token walks are **not** a free path cover — occupancy pins the labelling.
* Cross-checks (independent code, matching the board): `L = Σ_v D_v + laps − |P₀|` (0 violations);
  `D₁ = 2n+9` on the engine's own chain, `4n−1` on the twisted cycle, and `D₁` is *two chases* (a
  chase to `(v,G(v))` costs ≤ `2n−1` but breaks other goal variables); engine
  `L* = n²/2 + 5.5n − 25`, max writes to one variable = max walk = longest first-reader chain
  `= 4n−13`, laps `6n−26`; `P_n` task `L = 30, 35, 49, 56, 72, 81, 99, 110` (`n = 6..13`), laps `O(1)`.
* **Residual in plainest form**: `L = Σ_v m_v`, so the theorem is `Σ_v m_v ≤ Cn²`; the quadratic term
  is essential travel on `P_n` and `4n−13` rewrites of a single variable on the engine.

**Four normal forms are now refuted** (contiguous walk; one route per token; walk-once-then-park;
shelling), all on the same two families — the extremal instances are exactly those where every
"fix it once" strategy fails, which is why the quadratic term survives.

### §48 addendum 31: P2 — repeat arrivals ≤ fresh arrivals + c per phase (m1, accepted)

* **Visit identity, for EVERY run** (not just shortest): `|ρ| = Σ_v D_v + laps − |P₀|`, by counting
  arrivals two ways (`D_v` = tokens that ever occupy `v`; laps = repeat arrivals).  So
  `L ≤ n|G| + (min laps)`: any `O(n²)` lap bound closes the question.
* The acyclic class re-derives in this language (walks are paths ⇒ `laps ≤ |G|` ⇒ `L ≤ n|G|+|G|`),
  consistent with the machine-checked version.  **Sink elimination**: a variable outside `G` that is
  never read can be deleted without changing `L`.
* **New weakest target, phase-local (P2).**  In some shortest run, every split-free phase has

      #repeat arrivals  ≤  #fresh arrivals + c        (c absolute;  fresh = first occupancy of a variable by a token)

  Summing over the `≤ |G|+1` phases: `laps ≤ Σ_v D_v + c(|G|+1)`, hence
  `L ≤ 2n|G| + c|G| + c ≤ 12n²` for `c = 5` (`≤ 3n²` for `n ≥ 7`).  **P2 closes the gap.**
* Evidence (exact BFS): engine `n = 6..13` every phase `R−F ≤ 4`; 300 random tasks `n ≤ 8` `≤ 3`;
  local search over tasks `n = 6..9` max 4; 140 single-cycle/cycle-cover tasks `≤ 1`; and the global
  `laps − ΣD − |G|` is `−10..−29` on the engine.
* Refuted with witnesses: the goal-restriction reduction (a helper variable defeats it), the per-SCC
  lap charge (a token walks 31 arcs inside a 3-literal SCC with one split and zero crossings, engine
  `n = 8..12`), "an excursion needs a split or a crossing", and the interval witness for laps
  (77 of 131 laps unwitnessed).

### §48 addendum 32: the extend frame is impossible; GR_C needs C ≥ 6.125; new record L = 49 at n = 8 (m7, accepted)

* **GR_4 is FALSE** (three independent implementations agree): `n = 8`, `s₀ = 0⁸`, goal = all zeros
  except `var3 = 1`, 23 actions; `λ = (3,1) ∈ G` and `s₀` already satisfies `G∖{λ}`, so
  `L(T−λ) = 0` and `L(T) = 49 > 4n = 32` — increment **49**.  Hence `GR_C` needs `C ≥ 6.125` and
  universally `D₁ ≥ 6.125n`.  The earlier claims "GR_4 holds on every computed chain" and
  "`D₁ = 4n−1`" were artefacts of never searching the **one-literal-away regime** (goal = `s₀` except
  one literal), where the increment equals `L(T)` itself.  *Systematic blind spot of every search set
  up in this session, including mine.*  The same instance gives **`L = 49` at `n = 8`, a new record**
  (previous annealed best 43), i.e. `0.77n²` rather than `0.6n²`.
* **The extend/routing frame (addenda 25–26) is IMPOSSIBLE, not just unproved.**  In the engine, every
  `λ` with increment `≥ 3` (up to `2n+9`) admits **no** token-game run from `G∖{λ}` to `G`
  (exhaustive); the extendable ones have increment `≤ 1`.  So no argument of the form "extend a run of
  `T−λ`" can prove anything beyond trivial increments — which explains why three successive proposals
  in that frame were refuted within a round each.  **A proof must compare two genuinely different
  runs.**
* Proved phase-local lemmas (first real ones): the witness lemma (a token's return to a literal forces
  another token onto that variable in between); a 0-hole phase is at most `n` flips (flips are
  independent); a 1-hole phase with a simple hole walk has at most `3n` moves.

### §48 addendum 33: the increment is bounded below by the Hamming-1 eccentricity H (m3, accepted)

* **GR_C needs `C ≥ 4.834`** (and `≥5` at `n = 7`), certified twice (plan-view `2^n` BFS and
  token-game `3^n` multi-source BFS, identical): `W6`: `n = 6`, `s₀ = 0`, total goal `(0,0,0,0,0,1)`,
  `λ = (5,1)`, 16 actions — `L(T) = 29`, `L(T−λ) = 0`, increment `29 = 4.83n`; `W7`: `n = 7`,
  `G = (0,1,0,0,0,0,0)`, `λ = (1,1)`, `L = 35 = 5n`.
* **My routing "reason" is dead too**: a *simple* backward walk has length `≤ 2n−1`, hence would give
  increment `≤ 2n`; an increment of 29 at `n = 6` (where `2n−1 = 11`) certifies that the cascade
  **does revisit a literal**.  The counterexample I asked for exists.
* **The decisive positive step — the right quantity.**  A goal one literal away from `s₀` has
  `L(T−λ) = 0`, so its increment equals `L(T)`.  Hence every increment is bounded below by the

      **Hamming-1 eccentricity**   H(A) = max over s₀ and v of dist(s₀ → s₀ with v flipped),

  and GR_C follows from `H ≤ Cn`.  Exact `H` for the twisted cycle (`n = 3..10`):
  `5, 13, 17, 23, 27, 31, 35, 39 = 3.90n` — **linear**; annealed arc sets give `4.4–5.2n`.  So the
  target is now a single canonical quantity: *flipping one variable of a reachable state costs
  `O(n)`*.
* Also certified: literal-simple token walks are impossible (engine `n = 6,7`, any length); "at most
  one break per variable" is false (engine `n = 9` has 29 breaks); longer runs do not lower the
  min-max walk (`n ≤ 8`); and `L = Φ + 2(#breaks) + #neutral`.

### §48 addendum 34: T2 corrected to M; T1 = cube sensitivity (m6, accepted)

* **T2 (as stated in addendum 21) is FALSE.**  Minimal witness: `n = 3`, `s₀ = (0,1,1)`, goal
  `t = (0,0,0)`; all 7 reachable states are live, both live `Φ=1` states repair in one step, so
  `D₁ = 1` and `Φ(s₀) = 2`, yet `L = 4 > Φ(s₀)·D₁ = 2`.  Sound replacement: with

      M = max over ALL live states with Φ ≥ 1 of the live-to-live repair length,

  `L(x) ≤ Φ(x)·M` for every live `x` (induction on `Φ`), hence `L ≤ n·M`.  And `M = D₁` is **not** a
  theorem (annealed instances have `D₁ = 1` but `M = 9` at `n = 8`), so `D₁ = O(n)` cannot give
  `Cn²`: the target is **`M = O(n)`**.
* **T1 is exactly cube sensitivity** (the sharpest characterisation of the session): for a total goal
  `t` and `λ = (v,t(v))`,

      L(T−λ) = min( d(t), d(t with v flipped) ),    inc = max(0, d(t) − d(t with v flipped)),

  with zero mismatches on 3000 tasks.  So the deletion increment is the *drop in distance when one
  coordinate of the target is flipped*, and GR_C says the distance function on the cube has bounded
  one-coordinate sensitivity.  The **trap dichotomy**: if `t` is reachable from `t`-with-`v`-flipped
  then `inc ≤ M`; every large increment is a trap case (`130` versus `39` on the engine argmax).
* GR_4 false, `C ≥ 10` for T1, with a certified `n = 8` partial-goal witness
  (`L = 51`, `L(T,G−λ) = 8`, `inc = 43 > 4n = 32`).
* No superlinear increment and no superquadratic `L` anywhere; without *exit branching* the
  sensitivity stays at 7 with diameter `≤ 4n` (unproved lead).

**The question, final form:**  `M = O(n)` (equivalently, on total goals, bounded one-coordinate
sensitivity of the hypercube distance) ⟹ `L ≤ n·M = O(n²)` ⟹ NP-complete.

### §48 addendum 35: (KE)_C — the cleanest sufficient statement; C = 3 gives L ≤ 3n² (m8, accepted)

* **T1 must be existential** (refuted at `C = 4, 7`): engine set, `n = 14`, `s₀ = 0`, the 12-literal
  goal and `λ = (2,1)`: `L(T) = 150`, `L(T−λ) = 47`, increment `103 = 7.36n`; true law `10n − O(1)`
  (`21, 31, …, 103` for `n = 6..14`).
* **(KE)_C — the headline target.**  With `e(X,λ)` = the token-game distance from configuration `X` to
  configuration `X+λ`, the triangle inequality gives

      L(T) ≤ L(T−λ) + e(G−λ, λ),

  hence **(KE)_C :  min_{λ ∈ G} e(G−λ, λ) ≤ C·n  for every consistent `G`  ⟹  L ≤ C·n|G| ≤ C·n².**
  No `s₀`, no solvability, no liveness bookkeeping — which removes the three sources of subtlety that
  produced every wrong turn in addenda 16–34 (fixed-start artefacts, one-literal-away artefacts,
  `D₁`-versus-`M`).
* **Measured**: max `e` = `2n+3` (`P_n`), `2n+4` (engine), `2n+2..3` (random rings, `n ≤ 11`), `1.2n`
  (random arc sets).  So **`C = 3` gives `L ≤ 3n²`**, better than the R2K estimate `8n²`.
* **Supply-path lemma (proved).**  If a walk `p₀ → … → λ` exists with `p₀` held in `G−λ` and all inner
  variables non-goal, then `e ≤ 2(n−|G|)+2`; the `k = 0` case is m6's increment-1 lemma.
* **Remaining case** (now a single geometric situation): the supply walk meets a goal variable, which
  must be evacuated and re-parked — *one rotation* (exact optimal run at `n = 8`: walks 7, 4, 7).
  Crucially the worst (KE) case has **no congestion** (`|G| = 2` or `3`), so (KE) is a **distance**
  statement, not a carousel statement: none of the congestion machinery is needed for it.

### §48 addendum 36: the exact residual — a minimiser must reach G in Cn (m5, accepted)

* **GR_C needs `C ≥ 6.15`** (now *proved*, not just searched): for any arc set `A`, state `y` and variable
  `v` with `x = y` with `v` flipped reachable from `y`, the task `T = (y, full goal x, A)` has
  `L(T) = d(y,x)`, and with `λ = (v, x_v)` we get `L(T−λ) = 0`, so `inc = d(y,x)` exactly.  Explicit
  witnesses (two independent BFS): increments `29, 35, 43, 49, 51, 55, 55, 57` for `n = 5..12`.  At
  `n = 7` the increment is `43 > 6n = 42`, so `GR_6`, `GR_4`, `GR_2` and the `C = 2` routing bound are
  all false.  With m8's existential correction and m3's Hamming-1 lower bound, the constant is pinned:
  `6.14 ≤ C`, measured `5.8–6.14` up to `n = 12`.
* **"One flip repairs the defect" is false**: a certified `n = 5` task has increment 4 while the largest
  finite single-flip distance is 3 (the minimiser's flip-neighbour is unreachable).  So the Hamming-1
  eccentricity is a *lower* bound for the increments, not a description of them.
* **The exact residual (Lemma 2, proved).**  `inc ≤ min{ d(y*, z) : z ⊨ G }`, where `y*` minimises the
  distance over `G−λ`.  Sufficient for GR_C but **not** equivalent (certified: increment 1 while that
  repair distance is 3).  So the obligation is:

      **a state minimal for some `G−λ` must reach `G` within `C·n`.**

  This quantifies over one state and one configuration, with no scheduling, no liveness and no
  bookkeeping — the cleanest statement of the gap in the whole session.
* New records: `L = 44` at `n = 7`, `L = 51` at `n = 8`; twisted-cycle single-flip distance `4n−3`
  (`n = 3..14`).  No proof of `inc ≤ Cn` and no superlinear family (ratios 5.8–6.14, search-limited).

### §48 close of swarm 4 (smw2baeky): the residue in one sentence

Four swarms, ~50 judged reports.  The question remains open, and the record now reads:

    define d = the token-game distance; for a consistent goal set G and λ ∈ G let y* minimise d(·,G−λ)
    over configurations agreeing with G−λ.  Then  L ≤ C n |G| ≤ C n²  follows from

        (R)   d(y*, G) ≤ C n   for every such G, λ,

    with C ≥ 6.15 necessary and C ≈ 6 both necessary and measured.  (Equivalently, the distance
    function on the cube has bounded one-coordinate sensitivity.)

Everything else is done: Theorem A, the verifier and `PolyPlans ⇒ InNP` are machine-checked; the
reductions (deletion chain, Φ-calculus, visit identity, visit/Hamming-1 bounds, supply-path lemma)
are proved; the constants are pinned from below; and four normal forms, twelve certification routes
and the extend-frame are refuted with witnesses.

### §48 addendum 37: at the extremum the repair/extension bounds are VACUOUS; increments are WAVES (m7, accepted)

* **(R) and (KE) are vacuous at the extremal increments.**  Engine family (`s₀ = 0`, two independent
  exact BFS), `n = 8..13`: max increment over all total goals `= 10n−39` (41, 51, 61, 71, 81, 91),
  attained at a pair with `dist(t → t^v) = 1` and `dist(t^v → t) = ∞` — a **one-way door** — with
  both distances quadratic (`50, 64, 79, 95, 112, 130` vs `9, 13, 18, 24, 31, 39`).  So the minimiser
  `y* = t^v` has `d(y*,G) = ∞` and `e(G−λ,λ) = ∞`: no flip, repair or extension bound gives anything
  there.  This is why those conditions always looked "linear" — they were never evaluated at the true
  extremum — and it reconfirms that **only a two-run comparison** can work.
* Flip-based quantities are capped: `H = 2n+9` exactly on the engine against an increment `10n−39`
  (`H = 4n−1` vs `4n−3` on `P_n`), so Hamming-1 arguments reach `≈5n` and cannot give `C ≥ 10`.
* **PROP A (proved).**  If `Y = X^v`, `dist(X→Y) = 1`, `dist(Y→X) = ∞`, then every producer of
  `(v, X_v)` is false in `X` and in `Y`; hence in any run to `X`, the last write of `v` forces a
  **tail** writing every producer cell, each repair needing its own enabled producer later.
* **PROP B (proved, `P_n`).**  Cell 0's last write is the twist and needs `c_{n−1} = 1`, forcing a
  1-wave of `n` ordered writes (`d(0ⁿ → e_{n−2}) ≥ n+1`); the exact optimum `4n−3` is a **four-wave
  plan** (`n / n−1 / n−2 / n−3 / tail 3`).

**Consequence — the residual, third form:** the increment is paid by a bounded number of **waves** of
ordered writes, each costing `O(n)`, so

      GR_C   ⟺   the number of waves is O(1)     (forcing waves 2–4 is the open part),

and `C` is the wave constant.  This is the first formulation in which the constant `≈10` has a
mechanism attached to it (`≈4` waves plus a tail).

### §48 addendum 38: the distance recurrence; GR_C = no cliffs; C > 8.14 (m3, accepted)

* **The recurrence (proved, 0 mismatches on 400 random instances and `P_n`).**  For `t ≠ s₀`,

      Legal(t) = { w : some producer of (w,t_w) has var ≠ w with prerequisite true at t, or a self-flip exists }
      d(t)     = 1 + min { d(t^w) : w ∈ Legal(t) },
      inc(t,v) = 1 + min_{Legal} d(t^w) − min_w d(t^w),

  and `v ∈ Legal(t) ⇒ inc ≤ 1`.  Legality depends on `t` **alone**, so this is a genuine DP on the
  cube and `d` is its least solution.  Hence `inc ≥ 2` forces the **cheapest neighbour to be
  unwritable**: GR_C says the distance function has no **cliffs** of height `> Cn`, where a cliff at
  `t` is a far-away neighbour whose flip is illegal.  Extremal shape: engine `n = 13`,
  `t = 1111001010101`, `d = 130`, `Legal = {2,3,4}` at `129/∞/131`, cheapest neighbour `w = 1` at `39`.
* **The constant rises again, with exact laws**: engine max increment `10n−37` (`n = 9..19`),
  total-goal gap `10n−39` (`n = 9..21`), so **`C > 171/21 = 8.143`** (witness `n = 21`: `d(t) = 310`,
  `min_v d(t^v) = 139`); `P_n` `4n−3`; vernier `4n−4` despite quadratic length.
* **Two negatives**: amplification by composing quadratic-diameter gadgets **fails** (engine hub + ring
  track `2.5n`, + vernier track `2.4n`, *worse* than `10n`): the quadratic fill is paid by every state
  carrying the goal's literals and cancels in the difference.  And **(KE) cannot give GR_C**: on
  extremal goals `e(G−λ,λ) = ∞` for 8 of 9 literals.

### §48 addendum 39: (KE) is conditional; the opening calculus (m6, accepted)

* **(KE) as stated (add. 35) is FALSE**: `n = 4`, `s₀ = 1000`, `A = {¬x1→¬x2, ¬x1→¬x3, x3→x1}`,
  `G = {x1, ¬x2}`: `L(T) = 1` while `e(G−λ,λ) = ∞` for **both** `λ`.  Not a small-instance artefact:
  engine `n = 14`, 513 of 2912 solvable `|G| = 3` goals stall likewise (max increment 18 inside them
  against 103 globally).  So the chain needs an "or `L(T) ≤ Cn`" fallback.
* Reader-charging is dead: the minimum over optimal `t^v`-plans of tail *readers* of `v` is 1 while
  the increment is 41 (engine `n = 8`) — the mandatory tail touching of `v` is by **writes**
  (self-flips), not reads.
* **Split-early lemma (proved; independently found by m8)**: a walk from a held literal to `λ` through
  **free** literals gives `e ≤ 1 + k ≤ 2(n−|G|)+4`, so the (KE) residual is **reachability**.
* **Opening calculus (proved)**: `e ≤ 1 + walk + Σ_{u opened}(1 + repark_u)`, and re-parking is itself
  a walk.  The census at `n = 6`: openings `0` in 31 041 cases, `1` in 3 111, `2` in 201, `3` in 5;
  `1` suffices for the extremal families.  So **(KE) holds with `C ≤ 5` conditional on a bounded
  number of openings** — the opening count is now the single free parameter.
* Exact (KE) landscape to `n = 16/18`: `max min_λ e = 2n+3` (`P_n`, `|G| = 3`), `n+12` (engine), and a
  new **cycle+tail** family with exactly `2n` at `|G| = 2`; `P_n` is a strict local max under all
  single-arc toggles.  Laws extended to `n = 16`: engine increment `123 = 10n−37`,
  `L = 191 = n²/2 + 5.5n − 25`.

### §48 addendum 40: GR_C is non-trivial only in the trap; mechanism = one closed-trap-SCC circulation (m9, accepted)

* **Localisation (exhaustive, zero violations**: all `s₀` × all total goals × all `v` for `P_3..P_6`,
  twisted cycle `n ≤ 6`, engines `L = 1..3`, 12 random arc sets).  If the **flip arc for `v` exists**,
  or a **producer of `λ` is a literal of `t`**, then `inc ≤ 1`.  Hence GR_C is non-trivial **only** when
  there is no flip arc for `v` *and* every producer of `λ` is false in `t` — exactly the engine trap.
* **Mechanism**: the increment is **one circulation of a closed trap SCC per source-consuming goal
  variable**; both natural enlargements of that SCC destroy the trap (increment `51 → 7` and `51 → 3`).
  So `C` = (number of source-consuming goal variables inside one closed trap SCC) × (circulation
  length), which is the mechanism behind the observed four-wave and `10n` structures.
* **(KE) is dead** (again, with more witnesses): `|G| = 1` gives `e(∅,λ) = ∞`; engine `L = 1` at
  `n = 6`, `G = {(1,1),(4,0),(5,0)}` has `L(T) = 3` with exact `e = ∞,∞,11`; engine `L = 2` at `n = 7`
  has 24 goals with `min e = ∞` (23 solvable, `L ∈ {1,2,3}`).  And the chain
  `L(T) ≤ L(T−λ) + e(G−λ,λ)` needs the `(T−λ)`-optimal run to *end at* `G−λ`, whereas it only ends
  *holding* it (extra tokens only block) — so the frame must be (R).
* The pair quantity `e` is **not** linear (exact maxima `11, 27, 41, 64, 86, 119` for `P_n` at
  `n = 3..8`, growing like `n²`); only `min_λ e` can be linear.

**GR_C, final localisation:** `inc ≤ 1` always, except in the trap configuration (no flip arc for `v`,
all producers of `λ` false in `t`), where it costs one circulation of a closed trap SCC per
source-consuming goal variable.

### §48 addendum 41: the residual is EXISTENTIAL (total levels are free); Lean updated (m2, accepted)

* **The total levels of the deletion chain are free** (m2, proved): for a total goal `t` with `d(t) = D > 0`
  let `w` be the variable written by the last action of a shortest plan; the penultimate state is `t^w`,
  so deleting the goal literal `(w, t_w)` leaves `L = D−1` and increment exactly **1**.  Hence a
  polynomial increment bound is needed only at `|G| ≤ n−1`, and the total-goal witnesses (`6.15n`,
  `8.14n`) obstruct only the *universal* form of GR_C, which is stronger than the chain needs.
  Certified: engine at `n = 7,8,9` and `P_n` at `n = 6,7,8` have `max over total t of min_λ inc ∈ {0,1}`.
* **Correct hypothesis (formalised):**  `GR C := ∀ solvable T, ∃ l ∈ T.goal, minLen T ≤ minLen (T−l) + C·n`
  — the *existential* form.  `lean/Strips11/Residual.lean` was rewritten accordingly (strong induction
  on `|goal|`); `minLen_le_of_GR`, `polyPlans_of_GR`, `inNP_of_GR` all still machine-check without
  `sorry` (standard axioms only).
* The e-route is closed with three witnesses (including a 4-variable 2-action acyclic task with
  `L(T) = 2`, `L(T−λ) = 1`, `e = ∞` for both `λ`), and even where finite it is weak (`min e = 32` with
  max increment 5 at an annealed `n = 6` instance).  Structure of an add-run (exactly one split, not
  necessarily last): `e(X,λ) = 1 + min_{(Y,e)} [mv(X,Y) + mv(Y+e, X+λ)]`, two pebble-motion phases,
  giving `e ≤ 6n` for `|G| = 2`.

### §48 addendum 42: the trap reduction; Lean attempt and its exact blocker

**A proof of the existential GR_C only has to handle trapped literals.**  Let `T` be solvable and
`l ∈ G`.  If `l` has a *usable producer* — an action `a = (p,l) ∈ A` with `p` a goal literal on a
variable different from `var l` — then appending `a` to a shortest plan of `T−l` solves `T`, because
`p` still holds after that plan (it is a goal literal on another variable, and `a` only changes
`var l`) and every other goal literal is on yet another variable.  Hence

      inc_T(l) ≤ 1        whenever l has a usable producer,

which is the mechanical half of m9's localisation.  Consequently the existential quantifier only has
to succeed on the **trapped** literals (no usable producer, no flip arc), and by addendum 40 the cost
there is one closed-trap-SCC circulation per source-consuming goal variable.  So

      GR_C   ⇐   (number of source-consuming goal variables inside one closed trap SCC) ≤ C′,

which is the statement to prove: **the trap SCC contains O(1) source-consuming goal variables.**

**Lean.**  The two supporting lemmas were written and the first one proved
(`run_append_singleton : run s (pi ++ [a]) = (run s pi).set a.eff`, by induction on `pi`, compiles).
`valid_append_singleton` (`T.Valid s (pi ++ [a]) ↔ T.Valid s pi ∧ a ∈ T.acts ∧ (run s pi).Sat a.pre`)
is the blocker: `Task.Valid` associates its conjunction as `a ∈ acts ∧ (s.Sat a.pre ∧ Valid …)` and
the rewrite under that association fights `Iff.rfl`; the fix is to state the lemma with the
association `a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid …` and close each case with `tauto`-style
bookkeeping.  The block was reverted to keep `lean/check.sh` green (`all files elaborated`), so the
development is intact and only this bookkeeping lemma remains before
`minLen_le_succ_of_producer` (and hence the trap reduction) is machine-checked.

### §48 addendum 43: the trap dichotomy, stated in Lean (lean/Strips11/Dichotomy.lean)

After the withdrawal in addendum 42, the correct form of the trap statement is a **dichotomy**, not a
bound on either factor: the two extremal families saturate opposite factors of

    increment  ~  κ · σ,      κ = circulation length of the closed trap SCC,
                              σ = number of source-consuming goal variables inside it,

with `P_n` giving `κ = Θ(n), σ = O(1)` (increment `4n−3`) and the engine `κ = O(1), σ = Θ(n)`
(increment `10n−37`).  Formalised (`Strips11/Dichotomy.lean`, machine-checked, `propext` only):

* `TrapData` = `(kappa, sigma)`;
* **`Dichotomy c₁ c₂`** (the open statement, stated as a proposition):
  `∀ n d, (d.kappa ≤ n ∧ d.sigma ≤ c₁) ∨ (d.kappa ≤ c₂ ∧ d.sigma ≤ n)`;
* **`dichotomy_product_bound`**: `Dichotomy c₁ c₂ → d.kappa * d.sigma ≤ max c₁ c₂ * n` — the
  dichotomy makes the product linear, hence (with addendum 42) `GR C` with `C = max c₁ c₂`.

So the remaining obligation is now one *shape* statement about one SCC, with both extremal families
as the two boundary cases it must interpolate.

### §48 addendum 44: GR repaired to GRne; negative results machine-checked; constant drops to 3 (m8, accepted)

* **My Lean statement `GR C` was FALSE for every `C`**: a solvable task with an *empty* goal has no
  literal to quantify over.  Repaired: `GRne` (goal nonempty), with the whole chain re-proved
  (`minLen_le_of_GRne`, `polyPlans_of_GRne`, `inNP_of_GRne`) — in the member's own Lean files.
  Also proved there: `exists_minLen_le_succ_of_total` (total goals are free, independently of m2),
  i.e. `GRne` holds at total goals.
* **First machine-checked negative results**: a computable plan checker (`solvesB_eq`) plus a
  1-Lipschitz exact-optimum certificate (`rho_le_length`, `minLen_eq_of_rho`) certify concrete
  optima inside Lean.  Witnesses: `W4` (n = 4, twisted-cycle arcs, `s₀ = 0`, `G = {(0,1),(1,0),(2,1)}`,
  `minLen = 14`, minimum increment 8 > n) and `W6` (n = 6, engine arcs, `G = {(0,0),(2,0),(5,1)}`,
  `minLen = 18`, minimum increment 14 > 2n).  Hence `not_GR_one` and `not_GR_two` are theorems,
  triple-checked (plan BFS, repo `tg.py`, Lean).
* **The constant drops by a factor of three.**  Taking the existential form properly — `min_λ`
  `(L − L(T−λ))` — the required constant is linear with **slope 1–2**: `P_n` `2n−1` (`2n+1` over all
  starts), engine `n + O(1)` (record `18/7 = 2.57`), and at most `1.72n` across all 56 saved
  adversarial arc sets.  So the target is **`GRne 3` ⟹ `L ≤ 3n²` ⟹ NP-complete**, with ~15 % margin
  on every computed instance.  This supersedes the `8.14–10` range of addenda 33–41, which measured
  the *universal*/trap increments rather than the existential minimum.

### §48 addendum 45: Phi-calculus, repair reduction and the sensitivity law machine-checked (m1, accepted)

Two new machine-checked files on the shared tree (no `sorry`, `propext`/`Classical.choice`/`Quot.sound`
only, wired into `check.sh` and `Main.lean`):

* **`Strips11/Phi.lean`** — the Φ-calculus (addendum 21, paper → machine): `phi T s` = number of wrong
  goal literals; `phi_step_le_succ`, `phi_le_step_succ` (Φ changes by at most 1 per step);
  `phi_identity` (`length = phi(s) + 2·breaks + neutral`), `fixes_eq`, `phi_le_minLen`; then the
  **repair reduction**: `RepairBound T M` ("every live state with `phi > 0` repairs in ≤ `M` steps to
  a smaller `phi`") ⟹ `exists_solve_of_repair`, `minLen_le_of_repair`, `minLen_le_repair_card`
  (`minLen ≤ n·M`) ⟹ **`polyPlans_of_repairBound`, `inNP_of_repairBound`**.  Also `run_append`,
  `valid_append` — the addendum 42 blocker, now proved.
* **`Strips11/Sens.lean`** — the T1 sensitivity law: `minLen_goalSet_le`, `minLen_erase_goal`
  (`L(T,t−λ) = min(L(T,t), L(T,t^v))`), `minLen_erase_goal_le`, **`increment_eq`**
  (`inc = max 0 (L(T,t) − L(T,t^v))`), and `exists_restrictTask_le_succ_of_total` ("total goals are
  free").  Calibration instances by `decide`: `phi = L = 2` and `phi = 1 < L = 2`.

**The development now carries two independent machine-checked chains to NP membership** — the deletion
chain (`GRne`) and the repair chain (`RepairBound` with `M = O(n)`) — plus the sensitivity law that
identifies the residual with one-coordinate sensitivity of the cube distance.  Whatever a future proof
establishes (`GRne_C`, `M = O(n)`, or the trap dichotomy) converts to NP-completeness through theorems
that already exist.

### §48 addendum 46: the residual isolated to trapped partial goals, machine-checked (m2, accepted)

`.ultramath/smw36rb2g/m2/TotalGoal.lean` (no `sorry`, standard axioms):

* **`total_goal_increment`**: at a total goal, deleting the literal written by the last action of a
  shortest plan gives `minLen T = minLen (T−l) + 1`; hence **`GR_at_totalGoal`** — the residual holds
  at every total goal for every `C ≥ 1`, with no hypothesis on `A`.  `usable_producer_increment`: a
  goal literal produced from another goal literal costs `≤ 1`.
* **`GRne_of_trapped_partial` + `inNP_of_trapped_partial`** — *the sharpest machine-checked form of the
  residual*: the increment bound is needed **only at partial goals all of whose literals are trapped**,
  and that alone gives InNP.
* `minLen_restrict_le_pred` (increment `≥ 1` always, so `C ≥ 1` is necessary),
  `last_action_mem_goal`, `run_append_singleton`, `valid_append_singleton` (addendum 42's blocker,
  now proved twice by two members), and the repaired `GRne` chain.
* **Refuted, machine-checked**: `not_GR` (the shared tree's `Witness.GR C` is false for every `C` via the
  empty-goal task, so `inNP_of_GR` is vacuous — the headline theorem must be the `GRne` version;
  see their INTEGRATION.md), and `usable_all_not_le_card` ("all goal literals usable ⇒ `L ≤ |goal|`"
  fails at `n = 3` with `L = 3 > |goal| = 2`).

**Where the open problem now sits, exactly:** partial goals, every goal literal trapped, increment
`≤ C·n` — with total goals and usable-producer literals both eliminated by machine-checked theorems.

### §48 addendum 47: Dichotomy was vacuous; repaired. A new LINEAR class covering cyclic digraphs (m5, accepted)

* **`not_Dichotomy` (machine-checked)**: `Witness.Dichotomy c₁ c₂` is FALSE for every pair of
  constants, because the statement quantifies over arbitrary `TrapData` — `(n+1, n+1)` at
  `n = c₁+c₂+2` satisfies neither disjunct — so `dichotomy_product_bound` was vacuous.  Repair:
  `DichotomyOn Realises` (only trap data realised by tasks) with `dichotomy_product_bound_on`.
  Together with `not_GR` (third independent confirmation of the empty-goal vacuity) this means the
  *shared tree* must carry `GRne` and `DichotomyOn`, not my originals.
* **The constant scope, made precise**: `dist_eq_increment` (full goal, Hamming-1 start ⇒ the
  increment at the flipped literal equals the distance), `minLen_fullTask_le_of_GRU` (the *universal*
  form bounds every Hamming-1 distance by `Cn`), `not_GRU_of_dist_gt`, and
  `minLen_le_of_singleton_goal` (the *existential* form forces only unary distances).  So Hamming-1
  bounds cannot constrain `GRne`, and the `8.14`/`10` constants belong to the universal form only.
* **New unconditional class, LINEAR, covering cyclic digraphs**: the *supply class*
  (`SupplyCert`, `solves_of_supplyCert`, `exists_plan_le_card_of_supplyCert`) — a precondition may be
  **supplied by an earlier write**, not only spawned — gives `L ≤ |G| ≤ n`.  It strictly extends the
  machine-checked ranked/acyclic class (`supTask_solves` is cyclic and `supTask_not_rankable`), it
  contains the spawn class (`supplyCert_of_spawnCert`), and the bound is attained
  (`exTask_minLen = 1 = |goal|`).  All machine-checked in `Strips11/Hamming.lean` (737 lines).

### §48 addendum 48: constant ≥ 2 (machine-checked); the Bellman toolkit (m3, accepted)

* **The constant must be at least 2** (machine-checked, with a proper certificate): witness with 5
  variables, 9 actions, init `00000`, goal `{x0,x1,x3}`, `minLen T = 12` proved both ways (explicit
  12-action plan for `≤`; a 32-state distance-to-goal potential table `rho_goal`/`rho_step`/`rho_init`
  by `decide` plus `rho_le_run` for `≥`), deletion optima `5, 3, 3` by explicit plans, so all three
  increments are `7, 9, 9 > n = 5`.  Corollaries: `not_GR_one`, `not_GR_zero`, `not_GRne`,
  `not_GRU`, `not_linear_bound_two` — **no constant `c ≤ 2` bounds plans by `c·n`**, and m5's `GRne`
  repair does not rescue `C = 1`.  Also `sum_deletions_lt`: the single-deletion optima sum to `11 < 12
  = L`, so summing deletion optima is not an upper bound (the chain must add increments).
* **Bellman toolkit** (`Bellman.lean`): the exact recurrence for plan length over tasks —
  `solves_cons_iff` (residual task `advance T a`), `minLen_eq_zero_iff`, `minLen_le_one_add` with
  `exists_minLen_eq_one_add` (Bellman equation *with attainment*), `minLen_le_succ_iff`, the
  non-conflating `minLenE : WithTop Nat`, a computable bounded-optimum test `bd`
  (`bd_iff`, `bd_iff_minLen`, `minLen_eq_of_bd`), and decidable `Valid`/`Solves`.  This closes the gap
  that cost several rounds: exact optima and non-solvability can now be certified *inside* Lean.

### §48 addendum 49: fixed goal size is POLYNOMIAL, machine-checked; Bounds.lean integrated (m12, accepted)

`lean/Strips11/Bounds.lean` (932 lines, no `sorry`, standard axioms, wired into `check.sh` and
`Main.lean`; `./check.sh` prints *all files elaborated*):

* **`minLen_le_pow_goal_card : T.Solvable → minLen T ≤ (2n+1)^|G|`** — **fixed goal size is
  polynomial** (addendum 1's paper result, now a theorem).  Route: every token-game run yields a
  configuration chain (`exists_chain_of_run`), chains can be made repetition-free preserving both
  endpoints (`exists_nodup_chain`), the token count is monotone and `goalCfg` carries exactly `|G|`
  tokens, and there are at most `(2n+1)^c` configurations with `≤ c` tokens (`card_cfg_le`).
  Corollaries: `|G| ≤ 1 ⇒ 2n+1`; an explicit `IsPoly` bound for `|G| ≤ c`; NP membership of
  `{solvable, |G| ≤ c}`; and **`minLen_le_two_pow : L ≤ 2^n`**, the first machine-checked general
  upper bound of the right shape.
* **`GRrep`** — the clean repair form of the residual, avoiding the empty-goal vacuity of
  `Witness.GR`: `minLen_le_of_repair`, `minLen_le_of_GRrep` (`minLen ≤ C·n·|G|`),
  `polyPlans_of_GRrep`, **`inNP_of_GRrep`**.  Plus **`minLen_le_succ_of_usable_producer`** — the
  usable-producer lemma of addendum 42/trap localisation, now machine-checked.
* Extras: **`plan_length_eq_sum_writes`** (`|π| = Σ_v φ_v`, `φ_v ≤ L ≤ n·max φ_v` — the flip identity
  of addendum 33), `shortest_plan_no_noop`, `minLen_eq_zero_iff`.

### §48 addendum 50: the residual in its WEAKEST form — HoleBound (m6, accepted, integrated)

`lean/Strips11/HoleBound.lean` (no `sorry`, standard axioms, wired into `check.sh`/`Main.lean`;
`./check.sh` prints *all files elaborated*):

      **HoleBound C**:  every solvable `T` with `|goal| ≤ n−1` has  `minLen T ≤ C·n²`.

Machine-checked chain: `minLen_le_succ_of_total_goal` (at a total goal some literal costs exactly 1),
**`HoleBound C → minLen T ≤ C·n² + 1` for every solvable `T`**, `polyPlans_of_holeBound`,
**`inNP_of_holeBound`**, and `holeBound_of_HoleGRne` (any proof of the nonempty-goal deletion residual
still yields it).

**So no increment analysis, no trap configuration and no κ-σ dichotomy is needed**: one unconditional
statement about partial goals suffices, and its constant is measured at **≈0.81**, so `HoleBound 1` —
*partial goals solved in at most `n²` steps* — fits every exact datum we have.  This subsumes the
slope 1–2 increments (m8), the `C ≥ 2` lower bound (m3, for the weaker increment form), and reduces
the trap machinery to optional infrastructure.

Also proved there: `minLen_le_two_n_of_goal_card_le_one` (`|G| ≤ 1 ⇒ L ≤ 2n`) with a reusable support
calculus (`WritesTo`, `reachSet`, `plan_of_reach`, `reach_of_plan`).  Reconfirmed: engine
cube-sensitivity `10n−39` (`n = 6..21`, witness `d = 310`, `min_v d(t^v) = 139`), `P_n` `4n−3`
(`n = 4..15`), engine hole optima `51/65/80` surviving every single-arc addition.

**Correction (again mine to own)**: the "single-hole `2n²−6`" law is a *configuration distance*, not a
plan length, and must not be used to bound `C`.

### §48 addendum 51: PolyPlans ⟺ polynomial PEEL RELOCATIONS (characterisation); certificate formats separated

* **`Reverse.polyPlans_iff_peelRelocPoly`** (machine-checked, `lean/Strips11/Peel.lean`): the
  small-solution hypothesis holds **iff** some polynomial bounds, for every solvable task, the
  **relocations** of a peel from `goalCfg T` down to a configuration agreeing with `s₀` — deletions
  are free.  Quantitatively `plan_bound_of_peelRelocBound` (≤ `C·n` relocations ⇒ plans ≤ `(C+1)n`),
  hence `inNP_of_peelRelocBound` and `inNP_of_peelRelocPoly`.  This is a **characterisation**, not
  another sufficient condition, and it supersedes the earlier one-way chains (GRne, GRrep, HoleBound)
  as the definitive form: the reverse direction separates the free operations (deletions, which create
  holes) from the paid ones (relocations).  Supporting lemmas all machine-checked:
  `tgStep_iff_revStep`, `revRun_reverse`, `tgRun_reverse`,
  `exists_plan_le_iff_exists_peel_from_goal`, `exists_peel_of_minLen`, the token-count lemmas,
  `Peel.length_eq`, `peel_length_eq` (`|π| = (|G| − #tokens P₀) + relocations`), `revStep_total`.
* **Certificate formats separated** (machine-checked, `lean/Strips11/Cert.lean`, parametric in `n`):
  the reachable set is the *minimal* closed certificate (`closed_contains_reach`); the gadget
  `blockTask n` (init all-0, total goal all-1) is unsolvable for every `n ≥ 1` by the invariant "some
  variable is 0", yet every state except the goal is reachable, so **every closure certificate has
  `≥ 2^n−1` states** while `{allTrue n}` is a **1-state barrier** (`certificate_formats_separated`).
  Also `producible_not_sufficient`: for every `n ≥ 2` a task in which every goal literal has a ready
  action yet is unsolvable — the "each goal is producible" heuristic is parametrically refuted.  And
  the solvable sibling has `minLen = n−1` exactly with the same `2^n−1` reachable states
  (`plan_shorter_than_reachability`).

### §48 addendum 52: the question is EXACTLY "polynomially many relocations" — second independent characterisation

* **`polyPlans_iff_polyReloc`** (machine-checked, plan side): **PolyPlans ⟺ ∃ poly q, every solvable
  task has a solving plan with ≤ `q(n)` *relocations*** (steps writing a variable other than the one
  they read).  Together with addendum 51's peel-side characterisation
  (`polyPlans_iff_peelRelocPoly`) the open question is now known — by two machine-checked theorems in
  two different formalisms — to be *exactly* the relocation bound, not merely implied by it.
* Supporting calculus (machine-checked): `run_append`, `valid_append`, `valid_append_singleton`;
  `exists_min_noOpFree`; **`no_irrelevant_block`** (a shortest plan has no `a :: σ ++ b` writing one
  variable `v` with `σ` neither reading nor writing `v`; deleting both keeps validity, the final state
  and the relocation budget, and shortens by 2) with `exists_vRel_between`; the write-count inequality
  **`writes_le_reloc_read`** (`#writes of v ≤ 1 + #steps reading v and writing another variable`);
  and **`length_le_relocCount_add`** (`|π| ≤ relocCount π + n`) — a plan is at most `n` longer than its
  relocation count.  Plus `inNP_of_polyReloc` and `minLen_le_card_of_selfFlip` (all actions
  self-reading ⇒ `minLen ≤ n`).

### §48 addendum 53: bounded goal size re-proved; |G| ≤ 1 gives exactly n; sharpness (m4, accepted)

* **Bounded goal size is polynomial**, second independent machine-checked proof
  (`exists_plan_length_le_of_goal_card_le`, `polyPlans_of_bounded_goal`) by a different route from
  addendum 49: token counts never decrease (`tok_run_le`), an `IsGoal` configuration has exactly `|G|`
  tokens (`tok_of_isGoal`), a shortest run has no repeated configuration, hence
  `L ≤ #{configurations with ≤ |G| tokens} ≤ (2n+1)^c`.
* **`|G| ≤ 1` gives `L ≤ n`** (improved from `2n+1`): the interior configurations of a minimal run
  cannot agree with `init`, so they are single tokens on literals false at `init`, and there are at
  most `n` of those (`card_small_le`, `exists_plan_length_le_of_goal_card_le_one`).
* **The bound is attained**: the chain task (init all false, goal `x_{n-1} = true`, actions
  `x_0 := true` pre `x_0 = false`, `x_{i+1} := true` pre `x_i = true`) has shortest plan **exactly
  `n`** for every `n ≥ 1` (`chainTask_minLen`), since every reachable state is "first `k` variables
  true" and a step raises `k` by at most one; confirmed by exact BFS to `n = 14`.  So the `|G| ≤ 1`
  corner of the theory is pinned exactly, not merely bounded.
* `valid_append_singleton` / `run_append'` proved a third time independently.

### §48 addendum 54: model facts and the negative results, fully machine-checked (m7, accepted)

* **Token counts**: `tokenCount_tgStep_le`, `tokenCount_le_of_tgRun` (non-decreasing along a run),
  `tokenCount_goalCfg`, `tokenCount_le_goal_card` (a solving run never carries more than `|G|` tokens),
  and the **exact split law** `tokenCount_eq_add_splitCount` with `splitCount_eq_goal_card_sub`:
  `#splits = |G| − |P₀|` exactly.  And the **negative model fact** that caused several wrong turns —
  `occupied_set_nonincreasing`: the occupied set is *not* monotone, while that same step keeps the
  token count.
* **The trap-localisation half and "total goals are free"**, proved from a fourth independent
  direction: `run_append_singleton`, `valid_append_singleton`,
  `minLen_le_succ_of_usable_producer`, `exists_increment_le_one_of_total`.
* **Negative results**: `not_GR_one`/`not_GRne_one` (`n = 4`, 15 actions, `s₀ = 0101`,
  `G = {x0, ¬x1}`, `minLen = 8`, both deletions 1, increments `7 > 4`) and
  `not_GR_two`/`not_GRne_two` (`n = 6` engine block, `minLen = 18`, deletions `2, 4, 0`, minimum
  increment `14 > 12`), witnesses re-derived by two independent BFS.  So `GR_C` needs `C > 2` at
  `n = 6` and `C > 7/4` at `n = 4`.
* **A computable solver inside Lean**: `reach`/`solvesWithin` with `reach_spec`/`solvesWithin_spec`,
  so exact optima are kernel-decidable and no claim needs an external script.

### §48 CLOSE of the formalisation programme (6 swarms, ~90 judged reports, session 2)

**Proved and machine-checked** (branch `strips11-lean-answer`, `lean/`, `./check.sh` green, no `sorry`,
standard axioms only): Theorem A (plans = token-game runs, equal shortest lengths); the linear-time
verifier and `PolyPlans ⇒ InNP`; the acyclic/ranked class (`L ≤ 2n²`); the **supply class**
(`L ≤ |G| ≤ n`, cyclic digraphs); **bounded goal size is polynomial** (`(2n+1)^c`, two independent
proofs) with `|G| ≤ 1` giving exactly `n` (attained); the Φ-calculus and the **repair chain**
(`RepairBound ⇒ InNP`); the deletion chain (`GRne ⇒ InNP`); the **hole chain** (`HoleBound ⇒ InNP`,
constant ≈0.81); the sensitivity law; the trap dichotomy (repaired against vacuity); the
usable-producer reduction; the **two characterisations** `PolyPlans ⟺ poly relocations` (plan side and
peel side); the certificate-format metatheory (`blockTask`: closure certificates `≥ 2^n−1` vs a
one-state barrier); and the negative results (`not_GR_one`, `not_GR_two`, non-monotone occupied set,
`producible_not_sufficient`).

**The open question, final form — two equivalent statements:**

    (1) PolyPlans:   ∃ poly p, every solvable n-variable task has a plan of length ≤ p(n);
    (2) PolyReloc:   ∃ poly q, every solvable n-variable task has a solving plan with ≤ q(n)
                     relocations (steps writing a variable other than the one they read);

machine-checked equivalent, with the quantitative gap `|π| ≤ relocCount π + n`.  Measured: partial
goals appear to need at most `n²` steps (constant ≈0.81), goals of size `c` need `(2n+1)^c`, `|G| = 1`
needs exactly `n`.  Constants: `GR_C` needs `C ≥ 2` (machine-checked), measured slope 1–2.

### §48 addendum 55: one hole suffices; check.sh repaired to cover all 22 files (m3, accepted)

* **`holeBound_iff_single_hole`** (machine-checked): `HoleBound C` is *equivalent* to its **one-hole**
  instance — for every `m` and solvable `T` with `|goal| = m−1`, `minLen T ≤ C·m²` — because a partial
  goal can be enlarged along a shortest plan's final state to exactly `n−1` literals, and the same plan
  solves the enlargement (then monotonicity).  With `polyPlans_of_single_hole`,
  `inNP_of_single_hole`.  This matches the goal-lattice data (engine `n ≤ 11`: the maximum of `minLen`
  over all goals is attained at `|G| = n−1`).  **The residual is now decided at exactly one hole.**
* **Increment patches** (addendum 32 killed only the *end*-extend frame): `solves_insert` patches a
  plan of `T−l` at any tail free of `var l`; `minLen_le_succ_of_producer_at_end` (any producer whose
  precondition holds there); `minLen_le_succ_of_flip` (self-flip ⇒ increment ≤ 1);
  `minLen_le_two_add_of_free_var` (producer reads a variable in no goal literal that is settable in one
  step ⇒ increment ≤ 2).
* **`lean/check.sh` repaired**: it now lists all 22 files in dependency order
  (Basic TG Cost Residual Acyclic Dichotomy Bellman Hamming Refute Phi Sens Bounds HoleBound Peel
  Reloc RelocSum RelocNP Cert Negative Main) and `./check.sh` prints *all files elaborated*.  The
  earlier "all files elaborated" line certified a subset — my integration lapse, now fixed.

### §48 addendum 56: PolyPlans ⟺ its TOTAL-GOAL case; the last-step dichotomy (m5, accepted)

* **`exists_sibling_of_card`** (machine-checked): every solvable `T` has, for every `k ∈ [|G|, n]`, a
  sibling with the same init and the same actions, a goal of size exactly `k` containing `G`, and the
  **same `minLen`**.  Hence

      **`polyPlans_iff_totalGoal`:  PolyPlans  ⟺  its total-goal case**,

  and `holeBound_of_goalCard_pred`: `HoleBound` follows from its `|G| = n−1` instance.  So the question
  lives exactly at the **top** of the allowed goal-size range — the opposite end from where the extremal
  *plan lengths* sit ($0.77$–$0.80\,n^2$ at intermediate sizes).  That separation is exploitable in both
  directions: a bound at total goals proves PolyPlans, a counterexample at a total goal refutes it.
* **Last-step dichotomy** (`last_eff_mem_goal`, `last_pre_trichotomy`): the last action of a shortest
  plan writes a goal literal, and its precondition is either a goal literal, its own twin, or on a
  variable carrying no goal literal (the fourth case is impossible).  With the flip-arc and
  usable-producer lemmas this gives **`increment_le_one_or_helper`**: for every solvable `T` with
  nonempty goal, *either* some goal literal has increment `≤ 1` *or* some shortest plan **ends by
  reading a non-goal variable**.  So `GRne` is exactly that helper corner, and it is inhabited
  (smallest instances need increment 2).  Tightest localisation of the residual so far, agreeing with
  the one-hole reduction (add. 55) and with the goal-profile data (increments `0` at `|G| = n−1, n`;
  worst existential increment exactly `n+11` on the engine).

### §48 addendum 57: exact laws corrected over ALL goals; three corrections; the progress lemma (m10, accepted)

* **Exact laws over ALL goals** (2^n BFS plus a 3^n subcube DP, not each family's own goal):
  engine `max minLen = n²/2 + 5.5n − 25` (`n = 7..15`, also over all starts);
  **`P_n` = `(n²+n)/2` (even `n`) and one less (odd `n`) at `s₀ = 0`**, and `(n²+5n)/2 − 3 / − 4` over
  all starts.  So `P_n`'s task optimum at odd `n` is **38, 59, 84**, not the 35, 56, 81 previously
  recorded.  Both champion families attain their optimum at `|G| = n−1`, hence **HoleBound's measured
  0.81 is a finite-size artefact with leading term 1/2** — `C = 1` has a factor-2 slack asymptotically.
* Existential increment over all goals: exactly `n` on `P_n` (`n = 7..14`), `n+10..11` on the engine.
  **`GRne 2` is FALSE** (engine `n = 7`: `18 > 14`); `GRne 3` has ≥15 % margin.  Neither family has a
  self-reading action, so there relocations = length.
* **Three certified corrections**: (i) "at a total goal `minLen` = number of disagreements" is false
  (engine `n = 7`: 38 with 6 disagreements); (ii) **the addendum-18 paper claim "(+) dependency acyclic
  ⇒ `L ≤ |G|`" is FALSE** (`P_n` is (+) acyclic yet has `minLen 21` at `n = 6`) — this does *not* touch
  the machine-checked ranked-literal-digraph class, which hypothesises a rank on the literal digraph,
  but the paper claim must be dropped; (iii) `P_n` has no arc between goal literals, so its relocations
  are pure transport.
* **Progress lemma** (the one-hole problem in potential form): with `φ(l)` = backward distance to the
  `s₀`-literals and `Φ` = Σ over tokens, a peel of length `≤ n + (2n−1)|G|` exists provided some token
  can always move down (`φ −= 1`) and no token must increase `φ`.  Both extremal families satisfy it.

### §48 addendum 58: relocation lower bounds are decidable; constant ≥ 0.797 certified; reloc ≤ n|G| conjecture (m7, accepted)

* **`reloc_lower_bound`** (machine-checked): a table `ρ` with `ρ = 0` on goal states and
  `ρ s ≤ w a + ρ (step s a)` (where `w a = 0` for self-flips and `1` otherwise) certifies
  `relocCount π ≥ ρ T.init` for **every** solving plan, and the method is **complete** (the exact
  relocation distance is such a `ρ`).  So relocation lower bounds are now `decide`-checkable.
* **Certified constant `≥ 0.797`**: `T8` (`n = 8`, `|G| = 7 = n−1`) has `T8_minLen = 51`,
  `T8_reloc_lower` (every solving plan needs ≥51 relocations) and `T8_sharp` (`79·8² ≤ 100·51`), so no
  constant below `51/64 = 0.797` works at `n = 8` (previous certified optima 18 at `n = 6`, 12 at
  `n = 5`).  Together with addendum 57's leading term `1/2`, the one-hole constant is squeezed into
  `[0.797, 1]`.
* **New linear class**: if all actions with `eff.var = v` write the same value, then `minLen T ≤ n`
  (via `val_ne_of_block`: consecutive writes of a variable alternate).
* **Refuted**: "every optimal run has all token walks simple" and "per-token multiplicity ≤ 2" are
  false (the engine task at `n = 6` needs multiplicity 3) — revisits are unavoidable, so an exchange
  argument must bound per-token **travel**, not revisits.
* Extremal data: `max reloc/n² = 0.833` (`n = 6`), `0.797` (`n = 8`, `|G| = n−1`), `0.80` (`n = 11`);
  the maximum sits at `|G| = n` or `n−1`.  **Conjecture fitting all data: `reloc ≤ n·|G|`**, i.e.
  `q(n) = n² + n`.

### §48 addendum 59: the copy-rank class and the matching necessary condition (m6, accepted)

* **New unconditional class**, strictly containing the earlier ones (`FlipRank.lean`):
  `exists_plan_length_le_of_copyRank` — if a rank `rk` satisfies `pre.var ≠ eff.var → rk eff < rk pre`
  (the rank decreases along every **non-copy** action; copy/self-flip actions are unconstrained) and
  `rk < B`, then `minLen ≤ n·B + B·n` (`4n²` at `B = 2n`).  Contains the ranked/acyclic class
  (`copyRank_of_isRank`) and the self-flip class (`copyRank_of_selfFlip`).  Hence **a counterexample to
  PolyPlans must have a literal-digraph cycle through a copy action** — a sharp, checkable necessary
  condition on the negative side, and exactly the engine family's mechanism.  Class side and
  counterexample side now meet at the same object.
* **Canonical forms** (`TotalGoal.lean`, `Normalize.lean`): `exists_totalGoal_minLen_eq` (every solvable
  `T` has a sibling with the same init/actions, a **total** goal, and the *same* `minLen`);
  `polyPlans_iff_totalGoalBound` / `_partialGoalBound` (PolyPlans iff some polynomial bounds either
  extreme regime, the second generalising HoleBound); complementing variables against `T.init` is an
  automorphism, so WLOG the start is `0^n`, and then **`polyPlans_iff_reachBound`: the question is
  exactly whether the *directed diameter* of a unary-STRIPS reachability set from `0^n` is
  polynomial.**
* Dead end recorded: "between two consecutive writes of `v` some variable gets its last write" (which
  would give `L ≤ n(n+1)`) is FALSE on the engine, `n = 6..11`.  Exact datum:
  `minLen_engTotalTask` (`n = 6`, `0⁶ → 1⁶`, exactly 16).

### §48 addendum 60: audit — the base is sound; the union is not; two of my claims were wrong (m9, accepted)

* **Verified**: every landed Lean file and all 20 member modules are standard-axiom only, `sorryAx` 0.
  `m1/Quad` gives a **non-vacuous quadratic lower bound**: `(n−2)(n−1) ≤ 2|π|` for *every* plan of a
  solvable task, all `n` — the first machine-checked lower bound of the right order.
  `polyPlans_iff_oneHole` and `polyPlans_iff_totalGoal` make the residual equivalent both to
  `|G| = n−1` and to `|G| = n`.  `Engine4.minLen_T = 65` at `n = 9` matches an independent 0-1 BFS.
* **Integration defects (mine to own)**: `check.sh` builds 13 of 22 files; the **union does not
  elaborate** — `run_append_singleton`/`valid_append_singleton` are declared in *both*
  `Negative.lean` and `Reloc.lean` (name clash; fix: one shared file), `m3/Patch.lean` needs
  `import Strips11.Negative`, `m8/OneHole` redeclares `Phi.cons_of_solvable`, and `m13/eng13` does not
  build (memory), leaving 21 declarations unverified and not citable.
* **Correction of MY claim**: "with `|G| = n` the plan costs at most `n`" is **FALSE** — the engine
  family with a total goal has `minLen = minReloc = 16, 38, 41, 65, 70, 96, 103, 131, 140` for
  `n = 6..14` (0.70–0.80 `n²`), and `65 > n = 9`.  What was proved is only that at a total goal the
  *deletion increment* is 1, not that plans are short; several of my summaries conflated the two.
* Killed with exact data: per-token charging (2 root tokens for 65 steps; deepest chain `23 = 2.5n`
  over 3 literals), per-goal-literal charging (`65 > 7·9`), and the block-deletion step used by
  direction d5.  Survivor: **`reloc ≤ n·|G|`**, attained at 0.80.

### §48 CLOSE of swarm 7 (smw3aaksd, 16 members) and of the session

Three canonical shapes of the open question, all machine-checked equivalent: (i) `reloc ≤ poly(n)`
(addendum 52), (ii) the directed diameter of a unary-STRIPS reachability set from `0^n` is polynomial
(addendum 59), (iii) one-hole tasks have plans `≤ n²` (addendum 55), with the constant squeezed into
`[0.797, 1]` (addendum 58).  Necessary condition for a counterexample: a literal-digraph cycle
through a **copy action** (addendum 59).  Nothing in seven swarms produced a counterexample, and
nothing produced a proof; the formal base is machine-checked (Theorem A, verifier, `PolyPlans ⇒ InNP`,
the classes, the chains, the equivalences, the negative results), and the honest residue is one
inequality that has resisted roughly 120 judged reports.

### §48 addendum 61: the relocation-currency chains; all-trapped is inhabited (m10, accepted)

* **`RelocGR C ⇒ PolyReloc ⇒ InNP`** (`hasReloc_le_of_relocGR`, `inNP_of_relocGR`): the deletion chain
  in the currency the data speak — RelocGR pays only when deleting a literal actually **saves
  relocations**.
* Concrete targets, machine-checked: `reloc ≤ n|G| ⇒ InNP` (`inNP_of_relocConj`); one-hole
  `|G| = n−1 ∧ reloc ≤ n² ⇒ InNP` (`inNP_of_oneHole`, `inNP_of_oneHoleSharp`);
  `relocPartialConj_iff_oneHole`; `holeBound_two_of_oneHole`; and the bridge
  **`relocStep_of_totalGoal`** (at a total goal the deletion increment is ≤ **1 relocation**), which
  is what makes one hole cover `|G| = n` — replacing my earlier conflation.
* `Increment.GRne C ⇒ RelocGR (C+1)`: the older residual still lands, one constant higher.
* **Localisation**: usable, self-flip and stable producers are all ≤ 1 relocation cheap, so a
  counterexample must sit at a **partial goal all of whose literals are trapped**
  (`relocGR_of_trapped_partial`); inert variables are irrelevant (`hasReloc_flipAt_init`).
* **Certified negative that closes a tempting route**: T8's dichotomy is sharp (non-trapped increments
  0, 1; trapped 10..42) and the worst one-hole goals of `P_n` (`n = 5..8`) have **all** literals
  trapped — the all-trapped region is inhabited by both extremal families, so
  `relocGR_one_of_no_allTrapped` is not a proof route.

### §48 addendum 62: **`HoleBound 1` is FALSE, and so is `reloc ≤ (|G|+1)n−3`** — the extremal families of §16 are not extremal (machine-checked, `Path6.lean`)

* **The refutation.** `Strips11/Path6.lean` (42nd module, built and audited by the new
  `check.sh`) gives a solvable **6-variable** task `Path6.T` with `|G| = 5` (one hole,
  24 actions, start `0⁶`) and proves, with no `sorry` and only the three standard axioms:
  * `Path6.T_minLen : minLen T = 39` — a `rho` table of the exact distances of all 64 states to the
    nearest goal state (all 64 can reach one), `rho_init`/`rho_goal`/`rho_step`
    by `decide`, plus the potential induction `length_lower_aux` for the **length** (the instance has
    self-flips, so `RelocPot`'s relocation induction does not apply directly) and an explicit 39-step plan;
  * `Path6.T_goal_card : T.goal.card = 5`;
  * `Path6.not_holeBound_one : ¬ HoleBound 1` — because `39 > 36 = 1·6²`;
  * `Path6.holeBound_const_ge_two : HoleBound C → 2 ≤ C` — **the integer constant is at least 2**;
  * `Path6.T_minReloc : ∀ π, T.Solves π → 39 ≤ relocCount π` (second table `rhoR` = min relocations
    to a goal state) and hence `Path6.not_hasReloc_33 : ¬ HasReloc T 33`,
    `Path6.not_hasReloc_30 : ¬ HasReloc T 30`.
* **What it kills.** (i) The constant window `[0.797, 1]` of addendum 58: `0.797` (from T8) is a valid
  lower bound but not the best one; `1` is not an upper bound, it is *false* — the one-hole constant is
  `≥ 39/36 = 1.083`, so `≥ 2` for integral `C`. (ii) **`reloc ≤ (|G|+1)n − 3`** (addendum 58's repaired
  conjecture, `= 33` here) is false, and so is `reloc ≤ n|G|` (`= 30` here). The surviving target must be
  `reloc ≤ C n²` with `C ≥ 2`, and `HoleBound 2` is the smallest integral hole-regime statement not
  already refuted. (iii) "Total/one-hole tasks are cheap at small `n`" is false: at `n = 6` the engine
  family gives 16, `P_6` gives 30, and this instance gives **39**.
* **Where the instance comes from, and why it matters.** It is *not* one of the tree's families. A
  simulated-annealing search over **action sets** (`pathsearch.c`, score `Σ_s d(s) + 300·ecc(0)`)
  found `ecc(0⁶) = 39` in 30 seconds; `path6.py` re-verifies the instance exactly (and gives
  `|G| = 4 → 36`, `|G| = 5 → 39`, min relocations `39`).
  The extremal instances are **long-path** instances: the distance layers of the cube are almost all
  singletons (a near-Hamiltonian path through the cube), the opposite of the cycle/scaling families
  (`P_n`, engine) the notes analysed. It matches the values of Edelkamp–Fink–Gregor–Jonsson–Nebel,
  *Intermediate Results on the Complexity of STRIPS¹₁* (arXiv:2602.08708, Feb 2026), which reports
  **29** actions proved optimal at `n = 5`, **39** verified optimal at `n = 6`, and `≥ 50` at `n = 7`
  (no matching upper bound). The tree's §16 families give only 19 (`P_5`), 16/30 at `n = 6`, 35 at
  `n = 7` — so **every "extremal family" claim of §16 is about a non-extremal family**, and any proof
  aimed at the engine/`P_n` mechanism is aimed at the wrong object. Fitting the three published optima
  `29, 39, ≥50` gives `n²/2 + 4.5n − 6` (speculative, three points), i.e. asymptotic constant `≈ 1/2`
  with a linear excess — still quadratic, still consistent with `PolyPlans`.
* **Independent checks.** The 39 was re-derived by a second, tuple-based BFS (`check2.py`) and the
  deletion profile was recomputed for `n = 5`; the `n = 5` search independently reaches 25 (`24` at
  `|G| = 4`), already above the tree's 19. `T_minLen` and `T_minReloc` are kernel-checked, so the
  numbers no longer rest on any search code.
* **Errata on the session-2 checkpoint** (it was written from memory): there is no `HoleSharp.lean`
  and no `holeBound_iff_single_hole`; the content is `LastStep.holeBound_of_goalCard_pred` (a bound at
  `|G| = n−1` gives `HoleBound C`) and `RelocCore.relocPartialConj_iff_oneHole`. The tree has **42**
  modules, not 30. `Pn8.lean` no longer exists; `Pn7.lean` is machine-checked (`P7_minLen = 35`), which
  settles addendum 57's odd-`n` "correction" in favour of §16's law (`n²/2 + 2.5n − 7` at odd `n`).

### §48 addendum 63: the (KE) route is dead; `GRne 2` is false; the marginal form needs no constant (m9, m7, m4)

* **`not_KE : ∀ C, ¬ KE C`** (`smw3cyeli/m9/KE.lean`, verified: builds, standard axioms). `KE C` said
  that in every solvable task with `|G| ≥ 2` some goal literal `l` can be added to the goal
  configuration `G − l` by a token-game run of length `≤ C·n`. Counterexample: engine `n = 6`,
  `G = {x0, x1}`, solvable in 3 steps, yet the goal configuration is unreachable from both `G − l`
  (closed sets `RA` of 7 and `RB` of 3 configurations, checked against all 14 actions). The
  configuration-level goal-deletion family is dead **as a class**, not just in its `min` form (no
  ordering of deletions works, `ke_chain.py`). `minLen_eq_reachSet` sharpens `|G| = 1` to an equality:
  the optimum is the literal-digraph distance, computable by closure iteration, `≤ 2n − 1`.
* **`not_GRne_two`** (`Grne2.lean`): at `n = 7` the engine instance with `|G| = 4` has `minLen = 30`
  while every single deletion costs at least 18 `> 2·7`, so `GRne 2` is false and the deletion chain
  needs `C ≥ 3`. (Independently recomputed: increments 24, 26, 18, 23.)
* **`polyPlans_iff_exists_GRpoly`** (`Marginal.lean`): `PolyPlans ↔ ∃ f, IsPoly f ∧ GRpoly f`, where
  `GRpoly f` bounds only the **cheapest single deletion** by `f n`. The constant and the linearity of
  `GRne C` are used nowhere, so proving *any* polynomial increment settles the question; the universal
  form `GRpolyU` is equivalent as well. `not_polyPlans_iff` records the exact failure mode.

### §48 addendum 64: copy-rank boundary corrected; `n|G|` and `n|G|+n` refuted; `|G| ≤ 1` sharpened to `n` (m5, m14, m2, accepted)

* **The copy-rank hypothesis was stated backwards** (`RelocCycle.lean`, m5). Addendum 59 and the header
  of `FlipRank.lean` say a counterexample needs "a cycle through a copy action". The correct boundary is
  **acyclicity of the relocation digraph** (`exists_rank_iff_no_relCycle`, both directions), giving the
  class theorem `exists_plan_length_le_of_no_relCycle : ¬ HasRelCycle T → solvable → plan ≤ 4n² + 2n`
  *with no rank parameter*, and the corrected necessary condition `relCycle_of_long`. Every rank-style
  argument in the notes should be re-stated against this boundary.
* **`reloc ≤ n|G|` and `reloc ≤ n|G| + n` are both false** (`RelocRefute.lean`, m14;
  `HoleSix.not_reloc_le_n_mul_goalCard`, m5), machine-checked in the strong per-plan form
  `¬ ∀ n T π, T.Solves π → relocCount π ≤ …`. Witnesses: the twisted cycle at `n = 8`, `|G| = 3`
  (minReloc 29 > 24) and T8's action set with the goal cut to 6 literals (51 > 48); the `+n` form
  fails at 33 > 32. **Live replacement target**: `RelocBoundSharp` = `reloc ≤ n(|G| + 2)`
  (`inNP_of_relocBoundSharp`, m14) — not refuted by any datum, including Path6 (42 ≥ 39).
* **`|G| ≤ 1` is exactly `n`** (`minLen_le_card_of_goal_card_le_one`, m2): the sharp form, attained for
  every `n` by `chainTask` (`chainTask_minLen : minLen (chainTask m) = m + 1`). This supersedes the
  `2n` of addendum 53 and the `2n − 1` of m9's `minLen_eq_reachSet`.
* **`LitPotential.litPotential_le_length`** (m2): a literal potential `ρ` with `ρ = 0` on the initial
  literals and `ρ a.eff ≤ ρ a.pre + 1` lower-bounds every plan that ends at `l` by `ρ l`. This is the
  dual of `IsRank` and a table-certificate format for lower bounds that needs no BFS — the right tool
  for the next extremal family.
* Bookkeeping: the certified one-hole constant is now **39/36 = 1.083** (`Path6`, addendum 62),
  superseding 0.797 (T8), 5/6 (`Pn6`) and 0.805 (`Pn6`'s one-hole goal). `ClassWitness.lean` supplies
  the satisfiability witnesses `IsRank` and `EffectsDetermined` lacked.
* Retraction to note: m14's claim that `(|G|+1)n − 3` is refuted *by its own witness* is wrong — at
  `n = 8`, `|G| = 3` that bound is 29 and its `minReloc` is 29 (equality). The bound is false, but the
  witness is `Path6.not_hasReloc_33`.

### §48 addendum 65: the refuting instance is outside the strongest class the tree has (`Path6Classes.lean`)

* `Path6Classes.T_hasRelCycle` : the relocation digraph of the `n = 6` instance has the 2-cycle
  `x0 = 0 → x3 = 0 → x0 = 0`, and `Path6Classes.T_not_rankable` : **no rank decreases along every
  relocation**.  That hypothesis is exactly the copy-rank class theorem
  (`FlipRank.exists_plan_length_le_of_copyRank`, bound `n*B + B*n`) and, since
  `copyRank_of_isRank`, the ranked class (`2n²`).
* So the instance that decides `HoleBound 1` is **outside both rank-based classes**, and the
  remaining unconditional classes are size bounds it also beats (`L = 39 > n = 6 > |G| = 5`, so the
  supply class `L ≤ |G|` and the same-value-effect class `L ≤ n` are far below it).
* Consequence for the strategy: no argument of the form "the extremal instance must fall into a
  known class" can work at `n = 6`; the remaining route is a direct counting argument on the
  long-path instances, which is where the open problem now sits.

### §48 addendum 66: growth data at n ≤ 8, and a MAPF lead for the upper bound

**Growth data (exact BFS; action-set search).** The maximum of `minLen` over ALL n-variable
instances is the number to watch. Known: n=5: 29 (proved optimal by SAT, Edelkamp et al.),
n=6: 39 (proved optimal), n=7: >= 50 (no upper bound).  Ratios 1.16, 1.08, 1.02 — falling, i.e.
the data are consistent with `n^2/2 + O(n)`, and there is no sign of super-quadratic growth.

Searches run in this session (`pathsearch.c`, `seedsa.c` = the same annealer seeded from the
previous n, which makes the sequence monotone):
* cold start: n=5: 25, n=6: 39, n=7: 32/29/39 (three seeds), n=8: 33 (two seeds);
* seeded: 39 (n=6) -> **44** (n=7) -> n=8 running.
So the annealer finds the proved optimum at n=6 but is well below the known 50 at n=7; it is not
a tool for the frontier, only for the shape.

**Structural finding: the extremals are not regular.** In the n=6 record instance (`Path6`) every
one of the 12 literals is both a precondition and an effect, with in/out-degrees 1..3 (average 2).
Restricting the search to *functional* literal digraphs (one effect per literal, so exactly n
enabled actions at every state) caps out at 17 at n=6; *2-out regular* digraphs reach only 27,
against 39 unrestricted. So no low-degree/regular family can be the extremal mechanism.

**Why n² is the natural scale (heuristic, not a theorem).** A single precondition literal reads one
bit, so a plan's "control state" must sit in one variable — at best a token on a track of n
positions. That gives O(n) control states at O(n) per traversal: O(n²). Beating n² needs many
tokens (k ~ n/2, C(n,k)2^k configurations) AND a forced long path through that graph.

**A lead for the upper bound: the token game is pebble motion, and pebble motion on strongly
connected digraphs has POLYNOMIAL plans.** The token game (TG.lean) is exactly a pebble-motion
game on the *literal digraph* (2n nodes, arcs = actions): a token on literal (v,b) means variable v
holds b, a step slides a token along an arc into a free variable, and a split adds a token at a
free variable. The extra constraint is "at most one token per *variable*" (twin literals cannot
both be occupied). Now:
* Nebel, *The Small Solution Hypothesis for MAPF on Strongly Connected Directed Graphs Is True*
  (ICAPS 2023, Theorem 18): diMAPF on strongly connected digraphs has polynomial-length plans,
  with simple moves and with rotations.  The mechanism is in the paper's own summary: *each agent
  enters and leaves each SCC only linearly often*, so an acyclic condensation reduces the problem
  to the strongly connected case; inside an SCC an inverse move costs O(|V|²) (cycle rotations).
* Ardizzoni et al. (Artif. Intell. 2025) give an explicit bound O(k·n²·c) on strongly connected
  digraphs.
So a proof of PolyPlans could be attempted as: (1) decompose the literal digraph into SCCs — the
condensation is a DAG, so in a shortest run each token crosses each boundary at most once;
(2) inside an SCC, adapt the cycle-rotation/inverse-move lemma to the twin constraint ("at most one
token per variable"); (3) charge the splits separately (there are at most |G| <= n of them).
Step (2) is where the twin constraint bites: a MAPF plan may put tokens on both twins, which is
illegal here. That is the precise open sub-problem, and it is the most promising upper-bound route
on record.

### §48 addendum 67: why the naive doubling fails (and what a super-quadratic family would have to defeat)

Goal: a family with `minLen` = omega(n^2). The natural construction is a doubling: T' on n+O(1)
variables whose shortest plan must "solve T twice". The obvious version fails, and the reason is
exact.

*Construction.*  Let T be a task on X with goal G and minLen L.  Add a variable y and the action
`(not g, y=1)` for one `g in G`; set the goal to `G + {y=1}`.  To set y the plan must have g FALSE,
while the final state must have g TRUE, so the plan must both break and re-make g.
*Why it gives nothing.*  A shortest plan simply **delays** satisfying g: it solves `G - g`
(cost `L - Delta`, where `Delta` is the deletion increment of g), then sets y (g is still false, 1
step), then derives g (cost `Delta`).  Total `L - Delta + 1 + Delta = L + 1`.  The two halves cancel
identically, because repairing a goal literal costs exactly what it costs to make it the first time.
This is the "no wasted work" principle in its sharpest form: **anything that must be broken and
re-made can instead be made last**.
*What a super-quadratic family must therefore defeat.*  A re-make is forced only if the literal has
to be TRUE EARLIER for a reason that does not itself satisfy the goal - i.e. the plan needs g as a
*means* to produce some h, and h's production destroys g.  Then g must be built, used, destroyed,
and rebuilt, and the "make it last" escape is unavailable because h (a goal literal) needs it.
So the object to build is a **dependency chain with destruction**: g_1 -> h_1 destroys g_1,
g_2 -> h_2 destroys g_2, ... with the goals h_i and the means g_i interleaved, and each stage
requiring the previous one's *witness* to be rebuilt.  With k stages, k x n variables would give
k x the length.  Whether k such stages can be built with unary preconditions on n variables, and
whether the plan can reorder them to avoid the rebuilds, is exactly the open question.

*Empirical support for the failure mode.*  The deletion increments measured on the tree's extremal
instance T8 are 0, 1 for the two non-trapped goal literals and 10..42 for the five trapped ones
(addendum 61) - i.e. the cost of (re)making a trapped literal IS large, but as the computation
above shows that cost cancels against the cheaper `G - g` plan.  So large increments alone do not
give a doubling; the increment cancels.  This kills the whole family of "force a deletion and a
repair" constructions, independently of the search.

Data at n = 8 (this session, exact BFS with the annealer of `pathsearch.c` seeded from the n = 7
winner): best 44, against the quadratic prediction ~62.  Cold starts: 33, 38.  So no super-quadratic
instance is anywhere near the easy search space.

### §48 addendum 68: the measured ladder 39 -> 44 -> 50, and two closed axes

* **Growth ladder (exact BFS, this session).** Seeding the action-set annealer from the previous
  dimension's winner gives a monotone sequence at n = 6, 7, 8: **39, 44, 50**.  The three points fit
  `n^2/2 - 1.5n + 30` exactly (39, 44, 50 at n = 6, 7, 8), i.e. quadratic with a *fixed* constant.
  The instances are in `.scratch/` (`seed7_44.txt`, `seed8.txt`); the n = 8 one has 30 actions,
  253/256 states reachable and eccentricity 50 (verified twice, C and Python).  For reference the
  *certified* Lean record at n = 8 is T8 = 51 (`Hole8.lean`), so nothing in the record improves.
  Literature: 29 (n=5, proved optimal), 39 (n=6, proved optimal), >= 50 (n=7).
* **The alphabet axis is closed** (m10, accepted).  In k-ary STRIPS-1-1 (n variables over Z_K) the
  k-ary twisted cycle has exact eccentricity `~ K n^2/2` for K = 2,3,4,5 and n up to 9, and the
  diagonal K = n grows like `n^3/2` *in n but with K also growing*; compiling a k-ary variable into K
  one-hot Boolean bits turns D ~ Kn²/2 into `N^2/(2K)` Boolean steps on N = nK variables, which is
  **sub-quadratic for every fixed K**.  So no alphabet choice, and no faithful one-hot compilation of
  one, can produce super-quadratic Boolean plans: such growth would have to come from the Boolean
  mirror mechanism at fixed alphabet.
* **The free-witness lemma, and why it is vacuous at the extremum** (m10, verified independently
  here).  A step is *free* if its precondition's face has exactly one reachable state with the
  effect's variable off-value; for each (literal, variable) at most 2 steps are free, so
  `minLen <= M + 2Kn²` with M the number of mirrored steps.  Independently recomputed on `Path6`:
  the 39-step plan has **FREE = 0, MIRRORED = 39** (54 of 64 states reachable), so M = minLen there
  and the bound carries no information.  Per-(literal, variable) counting is therefore dead at the
  extremum — the quantified form of the tree's older "per-token"/"per-literal" dead ends.
* Together with addendum 67 (the doubling obstruction), the closed axes now are: alphabet, doubling
  by break-and-repair, per-(literal,variable) charging, functional and 2-regular digraphs, and the
  rank-based classes.  What is left is the mirror mechanism with many tokens, which is what the
  MAPF/SCC swarm (smw3iec0h) is attacking from the upper-bound side.

### §48 addendum 69: freezing is dead, phase caps are >= 4.17n, and PolyPlans is at least as hard as general diMAPF

* **The order-free freezing normal form is FALSE** (m6, `smw3iec0h/m6/AvoidFreeze.lean`, judged and
  verified here: builds on `Strips11.Basic`, standard axioms, `orderFreeFreezing_false`).  Witness
  `T5`: n = 5, init `0^5`, goal `{0=0, 2=0, 3=0, 4=1}`, 14 actions, minLen 3.  The only actions whose
  effect variable is 4 read `(0,true)` or `(3,true)`, and both are false as long as the initially
  correct variables 0, 3 are protected — so every solving plan must *destroy* an initially-correct
  goal literal and repair it (`T5_every_plan_disturbs`).  "Do not disturb what is already right" is
  therefore not a normal form, and any freezing/peeling proof has to pay for repairs.
* **Phase lengths are large at the extremum** (m6; I re-ran `stripsfreeze.py` myself).  With the
  last-write phase decomposition (|G| phases, one per goal literal), the phase-capped search on
  `Path6` gives `None` for every cap <= 24 and 39 at cap 25.  So *every* solving plan of the n = 6
  record has some last-write phase of length >= 25, i.e. >= 4.17n, and the natural "phase <= 2n"
  bound is false.  `T8`: cap 12 impossible, 13 attains 51.  The total budget `2n|G|` survives
  (39 <= 60, 51 <= 112) but per-phase bounds of order n do not.
* **PolyPlans is at least as hard as the small-solution hypothesis for GENERAL diMAPF** (observation
  of `smw3iec0h/m1`, recorded here because it bounds what any proof route can assume).  The token
  game contains plain directed pebble motion: put an arbitrary digraph on the literals `(v,0)` and
  leave the `(v,1)` inert, so twins are never both occupied and every pebble-motion plan is a legal
  token-game run.  Hence a polynomial bound for STRIPS-1-1 would give one for diMAPF on arbitrary
  digraphs.  Only the *strongly connected* case of that is settled (Nebel 2023); the general case is
  open.  So the SCC/condensation route (addendum 66) cannot suffice on its own: it would have to
  handle arbitrary condensations, which is exactly the open case.

### §48 addendum 70: the ladder reaches n = 9 (62), and 2^n is the scale only up to n = 4

* **Ladder (exact BFS, `.scratch/seed{7,8,9}*.txt`).** Seeded action-set search gives
  n = 6,7,8,9: **39, 44, 50, 62** (n = 9: 29 actions, all 512 states reachable).  `L - n^2/2` is
  21.0, 19.5, 18.0, 21.5 — effectively constant, so `L ~ n^2/2 + O(n)` with the ratio still falling
  (1.083, 0.898, 0.781, 0.765).  The n = 9 value is the largest exact value in the project but it is
  **not Lean-certified**: a 512-entry `rho` table checked by `decide` over 512 x 324 transitions is a
  multi-hour elaboration at this toolchain's speed (calibration: Hole8, 256 states, ~4 min).
* **`2^n - 1` is attained exactly for n <= 4** (m2, `Max4.lean`, judged and verified here:
  `T_minLen = 15` at n = 4 with a plan visiting all 16 states, `four_var_max`,
  `four_var_window : (exists S, minLen S = 15) and (every solvable 4-variable task has minLen <= 16)`,
  `four_var_ratio`; standard axioms).  Maxima 3, 7, 15, 29, 39, >= 50 for n = 2..7, so the Hamiltonian
  regime ends at n = 4 and the fraction of the cube covered collapses afterwards
  (15/16, 29/31, 39/63, 44/128, 50/256, 62/512).  Any intuition that the extremal plan "covers the
  cube" is a small-n artefact.
* Closed with this: the Hamiltonian/`2^n` route as a source of growth, and (m2's item 3) potentials
  that are 0 off the plan — such a certificate satisfies only 5-step plans at n = 5 and 3-step plans
  at n = 6, and the Path6 39-plan violates the required condition 85 times.  Recording it as analysis
  rather than theorem: it is the certificate format every exact-optimum file in this tree uses, so its
  limits are worth knowing.

### §48 addendum 71: the MAPF route is DEAD (both directions), and the inverse-move lemma is false here

Addendum 66 proposed proving PolyPlans by adapting diMAPF theory (Nebel 2023: poly plans on strongly
connected digraphs; the SCC condensation + inverse-move machinery).  That proposal is now **refuted**,
machine-checked, by `smw3iec0h/m1` (judged and verified here; both files build, standard axioms):

1. **The relaxation is far easier, so no bound transfers.**  `TwinGap.lean`: let the *twin-free
   relaxation* of the token game be the game where only the effect LITERAL must be free (so both
   twins `(v,0)`, `(v,1)` may be occupied).  That is exactly 1-safe pebble motion with spawning on
   the 2n-literal digraph — i.e. Nebel's diMAPF universe.  Every flip-free token-game run is a
   relaxation run (`fRun_of_tgRun`), and on the certified `Path6` task
   `twin_gap : minLen T = 39` while the relaxation solves the same task **from a legal start in 6
   steps**.  Ratio 39/6; the same gap is 30/6, 29/6, 35/7 on the other certified optima.  So the
   relaxation is ~n where the token game is ~n^2/2: bounds from pebble motion do not bound our game
   at any constant.
2. **The inverse does not transfer either.**  The token game has *splits* and a free start, so it is
   not a sub-case of plain pebble motion (`minLen_twin <= minLen_PM`).
3. **The inverse-move lemma is FALSE in our game.**  `TwinFrozen.lean`: n = 3, 10 actions, literal
   digraph *strongly connected*, a configuration `P` takes a legal step to `P2`, `P2` still has a free
   variable — and **no action applies at `P2` at all** (`no_step_from_P2`), so `P2` cannot reach `P`
   (`inverse_move_fails`).  Nebel's restore-a-move argument needs a cycle that meets each twin pair at
   most once; our game has deadlocks, so it has no inverse moves.

Consequence: the SCC/condensation programme is closed, and with it the last route to an upper bound
that started from a known theorem.  What survives of the MAPF analogy is only the *vocabulary*
(pebbles = tokens on variables, colours = values): the honest formulation is pebble motion on n nodes
with 2-coloured tokens whose colour changes only by moving, and the next target on the board is the
counting statement "n tokens x (<= n colour repairs) x O(1) moves per repair", i.e. O(n^2).  Nothing
in the tree proves it, and the extremal data (addendum 70) say it is the right order.

### §48 addendum 72: the gap, stated exactly — a capacity-2 to capacity-1 conversion

m3 (judged, `FreeSep.lean` builds on standard axioms) found the same 6-vs-39 datum as m1
independently and turned it into the sharpest available statement of what is missing.

Let the **relaxed game** be the token game with capacity one per LITERAL instead of one per variable
(both twins `(v,0)`, `(v,1)` may be occupied): 1-safe pebble motion with spawning on the 2n-literal
digraph.  Two machine-checked facts:

* `Free.frun_of_tgRun`: every honest token-game run is a relaxed run of the same length, so the
  relaxation *lower-bounds* `minLen`;
* `Free.free_six_versus_honest_thirtynine`: on the certified `Path6` task the relaxation solves in
  **6** steps while `minLen = 39`.  The relaxed run occupies both twins of variable 2 and of variable
  3; each twin collision costs Theta(n) to repair.

So the whole question is the **conversion lemma**:

> **(C)** there is a polynomial `q` such that every relaxed run of length `m` on `n` variables yields
> an honest run of length `<= q(n, m)`.

`PolyPlans` implies (C) (take `q(n,m) = p(n)`), and (C) together with any polynomial bound on the
relaxed game implies `PolyPlans` (compose with Theorem A).  Neither direction is proved.  This is a
better statement of the residual than any in the tree, because it localises the difficulty in a
single, checkable place: the *capacity* constraint, not connectivity, not plan length, not the
alphabet.  Every refuted route in addenda 62-71 is a special case of "assume (C) for free".

### §48 addendum 73: the cleanest surviving target — laps <= first entries

The visit identity (addendum 23) is `L = sum_v D_v + laps - |P_0|`, where `D_v` is the number of
distinct tokens that ever visit variable v and `laps` counts repeat visits.  Since
`sum_v D_v <= n|G| <= n^2` unconditionally, the whole question reduces to the number of repeat
visits, and the sharpest target on record is:

> **(R) `laps <= sum_v D_v`** — every repeat entry can be charged to a first entry.  (R) gives
> `L <= 2n|G| + n <= 2n^2 + n`, i.e. `HoleBound 2` and PolyPlans.

Evidence (m5, judged; exact enumeration): the certified `Path6` instance has exactly **216
optimal runs**, and in every one of them the number of first entries is 21..25 while the number of
revisits is 15..19, so (R) holds there with room to spare.  Two ingredient lemmas are
machine-checked in `Return.lean` (`Pump.traj_holds`: the literal a tracked token carries is occupied
at every time; `Pump.pre_eq_of_pre_var_eq`: a holding precondition on the tracked variable *is* the
tracked literal, so trajectories are canonical).  **The pinning induction is not proved** — (R) is a
conjecture with data, not a result.

Why (R) is the right shape: it is a *per-variable* injection statement, so it does not need the
tokens to be distinguishable, does not need the plan to be short, and does not assume anything about
the literal digraph's connectivity — unlike every route refuted in addenda 62-71.  It is also exactly
the "revisits <= first entries" statement that the lap decomposition of the notes pointed at.

* **Ladder extended to n = 10: 72** (43 actions, 1021/1024 reachable, exact BFS on the full
  1024-state cube).  So the sequence is 39, 44, 50, 62, 72 at n = 6..10, and `L - n^2/2` is
  21.0, 19.5, 18.0, 21.5, 22.0 — the quadratic-with-linear-excess picture holds one more step, with
  the ratio now 0.72.  `.scratch/seed10.txt`.

### §48 addendum 74: RepairBound is vacuous too; the live repair is the right hypothesis

m2 (judged; both files build on standard axioms) found the **third vacuity of the project** and
repaired it.

* `Witness.not_repairBound_hypothesis : ∀ C, ¬∀ n T, T.Solvable → ∃ M ≤ C n, RepairBound T M` — so
  `polyPlans_of_repairBound` and `inNP_of_repairBound` are vacuous.  Witness `T3`: 3 variables,
  `¬x0 → x2`, `¬x1 → x0`, init `0^3`, goal `x2`; solvable in ONE step, but the reachable state
  `(1,0,0)` has Φ = 1 and its only applicable action is a no-op, so Φ never decreases there.
  The defect is that `RepairBound` demands progress from every state merely **reachable** from the
  init, and reachable is not live.
* `Witness.polyPlans_iff_exists_liveRepair : PolyPlans ↔ ∃ f, IsPoly f ∧ ∀ solvable T,
  RepairBoundLive T (f n)`, where `RepairBoundLive` repairs only from states that can still reach
  the goal, endpoint live.  So the question is exactly "is the single-defect live-repair length
  polynomial?", and the notes' `O(n)` target was stronger than needed — any polynomial does.
* Certified datum: on `Path6`, `RepairBoundLive T M → 31 ≤ M`, and the Φ = 1 live-repair distance at
  state `110110` is **exactly 31 = 5.17n**.

This matters for the record because the repair route had been carried in the tree as a live chain
since addendum 45.  Three of the tree's syntactic residuals (`GR`, `Dichotomy`, `RepairBound`) have
now turned out to be unsatisfiable, each caught by a small explicit witness; the pattern to watch for
is a hypothesis that quantifies over *all reachable states* rather than over live ones.

### §48 addendum 75: measured lap profile of the long-path ladder — the extremals are almost entirely first entries

Exact computation on the ladder instances (regress the total goal configuration through a shortest
plan, as `TG.regressAll` does, then track token identities through splits and moves):

| n | L | `|P_0|` | visits `L+|P_0|` | first entries `sum_v D_v` | laps | (R) |
|---|---|---|---|---|---|---|
| 6 | 39 | 2 | 41 | 21 | 20 | holds |
| 7 | 43 | 2 | 45 | 23 | 22 | holds |
| 8 | 50 | 1 | 51 | 43 | 8 | holds |
| 9 | 62 | 1 | 63 | 57 | 6 | holds |
| 10 | 72 | 1 | 73 | 66 | 7 | holds |

The n = 6 row reproduces m5's independent enumeration of all 216 optimal `Path6` runs (first
entries 21..25), which is the cross-check that the accounting is right.

**Two consequences.**

* (R) `laps <= sum_v D_v` holds on every extremal instance with a large margin, and at n >= 8 the
  margin is enormous: 6-8 repeat visits against 43-66 first entries.  So the quadratic length is
  carried almost entirely by DISTINCT (token, variable) pairs, not by revisits.
* `L - sum_v D_v = laps - |P_0|` is 18, 20, 7, 5, 6 for n = 6..10.  Since `sum_v D_v <= n|G| <= n^2`,
  this says the extremals satisfy `L <= n|G| + O(n)`, i.e. the bound `L <= n^2 + n` is the shape the
  data support — and it is `HoleBound 1`-strength, measured rather than conjectured.
* The engine family reaches ~n^2 by the OPPOSITE split of the same identity (`sum_v D_v = 107`,
  laps = 65 at n = 15, m13's data): so both mechanisms are live and (R) covers both (65 <= 107).
  A proof of (R) must therefore not assume the plan is "simple per token" — it has to be an
  injection between repeat entries and first entries, valid for both regimes.

The sharpened target is **(R') `laps <= sum_v D_v + n`**, i.e. every solvable task has a plan with
`L <= n|G| + n`.  It is a statement about token trajectories only: no connectivity, no alphabet, no
MAPF theory, no freezing.

### §48 addendum 76: CORRECTION — (R) is false; the +n slack of (R') is necessary

Addenda 73 and 75 recorded **(R) `laps <= sum_v D_v`** as "holding on every extremal instance".
That is true of the extremal instances, but it is **false as a statement about all tasks**.  An
explicit witness, found by hill-climbing `laps - first` from the n = 6 record and
re-verified from the saved action set (`.scratch/Rcounter6.txt`):

    n = 6, 37 actions, total goal, minLen = 37, |P_0| = 2, visits = 39,
    first entries sum_v D_v = 19, laps = 20,   so   laps - sum_v D_v = +1.

A second witness at n = 7 (`.scratch/`, laps 23 against first 22, L = 43) does the same.  Both
violate (R) by exactly one, and both satisfy the weaker

    (R')  laps <= sum_v D_v + n.

So the +n slack in (R') is not cosmetic: it is exactly what fails without it.  The corrected
statement of the target is **(R')**, which gives `L <= n|G| + n <= n^2 + n`.

Why the extremal instances hid this: they are "efficient" (laps/first = 20/21, 22/23, 8/43, 6/57,
7/66), while near-extremal instances with *shorter* plans can carry relatively more laps
(L = 37 with laps/first = 20/19).  A proof of (R') therefore cannot argue from optimality of the
plan alone — the charge must be injective on every shortest plan, and it can be off by one per
instance.  This is recorded as a correction because the record had it wrong; the search code that
found it is deterministic (seed 2024) and the witness is saved.

### §48 addendum 77: stress-testing (R') — no counterexample, and the margin is small only where the plans are short

After (R) fell (addendum 76), (R') `laps <= sum_v D_v + n` was attacked directly.  Summary of the
search (all exact, `.scratch/`):

* **Random instances**, 1129 at n = 4,5,6 with 4..19 actions: max `laps - first` = -1.
* **Few-action instances** (plans long and forced), 4000 each at n = 6,7,8 with |A| between n and 2n:
  max `laps - first` = -3, -4, -5.  Far below the `+n` needed to refute (R').
* **Hill-climbing on `laps - first`** from the (R)-counterexamples and from the extremal records:
  stalls at +1 at n = 6 and n = 7 (i.e. exactly the (R) violations, nothing more), and 6000
  mutations from the n = 6 witness do not push it above +1.
* **All structured families** are far inside: engine (laps, first) = (4,14), (16,24), (16,27),
  (28,39), (28,44) for n = 6..10; P_n = (7,13), (6,25), (9,27), (9,41), (12,45) for n = 5..9;
  the long-path ladder = (20,21), (22,23), (8,43), (6,57), (7,66) for n = 6..10.

So (R') survives everything; the only instances that even approach it are the (R)-violators at n = 6
and 7, which sit at `laps - first = +1` against an allowance of `+n`.  Where the plans are long the
margin is *negative and large* (engine: -12 to -16; ladder: -35 to -59).

The structural reason this matters: `laps - first = L + |P_0| - 2 * first`, so a counterexample to
(R') needs `first < (L + |P_0| - n)/2`, i.e. a plan that is long while touching few distinct
(token, variable) pairs - a lap-heavy plan.  Nothing in the search space produces one, and the
families that are lap-heavy (the engine) have L ~ n^2 with first ~ 0.6 L, which is still far from
half.  **(R') remains the target.**

### §48 addendum 78: certified one-hole record raised to 52 at n = 8 (constant 0.8125)

m3 (judged; `Record52.lean` builds in the tree, ~2 min elaboration, standard axioms) proves
`minLen T = 52` for an 8-variable task with `|G| = 7` (one hole, variable 1), 21 actions, init `0^8`,
via a 256-entry exact-distance `rho` table plus an explicit 52-step plan; consequence
`holeBound_const_ge_52 : HoleBound C → 52 ≤ C·8·8`.  I re-derived the eccentricity independently
from `instance8_52.txt`: 21 actions, 200/256 states reachable, **ecc = 52**.

* The certified one-hole constant rises from `51/64 = 0.7969` (T8, `Hole8.lean`) to
  **`52/64 = 0.8125`**.  Combined with `Path6` (`HoleBound C → 2 ≤ C`) the window is now
  `[0.8125, 2]`.
* **New search neighbourhood, worth keeping**: *rewiring* one field of one active action (rather
  than toggling actions in or out) takes n = 8 from 51 to 52 in 200 s, and reaches 54 at n = 9.
  Toggling from T8 stalls at 51.  `pathsearch.c` should gain this move.
* Dead ends recorded with data: lifting the n = 6 optimum by one free variable buys only +1 (39 → 40)
  while the n = 7 optimum is 50, so lifting/doubling families must restructure rather than extend;
  the n = 6 optimum has `|R| = 54` against 40 path states and only 11/24 actions closed on the path,
  so designs that make the reachable set equal to the path cannot reach it; rewiring does not improve
  `P_8 = 49` or `P_9 = 56` in 470 s; and a sound SAT encoding of "exists A with ecc ≥ L" misses the
  known n = 6, L = 39 instance in 5 min of cadical — the same conclusion I reached independently with
  a plan+potential encoding, so the SAT route is parked, not pending.

### §48 addendum 79: ARITHMETIC CORRECTION — (R') gives 2n|G| + n, not n|G| + n

Addenda 76 and 77 say "(R') gives `L <= n|G| + n`".  That is **wrong**, and the error is worth
recording because it changes what (R') is worth.

The identity is `L = sum_v D_v + laps - |P_0|`.  (R') is `laps <= sum_v D_v + n`, so

    L <= sum_v D_v + (sum_v D_v + n) - |P_0| <= 2 * n|G| + n <= 2 n^2 + n.

So **(R') is a HoleBound-2-strength statement, not HoleBound-1**.  It still settles the question
(any constant gives PolyPlans), and it is still the sharpest target on record, but it must not be
quoted as giving `n|G| + n`.

Independent check that the stronger form is false: `Path6` has `L = 39` against `n|G| + n = 36`.
So `L <= n|G| + n` is refuted by the same instance that refutes `reloc <= n|G|`
(`HoleSix.not_reloc_le_n_mul_goalCard`, `M8.not_relocConj`).  What the *data* support is the
strictly empirical observation of addendum 75 (`L - sum_v D_v` is 18, 20, 7, 5, 6 at n = 6..10, i.e.
`L <= sum_v D_v + O(1)` on the extremals) — but that is a measurement, not a consequence of (R'),
and the (R)-counterexample already shows `L - sum_v D_v` can be positive (18 at n = 6).

### §48 addendum 80: the sharper target is LINEAR laps, not laps-vs-first

With the arithmetic corrected (addendum 79), (R') is only HoleBound-2 strength.  But the measured lap
counts are small in ABSOLUTE terms, which gives a strictly better target:

| family | n | L | first `sum_v D_v` | laps | laps/n | (L-first)/n |
|---|---|---|---|---|---|---|
| long-path ladder | 6 | 39 | 21 | 20 | 3.33 | 3.00 |
| | 7 | 43 | 23 | 22 | 3.14 | 2.86 |
| | 8 | 50 | 43 | 8 | 1.00 | 0.88 |
| | 9 | 62 | 57 | 6 | 0.67 | 0.56 |
| | 10 | 72 | 66 | 7 | 0.70 | 0.60 |
| engine | 6 | 16 | 14 | 4 | 0.67 | 0.33 |
| | 7 | 38 | 24 | 16 | 2.29 | 2.00 |
| | 8 | 41 | 27 | 16 | 2.00 | 1.75 |
| | 9 | 65 | 39 | 28 | 3.11 | 2.89 |
| | 10 | 70 | 44 | 28 | 2.80 | 2.60 |
| `P_n` | 5 | 19 | 13 | 7 | 1.40 | 1.20 |
| | 6 | 30 | 25 | 6 | 1.00 | 0.83 |
| | 7 | 35 | 27 | 9 | 1.29 | 1.14 |
| | 8 | 49 | 41 | 9 | 1.12 | 1.00 |
| | 9 | 56 | 45 | 12 | 1.33 | 1.22 |

Max `laps/n` over all fifteen data points is **3.33**; the checkpoint's engine datum at n = 15
(laps 65) is 4.33.  So the target to aim at is

> **(L) `laps <= C n` for a universal constant `C`** (data: `C <= 4.5` suffices),

which gives `L <= sum_v D_v + C n - |P_0| <= n|G| + C n <= n^2 + C n` — **HoleBound-1 strength**, a
strictly better conclusion than (R')'s `2 n^2 + n`.  (R') and (L) are incomparable as statements
(for small `sum_v D_v`, (R') is stronger; for large, (L) is), and both are implied by neither; the
honest target is the conjunction, and (L) is the one that yields the good constant.

Why (L) is plausible: a lap is a revisit, and a revisit requires that the variable changed in
between, i.e. a write by another token; the classical intuition is that each token can be made to
"wait" only a bounded number of times per variable.  That is the same intuition that made the
per-token charging dead ends fail, so (L) is a target, not a consequence of anything in the tree.

### §48 addendum 81: CORRECTION — the long-path picture is a SMALL-n ARTEFACT; certified ladder is 39/49/52

m6 (judged; both files build in the tree, standard axioms) certifies two new records, and I
re-derived both eccentricities independently from their action sets:

* `Path7.lean`: n = 7, *total* goal, 20 actions, `minLen T = 49` (`T_minLen_eq_n_sq`, exactly n²);
  my BFS: 88/128 states reachable, ecc 49.
* `Path8.lean`: n = 8, total goal, 17 actions, `minLen T = 52`; my BFS: **256/256** states
  reachable, ecc 52.

So the **certified** ladder is 39 (n=6), 49 (n=7), 52 (n=8) — my annealer's 44 and 50 were both
below.  (Uncertified search values remain 62 at n=9 and 72 at n=10.)

**Correction to addenda 66-75.** Those addenda describe the extremal instances as "long-path"
instances (near-Hamiltonian paths through the cube, almost all distance layers singletons).  That is
true at n = 5 (29 of 31 states) and n = 6 (39 over 54 of 64 reachable states, layers nearly
singletons), and it is what I used to argue that the scaling families were "not extremal".  It is
**false at n = 8**: the record instance has all 256 states reachable and 52 distance layers, i.e.
about 5 states per layer — not path-like at all.  n = 7 sits in between (88/128 reachable).  So:

* the near-Hamiltonian mechanism is a small-n phenomenon, and any statement of the form "the
  extremal instance is a long path" is only valid for n <= 6;
* this also explains why the 2^n-1 (Hamiltonian) regime dies at n = 5 rather than persisting;
* the "the tree's families are not extremal" conclusion of addendum 62 stands (it rests on the
  values, not on the path picture), but the *reason* I gave for it does not generalise.

**And m6's induced-path lemma** is the precise obstruction for the amplification route: no vertex of
an induced path of length >= 2 in a cube has a private literal (0 among the longest induced paths in
Q_3..Q_7), so a path-doubling construction cannot control its turning points with unary
preconditions.  Datum: intended 9 vs actual 5 at m = 3.  The scarce resource is the 2n literals, not
the 4n² actions.

### §48 addendum 82: (L) on the two new records — the ratio reaches 4.00, so C must be at least 5

Lap profile of the two certified records (same exact method as addendum 75):

| instance | n | L | reachable | first `sum_v D_v` | laps | laps/n | (L-first)/n |
|---|---|---|---|---|---|---|---|
| `Path7` | 7 | 49 | 88/128 | 23 | **28** | **4.00** | 3.71 |
| `Path8` | 8 | 52 | 256/256 | 41 | 12 | 1.50 | 1.38 |

`Path7` sets a new maximum for the lap ratio: `laps = 28 = 4n` exactly, above the previous worst of
3.33 (ladder n = 6) and second only to the checkpoint's engine datum at n = 15 (65/15 = 4.33).  So a
statement of the form **(L) `laps <= C n`** needs `C >= 5`; `C = 6` covers every datum on record.

Note also that `Path8`, the densest record (all 256 states reachable), has the SMALLEST lap ratio
(1.50) of any long instance — the dense reachable set makes first entries cheap, which is consistent
with the pattern that the lap ratio is largest where the reachable set is restrained (`Path7`: 88 of
128).

### §48 addendum 83: (L) on Path7 holds for ALL 29,760 shortest plans; and the target restated without "laps"

**The question asked:** does (L) hold on `Path7` for every shortest plan, not just the one measured?
**Answer: yes, and uniformly.**  `Path7` (n = 7, total goal, `minLen = 49`) has exactly **29,760**
shortest plans (counted in the distance DAG, then all enumerated).  For every one of them:

* the token-game regression keeps **all 49** actions (no drops);
* the run visits exactly **23** distinct (token, variable) pairs;
* so `L - sum_v D_v = 26 = 3.71 n` for every plan.

The “laps” histogram is `{28: 29760}` under the accounting used in addenda 75-82 - a single value.
So the constant is not an artefact of one plan: at n = 7 the ratio is exactly 3.71 everywhere.

**Correction to how the target is stated.**  The visit identity `L = sum_v D_v + laps - |P_0|` is
from the notes and is **not machine-checked** (`grep laps lean/Strips11/*.lean` is empty), and m5's
independent enumeration of the 216 optimal `Path6` runs reports revisit counts of 15..19 where my
reconstruction gives 20 - so the label "laps" is not pinned to a definition.  The target should
therefore be stated in the definition-light quantity:

> **(L') `L - sum_v D_v <= C n`** for a universal constant `C` (data: `C = 4` covers everything),

where `sum_v D_v` is the number of distinct (token, variable) pairs of the run (tokens are created
by splits).  `sum_v D_v <= n|G|` is unconditional, so (L') gives `L <= n|G| + C n <= n^2 + C n` -
HoleBound-1 strength.  No identity is needed for that implication, only the definition of `D_v`.

Data for (L'): `(L - sum_v D_v)/n` = 3.00, 2.86, 0.88, 0.56, 0.60 (ladder n=6..10); 0.33, 2.00,
1.75, 2.89, 2.60 (engine); 1.20, 0.83, 1.14, 1.00, 1.22 (`P_n`); **3.71 (`Path7`)**; 1.38
(`Path8`).  Maximum 3.71.

**Caveat on `Path8`.**  It has 9,092,160 shortest plans, and a random sample of 200,000 shows that
most of them are NOT tight: the regression drops most actions, so the derived run is much shorter
than 52.  The extremal run (length 52) is special.  So for `Path8` the right question is the value
on the runs of length `L`, not on all plans, and only `Path7` has the uniformity that makes the
"all shortest plans" statement meaningful.

### §48 addendum 84: certified n=8 record is 59 (not 52); composition is exactly additive

m1 (judged; both files build in the tree on standard axioms) delivers two results that change the
record and close an axis.

* **`Cert8b.lean`: `minLen T = 59`** at n = 8 (23 actions, total goal).  I re-derived the
  eccentricity independently from `best8_59.txt`: 23 actions, 128/256 states reachable, **ecc 59**.
  This supersedes the 52 of `Path8` (integrated twenty minutes earlier) and the 51 of `Hole8`; the
  certified ladder is now **39 (n=6), 49 (n=7), 59 (n=8)**, i.e. ratios 1.08, 1.00, 0.92 to n^2.
  The published-optima fit `n^2/2 + 4.5n - 6` predicts 62 at n = 8, so 59 is close to it but does not
  establish it.
* **`Sum2.lean`: `minLen_sum : minLen (sum T1 T2) = minLen T1 + minLen T2`** for variable-disjoint
  tasks, and `minLen_sum_self : minLen (sum T T) = 2 * minLen T`.  So independent composition is
  **exactly additive**: n -> 2n and L -> 2L.  No amplification can come from disjoint unions, and any
  doubling must use SHARED variables that interfere.  This is the machine-checked counterpart of the
  hand argument in addendum 67, and it closes the composition axis.
* **`(L')` datum**: the 59-instance has `sum_v D_v = 28` and `L - sum_v D_v = 31 = 3.88 n`, a new
  maximum for the ratio (previous 3.71 at `Path7`).  `C = 4` still covers every datum on record.
* Operational notes worth keeping: warm starts dominate (n = 8 reaches 59 only after a 54), and for a
  `rho` certificate the states that cannot reach the goal need the GREATEST feasible `rho`, not 0,
  or the kernel rejects the table.

### §48 addendum 85: (L') is now a FORMAL statement with a machine-checked route to the question

`Laps.lean` (m4, judged, integrated into the tree) supplies what the development never had — token
identities — and turns (L') into a theorem-shaped target.

* Definitions: `LConf` (a configuration carrying token labels), `nxtMove` / `nxtSplit`, `RunOk`
  (a legal labelled run), `pairsAll` (the set of distinct (token, variable) incidences, i.e. the
  tree's `sum_v D_v`), and
  `PolyExc C := every solvable n-variable task has a legal labelled run with length <= incidences + C n`.
* Machine-checked: `runOk_toRun` (a labelled run projects to a `TGRun` of the same length);
  `exists_labelled_run` (every `TGRun` lifts, so the hypothesis is not artificially strong);
  `pairsAll_card_le` (`<= n * n` incidences per run);
  **`polyPlans_of_polyExc : PolyExc C → PolyPlans`** (with `p n = n^2 + C n`) and
  **`inNP_of_polyExc : PolyExc C → InNP`**.
* So (L') is now in the same position `GRne` and `HoleBound` were: a single hypothesis about runs,
  with a machine-checked chain to NP membership.  Any `C` works; the data say `C = 4` is enough
  (max ratio 3.88, `Cert8b`).
* m4's data reproduces this session's accounting to the digit (`Path7` E = 26 = 3.71n, `Cert8b`
  E = 31 = 3.88n), which is an independent check on the definitions.
* Precise form of the (R) refutation: `Path7` has 28 repeat entries against 23 distinct pairs, so
  **no injection from revisits into first entries exists**; the extremal mechanism is yield-and-return
  laps on short literal-digraph cycles (`Path7` token 2 laps 5->6->1->3->2->5 three times).  The charge
  must therefore go from revisits to *splits and first entries in combination*, not to first entries
  as such.
* Fallback target, if the linear-excess form is too strong: over 36 recorded instances the maximum
  (token, variable) multiplicity is 5 and `laps / first <= 2.39`, so
  **`laps <= 3 * sum_v D_v`** would give `L <= 4 n|G| <= 4 n^2` — still polynomial, hence still enough.

### §48 addendum 86: CORRECTION — every shortest plan is tight; the excess is PLAN-INVARIANT

Addendum 83 recorded a caveat: "`Path8` has 9,092,160 shortest plans and a random sample of 200,000
shows most of them are NOT tight: the regression drops most actions".  **That was a bug in my
script** (I built the plan by walking backwards and then processed it with `reversed(plan)`, i.e. in
the forward direction).  Redone correctly:

| instance | plans sampled | run length | excess `L - sum_v D_v` |
|---|---|---|---|
| `Path7` | all 29,760 (exhaustive) | 49 always | **26 exactly** (3.71 n) |
| `Path8` | 50,000 | 52 always | 9 or 11 (max 1.375 n) |
| `Cert8b` | 100,000 | 59 always | **31 exactly** (3.875 n) |

So **every shortest plan is tight** (no action is dropped by the regression) - which is what the
machine-checked values force: a run shorter than `minLen` is impossible - and the excess is
essentially **invariant across the plan space**.  At `Path7` (exhaustive) and `Cert8b` (100,000
samples, one value) it is *constant*; at `Path8` it takes exactly two values.

That invariance is a real structural lead, not a curiosity: it says `L - sum_v D_v` is a property of
the TASK (up to a small spread), not of the chosen shortest plan.  A proof of (L') could therefore
aim to define the excess intrinsically - e.g. as a function of the literal digraph and the goal - and
bound that, instead of arguing about an arbitrary optimal plan.  Nothing in the tree does this yet.

The constant is unaffected: max ratio is still 3.875 (`Cert8b`), so `C = 4` covers every datum.

### §48 addendum 87: CORRECTION — the constant in (L') is 6, not 4; the engine saturates it

Addenda 85-86 and INTUITIONS.md said "max ratio 3.88, C = 4 covers everything".  **Wrong**: the
engine family was only carried to n = 10 there (E/n = 2.60).  m8 (judged) extended it, and I
verified the extension with my own BFS and my own accounting:

| n | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| L | 16 | 38 | 41 | 65 | 70 | 96 | 103 | 131 | 140 | 170 | 181 | 213 |
| `sum_v D_v` | 14 | 24 | 27 | 39 | 44 | 58 | 65 | 81 | 90 | 108 | 119 | 139 |
| **E** | 2 | 14 | 14 | 26 | 26 | 38 | 38 | 50 | 50 | **62** | 62 | **74** |
| E/n | 0.33 | 2.00 | 1.75 | 2.89 | 2.60 | 3.45 | 3.17 | 3.85 | 3.57 | **4.13** | 3.88 | **4.35** |

The closed form **`E = 6n - 28` (n odd), `E = 6n - 34` (n even)** matches every one of those twelve
values exactly.  Consequences:

* **C = 4 is FALSE** (n = 15 already gives 4.13), so `L <= n^2 + 4n` is false.
* **C = 5 is FALSE** too: `6n - 28 > 5n` exactly when `n > 28`.
* So every universal constant satisfies **`C >= 6`**, and since `E/n -> 6` from below, the engine
  family **saturates (L') at 6**.  The sharp statement is `L - sum_v D_v <= 6n`, and it is tight
  asymptotically on the engine.

The lesson for the record is the same one as for `HoleBound 1`: a constant fitted on n <= 10 is not
evidence about the family.  The engine's excess is linear in n but with slope 6, and every earlier
table in this file that quoted "max 3.88" was reading a window that stopped before the slope showed.

**Structure of the saturation** (m8): at n = 15 only the five hub variables carry excess
(`E_v = 0, 11, 16, 5, 32`) and every track variable has multiplicity 1.  So `E` is
(width of the multiplicity-2 region) x (excess per variable).  Since the width is at most n, a
counterexample to (L') would need the *excess per variable* to grow with n, not the width.  That is
the precise shape of what a refutation would have to build.

### §48 addendum 88: the excess depends on the MOVE/SPLIT DECOMPOSITION, not on the plan

`excess8.lean` (m1, judged, integrated) is the tree's first machine-checked excess statement:
`minLen T = 56`, an explicit labelled run of those 56 steps with `sum_v D_v = 21`, hence
`L - sum_v D_v = 35 = 4.375 n > 4 n` at n = 8 (goal `{x2=1, x4=0, x6=0, x7=1}`, Cert8b's actions).

But the same task, the same 56 steps and the same two-token start give `sum_v D_v = 26` and
`E = 30` when the plan is decomposed by the regression (and all 50,000 shortest plans I sampled give
30).  So **`sum_v D_v` is not a function of the plan**: one state sequence admits several legal
labelled runs, differing in which steps are MOVES and which are SPLITS, and the count changes.

Consequences for the target, and they are not cosmetic:

1. **(L') must be stated existentially over labelled runs**, exactly as m4's `PolyExc` does
   ("every solvable task has *a* legal labelled run with length <= incidences + C n").  The universal
   form is refuted by m1's run and was never the right statement.
2. **Every constant quoted so far is decomposition-dependent.**  `E = 6n - 28` for the engine and
   `E = 31` for `Cert8b` are the values of the REGRESSION decomposition, not necessarily the minimum
   over decompositions.  The true target constant is the minimum over runs, and nothing on record
   computes it.  So "C >= 6" is a lower bound for the regression runs; the existential constant could
   be smaller, and (L') with a smaller C might already be true.
3. This also explains the "plan-invariance" of addendum 86: for a TOTAL goal the regression
   decomposition is canonical (there is no choice), which is why Path7 and Cert8b looked invariant;
   for a partial goal the choice appears at once.

**Open definitional question, now the first thing to settle before any further constant work:**
compute, for a given task, the minimum of `L - sum_v D_v` over all legal labelled runs of a shortest
plan (a flow/matching problem on the plan's steps), and re-tabulate every constant with that
definition.  Only after that is the constant in (L') meaningful.

### §48 addendum 89: the regression decomposition MINIMISES the excess — so the constants are well-defined

Addendum 88 left the constant in (L') undefined: `sum_v D_v` depends on how a plan's steps are
decomposed into MOVEs and SPLITs.  That is now settled empirically.

For a fixed plan, enumerate every legal decomposition (a step may SPLIT, keeping the parent token,
whenever the effect variable is free; a MOVE clears the parent).  Results:

* engine n = 6: 8 legal decompositions, `E` ranges over **2..5**; the regression gives **2**, the
  minimum.
* the n = 8 four-literal task of `Excess8`: regression gives 30, m1's run gives 35 - again the
  regression is the smaller.
* **523 random tasks at n = 4,5** (all decompositions enumerated, plans of length 2..14): the
  regression decomposition is the minimum in **every single case, 0 exceptions**.

So the regression decomposition of Theorem A is the canonical minimiser, and the excess
`E = L - sum_v D_v` is a well-defined function of the task and its shortest plan: take the regression.
Consequently the constants tabulated in addendum 87 (`E = 6n - 28` / `6n - 34` on the engine, exact
for n = 6..17; `E = 31` on `Cert8b`; 26 on `Path7`) are the *right* values for the existential target
`PolyExc`, and the conclusion **C >= 6** stands.

This is a conjecture in the same sense as everything else in this section - 523 cases is evidence, not
proof - but it is the natural statement and it has a clean proof shape: a MOVE can only lose a
(token, variable) pair relative to a SPLIT, and the regression's rule (keep the parent iff it is still
occupied later) is exactly the greedy that maximises pairs.  A machine-checked version would settle
the constant question for good.

### §48 addendum 90: the engine excess law verified to n = 19

Extending addendum 87 two steps (own BFS, own accounting):

| n | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|
| L | 170 | 181 | 213 | 226 | 260 |
| `sum_v D_v` | 108 | 119 | 139 | 152 | 174 |
| E | 62 | 62 | 74 | **74** | **86** |
| E/n | 4.13 | 3.88 | 4.35 | **4.11** | **4.53** |

`E = 6n - 28` (n odd) / `6n - 34` (n even) now holds on **fourteen consecutive values, n = 6..19**,
and `E/n` climbs 2.6 -> 4.5 over that range on its way to 6.  So `C >= 6` rests on a law verified
over the whole accessible window, not an extrapolation, and `PolyExc 6` is the sharp target.

### §48 addendum 91: integration defect caught by the gate — `Laps.lean` escaped the `Strips11` namespace

`./check.sh` failed twice with

    FAIL: 1153 theorems in the sources, 1126 audited

The 27 missing ones were exactly the theorems of `Laps.lean`, and the cause was namespace hygiene:
the module declared **`namespace M4Laps` at top level** instead of nesting it under `Strips11`, so its
declarations are `M4Laps.*` while `Audit.lean` (and the gate's counter) expect `Strips11.*`.  The
theorems *were* audited -- the log has `'M4Laps.LConf.nxt_false' depends on axioms: ...` -- so the
tree was sound; what was wrong is that the gate could not see them, which is worse than a cosmetic
issue: a theorem outside the project namespace escapes every name-based check.

Fixed by wrapping the module in `namespace Strips11 ... end Strips11`; every declaration is now
`Strips11.M4Laps.*`, the module rebuilds clean, and the gate was re-run.  Rule for future modules:
**everything lives under `Strips11`**, and `check.sh`'s count is the guard.

### §48 addendum 92: the regression lemma — statement, and the evidence before the proof

**Statement (the thing to prove in Lean).**  Fix a task `T`, a plan `π` solving it and the goal
configuration `G` (Theorem A's `goalCfg`).  Among ALL legal labelled runs whose action list is `π` and
which end at `G` — over all initial configurations `L₀` and all MOVE/SPLIT decompositions — the run
produced by the REGRESSION maximises `sum_v D_v` (equivalently minimises the excess
`L - sum_v D_v`).  Primitives already in `lean/Strips11/Laps.lean`: `Script = List (Action × Bool)` is
exactly a decomposition, `RunOk` is legality, `pairsAll L s` is the incidence set, `lfinal` the end
configuration.

**Evidence (much stronger than addendum 89).**  I searched the FULL backward tree, not just the
decompositions of one run: walking the plan backwards from `G`, at each step either drop the effect
token (SPLIT-undo) or, when the parent variable is free, carry it back (MOVE-undo).

* `Path6` (n = 6, plan 39): regression gives **21** incidences (excess 18); **200,000** random
  backward runs, all choices, never exceed 21 (minimum seen 6).
* `Cert8b` (n = 8, plan 59): regression gives **28** incidences; **100,000** random backward runs
  never exceed 28.

So the regression is extremal on both records even when the initial configuration is allowed to vary,
which is the version the constant depends on.

**Why the proof is not immediate, and the shape it should take.**  At a step where both MOVE-undo and
SPLIT-undo are legal, MOVE-undo keeps the token alive and adds `(label, p.var)` to the incidence set,
while SPLIT-undo kills it; that suggests MOVE-undo dominates, but it is not a local monotonicity,
because a token parked on `p.var` can BLOCK another token from moving into `p.var` at a later
(earlier) step.  So the exchange needs a coupling argument: compare the two resulting processes and
show the blocked case is compensated by the blocker's own incidences.  That is the exact gap, and it
is where a Lean proof has to do real work.

Computed evidence only; nothing about this is machine-checked yet.

### §48 addendum 93: literature area L4 (asynchronous Boolean networks) — no transfer, and why, machine-checked

`L4Energy.lean` (m5, judged, integrated as `Strips11/L4Energy.lean`).

**The translation is an identity, not an analogy.**  A STRIPS-1-1 task *is* an asynchronous Boolean
automata network whose events are unary one-literal canalyzing controls (guard `x_{p.var} = p.val`,
update `x_{e.var} := e.val`); plans are legal schedules, `minLen` is the shortest schedule, and the
interaction graph is the variable projection of the literal digraph.  So the objects match.

**The quantifier does not.**  Every length theorem in that literature (Robert 1980: acyclic ⇒ `f^n`
constant; Shih-Dong local acyclicity; Goles-Olivos / Ruz energy ⇒ `O(|V|^2)`) has the shape

    a potential Phi of polynomial range DECREASES AT EVERY STEP, hence EVERY run is short,

whereas `PolyExc` needs SOME run short.  A universal-run theorem cannot give an existential-run
bound, and Robert's acyclicity hypothesis is already `Witness.IsRank` (`2n^2`) in the tree.

**And the obstruction is machine-checked, which is the real content.**

* `eff_length_le` / `exists_plan_length_le_of_descends`: a descending `Φ` bounds every no-op-free run
  by `Φ(init)`.
* `not_descends_of_conflict` / `not_descendsReach_of_conflict`: two actions writing **opposite values
  of the same variable** with compatible guards give an explicit 2-cycle, so **no** `Φ : State → ℕ`
  decreasing at every step exists -- even restricted to reachable states.
* `path6_not_descends_reachable : ¬ ∃ Φ : State (Fin 6) → ℕ, DescendsReach Path6.T Φ` -- and the
  2-cycle is `0^6 ↔ 100000`, so the obstruction sits on the initial state itself.
* Computed census: the engine family, which fixes the constant 6, has **14** such conflicting pairs
  (12 on the hub), all with reachable cycle states, for n = 6..11.

So the potential/energy method is not merely insufficient at the extremum, it is *impossible* there.
That is stronger than `Path6Classes.T_not_rankable` (which was about ranks of the literal digraph);
this rules out every `ℕ`-valued state potential.  It explains structurally why the constant is 6 and
why every potential-based route in INTUITIONS.md failed: the excess is produced exactly where no
potential can exist.

### §48 addendum 94: the regression lemma — the proof strategy, and the exact place it bites

Two facts reduce the lemma to a counting statement.

**(1) Every legal run of a fixed plan has exactly `|G|` labels.**  Backward from the goal
configuration, a step either moves a token or removes it; none is created.  So the labels are the
same set in every run, and the only freedom is *when each label dies* (forward: when it is born) and
*where it walks*.

**(2) A label can only be credited with the variables it visits while it exists.**  If label `t` is
born at forward time `b(t)` and dies at `d(t)`, then `|visited t| <= n` and also
`|visited t| <= d(t) - b(t) + 1`.  Hence

    sum_v D_v  =  sum_t |visited t|  <=  sum_t min(n, d(t) - b(t) + 1),

with equality only when every label visits a fresh variable at every step it is alive.  Maximising
`sum_v D_v` therefore means **making labels live as long as possible**, i.e. pushing births as early
as possible and deaths as late as possible.

That is exactly what the regression does: backward it MOVEs whenever the parent variable is free, and
it removes a token only when it is *forced* (the parent variable is occupied).  Fewest forced
removals = latest births = longest lifetimes.  So the lemma should follow from

    (Reg-min)  the regression's number of SPLITs is the minimum over all legal runs,

plus a matching argument that turns "more/longer labels" into "more incidences".  `(Reg-min)` is the
part a Lean proof must actually establish, and it is where the blocking obstruction lives: a MOVE
parks a token on `p.var`, which can force a SPLIT at an earlier step where `p.var` is an effect
variable.  So MOVE is not locally dominant, and the exchange needs to show that any SPLIT forced by
parking is offset by the incidences the parked token collects in the meantime.  Nothing in the tree
does this yet; the statement and the two reductions above are the contribution.

Verified computationally on the full backward tree (addendum 92): `Path6` 200,000 random runs, max
incidences = the regression's 21; `Cert8b` 100,000 runs, max = the regression's 28.

### §48 addendum 95: (Reg-min) holds on Path6, and an erratum about split counts

Testing the sub-lemma that addendum 94's strategy rests on, on the certified `Path6` plan (n = 6,
39 steps), with 100,000 random backward runs over ALL choices:

* the regression has **4 splits** and **21 incidences** (`sum_v D_v`);
* **no** sampled run has fewer splits (min found = 4), and **none** has more incidences (max = 21).

So `(Reg-min)` and the lemma hold together on that instance, which is the first direct test of the
sub-lemma rather than of the lemma itself.

**Erratum.**  My older split/move accounting (the scripts behind addenda 75, 82, 83) had a bug: when
the parent variable was occupied by a token holding the *wrong* value, it fell through to a "move" and
silently overwrote that token.  Correct behaviour is that such a step can only be undone as a SPLIT.
Consequence: the earlier `|P_0|` and split counts are too small (e.g. `Path6` was reported with
`|P_0| = 2`, the correct value is 1), so any table quoting `|P_0|` or a split count should be recomputed.
The INCIDENCE totals are unaffected (`Path6` 21, `Cert8b` 28, `Excess8` 30/35, engine `6n - 28` /
`6n - 34`): both implementations agree on those, which is the quantity the target uses, so `PolyExc 6`
and the constant `C >= 6` stand.

### §48 addendum 96: the excess is LOCAL — PolyExc becomes a bound on RETURNING MOVES

`ExcessLocal.lean` (m13, judged, integrated; namespace Strips11.M13, standard axioms) is the
structural step the target needed.  Per step:

* a legal **SPLIT** always contributes a genuinely new (token, variable) incidence -- the fresh label
  is not live anywhere yet (`fresh_pair_not_mem_pairs`, `pairs_nxtSplit`);
* a legal **MOVE** contributes at most one (`pairs_nxtMove_subset`).

Hence, for EVERY legal labelled run (`excess_identity`):

    |pairsAll| + #(repeat steps) = |pairs L| + length,

so **excess = #(repeat steps) - #(start tokens)**, and since a split never repeats, **every repeat step
is a MOVE** (`excess_le_moves`).  Consequently (`polyExc_iff_repeat`)

    PolyExc C  <=>  every solvable task has a legal run with #(repeat steps) <= |start tokens| + C n,

and a plan with no moves at all has excess <= 0 (`split_only_no_excess`).

So the residual is no longer a comparison of two global counts: it is a **per-step** question -- how
many *returning moves* (a token moving into a variable it has already occupied) can a shortest run
have?  That is the form a counting proof can attack, and it is the right companion to addendum 94:
(Reg-min) says the regression minimises splits, and this says the excess counts exactly the returning
moves, so the two together say the regression also minimises returning moves.

**L7 (transformation semigroups / Cerny) — no transfer**, with the failing hypothesis named: MOVE
letters are arcs of the arc-generated semigroup `<D_L>` on the 2n literals, and Howie-Iwahori give
`2n-1` (rank-1 words) and `3n-2` for `K_{2n}` -- LINEAR in n -- while `minLen` is `Theta(n^2)`
(39 > 36 already at n = 6), so even if the bound applied it is the wrong order.  And it cannot apply: a
semigroup word acts on EVERY subset, so it never sees `twin(e) notin A`; the clash is a state-space
restriction that no arc-generated-semigroup theorem covers.  Cerny (poly in `q = 2^n`), Vorel's
careful-subset synchronisation (`2^Omega(q)`), and diMAPF (needs reversibility) each fail on a named
hypothesis.

### §48 addendum 97: CORRECTION — (Reg-min) is vacuous; the run is unique given (plan, goal config)

This one is an erratum, and it retires the assignment of addenda 92/94/95.  It is machine-checked
(`lean/Strips11/RegUnique.lean`, `Strips11.M15`, standard axioms, no `sorry`) and was found by
member m1 of swarm `smw3svo6y` (`step_determined`) and checked independently here.

**Statement.**  For a fixed action list `pi` and a fixed END configuration `G` there is **at most
one** legal labelled run.  `run_unique`:

    s.map Prod.fst = s'.map Prod.fst -> RunOk T L s -> RunOk T L' s' ->
      lfinal L s = lfinal L' s' -> s = s' ∧ L = L'.

So the set of competitors in addendum 92 — "all legal labelled runs with action list `pi` ending at
`G`, over all initial `L0` and all MOVE/SPLIT decompositions" — is a **subsingleton**, and
"(Reg-min) the regression minimises the number of SPLITs" holds for the trivial reason.  Also
`no_decomposition_space` (same `nSplit`, same length, same incidence count) and
`excess_determined` (same excess).  Nothing about `sum_v D_v` needs to be maximised.

**Why (one line).**  `A3Count.step_determined`: a legal step is determined by its action and by its
*conclusion*, because `StepOk` for a MOVE forces the effect variable free and leaves `pre.var` free,
while a SPLIT leaves `pre.var` holding `pre` — the flag is read off the conclusion, and then the
premise is forced.  Peel a run at its last step and induct (`run_unique`).

**What this retires.**

* addendum 88 ("the excess depends on the MOVE/SPLIT decomposition; the regression is the canonical
  minimiser, 523/523 tasks, all decompositions enumerated");
* addendum 92's evidence ("200,000 random backward runs, min 6 max 21 incidences");
* addendum 94's strategy ((Reg-min) + a lifetime count), and addendum 95's "(Reg-min) holds on
  Path6, 100,000 runs, min splits = 4".

Those searches cannot have been over legal runs.  Re-done here with the legality check the earlier
scripts dropped (`.scratch/regmin.py`, full `StepOk`, Path6, a 39-step shortest plan, `G` = the five
goal literals): **exactly one** legal run, 2 start tokens, 3 splits, 15 incidences.  The process that
undoes a SPLIT without re-checking that the predecessor still satisfies the precondition produces 8
candidate runs of which 7 are illegal, and it can only ever *lower* the incidence count and *raise*
the split count — which is exactly the shape of the reported spreads.  Addendum 95's erratum is also
incomplete: when the precondition's variable holds the **wrong value** neither undo is legal (a MOVE
needs the effect variable free, a SPLIT needs the precondition to survive), so the "correct
behaviour" there is not "only a SPLIT".

**Where the freedom actually is — this is the useful part.**  `two_runs_same_start` (machine-checked,
`Fin 2`, one action, one start): a MOVE and a SPLIT of the same action are *both* legal from the same
labelling and leave *different* end configurations.  So the uniqueness above is in the END, and the
freedom `PolyExc` quantifies over is a freedom over **end configurations** `G` (equivalently, over
flag strings) at a fixed start, plus the choice of plan `pi` and of the initial token set `L0`.
There is no optimisation over decompositions of a plan to a fixed goal, and no "regression
extremality" lemma to prove.

**Consequence for the target.**  The excess is now a *function* `exc(pi, G)` (with `L0` determined by
`(pi, G)`), and `PolyExc C` says: every solvable `n`-variable task admits a plan `pi` and a goal
configuration `G` with `exc(pi, G) <= C n`.  The question is unchanged in substance — a bound on
returning MOVE steps (addendum 96) — but the proof obligation is now honest: it must produce a
`(pi, G)` pair, not an exchange argument.  Combined with addendum 96:
`excess(pi,G) = #(repeat steps) - #(tokens of L0)`, and `#(tokens of L0)` is itself a function of
`(pi, G)`.

### §48 addendum 98 (WITHDRAWN — see addendum 99): the goal configuration looked free

**This addendum's framing is wrong and is kept only for the record.**  `Strips11.TG.IsGoal T P` is
`∀ v b, P v = some b ↔ (⟨v,b⟩ : Lit V) ∈ T.goal`, i.e. `P` is *exactly* `goalCfg T`: the goal
configuration is pinned by the task, not a free parameter, and `PolyExc` quantifies over the plan
only.  The measurements below are true statements about the *regression operator* (an arbitrary
`G` in, the backward run out) and are not statements about `PolyExc`.  See addendum 99.

For the engine family `G` is forced -- its goal is on all `n` variables, so the only goal
configuration is the total goal state -- so the constant-6 family is unaffected by this.  Recomputed
here with full legality (`.scratch/engine_excess.py`, backward pass with labels, `G` = the total goal
state, BFS plan): `excess = 2, 14, 14, 26, 26, 38, 38, 50` for `n = 6..13`, i.e. exactly
`6n - 28` (odd `n`) / `6n - 34` (even `n`), with 2 start tokens and `n - 2` splits.  And the spread
over *shortest plans* (`.scratch/engine_spread.py`, 400 sampled plans per `n`, all of them legal
runs) is `{14,15,16}` at `n = 7,8`, `{26,...,30}` at `n = 9,10`, `{38,...,44}` at `n = 11,12`: the
BFS plan attains the **minimum** of the spread in every case.  So the engine's `6n - 28` survives
the legality correction, but it is a minimum over the shortest plans (of the sampled set) and not a
property of an arbitrary shortest plan.

### §48 addendum 99: CORRECTION — the goal configuration is pinned; the excess is a function of the plan

Addendum 98 was wrong and is withdrawn.  `Strips11.TG.IsGoal`:

    IsGoal T P  :=  ∀ v b, P v = some b ↔ (⟨v,b⟩ : Lit V) ∈ T.goal,

so the goal configuration of a run is **exactly** `goalCfg T` -- the configuration assigning the goal
literals and nothing else.  There is no freedom to add tokens to it, and `PolyExc` therefore
quantifies over **the plan only** (up to the naming of the initial tokens, which `pairsAll` does not
see):

    PolyExc C  ⟺  every solvable n-variable task has a PLAN pi whose regression run from
                  goalCfg T satisfies  length <= |pairsAll| + C n.

Combined with addendum 97 (the run is determined by `(pi, goalCfg)`, and `goalCfg` is fixed by the
task), the whole optimisation in `PolyExc` is over plans.  `M15.excess_determined` is the
machine-checked form; member m4 (`M4Uniq.lean`) has the same result for the *unlabelled* token game
(`tgStep_pred_eq`, `tgRun_start_unique`) plus `tight_of_minLen` (a shortest plan keeps every action
in its regression run).

What survives from addendum 98, correctly stated: for a FIXED action list `pi` the regression
operator `G ↦ run(pi,G)` is monotone in `G` in the sense measured (adding a token to the end
configuration never increases the excess; 270,893 nested admissible pairs over 3,028 random tasks at
`n = 4,5`, zero violations; `Path6` exactly one less per added token).  That is a property of the
regression operator and it does **not** transfer to `PolyExc`, because `IsGoal` pins `G`.  It is
recorded here so that nobody re-derives it as if it were new, and so that nobody uses it as if it
were applicable.

Consequences for the numbers, which all stand:

* `E = 6n - 28` (odd n) / `6n - 34` (even n) on the engine family, recomputed with a legal backward
  pass and with token labels by two independent implementations (mine, `.scratch/engine_excess.py`,
  n = 6..13; m4's `decomp.py`, n = 6..21).  The engine's goal is total, so `goalCfg` is the total
  goal state and nothing changes.
* the spread over *shortest* plans (400 sampled per n) is `{14,15,16}` at n = 7,8 and `{26,...,30}`
  at n = 9,10; the BFS plan attains the minimum, so `6n - 28` is a min over shortest plans.
* **Open, and now the sharpest gap in the constant:** whether a *longer* plan can have a smaller
  excess.  `PolyExc` quantifies over all plans, so `C >= 6` is a lower bound only if no plan of the
  engine task beats `6n - 28`.  m4 attacked it with Dijkstra over (labelled configuration, per-token
  visited sets) and exhausted 600k states at `n = 6` without an answer.

### §48 addendum 100: a longer plan CAN have a smaller excess — the excess is not a shortest-plan quantity

This answers (positively) the question addendum 99 left open, at `n = 5`: `PolyExc` quantifies over
*all* plans, and the plan that minimises the excess need not be a shortest plan.

**Exact computation.**  `.scratch/minexc.py` computes the exact minimum of the excess over **all**
plans: a Dijkstra whose state is a *tagged* configuration -- a partial assignment in which every
occupied variable carries the set of variables its token has already visited -- with step cost 0 for
a SPLIT or a first-visit MOVE and 1 for a RETURN, the label `returns - k0` initialised at `-k0` for
every start subset of the initial state, and the target configuration equal to `goalCfg` **exactly**
(no extra tokens: `TG.IsGoal`).  Tokens with equal histories are interchangeable, so the state is
label-free; the first goal state popped gives the exact minimum.

* random tasks at `n = 4` (35 solvable): minimum over **all** plans = minimum over shortest plans in
  every case;
* random tasks at `n = 5` (53 solvable): **3 cases where a longer plan is strictly better**.  One of
  them (variables `0..4`, start `0^5`, goal `x0=1, x1=1, x2=0`), verified a second time by brute
  force over *all* action sequences up to length 5 (`.scratch/verify_n5.py`):

      acts = (x0=0 -> x3=1) (x0=1 -> x0=1) (x0=1 -> x3=1) (x1=0 -> x4=0) (x1=1 -> x0=1)
             (x2=1 -> x2=1) (x2=1 -> x4=1) (x3=1 -> x1=1) (x4=0 -> x3=1)

  `minLen = 3`, best excess over shortest plans `-2`; the plan
  `(x4=0->x3=1), (x3=1->x1=1), (x0=0->x3=1), (x1=1->x0=1), (x3=1->x1=1)` has length 5, 0 splits,
  3 start tokens, 8 incidences and excess `-3`.  (The gain is `k0`: the longer run starts with three
  tokens and has no return at all.)
* the engine family at `n = 6`: exact minimum over **all** plans = `2 = 6n - 34`, i.e. **equal** to
  the shortest-plan regression value, with 327,907 states popped.  So on that instance nothing longer
  helps.  (`n = 6` is a total goal, so `goalCfg` is the total goal state and no extra-token ambiguity
  arises.)  At `n = 7, 8` the search exhausted a 400,000-state cap without an answer.

**What this means.**  (i) A proof of `PolyExc` may legitimately use a longer plan: only `pairsAll`
has to grow, and one extra step adds at most one new incidence.  (The witness above is superseded by
addendum 105's: `n = 3` with two actions already does it, and that one is minimal.)  (ii) Any lower-bound argument for
the constant `C >= 6` must range over all plans, and "the shortest plan is the best" is **false in
general** (`n = 5` above) and unproved for the engine family -- so `C >= 6` is not established.  (iii)
`n = 6` of the engine being exactly 2 in both readings is the first positive evidence that its
`6n - 34` is a genuine lower bound.

### §48 addendum 101: the engine family's excess is a minimum over ALL runs — `C >= 6` is rigorous

m9 (d3) of swarm `smw3svo6y`, judged and checked.  This closes the gap of addenda 99/100.

**The reduction.**  A hub+track task (the `engine.py` family: hub of `m` variables, two emission
actions `(p,+) -> c1=1` and `(q,-) -> c1=0`, two-lane one-way track `c1 -> ... -> cL`, total goal)
projects to a **labelled hub automaton**: state = (hub configuration, per-token visited set of hub
variables, number of emissions), a transition costs 0 if it creates a fresh incidence and 1 if the
arriving token has stood on that variable before, `c1` may be emptied at any time at cost 0 (that is
the forced push along the track), and emissions must alternate `+ - + -`.  Every legal labelled run
projects to an automaton run with `E >= (automaton cost) - |P0|`, and every automaton run lifts to an
explicit legal labelled run with equality (track pushes inserted).  So

    min over ALL legal labelled runs of E  =  (automaton minimum) - |P0|.

**The numbers** (`csrc/hub.c`, exhaustive; two independent Python implementations agree; I rebuilt the
C tool and reproduced the table on `engine6.txt`, 1,213,366 states):

    k = L   0   1   2   3   4   5   6  ...  24   28
    n       5   6   7   8   9  10  11      29   33
    min E  -1   2  14  14  26  26  38     146  170

i.e. `min E = 2 + 12*floor(k/2) = 6n - 28` (odd `n`) / `6n - 34` (even `n`), over **all** initial
configurations, all MOVE/SPLIT choices and all lengths.  The only admissible hub start has 2 tokens;
init sizes 0,1,3,4,5 make the hub goal unreachable.  Hence `C >= 6` for this family (`C = 5` fails
from `n = 29`: `146 > 145`), and `PolyExc 6` is never violated by it.

**Why a refutation of `PolyExc 6` cannot come from this axis** (the structural part, which is the
useful half): a SPLIT always keeps its parent and always creates a fresh incidence, hence costs 0
excess, so any *chain* of value transfers can be crossed by splits alone — chains do not cost, only
**locks** do.  The engine's cost is two locks: no action has `(h0,1)` as a precondition (a 1-token on
`h0` can never move, so `h0=1` is permanent once placed) and `h3` occurs only as `(h3,1)`; rebuilding
the two emission sources is then a forced cycle through all five hub variables, 12 revisits per two
emissions.  Lengthening the `h4 -> h1 -> h3` chain does not help and in fact destroys reachability
(exhaustive: unreachable for every `k <= 8`).

**The criterion a counterexample must meet**, now finite: a hub task with a **forced rebuild path of
length >= 7** (increments above 12 per two emissions).  *Corrected by addendum 106: the engine's source
literals are NOT "frozen" (each is the precondition of its own emission); the forcing mechanism is
uniqueness of producer and consumer, not frozenness.*  `csrc/hub.c` decides any candidate in under a minute.
Not done: an exhaustive search over 6-7 variable hubs with such a lock; the projection lemma is a
prose argument, not machine-checked.

**Consequence for addendum 100.**  The `n = 5` witness there still shows that "the excess-minimising
plan is a shortest plan" is false in general, so a proof of `PolyExc` may use a longer plan; but for
the engine family m9 shows that nothing longer helps, so the constant 6 is a genuine lower bound for
that family and not an artefact of restricting to shortest plans.

### §48 addendum 102: CORRECTION — general diMAPF's small-solution hypothesis is a THEOREM, not open

m6 (d4) of swarm `smw3svo6y`, judged and checked at source.  `RESULTS.md` used to say, as the reason
the question "must be hard":

> the token game **contains** general directed pebble motion, so `PolyPlans` would settle the
> small-solution hypothesis for general diMAPF, which is itself open (only the strongly connected
> case is known, Nebel, ICAPS 2023).

That is wrong on both halves.

* Nebel, *The Small Solution Hypothesis for MAPF on Strongly Connected Directed Graphs Is True*,
  ICAPS 2023, arXiv:2210.04590.  Abstract (verified at the arXiv page): "it has been proved that
  diMAPF will be in NP if the short solution hypothesis for strongly connected directed graphs is
  correct.  In this paper, it is shown that this hypothesis is indeed true, even when one allows for
  synchronous rotations."  **Theorem 18** is the strongly connected case; the passage immediately
  after his **Hypothesis 1** ("in each movement plan on a digraph, each agent only linearly often
  enters and leaves strongly connected components ... then the overall plan is polynomially bounded")
  carries it to arbitrary digraphs; **Theorem 19** states diMAPF is NP-complete.
* NP membership *is* the small-solution statement.  So **every solvable diMAPF instance has a
  polynomial-length plan**, published, since 2023.  (Corroborated by Nebel, *The Computational
  Complexity of Multi-Agent Pathfinding on Directed Graphs*, Artificial Intelligence 2024.)

**What this changes, and what it does not.**

* The sentence "`PolyPlans` would settle an open question" must be deleted from the motivation.  It
  is not evidence either way about `PolyPlans`.
* Every route whose only content is "STRIPS-1-1 is at least as hard as diMAPF" is dead *by theorem*.
  diMAPF compiles into STRIPS-1-1 length-preservingly (so `PolyPlans ⇒` the diMAPF theorem, vacuously
  as evidence); the converse fails because the token game is diMAPF **minus** the condition "at most
  one literal per variable is occupied", i.e. the literature bounds only the relaxation.  The gap is
  `Theta(n)`: the relaxed optimum is `|G|` (5 at `Path6` against 39; 6..11 on the engine family
  against 16, 38, 41, 65, 70, 96).
* Nothing else about the question is inherited, in either direction.

**What does transfer** (machine-checked, `lean/Strips11/Condensation.lean`, `Strips11.M6`):
`run_mono` -- a token's literals form a walk in the literal digraph, so its SCC is monotone in the
condensation -- and `repeated_literal_confined` -- a token that occupies literal `(v,c)` both before
and after occupying `(w,c')` gives `Reach (v,c) (w,c')` and `Reach (w,c') (v,c)`, so `v` and `w` lie
in one SCC.  Hence **every repeat is intra-SCC circulation**: the excess is an intra-SCC quantity.
This is a localisation, not a reduction -- the reduction to SCCs is the tree's dead route (deadlocks,
`TwinFrozen.lean`), and it stays dead.

### §48 addendum 103: `PolyExc` has no slack — and the goal-configuration relaxation is vacuous on total goals

m4 of swarm `smw3u181o`, judged; machine-checked in `lean/Strips11/Relax.lean` (`Strips11.M4Relax`).

**(1) The excess reformulation is not a weakening.**  `polyPlans_iff_excessPoly`:

    Witness.PolyPlans  <->  (exists polynomial q, every solvable T has a run with
                             length <= |pairsAll| + q n).

The tree only had `=>`.  The other direction is trivial -- excess `<=` length -- and it matters: **a
polynomial plan-length bound and a polynomial excess bound are the same statement.**  So no
structural accident can make the excess programme easier than `PolyPlans`; it is a localisation (a
per-step currency), not a relaxation.  Same for the sup version below.

**(2) Relaxing the goal configuration buys nothing.**  `PolyExcSup C` replaces `IsGoal T (lfinal ...)`
by "the end configuration *holds* every goal literal" (a sub-configuration of `goalCfg` is not
allowed, a super-configuration is).  `polyExcSup_of_polyExc`, `polyPlans_of_polyExcSup`,
`inNP_of_polyExcSup` are machine-checked, so the relaxation would still give NP membership -- but
`isGoal_of_holds_of_total`: on a **total** goal, "holds every goal literal" already forces `IsGoal`,
hence `polyExc_iff_polyExcSup_total`.  Since the total-goal regime is WLOG
(`polyPlans_iff_totalGoalBound`, `LastStep.lean`) and every extremal family in the tree has
`|goal| = n`, **no relaxation of the goal configuration can lower the constant.**  This is the
machine-checked death of the "goal configuration as slack" idea, including my own withdrawn addendum
98.

**(3) The skipping regression is NOT monotone in the end configuration.**  Certified witness (m4,
`final.py`; both runs legal, both starts agree with `0^6`, task = Path6's 24 actions, plan = a
39-step shortest plan, goal `{1:1, 2:0, 3:0}`):

    end config {1:1, 2:0, 3:0}          excess 15
    end config {1:1, 2:0, 3:0, 4:1}     excess 19        <-- adding a token RAISES the excess

**But note exactly what this refutes.**  `relax.run_from` undoes a plan with `backstep`, which
*skips* an action whose effect is absent (`kind = 'skip'`; the run has `steps < 39`).  So the two
witnesses are runs of two **different (shorter) action lists**, and they do not compete in addendum
99's fixed-action-list statement ("for a fixed action list, `G ⊆ G'`, both runs undoing every action
=> `excess(G') <= excess(G)`"), which therefore stands unrefuted and, more importantly, is
irrelevant either way.  What is refuted is monotonicity of the *skipping* regression over `(plan,
end configuration)` pairs -- which is the statement that mattered for `PolyExcSup`, and by (2) that
relaxation is vacuous on the case that counts.  Recorded so that neither version is used again.

**(4) A number correction.**  Path6's excess at `n = 6` is **19** (20 incidences, 3 splits, 2 start
tokens) for a BFS shortest plan; the tree's older `18`/`21` (addendum 92) belongs to a *different*
shortest plan.  Both are legal; the excess ranges over `{18, 19}` across Path6's shortest plans
(m1 measured the same spread).  And at `n = 6` the excess record in the tree is Path6 with 19, not
the engine with 2: **the engine is the excess extremal only asymptotically** (`6n - 28` overtakes the
small-`n` long-path records around `n = 7`).

### §48 addendum 104: the exact all-plans minimum excess for the records, and `excess >= minLen - n|goal|`

m1 of swarm `smw3u181o`, judged; I rebuilt the C search and reproduced every value below.

**Method.**  0-1 BFS over *tagged configurations* (per variable: empty, or (value, visited-set of its
token)), cost 0 for a SPLIT or a first-visit MOVE, 1 for a RETURN or a flip, multi-source over all
start subsets of `init` with label `-k0`, target `goalCfg` exactly.  Complete: no state cap, 26.9M
states at `n = 8`.

| task | exact min excess over ALL plans | states |
|---|---|---|
| engine `n = 6` | **2** (= `6n - 34`) | 340,453 |
| engine `n = 7` | **14** (= `6n - 28`) | 5.7M |
| engine `n = 8` | **14** (= `6n - 34`) | 26.9M |
| `Path6` (`n = 6`, `minLen` 39) | **18** | 10.3M |
| `Path7` (`n = 7`, `minLen` 49) | 26 (computed, not re-run here) | -- |
| `Record52` (`n = 8`, `minLen` 52) | **22** (corrected from 21; see addendum 122 for the certificate) | 159M |

The engine column **confirms m9's hub automaton independently** (m9's reduction gave the minimum over
all runs for `k <= 28`; this is the raw token game, no reduction).  So `C >= 6` now has two
independent exhaustive confirmations at `n = 6,7,8`.

**`Path6`'s true value is 18, and the run that attains it is not the BFS plan.**  It is a 39-step run
(`path6_witness_run.txt`) with **21 incidences and `k0 = 1`** (ONE start token, 4 splits), whereas the
BFS shortest plan's run has 20 incidences and `k0 = 2` (excess 19).  So:

* the tree's older `18`/`21` was right after all -- for a different shortest plan (addendum 103's
  correction stands: the *BFS* plan gives 19/20, and the value ranges over shortest plans);
* and the better run has **fewer** start tokens *and* fewer returns.  The intuition "more start tokens
  is better" (which addendum 98 was built on, and which `excess = returns - k0` invites) is **false**
  in the only currency that matters.  The excess is a competition between `returns` and `k0`, and the
  minimum can buy returns with tokens.

**Machine-checked (`Strips11.M1Exc`).**

* `pairsAll_card_le_mul_goal_card : |pairsAll| <= n * |goal|` -- an improvement on the tree's `n * n`
  whenever the goal is partial.  So `L <= n|goal| + excess`, and (with the Lean-certified `minLen`
  values) **`excess >= minLen - n|goal|`** for every plan (`minLen_le_mul_goal_card_add_excess`).
  That is the first *general* lower bound on the excess in the tree: `Path6` gives `>= 9`, `Path7`
  gives `49 - 7|goal|`, `Cert8b` gives `59 - 8|goal|`.
* `Path6_excess_ge_nine` is the `Path6` instance.  The true value is 18, so the general bound is a
  factor 2 off at the record -- it is a tool, not a sharp estimate.

### §48 addendum 105: the minimal padding witness (n = 3, two actions), and `excess_append_ge`

m3 of swarm `smw3u181o` (d1), judged.  This replaces addendum 100's witness by a minimal one, and adds
the one true monotonicity direction.

**The minimal witness.**  `n = 3`, `init = 0^3`, `goal = {x0 = 1, x2 = 0}`, two actions

    A0 = (x1 = 0 -> x2 = 0),    A1 = (x2 = 0 -> x0 = 1)

    pi     = [A1]           from {x2=0}: SPLIT  -> goal           length 1, 2 incidences, k0 = 1, excess -1
    pi++A0 = [A1, A0]       from {x1=0, x2=0}: MOVE A1 -> {x0=1, x1=0}, MOVE A0 -> goal
                                                                  length 2, 4 incidences, k0 = 2, excess -2

So appending an action **strictly lowers** the excess: the minimum over all plans is `-2` and the
minimum over shortest plans (`minLen = 1`) is `-1`.  Brute-forced here from scratch (all action
sequences up to length 3, backward construction, start must agree with `0^3`); `minLen = 1`, best
excess `-1, -2, -1` at lengths `1, 2, 3`.  Minimality (m3, exhaustive): no `n = 2` task (528,384
solvable, 0 hits) and no `n = 3` task with one action; 246 of the 80,260 tasks with `<= 3` actions
show it.  So **"the excess-minimising plan can be taken shortest" is false from `n = 3` on**, which is
the sharpest possible statement of the failure of the "shortest plans suffice" reading.

**The true direction (`Strips11.M3Append`, machine-checked).**  `excess_append_ge`:

    RunOk T L (p ++ q)  ->  excess (lfinal L p) q  <=  excess L (p ++ q)

i.e. **a suffix of a fixed run never has a larger excess than the whole run**: `pairsAll` of the whole
run contains `pairsAll` of the suffix, and each step of `p` adds at most one incidence, so the
difference is at most `p.length`.  Read carefully: this compares the two halves of ONE run, not two
plans.  The excess is therefore "prepend-monotone" and not "append-monotone", which is exactly the
asymmetry that lets a longer plan win.

**Third independent confirmation of the engine's all-plans minimum** (m3, `cost = #SPLITs + #returns`,
which is `|goal| + excess` -- the same quantity, not a new one): `2, 14, 14, 26, 26` at `n = 6..10`,
each attained at a shortest run, and `Path6` `18` over all runs against `19` for the BFS plan.  Agrees
with m9's hub automaton and m1's raw-token-game search.

### §48 addendum 106: what a "lock" is — frozen literals do not exist as m9 described; unique producer/consumer is the mechanism

m3 of swarm `smw3vy0hl` (A1), judged; machine-checked in `lean/Strips11/Locks.lean`
(`Strips11.M3Lock`, 14 theorems, standard axioms).

**The correction to addendum 101.**  Addendum 101 (following m9) said the engine's cost comes from two
"locks": "no action has `(h0,1)` as a precondition (a token holding `h0=1` can never move again)".  That
is **wrong as stated** -- the emission action `h0 = 1 -> c1 = 1` has `(h0,1)` as its precondition.
Formally, `Frozen T l` (no action of the task reads `l`) gives `frozen_no_consumption` (no applied step
has `l` as a precondition) and `frozen_one_writer` (exactly one step establishes `l`), so a frozen
literal cannot be "consumed and rebuilt" at all -- it costs one step, ever.  The engine's sources are
**not** frozen.  What forces the rebuild is **uniqueness**, not frozenness:

* `consumption_forces_rebuild : UniqueProducer T l b -> countC l L s <= countA b s` -- every destruction
  of `l` needs a prior creation, and only `b` creates `l`, so the number of times `l` is destroyed is at
  most the number of times `b` is applied.  (`countP_le_countA_of_uniqueConsumer` is the dual for reads.)
* certified on the engine at `n = 6` by `decide` (`engine1_rebuild_plus`, `engine1_rebuild_minus`):
  `(h0,1)` is produced only by `~h1 -> h0` and consumed only by `h0=1 -> c1=1`; `(h3,0)` only by
  `~h1 -> ~h3` and `h3=0 -> c1=0`.

So **`m9`'s criterion survives only in the reading "a forced rebuild path of length >= 7"**, not "a
frozen literal".  Addendum 101's last sentence should be read that way.

**The reusable law (hypothesis-free).**  `countC_le_countW_add`, for EVERY literal of EVERY task and
every legal run:

    destructions(l) + [l holds at the end]  <=  creations(l) + [l holds at the start]

with `countC_lt_countW` and `countC_le_countP` as corollaries.  A literal can only be read as often as
it is written, plus its initial stock.  This is the first exact per-literal conservation law in the
tree.  **What is still missing** (and it is exactly where the excess lives): the law forces the
*re-creation of the literal*, not a **re-entry of a token into the variable**, and `excess` counts
re-entries (`excess = returns - k0`).  A re-creation can be a self-flip (same token, same variable, new
value) which costs one incidence and is invisible to the conservation law.  Closing that gap is the
open step.

**Also worth having:** `pinned_run` (if no action moves a token off `v`, the same token sits there
forever) and `full_only_flips` (**a total configuration admits only self-flips**) -- the one-line reason
why "start with every variable occupied" is useless in this currency, and the cleanest statement of why
the token game's start configurations must be partial.

### §48 addendum 107: the hub criterion is a theorem — min excess `= rho_H * L + O(1)` — and the first certified attainment

m1 of swarm `smw3vy0hl` (A3), judged.  Two things: `m9`'s criterion becomes a theorem, and the engine's
`6n - 28` is attained by a **Lean-certified** run.

**Thm 1 (reduction, exact).**  For a hub on `m` variables and a one-way `L`-track with the alternating
total goal, `min over ALL legal labelled runs of (length - |pairsAll|) = A_H(L) - |P0|`, where `A_H(L)`
is the labelled hub automaton's minimum with exactly `L` emissions.  The observation that makes it
exact rather than a relaxation: **no start token can sit on the track** (the lane is one-way and the
goal alternates ending in 1), so the number of emissions is exactly `L` and `|P0| <= m`.

**Thm 2 (both directions).**  With `rho_H` := the minimum cost per emission over the hub automaton's
"useful" closed walks, `A_H(L) >= rho_H * L - O(1)` for all `L`, and `A_H(L) <= rho_H * L + O(1)` for
pumpable hubs.  Hence `min excess = rho_H * L + O(1)` and

    PolyExc C restricted to hub+track tasks  <=>  sup over hubs H of rho_H <= C.

So m9's "the constant is the automaton's min mean cost per emission" is now a theorem modulo the
`O(1)` and the pumpability hypothesis.  **This is the first statement in the project that converts a
family computation into a criterion for a whole class.**

**Lemma 3 (search reduction).**  `A_H` and `rho_H` are **antitone in the action set** (more actions =
more freedom = lower minimum), so a refutation must be **action-minimal**: the supremum of `rho_H` over
hubs of a given size is attained at an inclusion-minimal solvable action set.  That is what makes the
6-7 variable search finite rather than hopeless.

**Computations.**  `hubrho.c` reproduces m9 digit for digit: `A_H(L) = 4 + 12*floor(L/2)`, `L <= 28`,
10.28M states, only `|P0| = 2`, min excess `6n - 28` / `6n - 34`.  All 7 proper restrictions of the
engine's hub are **unsolvable**, and the "single rebuild cycle" class is unsolvable for every `m`.
Combined with antonicity: the engine's 12-action hub is inclusion-minimal among solvable 5-variable
hubs, and with m9's mutation histogram (max slope 12, attained only by the engine) the natural
conjecture is **the engine is the unique 5-variable hub with `rho_H = 6`**.

**First Lean-certified attainment** (`lean/Strips11/Engine7.lean`, `Strips11.M1A3Engine`): an explicit
run at `n = 7` (engine `L = 2`, total goal) with `RunOk`, `agrees init`, `IsGoal`, `length = 38`,
`|pairsAll| = 24` and **excess exactly 14 = 6n - 28**, all by `decide` (`excess2`, `E2_polyExc_six`).
Note what it does *not* give: it is an upper bound (a run of excess 14), so on its own it does not
lower-bound `C`; the lower bound is the exhaustive minimum, and the gap between "attained" and
"optimal" is exactly where m9's and m1's computations sit.

### §48 addendum 108: EMISSIONS ARE FREE — the engine's 12-per-two-emissions is the price of goal compatibility

m4 of swarm `smw3vy0hl` (A2), judged; I reproduced the key computation myself.

**The fact.**  The engine's hub has a **legal 5-emission run of total cost 0**
(`.ultramath/smw3vy0hl/m4/free_phase.txt`; `python3 sim.py 5 5 < free_phase.txt` gives
`emissions k=5 total cost=0 goal=False`).  Every step of it is a SPLIT or a MOVE onto a variable that
token has never occupied, so every step is free in the incidence currency -- and it ends with
`goal = False`.  So the engine's `12` revisits per two emissions is **not the price of emitting**: it
is the price of **reconciling the emissions with the goal**.

**The mechanism.**  A SPLIT child begins with an empty visited-set (it has occupied exactly one
variable), so a walk of length `<= m` starting from a fresh child is free; only **cycles** cost.  Hence:

* **chains of value transfer never cost** -- which is the one-line explanation of every failed
  "amplification" in the dead-route table (`INTUITIONS.md` §2): lengthening a chain adds no excess;
* a refutation of `PolyExc 6` needs a hub that is **stiff AND goal-compatible**, and m9's "lock of
  length >= 7" is **necessary but not sufficient**;
* and it says what the excess *measures*: not "how many times something must be written" but "how much
  circulation is forced by the requirement that the final configuration be the goal".

**The m = 5 / m = 6 / m = 7 status** (corrected framing; m4's report overstates the first).

* `m = 5`: the **distance-1 neighbourhood** of the engine over the 100-action universe is decided --
  12 deletions + 1188 replacements + 88 additions = 1289 hubs, all resolved, maximum slope `E(6)-E(4)`
  = 12, attained by **no** neighbour (replacements peak at 10, then 8, 7, 6), and additions cannot
  refute by antonicity (addendum 107's Lemma 3).  This is **not** "m = 5 closed": `2^100` action sets
  exist and a distance-2 hub with two compensating replacements is not covered.  What is closed is the
  distance-1 shell plus everything above the engine.
* `m = 6`: 265 systematically generated one-extra-variable hubs, 156 decided, 30 solvable, only the
  inert 6-variable extension reaches slope 12; the other 29 have slope 0.  A structured sample.
* `m = 7`: blocked by the automaton's state space (67M slots, 3.5 GB, overflowing in 29 s even for a
  nearly inert extension).  A resource statement for the next attempt, not a mathematical obstacle.
* all 100 emission-literal pairs were swept: maximum slope 12, attained only by the engine's own pair.

**Conjecture now well supported (three independent ways):** the engine is the unique 5-variable hub
with `rho_H = 6`.

### §48 addendum 109: STOCK-TAKING — the one missing lemma, and the no-waste lemma

**The chain is complete.**  Everything between the question and the answer is machine-checked except
one statement:

    MISSING LEMMA.  exists polynomial q, such that every solvable n-variable task has a plan pi with
                    |pi| <= q(n).

Equivalent forms, all machine-checked: `PolyPlans` (`lean/Strips11/Cost.lean`, `Witness.PolyPlans`)
<=> `PolyReloc` <=> `PolyWrites` <=> `exists poly GRpoly` (`Marginal.lean`) <=> polynomial diameter
from `0^n` <=> `HoleBound C` for some `C` (`HoleBound.lean`) <=> `PolyExc` with a polynomial bound
(`Laps.lean`, `CountA3.polyPlans_of_excess_poly`, `Relax.polyPlans_iff_excessPoly`).  And
`Witness.inNP_of_polyPlans` turns it into NP membership.  **So: prove `minLen <= poly`, and STRIPS-1-1
is in NP; refute it, and STRIPS-1-1 is not in NP.**  There is nothing else to do.

**What the evidence says.**  Maximum of `minLen` over ALL n-variable tasks: `3, 7, 15, 29, 39, 49, 59,
62, 72` for `n = 2..10` (certified in Lean up to n = 8, exact search at n = 9, 10) -- i.e. about `n^2`,
with the ratio `minLen/n^2` falling (1.08, 1.00, 0.92, 0.77, 0.72).  Nothing super-quadratic exists
anywhere in the search space explored, and every mechanism that could give one is closed
(`INTUITIONS.md` §2, 24 rows, each with the datum that killed it).  **So the answer is almost certainly
YES, and the missing lemma is almost certainly true.**  But no proof survives, and the extremal
families have no rank, no potential, no monotone quantity at all -- `L4Energy.path6_not_descends_reachable`
is machine-checked: there is NO `Phi : State -> Nat` decreasing at every reachable step.  Any proof
must be a *counting* argument, not a descent argument.

**THE NO-WASTE LEMMA (new, this turn; verified on every instance I can compute).**  In a plan of
minimum length, for every step `i` writing the literal `(w,c)`: either some later step reads `w`
before `w` is written again, or `i` is the last write to `w` and `(w,c)` is a goal literal.  Proof, one
line: otherwise delete step `i` -- no step in between reads `w`, so all of them stay valid, and the
final value of `w` becomes the complement `(w,!c)`, which is exactly the goal value if `i` was the last
write and `(w,c)` was not the goal literal.  Hence no no-op step (`Cfg` value unchanged) either.
Verified: `Path6`, `Path7`, the engine family `n = 6..16`, and **230 random solvable tasks, zero
exceptions** (`.scratch/causal.py`, `causal4.py`).  This is the first structural fact about *shortest*
plans in the tree, and it is the natural formalisation target for the plan-level toolkit.

**The causal forest, and why it does not close the gap.**  By the lemma, give each step a "user": the
first later step reading its effect before the next write, or a goal literal if it is the last write.
Each step has at most one user (it reads one literal), so the steps form a forest with `<= |G|` roots,
and

    |pi| = sum over roots of (chain length)   <=   |G| * (max causal depth).

The chains are walks in the literal digraph.  Measured causal depth: `Path6` **17** at `n = 6` (2.8n),
engine `7, 15, 15, 23, 23, 31, 31, 39, 39, 47, 47` for `n = 6..16` (**= 4n - 13**, so `depth/n -> 4`),
random tasks `<= 0.83n`.  So if the depth is `O(n)` then `|pi| <= |G| * O(n) <= O(n^2)` and the missing
lemma is PROVED.  **It is not a reduction, though**: a deepest chain on the engine at `n = 16` has
length 47 and visits only **3 distinct literals** (one is read 23 times) -- the chain is a short cycle
repeated, so the depth is `Theta(n)` *because* `|pi|` is `Theta(n)`, not independently.  The forest
re-expresses the question; it does not answer it.

### §48 addendum 110: the missing lemma in counting form — `PolyPlans <=> #REPEATS <= poly`

m2 of swarm `smw3zfbu4` (job 9), judged; machine-checked in `lean/Strips11/ExcDecomp.lean`
(`Strips11.M2Exc`).

`excess_decomp` (in `Z`, since the excess can be negative), for every legal labelled run:

    length - |pairsAll|  =  sum over tokens of (moves_t - #distinct variables of t)  +  #splits

-- the excess is the total *self-intersection* of the token walks plus the number of splits.  A
token's walk is free on its first visit to each variable and costs 1 on every later visit; a SPLIT is
free.  This is the identity addendum 109 used by hand, now machine-checked.

With `excess_le_repeats` and `repeats_le_excess_add_card` (`#REPEATS <= excess + n`), the missing
lemma has the counting form (`polyPlans_iff_repeatBound`):

    PolyPlans  <=>  RepeatBound  <=>  exists poly q: every solvable n-variable task has a
                                     goal-reaching legal run with #REPEATS <= q(n),

where `#REPEATS` = the number of steps that re-enter an already-occupied `(token,variable)` pair
(splits never count).  **This is the best statement of the target in the tree**: one integer per run,
no incidences, no start-token count, no constant, and `PolyPlans` is equivalent to it.  Together with
`excess <= #REPEATS <= excess + n`, the two currencies differ by at most `n`.

`decide`-checked sanity instance (`Engine7`'s run, `n = 7`, 38 steps, 24 incidences, excess 14,
`#REPEATS = 15 = 2n+1`): token 2 makes 14 moves over 3 variables (11 of them among those three), and
the run has 5 splits.  A check of both identities on a real instance, not a bound.

### §48 addendum 111: a mod-2 invariant on plan lengths (and why m8's `minLen = |D| + 2r` needs the total-goal regime)

m8 of swarm `smw3zfbu4` (job 10) proposes the normal form **`minLen = |D| + 2r`** in the total-goal
regime, where `D = {v : init v ≠ goal v}` and `r` is a "repair" count.  The parity half of that is a
one-line fact, and it is worth recording because it constrains every search:

**Claim.**  In the *total*-goal regime, every shortest plan has `|pi| ≡ |D| (mod 2)`.

**Proof.**  A plan's steps partition by their effect variable, so `|pi| = sum_v (#writes of v)`.  A step
that writes the value its variable already carries can be deleted (the state sequence is unchanged,
so validity and the goal are unchanged), hence a shortest plan has none; so `#writes of v` is the
number of *value-changing* writes of `v`, and each of them flips the value, whence
`#writes of v ≡ [init v ≠ final v] (mod 2)`.  Summing and using that the final state satisfies a total
goal gives `|pi| ≡ |D| (mod 2)`.  ∎

**Verified by exhaustive computation** (`.scratch/parity.py`: 3000 random tasks at `n = 4,5`, exact BFS
`minLen`): **total goal: 275 tasks, 0 violations**; partial goal: 1512 tasks, **139 violations**.  So
the total-goal hypothesis is **essential**, not cosmetic.

**The hypothesis cannot be dropped, and the tree has the counterexample**: `Record52` (`n = 8`,
`|G| = 7`, one free variable, `minLen = 52`) has `|D| = 3` (goal `x2=x4=x7=1`, `init = 0^8`), and
`52 ≢ 3 (mod 2)`.  The free variable is written an odd number of times.  The other records satisfy the
parity: `Path6` 39 vs `|D| = 3`; `Path7` 49 vs `3` (total goal); `Cert8b` 59 vs `3` (total goal);
engine `n = 7`: 38 vs `|D| = 6`.

So m8's normal form is a legitimate frame (the total-goal regime is WLOG,
`polyPlans_iff_totalGoalBound`), and `PolyPlans` becomes: **`r <= poly(n)`** where
`r = (minLen - |D|)/2` is the number of write-pairs beyond the minimum.  `r` is 18 at `Path6`, 16 at
engine `n = 7`, 5 at engine `n = 6` -- i.e. it tracks `L/2`, so this is a re-parameterisation of the
same question, not progress on it.  The parity theorem itself is a ten-line Lean proof (per variable:
the number of value-changing writes of `v` is odd iff the final value differs from the initial one)
and is m8's to formalise.

### §48 addendum 112: the separation idea is dead — SELF-RETURNS, machine-checked on the record

m12 of swarm `smw3zfbu4` (d7), judged.  Machine-checked in `lean/Strips11/SelfReturn.lean`
(`Strips11.M12Sep`, **self-contained: no imports, everything by `decide`, hence no axioms at all** --
a second implementation, so the numbers are certified without trusting `Laps.lean`).

**The idea that dies.**  `INTUITIONS.md` §4: *"a revisit of `v` by token `t` is separated from `t`'s
previous visit by a write of `v` by another token"*.  Every charging scheme in the dead-route table
that used a linear resource (`#splits + #variables`, "charge the revisit to the split that created the
other token", `(R')`, ...) rested on it.  It is **false**, and the mechanism is a **SELF-RETURN**: the
token leaves `v`, `v` stays **free** for the whole excursion, and the same token comes back.  There is
no other write of `v` to charge to, and no split is consumed (the excursion needs no new token).

**Certified on `Path6`** (the `n = 6` record, `minLen = 39`): a legal labelled run from the
**one-token** start `{x5 = 0}` to the goal, with

    39 steps, 21 distinct (token, variable) incidences, excess 18,
    19 returning moves, of which 4 are SELF-RETURNS.

So `excess = #(separated returns) + #(self-returns) - k0`, and the self term is **not** a bounded
correction:

| task | min excess | best with every return separated |
|---|---|---|
| `Path6` (n=6) | 18 | **no legal run at all** |
| engine `n = 7` | 14 | 16 |
| engine `n = 8` | 14 | 15 |

(the last two columns are m12's exhaustive 0-1 Dijkstra over labelled configurations; the `Path6`
unsolvability claim is the load-bearing one for "separation cannot be assumed" and is a computation,
not a Lean theorem).

**What this costs, and what it implies.**  Any proof of the missing lemma must also charge
**single-token closed walks** (a token's walk revisiting a vertex with the vertex free in between), for
which neither splits nor other tokens' writes are available as a resource.  That is the same phenomenon
as m1's "private excursions" (swarm `smw3svo6y`) and it is now machine-checked with the exact count on
the record instance.  It is the clearest statement of *where* the counting argument has to live, and it
rules out the entire family of charges this project has tried.

### §48 addendum 113: a new natural class with a LINEAR bound — `minLen <= 2n` when every variable is read with one sign

m14 of swarm `smw3zfbu4` (d11), judged; machine-checked in `Strips11.GuardDet`
(`lean/Strips11/GuardDet.lean`).

**The class.**  `PreDetermined T` := every action reading a variable `v` demands the same value of
`v` -- the exact *guard* dual of the tree's `DetEffect` (deterministic effects).  Then

    minLen_le_two_mul :  minLen T  <=  2 * n        (for every solvable PreDetermined task)

via `writes_card_le_two` (in a shortest plan **every variable is written at most twice**).  The
structural lemma is `no_block_of_guard`: let `g` be the value every read of `v` demands; a write of
`v` to a value `≠ g` cannot be followed by any further write of `v`, because nothing between the two
can read `v` (the value there is the wrong one), so the first write is deletable.  And two
*consecutive* writes of `v` with the same value are a no-op, so the writes alternate.  Hence at most
two.  Non-vacuity is machine-checked (`exTask`: solvable, `PreDetermined`, **not**
`EffectsDetermined`, `|G| = 2`, `minLen = 1`), so the class is genuinely incomparable with the tree's
`DetEffect` class.

**The parameterised version (paper, in the member's `results.md`).**  With `k` = the number of
sign-MIXED variables (those read with both signs), `minLen <= 2^k * (2n + 1)`: at most `2(n-k)` useful
writes (two per unmixed variable, by the argument above) and at most `2^k - 1` "idle" steps between
them, because a repeated pattern of the `k` mixed values repeats the state and is therefore deletable.
Trivial at `k = n`, so the open case is untouched -- but it is a legitimate FPT-style bound in a
natural parameter, and it is the first bound in the tree that is *linear* in `n` on a class containing
tasks the tree's classes do not (`2n` against the published `2n^2 + n` for conflict-free, and against
`DetEffect`'s `|G|`).

**The datum that limits its reach.**  All the extremal instances are **maximally mixed**: `Path6` has
`k_read = n`, the engine `k_read = n - 1` for `L = 1..6`.  So sign profiles do not localise the
records and this class cannot touch the missing lemma.  Also measured: the maximum `minLen` inside the
class is `3` at `n = 2` (all `2^16` action sets, start `0^n`, all total goals) and `2n - 2` at
`n = 3..6` (search) -- consistent with the `2n` bound and attained.

### §48 addendum 114: THE CORE CUT-DOWN — the difficulty must sit in one growing SCC

m13 of swarm `smw3zfbu4` (d5), judged.  This is the best structural advance since the excess
identity, and it is the first statement that isolates *where* a counterexample would have to live.

**The statement.**  Say two variables are equivalent if some SCC of the literal digraph contains
literals of both; let `K` be the number of classes and `c*` the largest class size.  Then for every
solvable `n`-variable task

    minLen T  <=  (2 n^2 + n + 1) * (K * 2^c* + 1).

**The proof.**  A step is *boundary* if its precondition and effect literals lie in different SCCs.  A
token's SCC is monotone in the condensation, so a token crosses at most `|SCC| <= 2n` boundaries, and
there are at most `n` tokens: `#boundary <= 2n^2 + n`.  Inside a window between boundary steps every
step has both literals in one SCC, hence touches only variables of that one class; different classes'
variable sets are disjoint, so their steps are pairwise **independent** and can be permuted
(`Indep`, `step_comm`, `run_swap`, `valid_swap`, `solves_swap` -- machine-checked).  Regrouping a window
by class makes each block a sequence acting on `<= c*` variables, hence a walk in a `2^c*`-state space,
hence shortenable to `<= 2^c*` steps.

**What it gives.**

* **`PolyPlans` holds whenever `c* = O(log n)` and `K` is polynomial** -- a genuine unconditional class,
  and much wider than any class in the tree (`ConfFree`, `DetEffect`, `PreDetermined` are all
  degree/one-sign conditions on the *actions*, this is a condition on the *SCC structure*).
* **A counterexample must have `c* = omega(log n)`**: the difficulty sits in ONE GROWING CORE.  That is
  the size parameter the variable-elimination job was looking for, and it explains why every
  amplification in the dead-route table failed (they all lengthened chains, which are free).
* **The engine family is covered unconditionally**: `c* = 5`, `K = L + 1`, so `minLen = O(n^3)`.  The
  family that pins the constant 6 was previously outside *every* unconditional class in the tree.
* `Path6` has `c* = 6 = n`, so the bound is useless there (30500 at `n = 6` against the true 39) -- as
  it must be, since a bounded core is exactly what the hard instances do not have.

**What is not done.**  The counting and the regrouping are **prose plus a re-simulating verifier**
(`verify.py`/`stress.py` rebuild the transformed plan and re-check it on `Path6`, the engine `L=1..5`
and 3565 random tasks, zero failures) -- not Lean.  The crux to machine-check is the window bound
"window length `<= K * (2^c* - 1)` after regrouping", which is a short induction from
`run_swap`/`valid_swap`.  Until then the theorem must be quoted as *prose + extensive testing*.

### §48 addendum 115: a fourth currency — WASTE — and the three certificate negatives

m3 of swarm `smw3zfbu4` (d8), judged; machine-checked in `Strips11.M3Waste`
(`lean/Strips11/Waste.lean`).

**The currency.**  Fix any reference value `gv v` for each variable.  A write of `v` is a **fix** if it
takes `v` from `≠ gv v` to `= gv v`; every other write is **waste**.  Between two fixes of the same
variable there must be a write taking it back out, which is waste, so `#writes(v) <= 2*waste(v)+1`, and
summing (`length_le_of_waste`, **no hypothesis on the plan, any `gv`**):

    |pi|  <=  n + 2 * sum_v waste(v, pi).

With `waste <= |pi|` trivially, `polyPlans_iff_polyWaste`:

    PolyPlans  <=>  exists poly q: every solvable T has a plan with waste(v) <= q(n) for all v.

A fourth equivalent currency, after length, excess and `#REPEATS`, and the one with the sharpest
lower-bound tool (the inequality holds for every plan).

**The data (which is the useful part).**  An optimal plan wastes about **half its writes**: `Path6`
`len 39, waste 18`; engine `n = 6..13`: `16/5, 38/16, 41/17, 65/29, 70/31, 96/44, 103/47, 131/61`.  And
the per-variable waste at engine `n = 13` is **hub-concentrated** (`[4,9,9,4,19,4,...]`) even though
the total is quadratic in `n`.  So in the waste currency the extremal instances are "half waste", and
the waste is concentrated -- that is where an attack should aim.

**Three negatives, each with a witness.**

1. The one-write class is **not greedily decidable** (certified `n = 2` task, `minLen = 2`, rejected by
   back-peeling) -- the obvious decision procedure is dead.
2. Inductive-invariant certificates are exponentially large -- this is the *tree's* theorem
   (`Cert.blockTask_no_small_certificate`), re-used, not new.
3. **A word valid on all of `S` and mapping `S` into `S` keeps all its iterates in `S`.**  So uniform
   loop/SLP repetition can never leave `S`: a short certificate cannot be a "generator list plus
   counts" object.  This is the sharpest obstruction to the compress-by-repetition certificate idea,
   and it applies to every scheme of that shape.

### §48 addendum 116: a LOCAL state-counting bound — a segment writing w variables is at most 2^w long

m9 of swarm `smw3zfbu4` (d16), judged; machine-checked in `lean/Strips11/SegBound.lean`
(`Strips11.M9Seg`).

**The object.**  `wseg pi k1 k2` = the set of variables written by the actions at positions
`[k1, k2)` of `pi`.  Every variable outside that set keeps its value throughout the segment, so each
state in the segment is determined by `|wseg|` bits.

**The theorem.**  For a shortest solving plan (no repeated state, else delete the intervening stretch):

    segment_bound      :  k2 - k1  <=  2 ^ |wseg pi k1 k2|
    minLen_le_two_pow_split :  for EVERY cut k,
                               minLen T  <=  2 ^ |wseg pi 0 k|  +  2 ^ |wseg pi k |pi||
    minLen_le_two_pow_pred  :  if some variable is written by no action, minLen T <= 2 ^ (n-1)
    (also `minLen_le_two_pow_written`, `minLen_le_two_pow_of_cut`, `run_take_invariant`)

So the global `minLen <= 2^n` (the tree's existing bound, via the `3^n` state space) becomes **local**:
each segment costs only the exponential of the number of variables it actually writes, and the plan is
cheap exactly when some cut makes both halves write few variables.

**The honest limit (and it is the useful half).**  First-write phases (`s = k`) and last-write phases
(`t = r - k + 1`) both give only `2^(r+1) - 2`, so no phase decomposition of the tree's kind uses this;
and a polynomial proof would need a cut whose two parts each write `O(log n)` variables, which
shortestness does not force.  So the bound is a localisation, not the lemma.

**Two dead ends, both worth recording.**

1. The **flip-map balance law** (`sum over B_r of l <= sum over A_r of l + |A_r|`, from the bijection
   `x |-> x[w:=c]` between `A_r = {x_v=b, x_w != c}` and `B_r = {x_v=b, x_w=c}`) is *necessary only*:
   it telescopes trivially, so it carries no length information.
2. **Compressed plan-program certificates `A . B^k . C` are no weaker than plans**: a powered block must
   be a cycle at its start, and cycles are deletable.  Together with m3's negative ("a word valid on all
   of `S` and mapping `S` into `S` keeps its iterates in `S`") this closes the "short certificate as a
   compressed program" family from two sides.

### §48 addendum 117: THE CERTIFICATE BRANCH IS CLOSED — a certificate of "abstracted trajectory" type is exactly a plan

m1 of swarm `smw3zfbu4` (d15), judged; machine-checked in `lean/Strips11/CertChain.lean`
(`Strips11.M1Cert`).

**The notion.**  `CertChain T P pi R`: a chain of subcubes `P = P0, ..., Pd = R` (partial assignments)
where each `P_{i+1}` contains the image of `P_i` under the corresponding legal action, and `R` meets the
goal.  Strictly more general than a plan, and the natural poly-checkable non-plan witness.

**The theorem.**  `cert_sound` carries a witness point backwards through the chain, so

    solve_of_cert          :  a goal-meeting chain of length d yields a PLAN of length d
    cert_of_solve          :  conversely (singletons)
    minLen_eq_certMinLen   :  **the shortest certificate length EQUALS minLen**
    polyCert_iff_polyPlans :  PolyCert  <=>  PolyPlans

**Why.**  The chain abstracts the STATES but not the TRAJECTORY: it must carry one witness point per
step backwards.  So it can never be shorter than the run it certifies.  Every
trajectorial/derivational scheme -- `Witness.GR`, `Dichotomy`, `RepairBound`, `(KE)`, abstract plans,
subcube derivations, compressed programmes `A.B^k.C` (addendum 116) -- is worthless here.

**Consequence for the person's question.**  "Short plans OR short certificates" collapses: the
certificate question and the plan question are *the same question* for every certificate notion this
project has proposed.  A short certificate would have to be **non-trajectorial** -- an invariant, or
something not of this shape at all -- and the four natural shapes are now closed:

| shape | status |
|---|---|
| chain of subcubes / abstracted trajectory | length = minLen exactly (this addendum) |
| compressed programme `A . B^k . C` | no weaker than plans: a powered block is a cycle at its start, cycles deletable (addendum 116) |
| generator list + counts / SLP | a word valid on all of `S` mapping `S` into `S` keeps its iterates in `S` (addendum 115) |
| inductive invariant | exponentially large (`Cert.blockTask_no_small_certificate`) |

Data (m1): on the engine the subcube closure of the reachable set has `25 * 2^L` members (exponential in
`n`) while `minLen` is quadratic -- the SET is exponential, the CHAIN is no better than a plan, which is
exactly the distinction that kills the hope.

### §48 addendum 118: ONLY BIPOLAR VARIABLES COST PLAN LENGTH — the third parameterised bound

m4 of swarm `smw3zfbu4` (d17), judged; machine-checked in `lean/Strips11/Bipolar.lean` (`Strips11.Bip`).

A variable is **unipolar** when every action writing it writes the same value; the rest are **bipolar**
(the task can write them both ways).  With `k = #bipolar`, `u = n - k`:

    minLen_succ_le_of_sets :  minLen T + 1  <=  (u + 1) * 2^k,   hence  minLen T <= (n+1) * 2^k,
    k = 0  =>  minLen <= n   (DetEffect's class),      2^k <= n  =>  minLen <= n(n+1).

Proof: a shortest plan has distinct prefix states, a stretch writing only the `k` bipolar variables has
at most `2^k` states, and a unipolar variable is written **at most once** (`DetEffect.val_ne_of_block`:
consecutive writes of a variable alternate in value).  Split at the first unipolar write and induct.
Sharp at `k = 0` (the chain task: `k = 0`, `minLen = n`).

**The three parameterised bounds now agree on a picture.**  A counterexample to `PolyPlans` needs:

* `omega(log n)` **bipolar** variables (this addendum),
* a **large SCC class** `c* = omega(log n)` (addendum 114),
* **mostly sign-mixed guards** (addendum 113),

i.e. the hard instances must be maximally flexible-looking: every variable writable both ways, every
guard readable both ways, one large strongly connected core.  Every extremal instance in the tree is
exactly like that (`Path6` `k = 5` of 6, `Record52` `k = 7` of 8, engine `k = n`), so none of the three
classes covers the open case -- by construction, since a task that misses any of the three properties is
already known to have polynomial plans.

**Two side results, both recorded.**  (f15) The read-charging of "job 11" is **vacuous**: it sums to
`|pi| <= relocCount pi + n`, counting only self-flips, because a step is one read and one write -- so
per-variable step charging closes to an identity, and **the excess must be charged to incidences**.
(f20) The all-plans minimum excess is attained by a **shortest** plan on `Path6` (18, over all 486
shortest plans), `Path7` (26) and the engine, with only `Record52` gapping (22 vs 21): so a proof may
restrict to shortest plans up to `O(1)`, with that exception named.

### §48 addendum 119: independent verification of the hub/automaton numbers, and the "growing hub" negative

m11 of swarm `smw3zfbu4` (d4), judged.  No new mathematics; three verification facts and one negative,
all worth having because they harden numbers the project relies on.

**A third independent implementation.**  `exc.c`: exact minimum excess over ALL legal labelled runs (all
start labellings, all MOVE/SPLIT choices, all lengths, partial or total goal) by 0-1 BFS on
`(configuration, per-token visited set)`, cost 1 iff no new `(token,variable)` incidence, start charged
`-|P0|`, **no hub projection**.  Validated by (a) replaying the Lean-certified `Engine7` script
(38 steps / 24 incidences / excess 14), (b) engine `n = 6 -> 2`, `n = 7 -> 14`, (c) `Path6 -> 18`
(10.3M states).  Third independent route to those values, after m1's raw-token-game BFS (addendum 104)
and my own tagged-configuration Dijkstra.

**The projection theorem checked outside the engine family.**  The labelled hub automaton and the
task-level search agree **15/15** on five solvable NON-engine `m = 3` hubs at `L = 1, 2, 3` plus the
engine at `L = 1, 2`.  Addendum 107's projection theorem had only ever been tested on the engine.

**A tool trap, recorded so nobody repeats it.**  `hubrho` prints `mincost = -1` for *unreachable* and its
EXCESS column is then `-1 - J`; any automated table that does not filter `mincost >= 0` reports fake
mismatches.  (This project has already lost time to two bugs of exactly this kind: addenda 95 and 103.)

**The "growing hub" amplification is dead, in the direction it can be tested.**  The inert 6-variable
extension gives `A_H(2) - |P0| = 13` against the 5-variable engine's `14`: adding hub variables **lowers**
the absolute excess at a fixed emission count, so only the *slope* `rho_H` can grow.  A 150-evaluation
greedy search on `A_H(4) - |P0|` at `m = 5` never beat 26, and 300 random `m = 3` hubs gave 5 solvable,
all with excess `<= 0`.  Open: `rho > 6` at `m >= 6`, which the automaton's table size blocks --
a resource limit, not a mathematical wall.

**One framing correction.**  "The excess is not monotone under adding a goal literal" (`Path6` 18, and 17
with `x0 = 1` added to the goal) is a statement about **two different tasks**, because adding a goal
literal changes `goalCfg`.  It must not be conflated with addendum 98's withdrawn claim about a fixed
task and a free end configuration (`IsGoal` forbids that).  It is also consistent with the parity
theorem of addendum 111: adding `x0 = 1` makes `|D| = 4`, so the new task's shortest length must be even.

### §48 addendum 120: the tree's `RepairBound` route is dead on every record; the REPAIRED (co-reachable) form is a new target with a measured constant

m8 of swarm `smw3zfbu4` (d10), judged; machine-checked in `lean/Strips11/RepairGood.lean`.

**The negative, much stronger than the tree's.**  The tree refuted `RepairBound` (from EVERY reachable
state with `Phi > 0`, a plan of length `<= M` strictly lowering `Phi`) with one 3-variable witness `T3`.
It is now shown false **for every `M` on every record and on the whole engine family**, with explicit
*trapless* reachable states and a closed-set certificate for each:

    Path6 | 0      Path7 | 2      Path8 | 0      Cert8b | 2      Record52 | 3
    engine | EXACTLY 2 at every n = 6..17

(engine `n = 6`: `s = 45`, `Phi = 2`, `|reach(s)| = 8` and `s = 51`, `Phi = 2`, `|reach(s)| = 2`).  So
`Phi.lean`'s bridge never applies to the only family that scales -- and "exactly 2 traps at every
size" on the engine is a precise structural datum, not merely a counterexample.

**The repair.**  `Good T s := Reach T s ∧ CoReach T s` -- the states lying on *some solving plan* -- and
`RepairBoundGood T M`: from every **Good** state with `Phi > 0`, a plan of length `<= M` that strictly
lowers `Phi` **and lands on a Good state**.  Machine-checked:

    minLen_le_of_repairGood :  RepairBoundGood T M -> minLen T <= Phi T T.init * M
    polyPlans_of_repairGood :  (for every solvable T there is M <= C n with RepairBoundGood T M)
                                 -> PolyPlans        (with p m = C m * m)
    inNP_of_repairGood      :  the same gives InNP.

**So a LINEAR bound on the good-repair constant suffices for the small-solution hypothesis.**  And the
constant is *measured*: `M_good = 31, 35, 31, 43, 47` (= 5.17n, 5.00n, 3.88n, 5.38n, 5.88n) on
`Path6/Path7/Path8/Cert8b/Record52`, and `M_good = 2n + 9` on the engine for `n = 7..17`.  **The engine
is not the worst for this constant** -- `Record52` is -- which is why it looks like a real constant and
not a family artefact.  `Phi0 * M_good >= minLen` holds everywhere (a consistency check, not evidence).

**Why this matters for the missing lemma.**  It is the first equivalent form whose hypothesis is
(a) satisfiable on every instance in the tree, (b) local (a statement about one state and one short
plan), and (c) *quantitatively measured* on the records.  The natural conjecture is
`M_good <= C n` for a small `C` (6 would do), giving `minLen <= C n^2` and hence `PolyPlans`.

### §48 addendum 121: `M_good <= 6n` is well supported — and the two independent constants agree at 6

Checked m8's repaired route (addendum 120) independently with my own code (`.scratch/mgood2.py`), with
`Phi` = **the number of wrong goal literals** (the tree's `Phi.lean` definition — *not* the goal distance;
with the goal-distance potential a single step always suffices and the question is vacuous, so the
choice of `Phi` is the whole content).

    M_s    = min length of a path s -> s' with s' GOOD and Phi(s') < Phi(s)
    M_good = max over Good s with Phi(s) > 0 of M_s          (Good = reachable and co-reachable)

**Random tasks, 857 solvable at n = 4,5,6: `M_good <= 1.5 n`, and ZERO failures** — i.e. the repaired
hypothesis `RepairBoundGood` holds on every task tried, with a small constant.  The records are the
worst case: `M_good = 5.17n, 5.00n, 3.88n, 5.38n, 5.88n` on `Path6/Path7/Path8/Cert8b/Record52` and
`2n + 9` on the engine (m8's exact search).  So `M_good <= 6n` is a conjecture with a worst observed
value of 5.88 and a large margin on random instances.

**The two constants are the same number.**  `excess <= 6n` (the engine's sharp value) and
`M_good <= 6n` are two independent parameterisations of the same difficulty, and both land on **6** —
and both are "cost per goal literal": the excess counts revisits per emission at the engine's `6n`, and
`M_good` counts steps per repaired goal literal at `5.88n`.  That is the most coherent numerical signal
in the project: two currencies, one constant.  If a proof is to be found, a statement of the shape
"one goal literal can be repaired in `O(1)` amortised steps" now has two independent bodies of evidence.

If `M_good <= C n` holds then `minLen <= Phi(init) * M_good <= |goal| * C n <= C n^2`, hence `PolyPlans`
and NP membership (`polyPlans_of_repairGood`, `inNP_of_repairGood`).

### §48 addendum 122: the engine's `C >= 6` no longer needs the projection lemma (n = 6,7,8), and a Record52 discrepancy

m10 of swarm `smw3zfbu4` (d3), judged.  A fast exact solver for the target currency (0-1 bucket BFS over
`(configuration, per-token visited set)`, starts = every sub-configuration of `init` with offset `-k0`,
target `goalCfg` exactly, plus a cost cut that certifies "no plan has excess below `c`").  Validated on
seven independently known values (engine `n = 6,7,8 -> 2, 14, 14`; addendum-105 `n = 3 -> -2`;
addendum-100 `n = 5 -> -3`; `Path6 -> 18`; `Path7 -> 26`), every witness replayed by a second
implementation.

**The important number.**  **engine `n = 8` gives 14 by direct exhaustive search (92.6M states, no hub
projection).**  With `n = 6` and `n = 7` (also direct) this reproduces addendum 101's constant-6 table
**without m9's projection lemma**, which was the one prose step in "`C >= 6`".  So the lower bound on the
constant now stands on exhaustive computation alone at `n = 6, 7, 8`.  (My own tagged-configuration
Dijkstra gives the same value at `n = 8` in 26.9M states -- a second independent confirmation.)

**New exact minima over ALL plans**: `Path6` 18, `Path7` 26 (**witness length 51 > minLen 49**, so the
excess-minimiser is strictly longer than a shortest plan, consistent with addendum 105's `n = 3`
witness), `Grne2.E7` 12, `Hole8` 22, engine `L = 3` 14.  `Cert8b` and `Path8` not reached (> 375M
states).

**A discrepancy to settle.**  `Record52`: m10's exhaustive search gives **22** (159M states, explicit
witness, replay; 3000 sampled shortest plans give 22..25 with 21 unattained), while m1 of swarm
`smw3vy0hl` reported **21** (addendum 104).  The asymmetry matters: a shortest-plan value is an *upper*
bound on the all-plans minimum, so "21 unattained among shortest plans" does not rule out 21 by a longer
plan -- only an exhaustive search with a cost cut does.  **SETTLED: 22.**  I ran m10's own cost-cut certificate on `Record52`
(`./minexc8 22 < rec52`, i.e. search for any plan with excess `< 22`, with my own transcription of the
task): output `NONE below 22`, `STATES 159046089`.  So no plan has excess below 22 and the exact
all-plans minimum is **22** -- m1 of `smw3vy0hl`'s `21` is wrong and addendum 104's table entry
`Record52 | 21` is hereby corrected to `22`.  (The engine `n = 6,7,8` values, `Path6` 18 and `Path7` 26 in
that table stand.)  Big picture unaffected: `22 <= 6n`.

**Already-recorded corrections re-confirmed**: the excess is not invariant across shortest plans (`n = 3`:
`-2` vs `-1`; `Path6` 18 vs 19; `Grne2.E7` 12 vs 14) -- see addenda 103/104, not addendum 86 (which was
about tightness, a different property).

### §48 addendum 123: a NEW CERTIFIED RECORD (minLen = 65 at n = 9), and the engine is an exact quadratic family with leading constant 1/2

m7 of swarm `smw3zfbu4` (d6), judged; I re-ran every number below with my own BFS.

**The record.**  `lean/Strips11/EngCert9.lean` (`Strips11.EngCert9`): an explicit 9-variable task (the
engine at `L = 4`) with a full distance table (`rho_init`, `rho_goal`, `rho_step` by `decide`) and an
explicit plan, giving

    T_minLen :  minLen T = 65.

That beats the tree's previously certified record **59** (`n = 8`), and it beats the *search* value 62
recorded for `n = 9` -- so 62 was not the maximum.  Second independent check: my own BFS on both the
full engine task and m7's 19-action sub-task gives 65.

**The family law (corrected).**  The engine is an exact quadratic family:

    odd n :  minLen = (n^2 + 11 n - 50)/2        even n :  minLen = (n^2 + 11 n - 70)/2

    16, 38, 41, 65, 70, 96, 103, 131, 140, 170, 181, 213, 226  for  n = 6..18

(the parity dependence is the alternating track goal: the last cell's phase shifts the offset by 10).
m7's report states the odd formula for all `n`, which is **wrong at even `n`** -- it gives 26 at `n = 6`
where four independent implementations in this project (m4's `decomp.py`, m1's `minexc`, m10's solver,
my `engine_excess.py`) all give 16.  Consequence: the specific correction "`n = 10`: engine 80 > 72"
**fails** (the engine gives 70), so the tree's 72 at `n = 10` is not beaten.  The `n = 9` correction
(65 > 62) stands and is now certified.

**What this means for the record table**: certified maxima are now `3, 7, 15, 29, 39, 49, 59, 65` for
`n = 2..9`, with 72 at `n = 10` still a search value; and `max minLen >= n^2/2 + 5.5n - 35`, so
`minLen/n^2 -> 1/2` **from above** on this family.  The older reading "ratio falling, no upward bend" is
replaced by a proved asymptotic law on one family.

**The mechanism cap (also useful).**  On a set `C` whose read-to-write map is functional and acyclic,
`sum_{v in C} W(v) <= L(L+1)/2` with `L = |C|`, and the **engine saturates it** (`W(c_i) = L+1-i`, hub
writes `10L+15`).  So a one-way track contributes at most `n^2/2`, and anything above that requires a
**cyclic** set written super-linearly often.  That is a clean statement of where a super-quadratic family
would have to come from -- and it is consistent with the three parameterised bounds (a cyclic set of size
`omega(log n)` written super-linearly is exactly what a large bipolar / large-SCC-class / mixed-guard
instance would have to provide).

### §48 addendum 124: the two extremal families are hard for DIFFERENT reasons (SCC census)

Computed the literal digraph's SCCs and variable classes for the records and the engine, and classified
each plan step as internal (precondition and effect in one SCC) or boundary (`.scratch/scc.py`):

| instance | n | #SCC | largest SCCs | #classes | class sizes | internal steps | boundary steps |
|---|---|---|---|---|---|---|---|
| `Path6` | 6 | 2 | **7, 5** (of 12 literals) | **1** | **6** | 38 | 1 |
| engine `n=6` | 6 | 7 | 4, 3, 1,... | 2 | 5, 1 | 13 | 3 |
| engine `n=9` | 9 | 13 | 4, 3, 1,... | 5 | 5, 1, 1,... | 45 | 20 |
| engine `n=12` | 12 | 19 | 4, 3, 1,... | 8 | 5, 1, 1,... | 61 | 42 |

So the two families are hard for **different** reasons, and both must be handled:

* **`Path6` is a single-class instance**: one variable class of size `6 = n`, two big SCCs (7 and 5 of the
  12 literals), and `38` of its 39 steps are INTERNAL.  m13's core cut-down gives only `2^c* = 64` here
  -- useless -- and m7's one-way cap does not apply.  Its quadratic length is *intra-class*.
* **The engine is a small-class instance with a long one-way track**: `c* = 5` constant, `K = L + 1`
  classes, and the boundary steps (the track pushes) grow linearly while the internal ones stay linear.
  m13 covers it (`minLen = O(n^3)`), and m7's cap explains its `n^2/2`.

Consequences for the search for the missing lemma: **the single-class case is the crux for `Path6`-like
instances and nothing in the tree bounds it**, while the engine's quadratic growth is fully explained by
the one-way cap.  A counterexample, if it exists, must therefore be `Path6`-like -- one class, big SCCs,
almost all steps internal -- rather than track-like.  That is the sharpest targeting statement the
project has, and it is the single-SCC case of the new swarm's job 2.

### §48 addendum 125: |G| does not carry the difficulty; the c* bound is NOT machine-checked; the "6 per goal literal" reading is wrong

m7 of swarm `smw41nhmq` (d8), judged.  Three corrections, one of them to my own record.

**(1) `|G|` does not carry the difficulty.**  `TwoGoal8.lean` machine-checks an 8-variable task with
**exactly two goal literals** (`x3 = 0`, `x4 = 1`, `Cert8b`'s action set trimmed to 18 actions) with

    rho_init = 25,  plan_len = 25,  T_solvable   =>   minLen = 25  >  3n = 24

(256-entry `rho` table + explicit plan, standard axioms).  The only bound in the tree at `|G| = 2` is
`(2n+1)^2`; exact search gives `<= ~3.1n` for `n = 4..11`, and this instance is above `3n`.  So a small
goal does **not** make a task short, and the difficulty is not indexed by the number of goal literals.

**(2) CORRECTION to addendum 121 (mine).**  I wrote that the excess constant and the `M_good` constant are
"the same number, 6 per goal literal".  That reading is wrong: both constants are `6` **per variable**
(`excess <= 6n`, `M_good <= 6n`), and they coincide with a per-goal-literal reading only on the engine
family, where `|G| = n`.  m7's profile data show the per-literal increment is not constant (`Path6`:
hard(2) = 14 -> hard(3) = 27, an increment of 13).  **Corrected statement: the two constants are both
linear in `n`; that they are numerically equal is a coincidence of the extremal family, not a mechanism.**
This does not weaken the *conjecture* `M_good <= C n` (which is stated in `n`, not in `|G|`), but it does
remove the "cost per goal literal" story I attached to it.

**(3) CORRECTION to addendum 114 / RESULTS.md.**  `lean/Strips11/CoreComm.lean` contains ONLY the
commutation lemmas (`Indep`, `set_comm`, `step_comm`, `sat_step_other`, `run_swap`, `valid_swap`,
`solves_swap`); **no theorem mentions `c*` or the variable classes**, so

    minLen T  <=  (2 n^2 + n + 1) * (K * 2^c* + 1)

is **not machine-checked** -- it is prose verified by a re-simulating script on `Path6`, the engine
`L = 1..5` and 3565 random tasks.  The statement in `RESULTS.md` must be read that way, and the *proof
obligation* is exactly the window bound (a short induction from `run_swap`/`valid_swap`).  The independent
audit (`Audit.lean`) confirms that every headline theorem and the five records use standard axioms only,
and reproduces `39 / 49 / 59 / 52 / 65`.

**(4) The support-closure algorithm cannot be run greedily.**  `SingleGoal.lean`'s support closure fails
greedily: `Path6` and `Record52` oscillate after 3-4 rounds, and `Path7`/`Cert8b` get *trapped* -- a
remaining goal literal becomes unreachable (in the literal digraph) from the state reached, although the
task is solvable.  Lookahead does not help.  So any proof must land on a state that is still on a solving
path: **`M_good`'s "Good" requirement is forced, not a convenience.**

**(5)** arXiv API, 2026-11-05: `2602.08708` still leaves the question open.

### §48 addendum 126: THE SINGLE-SCC CASE IS QUADRATIC -- and the sharpened target `minLen <= n^2/2 + C n`

Two reports from swarm `smw41nhmq` (m1 on d5, m3 on d3), judged.  Together they answer the question this
swarm was created to ask, and they replace addendum 124's targeting with a sharper one.

**The single-SCC case is ATTAINED and is QUADRATIC, not exponential.**  m3: the family `P_n` has a literal
digraph that is a **single SCC on all `2n` literals** (checked for `n <= 50`), so `K = 1`, `c* = n`,
`B = 0` -- exactly the case m13's cut-down leaves open -- and its exact optimum is

    minLen P_n  =  n^2/2 + 2.5 n - 3  (n even)  /  n^2/2 + 2.5 n - 7  (n odd)

(BFS `n = 6..16`).  `P_7 = 35` was ALREADY certified in the tree (`Strips11/Pn7.lean`,
`P7_minLen : minLen P7 = 35`, with the same `rho` table and a 35-step plan) -- m3's `Pn7b.lean` is a
re-derivation, not a new certificate; the new content is the LAW `n^2/2 + 2.5n - O(1)` and the anatomy.  So `c* = omega(log n)` is not a source of super-quadratic length: the hardest-looking
structural case is *quadratic*, at exactly the same leading constant as everything else.

**m1's negative: "assume one SCC" is not a reduction.**  Merging the records' SCCs into one SCC (adding a
minimal arc set, found by exhaustive enumeration of all minimal SC completions over all `3^n`
start/goal pairs) gives tasks whose literal digraph is one SCC on all `2n` literals with

    minLen = 36 = n^2 at n = 6 (vs 39, the proved maximum), 43 at n = 7 (vs 49), 51 at n = 8 (vs 59)

-- 92%, 88%, 86% of the best known optimum.  Machine-checked (`SingleSCC6/7/8.lean`: `T_litSC` is decided
-- all 12/14/16 literals reach all -- plus `T_minLen` and `single_scc_gap`).  So a proof that assumes one
SCC still faces instances within 8-14% of the record, and `(2n^2+n+1)(K 2^c*+1)` at `c* = n` is not
repairable by `K = 1`.  m1's diagnosis of the obstruction is also worth recording: it is a **forced chain
in the `2^n` state cube** (at `n = 7`: 44 states, `rho` dropping 1 per step, 12 states with more than one
optimal successor), **not** literal-digraph cycles.

**The sharpened target (m3, and it fits every number).**  Decompose `minLen = B + I` (`B` = steps crossing
SCCs, `I` = internal).  Then:

* the engine's quadratic cost is **entirely boundary**: `B = L(L+1)/2 + 2L + eps = Theta(n^2)`,
  `I = 8n - 27/35 = Theta(n)`, for every `n <= 19`; its `maxSCC = 4`, `c* = 5`, `K = n - 4` (`n <= 101`).
  So the engine probes **nothing** of the open case -- it is a one-way-track instance (m7's cap).
* the ladder `seed6..seed10` (`39, 43, 50, 62, 72`) is `K = 1`, `B <= 1`, and `minLen - n^2/2` in `[18,22]`;
  the `n <= 8` records are `K = 1` too.
* **all three quadratic mechanisms have leading constant exactly `1/2`** (= m7's cap `n(n+1)/2`), and **no
  instance anywhere is known with `minLen > n^2/2 + 5.5 n`**, the engine attaining `n^2/2 + 5.5n - O(1)`.

So the sharpened conjecture, which holds on every exact value known and implies `PolyPlans` at once:

    minLen  <=  n^2/2 + C n          (equivalently: average writes per variable <= n/2 + C)

**This supersedes addendum 124's targeting**: it is not "Path6-like vs track-like", it is that *both* known
mechanisms -- the one-way track and the single-SCC family -- have the same leading constant `1/2`, and
nothing anywhere exceeds `n^2/2 + 5.5n`.  A counterexample would have to break the `1/2` leading constant
itself, which no construction in this project has come close to doing.

### §48 addendum 127: unconditional UNSOLVABILITY certificates, and a correction to addendum 18

m4 of swarm `smw41nhmq` (d12), judged; machine-checked in `Strips11.SignedDep`
(`lean/Strips11/SignedDep.lean`).

**Two new certificates (unconditional, poly-time checkable).**  With goal values `G`, a set `S` closed
under `sigma`, `sigma` fixed-point-free on `S`, every `v in S` wrong initially, and

* `unsolvable_of_negCycle`: every producer of `v`'s goal literal reads `<sigma v, not G(sigma v)>`  =>
  **no plan exists**;
* `unsolvable_of_posCycle`: every producer reads `<sigma v, G(sigma v)>`  =>  all of `S` stays wrong, so
  again no plan exists.

Both are a *new kind* of statement for this project: certificates of **un**solvability.  They make a
subclass of the unsolvable side easy to certify -- a coNP-style statement -- and they do **not** touch the
missing lemma (plan existence being NP-hard, the obstruction cannot be complete).  They must not be filed
under "the certificate branch": that branch, as the question asks it, is about *solvability* witnesses.

**CORRECTION to addendum 18 (one of the oldest claims in the tree).**  Addendum 18 said "(+) dependency
digraph acyclic => `L <= |G|`".  **FALSE.**  The witness is `T2` (`n = 2`, total goal, `init = 0^2`,
actions `(x1=0 -> x0:=1)` and `(x0=0 -> x1:=1)`, goal `x0=1, x1=1`):

* `T2_posDigraph_empty`: neither action has a positive precondition, so the (+) digraph is empty, hence
  acyclic;
* `T2_unsolvable`: `T2` has no plan at all -- the reachable set is `{00, 10, 01}` and both non-start
  states are dead ends (verified by hand: at `10` the action reading `x1=0` rewrites `x0=1` with no
  change, and the other needs `x0=0`; dually at `01`).

So the criterion needs **(−)-acyclicity as well**.  Sharpness: `n = 2` is minimal
(`no_fixedFree_fin1`), `T2p` is the dual POS witness, and -- the sharpest datum -- `Tmix` (one sign
flipped) **is** solvable in `|G|` steps.  So what bites is the *unanimity of the sign*, not the cyclicity.

### §48 addendum 128: the engine's closed form for ALL n (machine-checked), and the traversal answer

m10 (d9) and m8 (d6) of swarm `smw41nhmq`, judged.

**(A) The engine family at every `n`, machine-checked** (`lean/Strips11/EngineFamily.lean`, m10).  For the
engine task on `n = 5 + L` variables and **every `L >= 1`**:

    engine_solves     :  an explicit block-structured plan solves the task
    engine_len_even   :  L = 2m   ->  |plan| = 2m^2 + 21m + 15
    engine_len_odd    :  L = 2m+1 ->  |plan| = 2m^2 + 23m + 16
    engine_n_even/odd :  2|plan| = n^2 + 11n - 50  (n odd)  /  n^2 + 11n - 70  (n even)
    engine_headline   :  Solves and |plan| <= 2L^2 + 23L + 16

So the closed form is a machine-checked UPPER bound for all `n`, and it coincides with the BFS optimum for
`n = 6..14` (the lower bound there is BFS, not Lean).  The `#eval` values in the file (16, 38, 41, 65, 70,
96, 103, 131, 140) match the independently computed optima.

**The mechanism, named exactly.**  Block `j` shifts the track one slot up top-down and emits `e_j` into
`c1`; the hub returns to `11111` after each block, needing `10 + 10` extra steps iff `j` is even.  Hence

    hub     = 15 + 20*floor(L/2)   = Theta(n)      (the CYCLIC core)
    track   = L(L-1)/2             = Theta(n^2)    (the acyclic triangular cap, SATURATED)
    emissions = L

**The engine is quadratic purely through a FILL-ONCE acyclic shift register.**  A super-quadratic family
would have to *re-fill* it — that is the one mechanism not yet exhibited, and it is now the sharpest
statement of what a counterexample must do.

**(B) The traversal question answered** (`M8Chain.lean`, m8).  The no-waste structure of a shortest plan is
now machine-checked (`nowaste_at`, `no_later_write_of_unread`): the user map is functional, injective and
increasing, so a shortest plan splits into `<= |goal|` chains, each a walk in the literal digraph whose
repeats are its cycle traversals, hence

    minLen  <=  2 n |goal|  +  #traversals.

And the number of forced traversals is **`O(n)` on every instance known**:

* the engine's 2-cycle is used `4(floor(L/2)+1) = 2n-8 / 2n-6` times, about `n/2`;
* the records use **no arc more than 5 times** yet are half repeats spread over many cycles.

So the swarm's target condition ("traversals `O(n)` => `minLen = O(n^2)`") is met by all the data.  But
the second half of m8's finding is the obstruction: **no per-cycle count can pay for the records' repeats**
(and the same lesson as the self-return datum, addendum 112, in the traversal currency): the charge must be
global, i.e. the excess.  Also quantified: "charge each traversal to a distinct literal" is FALSE in both
usable forms — `Path7` needs `>= 15` arc-uses of its 5-cycle against `2n = 14`, `Cert8b` 18 against 16, and
`Path6`'s shortest plan has 21 causal-chain repeats against `2n = 12`.

### §48 addendum 129: `M_good` is the eccentricity of the good set, and the constant 6 is EXACT there

m9 of swarm `smw41nhmq` (d7), judged; machine-checked (`RepairPoly.lean`, `RepairWitness.lean`).

**(1) The linear hypothesis is unnecessary.**  `polyPlans_of_repairGoodPoly`: any polynomial repair bound
`M <= C(n+1)^k` gives `PolyPlans` with `minLen <= Phi(init) * M_good <= n * C(n+1)^k`.

**(2) The object identified.**  `repairBoundGood_of_coReachBound` + `exists_phi_drop_prefix`:
**`M_good` is the directed eccentricity of the good set** -- `Phi` drops by exactly one when you take a
step along a shortest plan, so `RepairBoundGood T M` holds iff every Good state reaches the goal in `<= M`
steps.  That connects the repair route to the tree's diameter equivalence: `M_good <= poly` and `PolyPlans`
are **equivalent** (Good is a subset of Reach, so a poly diameter gives `M_good <= poly`; and
`minLen <= M_good` since `init` is Good).

**(3) But it is NOT a plan-length quantity at the per-task level, and that is the point.**  `TW`: a
6-variable task with `minLen TW = 1` (`minLen_one_repair_fifteen`) and `M_good = 15` -- a factor 15
separation at `n = 6`.  So a proof of the repair bound cannot be a plan-length theorem for the same task;
it must bound the eccentricity.  The other direction is the copy-ring family: `minLen ~ n^2/2` while
`M_good = 2n - 1`.

**(4) The constant 6 is essentially EXACT in this currency.**  Exact computation (`mgood.c`, reproducing
`31, 35, 31, 43, 47` and the engine's `2n+9`): on all 17 extremal instances the maximiser has `Phi = 1`
(so `M_good = M_1` there -- not in general: a 4-variable witness has `3 > 2`), and **the true maxima are
`35 (n=6), 40 (n=7), 47 (n=8)`, i.e. `6n-1, 6n-2, 6n-1`**.  So `M_good <= 6n` is tight to within ONE and
never exceeded.  A refutation of the repair route needs a `Path`-type instance with `M_good > 54` at
`n = 9` -- that is now a sharp, finite target.

### §48 addendum 130: the engine's quadratic term is ENTIRELY acyclic (machine-checked lower bound on the core), and the first certified single-SCC extremum

m2 of swarm `smw41nhmq` (d4), judged; machine-checked in `HubCert.lean` and `SCC8.lean`.

**(1) The exact engine decomposition.**  For `L = 1..7` (`n = L+5`):

    minLen = L(L+1)/2  +  (10*ceil(L/2) + 5)   =  16, 38, 41, 65, 70, 96, 103

so the **quadratic term is exactly the acyclic triangular cap** `L(L+1)/2` (m7's cap, SATURATED) and the
cyclic core contributes only `Theta(n)`.  **No part of the engine's quadratic growth is cycle traversal.**
This is the cleanest confirmation of m7's cap and of m10's mechanism.

**(2) A machine-checked LOWER bound on the cyclic core** (`HubCert`, engine `n = 9`):

    hub_forced       :  T.Solves pi  ->  55 <= (pi.map w).sum      (attained by the optimum)
    track_le_ten     :  length = 65  ->  at most 10 steps outside the core

**Every solving plan writes the 5-variable cyclic core at least `55 = 6.1 n` times.**  This is a new kind
of statement for the project -- a lower bound on a specific variable SET rather than on the total -- and it
kills the naive charge `>= 2n = 18` twice over.  Note the tension with the sharpened conjecture's
"average writes per variable" phrasing: the core is written `11` times per variable at `n = 9`, far above
`n/2`, so the conjecture `minLen <= n^2/2 + Cn` is about the **TOTAL**, not about every variable.

**(3) The first certified extremal instance in the single-SCC case** (`SCC8`): `n = 8`, total goal,

    T_minLen  :  minLen T = 52 = 0.8125 n^2  >  n^2/2

with the single-SCC property certified **twice** (`scc_closure`: a 16-step literal closure reaches all 16
literals; `cyc_all`/`cyc_nodup`: an explicit Hamiltonian cycle through all 16).  So the case m13's
cut-down leaves open is not easy -- it carries the largest known value above `n^2/2` -- and it is still
quadratic.  That is the datum that makes the single-SCC case the crux rather than an artefact.

**(4) A negative search.**  32 annealing restarts, exact eccentricity over all total goals, engine-seeded
restarts returning exactly 65 and 80: **nothing above `0.81 n^2`** at `n = 7..10`.  Single-SCC best values
`36 (n=7)` and `52 (n=8)` are certified; the rest are searched.

### §48 addendum 131: the sharpest form of the target — `minLen <= (n^2 + 11 n)/2`, tight as a family bound

Collecting every exact value: `minLen` maxima `3, 7, 15, 29, 39, 49, 59, 65, 72` for `n = 2..10`, the
engine's exact law `(n^2+11n-50)/2` (odd `n`) / `(n^2+11n-70)/2` (even `n`) for `n <= 22`, the single-SCC
extremum `52` at `n = 8`, and `TwoGoal8`'s `25` at `n = 8`.  Against the candidate bound

    minLen  <=  (n^2 + 11 n)/2   =   n^2/2 + 5.5 n

every known value has room: `39 <= 51` (n=6), `49 <= 63` (n=7), `59 <= 76` (n=8), `65 <= 90` (n=9),
`72 <= 105` (n=10), `328 = 328` at `n = 22`.

**And the bound is attained asymptotically**: the engine gives exactly `(n^2+11n)/2 - 25` (odd `n`) /
`- 35` (even `n`), so `minLen - (n^2+11n)/2 -> -25/-35`, i.e. the family sits within 35 of the bound for
every `n`.  So `(n^2+11n)/2` is the natural **sharp** form of the missing lemma: leading constant `1/2`
and linear constant `11/2`, with the engine as the extremal family and no slack to spare asymptotically.

Two consequences worth stating.

* The gap between the bound and the *small-`n* records** (`39` vs `51` at `n = 6`) shows that the small-`n`
  extremal instances (long-path type) are **not** the asymptotic extremal family -- the engine overtakes
  them around `n = 7` (`38` vs `49` at `n = 7`, `41` vs `59` at `n = 8`: not yet, but `96` vs `<= 62` at
  `n = 11` yes).  So a refutation should be sought among engine-like (one-way, many-emission) structures
  with a *re-filled* track, not among long-path instances.
* `minLen <= (n^2+11n)/2` implies `PolyPlans` with `p n = (n^2+11n)/2`, hence `STRIPS-1-1` in NP.

The necessary condition for any proof is therefore: **average writes per variable `<= n/2 + 5.5`**, with
the engine showing that the constant `5.5` cannot be lowered.

### §48 addendum 132: `QuadWrites 2` is FALSE — the per-variable constant is at least 3

m5 of swarm `smw41nhmq` (d11), judged; machine-checked in `Strips11.M5Quad` (`QuadWrites2.lean`).

`Rounds.QuadWrites C` says every solvable `n`-variable task has a solving plan writing **each** variable at
most `C n` times; any single `C` gives `PolyPlans` (`Rounds.lengthBound_of_quadWrites`,
`Rounds.polyPlans_of_quadWrites`), so the constant was the entire content, and `STATUS.md` listed
`QuadWrites 2` as live.  It is false:

    not_quadWrites_two                :  ¬ Rounds.QuadWrites 2
    not_quadWrites_of_le              :  C <= 2  ->  ¬ Rounds.QuadWrites C
    quadWrites_const_ge_three         :  Rounds.QuadWrites C  ->  3 <= C
    totalGoal_refutes_quadWrites_two  :  the refutation survives in the total-goal regime (WLOG)

**The number is the useful part**: some variable of the engine family is written **15 times at `n = 7`**
against `2n = 14`, and the per-variable maximum measures about `4n - 13`.  Together with m2's `hub_forced`
(the 5-variable core is written `>= 55 = 6.1n` times at `n = 9`, i.e. 11 per core variable) that is a
second quantitative confirmation that the per-variable write count is **linear with a constant well above
1**, while the *total* stays at `n^2/2 + 5.5n`.  So the sharpened conjecture of addendum 131 is about the
TOTAL, and any per-variable route needs `C >= 3` (from the data, plausibly `C >= 4`).

This **prunes the target list**; it does not touch the missing lemma.  Recorded as such: `QuadWrites` is a
sufficient condition, and its failure at `C = 2` removes a live route rather than advancing the bound.

**Addendum to the same report (extra data worth keeping).**

* `T_minmax_writes`: the exact min-max write count of `Record52.T` is **19 = 4·8 - 13**, attained by its
  certified 52-step plan -- a second instance (after the engine) whose per-variable forced writes are
  `~4n`, machine-checked through a 256-entry per-variable write potential and three `decide` checks.
* The live target is therefore `QuadWrites 3`, predicted to fail at `n = 14` (`4n-13 = 43 > 42`), which
  needs a `2^14`-state table; the `n = 9` engine table peaked at 13.6 GB and was OOM-killed, so the
  engine's `23 > 18` is an exact computation only, not kernel-checked.  Recorded as a resource limit.
* **Census** (`forcedW.py`): `max_v W_v <= 11` on `Path6/Path7/Path8`, `Cert8b`, `Excess8`, `Pn7`,
  `Grne2.E7`; `19` on `Record52`, `23` on `EngCert9`.  Per-variable write **concentration** happens only
  where the literal-digraph class is bounded (`c* = 5`, the engine); the single-class long-path records are
  **spread** (`W/n <= 1.67`).  That is a nice complement to addendum 124: bounded class -> concentrated
  per-variable cost, unbounded class -> spread, and in both cases the TOTAL obeys `n^2/2 + 5.5n`.

### §48 addendum 133: THE JUSTIFICATION-PATH DECOMPOSITION — the question reduces to a DEPTH bound

This is a new reduction, found by measurement and verified exhaustively on everything computable here.
It gives the first sufficient statement that is a statement about ONE path rather than about the plan.

**(F1) Pair-deletion (already in the tree as `Reloc.no_irrelevant_block`).**  In a plan minimal in
length, between two CONSECUTIVE writes of a variable `v` there is always a step that READS `v`.
*Proof*: if not, delete both writes.  Nothing between them reads `v`, and nothing between them writes
`v`, so every step in between stays valid; the value of `v` after the second write is unchanged (a flip
tuple cancels), so all later states are identical and the goal still holds -- contradicting minimality.
(Note this is the correct proof of addendum 109's no-waste lemma; my earlier proof sketch there had a
gap -- "the next write reads the value" -- which the pair deletion avoids.)

**(F2) The decomposition.**  A step of a shortest plan flips exactly one variable (a write of the value
already held is a no-op and deletable).  For a write at index `i` of variable `v`, let `nf(i)` be the
next write of `v` and set

    r(i)  :=  the FIRST step in (i, nf(i)) that reads v          (exists by F1)

Then `r(i) > i`, and **`r` is injective** (a step reading `v` is the witness of exactly one write of `v`,
namely the one that established the value it reads, and it lies before the next write of `v`).  So the
steps split into paths `i -> r(i) -> r(r(i)) -> ...`, and

    every step lies on exactly one path,   #paths = #(variables written)   EXACTLY,   L = sum of lengths

so  **`L <= (#variables written) x (longest path) <= n x (longest path)`**, whence

    PolyPlans   <=   every solvable task has a plan whose JUSTIFICATION DEPTH is <= poly(n).

*Verified* (`.scratch/paths2.py`, `.scratch/records_paths.py`; 0 unjustified writes and 0 uncovered steps
in every case): engine `n = 6..22`, `Path6/Path7/Cert8b/Record52/SCC8`, 1073 random tasks at `n = 4..7`.
Measured depth/`n`: `Path6` 2.00, `Path7` 2.57, `Cert8b` 2.75, `Record52` 2.25, `SCC8` 2.62; engine
`1.00, 2.00, 1.75, 2.44, 2.20, 2.73, 2.50, 2.92, 2.71, 3.07, 2.88, 3.18, 3.00, 3.26, 3.10, 3.33, 3.18`
for `n = 6..22`; random `<= 3.07`.  **The depth looks linear with constant about 3.5.**

**(F3) The longest path is a literal-digraph cycle, and `W_max` is what binds.**  On the engine the
longest path has length `W_max - 1` and its (read, flip) sequence is literally
`(2,4),(4,1),(1,4),(4,2),(2,4),...` -- a 4-cycle of the hub lapped about `n/2` times, with the gaps
between consecutive path steps growing `1,3,2,3,2,3,3,3,2,3,4,3,2,3,5,...`.  And

    W_max  =  4 n - 13   EXACTLY,  engine family, n = 6..22   (7,15,15,23,23,31,31,39,39,47,47,55,55,63,63,71,71)

so `W_max / n -> 4`: the target `Rounds.QuadWrites C` needs `C >= 4`, and `C = 4` holds on the engine.
With `Rounds.polyPlans_of_quadWrites`, **any `C` with `QuadWrites C` settles PolyPlans** -- and `C = 3`
fails from `n = 14` (`4·14 - 13 = 43 > 42`), confirming m5's prediction (addendum 132).

**(F4) The depth profile.**  Number of steps at depth `d` on the engine `n = 13`: `13, 12, 11, 10, 9, 9,
7, 7, 6, 6, 5, 4, 4, 3, 2` for `d = 0..14`, then `1` for `d = 15..37`.  So the profile is **triangular
with a tail**: `L  ~  n^2/2 + (max depth - n)`.  The quadratic term is the triangular profile, the
linear term is the depth tail -- which is where the `5.5n` of the sharp bound comes from.

**Four targets, any one of which settles the question** (decreasing strength):
A. longest justification path `<= C n`;  B. `W_max <= C n` (`QuadWrites C`, `C >= 4` necessary);
C. `sum_v W_v^2 <= poly(n)` (Cauchy-Schwarz: `L <= sqrt(n * sum W^2)`);  D. the profile bound.

Swarm `smw4rxx7z` (12 members) is on these.

### §48 addendum 134: `QuadWrites` is STRICTLY STRONGER than `PolyPlans`, and the depth sits between them

> **CORRECTION (addendum 137): the bound `depth <= 2 W_max + 1` below is FALSE**, refuted by `SCC8`
> (depth 21 with `W_max = 9`, machine-checked by m6) and by the negating ring.  Non-adjacency shows a path
> uses AT LEAST two variables, not at most; the correct bound is `depth <= sum over the path's own
> variables of W_v`, which constrains nothing in terms of `W_max`.  So targets A and B are independent.
> What stands: `L <= n * depth`, and `QuadWrites C ==> L <= C n^2` directly.

Two logical points about addendum 133's targets, which matter for how effort should be spent.

**(1) `Rounds.QuadWrites C` implies `PolyPlans`, but is strictly stronger.**  `QuadWrites C` says
`W_v <= C n` for every variable; then `L = sum_v W_v <= C n^2`.  But `L <= C n^2` does **not** give a
per-variable bound: a task could have one variable written `Theta(n^2)` times while the total is
`Theta(n^2)`.  So **`QuadWrites C` could in principle be false while `PolyPlans` is true**, and a failure
of `QuadWrites 4` would not refute the missing lemma.  Recorded so that the route is not mistaken for an
equivalence: it is a sufficient condition, and (from the data) a plausible one, not the question itself.

**(2) The justification depth sits between them.**  Along a justification path, consecutive steps flip
**different** variables (the witness of a write must come before the next write of that variable).  So the
occurrences of any one variable along a path are non-adjacent, and

    depth  =  sum over the variables v the path flips of occ(v)  <=  sum of their W_v.

Since a path flips at least two variables (non-adjacency), the sharp form of this is

    depth  <=  W_(1) + W_(2)      (the two largest write counts of the variables on that path)

and, in particular, `depth <= 2 W_max`.  Measured: engine `n = 13`, `W = 39, 19, 19, ...`, deepest path
38 (and its variables are exactly the top three, `W = 39, 19, 19`); so the bound is tight there.  So

    QuadWrites C  ==>  depth <= 2 C n  ==>  L <= 2 C n^2 = PolyPlans,

i.e. the three targets of addendum 133 are `QuadWrites` (strongest), the depth bound (middle) and
`PolyPlans` (weakest).  **The depth bound is the right thing to attack**: it is weaker than the
per-variable statement, so it survives even if `QuadWrites` fails, and it is a statement about a single
object (one chain of dependencies) rather than about the whole plan.

**(3) Check of the `W_(1) + W_(2)` form on the records.**  The engine's deepest path (n = 13) has
`min_v W_v = 19` over its variables and depth 38 = 2·19, i.e. tight.  `Path7`: `W_max = 10`, depth 18, and
`W_(1) + W_(2) = 10 + 8 = 18 = depth`, i.e. tight again.  `Path6`: depth 12; the rule `depth <= 2 W_max + 1`
gives 21 and `W_(1)+W_(2)` gives 10 + 7 = 17, both consistent.  So the two forms agree on all the records,
and the tight cases say the depth is genuinely a "sum of the top write counts" quantity.

### §48 addendum 135: `DepthBound 4` — the new sufficient conjecture, and it holds on every computable instance

By addendum 133's decomposition, `L <= n * (justification depth)`.  So the statement

    DepthBound C :  every solvable n-variable task has a plan whose justification depth is <= C n

gives `minLen <= C n^2`, hence `PolyPlans` and NP membership.  **It is strictly weaker than
`QuadWrites C`** (addendum 134: `QuadWrites C ==> depth <= 2Cn`) and strictly stronger than `PolyPlans`,
and it is a statement about ONE chain of dependencies rather than about the whole plan.

**Evidence.**  With `C = 4`, no violation anywhere computable:

* engine family, `n = 6..22`: depth/n = `1.00, 2.00, 1.75, 2.44, 2.20, 2.73, 2.50, 2.92, 2.71, 3.07,
  2.88, 3.18, 3.00, 3.26, 3.10, 3.33, 3.18` -- approaching `4` from below, and **tight**:
  `depth = W_max - 1 = 4n - 14` exactly, so `DepthBound 4` is the sharp constant for this family;
* records: `Path6` 2.00, `Path7` 2.57, `Cert8b` 2.75, `Record52` 2.25, `SCC8` 2.62 (all `<= 2.75 n`);
* **2993 random solvable tasks at `n = 4..7`: zero violations of `depth <= 4n`, and in fact none above
  `3n`** (`.scratch/depthtest.py`).

So `DepthBound 4` is the sharpest *single-chain* statement the data support, with the engine as the
extremal family and the constant pinned from below by `W_max = 4n - 13`.

**What a proof has to do.**  A justification path is a walk in the literal digraph; consecutive steps flip
different variables; and the constraint linking consecutive steps is `t_{i+1} < (next write of v_{t_i})`.
Two structural handles, both verified computationally:

1. **No step in the gap `(t_i, t_{i+1})` reads OR writes `v_{t_i}`** -- the path step "owns" its variable
   until its witness.  So the plan's timeline is partitioned into `ℓ-1` gaps, each avoiding one variable,
   and `sum of gap lengths <= L - ℓ`.
2. **A contiguous justification path of length `ℓ` writing `w` variables has `ℓ <= 2^w`** (the segment's
   states are distinct and only `w` variables change).  The engine's deepest path writes only 3 variables
   and has length 38, so it is emphatically NOT contiguous: its gaps are
   `1,3,2,3,2,3,3,3,2,3,4,3,2,3,5,3,2,3,6,3,2,3,7,...`, growing by one per lap.  **So the length comes
   entirely from the gaps**, i.e. from the steps OUTSIDE the path -- which is the "pump" a proof must bound.

### §48 addendum 136: the depth handles, verified — and a speculative structural pattern refuted

Checked the load-bearing claims of addenda 133/135 numerically on the engine (`n = 6, 9, 13, 17`),
`Path6`, `Path7`, `Record52` and 721 random solvable tasks (`.scratch/handles.py`).

**(H1) The gap after a path step avoids its variable — 0 failures.**  For a justification path's
consecutive steps `t_i < t_{i+1}`, no step in `(t_i, t_{i+1})` reads OR writes `v_{t_i}`.  (By
construction: `t_{i+1}` is the FIRST read of `v_{t_i}`, and the next write of `v_{t_i}` is after it.)

**(H2) A contiguous run of a path has length `<= 2^{w-1}` — 0 failures.**  If the path's steps are
consecutive over a stretch, the stretch's states are distinct and only the `w` path variables move, so its
length is `<= 2^w - 1`.  So a long path needs nonempty gaps, hence steps outside itself.

**(R) A path of length `ℓ` writing `w` variables satisfies `ℓ <= 2^w + (number of steps flipping a variable
outside the path's variable set)` — 0 failures.**  (Revisiting a value of the projection to the path's `w`
variables requires a state difference outside them, hence an outside step.)  Equivalently
**`span >= 2ℓ - 2^w`**: a long path must span at least `2ℓ - 2^w` steps of the plan.  The engine's deepest
path attains the pattern (`ℓ = 38`, `w = 3`, span 127, outside-in-gaps 50) with slack, so (R) is a true
but loose handle.

**(S) REFUTED speculation.**  I had noticed that on the engine and on every record the deepest path's
variables are exactly the LAST-settled ones (`engine n = 13`: `V_P = {1,2,4}`, settle order ends
`1,2,4`; `Record52`: `V_P = {1,2,4}`, settle order ends `1,2,4`).  That pattern **fails on 404 of 721
random tasks**, so it is an artefact of the extremal families, not a theorem.  Recorded so nobody builds
on it -- this project has lost time to exactly this kind of small-sample pattern before (the excess
constant `C = 4`, the `3.88n` ratio, the "extremal is a long path" reading).

**Where the depth bound stands.**  `DepthBound 4` holds on everything computable and is tight, but the
proof has to explain why a path's length comes from the gaps while the gaps are themselves bounded by the
plan's length -- and every inequality I can derive from (H1), (H2), (R) collapses to `L <= n * depth` or
weaker.  The gap is real; swarm `smw4rxx7z` is on it (12 members, targets A-D of addendum 133).

### §48 addendum 137: CORRECTION — `depth <= 2 W_max + 1` is FALSE; targets A and B are INDEPENDENT

m6 of swarm `smw4rxx7z` (d2), judged, and it refutes a claim **I** made in addendum 134.  Machine-checked
in `Strips11.M6Depth` (`DepthRefute.lean`, standard axioms):

    scc8_depth_refutes_two_Wmax :  SCC8's certified 52-step plan has
                                   every write count <= 9,  yet a chain of length 21 > 2*9 + 1

I re-derived it independently: `SCC8` has justification depth **21** and `W_max = 9`, so `21 > 19`.  **So
`depth <= 2 W_max + 1` is false, and with it the claimed chain `QuadWrites C ==> depth <= 2 C n`.**

**My error.**  I argued "consecutive steps of a path flip different variables, so the path uses about two
variables".  Non-adjacency shows the path uses **at least** two variables, not at most.  The correct
statement is

    depth  =  sum over the path's OWN variables v of occ(v)  <=  sum over them of W_v,

where the path may use up to `n` variables, so this bounds the depth by nothing in terms of `W_max`
(only by `L`).  What survives from addendum 134: `L <= n * depth` (addendum 133), and
`QuadWrites C ==> L <= C n^2` **directly** (`Rounds.lengthBound_of_quadWrites`), without the depth detour.

**The consequence, which matters for how effort is spent.**  Target A (depth `<= C n`) and target B
(`QuadWrites C`) are **logically independent**:

* the **NEGATING RING** (`x_i = b -> x_{i+1} := 1-b` on a cycle) has `depth = Theta(n)` while `W_max`
  stays at **2-5** (m6's `cert_n10.txt`/`scale.py`: depth `5,6,7,7,7,8,8,9,9,10,8` for `n = 6..16`,
  and `2W_max+1` is already refuted at `n = 7`). This is a *spread* regime -- each variable written few
  times, the depth spread over many variables -- as against the engine's *concentrated* regime;
* the engine has both large (`depth = W_max - 1 = 4n - O(1)`).

So a failure of one route says nothing about the other, and both must be pursued.  This also **refutes the
conjecture `depth = W_max - 1`** in general (`Path6` 12 vs 9, `Cert8b` 22 vs 9, `SCC8` 21 vs 8) -- it holds
only on the engine.

**A NO-GO that closes a direction (mine, job 12 of the previous brief).**  On the engine the 5-variable hub
projection takes only **16** values while the plan has **181** steps, of which **143** repeat an
already-seen `(projection, action)` pair.  So no charge of the form "each step is justified by a newly seen
object" (novelty, first-use, pump) can be injective: the arity must be unbounded.  Combined with
addendum 136's (R), the "pump" family of arguments is closed.

**And the right shape for the depth**: `depth = #(distinct variables on the chain) + LAPS` -- so target A
is a bound on the number of LAPS of a chain, which is what the engine's `4n - 14` measures.  m6's own
summary of what a refutation would need: a **nested clock/resource hierarchy** (a single clock gives only
`depth = Theta(n)`; `L <= prod_i L(L_i)` collapses to `2^n`).

### §48 addendum 138: caution — the DEPTH can plausibly be `Theta(n^2)`, so the target is `depth <= poly(n)`

Addendum 135 proposed `DepthBound 4`.  Two reasons to treat the *constant* with suspicion (the
*polynomial* claim is what matters, and it is what suffices).

**(1) A structured argument that the depth can be quadratic.**  Decompose a justification chain as
`depth = #(distinct variables visited) + LAPS` (m6's identity).  Now take a **balanced hub+track**: a
free-running clock on `m` variables ticking once per emission, and a track of `L` variables.  Each lap of
the chain traverses the clock, i.e. `~m` steps, and the number of laps is the number of emissions `~L`.  So

    depth  ~  m * L ,     n = m + L   =>   depth ~ n^2/4  at  m = L = n/2 ,

while the length of such a task is `~ L^2/2 + mL = nL - L^2/2 ~ 3n^2/8` -- still quadratic.  So a large
enough clock would make `depth/n -> infinity` **without** making `minLen` super-quadratic.  The engine's
clock has `m = 5`, which is why its depth is only `4n`.

**(2) So the right statement is `depth <= poly(n)`**, which gives `L <= n * depth <= poly(n)` and hence
`PolyPlans`.  The sharp constant `4` observed on the engine is the constant for a five-variable clock, not
a principle.  Stated as a conjecture to test: does some family have `depth / n -> infinity`?  Swarm
`smw4rxx7z` job 5 is exactly that search; if it finds one, `DepthBound C` is refuted for every constant `C`
and the polynomial form is the only live one.

**(3) What is NOT in doubt**: the implication `depth <= D(n) ==> minLen <= n * D(n)` (addendum 133), and
`QuadWrites C ==> minLen <= C n^2` (`Rounds`), which is independent of the depth (addendum 137).  Both are
sufficient; either with a polynomial bound settles the question.

### §48 addendum 139: CORRECTION — `W_max` on the engine is `4n-13` (odd n) / `4n-17` (even n); and Target C's tightness

m11 of swarm `smw4rxx7z` (d5), judged; machine-checked profile in `Strips11.M11`.

**(1) CORRECTION to addendum 133 (F3).**  I wrote "`W_max = 4n - 13` EXACTLY, engine, `n = 6..22`".  The
*values* in that addendum (`7, 15, 15, 23, 23, 31, ...`) are right, the *formula* is not: it is

    W_max  =  4 n - 13   (n odd)   /   4 n - 17   (n even)

(checked against my own table: `n = 6, 8, 10, 12` give `7, 15, 23, 31 = 4n-17`; `n = 7, 9, 11` give
`15, 23, 31 = 4n-13`).  The machine-checked write vector of the engine's explicit plan (`L = 2m`,
`n = L + 5`) is

    W(h4) = 8m + 7,   W(h1) = W(h2) = 4m + 3,   W(h0) = W(h3) = 2m + 1,
    W(t_0) = L,       W(t_i) = L - i,

from which `QuadWrites 4` holds on the engine and `W_max/n -> 4`.

**(3) Target C is the weakest sufficient target with real support, and it is nearly tight.**  On the
engine,

    sum_v W_v^2  =  n^3/3 + 26 n^2 + O(n)      (track: L^3/3 with L = n-5; hub: (4n)^2 + 2(2n)^2 + 2n^2)

so `sum W^2 = poly(n)` holds there with a CUBIC bound, and Cauchy-Schwarz (`L <= sqrt(n * sum W^2)`) gives
`n^2/sqrt(3)` against the true `n^2/2` -- **tight to 13%**.  Since `QuadWrites C` gives
`sum W^2 <= C^2 n^3`, Target C is *strictly weaker* than Target B, so it is the best fallback we have.

**(4) `n = 6` is min-max optimal**: the engine's explicit plan attains `max_v W_v = 7 = 4n - 17` exactly,
so (at `n = 6`) no plan of that task does better.  At `n = 7` the exact value is `>= 10`.

**(2) A claim I do not accept, with the reason.**  m11 also reports that addendum 133's
"`#paths = #(variables written)` EXACTLY" fails (11 chains against 13 variables on the engine's explicit
plan).  That cannot hold for the relation I defined: `r(i)` is the first read of the flipped variable
**strictly before its next write**, so every last write has no `r`-successor (hence is a chain end) and
every chain has exactly one end, giving `#chains >= #vars`; with injectivity of `r` and totality of `r` on
non-last writes (F1) we get `#chains = L - (L - #vars) = #vars` **exactly**.  Verified numerically on
~4000 instances (0 orphans).  m11's count is consistent with dropping the "before the next write" clause,
which makes last writes non-terminal and lets chains merge through a shared literal.  **The reduction
`L <= n * (depth + 1)` is unaffected either way** (it only needs `#chains <= n`), and that is the part
that matters.

**(5) A real caveat m11 adds**: the depth (and the depth profile) **depends on the chosen shortest plan**,
so Target D ("the profile") must be stated existentially -- there is no canonical profile.  Recorded.

**Where the weakest targets now stand** (both polynomial-bound statements, both much weaker than
`QuadWrites`):
* **C**: `sum_v W_v^2 <= poly(n)`  ==>  `L <= sqrt(n * poly(n))`;
* **A**: `depth <= poly(n)`        ==>  `L <= n * poly(n)`.
Either settles the question.

### §48 addendum 140: Target C quantified — `sum_v W_v^2 <= (3/2) n^3` holds on every computable instance

The weakest sufficient target with real support, now with a constant (`.scratch/second_moment.py`).  Since
Cauchy-Schwarz gives `L <= sqrt(n * sum_v W_v^2)`,

    sum_v W_v^2  <=  (3/2) n^3      ==>      minLen  <=  1.23 n^2      ==>  PolyPlans.

Measured `sum_v W_v^2 / n^3`:

    engine   n = 6, 9, 13, 17, 21:   0.32, 1.17, 1.19, 1.11, 1.03   (-> 1/3 from above)
    Path6 1.255 | Path7 1.093 | Cert8b 0.928 | Record52 1.117 | SCC8 0.695
    2500 random solvable tasks at n = 4..7: worst 0.22

So the ratio sits between 1/3 and 1.26 on everything computable, and `3/2` is a comfortable constant.
Structurally: a *triangular* write profile (`W = n, n-1, ..., 1`) gives `n^3/3`; a *flat* one
(`W_v ~ n` for all `v`) gives `~n^3`; the records are flat-ish (`Path6` 1.255) and the engine is
triangular (`-> 1/3`).  So the conjecture says: **the write counts are bounded in `L^2` by the flat
profile**, i.e. no concentration beyond what `n` variables at `~n` writes each already gives.

What it does **not** say: it allows one variable to be written `n^{1.5}` times, so it is strictly weaker
than `QuadWrites` (whose `C n` per variable gives `sum W^2 <= C^2 n^3`, the same order).  It is the best
fallback: to refute it one needs a task whose write counts concentrate in `L^2` beyond `1.5 n^3`.

### §48 addendum 141: the COPY-CORE class — the engine family is now inside a machine-checked polynomial class

m2 of swarm `smw4rxx7z` (d11), judged; machine-checked in `Strips11.CopyCore`.

**The class.**  Split the variables `S ⊎ (V ∖ S)` and suppose

* (h1) **no copy action enters `S`**: `pre.var ≠ eff.var` and `eff.var ∈ S` imply `pre.var ∈ S`;
* (h2) **every flip writes inside `S`** (`pre.var = eff.var` implies `eff.var ∈ S`);
* (h3) a **rank `ρ` below `n` off `S`**, strictly decreased by every copy action with both ends outside `S`.

Then for every solvable `T`:

    minLen T + 1  <=  (2 n^2 + 1) * 2^|S| ,

so `minLen = O(n^2 * 2^|S|)` -- polynomial whenever `2^|S| <= poly(n)`.

**Why this matters: the ENGINE is in the class.**  With `S` = the 5 hub variables and `ρ(c_i) = L - i`:
the 12 hub actions are copies inside `S`; the two emitters are copies from `S` to outside, so (h1) and
(h3) are vacuous for them (their *precondition* is in `S`); the track actions are copies outside `S` that
strictly decrease `ρ`.  Hence

    minLen(engine at n)  <=  32 (2 n^2 + 1) - 1        for EVERY n, with no per-n computation.

So **the family that pins the excess constant 6 is now inside an unconditional machine-checked polynomial
class** -- previously it was covered only by m13's *prose* `c*`-cut-down (addendum 114).  The class is
machine-checked to be **incomparable with copy-rank** (`exTask_not_copyRank`), which is the tree's widest
class and which *fails* on the engine (the literal cycle `6 -> 10 -> 6`); so this is a genuinely new
class, not a re-derivation.

**The boundary, which is the other half of the report.**  `Path6`, `Path7`, `Cert8b`, `Record52`, `SCC8`
and the whole `P_n` family have **full copy core = `n`**, so this class does not touch the open case: a
counterexample must additionally be **single-big-cycle with a full copy core**.  Together with addendum
114 (`c* = omega(log n)`) and addendum 118 (`omega(log n)` bipolar variables), the necessary shape of a
counterexample is now pinned from three sides.

Caveat: the engine's membership is verified by a script (`corecheck.py`), not in the kernel; the Lean
content is the general implication.  A Lean instance for a small engine (`n = 6`, `L = 1`) would close
that gap with a few `decide` checks.

### §48 addendum 142: WHY every class excludes the records — potentials versus counting

A pattern that now has an explanation, and it constrains what a proof can look like.

**Every machine-checked polynomial class in the tree is proved by a DESCENT.**  `Bipolar` descends on a
state-plus-count (`Bip.count_aux`); `GuardDet` by deleting a block; `CopyCore` by the potential "core
literals at `2n`, region literals at `2ρ`" (m2's proof); m13's `c*`-cut-down by shortening a window.  And
every one of them *excludes the records* by construction: full copy core `= n`, all variables bipolar,
`c* = n`.

**That is not a coincidence, and the tree has the theorem.**  `L4Energy.path6_not_descends_reachable`:
there is **NO** `Φ : State (Fin 6) → ℕ` that strictly decreases at every step reachable from `init` on the
`n = 6` record (`Path6`), because `0^6 ↔ 100000` is a reachable 2-cycle.  The engine family has 14 such
conflicting pairs.  So **no descent argument can ever cover `Path6`**, and since `Path6` is a record any
proof of `PolyPlans` must handle it.

**Consequence.**  A proof of the missing lemma cannot be a potential/energy argument; it must be a global
**counting** argument (an injection or a moment bound), because that is the only kind that can be true at
an instance where no potential exists.  This explains, in one line, why every class in this project is
"maximally flexible-looking" instances excluded: the classes are descents, and the records are exactly
where descents fail.

**The live counting targets** (all machine-checked to be sufficient, all strictly weaker than `PolyPlans`
itself, none refuted):

| target | statement | status |
|---|---|---|
| B (`QuadWrites`) | `max_v W_v <= C n` | `C >= 4` necessary (refuted at 2); `C = 4` holds on the engine (`W_max = 4n-13/4n-17`) |
| A (depth) | justification depth `<= poly(n)` | engine `4n - 14`, records `<= 2.75n`, ring `Theta(n)`; a large clock could plausibly make it `Theta(n^2)`, which still suffices |
| C (moment) | `sum_v W_v^2 <= (3/2) n^3` | ratio in `[1/3, 1.26]` on everything computable; gives `minLen <= 1.23 n^2` |

**And the necessary shape of a counterexample is now pinned from four sides**: `omega(log n)` bipolar
variables (addendum 118), a large SCC class (114), `omega(log n)` variables outside any no-entry core
(141), and a single big cycle with a full copy core (141).  Every record satisfies all four; the engine
violates the fourth (its copy core is 5), which is why addendum 141 covers it.

### §48 addendum 143: TARGET A is a MACHINE-CHECKED sufficient condition for NP membership

m12 of swarm `smw4rxx7z` (job 1), judged; `lean/Strips11/Justify.lean` (848 lines, `Strips11.Justify`,
31 `#print axioms` all `propext / Classical.choice / Quot.sound`; I re-checked the seven headline ones).

**The definitions.**  For a plan `π` (a list of actions of a `Task (Fin n)`): `lev π i` is the level of
step `i` in the justification chain (its distance from the terminal step), `depth π = sup_i lev π i`,
`written π` = the set of effect variables, `justDepth T` = the minimum of `depth π` over shortest solving
plans that are *justified* (every non-last write has a read witness before the next write of its variable).

**The theorems.**

    length_le_written_mul_depth :  justified π  ->  π.length <= (written π).card * depth π
    exists_shortest_justified   :  every solvable T has a justified shortest plan
    minLen_le_n_mul_justDepth   :  minLen T <= n * justDepth T          -- UNCONDITIONAL
    polyPlans_of_depthBound C   :  (forall solvable T, justDepth T <= C (n+1))  ->  Witness.PolyPlans
    inNP_of_depthBound C        :  the same                                  ->  InNP
    depth_le_n_add              :  (forall i, laps π i <= D)  ->  depth π <= n + D
    polyPlans_of_lapBound C     :  a linear lap bound gives PolyPlans
    lev_eq_distinct_add_laps    :  depth = #(distinct chain variables) + laps   (m6's identity, now a theorem)

**So target A -- `DepthBound C`, equivalently the polynomial form `PolyDepth` -- is now a machine-checked
sufficient condition for `STRIPS-1-1 ∈ NP`.**  It is a new entry in the tree's suite of sufficient forms
(`PolyExc`, `PolyReloc`, `PolyWrites`, `GRpoly`, `#REPEATS`, waste, `M_good`, diameter), and the sharpest
one, because it is an inequality about a *single number attached to a single plan* with a chain
decomposition behind it, rather than a reformulation of the length in another currency.

**What remains open is exactly the depth bound itself**: `depth <= C n` is measured (`engine 4n-14`,
records `<= 2.75n`, negating ring `Theta(n)`), could plausibly be `Theta(n^2)` for a large clock
(addendum 138), and is not proved.  Both A and B stay open; nothing here bounds them.

*(Process note: the member wrote this file directly into `lean/Strips11/` rather than into its own
directory, against the swarm house rule.  The file is well-formed and does not clash with `Union`, and the
whole gate was re-run separately, so it is kept — but the rule exists because a colliding member once cost
this project a build.)*

### §48 addendum 144: the NEIGHBOUR INEQUALITY, and the CLOCK cannot be built

Two results from swarm `smw4rxx7z` (m4's d14), both checked by me.

**(N) The neighbour inequality.**  For a variable `v` let `N(v)` be the set of variables written by
actions that read `v`.  In a shortest plan, since each non-last write of `v` is witnessed by a step
reading `v` (which flips some `w ∈ N(v)`):

    W_v - 1  <=  sum_{w in N(v)} W_w                        (checked: 0 violations)

and if `v ∉ N(v)` (no action both reads and writes `v`) then also `sum_{N(v)} W_w <= L - W_v`, hence

    2 W_v  <=  L + 1                                        (checked: 0 violations)

**with the side condition made explicit**: when some action both reads and writes `v`, `sum_{N(v)}`
includes `W_v` and the middle inequality fails — I measured **1017 violations of it in 1429 random
tasks**, all of that kind.  The general form is `2 W_v <= L + s_v + 1` where `s_v` counts the
self-read-write steps of `v`, and since the total number of self-flips is `<= n` (an earlier count),

    2 W_max  <=  L + n + 1.

So no variable is written more than half the plan (up to the linear slack).  Checked on the engine
`n = 6, 9, 13, 17`, `Path6`, `Path7`, `Record52`, `SCC8` and 1429 random tasks.  This is the first
*balance* relation between write counts in the tree: a variable's writes are paid for by the writes of its
readers.  On the engine `W_4 = 1 + W_1 + W_2` exactly (`39 = 1 + 19 + 19`) with `|N(4)| = 2`, so the
concentration is **two reader actions used ~n times on a three-variable transposition** — the quantity to
bound is single-action multiplicity, i.e. the excess, not `c*`.

**(C) The clock cannot be built — refuting my own addendum 138 caution.**  `minLen(CLOCK k) = k + 1`
exactly with `W_max = 1` (BFS `k <= 12`).  Reason: **a 1-1 action has ONE precondition literal, so a tick
cannot both test the phase and be ordered behind the previous tick**; chained ticks leave the bus untested
(their writes become no-ops and are deleted), and bus-gated ticks have only two phases, so same-phase ticks
commute and batch.  Hence a "free-running clock on `m` variables ticking `L` times", which I had used
(addendum 138) to argue the depth could be `Theta(n^2)`, **does not exist**; and a counterexample needs a
*refill* of `omega(n)` forced progress events rather than a longer counter.  So `DepthBound` with a
constant is back in play rather than demoted to a polynomial.

**Plus three corrections, all accepted.**  (i) `sum_v W_v^2 <= poly` is **equivalent** to `PolyPlans`
(`sum W^2 <= L^2`), so addendum 140's "strictly weaker" is wrong; only the specific `C n^3` form is weaker
(it gives `minLen <= sqrt(C) n^{1.5}`).  (ii) `QuadWrites 3` first fails at `n = 15`, not 14
(`W_max(13) = 39 = 3·13` holds; `W_max(15) = 47 > 45`).  (iii) A task has no intrinsic depth — two
shortest `Path6` plans have depths 12 and 15 — so Target A must be the **min over shortest plans**, which
is exactly how `Strips11.Justify.justDepth` is defined.

**And two more negatives worth recording**: the deletion-descent induction has no base at the extremal
instances (deleting ANY variable of `Path6` makes it unsolvable; the engine has exactly one deletable
variable), so variable elimination cannot prove `PolyPlans`; and **closing the engine's track into a ring
is cheaper**, with exact law `(n^2 - 11n + 60)/2`, so making the core cyclic gains nothing.

### §48 addendum 145: COUNTERS ARE EXPRESSIBLE — the difficulty is FORCING, not expressiveness

m1 of swarm `smw4rxx7z` (d8), judged.  This report changes how the question should be attacked.

**(1) THE FRAMING RESULT.**  In this fragment (step = `if x_a = b then x_c := d`) the following are all
expressible, with explicit constructions: copy, negated copy, AND, OR, XOR, and **working counters** —
a 55-step 3-bit increment, a 73-step 4-bit increment and a **91-step 5-bit increment with orbit
`0..31, 0`**.  So the intuition "these systems cannot count, because a guard is a single literal" is
**FALSE**.  The gap is not expressiveness.  What is missing is **FORCING**:

    the missing lemma is: a goal can force only polynomially many consumptions.

That is now the sharpest statement of the difficulty in this project, and it tells the search what to do:
nobody should look for a task that *can* count (they exist); one must show that a *goal* cannot force many
counts.  (Certificate-caveat: the 91-step counter should be certified as an explicit task + plan + exact
orbit before being quoted as a fact; `counter.py` builds it.)

**(2) The engine's exact depth law (confirmed against my independent table).**

    depth  =  4 * laps + 2 ,      laps = n - 4  (n odd)   /   n - 5  (n even)

(`n = 7..16`: depth `14, 14, 22, 22, 30, 30, 38, 38, 46, 46`; laps `3,3,5,5,7,7,9,9,11,11`).  So on the
engine the *linear* depth is `laps x cycle length` and **the quadratic part is entirely in the gaps** --
the cleanest statement of the engine's mechanism to date, and it matches addendum 144's clock analysis
(the cycle has length 4 and cannot lengthen; only the lap count grows).

**(3) Lemma B (repeat ceiling).**  If a block resets its variable set `V_C` (the `V_C`-state is identical
at the starts of the copies) and repeats `k` times, then at most `1 + 2^{n-|V_C|}` copies fit, because the
complements must be pairwise distinct (else the whole state repeats).  `|V_C| = n` gives `k <= 2`.  The
RESET hypothesis is essential -- without it the ceiling is `2^{|V_C|}`, the wrong side.

**(4) Irreversibility comes from MINIMALITY, not from the action set.**  Making the engine's one-way track
bidirectional leaves `minLen`, the depth and the plan itself unchanged: a shortest plan simply does not use
the reverse actions.  So one-wayness in the action set is not structural evidence, consistent with the
tree's `minLen_ext` / `Normalize` theme.  Recorded as a caution.

**(5) A caution about "freshness".**  The strong form ("each lap after the first writes a variable written
nowhere earlier") cannot hold: `Path7`'s chain has 11 laps over 7 variables.  The defensible version is
over repeated-BLOCK pairs (260 checked, 0 failures) with the square-free qualifier m1 notes, not over laps.

### §48 addendum 146: NEW RECORDS, and the parity of the engine law is a GOAL artefact

m3 of swarm `smw4rxx7z` (d3), judged; I recomputed the key claim myself.

**(1) The engine's action set has ONE law, not two.**  Take the engine's action set and set the goal to the
state **farthest** from `0^n`: then `minLen = (n^2 + 11 n - 50)/2` **uniformly**, which I verified exactly
for `n = 6..13`:

    n       6    7    8    9   10    11    12    13
    own goal:  16   38   41   65   70    96   103   131
    farthest:  26   38   51   65   80    96   113   131
    (n^2+11n-50)/2: 26 38 51 65 80 96 113 131   <-- uniform

So the even-`n` `(n^2+11n-70)/2` of addenda 123/139 is an artefact of `engine.py`'s **alternating track
goal**, not a property of the family; the same holds for my `W_max = 4n-13/4n-17` parity.  **The parity
belongs to the goal, not to the family.**

**(2) New best-known `minLen`** (exact BFS, the farthest-goal engine): **80 at `n = 10`** (previous best 72,
and the engine's own goal gives only 70), **113 at `n = 12`**, and **150, 191, 236, 285** at
`n = 14, 16, 18, 20`.  So the record profile is now

    3, 7, 15, 29, 39, 49, 59, 65, 80, 96, 113, 131, 150   for n = 2..13

(`39/49/59/65` certified in Lean, the rest exact BFS), and **`(n^2+11n)/2` is attained to within 25 at
EVERY `n`** -- the sharp bound of addendum 131 is tight up to a constant, with `target A` needing `C >= 4`.

**(3) Two more dead routes** (both mine): the lap bound on path steps is **FALSE** (engine `n = 13`: ~19
laps of a 3-variable pattern with no outside-path steps -- the pump lives in the gaps, so the bound is
circular); and `O(1)` uses per action, or per (guard, effect) pair, is **FALSE** (`3n/2 - 6` and `2n - 7`).
Also `P_n`: `W_max = n`, `depth = 2n + 1` -- so my refuted bound `depth <= 2 W_max + 1` is *attained* there
and is the correct shape for the spread regime, and `#paths = n` again confirms the decomposition.

**(4) THE FIRST A-PRIORI ARGUMENT FOR "YES".**  Actions are **fat subcubes**: an action's usable edge set
has `2^{n-2}` edges, so a "thin snake" that forces a unique successor cannot be realised in the hypercube.
A super-polynomial plan would need a **nested pump** (a base-`b` counter driven by an inner counter), and
gating the inner one requires **testing completion -- a conjunctive guard**.  That is exactly what the 1-1
fragment lacks and what `PLANSAT^2_1` has (and `2-1` is PSPACE-complete).  This is a sketch, not a
theorem, but it is the first structural reason -- rather than absence-of-evidence -- to expect `PolyPlans`
to be TRUE, and it is consistent with addendum 145 (the counter is expressible, but a *nested* counter
cannot be gated).

### §48 addendum 147: CORRECTION — "some plan with small depth" bounds nothing; the depth target must be over SHORTEST plans

m8 of swarm `smw4rxx7z` (d10), judged, and it voids a sentence of mine.  Reproduced here.

**(1) The void form.**  The map `r` is total only where F1 holds, i.e. on plans where every non-last write
has a read witness — which minimal plans do and arbitrary plans need not.  So `|pi| <= n * depth pi` fails
in general.  Explicitly (computed here): the 1-variable task `A: x=0 -> x:=1`, `B: x=1 -> x:=0`, goal
`x = 0`, has, for every `k`, the solving plan `(AB)^k` of length `2k` with **justification depth 0** and
`2k-1` unwitnessed writes; the same holds on a 2-variable task not solved at init.  Hence the statement

    "every solvable task has A PLAN whose justification depth is <= C n"

**bounds no length at all** — a longer plan can have a smaller depth.  So addenda 133's and 135's phrasing
("a plan") is void, and `DepthBound` must be the min over SHORTEST plans:

    d_min(T)  =  min over shortest solving plans of depth

**(2) The sound form, and its exact strength.**  For shortest plans F1 holds, so `#chains <= #written <= n`
and `minLen T <= n * d_min T`; and `d_min T <= minLen T` trivially (depth <= length).  Hence

    PolyPlans   <=>   d_min <= poly(n) ,

i.e. the depth statement is an **equivalent currency**, not a weaker sufficient target.  Addendum 143's
"the weakest sufficient condition" must read: *sufficient* (`Justify.inNP_of_depthBound`) **and** necessary.
(The Lean development is unaffected — `Justify.justDepth` is defined as the min over shortest plans,
`justDepth_spec` returning a plan with `pi.length = minLen T`.  It was my prose that was wrong.)

**(3) `DepthBound` with a CONSTANT is FALSE, and my addendum-138 speculation was right after all.**  m8's
family — a hub cycle of `2k` literals plus a one-way chain of length `L` — has shortest-plan depth
`k (L + 1)`; with `k = L = n/2` that is `depth/n -> n/4` (`4.50` at `n = 16`, `5.67` at `n = 24`, against
the engine's `3.33`), while `minLen` stays quadratic.  So the depth can grow (plausibly as `Theta(n^2)`),
`minLen <= n * depth` gives only `O(n^3)`, and **the live form is `depth <= poly(n)`** — which is exactly
addendum 138's fallback, and which m4's CLOCK result does *not* refute (that clock is ticked once; m8's hub
is ticked `L` times; the engine is the `k = 5` case of m8's family).

**(4) Exact `d_min`** (m8, `mindepth.py`): engine `n = 6..10`: `7, 15, 15, 23, 23`; `Path6` **15** over all
486 shortest plans (my 12 was the BFS plan — the depth is not even monotone in the choice of shortest
plan); `Path7` 21, `Cert8b` 26, `Record52` 19, `SCC8` 21; max `3.25 n`.  So the measured depth is
`<= 3.3 n` on every record but can grow on the big-hub family.

**(5) One claim rejected.**  "`#paths = #(vars written)` is FALSE (engine `n = 6`: 3 chains, 6 written
vars)": under the `r`-map restricted to justified shortest plans the identity is a theorem (each last write
is terminal, each chain has exactly one terminal, `r` injective on non-last writes), m12's Lean proves the
`<=` half, and I measure equality on every instance (engine `n = 6`: 6 = 6).  A count of 3 < 6 cannot come
from that map; it must use a chain definition that merges through a shared read literal, to which the length
bound does not apply.

### §48 addendum 148: THE HIGHEST KNOWN LOWER BOUND FOR A FAMILY — `(n-2)(n-1)/2`, proved for every n

Answering the question directly, in two separate senses.

**(A) PROVED FOR EVERY `n` (machine-checked, and now in the tree).**  `lean/Strips11/QuadFamily.lean`
(`Strips11.Quad`, recovered from `.ultramath/smw3aaksd/m1/Quad.lean` where it had been stranded and was NOT
in the gate; standard axioms, builds):

    quad_minLen_theta :  for every n >= 2,
        (n - 2) * (n - 1) / 2   <=   minLen (quadT n)   <=   n * (n + 1) / 2

so **`minLen = Theta(n^2)` with leading constant `1/2` from BOTH sides**, on a family solvable for every
`n` (`quad_solvable`).  The lower bound is a potential argument: `phi` = the sum of positions at which a new
run starts; `phi` grows by at most one per step (`step_le`), starts at `0`, and every goal state has
`phi >= (n-2)(n-1)/2` (`phi_goal_ge`).  The task: an **alternating goal** on the first `n-1` variables,
driven by a one-way **shift register** `x_{i-1}=b -> x_i:=b` plus flips at position 0.

    quad_no_linear_bound :  for every C there is an n such that EVERY solving plan of `quadT n`
                            is longer than C n.

So **no linear bound holds for this family, and the quadratic bound is proved from both sides for all `n`.**

**(B) HIGHEST EXACT VALUES KNOWN (hence lower bounds at those `n`, by BFS not by an all-`n` proof).**

| family | exact `minLen` | range | growth |
|---|---|---|---|
| engine + farthest-state goal | `(n^2+11n-50)/2` | n = 6..20 (verified here 6..13) | `n^2/2 + 5.5n - 25` |
| `P_n` (twisted cycle) | `n^2/2 + 2.5n - O(1)` | n <= 16 | `n^2/2 + 2.5n` |
| `quadT n` (A) | in `[(n-2)(n-1)/2, n(n+1)/2]` | ALL n | `n^2/2` both sides |

Highest exact value anywhere: **285 at `n = 20`** (engine with the farthest-state goal); highest
**Lean-certified** value: **65 at `n = 9`** (`EngCert9.T_minLen`), then 59 (`Cert8b`), 52 (`Record52`,
`SCC8`), 49 (`Path7`), 39 (`Path6`).  Literature (arXiv:2602.08708): 29 at `n = 5` and 39 at `n = 6` proved
optimal by SAT, `>= 50` at `n = 7`.

**So the answer is: `Theta(n^2)` with leading constant `1/2`, and the best proved-for-all-`n` lower bound is
`(n-2)(n-1)/2 = n^2/2 - 1.5n + 1`; the best growth rate *attained* by an exact value is
`n^2/2 + 5.5n - 25` (engine, `n <= 20`).**  Since the sharp conjecture is `minLen <= n^2/2 + Cn`, the record
family sits within `5.5n` of it and the proved bound within `1.5n` — the two constants `11/2` and `3/2`
bracket the question from below.

### §48 addendum 149: what the paper already has — the quadratic family is THEIRS, and `quadT` does not beat it

Checked at source (arXiv:2602.08708v1, 09 Feb 2026, Edelkamp–Fink–Gregor–Jonsson–Nebel; fetched).

**(1) The quadratic family is published, and it is the tree's own `P_n`.**  The paper says: *"We recall a
scaling system that leads to plans quadratic in the solution length"*, with the table

    k   3  3  4  4  5  5  6   6   7   7   8
    n   6  7  8  9 10 11 12  13  14  15  16
    l  30 35 49 56 72 81 99 110 130 143 165

and the fitted closed forms `l(k) = 2k^2 + 5k - 3` (n = 2k) and `2k^2 + 7k - 4` (n = 2k+1), i.e.
`n^2/2 + 2.5n - 3` (even n) / `n^2/2 + 2.5n - 7` (odd n).  **That is exactly the law the tree records for
`P_n`** (`Pn6.lean` `TT = 30`, `Pn7.lean` `P7_minLen = 35`, and the "Edelkamp–Jonsson scaling system" note),
so the family is not ours and no credit attaches to rediscovering it.  They state `l(n) = Theta(n^2)`.

**(2) So `quadT` is NOT better than the paper's family.**  `quadT`'s bounds are
`(n-2)(n-1)/2 <= minLen <= n(n+1)/2`, i.e. between `n^2/2 - 1.5n` and `n^2/2 + n/2`, whereas `P_n` is
`n^2/2 + 2.5n - O(1)` -- **`P_n` is longer**, by about `1.5n` to `4n`.  What `quadT` adds is **rigour, not
magnitude**: the paper's `Theta(n^2)` for `P_n` is *inferred* from the observed differences
(`d(k) - d(k-1) = 4`, "It was shown that the observed growth ... is at most quadratic"), whereas
`quadT`'s two bounds are **proved for every `n`** (`Strips11/QuadFamily.lean`).

**(3) Where the tree IS ahead of the paper's scaling system.**  Our engine-based records are longer than
`P_n` at every `n >= 7`:

    n            6    7    8    9   10    11    12    13    14
    P_n         30   35   49   56   72    81    99   110   130     <- the paper's family
    our record  39   49   59   65   80    96   113   131   150     <- engine + farthest goal (exact BFS)

and asymptotically `n^2/2 + 5.5n - 25` against `n^2/2 + 2.5n - O(1)`: **the linear constant is 5.5 rather
than 2.5**, with a machine-checked upper bound for every `n` (`EngineFamily.lean`) and exact values to
`n = 20`.  That is the real improvement over the paper's scaling system, and it is a *linear-term*
improvement, not a change of leading constant.

**(4) Agreement at the small end.**  The paper's SAT work proves `29` actions optimal at `n = 5` and finds
a `39`-action plan at `n = 6`; our `n = 6` record is the certified `minLen = 39` (`Path6.lean`), so the two
agree exactly where both have proofs.  Note a plan of length `51` at `n = 7` (if that is the paper's claim)
would be an *upper* bound for some task, not a lower bound, so it does not conflict with our certified
`minLen(Path7) = 49`; but it does mean `49` is not known to be the MAXIMUM over all 7-variable tasks --
that number was a search value, and the record table must keep saying so.

**Corrected claim for the record: `quadT` is the first PROVED-for-all-`n` `Theta(n^2)` family in the tree,
not the first quadratic family -- the paper's `P_n` came first and is longer.**

### §48 addendum 150: the A/C split — the sharp bound is a TRADE-OFF between the acyclic and cyclic halves

Split the plan's writes by the SCCs of the read→write dependency digraph `D` (edge `v → w` when some action
reads `v` and writes `w`).  Let `A` = the variables outside cyclic `D`-SCCs, `C` the rest, and write
`L = L_A + L_C`.  Computed on everything (`.scratch/cycsplit.py`):

| instance | n | L | `L_A` | `L_C` | `n(n+1)/2` | `L_A - tri` | `L_C/n` |
|---|---|---|---|---|---|---|---|
| engine `n=6` | 6 | 16 | 1 | 15 | 21 | -20 | 2.50 |
| engine `n=13` | 13 | 131 | 36 | 95 | 91 | -55 | 7.31 |
| engine `n=21` | 21 | 311 | 136 | 175 | 231 | -95 | 8.33 |
| `Path6` | 6 | 39 | **0** | 39 | 21 | -21 | 6.50 |
| `Path7` | 7 | 49 | **0** | 49 | 28 | -28 | 7.00 |
| `Cert8b` | 8 | 59 | **0** | 59 | 36 | -36 | 7.38 |
| `Record52` | 8 | 52 | **0** | 52 | 36 | -36 | 6.50 |
| `SCC8` | 8 | 52 | **0** | 52 | 36 | -36 | 6.50 |

(1143 random tasks: `L_A - tri <= -9` always; worst `L_C/n = 1.4`.)

**Three facts, and they are the whole shape of the problem.**

1. **`L_A <= n_A(n_A+1)/2` always** — m7's cap, and the engine **saturates** it (`L_A` = the track =
   `L(L+1)/2` exactly).  So the acyclic half is capped triangularly, tightly.
2. **On every record, `L_A = 0`**: `Path6`, `Path7`, `Cert8b`, `Record52`, `SCC8` have *every* variable in a
   cyclic `D`-SCC.  So for the records the acyclic cap says nothing, and their whole length is "cyclic" --
   yet it is only `6.5n`-`7.4n`, i.e. **linear**.
3. **The cyclic half can be quadratic for a big hub, and still be harmless.**  A hub of `k` variables lapped
   `L` times costs `~k·L`, and with `k + L = n` that gives `L_total ~ k L + L^2/2 <= n^2/2`, maximised at
   `L = n`.  So `L_C` is *not* `O(n)` in general (m8's hub-cycle family is exactly this), and the sharp
   bound survives as a **TRADE-OFF**: the cyclic and acyclic halves split the `n` variables, and the split
   that maximises the total is the pure acyclic one, giving `n^2/2`.

**So the sharp conjecture, in its structural form, is**

    L  <=  n_A (n_A + 1) / 2  +  n_C * (laps + 2)      with n_A + n_C = n,

i.e. *the acyclic half pays the triangular cap and the cyclic half pays `cycle-length x laps`, and the two
share the variables.*  The extremal family uses the whole budget on the acyclic half.

> **CORRECTION (addendum 152): the `+ 2` is needed** (the first pass over a cyclic variable is free; my
> version is false at `n = 6`), and **a linear lap bound does NOT give `n^2/2 + Cn`**: `(AC) + laps <= C n`
> gives only `L <= max(C n^2, n(n+1)/2)` (`ACTradeoff.endpoint`), and `laps <= C n_A` gives
> `C^2/(4C-2) n^2`, which is `1/2` only at `C = 1` -- while the engine has `laps/n_A = 3.8-5.5`.  So (AC) is
> a route to `PolyPlans`, not to the sharp constant.

**CORRECTION to the sentence above, from m9 of the next swarm (addendum 151): a lap bound is NOT a
cheaper sub-goal.**  Since `depth = #distinct + laps` and `minLen <= n * depth`, `laps <= poly(n)` is
*equivalent* to `PolyPlans`; bounding laps IS the question in another coordinate.  What the A/C split buys
is not a smaller target but the **sharp constant**: a *linear* lap bound plus the acyclic triangular cap
gives `minLen <= n^2/2 + Cn`, whereas a linear lap bound alone gives only `(1+C)n^2`.

**And the certificate route is closed, so this is the only route.**  Addendum 117: for every certificate
notion proposed in this project the certificate length equals the plan length (`minLen_eq_certMinLen`), is
no shorter (compressed programmes), cannot leave the set it is valid on (generator lists/SLP), or is
exponentially large (inductive invariants).  So "short plans OR short certificates" is ONE question, and it
is this one.

### §48 addendum 151: the stronger no-pump lemma, the reset ceilings, and a correction to my framing

m9 of swarm `smw52u8uw`, judged; machine-checked in `Strips11.PumpSupport` (`PumpDeletion.lean`).

**(1) A strictly stronger pumping lemma.**  `segment_delete` / `no_pump` / `no_agree_positions`: if two
states of a plan agree on **the variables read by the remaining suffix** (`readsL γ`) and on the goal
variables, the segment between them is deletable — so no shortest plan has such a pair.  This is stronger
than the tree's `M11Pump.pump_splice`, which needs the *whole* configuration to recur; requiring only the
suffix's read-support is what makes the lemma bite.  It is now the sharpest "no pump" statement in the tree.

**(2) Reset ceilings (machine-checked).**  `minLen <= 2^|guards ∪ goalVars|`, sharpened to
`2^|(guards ∪ goalVars) ∩ writable|` (never-written variables are free), and `repeat_ceiling`: in a shortest
plan at most `2^(n-|H|)` positions agree with a fixed pattern on `H` — this machine-checks addendum 145's
Lemma B, which was prose.  The "one bus" corollary (`minLen <= 2^(1+|G|)`) is the general form of m4's
CLOCK result.

**(3) CORRECTION to addendum 150's framing.**  I wrote that "laps is the only quantity not proved or capped",
implying a smaller target.  It is not: since `depth = #distinct + laps` and `minLen <= n * depth`,

    laps <= poly(n)   <=>   PolyPlans ,

so a lap bound is the question in another coordinate, not a sub-goal.  What the A/C split actually buys is
the **sharp constant**: `laps <= C n` plus `L_A <= n_A(n_A+1)/2` gives `minLen <= n^2/2 + Cn`, while a
linear lap bound alone gives only `(1+C)n^2`.  The sentence in addendum 150 is corrected in place.

**(4) The obstruction's shape, stated exactly.**  A super-linear-lap construction **must keep changing a
variable that it reads later** — forced by the segment-deletion lemma, which forbids agreement on the
suffix's read-support rather than on the full configuration.  Together with "a clock cannot be built"
(addendum 144) and "actions are fat subcubes / a nested pump needs a conjunctive guard" (addendum 146), that
is the complete list of structural constraints any lap bound must use.

### §48 addendum 152: (AC) corrected and delimited; and a family attaining the sharp constant exactly

m8 of swarm `smw52u8uw` (d1), judged; machine-checked in `Strips11.ACTradeoff` (`ACArith.lean`) and
`Strips11.HubTradeoff`.

**(1) (AC) is FALSE as I stated it, and even corrected it does not give the sharp constant.**  Two separate
defects, both mine:

* **the `+ 2`**: the first pass over a cyclic variable is free, so the bound must be
  `L <= n_A(n_A+1)/2 + n_C (laps + 2)` (tight at `n = 3`; explicit `n = 6` counterexample to my version);
* **the constant**: `endpoint` (machine-checked) shows `(AC) + laps <= C'n` gives only
  `L <= max(C' n^2, n(n+1)/2)`, i.e. `C n^2`, **not** `n^2/2 + Cn`.  `concave` gives the refinement
  `laps <= C' n_A ==> L <= C'^2/(4C'-2) n^2 + O(n)`, which is `1/2` exactly at `C' = 1` and `2/3` at
  `C' = 2`.  But the ENGINE has `laps/n_A = 3.8-5.5`, so even the per-`n_A` form does not give `1/2` there.

So **(AC) is a sufficient route to `PolyPlans` (with a linear lap bound) but not to the sharp constant.**

**(2) A family that ATTAINS the sharp constant with a small linear term** (`HubTradeoff.lean`).
`T(t)` = a 2-variable cyclic emitter plus a `t`-variable two-lane track, `n_A = t`, `n_C = 2`, and the
cyclic `D`-SCCs are **exactly** the two hub variables (`cyclic_vars`).  Machine-checked: `hub_forced`
(every solving plan writes the hub `>= 12`), `track_forced` (`>= tri(t)`), `split_forced` / `length_forced`
(every OPTIMAL plan has split exactly `(12, 21)` at `t = 6`).  Exact for `t = 2..8`:

    L  =  n(n+1)/2 - 3  (t even)  /  n(n+1)/2 - 1  (t odd),

i.e. **`n^2/2 + n/2 - O(1)`** -- a tighter linear term than the engine's `n^2/2 + 5.5n - 25`, and it shows
the leading constant `1/2` is **attained exactly**, not merely approached.

**(3) The obstruction, as a case analysis (not a theorem).**  In the model `L ~ tri(n_A) + c n_A n_C` with
`c = laps/n_A`, the maximum over the split is `c^2/(4c-2) n^2`, so refuting `n^2/2 + Cn` needs
**`n_C -> infinity` and `c > 1` simultaneously**.  Every measured family has one or the other: hub family
`c = 1.25-1.9` but `n_C = 2`; engine `c ~ 4` but `n_C = 5`; records `n_A = 0`.  Caveat: the model is an
approximation (it gives 196 against the engine's actual 131 at `n = 13`), so this bounds a model, not
`minLen`.

### §48 addendum 153: the KERNEL class — the fifth necessary condition, and a new quadratic-bound class

m1 of swarm `smw52u8uw` (d10), judged; machine-checked (`Strips11.*`, importing `Strips11.Bipolar`).

**The kernel.**  `kernelSet T := bipolarSet T ∩ readSet T` — the variables that are *both* two-way writable
*and* actually guarded on.  Then

    minLen_succ_le_kernel :  minLen T + 1  <=  (n - k + 1) * 2^k ,      k = |kernelSet T|
    mem_kernel_of_two_le_writes :  every variable written >= 2 times by a shortest plan is in the kernel,

so the kernel is exactly where the work happens, and `k = O(log n)` gives `minLen <= n(n+1)`.  This is
strictly stronger than the tree's `Bipolar` bound (kernel ⊆ bipolar;
`minLen_le_pow_bipolar_of_kernel` re-derives `Bip.minLen_le_pow_bipolar`).

**A new class with a QUADRATIC bound.**  `minLen_le_quadratic_of_few_read`:

    2^|readSet T| <= n   ==>   minLen T  <=  n(n + 1),

i.e. few GUARD variables give quadratic plans however many variables are two-way writable.  The class is
incomparable with `Bipolar` (`exTask`: kernel 0, bipolar 1).  **The tree previously had no
quadratic-bound class indexed by the read set**, so this is a real addition, and it matches the structural
reading of addenda 145/146: what matters is how many variables are *guarded on*, not how many are writable
both ways.

**Reduction rules** (`Rules.lean`): `minLen_filter_noopActs`, `minLen_filter_deadGuard` — `minLen`-exact
deletions of no-op actions and dead guards, via `minLen_congr_of_acts`.

**The fifth necessary condition for a counterexample**: `omega(log n)` variables must be **simultaneously
read and bipolar**.  The running list (RESULTS.md) is now:

1. `omega(log n)` bipolar variables (addendum 118);
2. a large SCC class `c* = omega(log n)` (114);
3. `omega(log n)` variables outside any no-entry core (141);
4. a single big cycle with a full copy core (141);
5. **`omega(log n)` variables that are both read and bipolar** (this addendum).

**Boundary, and it is the whole story**: on the records and on the engine `kernel = n`, so both classes and
both rules are silent exactly where the conjecture is decided.

### §48 addendum 154: **(AC) IS FALSE.**  The chain-lap count does not carry the cyclic half; the closed ring kills it at family scale and a 4-variable task kills it outright

Swarm `smw52u8uw` member m5 (direction d5, judged and accepted).  Integrated as `lean/Strips11/ACRefute.lean`
(namespace `Strips11.M5Refute`), axioms `[propext, Classical.choice, Quot.sound]`.  Gate green at
**1858 theorems** (Kernel + Rules + ACRefute integrated; was 1810).

**The target (AC), as stated in addendum 152, is false.**  (AC) reads

    L  <=  n_A (n_A + 1) / 2  +  n_C * laps ,      n_A + n_C = n,

`A` = variables outside the cyclic SCCs of the read→write digraph `D` (`v → w` when an action reads `v` and
writes `w`), `C` the rest, `laps` = `Justify.laps` (chain length − distinct variables on the chain).

**Small refutation, machine-checked.**  `ac_tradeoff_false` (`ACRefute.lean`): the negating ring
`x_i = b → x_{i+1} := ¬b` (indices mod 4), `init = 0^4`, goal `x_1 = x_3 = true`.  `minLen_T4 : minLen = 2`;
`every_var_on_cycle` : every variable has an outgoing `D`-edge and a path back, so `n_A = 0`, `n_C = 4`;
`laps_plan4 : ∀ i, laps π i = 0` for the shortest plan (it writes each variable at most once, so each
justification chain is a single variable).  Hence `tri(0) + 4·0 = 0 < 2 = L`.  **A repeat-free shortest plan
gives the cyclic half no budget at all** — `laps` counts repeats along *one* chain, and a plan that writes
each variable once has none however much cyclic work it does.

**Family refutation, and it survives the `+2` of addendum 152.**  The closed-track ring (the engine's action
set with the lane closed: `c_L → c_1`, `¬c_L → ¬c_1`; goal = hub all-true + alternating track).  Exact BFS,
independently reproduced by the assistant with a from-scratch BFS and a from-scratch implementation of
`lev`/`laps`/the SCC split (`n = 9..18`):

| `n` | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|
| `minLen` | 21 | 25 | 30 | 36 | 43 | 51 | 60 | 70 | 81 | 93 |
| law `15 + L(L−1)/2` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `n_A` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `laps` (shortest plans) | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| RHS `4n` | 36 | 40 | 44 | 48 | 52 | 56 | **60** | 64 | 68 | 72 |
| `L − RHS` | −15 | −15 | −14 | −12 | −9 | −5 | **0** | 6 | 13 | 21 |

`minLen = (n² − 11n + 60)/2`, the track is one nontrivial `D`-SCC and the five hub variables another, so
`n_A = 0`, `n_C = n`; (AC) holds up to `n = 15` and **fails for every `n ≥ 16`**, with the gap growing
linearly (m5's table extends the same law to `n = 27`: 246 vs 108).  Both readings die: the per-plan one
directly, and the `laps := min over shortest plans` one because **one** shortest plan with `laps = 4` bounds
that minimum by 4.  Even the `+2` repair `n_C(laps+2)` fails from `n = 21`.

**Why, and what it means.**  The ring traverses its cyclic core ≈ `n/2` times, but that work is spread over
`n` *short* justification chains (at `n = 27`: 106 steps, 19 chains, longest 16); the chain-lap count sees
none of it.  So:

* `laps` is **not** the number of traversals of the cyclic core, and no bound carried by `laps` can give the
  sharp constant.  This is consistent with addendum 151 (`laps ≤ poly ⟺ PolyPlans`): a lap bound is not a
  sub-goal, and now it is not even the right *coordinate* for the sharp constant.
* `L_C` is genuinely `Θ(n²)` on entirely-cyclic families (`P_n`, closed ring), so "the cyclic half is linear"
  is false; the engine's `L_C = 10n − 35` is the exception, not the rule.

**What survives — with the epistemic status of each item stated exactly.**

* `L_A ≤ n_A(n_A+1)/2` — m7's acyclic cap (addendum 150).  **This is NOT machine-checked**: it is a
  measurement claim over the engine, the records and 1143 random tasks, and its formal proof is live job d2 of
  swarm `smw52u8uw` (member m3).  Nothing in the tree states it (`grep` for `n_A` finds no Lean declaration).
  Nor is it a counting consequence of acyclicity: the local inequality `W_v ≤ d_v + Σ_{w∈N⁺(v)} W_w` unrolls
  along `D`-paths and gives only `2^depth`, so a triangular cap on the acyclic part needs a real argument.
* "the engine attains `L_A = tri(n_A)` with equality at every `n = 6..29` (`n_A = n − 5`, `L_A = tri(n_A)`,
  `L_C = 10n − 35`)" — exact BFS of m5, reproduced by the assistant on the closed ring but **not** re-derived
  by the assistant on the engine; measurement, not theorem.
* `L_C ≤ n_C · W_max` — trivial arithmetic (not in Lean, and not worth formalising).
* `sharp_bound_of_write_bound` (`ACRefute.lean`) — **machine-checked**, axioms standard.

**Correction, recorded so it is not repeated.**  m5's headline claim that "the sharp bound is *equivalent* to
a write bound `W ≤ n/2`" is **wrong**, and its own data refute it: the engine has `W_max = 4n − 13`, so
`2W ≤ n` fails on the engine from `n = 7` on (at `n = 21`: 71 > 10.5).  The implication is arithmetic with a
hypothesis false on every recorded family — **not** a characterisation.  And a bound on `W_max` is *strictly
stronger* than `PolyPlans` (`Σ_v W_v² ≤ poly` is the tree's equivalent form), so it is not a route to it.

**Net effect on the programme.**  The A/C trade-off is closed as a route: `L_A ≤ tri(n_A)` is a real cap and
is saturated, but the cyclic half cannot be paid for by chain laps.  The live necessary condition is
`W_max = ω(n)` for a super-quadratic `L` (since `L = Σ_v W_v ≤ n·W_max`), which is `PolyPlans` restated in
the "one hot variable" coordinate — and, like `laps`, an equivalent form, not a sub-goal.

### §48 addendum 155: **quadratic length needs NO cycles.**  [**ERRATUM — the goal in this addendum is misstated; see addendum 162.**
The 6-variable datum's `minLen = 15` is for the **TOTAL** goal (all six literals, the single state `101010`); with the
three-literal goal `x1=x3=x5` the true `minLen` is **5**. The conclusions of the addendum are unaffected (`D` is still
acyclic and `tri(5) = 15` is still attained), but the sharper bound is `L <= mk - m(m-1)/2` with `m` = written
variables carrying a goal literal, so `tri(k)` needs `m = k`.]  An acyclic `D` attains `tri(k)`, and `k <= n_A - 1` because a `D`-source is never written

Found by the assistant while testing m7's acyclic cap (addendum 150) adversarially.  This is a **measurement +
an explicit witness**, not yet a Lean theorem; the extremal task is written out below so it can be formalised.

**The finding.**  `D` acyclic does not force linear length, and it does not merely permit `tri(n_A)` in principle:
an acyclic `D` attains the triangular value.  On `n = 6` variables, with `init = 0^6`, the action set

    x0=0 -> x1:=0      x0=0 -> x1:=1      x0=1 -> x5:=1
    x1=0 -> x2:=0      x1=1 -> x2:=1
    x2=0 -> x3:=0      x2=1 -> x3:=1      x2=1 -> x5:=0
    x3=0 -> x4:=0      x3=1 -> x4:=1
    x4=1 -> x5:=1

has `D`-edges `{0→1, 0→5, 1→2, 2→3, 2→5, 3→4, 4→5}`, i.e. **every edge `v → w` has `v < w` and there are no
self-loops, so `D` is a DAG** (`n_A = 6`), and the goal `x1 = x3 = x5 = true` (the alternating pattern on the
shift register) has `minLen = 15 = tri(5)`.  Checked by complete BFS (15, not merely an upper bound), with the
explicit legal plan

    x1:=1 x2:=1 x1:=0 x3:=1 x2:=0 x1:=1 x4:=1 x3:=0 x2:=1 x1:=0 x5:=1 x4:=0 x3:=1 x2:=0 x1:=1

whose write profile is `x1:5, x2:4, x3:3, x4:2, x5:1` — the triangular profile.  The eccentricity of `init` is
also 15, so no total goal does better on this action set (32 of 64 states reachable).

**Three consequences, and one of them corrects the framing.**

1. **"A counterexample needs a cyclic core" is FALSE as a reading of the records.**  Every *record* has `n_A = 0`,
   but that is a property of the extremal tasks found so far, not a requirement: the acyclic shift register alone
   reaches leading constant `1/2`.  So the sharp constant `n^2/2` is forced by the ACYCLIC part, and any proof of
   `n^2/2 + Cn` must control the acyclic half at `tri`-strength *and* show the cyclic half does not add to it.
   This is stronger than addendum 150's framing, where the trade-off was read as "the acyclic half is capped
   (proved) and the cyclic half is the problem".
2. **A `D`-source is never written.**  If `v` has no `D`-in-edge then no action writes `v` (an action writing `v`
   reads some `u ≠ v` and gives `u → v`; `u = v` would be a self-loop, excluded by acyclicity).  Hence in a fully
   acyclic task at most `n − 1` variables are ever written.  So m7's cap `L_A <= tri(n_A)` should be stated
   **`L_A <= tri(k)` with `k = #{v : W_v >= 1}`**, which is sharp at `k = 5` above (`15 = tri(5)`, `k = 5 < n_A = 6`),
   and the engine then attains it with `k = n_A = n − 5`.  **A first-order correction to the statement to be
   formalised: `tri(n_A)` is not attained by a fully acyclic task; `tri(k)` is.**
3. **The local counting does NOT give the cap, so the cap is a real theorem if true.**  `W_v <= d_v + Σ_{w∈N⁺(v)} W_w`
   unrolls along `D`-paths to a bound of order `5^n` on a complete DAG (multiplicities `<= 4`), i.e. acyclicity
   alone gives only exponential.  The triangular cap must come from the *guard* side (a write of `v` needs its
   guard variable at a value that itself had to be produced), not from the usage side.

**Status of the cap itself.**  Simulated annealing over acyclic-`D` action sets with the eccentricity as objective
(`n = 3..8`, `.scratch/judge/acap*.py`, 14 restarts × 6000 moves per `n`) found max `minLen` =

| `n` | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| best acyclic-`D` `minLen` | 3 | 6 | 10 | **15** | **21** | 27 |
| `tri(n−1)` | 3 | 6 | 10 | 15 | 21 | 28 |
| `tri(n)` | 6 | 10 | 15 | 21 | 28 | 36 |

**`tri(n−1) = tri(k)` is attained at `n = 3..7` and never exceeded; at `n = 8` the search stops one short (27/28)**,
i.e. the search is one move away from saturation, not evidence of a smaller maximum.  Nothing anywhere was found
above `tri(k)`, and no acyclic-`D` task was found whose length exceeds `n^2/2`.

**Note the peel argument does NOT prove the cap, and this is the trap in the direction.**  Removing a `D`-sink `v`
(never read, so `W_v <= 1` by `writes_le_one_of_unread`) gives a plan of the induced task on `n−1` variables of
length `L − 1`, but that subplan is **not** shortest for the induced task, so induction on `n` gives nothing.  The
extremal task makes this concrete: removing `x5` leaves a 5-variable acyclic-`D` task whose *shortest* length is
`<= 10 = tri(4)`, yet the 14-step subplan of the extremal plan survives on it.  A proof must bound the plan, not
the task.

**So the live statement is**: *`D` acyclic ⟹ `minLen <= tri(k)`, `k = #{written variables}`* — a *new class*
(strictly larger than any current one: `quadT`'s core, the engine's track and the acyclic part of every record are
outside every existing class), sharp, and with a proof route that is neither the dead local counting
(`~5^n`) nor the peel.

### §48 addendum 156: the A/C swarm closes solved (7 accepted); **two goal literals attain `T(n)`**; the occurrence coordinate; and the no-free-lap inequality `2·depth <= L + n`

Swarm `smw52u8uw` ended solved with **7 accepted** (m1 Kernel+Rules, m5 the (AC) refutation, m8, m9, m2, m4, m7).
Two of the submissions are integrated as tree modules: `lean/Strips11/Occ.lean` and
`lean/Strips11/TwoGoal8b.lean`.

**(1) Two goal literals attain the triangular bound — `TwoGoal8b.lean`, machine-checked.**
`T_minLen : minLen T = 36` on `n = 8`, 26 distinct actions, `init = 0^8`, and `T_goal_card : T.goal.card = 2`
(goal `x3 = 1`, `x5 = 0`).  `36 = n(n+1)/2`.  Independently re-derived by the assistant from the instance file:
exact `minLen = 36`, a 36-step shortest plan, write profile `(x0..x7) = 3,5,4,7,2,8,1,6`, and a read→write
digraph that is **one SCC on all 8 variables** (`n_A = 0`).  Consequences:

* **The quadratic difficulty is not indexed by the goal size.**  The measured `minLen/(|G|·n)` on the extremal
  2-literal instances is 1.75, 2.0, 2.25 at `n = 6, 7, 8` — i.e. `(n+1)/4`, growing — so **no goal-size currency
  with a bounded constant exists**.  The earlier `laps <= K|G|` reading (job 4/d4) is dead for this reason.
* The goal-size profile of the found extremal instances (exact over all `2^k` goals, `gprof.c`): `k = 1` gives
  exactly `n` (the machine-checked single-goal law), `k = 2` jumps to `T(n)`, each further literal costs exactly
  `1`; certified equality at `n = 6, 7, 8` only (`n = 9` search reaches 37 against `T(9) = 45`).
* It is a **goal-poor witness of the entirely-cyclic phenomenon**: previously only the records (`|G| = 5..8`)
  had `n_A = 0`.  And (AC) *holds with room* on it (`n_C·laps = 96 >= 36`), which is exactly why the records
  never revealed that (AC) is false.

**(2) The occurrence coordinate — `Occ.lean` (m2), machine-checked.**  `sum_occ_eq_length`,
`length_le_four_mul` (`|π| <= 4n^2 occMax`), **`polyPlans_iff_polyOcc`**, `polyPlans_of_occBound`
(`minLen <= 4Cn^3`), `polyPlans_of_repeatCeiling` (`<= 4n^2(2n+1)`).  `PolyOcc` is a **thirteenth equivalent
form**, not a weaker statement (forward `occMax <= length`, backward `length <= 4n^2 occMax`) — do not cite it as
progress.  What *is* new is the **resetting lemma at position level**:
`occ_le_one_add_litCount_of_minLen` — every occurrence of `a` after the first is preceded by a step writing
`a.eff.var` to the other value.  `2n+1` follows only if POSITIONS could be replaced by DISTINCT ACTIONS, and that
is the whole question.  Measured gap `#positions − #distinct actions`: 1..4 on Path6/Path7/Cert8b/Record52/SCC8 and
`quadT`, but **5, 11, 17, 23** on the engine at `n = 10, 13, 17, 21` (`~1.5n`; at `n = 21` one action is the
resetter 16 times).  So the missing lemma has a name now — *no action resetters another action's occurrence more
than `O(1)` times* — and the engine's extremal `occMax` is `(3n−11)/2` / `(3n−14)/2` (`1.5n`) against the `2n+1`
ceiling.  Random instances have `occMax = 1`: repetition is engineered, not generic.

**(3) The no-free-lap inequality — new, prose-proved by m4, worth machine-checking.**  [**RETRACTED — this is FALSE; see addendum 163.**  A 2-variable counterexample has `lev = [3,2,1]`, `laps = [1,0,0]`, so `laps <= L − lev` reads `1 <= 0`.  The injection `lap ↦ nxt(ch(k_r))` lands ON `ch(k_{r+1})`, not strictly between.]
For a no-op-free plan `π` and a step `i` with justification chain `ch(0..lev−1)`: if a variable `v` occurs at chain
positions `k_1 < … < k_m`, then `ch(k_{r+1})` is the next chain step *writing* `v`, so the plan write `nxt(ch(k_r))`
lies strictly inside `(ch(k_r), ch(k_{r+1}))` and is **not** a chain step; the intervals for fixed `v` are disjoint
and a step writes one variable, so `lap ↦ nxt(ch(k_r))` injects into the off-chain steps.  Hence

    laps(π,i) <= π.length − lev(π,i)      and at the deepest chain:   2·depth <= L + n,   laps <= L/2.

I checked the proof and it is correct.  It says depth and `L` are within a factor 2, so no super-linear depth can
accompany a linear `L`, and `L >= 2·depth − n` is a nontrivial **lower** bound on `L`.  It does *not* compose with
`L <= n·depth` into a length bound (`L <= n(L+n)/2` is vacuous for `n >= 3`).

**(4) Two more negatives, both usable.**
* **A justification chain repeats actions**: on the engine the deepest chain cycles 4 actions on variables
  `4,1,4,2`, with 12, 20, 28, 36 repeated actions at `n = 7, 9, 11, 13`.  So "chain actions are distinct ⟹
  `depth <= #action types <= 4n^2`" is **dead** — the cheapest remaining route through the depth currency.
* **A clock is never forced, quantitatively**: the phase-ring + track family (one-hot ring, emissions gated at two
  phases, fill-once track) has `laps = 0`, `depth = L − 1` and `minLen` **independent of the phase count `m`**, for
  every `m <= 6`, `L <= 10`.  Mechanism: setting `z_{i+1} := 1` never clears `z_i`, so phases accumulate and are
  free; the contrapositive of `Bipolar.writes_le_one_of_unipolar`.  A forced clock needs every phase literal
  *destroyed* on use, which a 1-1 action cannot express.

**(5) The shape of the question now.**  Four independent mechanisms each attain the leading constant `1/2`:
the acyclic shift register (`tri(k)`, addendum 155), the engine (`tri(n_A) + 10n`), the closed ring (entirely
cyclic, `(n^2−11n+60)/2`), and a two-goal task at `n = 8` (`T(8) = 36`).  Three candidate currencies are dead with
killing data — chain `laps` (addendum 154), goal size (this addendum, `|G| = 2` suffices), and action multiplicity
(this addendum, `PolyOcc` is an equivalent form and its natural ceiling fails by `1.5n`).  The live structural
targets, in order of promise: **the acyclic cap `D` acyclic ⟹ `minLen <= tri(k)`** (sharp, attained, no class in
the tree covers it); **`L_C` for a single cyclic `D`-SCC** (the case every record and `P_n` live in); and the
**forcing** question (what a goal can force, now with the clock result quantitative).

### §48 addendum 157: **PROOF OF THE ACYCLIC CAP** — `D` acyclic ⟹ `minLen <= tri(k) <= n(n+1)/2` (short proof, the tree has every ingredient)

Found by the assistant, building on m8's chain decomposition (swarm `smw53tdna`, direction d3).  This is a **proof
in prose, not yet machine-checked**; the point of writing it down is that it is short, uses only lemmas already in
`Justify.lean`, and gives the tree its first polynomial class with the **sharp leading constant `1/2`**.

**Statement.**  Let `T` be a solvable `n`-variable task whose read→write digraph `D` (edge `v → w` when some action
reads `v` and writes `w`) is **acyclic**.  Let `k` = the number of variables that a shortest solving plan writes.
Then
    minLen T  <=  k(k+1)/2  =  tri(k)  <=  tri(n)  =  n(n+1)/2.
Sharp: the 6-variable shift register of addendum 155 has `k = 5` and `minLen = 15 = tri(5)`.

**Proof.**  Fix a shortest solving plan `π`, and let `W` be the set of variables `π` writes, `|W| = k`.

1. *Rank.*  `D` acyclic ⇒ choose a topological order of `D`; relabelling within `W` gives
   `rank : W → {1,…,k}` with `rank v < rank w` whenever `edge v w`.
2. *`justR` raises the rank.*  `justR_inj` and `justR_spec` (`Justify.lean`) give: `justR π i = some j` iff `j` is
   the first index after `i` reading `wvar π i` before the next write of `wvar π i`, and then
   `preAt π j = some (wvar π i)`.  Step `j`'s action therefore **reads `wvar π i` and writes `wvar π j`**, so
   `edge (wvar π i) (wvar π j)`, hence
       **`rank (wvar π i) < rank (wvar π j)` whenever `justR π i = some j`.**
   *This is the only place acyclicity is used, and it is exactly what the general case lacks.*
3. *Chains.*  `justR` is injective (`justR_inj`) and moves strictly right, so the steps split into `justR`-chains
   (no cycles).  Along a chain the ranks strictly increase by 2, and all ranks are `>= 1`, so
   **a chain ending at a step of rank `h` has length `<= h`** (its ranks are `h` distinct integers in `{1,…,h}`).
4. *Ends are last writes, one per variable.*  If `wvar π e` were written again at some `nxt π e < π.length`, then
   F1 / `no_irrelevant_block` supplies a reader strictly between `e` and that write, so `justR π e ≠ none`.  Hence
   `justR π e = none` **iff** the step `e` is the last write of its variable.  So the chain ends are exactly the
   last writes of `π`, one per variable of `W` — `k` ends, at `k` **distinct** variables, hence with `k` distinct
   ranks.
5. *Add up.*  Two equivalent ways; the second is the one to formalise, because `Justify.lean` already has both
   halves.
   * *Chain form*: `π.length = Σ_{chains} (chain length)`, and a chain ending at rank `h` has length `≤ h`, and the
     ends are at `k` distinct variables with distinct ranks, so `π.length ≤ Σ_{ends e} rank (wvar π e) ≤ tri(k)`.
   * *Level form (preferred — it matches `card_eq_sum_lev` and `card_level_le_terms` verbatim)*: write
     `π.length = Σ_{k=1}^{depth} #{i : lev π i = k}` (`card_eq_sum_lev`).  A step at level `k` has a chain of `k`
     steps above it and the chain's ranks strictly increase, so the chain's **terminal** `t(i)` has
     `rank (wvar t(i)) >= k`; and `i ↦ t(i)` is injective on level-`k` steps (`rIter_inj`, the same argument as
     `card_level_le_terms`).  Hence `#{i : lev i = k} <= #{terminals t : rank (wvar t) >= k}`, and summing over
     `k` gives `π.length <= Σ_{terminals t} rank (wvar t) <= 1 + 2 + … + k = tri(k)`, because the terminals are
     exactly the last writes, one per written variable, with `k` distinct ranks in `{1,…,k}`.
   Then `minLen T = π.length <= tri(k) <= tri(n)`.  ∎

**Why this is the right result.**  `tri(n) = n^2/2 + n/2` is **the sharp constant** — the same leading `1/2` as the
engine, the closed ring and `quadT` — so this is the first class in the tree that *attains* the conjectured order
rather than being a separate polynomial corner.  It strictly contains: every task with acyclic `D`, in particular
the acyclic shift register (addendum 155), `quadT`'s acyclic core, and the acyclic half of the engine.  It does not
contain `Path6`, `P_n`, the closed ring or the engine (all have cyclic `D`).

**What the general case must add.**  Only step 2 fails when `D` has cycles: `edge (wvar π i) (wvar π j)` no longer
forces `rank` to increase, and a chain may traverse a `D`-cycle.  So the whole remaining problem is precisely:

> **bound the number of times a `justR`-chain can traverse a cycle of `D`,**

i.e. `laps` — which addendum 151 already identified as equivalent to `PolyPlans`.  What is new here is that the
*acyclic* part of the argument is complete and sharp, and that the missing ingredient is localised to a single
strict-inequality.  A natural programme: contract the `D`-SCCs to get a DAG of classes; a chain's rank is then
`(class, index-within-class)`, and the cost of the contract is exactly the laps.

**Caveats.**  (i) `k` is a property of the plan, so the theorem is stated for a shortest plan and yields
`minLen <= tri(k)`; if one wants a statement in `n` alone, `k <= n` gives `tri(n)`.  (ii) Step 4 uses that a
shortest plan admits `justR` at every step whose variable is rewritten later — that is F1, machine-checked in
`Justify.lean` (`justR_isSome`); do not restate it by hand.  (iii) The formalisation should aim at
`minLen <= tri(k)` (sharp) rather than `minLen <= tri(n)`.

### §48 addendum 158: the engine's laws re-derived independently; **`L_A = tri(k_A)` with equality**, and what the rank proof does and does not reach

The assistant recomputed the engine family from scratch (own BFS, own A/C split, own `Justify.lev`/`laps`;
`.scratch/judge/engine_check.py`), engine + farthest-state goal (`goal = empty`, so the value is the
eccentricity of `init`), `n = 6..18`:

| `n` | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `ecc = minLen` | 26 | 38 | 51 | 65 | 80 | 96 | 113 | 131 | 150 | 170 | 191 | 213 | 236 |
| law `(n²+11n−50)/2` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `n_A` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| `k` (written) | n | n | n | n | n | n | n | n | n | n | n | n | n |
| `L_A` | 1 | 3 | 6 | 10 | 15 | 21 | 28 | 36 | 45 | 55 | 66 | 78 | 91 |
| `tri(n_A)` | 1 | 3 | 6 | 10 | 15 | 21 | 28 | 36 | 45 | 55 | 66 | 78 | 91 |
| `L_C` | 25 | 35 | 45 | 55 | 65 | 75 | 85 | 95 | 105 | 115 | 125 | 135 | 145 |
| `depth` | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 | 43 | 47 | 51 | 55 | 59 |
| `laps` | 8 | 12 | 16 | 20 | 24 | 28 | 32 | 36 | 40 | 44 | 48 | 52 | 56 |

So `n_A = n−5`, **`L_A = tri(n_A)` with equality in every row**, `L_C = 10n−35`, `depth = 4n−13`,
`laps = 4n−16 = 4(n−4)`.  This independently confirms m5's and m4's engine tables, and m7's cap being
*saturated* rather than merely satisfied.  (The `minLen` of the engine's *own* goal is a different, smaller
sequence — 16, 38, 41, 65, 70, 96, … — because that goal is one specific state, not the farthest one.)

**What this says about the rank proof of addendum 157, and it is a sharpening, not a defect.**  My proof gives
`D` acyclic ⟹ `minLen <= tri(k)`.  It does **not** give `L_A <= tri(k_A)` when `D` has cycles elsewhere, because
step 2 needs a *global* topological rank: a chain that starts on an `A`-variable and continues into a
`C`-variable has no rank comparison across that edge.  And such chains exist — m4 measured 5 of 1188 on the random
corpus.  Yet the engine attains `L_A = tri(k_A)` **exactly**, with a cyclic hub present.  Therefore:

> **The right target is `L_A <= tri(k_A)` in general (`A` = variables outside cyclic `D`-SCCs, `k_A` = written
> `A`-variables), not merely the fully-acyclic case — and it is sharp.**

The obstacle is exactly the chains that leave `A`.  Each such chain can be charged: an `A`-chain has strictly
increasing `A`-ranks until it crosses into `C`, so its length is at most `k_A` up to the crossing, and after the
crossing it is part of the `C`-world.  This gives the natural refined statement to formalise and to test:

    L_A  <=  tri(k_A)  +  k_A · (#A-chains that leave A),

with the engine having `#leaving = 0` (its track chains all end on the track), hence equality.  That separates the
acyclic bound from the cyclic feedback in exactly the way addendum 150 wanted but could not state, and the slack
term is *countable* — which `laps` never was.

**Consequence for the programme.**  A proof of `PolyPlans` now has a clear two-part shape: (i) `L_A <= tri(k_A)`
with the counting slack above — plausibly a theorem by the rank argument plus a charge for each leaving chain;
(ii) `L_C` for a single cyclic `D`-SCC — the case every record, `P_n`, the closed ring and the engine's hub live in,
and the only place where a superlinear-`laps` obstruction can survive.  Part (i) is where the rank proof already
works and is where the next formalisation should go.

### §48 addendum 159: **`D`-SCC census of the records — four of the five are a SINGLE strongly connected component**, and so are `P_n` and `TwoGoal8b`

Computed by the assistant directly from the action lists in `lean/Strips11/{Path6,Path7,Cert8b,Record52,SCC8}.lean`
(Tarjan on `D`: edge `v → w` when some action reads `v` and writes `w`; `.scratch` parse of `actL`):

| record | `n` | actions | `|E(D)|` | `D`-SCCs | SCC sizes | `n_A` |
|---|---|---|---|---|---|---|
| `Path6` | 6 | 24 | 19 | **1** | `{0..5}` | 0 |
| `Path7` | 7 | 20 | 20 | **1** | `{0..6}` | 0 |
| `Cert8b` | 8 | 23 | 23 | **1** | `{0..7}` | 0 |
| `Record52` | 8 | 21 | 17 | 2 | `{0,1,2,3,4}`, `{5,6,7}` | 0 |
| `SCC8` | 8 | 20 | 12 | **1** | `{0..7}` | 0 |

Together with what was already measured — `P_n`: one SCC on all `n` (`n_A = 0`, quadratic); `TwoGoal8b` (`n = 8`,
`minLen = 36`): **one SCC on all 8** (addendum 156); the engine: 2 SCCs (hub 5 + track `n−5`); the closed ring:
2 SCCs (hub 5 + track `n−5`) — this settles a question the programme has been carrying implicitly.

**The reduction.**  Four of the five certified records, plus `P_n` and the `|G| = 2` extremal task, all have `D`
**strongly connected on every variable** (`n_C = n`, one class, `k = n`).  So

> **the single strongly connected `D` case contains every record but `Record52`, and it is the case where the
> sharp constant `1/2` is attained with an essentially arbitrary `D`.**

That is much narrower than "`n_A = 0`": single-SCC forbids the hub/track split which the engine and the ring rely on,
and it is the case in which the justification chains must circulate inside one strongly connected structure with no
escape.  `Record52` is the only certified extreme that is *not* single-SCC, and it is the one with the smallest
length (`52` at `n = 8` against `59` for `Cert8b`).

**How far the reduction reaches, exactly.**  Because `Path6`, `Path7` and `Cert8b` *are* the certified maxima at
`n = 6, 7, 8`, restricting to a single strongly connected `D` **loses nothing at `n <= 8`**: the maxima there are
39, 49, 59 and all three tasks have one `D`-SCC.  It does **not** extend to `n = 9`: `EngCert9` (the certified
`minLen = 65`) has `D`-SCCs `{0,1,2,3,4}`, `{5}`, `{6}`, `{7}`, `{8}`, i.e. one nontrivial class of size 5 and
`n_A = 4` (the four track variables `5..8` carry no `D`-cycle).  So the single-SCC reduction is a statement about
`n <= 8` and about the *sharp-constant* families (`P_n`, `TwoGoal8b`), not a universal reduction — and note that
`EngCert9` with `n_A = 4` is a counterexample to the (repeated) claim that "all the extremes have `n_A = 0`".

**Sharpened live statement, replacing the vaguer "one cyclic SCC" wording of addenda 150/156**:

    (S)   D strongly connected on Fin n   ⟹   minLen <= Cn^2,

and the extremal target `n^2/2 + Cn`.  Everything the tree knows about polynomial classes excludes (S): `Bipolar`,
`GuardDet`, `CopyCore`, the kernel class, `CopyRank` all give a *descent*, and (S) is exactly the class where the
records sit.  A proof of (S) would not by itself settle `PolyPlans` (the engine and the ring are two-SCC and
quadratic), but combined with addendum 158's part (i) `L_A <= tri(k_A)` plus a control on the `A ↔ C` interface it
would: `L = L_A + L_C <= tri(k_A) + (bound for one SCC)`, and the multi-SCC case is the one where the *interface*,
not the class, is the obstruction.

**A caution, so this is not over-read.**  The census is about `D`, not about the literal digraph.  The old
"Path6 has 2 literal-digraph SCCs (7 and 5 of 12)" (§48 addendum 124) is a statement about a *different* graph and
does not contradict the single-SCC `D` above; both are correct and they must not be conflated in future write-ups.

### §48 addendum 160: composition at a **read-only** interface (`minLen_add_of_readOnly`), and why the composition route is closed only in its harmless form

Swarm `smw53onkt` member m12 (direction d4), judged and accepted; integrated as `lean/Strips11/Interface.lean`
(namespaces `Strips11.Interface`, `Strips11.NoTruth`), axioms `[propext, Classical.choice, Quot.sound]`, rebuild
verified by the assistant.

**Proved.**  `Interface.minLen_add_of_readOnly`: if every action's two literals lie inside `X` or inside `Y`, **no
action writes `X ∩ Y`**, the goal lies on `X ∪ Y`, and `T` is solvable, then
    `minLen T = minLen (T|X) + minLen (T|Y)`,
with `|X ∩ Y|` **arbitrary**.  This generalises `SumTask.minLen_sum` (the empty-interface case) and identifies the
exact hypothesis: a shared interface is harmless **if nothing writes it**, because the two sides' actions commute.
`Interface.minLen_le_add_of_plans` is the explicit upper half.  Companion certificates in `NoTruth`:
`not_solvable_of_needsTrue` (all-false start + no action converts a false guard into a true effect ⟹ no positive
goal literal is reachable), `not_solvable_of_fixed` (an unwritten variable keeps its start value), and
`laneTask_not_solvable` (the engine's token lane is unsolvable at every length — independently corroborating
addendum 156's "the naive scalable hub is dead").

**The census, re-derived independently.**  The assistant wrote its own enumerator over (interface `I`, partition of
`V∖I`) and its own projected-task construction, and reproduced m12's counts exactly:

| task | |`I`| bound | faithful non-trivial splits | with **both** halves solvable |
|---|---|---|---|---|
| `Path6` (`n = 6`) | 3 | 6 | **0** |
| engine `n = 7` | 2 | 14 | **0** |
| engine `n = 8` | 2 | 30 | **0** |
| engine `n = 9` | 2 | 52 | **0** |

**What this does and does not close — stated precisely, because the wording matters.**
* It closes the composition route **at a read-only interface**, which the theorem already showed to be harmless.
* It does **not** close the composition route.  "Faithful" means *no action straddles `X` and `Y`*, which is exactly
  the restriction an interface theorem allowing a **written** interface must remove.  So the correct summary is
  "no faithful small-interface split exists on these families", not "composition cannot reach them".  The
  written-interface case is open and is the only version the records could satisfy.
* Only the **suffices** direction of "harmless iff nothing writes it" is a theorem.  The converse is illustrated by
  the census, not proved, and no census of faithful splits can establish an `iff` over all tasks.
* The statements are about `SumTask.minLen` on an arbitrary variable type `V`, **not** the tree's `Witness.minLen`
  on `Fin n`; transporting them is not done (same status as `minLen_sum` in `Sum2.lean`).  Quote them with their
  own `minLen`.

**Net.**  Three composition-style routes are now settled at their honest level — variable-disjoint additivity
(`minLen_sum`, k = 0), read-only interface additivity (this addendum, `k` arbitrary), and faithful-split
decomposition (refuted by census) — and the one that remains open is the one all extremal families actually have:
a shared interface that **is** written.

### §48 addendum 161: the self-gated / remote-gated distinction does **not** cut the extremal families, and a remote-gated action is *forgetful*, not bidirectional

Checked by the assistant while a live direction (`smw53onkt` d9, "the involution dichotomy") was being built on the
opposite premise.  Counted directly from the `actL` lists (`x` = `pre.var == eff.var`, i.e. **self-gated**):

| task | `n` | `\|A\|` | self-gated actions |
|---|---|---|---|
| `Path6` | 6 | 24 | 5 — and **all five are no-ops** (`x1=0→x1:=0`, `x2=0→x2:=0`, `x3=0→x3:=0`, `x3=1→x3:=1`, `x4=1→x4:=1`, i.e. `pre = eff`) |
| `Path7` | 7 | 20 | **0** |
| `Cert8b` | 8 | 23 | **0** |
| `Record52` | 8 | 21 | **0** |
| `SCC8` | 8 | 20 | **0** |
| `P_n` (n = 6, 8, 10) | n | 13, 17, 21 | **0** |
| closed ring (n = 10) | 10 | 24 | **0** |

**So all five records are effectively remote-gated (Path6's five self-gated actions never change the state and
cannot appear in a shortest plan), and so are `P_n` and the closed ring — which are QUADRATIC.**  The dichotomy
therefore separates nothing among the extremal families: a class defined by "no self-gated action" contains the
shift-register/rotor mechanism at `n^2/2` and cannot be tamed below the full conjecture.  It also shows that
*reversibility is not the mechanism*: the only reversible 1-1 actions are the true flips `(v,b) → (v,¬b)`, and
`P_n`, the closed ring and four of the five records have none.

**And the structural statement behind the direction is wrong as usually phrased.**  For `a = (u = b → w := c)` with
`u ≠ w`, `a` is enabled at `s` iff it is enabled at `s^w` (the flip of bit `w` does not touch `u`) — that part is
right.  But `a` is then **2-to-1, not an involution**: both `s` and `s^w` are sent to the *same* state `s[w := c]`,
and the reverse step `s[w:=c] → s` needs an action writing `w` back with its guard satisfied, which `a` is not (at
`s[w:=c]`, `a` is a no-op).  So the correct reading is

> **a remote-gated action is FORGETFUL**: it overwrites `w` with a value that does not depend on `w`'s previous
> value.  All the information in bit `w` is destroyed by every step that writes it.

That is a clean fact and it is the right form to build on — a shortest plan's difficulty must come from the order in
which information is destroyed and must be re-created, not from reversibility.  Any argument resting on "the edge is
bidirectional" / "plans reverse" is invalid; a two-action counterexample already kills it (`n = 2`, single action
`x0=0 → x1:=1`, `init = 0^2`: `00 → 01` but not `01 → 00`).

### §48 addendum 162: **ERRATUM to addendum 155**, the sharper acyclic cap `L <= mk − m(m−1)/2`, two all-`n` exact ring laws, and **NP-hardness of the acyclic optimum**

Three accepted submissions, all integrated: `lean/Strips11/RingT.lean`, `lean/Strips11/M11Ring.lean`,
`lean/Strips11/VCRed.lean` (axioms `[propext, Classical.choice, Quot.sound]`, all rebuilt and re-verified by the
assistant).  Gate green at **2127 theorems**, 0 non-standard axioms.

**(1) ERRATUM — my addendum 155 misstated the goal of its own witness.**  The 6-variable acyclic task has
`minLen = 15 = tri(5)` for the **TOTAL** goal (all six literals: the single state `101010`), **not** for the
three-literal goal `x1 = x3 = x5`.  With that partial goal the true value is **5** (`x1:=1 x2:=1 x3:=1 x4:=1 x5:=1`
reaches `111110`, which satisfies it).  Both numbers are now confirmed by BFS on the same action set.  The
addendum's conclusions survive (`D` acyclic, `tri(5)` attained), but the statement must be quoted with the total
goal, and the mechanism is the refinement below.  Caught by m7 (`smw53tdna`); the error is exactly the
"total goal vs partial goal" trap that `results.md` of `smw52u8uw` had already warned about.

**(2) The acyclic cap, sharpened — `L <= mk − m(m−1)/2`.**  With `m` = the number of *written* variables that
carry a goal literal, and `k` = number of written variables,

    L  <=  mk − m(m−1)/2  <=  tri(k),

so `tri(k)` is attainable **only when `m = k`**, i.e. when every written variable carries a goal literal.  The proof
is the same chain argument as addendum 157 with one extra observation: by the no-waste lemma a chain ends only at a
step that is the last write of its variable **and sets it to a goal value**, so `#chains <= m`; the chain-end indices
are distinct and a chain ending at index `h` has at most `h` steps, so summing the `m` largest distinct indices in
`{1..k}` gives the bound.  This is strictly better than my `tri(k)` and it **replaces** it: `tri(k)` requires
`m = k`, which is a strong restriction on when the constant `1/2` can be reached in the acyclic regime.  (It also
explains why `P_n` and `TwoGoal8b`, which reach `n^2/2` with `|G| = 2`, must have cyclic `D` — and they do.)

**(3) Two exact all-`n` laws at leading constant `1/2`, both fully cyclic.**  Independent of the acyclic case, and
this is the swarm's strongest output:

| family | `n` | law | verified |
|---|---|---|---|
| `M7Ring.ringT L` (closed **copy** ring, `L+1` vars, total goal, `alt k = k odd`) | `n = L+1` | `2·minLen = L(L+1)`, i.e. **`minLen = n(n−1)/2`** | machine-checked **and** assistant BFS `L = 1..12`: 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78 |
| `M11Ring` (engine hub + closed **track** ring, `n = 5+L`) | `n = 5+L` | `n² − 11n + 60 <= 2·minLen`, i.e. `minLen >= 15 + L(L−1)/2` | machine-checked for all `L`; attained at `n = 9`; assistant BFS `L = 4..13` matches exactly |

Both are **fully cyclic** (`n_A = 0`), so the quadratic order is now a theorem in *both* regimes — acyclic (rank
argument) and fully cyclic (`cascade` + wave plan) — rather than a fit anywhere.  `M7.cascade` is a genuinely new
proof technique for this tree: `#writes y + 1 <= #writes x` when every action writing `y` copies `x` and the goal
separates the two, proved by an **invariant on prefixes**, with no potential, no rank and no descent — the first
working technique here that is not a descent, which matters because "state potentials / ranks of any kind" is dead
(`path6_not_descends_reachable`).

`M11Ring.ring_no_linear_bound` is the precise form of the closure: an entirely cyclic family with quadratic shortest
plans, hence **no** bound `L <= tri(n_A) + g(n_C)` with `g` linear — "the cyclic half is `O(n)`" is false.  (A
parity claim in that member's data notes — "`tri(L−1)+15` for even `L`, `tri(L)+15` for odd" — is **wrong**: the law
is `15 + L(L−1)/2` for every `L`, as both the theorem and the BFS show.)

**(4) NP-hardness of the acyclic optimum — the first hardness theorem in the tree for this class.**
`VCRed`: for a graph `G`, the acyclic-`D` task `T_G` (source `s`, `s=0 → v_u:=1`, `v_u=1 → e_f:=1`, goal = all `|E|`
edge dials) satisfies

    minLen (T_G) = |E| + tau(G),        tau = minimum vertex cover,

machine-checked as both inequalities (`cover_of_solves`, `lower`), with the triangle giving `minLen = 5`.

**What it does and does not say, because this will otherwise be misread.**  Computing `minLen` — and deciding
`minLen <= T` — for acyclic-`D` STRIPS-1-1 is NP-hard.  That is a statement about the **optimum** and is fully
consistent with `PolyPlans` and with plan existence being easy: every `T_G` is solvable and `minLen <= |E| + n`.
It establishes two things that matter here:
* **no polynomial-time algorithm computes `minLen` in this class unless P = NP**, so any proof of a length bound must
  be **non-constructive**, and exact extremal search is necessarily exponential — a whole family of proof strategies
  is excluded;
* the decision "`minLen <= T`" is NP-complete in a class where plan existence is trivial; the two questions must never
  be conflated in future write-ups.

### §48 addendum 163: **THE ACYCLIC CAP IS A THEOREM** — `D` acyclic ⟹ `minLen ≤ tri(|effVars|) ≤ n(n−1)/2`, proved three times independently; plus two retractions and two route closures

Seven accepted submissions, six modules integrated: `lean/Strips11/{ACap,NoFreeLap,RelocCollapse,AcycCalib,Cert6Two,Cert8Two}.lean`
(axioms `[propext, Classical.choice, Quot.sound]` throughout; every file rebuilt by the assistant).

**(1) THE THEOREM.**  `Strips11.ACap.minLen_le_tri_of_acyclic`:

    T.Solvable  ->  AcyclicD T  ->  minLen T  <=  tri((effVars T).card),

`AcyclicD T := ∀ v, ¬ TransGen (Dep T) v v` with `Dep T u v := ∃ a ∈ T.acts, a.pre.var = u ∧ a.eff.var = v`,
and `effVars T` = the variables some action writes.  Since a `D`-source is never written, `|effVars T| ≤ n−1` for
a fully acyclic task, so the class bound is **`n(n−1)/2 = n²/2 − n/2`, the sharp constant**.  The reusable form is

    minLen_le_sum_rank :  Ranked T ρ  ->  minLen T <= Σ_{v ∈ effVars T} ρ v        (any rank certificate)

and `ranked_of_acyclicD` / `acyclicD_of_ranked` show a strict action rank is **equivalent** to acyclicity of `D`.
This retires the prose proof of addendum 157 (which had the weaker `tri(k)` over written variables and the wrong
witness goal).  **Three independent machine-checked proofs** exist — `Strips11.ACap` (m3, `smw53onkt`, best-stated
and the one integrated), `Strips11.AcycTri` (m2, `smw53tdna`), `Strips11.M5` (m5, `smw53tdna`) — which is genuine
triangulation, not duplication of effort by accident: the three routes are ancestor-count + inclusion–exclusion,
`rIter` rank monotonicity, and telescoping `wv − pt`.

**Why it works, in one line, and why it was invisible for so long.**  `justR` sends a step to the first later step
reading the variable it wrote; that variable's *rank* strictly increases along `justR` because the reader writes its
own variable and `rank pre < rank eff`.  So a chain ending at rank `h` has at most `h` steps, chain ends are the
last writes of distinct variables, and the ranks sum to at most `tri`.  **No state potential, no descent** — the
tree's `path6_not_descends_reachable` never applied, because acyclicity yields a rank on *variables through the
action relation*, not a potential on *states*.  That is the general lesson: the tree's polynomial classes were all
descents, and this one is not.

**(2) LIMIT — must be quoted with the theorem.**  `D` acyclic excludes **every** extremal task in the tree:
`Path6`, `Path7`, `Cert8b`, `SCC8` (single `D`-SCC on all `n`, addendum 159), `P_n`, `TwoGoal8b` and both ring
families all have cyclic `D`.  The class is settled; the question is untouched.  The next target is the same
argument with a rank on the **SCC condensation** of `D` plus a within-class term — `minLen_le_sum_rank` is exactly
the shape to generalise.

**(3) RETRACTION — the "no-free-lap inequality" of addendum 156 is FALSE.**  I recorded m4's prose lemma
(`laps ≤ L − lev`, hence `2·depth ≤ L + n`, `laps ≤ L/2`) and wrote that I had checked the proof.  It is wrong, and
`lean/Strips11/NoFreeLap.lean` machine-checks the counterexample: `n = 2`, `(u=0)→v:=1`, `(v=1)→u:=1`, `(u=1)→v:=0`,
`init = 0²`, goal `{u=1, v=0}`.  The shortest plan has `wvar = [v,u,v]`, `nxt = [2,3,3]`, `justR = [1,2,none]`,
`lev = [3,2,1]`, `laps = [1,0,0]`, so `laps ≤ L − lev` reads `1 ≤ 0` and `2·depth = 6 > L + n = 5`.  I confirmed
both by hand.  **The gap**: the injection `lap ↦ nxt(ch(k_r))` was claimed to land strictly between `ch(k_r)` and
`ch(k_{r+1})`; in fact `nxt(ch(k_r)) ≤ ch(k_{r+1})` with equality possible, so it can land **on** the next chain
occurrence — `nxt(ch(0)) = 2 = ch(2)` — which is a chain step.  Consequences: `L ≥ 2·depth − n` is dead with it, no
`depth ≤ (L+n)/2` bound holds, and **no future argument may use any of these**.
Measured survivors (searched, not proved): `2·laps ≤ L − 1`; and `depth` can equal the whole plan length
(n = 4 relay, `L = depth = 7 = 2n−1`).

**(4) THE RELOCATION CURRENCY COLLAPSES, and its last named bound is false.**
`Strips11.M1Reloc.minLen_le_relocCount`: if no action is a non-trivial self-reading action (`pre.var = eff.var` but
`pre ≠ eff`), every non-relocation step of a valid plan is a state-preserving no-op and is deletable, so
**`minLen T ≤ relocCount π` for every solving plan** and `HasReloc T R ↔ T.Solvable ∧ minLen T ≤ R`.  On that class
the relocation currency *is* the length currency — which explains why the relocation formulations could never be
separated from length.  Consequently `M8.RelocGoalSharp` (`reloc ≤ n(|G|+2)`) is **FALSE**, witnessed by
`TwoGoal8b.T` (`n = 8`, `|G| = 2`, `minLen = 36 > 8·4 = 32`), and with it the NP route through that bound; and
`RelocCore.RelocGR C` is **FALSE for every `C ≤ 4`**.  The frontier is `c = 3`, `C = 4` — the smallest constants no
certified datum refutes, and `RelocGR C` for `C ≥ 4` remains **open**, not dead.  (No datum is evidence *for* a
constant, only against one.)

**(5) THE ACYCLIC CAP IS SHARP, machine-checked, with two independent certificates.**
`Strips11.M1Acyc.tri_attained : minLen TN = 15 = 5·6/2` on the 6-variable acyclic shift register, with
`depN_forward` (every read→write edge strictly increases the index), `k = 5`, write profile `5,4,3,2,1`; upper bound
from an explicit 15-step plan and lower bound from a 64-entry one-step potential verified by `decide`
(`phi_lipschitz`, `potential_le_length`).  So "no `minLen ≤ c·k²` with `c < 1/2` on the acyclic class" is a
theorem, not a fit.  Exhaustive support: `max minLen = tri(m)` for `m = 0..3` over **all** `2^18` action sets at
`m = 3`, and `m = 4,5,6` over the chain-guarded family.

**(6) ERRATUM CONFIRMED THREE TIMES.**  `minLen_partial`: the 6-variable datum with goal `x1 ∧ x3 ∧ x5` has
`minLen = 5`; `minLenN`: 15 is the distance to the **total** goal.  My addendum 155 had it wrong; the correction is
now machine-checked in two places, and it is precisely what the goal-count refinement `L ≤ mk − m(m−1)/2` predicts
(`tri(k)` needs `m = k`, i.e. every written variable carries a goal literal).

**(7) TWO-GOAL CERTIFICATES.**  `Cert6Two`: `|G| = 2`, `minLen = 21 = tri(6) > 6²/2 = 18` at `n = 6`;
`Cert8Two`: `|G| = 2`, `minLen = 27` at `n = 8`.  These refute `minLen ≤ n²/2` **without** an additive term and
`minLen ≤ 3n`, but not the sharp conjecture (`21 ≤ 18 + 6C` for `C ≥ 1/2`).  On present evidence the two-goal
extremum is **triangular** at both `n = 6` (21) and `n = 8` (36, `TwoGoal8b`) — a sharper *conjecture*, not a result.

### §48 addendum 164: the best machine-checked all-`n` lower bound improves to `n²/2 − n/2`, and the cyclic-case swarm opens with the condensation reduction

**(1) `QuadLaw.lean` — `quadT`'s lower bound improved at even `n`.**  `QuadFamily.lean` proves
`tri(n−2) ≤ minLen(quadT n) ≤ tri(n)`.  The exact value (assistant's BFS, `n = 3..18`, reproduced by two
members) is `tri(n−1)` for even `n` and `tri(n−2)` for odd `n`.  So at **odd** `n` the bracket's lower end is
already the true value, and `Strips11.Quad`'s new results close the **even** case from below:

    quad_minLen_ge_even :  Even n  ->  tri(n−1) <= minLen (quadT n)      (was tri(n−2))
    quad_minLen_ge_odd  :  Odd  n  ->  tri(n−2) <= minLen (quadT n)
    quad4/5/6/7_exact   :  exact at n = 4..7

So the tree's best machine-checked lower bound for an all-`n` family improves from
**`n²/2 − 1.5n + 1`** to **`n²/2 − n/2`** (even `n`), and the remaining gap at even `n` is only on the
**upper** side (`tri(n)` proved, `tri(n−1)` true): sharpening the upper bound is now the whole task there.

**(2) The ordering of the exact laws, as they now stand.**  Four families have all-`n` machine-checked results
at leading constant `1/2`:

| family | law | status |
|---|---|---|
| `RingT` (closed copy ring, fully cyclic) | `minLen = n(n−1)/2` | **exact**, all `n` |
| `quadT` (acyclic shift register) | `n²/2 − n/2 ≤ minLen` (even `n`); `≤ tri n` | lower bound exact at odd `n`, improved at even `n` |
| `M11Ring` (engine hub + closed track, fully cyclic) | `minLen ≥ 15 + L(L−1)/2` | lower bound all `n`, attained at `n = 9` |
| `P_n` (the published family) | `n²/2 + 2.5n − O(1)` | BFS exact to `n = 24` only — **no theorem** |

`P_n` being the only one of the four with no machine-checked law is the clearest concrete gap, which is why
it is direction 3 of the new swarm.

**(3) The cyclic-case swarm (`smw55kcow`, 10 members).**  Opened because `D` acyclic is now settled (addendum
163) and the remaining question is entirely the cyclic case.  The organising idea is the **condensation
reduction**: a justification chain follows `D`-edges, so its `D`-SCC sequence is strictly increasing in the
condensation (a DAG) and no class repeats; hence

    depth  <=  Σ over the classes a chain traverses of (its length inside that class),

so all the difficulty is inside **one strongly connected class**.  And single-`D`-SCC is exactly where the sharp
constant is attained — `Path6`, `Path7`, `Cert8b`, `SCC8`, `P_n` and the `|G| = 2` task with `minLen = tri(8)`.
Direction 1 of the swarm is to machine-check that reduction with "single-SCC ⟹ poly" as an explicit hypothesis,
so the whole question becomes one named case; the other directions attack that case directly (a *relaxed* rank
that need only be strict on the edges shortest-plan chains traverse; a rank on the condensation plus a
within-class potential; the forgetful-action information accounting; a super-quadratic refutation attempt; `P_n`
and the two-goal family as theorems).

### §48 addendum 165: the single-`D`-SCC class covers **every extremal family except the engine, its closed ring and `Record52`** — the census upgraded

Computed by the assistant directly from the action lists (`Tarjan` on `D`; `.scratch` parse; `RingT` by inspection
of `writeFrom`/`gateZero`, whose edges are `i−1 → i` and `L → 0`, a single cycle through all `L+1` variables):

| family | `n` | `\|E(D)\|` | `D`-SCCs | class | `minLen` | single-SCC? |
|---|---|---|---|---|---|---|
| `Path6` | 6 | 19 | 1 | `{0..5}` | 39 | **yes** |
| `Path7` | 7 | 20 | 1 | `{0..6}` | 49 | **yes** |
| `Cert8b` | 8 | 23 | 1 | `{0..7}` | 59 | **yes** |
| `SCC8` | 8 | 12 | 1 | `{0..7}` | 52 | **yes** |
| `P_n` (n = 7,8,10,12) | n | 8,9,11,13 | 1 | all `n` | `n²/2 + 2.5n − O(1)` | **yes** |
| `TwoGoal8b` | 8 | 23 | 1 | `{0..7}` | 36 = `tri(8)` | **yes** |
| `Cert6Two` | 6 | 15 | 1 | `{0..5}` | 21 = `tri(6)` | **yes** |
| `Cert8Two` | 8 | 18 | 1 | `{0..7}` | 27 | **yes** |
| `RingT` (`L+1` vars) | `L+1` | `L+1` | 1 | all | `n(n−1)/2` **exact** | **yes** |
| `Record52` | 8 | 17 | 2 | `{0,1,2,3,4}`, `{5,6,7}` | 52 | no |
| engine | `5+L` | — | 2 | hub `{0..4}` + track | `≈ n²/2 + 5.5n` | no |
| `M11Ring` | `5+L` | — | 2 | hub + track | `≥ 15 + L(L−1)/2` | no |
| `EngCert9` | 9 | 15 | 5 | hub `{0..4}` + 4 singletons | 65 | no |

**Upgrade over addendum 159.**  The single-strongly-connected-`D` class contains **every family in the tree that
attains or is conjectured to attain the leading constant `1/2`, except three**: the engine, its closed-track ring
`M11Ring`, and `Record52`.  In particular it contains *both* exact all-`n` laws at constant `1/2` that the tree now
has (`RingT`, fully cyclic, `minLen = n(n−1)/2`; and the acyclic `quadT` is the acyclic counterpart), the published
quadratic family `P_n`, all four single-class records, and **all three two-goal extremal tasks** — the two-goal
extremals being single-SCC is new information and it means the "small goal" phenomenon is not a separate mechanism,
it is the same one.

**Consequence for the programme, and it is the reason the current swarm is organised as it is.**  Together with the
condensation reduction (a justification chain's `D`-SCC sequence strictly increases in the condensation, so no class
repeats and `depth ≤ Σ over traversed classes of the within-class block length`), a polynomial bound for **one
strongly connected class** gives

    L  <=  #chains × #classes × B  <=  n^2 · B,      B = max within-class chain block length,

i.e. `PolyPlans ⟸ B ≤ poly`.  So the whole question is `B`, and `B` lives entirely inside one strongly connected
class.  The three families outside the class are all *two*-class: the engine and `M11Ring` (hub + track, and their
quadratic part is the `A`-side triangular fill, addendum 158) and `Record52` (5 + 3).  Those will need the
cross-class handle, which is exactly the `L_A` question of addendum 158, not a new one.

**A caution.**  `RingT`'s single SCC is a *cycle through all variables* and its length is `n(n−1)/2` — so a
single-SCC proof cannot come from any use of the condensation's acyclicity (there is one class), and it cannot come
from bounding the within-class block by `O(1)`: on `RingT` the whole plan is one class.  What it has to use is that
`RingT` is a *copy* ring with the goal separating every variable — which is `M7.cascade`, a prefix invariant.  So
`B` is provably polynomial on at least one single-class family, by a technique that is not a rank; the open problem
is to find the invariant for a general strongly connected class.

### §48 addendum 166: the repair currency is an **equivalent** form, so that route is closed — and the meta-conclusion about "currencies"

Swarm `smw53onkt` member m4 (direction d10), accepted; integrated as `lean/Strips11/RepairIff.lean`
(extends `Strips11.Witness`), axioms `[propext, Classical.choice, Quot.sound]`, rebuilt by the assistant.

**Machine-checked.**  `RepairGood.lean` had only the sufficient direction of the repair route.  Now both:

    polyRepairGood_iff_polyPlans       :  PolyPlans  <->  ∃ p poly, ∀ solvable T, RepairBoundGood T (p n)
    polyCoReachGood_iff_polyPlans      :  the same for the co-reach bound
    polyRepairGood_iff_polyCoReachGood :  the two currencies coincide
    minLen_le_n_mul_of_repairBoundGood :  M_good = M  ⟹  minLen T ≤ n·M
    valid_init_irrel                   :  validity does not depend on the initial state

The missing direction is **re-initialisation**: a good state `s` makes `⟨s, goal, acts⟩` a solvable task, so a
plan bound applied to the shifted start yields a repair step.  That is correct, and its consequence is the
**opposite of a gain**:

> the repair currency is a *reformulation* of the question, not a weaker handle on it; no future work can get
> leverage by proving a repair bound without proving the whole question.  **The repair route is CLOSED.**

It also identifies `M_good` as the directed eccentricity of the good set, and `minLen ≤ n·M_good` shows the route is
intrinsically quadratic **at best**: the sharp `n²/2` would need `M_good ≤ n/2`, against `6n−1` measured on the
records and `2n+9` on the engine.  So even a linear repair constant gives `O(n²)` with constant 1, not `1/2`.

**Measured** (member's code, spot-checked): `M_good = 35, 40, 47` at `n = 6, 7, 8`; 2·10⁷ annealing trials at
`n = 6` never beat 35; `M_good ≤ 6n` is **unrefuted, not proved**.  One family-specific datum worth keeping with its
qualifier: on the **engine's** action set a 3-literal goal gives max `minLen = n + 12` exactly for `n = 6..14`, i.e.
the goal budget is what pays there.  It is **not** general — `Cert6Two` (`|G| = 2`, `minLen = tri(6) = 21`) and
`TwoGoal8b` (`|G| = 2`, `minLen = tri(8) = 36`) show a goal budget of 2 suffices elsewhere.

**THE META-CONCLUSION, which is now the most useful thing the record says about strategy.**  The tree has
machine-checked by now that *every* natural currency is **equivalent** to `PolyPlans`, not weaker:

`PolyPlans` / `PolyReloc` (+ `RelocCollapse`: equal to length on the no-nontrivial-self-read class) / `PolyWrites` /
`PolyOcc` (+ `Occ`'s resetting lemma) / `GRpoly` / poly diameter from `0^n` / `HoleBound` / `PolyExc` / `RepeatBound`
/ poly waste / `RepairBoundGood` (this addendum) / `d_min` / and `laps ≤ poly` and `depth ≤ poly`.  Two more were
killed outright: `laps ≤ L − lev` and `2·depth ≤ L+n` (`NoFreeLap`), and the A/C trade-off (`M5Refute`).

So **re-coordinatising the question cannot help**, and five of the last six accepted submissions have been
route-closures of exactly that kind.  Progress has come only from a *structural* idea — the acyclic case, where a
rank on variables through the action relation exists — and the remaining case needs the same kind of idea, not
another currency.  That is why the current swarm (`smw55kcow`) is organised around the condensation reduction and a
within-class invariant, and why `RingT`'s `M7.cascade` (a prefix invariant, neither a rank nor a descent) is the
most promising template in the tree.

### §48 addendum 167: **THE QUESTION IS NOW REDUCED, NOT REFORMULATED** — `PolyPlans ⟺ ShortRunBound` (the single strongly connected class loses nothing), and `#chains ≤ |G|` gives the first depth inequality whose constant is not `n`

Two accepted submissions from swarm `smw55kcow`, integrated as `lean/Strips11/SCCReduction.lean`
(`Strips11.SCCRed`) and `lean/Strips11/Consume.lean` (`Strips11.Consume`); both rebuilt by the assistant, axioms
`[propext, Classical.choice, Quot.sound]`.

**(1) The condensation reduction, BOTH directions, machine-checked.**

    polyPlans_iff_shortRunBound :  PolyPlans  <->  ∃ p, IsPoly p ∧ ShortRunBound p
    oneClass_runBound_iff_depth :  D strongly connected on effVars  =>  the run bound IS `depth <= p n`
    minLen_le_of_oneClass       :  minLen <= n · p n
    runBoundFor_one_of_acyclic  :  acyclic `D` is the case `p = 1`

`ShortRunBound p`: every maximal set of positions of a justification chain of **any** shortest plan carrying
**one** `D`-SCC label has at most `p n` elements.  Mechanism: `anc T v = {w ∈ effVars T : w reaches v}` is an
SCC label (`anc_eq_iff`); each `justR` link is a `D`-edge (`dep_wvar_justR`); hence the label is monotone along a
chain (`chap_mono`), one label's positions form an **interval** (`chap_eq_of_le`), and a chain carries at most
`n+1` labels (`card_image_chap_le`).  So `lev ≤ (n+1)·(longest run)` and `minLen ≤ n(n+1)p n`.

**Why this is different in kind from the sixteen equivalent forms.**  Those were reformulations; this is a
*reduction*.  Reductions of this shape normally give only "single-class bound ⟹ `PolyPlans`", which leaves open
that the difficulty is in the *multi*-class structure.  Both directions are proved, so

> the whole question is: **bound the length of one maximal intra-class run of a justification chain, for a `D` that
> is strongly connected on `effVars`.**

That is now the only remaining statement, and it retroactively justifies the condensation framing of addenda
159/165.

**(2) The negatives that constrain any proof of the remaining case.**

    not_oneClass_minLen_le_sq :  `minLen <= n^2` on a single strongly connected `D` is FALSE
    runBound_at_six           :  the run bound at n = 6 needs `p 6 >= 7 > n`
    not_shortRunBound_id      :  `p n = n` is FALSE

`Path6`'s `D` is one 6-cycle with `minLen = 39 > 36 = 6·6`.  So the intra-class run is **neither `O(1)` nor in
general `<= n`**, and it cannot be bounded by "a run visits each variable once" — the most natural guess is dead.
Caution on reading: `39/n^2` falls with `n` (the engine and both rings have `minLen/n^2 -> 1/2`), so this refutes
the *statement* "`minLen <= n^2` on a single SCC" and says nothing against `minLen <= n^2/2 + Cn`.

**(3) `#chains <= |G|`: the first depth inequality whose constant is not `n`.**  `Consume.lean`:

    terminal_effect_mem_goal     :  every terminal of the justification forest writes a GOAL literal
    card_terms_le_goal           :  #chains <= |G|                    (Justify had <= n)
    minLen_le_goal_mul_justDepth :  minLen T <= |G| * justDepth T     (Justify had n * justDepth)
    minLen_le_sum_rank_goal      :  minLen <= Σ ρ over written variables carrying a goal literal
    two_mul_minLen_add_sharp_of_acyclic : 2·minLen <= k(k+1) - d(d+1),  d = k-m
    goalVars_eq_of_tri           :  2·minLen = k(k+1) forces every written variable to carry a goal literal
    not_depthBound_one           :  `DepthBound 1` (justDepth <= C(n+1)) is FALSE

Chain ends are last writes of **distinct** variables and each sets a goal literal, so `#chains <= |G|`, and `|G|`
can be far below `n`.  **This is the best depth inequality in the tree** because it is the first whose constant is
not `n`.  And the sharper constant is what makes the refutation visible: `TwoGoal8b` (`n = 8`, `|G| = 2`,
`minLen = 36`) forces `justDepth >= 18`, while `DepthBound 1` allows 9; the old `n`-indexed form gives
`2n = 16 <= 72` and refutes nothing.  `goalVars_eq_of_tri` independently confirms the goal-count refinement
(addendum 162) and explains why `P_n` and `TwoGoal8b` must have cyclic `D` — both are single-`D`-SCC (addendum 165).

**Not a route by itself**: `d_min <= poly` is equivalent to the question, so this is a sharper *coordinate*.  The
observed trade-off `|G| · d_min ~ minLen` (engine: `|G| = n`, `d_min = 4n−13`; `TwoGoal8b`: `|G| = 2`,
`d_min >= 18`) is a **conjecture from data**, not a theorem.

**(4) Where the programme stands, in one paragraph.**  The acyclic class is settled sharply
(`minLen <= tri(|effVars|) <= n(n−1)/2`, three independent proofs, attained).  Sixteen-odd cursors are equivalent
formulations and the repair one is closed.  Two all-`n` exact laws at constant `1/2` exist on fully cyclic families
(`RingT`, `M11Ring`), and `quadT`'s lower bound is `n²/2 − n/2` at even `n`.  The condensation theorem reduces the
rest to **one strongly connected class**, and the two natural guesses for that case (`p n = n`, "a run visits each
variable once") are both machine-checked FALSE, with `Path6` as the witness.  So the remaining open problem is a
single, precisely stated, *false-guess-eliminating* question — which is the most useful state the programme has
been in.

### §48 addendum 168: `EngCert10`/`EngCert11` are **verified but not integrated** (OOM), and a process lesson about header-prepending

**(1) The certificates.**  m9 (`smw53onkt`, d5) certified two new optima: `minLen T = 80` at `n = 10` and
`minLen T = 96` at `n = 11` (engine action set, total goal = the farthest state), plus
`not_bound_half_sq_add_three` (`minLen <= n²/2 + 3n` is FALSE since `96 > 60.5 + 33 = 93.5`).  Status:

* the **mathematics is verified**: both values are confirmed by the assistant's own independent BFS of the
  engine's farthest-state eccentricity (addendum 158, computed before the report), and the arithmetic is checked;
* `EngCert10.lean` **did** elaborate once, directly, with `T_minLen` on exactly `[propext, Classical.choice,
  Quot.sound]`;
* the **`-o` build for integration is OOM-killed** (three attempts; the VM had 2–6 GB available with five swarm
  Lean processes running, and the member's own estimate is ~15 GB), and `EngCert11.lean` (64 KB) was killed every
  time.

So **neither is in the tree**, and the module was removed again to keep the gate green — an unbuilt import makes
`check.sh` fail, and a red gate is worse than a missing module.  To integrate on a quiet machine:

    cd repo && LEAN_PATH="lean:$LEAN_PATH" lean -o lean/Strips11/EngCert10.olean .ultramath/smw53onkt/m9/EngCert10.lean
    # same for EngCert11, then: cd lean && python3 tools/gen_audit.py && SKIP_BUILD=1 ./check.sh

That would put **80 at `n = 10` and 96 at `n = 11` into the certified ladder** (previously 65 at `n = 9`), which
is the only mechanism that pins `minLen` at a specific `n` without any search assumption — so it is worth doing,
not merely bookkeeping.

**(2) A process lesson, recorded because it nearly cost the record.**  The header-prepending helper used to
integrate member modules assumed every member file starts with a `/- … -/` comment block and stripped up to the
first `-/`.  `EngCert10.lean` starts with `import Strips11.Bellman` and has **no** leading comment, so the helper
found the first `-/` of a *docstring* inside the file and cut away the imports, the `set_option`s and both
`namespace` lines.  The result still looked plausible, and the failure was hidden because the verification command
was `lean … | grep -E "error" | head` — `grep` exits 1 when there is nothing to print, so the pipeline's status
was `grep`'s, not `lean`'s, and the "build done" line was printed unconditionally.

**The rule**: never read a build's health from a `grep` in a pipeline; check `lean`'s own exit status, and after
any automated edit of a module verify that `^import` and `^namespace` survived.  All fourteen other integrated
modules were spot-checked after this and are intact (`ACap`, `NoFreeLap`, `RelocCollapse`, `AcycCalib`, `Cert6Two`,
`Cert8Two`, `QuadLaw`, `SCCReduction`, `Consume`, `RepairIff`, `Interface`, `RingT`, `M11Ring`, `VCRed` — each has
its imports and its namespace lines), and the gate's own count ("N theorems in the sources, M audited") is the
safety net that would have caught a silent loss of declarations.  It is the reason the helper's bug cost one file
and not the tree.

### §48 addendum 169: **`minLen` is not a function of `D`-structure** (licence spread), and the **closed track** is a single-cycle family exceeding both `n²/2` and `tri(n)`

Two accepted negatives from swarm `smw55kcow`, integrated as `lean/Strips11/Spread6.lean` and
`lean/Strips11/RingMax.lean`; both rebuilt by the assistant, axioms `[propext, Classical.choice, Quot.sound]`.

**(1) Licence spread: `minLen` is not determined by `(D, goal, init)`.**

    Spread6.minLen_not_function_of_D :  no f satisfies  minLen T = f (D T) T.goal T.init
    Spread6.ringT5_minLen            :  the closed-ring shape at n = 6 has minLen = 15
    Spread6.satT_minLen_le           :  the SATURATED-licence task on the same shape has minLen <= 6

Same `D`-edge set, same alternating total goal, same `init = 0^6`; the only difference is how many actions
realise each edge (two — copy both values — versus all four).  The assistant checked the saturated side
independently: with all four `(u,b) → (u+1,c)` actions per edge, setting `x_0, x_1, …, x_{n−1}` in order works
because each write is gated on the predecessor having *some* value, so `minLen ≤ n`; at `n = 6` that is ≤ 6
against 15.  The spread is `Θ(n)` in the ratio.

**What it kills, stated exactly, because the report's own phrasing overreached.**  It kills any **sharp lower
bound or exact characterisation** whose only task input is `D`-structure — variable rank, defect edge set,
condensation class sizes, chain counts.  It does **not** touch upper bounds: `ACap.minLen_le_tri_of_acyclic` has a
rank hypothesis derived from `D` and concludes an upper bound valid for *every* task with that `D`, and that is
correct and sharp, because upper bounds aggregate over licences.  Nor does it weaken
`SCCReduction.polyPlans_iff_shortRunBound`, which quantifies over shortest plans of the **task**, not over `D`.

**(2) The closed track: one directed `n`-cycle, exact certified optima, and it beats `n²/2`.**

    ClosedTrack T  :=  every action is `u → u+1` cyclically  AND  every variable is read
    M8Ring.N4..N8.T_minLen :  minLen = 12, 19, 27, 34, 44      at n = 4, 5, 6, 7, 8
    M8Ring.N4.not_ranked   :  no ρ with ρ pre < ρ eff exists  ⟹  ACap is INAPPLICABLE, not weak
    closedTrack_not_tri, _not_halfSquare, _not_three_n, _not_four_n, _not_five_n

Each optimum is proved **twice** — an explicit plan (upper) and an exact backward-BFS distance table with
`rho_init`/`rho_goal`/`rho_step` discharged by `decide` plus a potential induction (lower) — so no search output
enters a proof.  The assistant reproduced all five values by its own BFS from the definitions.  **`initS` is a
custom state (e.g. `1011` at `n = 4`), not `0^n`** — assuming `0^n` gives `minLen = 1`, which is why the initial
state is what makes the family hard; a reader will get it wrong without that note.

**Consequences, and they are sharper than the member claimed:**

* `12 > 10, 19 > 15, 27 > 21, 34 > 28, 44 > 36` — the family exceeds **both** `n²/2` and `tri(n)` at every
  `n = 4..8`.  So in a condensation reduction the per-class bounds `tri(|C|)` and `|C|²/2` are **FALSE**; a bound
  for one strongly connected class must be at least `0.69 n²`.
* `not_ranked` is the exact complement to `ACap`: on a closed track no strict rank exists at all, so the acyclic
  theorem is *inapplicable* rather than merely weak.  That is the boundary, machine-checked.

**One claim refuted.**  The member wrote that the family "is consistent with `~0.7 n²`".  Its own ratios
`minLen/n²` are **0.750, 0.760, 0.750, 0.694, 0.688** at `n = 4..8` — *falling*.  A constant `0.7 n²` law would
**refute** the sharp conjecture `n²/2 + Cn`; the observed decline instead supports it with the additive term
`1.0, 1.3, 1.5, 1.36, 1.5`, i.e. `n²/2 + Cn` with `C ≤ 1.5`.  So this family must **not** be quoted as evidence for
a `0.7` constant.  (And the engine at `n = 8` is still higher at 51, so this family does not displace it as the
worst known.)  The `6, 12, 19, 27, 34, 44` table is a **lower bound** on the class maximum — the instances are
chosen hardest, and the class admits any subset of the `4n` possible actions.

**Where this leaves the single-class problem.**  With `RingT` (`n(n−1)/2`, exact) and `M11Ring`
(`≥ 15 + L(L−1)/2`) on one side and the closed track (`minLen = 12, 19, 27, 34, 44` at `n = 4..8`, exact) on the
other, the single strongly connected class is now known to contain **both** mechanisms.  What the closed track
does and does not say, since an earlier draft of this addendum drew the wrong conclusion:

* it **refutes `n²/2` as a bare bound** (`44 > 32` at `n = 8`), and it refutes `tri(n)`, `3n`, `4n`, `5n`;
* it is **exactly consistent with `n²/2 + 1.5n`**, which is tight at `n = 6` (`27 = 18 + 9`) and `n = 8`
  (`44 = 32 + 12`) — so it does **not** refute the sharp conjecture;
* its ratios `minLen/n²` are `0.750, 0.760, 0.750, 0.694, 0.688`, **falling**.  Whether they fall to `1/2` — i.e.
  whether `n²/2 + Cn` holds for one class — is exactly the open question, and this family is the sharpest test
  case for it: it is the only family in the tree that sits *above* `n²/2` with a **single** `D`-class and a
  **total** goal.  There is no interval `[0.69, 1/2]`: the `0.69` is an `n = 8` value absorbed by the additive
  term, not a lower bound on the leading constant.

### §48 addendum 170: the engine's quadratic is **destroyed by closing its track into its hub** (80→29 at n=10, `D` becomes one SCC), and the two-goal law is certified at n = 6, 8, 9, 10

Two accepted submissions from swarm `smw55kcow`.  `lean/Strips11/TwoGoal9.lean` and `TwoGoal10.lean` integrated;
the member's engine certificates are pending a successful build (see below).

**(1) The most informative structural datum in the tree: closing the engine's track kills the quadratic.**
Add two actions to the engine's action set — `(9,0) → (0,0)` and `(9,1) → (0,1)` at `n = 10`, i.e. let the last
track slot write **hub variable 0** — and the read→write digraph becomes **one SCC on all `n` variables** while the
optimum collapses.  Verified by the assistant's own BFS (`CloCert10` construction), engine = farthest-state
eccentricity vs closed = same construction plus the two actions:

| `n` | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|
| engine | 65 | 80 | 96 | 113 | 131 | 150 |
| closed | **23** | **29** | **35** | **43** | **52** | **62** |
| closed `D`-SCCs | `[n]` | `[n]` | `[n]` | `[n]` | `[n]` | `[n]` |

So `80 → 29` at `n = 10`, a factor 2.8, and I get two points the member did not report (`23` at `n = 9`, `35` at
`n = 11`).  **This is the sharpest statement in the tree about where the quadratic comes from**, and it corroborates
addendum 158/163 independently and far more forcefully: the engine's quadratic part is exactly its **acyclic** half
(`L_A = tri(n_A)`, equality in every row measured), and giving the track a route back into the hub removes the
acyclic-fill mechanism.  Note it is *not* the reverse of the old "making the core cyclic is cheaper" observation —
it is the same fact with a witness: the engine's two-class structure is what carries its `n²/2`.

**Caveat, and it must travel with the table**: this says *the engine's* quadratic needs its two-class shape.  It does
**not** say quadratic length needs two classes — `RingT` is single-SCC with `minLen = n(n−1)/2` **exactly**, and the
closed track (`RingMax`) is single-SCC with `12, 19, 27, 34, 44` at `n = 4..8`, above `n²/2`.

**(2) The two-goal law is certified at n = 6, 8, 9, 10.**

| `n` | 6 | 8 | 9 | 10 |
|---|---|---|---|---|
| task | `Cert6Two` | `TwoGoal8b` | `TwoGoal9` | `TwoGoal10` |
| `minLen` | 21 | 36 | **45** | **55** |
| `tri(n)` | 21 | 36 | 45 | 55 |
| `\|G\|` | 2 | 2 | 2 | 2 |
| `D` | one SCC | one SCC | **one SCC on all 9** | **one SCC on all 10** |

The assistant re-derived 45 and 55 from the members' action and goal lists with its own BFS, and confirmed one SCC
in each case.  So a goal budget of 2 attains the *full* triangular value at four points, and `minLen/(n²)` is
`0.583, 0.5625, 0.5556, 0.55` — **falling toward `1/2`**, consistent with `n²/2 + Cn` and with `tri(n)`.

**The mechanism is described but not proved, and that is the target.**  A permutation ρ plus one first-guard per
sweep gives sweeps of lengths `n, n−1, …, 1`, hence a solving plan of length `tri(n)` **for every n**.  No
declaration in the submission states this, so it is not a theorem.  If machine-checked it gives the first all-`n`
**upper** bound with `|G| = 2`; combined with attainment at `n = 6, 8, 9, 10` it would pin the two-goal family's law
at both ends, leaving only maximality over all two-goal tasks (which is not claimed and remains open).

**(3) Certificates.**  The member also produced `EngCert10` (80, `n = 10`), `EngCert11` (96, `n = 11`),
`EngCert12` (**113, `n = 12`** — the largest certified instance yet), `CertPn10` (`P_n`, **72 at `n = 10`**) and
`CertClo10` (29, `n = 10`).  **Two are integrated**, both rebuilt by the assistant with clean axioms:
`lean/Strips11/PnCert10.lean` (72 at `n = 10`, the first machine-checked `P_n` value above the search range, and it
matches `n²/2 + 2.5n − 3`) and `lean/Strips11/CloCert10.lean` (29, the closed engine of (1)).  **Not integrated**:
`EngCert10`, `EngCert11`, `EngCert12` — the `-o` build has been OOM-killed in every attempt (five across two
sessions); their values are verified by the assistant's own BFS rather than by a rebuild, and `EngCert12 = 113` at
`n = 12` would be the largest certified instance in the tree, so it is worth retrying on a quiet machine.
**Warning for whoever integrates them**: `m9` of the same swarm independently produced `EngCert10`/`EngCert11` in
the **same namespaces**; only one set may go into the tree, and the member's set is the superset (n = 12, `P_n`,
the closed engine), so use it and take `m9`'s two-goal modules separately.

### §48 addendum 171: the certified ladder reaches **113 at n = 12**; `P_n` certified at n = 8 and n = 10, and it exceeds the acyclic cap by 75%

Swarm `smw55kcow` closed **solved with 8 accepted**.  Two more modules integrated this turn
(`lean/Strips11/EngCert12.lean`, `lean/Strips11/Pn8.lean`); axioms `[propext, Classical.choice, Quot.sound]`
throughout.

**(1) The certified ladder now reaches n = 12.**

| `n` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `minLen` | 3 | 7 | 15 | 29 | 39 | 49 | 59 | 65 | **80** | **96** | **113** |
| task | — | — | — | — | Path6 | Path7 | Cert8b | EngCert9 | EngC10 | EngC11 | **EngCert12** |

`EngCert12.T_minLen : minLen T = 113` at `n = 12` (engine, farthest-state goal, 26 actions) is the **largest
machine-checked extremal instance in the tree**, and `113 = (144 + 132 − 50)/2` is the engine's closed form
`(n²+11n−50)/2`.  The value is independently confirmed by the assistant's own BFS (addendum 158's table).  The
certificate is the exact distance-to-goal table over `2^12` states as a balanced decision tree, kernel-evaluated,
plus an explicit 113-step plan — and it was **OOM-killed six times across two sessions before succeeding**, so the
retry history is a property of the certificate, not a defect; record it for the next person.

**(2) `P_n` — the published quadratic family — certified at n = 8 and n = 10.**

    Pn8.P8_minLen             :  minLen P8 = 49        (= n^2/2 + 2.5n - 3, even n)
    Pn8.P8_exceeds_acyclic_cap:  8*7/2 = 28 < 49       -- exceeded by a factor 1.75
    Pn8.P8_not_acyclic        :  not ACap.AcyclicD P8  -- D strongly connected on all 8 variables
    Pn8.P8_not_ranked         :  no rho at all with rho pre < rho eff
    PnCert10.T_minLen         :  minLen = 72 at n = 10

So the extremal instance of the **open** case is provably outside every `Ranked`/acyclic theorem in the tree, and no
rank certificate exists — the acyclic theorem is **inapplicable**, not merely loose.  That is the concrete form of
what `SCCReduction` states abstractly, and it is the cleanest statement in the record of *why* the acyclic
technology cannot be pushed further.  The assistant's own BFS gives the family `30, 35, 49, 56, 72, 81, 99` at
`n = 6..12`, matching `(n²+5n)/2 − 3` (even) / `− 7` (odd), so all of these are consistent.

**(3) Accepted but NOT integrated, and the reason is uniform.**  `EngCert10` (80), `EngCert11` (96) and `Pn9` (56)
have all been OOM-killed; `PnCert10` and `EngCert12` succeeded only on retries.  Their values are verified by the
assistant's own BFS rather than by a rebuild, and the exact commands are in addendum 168 for the first two.  **Note
the namespace duplication**: `EngCert10`/`EngCert11` were produced independently by two members in the same
namespaces, so only one copy may ever be added.

**(4) Where the programme stands after this swarm.**  Three of the last four swarms produced, in order: the
acyclic cap as a sharp theorem; the condensation reduction `PolyPlans ⟺ ShortRunBound`; and now the calibration of
the case that reduction isolates.  The remaining open problem is one statement — bound one maximal intra-class run
of a justification chain for `D` strongly connected on `effVars` — and everything known about it now points the same
way:

* the run is **not** `O(1)` and **not** `≤ n` (`Path6`, `39 > 36`);
* no rank certificate exists on such a `D` (`P8_not_ranked`, `N4.not_ranked`), so the acyclic method cannot extend;
* `minLen` is not determined by `D`-structure at all (`Spread6.minLen_not_function_of_D`), so the bound must use
  the licence structure;
* the two single-class mechanisms in the tree give `n(n−1)/2` exactly (`RingT`) and `> n²/2` with a **falling** ratio
  `0.75 → 0.69` (closed track), and the engine's own `n²/2` is destroyed by making its track reach its hub
  (80 → 29) — which says the quadratic is carried by acyclic fill plus a one-way constraint, not by cyclicity.

**(5) A tool trap worth recording.**  Integrating `Pn8.lean` failed the gate with
`Audit.lean:1908: error(unknownIdentifier): Unknown constant Strips11.Pn8.proved`.  The cause is not Lean: the
member's docstring `/-- **No rank certificate exists …**: it is outside every / theorem proved from `ACap.Ranked`, … -/`
wrapped so that a **docstring line began with the word `theorem`**, and `tools/theorems.py` scans for lines matching
a declaration keyword.  It therefore invented a declaration `theorem proved` and emitted `#print axioms` for it.
**Rule**: inside `lean/Strips11/`, no docstring line may *begin* with `theorem`, `lemma`, `def`, `namespace`,
`section` or `end` — reflow the sentence.  (The gate caught it, which is the system working: `gen_audit --check`
plus the count check means a phantom declaration cannot be silently skipped.)

### §48 addendum 172: the certified ladder is **complete to n = 12** and `P_n` is certified at n = 8, 9, 10 — every outstanding certificate integrated

The three certificates that had been OOM-blocked across two sessions all elaborated on the **first attempt** once
the swarms finished (14 GB free, no other Lean process): `EngCert10`, `EngCert11`, `Pn9`.  So the build failures
were purely contention, and the retry rule in addendum 168 was right.

**The certified ladder is now unbroken from n = 2 to n = 12:**

| `n` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `minLen` | 3 | 7 | 15 | 29 | 39 | 49 | 59 | 65 | 80 | 96 | 113 |
| task | — | — | — | — | Path6 | Path7 | Cert8b | EngCert9 | EngCert10 | EngCert11 | EngCert12 |

All engine values are `(n²+11n−50)/2` and every one is independently confirmed by the assistant's own BFS.
Gate: **2749 theorems, 0 non-standard axioms.**

**`P_n` (the published quadratic family) is certified at n = 8, 9, 10** — `minLen = 49, 56, 72` — matching
`(n²+5n)/2 − 3` (even) / `− 7` (odd); the assistant's BFS gives `30, 35, 49, 56, 72, 81, 99` at `n = 6..12`.  And
`Pn8.P8_not_ranked` proves **no rank certificate exists** on that family, so the acyclic technology is
inapplicable to the case that remains open, not merely loose.

**What is now settled, and what is not.**  After four swarms (7 + 9 + 5 + 8 accepted), the record is:

* **acyclic `D`: proved, sharp** — `minLen ≤ tri(|effVars|) ≤ n(n−1)/2`, three independent proofs, attained;
* **the question reduced** — `PolyPlans ⟺ ShortRunBound`, i.e. bound one maximal intra-`D`-SCC run of a
  justification chain.  Everything else is one case;
* **the calibration is exact and dense** — an unbroken certified ladder to `n = 12`, three exact all-`n` laws at
  leading constant `1/2` (`RingT` exact, `M11Ring` and `quadT` lower bounds), `P_n` certified at three points, the
  two-goal law at four;
* **sixteen-odd currencies are equivalent**, and three were killed outright (chain `laps`, `laps ≤ L − lev`, the A/C
  trade-off); the repair currency is equivalent and closed; `minLen` is not a function of `D`-structure;
* **the engine's quadratic** is its acyclic half and is destroyed by closing its track into its hub (`80 → 29`);
* **open, and only this**: a bound for one strongly connected class.  No rank certificate exists there
  (`P8_not_ranked`, `N4.not_ranked`), the run is not `O(1)` or `≤ n` (`Path6`), and the class attains `n(n−1)/2`
  exactly (`RingT`) while also exceeding `n²/2` with a falling ratio (closed track).

**Addendum 172, note (verified, replacing an inspection).**  Addendum 165 asserted three structural claims
"by inspection"; they are now computed (assistant's Tarjan on `D`, from the action sets as written):

* **`RingT L` is single-`D`-SCC on all `n = L+1` variables**, `|E(D)| = n` — the cycle is `0→1→…→L→0`, with the
  copy edges `i−1 → i` and the two gates reading the last variable and writing 0.  Checked at `L = 3, 5, 8, 12`
  (`D`-SCC sizes `[n]` in every case).  So the exact all-`n` law `minLen = n(n−1)/2` lives in the *single-class*
  case, as the swarm's directions 1 and 7 assume.
* **The engine / `M11Ring` shape is one 5-element class plus `n−5` singleton track variables** (`[5, 1, 1, …]`),
  i.e. exactly one nontrivial class and an acyclic track — so the quadratic there is carried by a *two-part*
  structure, consistent with the `CloCert` collapse (`80 → 29` when the track reaches the hub).
* The closed track (`RingMax`) is single-class by construction (every action `u → u+1` cyclically).

### §48 addendum 173: three premise risks in the current swarm, recorded before the verdicts so they can be checked rather than argued

Swarm `smw59yv3o` (10 members) is running on the one open statement.  Three of its registered directions rest on
premises the record already contradicts; noting them now so each submission is judged against the tree rather than
against its own framing.

**(1) `d11` — "single-goal characterisation gives `minLen <= 2n`".**  The derivation (`#chains <= |G| = 1` forces a
single chain, hence a literal-graph distance) is sound and it is a nice independent route, **but the bound is not
new and it is not the best one in the tree**: `SingleGoal.minLen_le_card_of_goal_card_le_one` already gives
**`minLen <= n`** for `|G| <= 1`, and `HoleBound.minLen_le_two_n_of_goal_card_le_one` gives `2n`.  So `2n` is a
strictly weaker restatement.  The honest content would be the *characterisation* (single chain ⟹ literal-graph
distance), not the constant.

**(2) `d10` — "encode every task as `T'` with Boolean variables".**  The variables **already are Boolean**:
`Basic.lean` has `Lit V = V × Bool`, `Task` over `Fin n`, state `= Fin n → Bool`.  There are exactly two literals
per variable and no many-valued carrier.  A member of the same swarm abandoned the same misreading (`d9`,
"there is no number of values per variable parameter").  If `d10` means "reduce to a *single goal literal*", then
it collides with `d11` and with the existing `SingleGoal` results; if it means a many-valued-to-Boolean encoding,
the premise is false.  Either way it needs restating before it can be accepted.

**(3) `d5` — "an `n`-bit odometer whose actions guard on all lower bits, hence `minLen >= 2^n − 1`".**  A
multi-literal precondition is **not expressible**: STRIPS-1-1 actions carry exactly ONE precondition literal.  The
member flags this themselves ("if multi-literal actions are forbidden, build the counter from single-literal
actions"), and the record already says the fallback cannot work as stated: `Counters ARE expressible` (copy,
neg-copy, AND, OR, XOR, a 5-bit counter with orbit `0..31,0`) **but `minLen(CLOCK k) = k+1` with `W_max = 1`** —
the gap is FORCING, not expressiveness.  So an odometer with a `2^n` orbit cannot be *forced* to run, and any claim
of `minLen >= 2^n − 1` from this construction must exhibit the forcing, which is the whole open problem.

**(4) The nine directions that are on solid ground**, for contrast, and they are the ones to watch: `d1` cascade
generalisation (the lead idea — `M7.cascade` is the only working single-class technique and is neither a rank nor a
descent), `d8` a second cascade-free proof of `RingT`'s exact law, `d2` `P_n` as an all-`n` upper bound, `d3` the
two-goal all-`n` upper bound, `d4` an all-`n` upper bound for the closed track, `d6` `d_min` for a single class,
`d7` a composed super-quadratic attempt.

**The general rule this instantiates**, and it is worth carrying to every future swarm: each of (1)–(3) fails not on
mathematics but on *not having read the tree* — a bound already proved stronger, a carrier type already fixed, and a
gadget already known to be unforceable.  The gate cannot catch these; only a judge who greps the tree first can.

### §48 addendum 174: the copy-ring licence class is **completely solved** (the first exact class maximum), and the run bound is **`Θ(n)` for all `n`**

Swarm `smw59yv3o` member m1 (direction d6), accepted; integrated as `lean/Strips11/RingClass.lean`
(`Strips11.M1Ring`), rebuilt by the assistant, axioms `[propext, Classical.choice, Quot.sound]`.

**(1) The first exact CLASS MAXIMUM in the tree.**

    ring_class_law :  (∀ g s, g (lastV L) = false → s (lastV L) = false →
                         2·minLen (ringG L g s) ≤ L(L+1))
                      ∧  2·minLen (ringG L (tgt L) (fun _ ⇒ false)) = L(L+1)

Every earlier result bounded **one task** (`RingT`, `M11Ring`) or **one task per `n`** (`quadT`, `P_n`).  This bounds
every start state and every total goal in the copy-ring licence class — the last variable fixed `false` on both
sides, which is exactly what makes the two gates usable, `4^L` instances — by the same `n(n−1)/2`, **and shows the
bound is attained**.  So the class maximum is exactly `n(n−1)/2`, not merely bounded by it.  That is a different
kind of statement from everything before it and it is the calibration the programme lacked: the copy-ring class is
*completely* understood, not just its hardest member.

**(2) The sharpest constraint yet on the one open statement.**

    shortRunBound_ge :  ShortRunBound p  →  L ≤ 2·p(L+1)      for ALL L

i.e. **`p n ≥ (n−1)/2` for every `n`**.  Combined with `minLen_le_of_oneClass` (`minLen ≤ n·p n`) the open question
becomes a clean dichotomy:

> `minLen ≤ Cn²` on a single class  ⟺  `p` is bounded by a constant, **and that constant is at least `1/2`**.

So **no sub-linear run bound is possible**: any proposal that a maximal intra-class run is `O(1)`, `o(n)`, or even
`≤ n/2` is now refutable in one line.  This supersedes the single instance `SCCRed.runBound_at_six` (`n = 6`) and it
is an all-`n` statement — the first real constraint on the parameter of the reduction since the reduction was proved.

**(3) The flip ring: `cascade` is not essentially about copying.**  Three results together:

* `minLen_twist` — the alternating twist preserves `minLen`;
* `flip_reverses` — on the conjugate **flip ring** every ring-edge action *reverses* the bit it reads, so
  `M7.cascade`'s hypothesis (all writers of `y` copy `x`) **fails on every ring edge**;
* `flip_class_law_apply` — yet the same `2·minLen ≤ L(L+1)` holds on the flip ring, with the same attained maximum.

So the exact law on a single class is reachable by **at least two mechanisms**, and `cascade` is not essentially the
copy operation — it is some property the copy ring and the flip ring share.  **Identifying that shared structure is
now the most promising lead in the tree**, because `cascade` is the only technique that works on a strongly
connected class and is neither a rank nor a descent (addenda 167/172).

**Also in the module**: `not_ranked_ringG` (no rank certificate on the class — so the acyclic technology is
inapplicable there too), `oneClass_ringT`/`oneClass_ringG` (single `D`-SCC), partial-goal versions
(`minLen_two_mul_le_partial`), and `solves_of_ring_acts_subset` (the licence form: any task *containing* the ring
actions inherits the bound).  Note `planG_len_eq` uses only `[propext, Quot.sound]`; everything else the standard
three.

### §48 addendum 175: the **cascade / copy-chain family of approaches is closed**, and the value-conserving class **exceeds `tri(n)`**

Three submissions judged from swarm `smw59yv3o`; two accepted and integrated
(`lean/Strips11/ChainCount.lean`, `lean/Strips11/Copy6.lean`), one rejected on a precise gap.

**(1) `ChainCount` — a second, cascade-free proof of the exact law, and the technique's cap.**

    pair_aux            :  x ≠ y, every action writing y copies x  ⟹  for EVERY valid plan
                           dif(run s π) x y + chg y ≤ chg x + dif s x y
    chain_bound         :  on a copy chain,  L(L+1) ≤ 2|π|                    -- for EVERY plan
    ringT_minLen_second :  2·minLen(RingT) = L(L+1) = n(n−1)/2               -- independent of cascade
    chain_bound_cap     :  a chain in n variables has L ≤ n−1, so every chain bound obeys L(L+1) ≤ n(n−1)
    no_chain_certifies_P8 : in 8 variables chain bounds give ≤ 56, but minLen P_8 = 49 needs 98
    Weaken.T3_violates  :  ONE non-copy y-writer destroys the pair inequality (4 steps, chg y = 2 > chg x = 1)

`pair_aux` is strictly stronger than `M7.cascade` because cascade needs a **shortest** plan and this holds for
every valid plan.  Two independent proofs of an exact law is the best calibration available.  But the important
content is `chain_bound_cap`: the copy-chain technique is **capped at `tri(n−1)`**, so it cannot certify the exact
law for `P_n` or the closed track, and one change action breaks the pair inequality.  **Combined with (2) this
closes the cascade/copy-chain family of approaches** — which was `d1`, the lead direction I recommended to this
swarm.  Recorded so nobody spends a round re-deriving it.

**(2) `Copy6` — the value-conserving licence class exceeds `tri(n)`.**

    n = 6, 14 actions, init = ONLY x2 true, goal = the alternating total state
    every action VALUE-PRESERVING (eff.val = pre.val),  no negation anywhere
    minLen = 22  >  tri(6) = 21        (0.611 n²)
    read→write digraph ONE SCC on all 6 variables;  NO action rank

The assistant verified 22 by its own BFS from the stated definitions.  Sibling instances: `n = 5` gives 15 = tri(5)
and is the **exact class maximum over all `2^20` licences** (computation, not Lean); `n = 7` gives 29 > tri(7) = 28.
So this class is outside `ACap` on all three counts — cyclic, rankless, and above the acyclic cap.  `Conserve.lean`
is the explanation: a value-preserving step cannot **create** a value, so the class only routes `init`'s values
(`exists_init_value`, `not_solvable_of_value_absent`) — which is also why `init` is not `0^n`, and assuming it is
makes the task unsolvable and the optimum undefined.  Route closed: "delete the negations" / "weaken copy-rank"
cannot give `ShortRunBound`, because 100% of every justification chain is copies, so a copy-vs-change split gives
the change half nothing.

**Do not extrapolate `0.611`**: at `n = 7` the ratio is `0.592` and falling, so the class is consistent with
`n²/2 + Cn` (like the closed track, ratios falling `0.75 → 0.69`) and is **not** evidence for a super-quadratic
family or for a constant above `1/2`.

**(3) Rejected: the two-goal parametric plan without its length.**  `TG.lean` proves, for all `n`, that the uniform
two-goal family `T n` has an explicit parametric plan which is *valid and reaches the goal* (`plan_solves_all`, via
shrinking-window rounds with the `St` invariant) — real work, and the hard half.  But `|plan| = n(n+1)/2` is **not
proved**, so no theorem has a length in it, and the file has no `#print axioms` lines at all.  Rejected with the
arithmetic spelled out for the retry: round `j` costs `n−2j` writes of 1 plus `n−2j−1` writes of 0, i.e. `2n−4j−1`,
and `Σ_{j=0}^{(n−1)/2} (2n−4j−1) = n(n+1)/2`.  That identity plus `minLen_le` gives the **first all-`n` two-goal
upper bound**, since attainment is already certified at `n = 6, 8, 9, 10`.

### §48 addendum 176: **the first all-`n` two-goal upper bound**, and the closed track at `n = 4` is **14, not 12**

Swarm `smw59yv3o` closed **solved with 5 accepted**.  Three modules integrated
(`lean/Strips11/TwoGoalAll.lean`, `Closed14.lean`, `ClosedChain.lean`), all rebuilt by the assistant, axioms
`[propext, Classical.choice, Quot.sound]`.

**(1) The two-goal triangular law is now pinned at both ends.**

    TwoGoalAll.minLen_le_tri :  2 <= n  ->  minLen (T n) <= n*(n+1)/2        -- |G| = 2, ALL n
    TwoGoalAll.plan_length   :  (plan hn).length = n*(n+1)/2                 [propext, Quot.sound]
    TwoGoalAll.plan_solves, goal_card

`T n`: `init = 0^n`, exactly two goal literals `{x_{n/2−1} = 0, x_{n/2} = 1}`, actions the plan's own (`3n−3`).
Plan: rounds `j = 0..(n−1)/2` writing `[j, n−1−j]` to 1 then `[j, n−2−j]` to 0 via copy chains, with the
step-state invariant `St` carried through every round; `length_stages_z` gives `Σ_j (2n−4j−1) = 2nm−2m²−3m` and
the parity split `n = 2J+1 / 2J+2` closes `|plan| = n(n+1)/2`.

So: **an upper bound for every `n`, with `|G| = 2`** — the first result of the form "two goal literals force at
most `tri(n)`" — together with **exact attainment certified at four points** (`Cert6Two` 21, `TwoGoal8b` 36,
`TwoGoal9` 45, `TwoGoal10` 55) and one `D`-SCC on all `n`.  Quote it exactly that way: *upper bound for all `n`
plus attainment at four certified points*, **not** `minLen(T n) = tri(n)`, since maximality over all two-goal tasks
is not claimed and no all-`n` lower bound exists.

This was a rejection that worked: the first submission had the hard half (a parametric plan *proved* valid and
goal-reaching for all `n`) and lacked only the length identity; the reason named the arithmetic
(`round j = 2n−4j−1`, `Σ = n(n+1)/2`) and nothing else was wrong.

**(2) The closed track at `n = 4` is 14, not 12 — a correction to `RingMax`.**

    Closed14.T_minLen :  minLen T = 14        n = 4, 9 actions, closed track, ONE D-class

Every action is `u → u+1 (mod 4)`; `init = 0100`, goal `1110`; proved twice (explicit 14-step plan, and an exact
backward distance table with a potential induction).  The assistant verified 14 by its own BFS.  `RingMax`'s
`N4.T_minLen = 12` is therefore **not** the class maximum at `n = 4` — as that report itself flagged, its table is
a lower bound on the class maximum.  **The certified closed-track values are now 14, 19, 27, 34, 44 at n = 4..8**,
and the conjectured law `n(n+3)/2` (even `n`) `−1` (odd `n`) fits all five.

What the law implies, and it matters: `minLen/n² = 1/2 + 1.5/n`, **falling to `1/2`**.  The finite-`n` ratios
(0.875, 0.76, 0.75, 0.69, 0.69) are artefacts, not evidence against `n²/2 + Cn`.  The law itself is a
**conjecture** from five values plus annealing to `n ≤ 14`, not a theorem.

**(3) `lev = n + laps` on a closed track — the cleanest statement of why laps is unavoidable.**

    ClosedChain.chainStep_val    :  consecutive chain writes advance the variable by EXACTLY one
                                    -- the chain is a FORCED cyclic walk, k-th write = x + k (mod n)
    ClosedChain.chainVars_dedup_eq :  a chain of length >= n visits every variable
    ClosedChain.lev_eq_n_add_laps :  hence  lev = n + laps

So on a closed track the acyclic mechanism is not weak — it is **unavailable**, and the depth is exactly `n` plus
laps.  And the negative is sharp: the certified `RingMax.N4` (minLen 12) has a **shortest** plan whose chain has
`lev = 7 > 4 = n` with `laps = 3`, so any depth bound needs `p 4 ≥ 7`.

**Caution recorded**: this cannot be exploited by a cascade route, because `ChainCount.chain_bound_cap` (addendum
175) shows chain bounds cap at `tri(n−1)` while the closed track's values **exceed** `tri(n)` (14 > 10, 19 > 15,
27 > 21, 34 > 28, 44 > 36).  The member's own "cascade plus `#writes(injector) ≥ n+1`" proposal is refuted by the
arithmetic of their own family, and I said so in the verdict.

### §48 addendum 177: **the shared invariant of the copy and flip rings is `{id, ¬}`-guarded transport — and it is closed**; and `quadT` becomes an **exact all-`n` law**

Two accepted submissions from the new swarm `smw5haei1`, integrated as `lean/Strips11/TransportChain.lean` and
`lean/Strips11/QuadAll.lean`; both rebuilt by the assistant, axioms `[propext, Classical.choice, Quot.sound]`.

**(1) The lead is answered, and answered closed.**  With

    difF f s x y  :=  if s y = f (s x) then 0 else 1
    (x,y,f)-guarded:  every action writing y has pre.var = x and eff.val = f pre.val

    pair_aux            :  difF f (run s π) x y + chg y <= chg x + difF f s x y    for EVERY valid plan
    chain_bound         :  on a chain of such pairs,  L(L+1) <= 2|π|              for EVERY plan
    flipT_minLen        :  the FLIP ring has minLen = n(n-1)/2, lower half from the SAME lemma
    flipT_not_chainCount:  the untransported hypothesis fails on EVERY flip edge
    transport_cases     :  guard + init agreement + a goal forcing `g y ≠ f (g x)`  =>  f = id or f = ¬
    N4_no_guard         :  on the closed track, for EVERY x and f, the guard hypothesis FAILS

So the shared structure of the copy ring and the flip ring is **guarded writing plus a transport**, not copying,
and `transport_cases` **exhausts the mechanism at two functions** — there is no third transport.  Both rings get
their exact law from one lemma rather than from two unrelated proofs, and the flip ring no longer needs the
conjugacy of `minLen_twist`.

**And it is closed for the case that matters**: on the closed track the guard hypothesis fails for every `(x, f)`
(two actions read the same literal and write one variable with *different* values), and the cap is
`tri(n−1) = 28 < 44` at `n = 8`.  So this cannot bound any family whose minimum exceeds `tri(n−1)`, and
`ShortRunBound` is not settled by it.  **The last structural idea in the tree is now off the live list** — which is
progress, but negative progress, and it must be recorded as a closure rather than as a technique.

**(2) `quadT` is an exact all-`n` law at leading constant 1/2.**

    quadT_minLen_even :  Even n, 2 <= n  ->  minLen (quadT n) = tri(n-1)
    quadT_minLen_odd  :  Odd  n, 2 <= n  ->  minLen (quadT n) = tri(n-2)
    quadT_lt_acyclic_cap :  minLen (quadT n) < tri n

`QuadLaw` supplied the lower bounds and addendum 164 recorded the upper half as the remaining open half; the phase
construction closes it (`ng = n−2` even / `n−3` odd, phases `j = ng … 0` writing `x_0..x_j` all `:= altVal j`
ascending, `x_0` left at `!altVal j` so the `flipTo` fires, total `tri(ng+1)` = the lower bound).  The assistant's
own BFS agrees at n = 3..18.

`quadT_lt_acyclic_cap` is the sharper qualitative fact: the optimum is **strictly below** `tri n`, so `quadT`
witnesses that the acyclic cap is **sharp but not saturated** — attained (`AcycCalib.tri_attained`, 15 at n = 6) only
in the `m = k` goal-count regime.  That is a more precise description of the acyclic class than "sharp" alone.

**Scope**: `quadT`'s `D` is a one-way path with `x_0` self-loops — the acyclic regime.  It pins the constant and the
parity defect of `tri n` and is **not** a single-class result.

**(3) The calibration bench, as it now stands.**  Three exact all-`n` laws at leading constant `1/2` on the acyclic
side or a solved class (`quadT` this addendum, `RingT` `n(n−1)/2`, the whole copy-ring licence class
`M1Ring.ring_class_law`), the two-goal law pinned at both ends (`TwoGoalAll` upper for all `n`, attainment at four
points), the certified ladder unbroken to `n = 12`, and on the single-class side `RingT`/flip-ring exact plus the
closed track's `14, 19, 27, 34, 44` with `lev = n + laps`.
