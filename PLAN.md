# PLAN: from the current state to "STRIPS-1-1 has polynomial plans" (hence ∈ NP)

Status of this file: roadmap written 2026-10-30.  It lists what is still missing, in which order
to attack it, what each step must deliver in Lean, and when to change course.  It does not contain
the proofs; `HANDOFF.md` has the mathematics so far (§1–§38).

**Status 2026-10-29 (after executing M1–M4 and the core-independent parts of M7–M8, M10).**
The final assembly is in Lean: `smallSolutions_of_topBound` (`TGDomSet.lean`).  The single open
hypothesis is **`TopBound c`**: for every self-flip-free task, some shortest solution has polynomial
path sums over the counts of the SCCs of the literal top relation.  It implies `CountBound`,
`ChoiceBound` and `SmallSolutions`.  The MX side has the same shape (`MXDom`, `MXDomSet`,
`dom_bound_cycles`), and `private_track_plan` turns `MX.PolyBound` into plans for private-track
tasks.  What remains is the research core (M5/M6 at MX level, M9 at literal level): bound top-cycle
counts and fan-in path sums.  The proposed route is the rigid/soft dichotomy of HANDOFF §39:
periodic regimes are shortened by marked graphs, free choices give good cuts for `anchor_vis`.
New polynomial classes proved on the way: `one_choice_bound` (MX with one choice token),
`private_cycle_plan` (private tracks on cycles),
`plan_bound_acyclic_top` (acyclic literal top map), K4 and K5 (`PolyK4.lean`).  K5 pins down the
core: internal branching at a literal whose twin lies on a cycle.

**Update 2026-10-30 (HANDOFF §42).**
* New tools in Lean:
  * cuts: `relinearise`, `no_returning_cut`, `anchor_cut` (`MXCutWindow.lean`);
  * the general rescheduling lemma, `resched_run` / `resched_no_delete` / `resched_acyclic`
    (`MXResched.lean`), which contains `window_delete`, `run_between` and `sep_shortcut`.
* Paper results for mutual tops over cycle tokens:
  * component-restricted anchors: visibility is only needed per cluster;
  * the bridge lemma: two-bridge stars are bounded;
  * the periodic trace lemma: exactly periodic closed regimes die whatever the twist;
  * lobe counts are invariant under a partial permutation `Φ` of lobes, because vacancy chains are
    deterministic away from the hubs.
* Core of problem 1 now: aperiodic, persistently misaligned block ends of `X` and `Y` on a shared
  cluster.
* Core of problem 2: absorption.
* Both need rescheduling, which `resched` now supports in Lean, except reversals of original lock
  orders.  Time reversal (`MXReverse.lean`) and the general postponement lemma
  (`resched_postpone`) are in Lean as well.
* **Closed (Lean, `MXBridgeStar.lean`, commit c82c83c):** mutual tops over bridge stars of any
  capacity are polynomial (`bridgeStar_reach`, `bridgeStar_shortest`).  The proof is
  constructive: phases shortened by Theorem E, a teleport lemma, and loop erasure over the
  positions of `X` and `Y` (HANDOFF §43).
* Remaining cores in this setting:
  * the single shared cluster: a component attached to several leaves of one star;
  * depth: per-level factors multiply unless components are advanced `O(1)` times.
* **Star tops reduce to shared gears (Lean, commit c057972):** `StarTop.core_moves_le`.  For a
  mutual top of stars over arbitrary components, only shared gear intervals (both stars on leaves
  of one common component) remain.  Open core: the shared-gear lemma (HANDOFF §44, end).
* **Hybrid principle (Lean, `MXBridgeTop.lean`, commit ab3eaae):**
  * in cheapest runs, bridge-star tops over *arbitrary* components make at most 8 core moves
    between equal core positions, except in gear intervals (`BridgeTop.core_moves_le`);
  * replayed components keep the accounting additive across levels (HANDOFF §44).
* **One choice token and shared gears (Lean, commits 7022325, b21c96d, HANDOFF §45):**
  * `choice_bound`: one token with an arbitrary digraph over a connected set of cycle tokens is
    polynomial; the proof is an induction on visited states with full-visibility anchors;
  * `sharedGear_bound`: two stars with twinned hubs over one cycle component are polynomial.  The
    virtual token collapses the mutual top to one choice token.
  * `starCycle_bound` (commit a24ab4f): mutual stars over cycle-token components with
    arbitrary attachments are polynomial (hybrid principle + shared gears + loop erasure).
  * `component_bound`, `oneChoice_bound` (commit 5a696fb): a cycle component attached to one
    token is polynomial in every context; instances with at most one non-cycle token are
    polynomial.  The core is now (S) cycle components shared by ≥ 2 tokens and (N) direct twins
    between non-cycle tokens (HANDOFF §45, end).
  * Open, in this setting:
    * choice tokens over *several* components (anchors bound only one component; the bridge game
      shows the constructive route is needed there);
    * two genuine choice tokens over one component (simultaneous visibility);
    * flowers (multi-state lobes defeat the virtual token).
* **Minimal model (now solved):** a mutual top over bridge stars with capacity (`X`, `Y` stars, each leaf pair
  `a_i`, `c_i` joined by a cycle-token bridge).
  * Anchors provably fail: the bridge game has infinite strict solutions with 11 bridges.
  * `D = 0` is solved by rescheduled pair deletion (paper; `resched_postpone`).
  * `D ≥ 1` needs the absorption lemma in the form of HANDOFF §42 addendum 6: closed sets of
    vacancy-segment traversals that remove whole revolutions and are schedulable.

**Update 2026-10-30 (HANDOFF §45): what the anchor route now covers (all in Lean).**
* `choice_bound`: one token with an arbitrary digraph over a connected set of cycle tokens.  The
  proof is an induction on visited states, with the anchor at the last visit of the state whose
  first later visit comes last.
* `component_bound`: a cycle component attached to a single token is polynomial *in every
  context*.  `oneChoice_bound`: instances with at most one non-cycle token are polynomial.
* `sharedGear_bound`, `starCycle_bound`: mutual stars over cycle components with arbitrary
  attachments.  The two stars are one virtual token (`Inst.virt`); the hybrid principle plus
  splicing handles the rest.
* `almostCyclic_bound` (commit 06a29ac): Theorem E with exceptions.  If every token has one live
  cycle and every other cycle passes bounded states, cheapest runs are polynomial.
* `doublyCyclic_bound` (commit c4743e9): one arbitrary token among almost-cyclic tokens is
  polynomial.  So the core needs ≥ 2 doubly-cyclic tokens in one live system.
* **The core is now two joint conditions.**
  * (S) A cycle component shared by ≥ 2 tokens that no virtual token merges.  Examples: the
    lobes of a flower mutual top, or a top token and a slower choice token (multi-rate).
  * (N) Direct twins between non-cycle tokens.

  Both need a common anchor time, or cut, at which all attached tokens are on ports and
  port-visible.  Proposed route: anchors at cuts (`anchor_cut`) with the `u*` positions of the
  tokens, compatible in the causal order (HANDOFF §45, end).

**Update 2026-11-03 (HANDOFF §47).**
* **Round deletion** (`MXRoundDelete.lean`): park tokens until their `r`-th return; stay + cover make
  the deletion valid.  `round_delete_set` parks only a set closed under the parked-twin graph
  `G(T)` (token ↦ owner of the twin of its state), so cover is needed only along that set.
* **Closed: the minimal core of §45/§46** (two two-lobe flowers `X ~ Y` over a rigid cycle
  component): `Core.poly` (`MXFlowerCore.lean`), polynomial bound, no fold liveness needed.
* **Closed for any number of lobes:** `two_choice_bound` (`MXTwoChoice.lean`, any two choice tokens
  over cycle tokens with rigid relevant states; cycle-restricted round deletion needs one cover
  state per choice token) and `PCore.poly` (`MXPFlower.lean`, two flowers with arbitrary lobe
  counts over a rigid component).
* **Closed (Lean): at most two non-cycle tokens** (`twoNonCycle_bound`, any cycle components,
  drift allowed) and **two doubly-cyclic tokens among almost-cyclic ones** (`twoDoublyCyclic_bound`,
  the §45 open core step 3).  MX exponentiality now needs `≥ 3` doubly-cyclic tokens in one live
  system.
* STRIPS-1-1 corollary (Lean, `private_twoChoice_plan`): private-track tasks with at most two
  non-cyclic goal components have polynomial plans.
* STRIPS-1-1 (Lean, `private_manyChoice_plan`): private-track tasks with any fixed number of
  non-cyclic goal components have polynomial plans (degree `O(q²)`).
* **Closed (Lean): any fixed number `q` of doubly-cyclic tokens** (`manyDoublyCyclic_bound`, degree
  `O(q²)`).
* **Deletion barrier (paper + Lean reduction, `MXAdditiveProbe`):** deletion-free runs can be
  exponential in the number of doubly-cyclic tokens (`Ch_K`), so deletion-only arguments cannot
  remove the `q`-dependence.  Staggered cuts do not help either (`MXStaggerProbe`, cubic-girth
  family).  Remaining method: re-interleaving + deletion (interleaving–deletion conjecture; open
  part = rigid walk families).
* **Closed (Lean): re-interleaving + deletion.** `forest_shortest` (token twin graph a forest),
  `ring_shortest` (a cycle), `cactus_shortest` (rings joined by bridges): polynomial cheapest runs
  for arbitrary token digraphs and any number of choice tokens; `comp_reduction` lifts bounds for
  single 2-edge-connected components across bridges.
* **Open core for MX:** a polynomial bound for runs inside one 2-edge-connected component of the
  token twin graph that is not a cycle (bowtie, theta, ladders, cubic large girth).
* Older formulation of the open core: many doubly-cyclic tokens on one cycle of the parked-twin map (joint domination of
  class differences, HANDOFF §47 frontier).  Bounded numbers: induction on `q` (paper).
* **New frontier:** several hub-twinned flower pairs over one rigid component (equivalently, cycles of
  `G(T)` through many choice tokens): a joint cover around a cycle of `G(T)` is needed; bounded
  numbers of choice tokens are polynomial by keys, unbounded numbers are open (HANDOFF §47
  addendum).

---

## 0. The target

**Final theorem (Lean, no open hypotheses):**

    ∃ polynomial p, ∀ STRIPS-1-1 task T on n variables, T solvable →
      T has a plan of length ≤ p(n)

NP membership then follows by the standard certificate argument: guess the plan and check it in
linear time.  Optionally formalise that wrapper as well.

**Reductions that are already proved in Lean** (they fix the interface of the remaining work):
* Theorem A: plans ↔ token-game (TG) runs, with equal lengths (`theoremA`).
* Self-flips are without loss of generality (`SelfFlip.lean`).
* Theorem K: a shortest solution has length ≤ poly(n)·(1 + C), where C is the number of
  literal-level choice changes (`theoremK`).
* `plan_bound_of_choiceBound`: the open statement is `ChoiceBound B` for a polynomial B.  It
  suffices to prove it for *some* shortest solution of every self-flip-free task.

**Simplest sufficient statement for the TG part** (used below): in some shortest TG solution,
every literal is entered at most poly(n) times.  Then length ≤ Σ_l V(l) + #splits, and C ≤ length,
so `ChoiceBound` follows.

---

## 1. Where we stand

| layer | proved (Lean unless marked) | open |
|---|---|---|
| TG → choice changes | Theorems A, K; convoy lemma; window deletion in TG; clone lemmas; LapStar/NoCore reductions | `ChoiceBound` (equivalently: polynomial literal counts) |
| TG private tracks → MX | Theorem C′ (paper, tested), Theorem D (paper) | Lean form of C′ |
| MX tools | window deletion, closed configurations, cuts (`MXTrace`), separating arc, two-block, MTB, active path, freeze lemma, shuttle bound | geometric criterion (rescheduled K-deletion) is not in Lean |
| MX classes proved polynomial | blocks with boundedly many ≥3-state tokens (`block_bound_few`); pseudoforests, stars, Theorem C setting (`MXSmall`); acyclic top map (`dom_bound`); cycle-MX (Theorem E, paper only); one figure-eight + cycles (MX-1C, partly Lean) | **cycles of the top map** (mutual tops, rings of dominating states); tokens without a dominating state |

**The single mathematical core:** bound how often the tokens on a *cycle of the top map* enter
their dominating states.  The canonical case is the mutual top: two tokens whose dominating
states are twinned with each other, with an arbitrary region hanging below.  Every other count is
already bounded by the top-cycle counts plus 2·(depth) (`nEnt_dom_le`).

---

## 2. Architecture of the remaining proof

```
WP0 interfaces ─┬─> WP1 Theorem E in Lean ──┐
                ├─> WP2 top relation        ├─> WP4 MX theorem ─> WP5 TG lift ─> WP6 final theorem
                └─> WP3 CORE: top cycles ───┘                       ▲
                     (3a classify, 3b checkpoint, 3c route,          │
                      3d proof, 3e Lean)                  WP5 reuses WP1–WP3 at literal level
```

Critical path: **WP3 → WP4 → WP5c (the TG core transfer) → WP6.**  WP1 and WP2 are
infrastructure with low risk.  WP3 and WP5c are research with uncertain outcome; §5 says what to
do if they fail.

---

## 3. Work packages

### WP0. Fix the formal interfaces (low risk, ½ session)
* MX target statement `MX.poly_bound`: ∃ polynomial q, every cheapest run from a conflict-free
  configuration has ≤ q(m, k) moves (no structural hypotheses).
* MX with start sets: a definition of "shortest over all starts in ∏ A_t" and the trivial
  corollary that fixed-start bounds imply start-set bounds.
* TG count statement `TG.count_bound`: every self-flip-free task has a shortest solution in which
  every literal is entered ≤ poly(n) times, plus `length ≤ Σ V(l) + n` and the derivation of
  `ChoiceBound`.
* Deliverable: Lean file `Targets.lean` containing these definitions and the easy implications,
  with the two hard statements as hypotheses of the final assembly theorem.  This plays the role
  `ChoiceBound.lean` played before.

### WP1. Theorem E in Lean, combined with the top map (low–medium risk, 1 session)
* Pure anchor lemma: in a closed set of cycle tokens, some token never returns to its start state.
  Derive it from `anchor_of_closed` with X := one token of the set and visible states := its cycle.
* Components: twin-adjacency components of the moving tokens; each component is closed or contains
  a token that never moves (an anchor for free).
* Combine with `dom_bound`: let `Top` be the closed cycle components.  Their counts are bounded by
  Lipschitz from the anchor (`nEnt_le_of_within`), and N = 2k + 1.
* Deliverable: `MXCycle.lean` with `cycle_component_bound` and `dom_bound_cycles`.  The top map
  then only needs to be acyclic *modulo closed cycle components*.  This removes Theorem E from the
  "paper only" list.

### WP2. Tokens without a single dominating state (medium risk, 1–2 sessions)
* Generalise `OnAllCycles` to a dominating *set* D_X (a feedback vertex set): between two entries
  into s there is an entry into some d ∈ D_X.  The top map becomes a top *relation*, and counts
  satisfy V(s) ≤ Σ_{d∈D_X} V(d) + 1 (sums, so doubling is possible).
* Reduction: inside a strongly connected component of the top relation the same core question
  arises as for top cycles.  Outside the components the bound is *not* automatic.  With fan-in
  |D_X| ≥ 2, counts are bounded by sums along the DAG of components, and iterated sums can be
  exponential (this is exactly doubling).  So the honest statement is: "counts are bounded by
  sums, over the DAG of top-relation SCCs, of the SCC counts".  This is polynomial only if the sum
  DAG has polynomially many paths or the fan-in tokens are themselves anchored.  Decide in WP2
  whether to:
  * (a) restrict D_X to the walk actually used in a phase (Theorem F segmentation at choice
    changes: inside a choice-change-free piece every token has a dominating state, namely any
    state of its current cycle).  This is circular unless choice changes are bounded, i.e. the
    core;
  * (b) show that a token with |D_X| ≥ 2 inside an SCC behaves like ≥ 2 tokens with single
    dominating states (split the token along its cycle space).
* Exit criterion: WP2 is done when every MX instance reduces to "SCCs of the top relation".
  Count bounds then follow from WP3's anchor applied per SCC, in polynomially many sum steps of
  bounded fan-in, OR WP2 documents that (a) is needed (then WP3 must also bound choice changes).
* Deliverable: `MXDomSet.lean` (generalised `nEnt_le_dom`, the top relation, the reduction).

### WP3. CORE: anchors on top cycles (high risk, research; 3–6 sessions)

**Target lemma (Top-cycle anchor).**  In a cheapest run, on every cycle C of the top map some
token enters its dominating state at most P(m, k) times (polynomial).  With `nEnt_dom_step` around
the cycle, every token of C is then bounded by P + 2|C|, and `dom_bound` (with Top = C) finishes
MX.

**3a. Classification (paper, ½ session).**  Top cycles are of the following types:
* mutual top: d_X ~ d_Y, one lock;
* two-lock 2-cycles: d_X ~ s_Y, d_Y ~ s_X;
* rings of length ≥ 3, with dominating-to-dominating or dominating-to-lobe twins.
For each type, write down which states are exposed to the in-trees below.  The dominating states
are private to C; the in-trees only see non-dominating ("lobe") states of C.  Proving "in-trees
see only lobe states" is a short Lean lemma.

**3b. Empirical checkpoint (½ session, before any long proof attempt).**  Extend `forced.c`:
instances with a designated top cycle (two hub tokens with twinned hubs, or a 3-ring) plus a random
lower region of tokens with dominating states.  Objective: forced entries of the top tokens into
their hubs (minimum over shortest runs, exact DP).  Run k ≤ 8, directed and undirected.
* Outcome A (expected): bounded by a small constant (≤ 4–6), independent of k.  Then aim for a
  *constant* anchor lemma proved by local surgery (routes R1/R2).
* Outcome B: grows slowly (≈ k).  Aim for a Lipschitz-type anchor (route R4).
* Outcome C: grows fast (doubling visible).  **Stop and switch to the hardness track (§5).**

**3c. Choose the proof route (by the outcome of 3b):**
* **R1, untwisting + window deletion.**  Window deletion with staggered windows around a top cycle
  works iff the cycle's twist (sum of lock-order offsets, §34) is 0.  Prove a *twist lemma*: some
  re-linearisation of a cheapest run, possibly after a length-preserving rescheduling, has twist 0
  on every top cycle.  Then apply `window_delete` to get the anchor.  Tools: `MXTrace` cuts,
  `closed_no_repeat_cut`.
* **R2, batching via the geometric criterion.**  Formalise rescheduled K-deletion: walk families,
  schedulability, and "p ∈ Reach, q ∈ Co, conf p = conf q ⇒ shorter run" (§34 addendum 2).  Then
  construct p, q for the mutual top:
  * park the pair in the configuration (X on its hub, Y in a lobe);
  * let the lower region execute a whole block of its future moves that never needs Y's lobe twin;
  * swap the roles once.
  The in-trees only see lobe states (3a), so the parked pair blocks exactly one lower state.  The
  combinatorial heart is to show that a lower region whose demand alternates between "Y's lobe
  free" and "X's lobe free" more than P times contains a reorderable stretch.  This is the
  "valve" paragraph of §37 made precise.
* **R3, choice changes.**  Each extra lap of a top token is a lobe switch, i.e. a choice change.
  Prove an MX version of the exit-blocking lemma (`NoChange.exit_blocked` exists for TG) plus a
  charging argument: every lobe switch of a top token is paid by a first or last event of the
  in-tree below its lobe.  The MX first/last conjecture (§18) is the statement to aim at,
  restricted to top cycles.
* **R4, induction on in-tree height ("soft block reduction").**  Prove that a subtree hanging
  below a lobe state of C behaves, between consecutive visits of its root lobe, like a cheapest run
  of the subtree instance with that lobe frozen (a soft version of `region_moves_le`).  Then bound
  lobe-switch demand by induction on height.

  Fallback if no route closes: prove the anchor for the special case "top cycle = mutual top of
  two stars, lower region of stars and shuttles" (the ladders of §34).  That is a publishable
  partial result.

**3d. Paper proof.**  Write it in HANDOFF §39+ and check it against the adversarial instances of
§34 (ladders, merged mutual tops, twisted chains: they must be *non*-cheapest exactly where the
lemma says so).

**3e. Lean.**
* R1 needs: twist definitions on cut sequences, and the staggered-window covering
  (`window_delete` exists).
* R2 needs: `MXSched.lean` (walk families, monotone schedules, the geometric criterion).  This is
  the largest new infrastructure, about 1–2 sessions.
* R3 needs: MX exit-blocking and the first/last charging (`card_le_of_between` exists).
* R4 needs: a soft region lemma generalising `region_moves_le`.

### WP4. MX theorem (low risk once WP1–WP3 are done, 1 session)
* Assemble: block reduction (`block_bound_run`), the top map / top relation (`dom_bound`, WP2)
  with Top = closed cycle components (WP1) ∪ top cycles (WP3).
* Deliverables:
  * `MX.poly_bound` (fixed starts, hence also start sets).
  * Lean form of Theorem C′ (TG with ≤ 1 goal literal per component = MX with start sets, equal
    lengths), giving **milestone M6: private-track STRIPS-1-1 has polynomial plans**.  It
    covers every instance whose literal-graph components contain ≤ 1 goal literal each (after
    Theorem D: the goal is an independent set).

### WP5. Lift to the token game (high risk, research; 3–5 sessions)
The TG differs from MX by shared tracks (several anonymous tokens on one component), splits
(≤ n) and the cheats (omission, phantoms, cloning).  Plan: redo WP1–WP3 at **literal level**.

* **5a. Literal counts and alternation.**  V(l) = entries into literal l by any token.  The convoy
  lemma (Lean) gives |V(l) − V(¬l)| ≤ 1 per phase between splits.  This is twin alternation.
* **5b. Dominating literals and the TG top map.**
  * For each SCC of the literal graph, pick a literal d on every cycle (or a dominating set, WP2).
    Between two entries of *the same token* into l there is an entry into d.  Different tokens
    add at most #tokens ≤ 2n, so V(l) ≤ V(d) + 2n.
  * Top map: d ↦ the dominating literal of ¬d's SCC, with counts growing by ≤ 2n + 1 per step.
  * Splits cut the run into ≤ n + 1 phases.
  * Deliverable: `TGDom.lean`, the TG analogue of `MXDom`.
* **5c. The TG core: top cycles of the literal-level top map.**  Transfer the WP3 route.
  * Tools in Lean: `window_delete_tg`, `clone_one`/`clone_path` (isolation: a token that moved a
    lot since its creation has no clear path from others), the convoy lemma.  Theorem H (all but
    4n² moves are by isolated tokens) should be formalised here.  It turns shared tracks into
    "private for the time being" and is the TG→MX bridge of §31.
  * The TG freeze lemma (majority projection with anonymous tokens) is the first new lemma to
    prove.  Its statement must handle tokens identified by position (`tokPos`, `TokTrack.lean`).
  * Carousels (several tokens on one literal cycle) are already handled by Theorem I′ and the
    convoy lemma (§25).  Make sure the top-cycle argument does not reintroduce them, i.e. treat a
    carousel as one "fat" cycle token.
* **5d. From counts to the plan bound.**  Prove length ≤ Σ_l V(l) + n and C ≤ length, then
  `ChoiceBound`, then `plan_bound_of_choiceBound`.
* Risk note: TG may have an obstruction absent from MX, namely routing alternation between
  *different* tokens where cycles overlap (§25).  Check early (5c) with the existing TG
  adversaries (`litcp`, `litcpg`) using the literal-count objective.  If literal counts grow there
  while MX counts do not, the TG part needs its own core argument; the cheats (clone/relocate)
  are the expected tool, as in §28–§31.

### WP6. Final assembly (low risk, ½–1 session)
* `theorem small_solutions` without hypotheses: `SelfFlip` + WP5 + Theorem K/`ChoiceBound` chain.
* Optional: `NP` wrapper (certificate = plan, polynomial check via Lemma B or direct simulation).
* Update the README, HANDOFF (final section) and an axiom check (standard axioms only).

---

## 4. Schedule (1 session ≈ one long working day like 2026-10-30)

| milestone | content | depends on | estimate | risk | status |
|---|---|---|---|---|---|
| M1 | WP0 interfaces + WP1 Theorem E in Lean (`MXCycle.lean`) | – | 1–1.5 sessions | low | **done** 2026-10-29 (`MXCycle.lean`, `Targets.lean`; HANDOFF §39) |
| M2 | WP3a classification + WP3b checkpoint (top-cycle adversary) | M1 (definitions) | 1 session | low | **done** 2026-10-29 (`MXTopCycle.lean`, outcome A; HANDOFF §39) |
| M3 | **decision**: route R1/R2/R3/R4, or hardness track | M2 data | – | – | **done**: R2 first; `anchor_vis` is its deletion half (HANDOFF §39) |
| M4 | WP2 dominating sets / top relation (paper + Lean) | M1 | 1–2 sessions | medium | **done as reduction** (`MXDomSet.lean`): counts = SCC counts + path sums; fan-in sums join the core (HANDOFF §39) |
| M5 | WP3d paper proof of the top-cycle anchor | M3 | 2–4 sessions | **high** | in progress.  Lean: `anchor_vis`, `one_choice_bound`, `choice_bound` (one choice token, any digraph), **`component_bound`** (a cycle component attached to one token is polynomial in every context), `oneChoice_bound`, `privateDom_bound` (tokens whose cycles pass private ports), `sharedGear_bound` / `starCycle_bound` (mutual stars via the virtual token).  **Open core:** joint visibility for (S) cycle components shared by ≥ 2 tokens and (N) cycles of non-cycle tokens that avoid private ports (HANDOFF §45) |
| M6 | WP3e Lean of the anchor (+ `MXSched.lean` if R2) | M5 | 2–3 sessions | medium | open |
| M7 | WP4 MX theorem + Theorem C′ in Lean: **private-track STRIPS-1-1 polynomial** | M4, M6 | 1 session | low | Theorem C′ **done** (`PrivateTrack.lean`: `MX.PolyBound` ⇒ private-track plans); MX theorem open (needs M6) |
| M8 | WP5a–b literal counts, `TGDom.lean`, TG freeze lemma; TG adversary checkpoint | M7 | 2 sessions | medium | WP5a–b **done** (`TGCount.lean`, `TGDom.lean`: `length_le_top`); TG freeze lemma **done** (`TGFreeze.lean`); checkpoint skipped (theory-first; known TG counts are linear) |
| M9 | WP5c TG core transfer (isolation, carousels, top cycles at literal level) | M8 | 2–4 sessions | **high** | open |
| M10 | WP5d + WP6 final theorem, README/HANDOFF | M9 | 1 session | low | assembly **done** modulo `TopBound` (`smallSolutions_of_topBound`) |

Total: roughly 14–20 sessions if the research steps M5 and M9 succeed at the first route tried.
M4 can run in parallel with M5 (it does not block the mutual-top case, which only uses single
dominating states).

Checkpoints inside each session follow the house rules: theory first, experiments only as sanity
checks, at most 4 CPU-heavy jobs, every result formalised before it is reported, HANDOFF updated,
scripts copied to `ro/`.

---

## 5. Decision points and alternative outcomes

**D1 (after M2).**  If exact cheapest runs show top-cycle alternations growing with k (outcome C),
start the **hardness track** instead of M5:
* H1: extract the mechanism and build an explicit family with super-polynomial cheapest runs in
  MX with fixed starts.  Verify by exact BFS for small k and by a proof.
* H2: make it robust to start options (Theorem C′: every twin pair gives a start option) and to
  the TG cheats (Theorem D, clones).  §37 shows that unique start options force pseudoforests, so
  the family must use extra start options without letting them shortcut the run.
* H3: if the mechanism is a counter with fan-out (sum + fan-out tokens, §38), attempt a PSPACE
  reduction (NCL-style).  The negative result would then be "STRIPS-1-1 is not in NP unless
  NP = PSPACE".

**D2 (during M5).**  Try the routes in the order R2 → R1 → R4 → R3.  R2 is the most direct
formalisation of the observed collapse (rescheduled deletions remove every doubling run); R3 is
the oldest and has failed in local forms before (§28–§30).  Abandon a route after one session
without a proved sub-lemma, and record why in HANDOFF.

**D3 (after M7).**  The private-track theorem is a self-contained publishable result: STRIPS-1-1
with ≤ 1 goal literal per literal-graph component has polynomial plans.  Write it up even if WP5
stalls.

**D4 (during M9).**  If literal counts in TG grow while MX counts do not, the obstruction is
shared-track routing.  Then:
* fall back to the `NoCore`/`CoreRepairable` route (§30–§31), which is already reduced to the
  repairability of core windows;
* use the MX results as the "private tracks" case G1/P5 of that route.

**Last-resort fallback (NP without polynomial plans).**  If polynomial plans fail but long runs
turn out to be periodic (doubling chains), NP membership could still come from compressed
certificates: polynomially many phases with binary-encoded firing counts, checked by the state
equation of the phase's marked graph (§32 literature pointer, Hujsa et al.).  Not planned unless
D1 shows structured exponential runs.

---

## 6. Partial results already safe

These hold regardless of how the core turns out.  All are Lean-verified except where marked:
* MX polynomial for blocks with boundedly many ≥3-state tokens; for pseudoforest token graphs,
  stars and the Theorem C setting; for acyclic top maps (2-connected blocks with unboundedly many
  branching tokens).
* The §5 hardness route (TX on Theorem C instances) is impossible: those instances are polynomial.
* Block reduction, freeze lemma, shuttle bound, active-path lemma, MTB, two-block, separating arc.
* Theorem K and the reductions to `ChoiceBound`, `LapStar`, `NoCore`.
* Lean (2026-10-30, HANDOFF §45): `choice_bound`, `component_bound` (private cycle components),
  `oneChoice_bound`, `privateDom_bound`, `sharedGear_bound`, `starCycle_bound`, and the STRIPS-1-1
  corollary `private_oneChoice_plan`: private-track tasks with at most one non-cyclic goal
  component have polynomial plans.
* Lean (2026-10-30, HANDOFF §45–§46): `doublyCyclic_bound` (one arbitrary token among
  almost-cyclic ones), `rigid_flower_bound`, `lobe_count_bound` (flower mutual tops over a rigid
  component need equal lobe counts), `nEnt_rigid_win` / `block_le` (rigidity on windows),
  `anchor_chain`, `closed_window_bound` (single-lobe stretch lemma), `theoremF` and
  **`theoremF_except`** (it suffices to bound the choice changes of all tokens but one),
  `vacancy_partition`, and fold-and-realize: `realizable_iff` (marked graphs), `pmx_round` /
  `pmx_no_round` (periodic MX; periodic trace lemma).
* Paper: Theorem E (to be formalised in M1), MX-1C, Theorem C′, Theorem D, Theorem H.
* Lean (2026-11-03, HANDOFF §47, commit d1617c8): **the two-lobe minimal core is polynomial**
  (`Core.poly`: a cheapest run has `≤ m(8δ + 3N + 26)` moves, `N = m²(4δ+11)²(8δ+21)`).  The
  proof does not use fold liveness: **round deletion** (`round_delete`) parks every token until
  its `r`-th return; two cuts with the same key (positions, lobe-start differences, departure
  difference) give stay and cover for the flowers, and cycle tokens cover automatically
  (`cyc_cover`).  The §46 liveness/walk analysis (and the gap found there) is no longer needed
  for `p = 2`.  Open: `p > 2` lobes (the key pigeonhole is exponential in `p`), several
  doubly-cyclic tokens, non-rigid components.
* **Rule from 2026-10-30: no paper-level results.**  Every claimed lemma is formalised (subagents
  allowed) before it is used.  Open paper items are listed at the end of HANDOFF §46.

---

## 7. Bookkeeping conventions
* Lean: branch `negative-preconditions`, local commits only, one file per topic, each file
  imported in `StripsOneOne.lean`, with a README row and an axiom check (standard axioms only).
* Notes: each session appends a numbered section to `HANDOFF.md`, and this PLAN's milestone table
  is updated (status column to be added when M1 starts).
* Experiments: C/Python in the scratchpad, copied to `ro/secNN/` at the end of the session.
