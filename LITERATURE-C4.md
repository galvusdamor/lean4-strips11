# LITERATURE-C4: what other fields know about proving `max_v wcnt ≤ C·n`

**Purpose.** The remaining step to `PolyPlans` for STRIPS-1-1 is one statement
(addendum 307, `/HANDOFF.md`):

> **(I∃)** for every solvable `n`-variable task there is a shortest plan `π` with
> `wcnt(π, v) ≤ C·n` for every variable `v`, for a constant `C`.

The constant is pinned: the certified engine attains `4n − 13`, so `C ≥ 4`. This document
asks the literature whether anyone has proved something of that shape for a structurally
similar object, and what their proof ideas were. **Nothing here is a proof of (I∃), and
nothing here closes the question.** Every claim below is attributed; things I verified at
the source are marked **[verified]**, things I infer by analogy are marked **[inferred]**.

The honest headline: **there is no direct hit.** But there are five literatures that study
the same graph under different names, one of which states our question as its own open
problem, and one of which explains — constructively — *why* every proof technique this
project has tried keeps failing. That last item is the most useful thing in the document.

---

## 0.5 Relation to the existing `LITERATURE.md` — read this before the table

The record **already** contains a literature review, `LITERATURE.md` (swarm `smw3svo6y`,
judged), which settled three areas and left five pending. This document does not replace and
must not be read as overturning it. The division is:

| area | in `LITERATURE.md` | here |
|---|---|---|
| L4 asynchronous Boolean networks | **done** — NO TRANSFER, with the machine-checked obstruction `M5L4.path6_not_descends_reachable` | §2: external confirmation, and *why* it is an **object** match with no **method** transfer |
| L3 reconfiguration-graph diameters | **done** — NO TRANSFER, quantified (slack, invariants) | not revisited |
| L5 planning complexity | **done** — the fragment *is* Bylander's `PLANSAT^1_1`, open since 1994 | §5 and §9 add the adjacent 2003–2026 work |
| L1 Petri nets, L2 MAPF, L6, L7, L8 (Černý-type) | **pending** | §7 (Petri nets) and §6 (Černý) fill two of the pending entries |
| **directed hypercubes / arbitrary orientation** | **absent** | **§4 — the new finding of this document** |
| **CP-nets / dominance** | **absent** | §3 |

So of the seven substantive sections below, **§3 and §4 are new to the record**, §6 and §7
discharge pending entries L8 and L1, and §2, §5, §9 corroborate what was already judged. The
similarity scores in §1 are about *how close the object is*, not about whether a proof
transfers; where they differ from the older file's verdicts the older verdicts stand.

---

## 0. The object, stated so the comparisons are checkable

Strip a STRIPS-1-1 task to its graph. A task is an action set `A` and states `{0,1}^n`. An
action is `(u,p) → (v,c)`; it is applicable at `x` iff `x_u = p` and `x_v ≠ c`, and it sets
`x_v := c`. Self-actions (`u = v`) are no-ops, so `u ≠ v` wlog (the record's `NoSelf` normal
form). Therefore:

> **The state graph is a directed graph on `{0,1}^n` in which each action orients, uniformly,
> every edge of a fixed direction `v` inside one codimension-1 subcube `{x_u = p}`.** A shortest
> plan is a simple path; `minLen` is the directed distance; `wcnt(π, v)` is the number of steps
> of direction `v`.

Three properties matter for matching against other fields:

* **(P1) the underlying graph is the hypercube `Q_n`** — degree `n`, diameter `n`;
* **(P2) the orientation is *subcube-uniform*:** one action decides `2^{n−2}` edges at once
  (all edges of direction `v` inside `{x_u = p}`), and never decides an edge in two different
  directions;
* **(P3) the guard is a single bit.** This is what distinguishes STRIPS-1-1 from unary STRIPS
  (one *effect*, arbitrarily many preconditions), which is PSPACE-complete.

`wcnt(π, v) ≤ C·n` is: **in the shortest path between some pair, no dimension is crossed more
than `C·n` times.** So the question is about the *diameter* of a subcube-uniform orientation,
and about the concentration of that diameter on single dimensions.

---

## 1. Summary table

`S_o` = similarity of the object (0–1), `S_m` = transferability of the proof methods (0–1).
Both are my judgement, reasons in the sections.

| # | Field / reference | `S_o` | `S_m` | What it gives us |
|---|---|---|---|---|
| 2 | **Asynchronous Boolean networks** — Robert; Melliti–Regnault–Richard–Sené 2016 | **0.90** | **0.3** | The state graph *is* ours. **But `LITERATURE.md` L4 already proved no theorem transfers, with a machine-checked obstruction** — see §2. Adds: the `n` vs `2^{n/2}` goal-choice contrast. |
| 3 | **CP-nets / dominance** — Goldsmith–Lang–Truszczyński–Wilson, JAIR 2008 | **0.85** | 0.25 | "Is there a sequence of improving single-bit flips from `o` to `o'`" = our reachability. **They list "bounded number of parents" as an open problem** — that is exactly our class. |
| 4 | **Directed hypercubes, arbitrary orientation** — Everett–Gupta 1989; Domshlak 2002 | 0.55 | **0.7** | Acyclic orientations of `Q_n` with diameter `≥ F_{n+1}` and `≥ ~(3/2)^{0.63n}`, while radius stays `≤ n+1`. **This is why potential/rank arguments cannot work in general.** |
| 5 | **Unary STRIPS & causal graphs** — Brafman–Domshlak, JAIR 2003 | **0.8** | **0.5** | Polytree causal graph + bounded indegree ⟹ poly plan generation. Our `D` is not a polytree, so it does not apply — and their exponential example needs multi-literal preconditions, so it does not refute us either. |
| 6 | **Synchronizing automata / Černý** — Černý 1964; Pin–Frankl; Shitov | 0.15 | **0.55** | The closest *proof-shape* analogue: quadratic conjecture, quadratic extremal family **attained**, best upper bound cubic and open 60 years. Its method (bounded-cost set compression) is the template our `PolyReloc`/`HoleBound` already is. |
| 7 | **1-safe Petri nets / T-systems** — Esparza survey; Cheng–Esparza–Palsberg | 0.4 | 0.2 | Reachability is polynomial for marked graphs/T-systems and PSPACE-complete for 1-safe nets. Asks *existence*, not *length* — so it constrains nothing about (I∃). |
| 8 | **Snake-in-the-box / induced paths in `Q_n`** — Abbott–Katchalski | 0.3 | 0.15 | The purely undirected relaxation is `Θ(2^n)` (exact `1,2,4,7,13,26,50,98` for `n ≤ 8`). Calibrates how much room a counterexample would have. |
| 9 | **STRIPS^1_1 itself** — Bylander 1994; Edelkamp–Jonsson 2024; Edelkamp et al. 2026 | **1.0** | — | The only sources that state the question as open. Their own appendix attempt is an unendorsed LLM proof. |

---

## 2. Asynchronous Boolean networks — the same graph, a different name

**`S_o = 0.90`.** This is the highest structural match in the literature.

An asynchronous Boolean network is `f : {0,1}^n → {0,1}^n`. Its **asynchronous graph** `Γ(f)`
has an arc `x → x^i` (flip bit `i`) whenever `f_i(x) ≠ x_i`. That is precisely a directed
graph on `{0,1}^n` whose edges flip one bit — and `minLen` is a distance in it. The
"interaction graph" `G(f)` has an arc `i → j` when `f_j` depends on `x_i`; for us it is the
record's dependency digraph `D`.

**What is proved.**

* **Robert's theorem** (as stated in [Melliti et al. 2016, Thm 1.1]): if `G(f)` is acyclic then
  `f` has a unique fixed point `y`, `Γ(f)` is acyclic, and **every `x` has a geodesic to `y`**,
  i.e. `d(x,y) = d_H(x,y) ≤ n`. **[verified]**
  This is our acyclic case. `ACap` gives `minLen ≤ tri(n)` from acyclicity of `D`; Robert gives
  `≤ n`. `LITERATURE.md` L4 notes Robert's hypothesis is already `Witness.IsRank` (`2n²`) in the
  tree, so this is *inside* the ranked class and contributes no new class — a useful negative.
* **Melliti–Regnault–Richard–Sené, arXiv:1606.05172 (2016) [verified, abstract]:** for every
  even `n` there is a **monotone** `f` and an initial `x` with a fixed point `y` reachable
  asynchronously, such that **every** asynchronous strategy from `x` to `y` has at least
  `2^{n/2}` updates. **In contrast**, if `f` is monotone then for every `x` some fixed point is
  reachable in **at most `n`** updates.

**Distance from us.** `f` is a *function*: each bit has one prescribed update. Our action set
gives a *relation* — two actions may write the same `v` from the same guard `u = p` with
different `c`, which no Boolean function allows. Our class is
`f_v(x) = c` when `x_u = ¬p`, `f_v(x) = x_v` otherwise, with `f_v` depending on **one** variable
`u ≠ v`. Call it **in-degree ≤ 1**. **[inferred]** The `2^{n/2}` construction needs AND/OR-type
monotone functions, i.e. in-degree ≥ 2; a monotone in-degree-1 network is a pure
copy/constant network (our `T n` and `PolyPlans`-type families), and no exponential diameter
is known for those.

**What it contributes — and the correction the record already made.** `LITERATURE.md` L4
judged this line **NO TRANSFER** and it was right; the reason is a distinction I would have
missed and which any future attempt must respect:

> **Every length theorem in this literature is a *universal-run* statement** — a potential
> decreases at every step, so *every* run is short. `PolyPlans` needs a **some**-run statement:
> *some* shortest plan is short. Universal-run theorems cannot give existential-run bounds.

And the failure is not merely methodological, it is **machine-checked**:
`M5L4.path6_not_descends_reachable : ¬ ∃ Φ, DescendsReach Path6.T Φ` — no `Φ : State → ℕ`
decreasing at every step exists on the record's own `n = 6` extremal task, because two actions
writing opposite values of one variable with compatible guards create a 2-cycle
(`0^6 ↔ 100000`). So the potential method is *impossible* at the extremum, not just weak. My
`S_m = 0.3` above is a statement about objects; L4's verdict on methods stands.

What this literature adds **on top of** L4 is one thing (a), which sharpens the same theme in a
second coordinate:

* **(a) The goal choice dominates, and it is exponential.** Melliti et al. prove that for a
  monotone network *every* start reaches *some* fixed point within **`n`** updates, while a
  *specified* fixed point can need **`2^{n/2}`** — same action set, linear or exponential,
  decided by which goal you name. L4's obstruction is about the *run*; this one is about the
  *goal*. Together they say a proof of (I∃) needs a bound for a prescribed goal **and** a
  prescribed style of run, and every theorem in either literature gives one or the other, never
  both. That is a clean explanation of why the record's single-goal and
  "for each start there is a good goal" results (`HoleBound`, `d_min`, `SingleGoal`) cannot
  settle (I∃), which quantifies over all goals.
* **(b) Robert's theorem** shows what a positive result looks like when the interaction graph is
  tame. Note that L4 already identifies Robert's acyclicity hypothesis as `Witness.IsRank`
  (`2n²`) in the tree, so it is inside the ranked class and adds no new class.

---

## 3. CP-nets and dominance testing — our open problem, stated as theirs

**`S_o = 0.85`.**

A CP-net is a preference model: each variable has conditional preference rules, and `o'`
*dominates* `o` iff there is a sequence of single-variable flips, each improving given the
current values of that variable's parents, from `o` to `o'`. The dependence graph is `D`. This
is exactly gated flips in the hypercube — our reachability — with the extra restriction that
in a CP-net only the *preferred* value of each flip is available in a context.

**What is proved** (Goldsmith, Lang, Truszczyński, Wilson, *JAIR* 30, 2008; arXiv:1401.3453)
**[verified]**:
* dominance and consistency for general CP-nets are **PSPACE-complete**, and the reductions are
  **from STRIPS planning** — the authors say the connection to planning is the point;
* for **acyclic** dependency graphs the complexity was settled earlier (tractable), matching
  our acyclic regime;
* **"We do not know whether dominance and consistency testing remain PSPACE complete when the
  number of parents in the dependency graph is bounded by a constant."**

That last sentence is the same question as ours, one language over: bounded parents = our
single-precondition class. **[inferred]** It is not the same problem — they ask the decision
complexity, we ask the plan length — but it is the same machine, and their literature contains
no bound of the shape (I∃).

**What it contributes.** A second community, with its own techniques and its own survey, that
has *also* not settled the bounded-parent case. That is worth knowing before spending more
effort on it: it is not a neglected corner. Their acyclic-case algorithm is also the right
comparison object for `ACap`.

---

## 4. Directed hypercubes with arbitrary orientations — why our potentials cannot work

**`S_o = 0.55`, `S_m = 0.7`.** Lower object similarity, highest methodological value.

* **Everett & Gupta, *Acyclic directed hypercubes may have exponential diameter*, Inf. Process.
  Lett. 32(5):243–245, 1989.** For every `n ≥ 1` there is an acyclic orientation of `Q_n` with
  diameter `≥ F_{n+1}` (Fibonacci). **[verified via Domshlak 2002, which quotes the result]**
* **Domshlak, *On Recursively Directed Hypercubes*, Electron. J. Combin. 9(1) R23, 2002.**
  **[verified, full text]** For recursively directed hypercubes: every such graph is **acyclic**,
  has a unique source `s` and sink `t`, and **`l(s,v) ≤ n+1` and `l(v,t) ≤ n+1` for every `v`**
  (Thm 3) — **yet the diameter is exponential** (Thm 4 gives a lower bound of order
  `(3/2)^{0.63n}`). Domshlak also states in the introduction that in AI these are exactly the
  preference orders of CP-nets, so §3 and §4 are the same structure seen twice.

**This is the most important entry in the document.** It says:

> **A linear bound on the distance from the start to every node, and from every node to the
> sink, is compatible with an exponential diameter.** The exponential distance sits between two
> "middle" nodes, not between the extremal ones.

Now look at what every technique in this project actually establishes. A potential/rank
argument asserts `ρ(start) ≤ B`, `ρ(goal) = 0`, and `ρ` decreasing by at least 1 per step, hence
`minLen ≤ B`. That is a **radius** statement about the chosen pair. The record has
machine-checked that state potentials, literal potentials, separable potentials, lexicographic
and any-dimension potentials, `CoreRank`, `LastOrder`, the Lipschitz laws and the window bound
all fail (addenda 178, 272, 273, 276, 290 and the "closed by machine-checked theorems" list).
Domshlak's construction explains *why that family of arguments is structurally fragile*: the
hypercube and acyclicity alone never force a small diameter. **Any proof of (I∃) must use (P2),
the subcube-uniformity of the orientation — no argument that only uses "it is a subgraph of
`Q_n`" or "`D` is acyclic" can be sufficient in principle.**

A second, sharper use: Domshlak's Theorem 3 is a *template for a positive result*. If you can
show that your start is a source and your goal is a sink — or more generally that
`l(start, ·) ≤ poly` and `l(·, goal) ≤ poly` — you get the bound. The record's `CoreRank` and
`lastOrder` results are exactly of this shape, and their limitation ("no extremal family is in
the class") is exactly the statement that the extremal families' extremal pairs are *not*
extremal in Domshlak's sense. **A promising reformulation of (I∃), which nobody has tried:
prove that for the pairs that maximise `minLen`, at least one of the two one-sided distances is
polynomial.** That is weaker than a potential and is not refuted by any of the record's
negative results.

**Why these examples do not transfer.** Both constructions choose orientations *edge by edge*.
Our orientation decides `2^{n−2}` edges at once and only in one direction (P2), so a
construction needing per-edge freedom is not available. The arXiv:2602.08708 authors say the
same thing in one sentence **[verified]**: "the direction in the hypercube defined by
STRIPS^1_1 actions is not recursively defined, but by directed hypercubes of dimension `n−2`."
**Whether any of these exponential orientations is realisable by subcube-uniform actions is
precisely the open question, not a known result.** I did not find any paper addressing that.

---

## 5. Unary STRIPS and causal graphs — the closest complexity classification

**`S_o = 0.8`, `S_m = 0.5`.**

**Brafman & Domshlak, *Structure and Complexity in Planning with Unary Operators*, JAIR 18
(2003) 315–349 [verified, abstract + intro]**. "Unary" = one *effect*, preconditions
unbounded. Results:

* causal graph a **polytree** with **bounded node indegree** ⟹ non-trivial **polynomial**
  plan generation;
* causal graph **directed-path singly connected** ⟹ even plan *existence* is NP-hard;
* acyclic causal graph with totally reversible operators can still have a **minimal solution
  exponentially long** in the description size;
* polytree with *unbounded* indegree: left open.

**Why this neither helps nor refutes us.** Our causal graph `D` has one edge per action, but a
variable `v` can be written by actions with *different* guards, so the indegree of `D` is
unbounded and `D` is not a polytree whenever `D` has a directed cycle — which is exactly the
remaining case after the record's condensation reduction. So the polynomial class does not
contain the hard instances. Conversely their exponential acyclic example uses multi-literal
preconditions — its operators read both a valve driver and a shared safety control unit — so it
is outside STRIPS-1-1; consistent with the record's machine-checked `minLen ≤ tri(n)` for
acyclic `D`.

**What it contributes.** (a) A precise statement of what kind of graph structure buys a
polynomial bound — polytree + bounded indegree — which suggests looking for a class that
contains the extremal families yet is not a polytree; the record's `Mix`, `NoCross`,
`DetEffect` and `LastOrder` classes are attempts of that kind. (b) The confirmation that
**dropping from many preconditions to one is the entire difficulty**: everything is hard at
`p = 2` preconditions, and the `p = 1` case is open at both communities.

---

## 6. Synchronizing automata and the Černý conjecture — the closest *proof shape*

**`S_o = 0.15`, `S_m = 0.55`.** Nothing to do with our graph; everything to do with what a
proof of a quadratic constant looks like.

**Černý (1964); state of the art [verified]**. An `n`-state DFA is synchronizing if some word
maps all states to one. The **Černý conjecture** says the shortest such word has length
`≤ (n−1)²`; the Černý automata **attain** `(n−1)²`; the best known upper bound is cubic,
`(7/48 + 15625/798768)n³ + o(n³)` (Shitov), improving Szykuła `≈0.1664n³`, improving
Pin–Frankl `(n³−n)/6`. **Open since 1964**; Trahtman's claimed proof was withdrawn by him
before his death.

The Pin–Frankl method: repeatedly find a word that *compresses the image set* `δ(Q, w)`; each
compression costs at most `C(n−|S|+2, 2)`; there are at most `n−1` compressions; multiply out.

**Why the analogy is exact in shape and useless in content.** Our situation is
conjecture-at-`C`-with-a-matching-extremal-family-`4n−13`, upper bound unknown, open for
years — the same sociology. But the machinery is a **monotone integer potential on the size of
a reachable set**, and the record already contains the analogue: `PolyReloc`, `PolyWrites`,
`PolyOcc`, `HoleBound`, `RepairBound` are all set-size currencies, and each is
**machine-checked equivalent to `PolyPlans`**. So importing the Pin–Frankl *shape* gives
nothing new — we already have that currency and it is exactly as hard as the target.

**What it does contribute.** Two calibration facts that bear on how to spend effort:
(i) a quadratic conjecture with a matching quadratic family can survive 60 years of serious
attack even with a well-developed technique; (ii) the extremal families are **very rare and
very hard to find** ("DFAs having quadratic reset threshold … are very difficult to find and
few of them are known" **[verified]**), which matches this project's experience that extremal
STRIPS instances have to be hand-built and that random search finds nothing (addendum 302).

### 6.1 Is our conjecture *equivalent* to Černý's? No — and here is the computation

This was asked directly, so it gets its own answer. The cleanest single reason is a measurement:

> **The Černý automata, which attain the conjectured bound for the reset threshold, have
> directed diameter exactly `n − 1`.** Computed for `n = 2..10`
> (`ro/cerny_reset_vs_diameter.py`): `C_n` has `rt = (n−1)²` and diameter `n − 1`, every `n`.

So the family that is *extremal* for Černý's functional is *maximally non-extremal* for ours.
The two conjectures are about **different graph functionals**:

* **Černý:** the *reset threshold* — the shortest word that works from **every** start at once
  (a ∀-start statement). Trivially `≤ 2^N`; conjecturally `≤ N²`.
* **Ours:** the *directed distance* from **one** start to **one** goal, for a system whose
  description is `O(n²)` actions but whose state set has `2^n` elements.

Three independent reasons they cannot be the same problem:

1. **The extremal families are disjoint.** As measured above. Moreover, for any `N`-state DFA
   the directed distance is trivially `≤ N − 1` (a shortest path visits distinct states), so a
   "diameter conjecture" in Černý's parameter `N` is *vacuous*. Our question is only
   non-trivial because our parameter is `log N`: we ask for `poly(log N)` diameter.
2. **The letters are structurally different.** A Černý letter is an arbitrary total map on the
   state set, i.e. a **global** move. A STRIPS-1-1 action is a **single-coordinate guarded
   assignment** — it changes one bit and reads one bit. Simulating one global move by
   single-bit moves costs many steps and, worse, the intermediate states are new states a plan
   may exploit, so a Černý lower bound does not transport. Equivalently: the class on our side
   is far narrower, and a bound for the narrow class says nothing about the wide one.
3. **No implication in either direction.** Černý bounds `rt` *in the state count*: for a
   `2^n`-state system that is exponential in our parameter and gives no diameter bound at all.
   And our class does not contain `C_n`, so a bound for our class does not transfer either.
   Note also that a *general* succinct encoding of a long path would need an odometer, which
   this fragment cannot force — the record already isolates exactly this: **counters are
   expressible but not forceable, because a STRIPS-1-1 action has exactly one precondition
   literal.**

**What is genuinely shared, and worth keeping.** (a) The meta-shape: *a distance-type quantity
is polynomial in the description size, for a family of `2^n`-state systems* — and the subset
automaton of an `n`-state DFA really does have `2^n` states, so Černý's question is literally a
question about a `2^n`-state system with an `n`-bit description. That is a real point of
contact. (b) **Černý's hardness is entirely in the ∀-start direction** — which is the same
universal-versus-existential theme as `LITERATURE.md` L4's universal-run obstruction, so it
*reinforces* our obstacle rather than duplicating our problem. (c) The Pin–Frankl proof method
is the record's existing set-size currency, already machine-checked equivalent to `PolyPlans`,
so importing it adds nothing (see §10.3).

**Verdict: siblings, not equivalents.** A proof technique might transfer — and §6 says the one
obvious candidate already is one of the seventeen equivalent forms — but the conjectures are
not equivalent, and settling either would leave the other open.


---

## 7. 1-safe Petri nets and T-systems

**`S_o = 0.4`, `S_m = 0.2`.**

arXiv:2602.08708 compiles STRIPS^1_1 into **conservative safe Petri nets** **[verified]**, so
this is the translation its authors chose. The classical complexity landscape (Esparza's
survey; Cheng–Esparza–Palsberg, *Complexity Results for 1-safe Nets*) **[verified]**: reachability
is **polynomial for marked graphs and for S-/T-systems**, **PSPACE-complete for 1-safe nets**
in general (and still PSPACE-complete for *unary* 1-safe nets — sequential and deterministic).

**Distance from us.** A STRIPS-1-1 action reads one place and writes another, which is a
transition with one input and one output arc *plus a read*, and the written places come in
complementary pairs (our bits). Complementary places with read arcs are not literally a marked
graph. And, decisively: **Petri-net theory asks whether a marking is reachable, never how long
the shortest sequence is.** So it can say nothing about (I∃).

**What it contributes.** Only this negative calibration: the *existence* question has been
poly-solved for the closest net classes for decades, so the hardness in our problem is
*specifically about length*, not about reachability. That is consistent with the record's
`VCRed` (acyclic-D *optimum* is NP-hard) and rules out a route that tries to get lengths out
of reachability algorithms.

---

## 8. Snake-in-the-box and induced paths in `Q_n`

**`S_o = 0.3`, `S_m = 0.15`.**

The longest **induced** path in `Q_n` ("snake") is `Θ(2^n)`: exact `1,2,4,7,13,26,50,98` for
`n = 1..8`, general bounds between `(77/256)·2^n` (Abbott–Katchalski 1991) and `2^n − 1`
**[verified]**. The cycle variant ("coil") goes back to Evdokimov (1969). The arXiv:2602.08708
paper explicitly names this connection **[verified]**.

**Why it is only a calibration.** Our shortest paths need not be induced (chords between
non-consecutive states are allowed; only the *directed* path must be shortest), and — more to
the point — Everett–Gupta's key observation is that "the edges of any chordless path can be
oriented so that this path is shortest". A chordless path is exactly what makes per-edge
orientation feasible; a long induced path gives the *undirected* room for a counterexample but
not the orientation. So the snake numbers bound how long a candidate counterexample could be
(`≈ 0.3·2^n`), and nothing more.

Useful as a sanity scale: the record's `Path6` has `minLen = 39` at `n = 6` where the longest
snake is 26, and the record's class max at `n = 8` is `≥ 59` where the longest snake is 98 — our
objects are in the same order of magnitude and growing at most quadratically, while the
undirected room is exponential. **That gap is the quantitative form of the conjecture.**

---

## 9. STRIPS^1_1 itself

**`S_o = 1.0`.** **Bylander 1994** (PSPACE-completeness at two preconditions; NP-hardness of
STRIPS^1_1); **Edelkamp & Jonsson 2024** (`P_n` and the hypercube framing);
**Edelkamp, Fink, Gregor, Jonsson, Nebel, arXiv:2602.08708 (9 Feb 2026) [verified, full text]**,
whose own words are: "the exact complexity of STRIPS^1_1 remains unknown, i.e. there is no
proof of containment in NP nor for PSPACE-hardness", and whose closing conjecture is that
STRIPS^1_1 "will not induce exponentially long plans". They prove the class maximum is 29 at
`n = 5` and 39 at `n = 6` by SAT, exhibit a 50-action plan at `n = 7` with no upper bound, and
provide an appendix "failed proof attempt by an LLM" of a polynomial bound, which **they
disown** ("not convinced that its proof is complete"). Their appendix attempt runs through
"each variable flips `O(n)` times" — the same statement as (I∃).

Their paper also states the two structural facts that frame everything: each STRIPS^1_1 action
covers `2^{n−2}` edges of one direction, and "the direction … is not recursively defined".

---

## 10. What this suggests for proving `C = 4`

Ordered by how much I think it is worth, with the reason.

1. **Use (P2), and only (P2).** §4 is a constructive proof that hypercube structure plus
   acyclicity is compatible with exponential diameter, so *no* argument resting on the graph
   being a subgraph of `Q_n`, or on `D` being acyclic, can suffice in principle. Everything
   that has failed in this project is of that kind. The orientation's uniformity — one action,
   `2^{n−2}` edges, one direction — is the only remaining resource, and I could find no paper
   that exploits an analogous uniformity.

2. **Try the one-sided (Domshlak-shaped) reformulation.** Instead of a potential from start to
   goal, prove that for the pairs maximising `minLen`, **one** of the two one-sided distances
   is polynomial. Domshlak's Thm 3 shows a structure can have both one-sided distances linear
   while the diameter is exponential, so this is genuinely weaker than a potential. Two things
   to be careful about: it is **not** refuted by `M5L4.path6_not_descends_reachable`, because
   that theorem kills *every-step-decreasing* potentials rather than one-sided distances; but
   it must also be checked against `LITERATURE.md` L3's finding that the content here is
   **entirely directional** (symmetrised distances 3, 5, 5 against directed 39, 49, 59), so a
   one-sided argument must not silently symmetrise. This is the only reformulation I found that
   is both new to the project and not obviously equivalent to `PolyPlans`. Worth a
   member-direction, with those two caveats written into the brief.

3. **Do not re-import set-size compression.** §6's Pin–Frankl method is the record's
   `PolyReloc`/`HoleBound` currency, already machine-checked equivalent to `PolyPlans`. Adding
   it as an eighteenth equivalent form is explicitly forbidden by standing rule 193.

4. **Take the two "one-or-the-other" lessons seriously, together.** §2's `n` vs `2^{n/2}`
   contrast says any result of the form "for each start there is *some* good goal" cannot
   settle (I∃), which quantifies over all goals; `LITERATURE.md` L4's
   universal-run/existential-run distinction says any result of the form "every run is short"
   cannot settle it either, which quantifies over one run. A proof needs a prescribed goal
   **and** a prescribed run, and the record's `HoleBound`, `d_min` and single-goal results are
   of the first shape while every potential is of the second. Stated positively: the target is
   an **existential** statement in both coordinates, and nothing in either literature is.

5. **Calibrate against snake numbers and against `4n − 13`.** Both are now precise: a
   counterexample must be a path of length `ω(n²)` (quadratic is attainable) inside a
   subcube-uniform orientation, and its profile must beat `4n − 13` on one variable.

---

## 11. What I did not find

Stated explicitly so nobody repeats the search:

* **no paper bounding the diameter of an asynchronous Boolean network with in-degree ≤ 1.**
  The known exponential constructions use monotone AND/OR functions (in-degree ≥ 2) or
  arbitrary per-edge orientations.
* **no paper on "subcube-uniform" orientations of `Q_n`** — the defining constraint of
  STRIPS-1-1 (P2) appears in the literature only as the negative remark quoted in §9.
* **no resolution of the CP-net bounded-parents question** (§3), which is the closest
  published statement of our case.
* **no length bound from Petri-net theory** — that literature asks existence, not length.
  (This discharges the record's pending entry L1 in the negative direction only.)
* **no published polynomial plan bound for STRIPS^1_1**, consistent with §9's own summary.
* **nothing for the record's still-pending entries L2 (MAPF / token sliding) and L6, L7.** I
  did not search those; they remain pending.

Also worth stating: I did **not** find any paper that refutes `PolyPlans`, and I did not find
any paper that proves it. The question is open in every literature I looked at, which is the
one thing all seven sections agree on.

---

## 12. References

1. T. Bylander. The computational complexity of propositional STRIPS planning. *Artificial
   Intelligence* 69(1–2):165–204, 1994.
2. S. Edelkamp, A. Jonsson. [Initial observations on STRIPS^1_1.] 2024.
3. S. Edelkamp, J. Fink, P. Gregor, A. Jonsson, B. Nebel. *Intermediate Results on the
   Complexity of STRIPS^1_1.* arXiv:2602.08708v1, 9 Feb 2026. (Table 1: `l_P, l_Q, l_R` for
   `n = 6..16`; verified quotes in §9.)
4. H. Everett, A. Gupta. Acyclic directed hypercubes may have exponential diameter.
   *Information Processing Letters* 32(5):243–245, 1989.
5. C. Domshlak. On recursively directed hypercubes. *Electronic Journal of Combinatorics*
   9(1):R23, 2002.
6. T. Melliti, D. Regnault, A. Richard, S. Sené. Asynchronous simulation of Boolean networks by
   monotone Boolean networks. arXiv:1606.05172, 2016 (ACA 2016).
7. J. Goldsmith, J. Lang, M. Truszczyński, N. Wilson. The computational complexity of
   dominance and consistency in CP-nets. *JAIR* 30, 2008; arXiv:1401.3453.
8. R. I. Brafman, C. Domshlak. Structure and complexity in planning with unary operators.
   *JAIR* 18:315–349, 2003; arXiv:1106.5256.
9. J. Černý. Poznámka k homogénnym eksperimentom s konečnými automatami. 1964. — see the
   surveys arXiv:2508.15655 (List of Results on the Černý Conjecture) and arXiv:2608.24245
   (Open Problems); Shitov's cubic bound, Szykuła's improvement, Pin–Frankl `(n³−n)/6`.
10. J. Esparza. *Decidability and complexity of Petri net problems — an introduction.*
    —— A. Cheng, J. Esparza, J. Palsberg. *Complexity results for 1-safe nets.*
11. H. L. Abbott, M. Katchalski. On the snake in the box problem. *J. Combin. Theory Ser. B*,
    1988; and the 1991 general bound `(77/256)·2^n`. Lower-bound table via arXiv:1603.05119.
12. A. A. Evdokimov. Maximal length of circuit in a unitary `n`-dimensional cube.
    *Mathematical Notes* 6(3):642–648, 1969.

Project-internal items referenced above are documented in `/HANDOFF.md` §48 addenda 193, 290,
297–308 and in `/RESULTS.md`. Specifically:

* `LITERATURE.md` (repo root; swarm `smw3svo6y`, judged) — the record's earlier review, whose
  L3, L4, L5 verdicts this document defers to and whose L1, L8 pendings it partly discharges.
* `M5L4.path6_not_descends_reachable` (`lean/Strips11/L4Energy.lean`) — no every-step-decreasing
  potential exists on `Path6`; the machine-checked obstruction behind L4's NO TRANSFER.
* `DetEffect.minLen_le_card` — positive-effect tasks are polynomially bounded, so the whole
  question is whether a *negative* effect literal can force superpolynomially many steps (L5).
* `ACap`, `CoreRank`, `HoleBound`, `PolyReloc`, `Path6`, the certified engine's `4n − 13`, the
  class-maximum ladder `3, 7, 15, 29, 39, ≥50` — as documented in `HANDOFF.md` and `RESULTS.md`.
