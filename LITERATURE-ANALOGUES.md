# LITERATURE-ANALOGUES: solved relatives of STRIPS-1-1 (search of 2026-11-24)

Complements `LITERATURE.md` (Boolean networks L4, reconfiguration diameters L3, planning complexity L5)
and `LITERATURE-C4.md` (CP-nets, directed hypercubes, unary STRIPS / causal graphs, Černý, 1-safe
Petri nets, snake-in-the-box).  This round searched the areas those files left pending or did not
consider, guided by this session's reformulations (tokens, gears, lockstep, catalysed conversions,
read-only observation).  Verdict per area: what is solved, what transfers, what does not.

## A1. 1-dependent unary planning by domain size — THE CLOSEST SOLVED RELATIVE

STRIPS-1-1 = unary operators (one effect), **1-dependent** (one precondition on another variable),
**binary** domains, **arbitrary (cyclic) causal graph**.  The planning literature has settled every
neighbour except ours:

| setting | minimal plans | source |
|---|---|---|
| binary, many preconditions, acyclic causal graph (3S, Chinese rings `P_n`) | exponential (`2^n − 1`) | Bäckström–Nebel 1995; Jonsson–Bäckström 1998; Giménez–Jonsson JAIR 31 (2008) §4.3 |
| **domain 3**, one precondition on the predecessor, **chain** causal graph (`C^3_n`) | **exponential** | Domshlak–Dinitz, ECP 2001 (cited in Giménez–Jonsson JAIR 34 (2009) p. 675, and Brafman–Domshlak JAIR 18 (2003) §5) |
| domain ≥ 5, chain (`C^5_n`) | existence NP-hard | Giménez–Jonsson JAIR 34 (2009), arXiv:1401.3467 |
| binary, chain (`C^2_n`) / polytree, bounded in-degree | polynomial | Brafman–Domshlak JAIR 18 (2003), arXiv:1106.5256 |
| binary, polytree, k-dependent, k ≤ 3 | polynomial plan generation ("how many times each variable can change") | Giménez–Jonsson, ICAPS 2009 / AIJ 2012 |
| binary, one precondition, acyclic | polynomial (`2n²`) | here: `Strips11` ranked class |
| unary + single-valued (US) | polynomial | Bäckström–Nebel 1995 |
| **binary, one precondition, cyclic** | **OPEN = STRIPS-1-1** | (no paper found addressing it) |

**Mechanism of the domain-3 exponential (reconstructed).**  Let `v_{i−1}` have the 3-cycle domain
transition graph `a → b → c → a`.  If `v_i`'s three transitions demand `v_{i−1} = a, c, b` (reverse cyclic
order), `v_{i−1}` must travel two steps per demand: two full laps per lap of `v_i` — a 2:1 GEAR, hence
`2^n` along a chain.  A binary variable's DTG is the 2-cycle `0 ↔ 1`, where "reverse order" equals
forward order: each flip demands at most one change of the predecessor, gain ≤ 1.  This is exactly why
binary chains/polytrees are polynomial, and it identifies the ONLY possible exponential mechanism in
STRIPS-1-1: a **cycle of binary variables acting as a multi-state rotor** (a token lapping a literal
cycle), demanded in reverse cyclic order by single-literal preconditions.  This is the gear-stacking
question of HANDOFF §50, now with a published model to emulate.

**Concrete next step.**  Try to emulate one `C^3_n` variable (a 3-state rotor driven in reverse order)
by a cyclic binary STRIPS-1-1 gadget with single preconditions; either a 2-level emulation (gain 4)
exists — then super-polynomial plans follow by chaining — or the failure isolates the lemma
("a token on a literal cycle cannot be demanded in reverse cyclic order": in the token game cross-token
interaction is exclusion only, i.e. negative demands).

## A2. Immediate-observation (IO) Petri nets — the closest MODEL

IO transition `(p_s, p_o) ↦ (p_d, p_o)`: one token moves while observing another (Esparza–Raskin–
Weil-Kennedy, arXiv:1902.03025; Raskin–Weil-Kennedy arXiv:2001.09966, 2007.09189).  STRIPS-1-1 is the
1-safe IO net in which every agent is confined to its own pair of places.
* Reachability is PSPACE-hard **already for 1-safe IO nets**; the TM construction uses a head agent over
  `O(K)` places and cell agents over `2|Σ|` places (handshake: cell observes head, head observes cell).
  So the hardness boundary is again **agent arity 2 vs ≥ 3** — consistent with A1.
* IO Shortening Theorem: `M′ →* M` ⇒ a witness of accelerated length `≤ (n³+1)^n`; IO nets are globally
  flat.  For 1-safe nets accelerated length = length: only an exponential bound.  Not useful.
* Non-forgetting IO nets: reachability NP (phases at first enablings, ≤ |P|² phases, max-flow per phase);
  no-near-miss pairs: P.  Neither restriction fits STRIPS-1-1 (observations are lost; places hold ≤ 1).
  The phase/flow certificate is a proof template worth noting.

## A3. Parallel rotor-router walks — superpolynomial PERIODS need synchrony

Chalopin, Das, Gawrychowski, Kosowski, Labourel, Uznański (arXiv:1407.3200, DISC 2015): period of
parallel rotor walks can be `2^{Ω(√(n log n))}` (balloons with coprime cycle lengths, LCM / Landau),
upper bound `exp(O(√(m log m)))`; the TRANSIENT is polynomial (`O(m⁴D² + mD log k)`).  The superpolynomial
behaviour is the LCM of independent, synchronously forced components.  In STRIPS-1-1 moves are
asynchronous with free waiting, so independent components decouple and distances ADD: the LCM clock
needs exactly the forced lockstep that asynchrony removes.  No transfer; confirms that super-polynomial
length must come from coupling (gears, A1), not from coprime periods.

## A4. ARRIVAL — exponential runs, short flow certificates

Dohrau–Gärtner–Kohler–Matoušek–Welzl (arXiv:1605.03546): switch-graph train reachability is in
NP ∩ coNP (switching flows as certificates) although runs can be exponential; subexponential algorithm
`2^{O(√n log n)}`.  Deterministic, so the flow fixes the run; for STRIPS-1-1 a flow/Parikh certificate
would need an ordering argument.  Template only (cf. IO non-forgetting phases, A2).

## A5. Token sliding / independent-set reconfiguration on directed graphs

Directed token sliding: NP-complete / W[1]-hard on DAGs (arXiv:2203.13435, 2504.10671 MFCS 2025);
on DAGs every sequence has length `O(|V|²)` (each token visits a vertex once); polytrees linear.  Our
token game is directed token sliding with a matching as conflict graph plus spawning; the acyclic case
matches our `2n²` class.  Nothing for cyclic digraphs.

## A6. Chemical reaction networks with catalysts

Alaniz, Fu, Gomez, Grizzell, Rodriguez, Schweller, Wylie (arXiv:2211.12603, TCS 2025): reachability is
polynomial without void/autogenesis rules, PSPACE-complete for bimolecular 2-source 2-consuming; SAND 2025:
polynomial DP for mostly-catalytic void rules.  Our actions are catalysed unimolecular conversions with
one molecule per species pair (counts in {0,1}); not covered (their models are count-based).

## A7. Smaller items

* **Most permissive Boolean network semantics** (Chatain–Haar–Kolčák–Paulevé–Thakkar, arXiv:1808.10240,
  1905.13467): reachability in P for locally monotone networks — an over-approximation, not our exact
  asynchronous semantics; asynchronous reachability PSPACE-complete via safe read Petri nets.
* **Compact plan representations** (Bäckström–Jonsson JAIR 44 (2012), arXiv:1401.5848): macro / automaton
  plans can represent some exponential plans but cannot compress all long plans unless the class is
  special — the certificate route needs class-specific structure.
* **Self-stabilisation move complexity**: central-daemon algorithms in the literature are polynomial;
  exponential move counts appear under distributed unfair daemons — not a transferable theorem.
* **Asynchronous Boolean network synchronisation** (arXiv:2203.05298): in-degree-one bounds `~2F(n+2)`
  for synchronising words — different question.

## Summary

The search found no theorem that settles STRIPS-1-1, but it located the problem precisely: it is the
**binary, 1-dependent, cyclic-causal-graph** corner of a fully mapped landscape (A1), whose three-valued
neighbour has exponential plans through a 2:1 gear mechanism and whose acyclic binary neighbour is
polynomial because binary variables cannot gear.  The same arity-2 vs ≥3 boundary separates
polynomial from PSPACE-hard in IO Petri nets (A2).  The open question is therefore whether cycles of
binary variables can emulate a 3-state rotor driven in reverse order — the gear-stacking question.

# Round 2 (2026-11-24): far-away fields — connections and ideas

Question asked of each area this time: not "does it solve STRIPS-1-1" but "does it give a usable
idea, lemma template or calibration".  Each entry ends with **Idea** (what we can take) and/or
**Limit** (why it does not transfer).

## B1. Reversible pebbling (Bennett 1989; Li–Tromp–Vitányi; Královič; Buhrman–Tromp–Vitányi)

Rule on a path `1 → 2 → … → n`: a pebble may be **placed on or removed from** vertex `i` iff vertex `i−1`
carries a pebble.  That is literally a STRIPS-1-1 chain (`x_i := 1 if x_{i−1}=1`, `x_i := 0 if
x_{i−1}=1`).  Known: with `k` pebbles, time `T(k) = 3T(k−1)+1`, i.e. `n^{log₂3}` at `k = log n` and
exponential tradeoffs (`2^{Ω(n/k)}`-type) for small `k`; Královič: `Ω(n log n)` moves at optimal space.
* **Limit.** All super-linear lengths come from the **global pebble budget**.  STRIPS-1-1 cannot express
  a global cardinality bound (single-literal preconditions), and without budget the path costs `2n−1`.
  In token-game terms tokens are never destroyed, so the Bennett lower-bound argument (re-pebbling
  forced by a budget) has nothing to force.
* **Idea.** Super-polynomial length in a single-predecessor rule system needs a *resource that must be
  recycled*.  In STRIPS-1-1 the only recyclable resource is the binary variable itself (twin exclusion,
  a budget of 1 per variable).  The gear question is: can twin exclusion on a cycle simulate a budget?

## B2. East model / kinetically constrained models (Chung–Diaconis–Graham 2001; Faggionato–Martinelli–Roberto–Toninelli; Marêché; Hartarsky–Toninelli book 2024)

East: site `i` may flip (either way) iff site `i−1` is empty — again the B1 rule.  CDG: with at most
`n` simultaneous zeros one can reach distance `2^n − 1`; the minimal number of extra zeros needed to
"kill" a zero at distance `ℓ` is `⌈log₂ ℓ⌉` (the **energy barrier**), and relaxation time is `(1/q)^{barrier}`.
FA-1f (one facilitating neighbour, undirected) and the general-constraint combinatorics of Marêché.
* **Idea (potential template).**  CDG's argument is a hierarchical *excitation count*: track the number
  of simultaneously "excited" sites along an optimal path and prove the barrier is logarithmic,
  hence configurations are recursively reconstructible.  For STRIPS-1-1 the analogue is the number of
  variables simultaneously off both their initial and goal value (or: number of live tokens).  If a
  shortest plan never needs more than `O(log n)` simultaneous excitations *per walk*, the CDG recursion
  gives polynomial length.  Not yet tested on our data (theory-first: candidate invariant).
* **Limit.** KCMs are homogeneous and undirected per site; our constraints are heterogeneous and
  differ per flip direction.

## B3. McMillan complete prefixes for contextual (read-arc) nets (McMillan 1992; Esparza–Römer–Vogler 2002; Vogler–Semenov–Yakovlev; Baldan–Corradini–König–Schwoon 2007/08; Rodríguez–Schwoon–Baldan CONCUR 2011)

STRIPS-1-1 **is** a 1-safe contextual net: places `(x,0),(x,1)`, each action consumes its own
variable's place, produces the twin, and **reads** one place.  Complete finite prefixes exist; given a
complete prefix, reachability is NP-complete; contextual prefixes can be exponentially smaller than the
prefix of the produce/consume ("PR") encoding, but for 1-safe nets the number of histories equals the
PR-prefix size.
* **Idea 1 (cut-off ≈ `ideal_odd`).**  The cut-off principle — an event whose local configuration `[e]`
  repeats the marking of a smaller one is redundant — is the unfolding-theory form of our machine-checked
  `ideal_odd` (dependency ideals of a shortest plan never repeat a state).  The literature's
  *adequate orders* (ERV) are exactly the device that makes this cut-off sound for all reachable
  markings simultaneously.
* **Idea 2 (optimal substructure over ideals — a cheap new lemma).**  In a net, the suffix
  `π \ I` of a dependency ideal `I` is executable from `Mark(I)` alone.  Hence: *every dependency ideal
  of a shortest plan is itself a shortest plan to its own final state* (otherwise splice a shorter
  plan in front of `π \ I`).  This "ideal optimality" lemma strengthens `ideal_odd` and is the natural
  next Lean statement on top of `ideal_delete_valid` (it needs: the suffix is valid from the ideal's
  final state).  It turns the open problem into a statement about *local configurations* `[e]` — the
  causal past of one action occurrence — which is the object the gear analysis already looks at.
* **Limit.** PolyPlans ⇔ "the size-ordered ERV prefix has polynomial-size configurations for every
  marking" — a reformulation, not a proof; no general polynomial bound on prefixes of 1-safe nets exists
  (they are PSPACE-complete).

## B4. Max-plus algebra / timed event graphs — transience bounds (Hartmann–Arguelles 1999; Charron-Bost–Függer–Nowak 2015, arXiv:1405.3458; Merlet–Nowak–Sergeev)

Marked graphs (every place one producer, one consumer) evolve as max-plus linear systems; the
transient before periodicity is bounded polynomially in `n` and in the weight gap (girth/cyclicity
bounds; Wielandt-type `O(n²)` for Boolean matrices).
* **Idea.**  This is the published theory behind our proven *rotor / zero-player MX* case
  (`zp_dist_general`, `fun_shortest`): when every literal has a unique consumer the system is a marked
  graph and transience bounds apply.  Our proofs could cite this as the classical analogue; the open case
  is exactly where a literal has **several readers with conflicting demands** (non-marked-graph).

## B5. Local Max-Cut FLIP dynamics (Poljak 1995; Monien–Tscheuschner 2010; Michel–Scott)

Every improving FLIP sequence is `O(n²)` on **cubic** graphs (Poljak); maximum degree **4** admits
`Ω(2^n)` executions.  Same "arity 3 vs 4" style threshold as A1/A2.
* **Idea.**  Poljak's proof bounds the number of flips of each vertex by charging them to its
  neighbourhood; it is a local amortisation that only works because a degree-3 vertex has a
  *majority* determined by one neighbour.  Analogue for us: a binary variable's flip is determined by
  one literal — a charging argument "each flip of `x` is paid by a flip of its witness" is our token-walk
  bridge (`TokWalk`).  The exponential degree-4 construction uses vertices whose decision depends on two
  neighbours — the analogue of the 3-state rotor.
* **Limit.** Universal-run theorem (every improving run), like L4; we need an existential bound.

## B6. Towers of Hanoi variants (Sapir 2004 "The Tower of Hanoi with forbidden moves"; linear Hanoi `3^n − 1`)

Each disk is a 3-valued variable; the linear (adjacent-pegs) variant needs `3^n − 1` moves and is
precisely the A1 domain-3 gear (a disk going `0 → 2` must pass `1`, and the smaller tower must move
twice in reverse order).  Sapir classifies all move digraphs on 3 pegs: exponential growth rates are
determined by the digraph.
* **Idea.** Calibration: every known exponential Hanoi variant needs ≥ 3 positions per disk *and*
  multi-disk preconditions ("all smaller disks elsewhere").  Both are absent in STRIPS-1-1; Sapir's
  classification by move digraph is the model for a classification "by literal digraph" of which
  binary cycles can act as 3-position pegs.

## B7. Token swapping and shortest token sliding (Bonnet–Miltzow–Rzążewski 2018; Kamiński et al.; shortest sliding on caterpillars/spiders/trees)

Token swapping on trees: polynomial-length, NP-hard to optimise; shortest independent-set sliding is
polynomial on paths/caterpillars/spiders.  Calibration only: when length is polynomial, hardness sits
in *optimisation*, never in length — consistent with Bylander (L5): hardness and length are disjoint.

## B8. Self-stabilising token rings (Dijkstra 1974; Fokkink–Hoepman–Pang 2005)

Dijkstra's K-state ring needs `K ≥ n − 1` states per process; with 2 states per process the ring
cannot stabilise and Dijkstra needs 3- and 4-state machines (the 4-state one is two bits per process).
* **Idea.** Another instance of "binary agents cannot carry a rotor": circulating a token on a ring of
  binary processes requires either more states or a distinguished process.  In STRIPS-1-1 a literal
  cycle plays the role of the ring; the 4-state = 2 bits construction is a template for how *pairs* of
  binary variables might emulate a 3/4-state rotor — the sec63 search target.

## B9. String rewriting with context (leftist grammars; one-rule length-preserving systems)

Leftist grammars (Motwani et al.; Jurdziński; Chambart–Schnoebelen arXiv:1001.5047): bounded
reachability NP-complete, general accessibility non-primitive-recursive; one-rule length-preserving
systems have derivations `≤ n²/4` (`ba → ab`).  Our actions are letter-to-letter rewrites whose context
is at an arbitrary, fixed position — non-local, so these results do not apply.  Noted for completeness.

## B11. Boolean automata cycles and double cycles (Demongeot–Noual–Sené; Melliti–Noual–Regnault–Sené–Sobieraj arXiv:1310.5747; Alcolei–Perrot–Sené arXiv:1510.05452)

An automaton of in-degree one updates as `x_i := x_{i−1}` or `x_i := ¬x_{i−1}`; in STRIPS-1-1 this is
the pair of actions `x_{i−1}=b → x_i := b` (resp. `¬b`) — both directions of `x_i` guarded by the
same variable.  For (intersecting) cycles of such automata the asynchronous attractors and transients
are fully characterised; asynchronous transients are short, and complexity arises only when two
cycles intersect (double cycles, flowers, chains of cycles).
* **Idea.** These are exactly our "rotor" gadgets (a token running round a literal cycle), and the
  intersection classification (positive/negative cycles sharing one automaton) is the catalogue of how
  two rotors can be coupled with single-literal preconditions — the first case to check for a 2:1 gear.
  (Not verified here: whether the papers' transient bounds are polynomial in all cases — to be checked
  against arXiv:1310.5747 §4.)  Conjectural pointer: if in-degree-one couplings are gear-free, a gear
  must use variables whose two directions are guarded by *different* variables (allowed in STRIPS-1-1,
  impossible in a Boolean automata network of in-degree one): **gears need split guards**.
* **Limit.** They study attractors (all runs), not shortest paths.

## B10. Contextual summary of round 2

Across seven far-away fields, every superpolynomial length comes from one of three sources:
(i) **≥ 3 local states** that must be traversed in a forced order (Hanoi, C^3, IO heads, Dijkstra K);
(ii) a **global resource budget** (reversible pebbling, CDG energy cap);
(iii) **higher arity** of the local rule (degree-4 FLIP, multi-precondition planning).
STRIPS-1-1 has none of them *explicitly*.  A proof of PolyPlans must show that binary cycles cannot
synthesize (i) or (ii); a counterexample must build one of them out of binary cycles.  The two concrete
theory items produced by this round are:
1. **Ideal optimality** (B3, Idea 2): every dependency ideal of a shortest plan is shortest — **formalised**
   as `Strips11.IdealOpt.ideal_opt` (with `projI_valid`, `projR_valid`: an ideal's projection is a valid plan
   and the rest of the plan runs from its end state to the same final state); standard axioms only.
2. **Excitation barrier** (B2): bound the number of simultaneously excited variables per walk, CDG-style.

### Round-2 sources
* Bennett, *Time/space trade-offs for reversible computation*, SIAM J. Comput. 1989; Li, Tromp, Vitányi,
  *Reversible simulation of irreversible computation*, Physica D 1998; Buhrman, Tromp, Vitányi,
  *Time and space bounds for reversible simulation*, ICALP 2001; Královič, *Time and space complexity of
  reversible pebbling*, SOFSEM 2001.
* Chung, Diaconis, Graham, *Combinatorics for the East model*, Adv. Appl. Math. 2001; survey
  https://arxiv.org/abs/1205.1607; Marêché https://arxiv.org/abs/1707.06924; Hartarsky–Toninelli
  https://arxiv.org/abs/2412.13634.
* Baldan, Corradini, König, Schwoon, *McMillan's complete prefix for contextual nets*, ToPNoC 2008
  (https://www.math.unipd.it/~baldan/Papers/Soft-copy-pdf/ToPNoC-ufo.pdf); Rodríguez, Schwoon, Baldan,
  CONCUR 2011 (https://www.math.unipd.it/~baldan/Papers/Soft-copy-pdf/concur11.pdf); Esparza, Römer,
  Vogler, FMSD 2002.
* Charron-Bost, Függer, Nowak, transience bounds, https://arxiv.org/abs/1405.3458; Hartmann, Arguelles,
  Math. Oper. Res. 1999.
* Monien, Tscheuschner, *On the power of nodes of degree four in the local max-cut problem*, CIAC 2010;
  Elsässer–Tscheuschner https://arxiv.org/abs/1004.5329; Poljak, SIAM J. Comput. 1995.
* Sapir, *The Tower of Hanoi with forbidden moves*, Comput. J. 2004.
* Bonnet, Miltzow, Rzążewski, *Complexity of token swapping and its variants*, Algorithmica 2018.
* Fokkink, Hoepman, Pang, *A note on K-state self-stabilization in a ring with K = N*, NJC 2005
  (https://satoss.uni.lu/jun/papers/NJC05.pdf).
* Chambart, Schnoebelen, leftist grammars, https://arxiv.org/abs/1001.5047.

# Round 3 (2026-11-24): the Petri-net / automata-network neighbourhood

## C1. Translation
STRIPS-1-1 = 1-safe net with read arcs, places `(x,0),(x,1)` per variable (n two-place state-machine
components), each transition moves the token of its own component and reads one place of another
component = 1-safe **immediate-observation net with two-place agents** = **asynchronous automata network
with Boolean automata, each local transition conditioned by at most one other local state**.

## C2. Process Hitting (Paulevé–Magnin–Roux, MSCS 2012; Folschette et al. TCS 2015; tool Pint) — SAME CLASS, MULTIVALUED
A Process Hitting is a set of *sorts* (automata) with *processes* (local states) and *actions*
`a_i → b_j ↗ b_k`: process `a_i` hits `b_j`, which bounces to `b_k` (self-hits `a = b` allowed =
unconditioned transitions).  That is precisely unary, 1-dependent planning with multivalued variables;
**STRIPS-1-1 = Process Hitting with two processes per sort.**  The systems-biology community uses it
for Boolean/multivalued gene networks.  What is known:
* reachability for general automata networks / bounded nets is PSPACE-complete (cited in Paulevé,
  arXiv:1608.05548, intro); for PH the authors give only **static approximations** (over- and
  under-approximations via abstract interpretation), "of low theoretical complexity, in particular when
  the number of processes per sort is limited" — polynomial in the number of sorts, exponential in the
  sort size.  So for the Boolean case the approximations are polynomial, but they are incomplete.
  No exact complexity result for two processes per sort was found (`arXiv:1804.07543` explicitly says no
  proof of hardness/easiness is known for Boolean networks).
* **Local causality** (Paulevé–Magnin–Roux; "Graph of Local Causality"; Paulevé arXiv:1608.05548
  Def. 5–8, Prop. 1, Thm. 1): an *objective* `a_i ↝ a_j` is solved by an acyclic local path in automaton
  `a`, each transition of which raises objectives `s(b) ↝ b_k` for its condition.  For Boolean automata a
  local path is a single transition, so the GLC is exactly our **justification structure** (`justL`,
  token walks).  Their under-approximation = sufficient conditions when the objective graph is
  well-founded; their over-approximation = least fixed point of objectives (Prop. 1).  Thm. 1: every
  *minimal* trace uses only transitions of the reduced set `tr(ℬ)`.
* **Idea.** The Paulevé machinery fails to be complete precisely when objectives form cycles through
  "re-required" local states — i.e. when a variable must be flipped back and forth.  That is the
  gear/revisit phenomenon of HANDOFF §50 in their language; a completeness proof for their
  under-approximation in the Boolean case would be a proof of a short-witness theorem.

## C3. Goal-driven unfoldings (Chatain–Paulevé, CONCUR 2017, LIPIcs 18) — our minimality notion is theirs
Def. 6 (verbatim): a firing sequence is *cycling* if it visits a marking twice; it is *minimal* if **no
permutation** of it (feasible reordering, i.e. other linearisation of the same configuration) is cycling.
Def. 7: minimal configurations.  Lemma 8: reachable ⇔ reachable by a minimal sequence (cut the cycle).
They build a finite prefix preserving **all** minimal configurations to the goal (Thm. 11, 13), with at
most one non-cutoff event per reachable marking; no size/depth bound (Alt(E) may be exponential).
* **Connection.** "No linearisation of the configuration repeats a marking" is exactly our trace
  no-repeat: every prefix of a linearisation is a dependency ideal, so Chatain–Paulevé minimality is the
  ideal-level statement whose parity form we proved as `ideal_odd`, and every shortest plan is minimal in
  their sense.  Our `IdealOpt.ideal_opt` (ideals of shortest plans are shortest) is strictly stronger
  than their minimality and is the lemma their prefix construction implicitly relies on.
* **Idea.** PolyPlans ⇔ the minimal configurations of Boolean IO nets have polynomial size.  Their
  goal-driven prefix + model reduction is the computational form of the question; a *structural* bound
  would need the extra fact that Boolean components cannot carry cycles in the objective graph more than
  polynomially often — the gear question again, but now phrased on configurations (partial orders),
  which removes all interleaving noise from the data analysis.

## C4. General 1-safe-net complexity landscape (Cheng–Esparza–Palsberg TCS 1995; Esparza's lecture notes "Decidability and complexity of Petri net problems")
1-safe reachability PSPACE-complete, also for free-choice 1-safe nets and for nets in which every
transition has equally many input and output places (our case, counting read arcs as loops); acyclic
nets NP-complete; conflict-free and marked graphs / S-systems polynomial.  None of the PSPACE-hardness
constructions keeps components at two places with a single tested place per transition; the hardness
gadgets need either multi-place components (IO nets, PH with ≥3 processes) or transitions synchronising
two moving components.  Our class sits strictly between the polynomial classes and these gadgets.

## C5. Round-3 verdict
The exact class is known in systems biology as **Boolean Process Hitting / Boolean automata networks
with single-condition transitions**, and in concurrency theory as **1-safe IO nets with 2-place agents**.
In both communities the multivalued / larger-agent versions are PSPACE-hard and the Boolean
single-condition corner is treated only by incomplete static analyses; **no exact complexity or
short-witness theorem was found**.  The problem appears to be open there too.  Transferable tools: the
local-causality objective graph (= our justification walks), and Chatain–Paulevé minimal configurations
(= our trace no-repeat; strengthened by our `ideal_opt`).

## C6. Result of the A1 "concrete next step" (ro/sec63, Sonnet agent, checked)
* Domain-3 sanity: exact BFS on `C^3_k` with reverse-order demands reproduces the exponential:
  `L = 6, 12, 22, 40, 74, 140, 270, 528` (k = 1..8; `m_{i−1} = 2m_i − 2`) — re-run and confirmed.
* Binary emulations (exact bitset BFS, n ≤ 25): one-hot with handshake helpers, one-hot with
  arming / gated set / gated reset, rings of 3 and 6 variables, and annealed per-level templates
  (m ≤ 5 variables per level, ≤ 16 actions, k ≤ 7): **all linear** (+1 or +2 per level; best sustained
  ratio ≈ 1.4 and falling toward 1).
* Failure mechanism, uniform across encodings: a rotor move needs "own = s" AND "prev = gate(s)" — two
  preconditions.  Dropping the own check lets positive demands on different variables be satisfied
  from a single visit (no exclusion between distinct variables); moving the gate to a helper bit makes
  it a stale memory that is never forced to clear (all actions are voluntary).  Only a **negative demand
  on a single binary variable** forces a rewrite, and it costs at most one write per demand — the
  2-cycle bound, so gains are additive.
* Candidate lemma (unproved): "forced rewrites come only from twin exclusion of a single variable".
  This is the token-game statement that cross-token interaction is exclusion only, and it is the
  lemma whose formal version would close the gear question.  Strong negative evidence, not a proof
  (m ≥ 6 gadgets not searched).

### Round-3 sources
* Paulevé, Magnin, Roux, *Static analysis of biological regulatory networks dynamics using abstract
  interpretation*, MSCS 22(4) 2012; Folschette, Paulevé, Magnin, Roux, *Sufficient conditions for
  reachability in automata networks with priorities*, TCS 608 (2015).
* Paulevé, *Goal-Oriented Reduction of Automata Networks*, CMSB 2016, https://arxiv.org/abs/1608.05548.
* Chatain, Paulevé, *Goal-Driven Unfolding of Petri Nets*, CONCUR 2017, LIPIcs 85:18,
  https://drops.dagstuhl.de/opus/volltexte/2017/7773/pdf/LIPIcs-CONCUR-2017-18.pdf.
* Chai, Magnin, Roux et al., *A heuristic for reachability problem in asynchronous binary automata
  networks*, https://arxiv.org/abs/1804.07543.
* Cheng, Esparza, Palsberg, *Complexity results for 1-safe nets*, TCS 147 (1995); Esparza,
  *Decidability and complexity of Petri net problems — an introduction*, LNCS 1491 (1998).
* Esparza, Raskin, Weil-Kennedy, https://arxiv.org/abs/1902.03025; Raskin, Weil-Kennedy,
  https://arxiv.org/abs/2001.09966.
