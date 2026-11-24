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
