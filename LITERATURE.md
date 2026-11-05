# Literature review: settings that could transfer to STRIPS-1-1

Question being asked of each area: is there a published setting into which STRIPS-1-1 **compiles**, or
whose structure is close enough that a proof transposes, and in which a **polynomial bound on solution
length** is already proved? Each entry states the translation, the theorem that would transfer, and the
precise obstruction. Written by members of swarm `smw3svo6y`, checked by the judge; entries carry the
member's own quotes and URLs in `.ultramath/smw3svo6y/<member>/`.

## L4. Asynchronous Boolean networks — NO TRANSFER (obstruction machine-checked)

*Translation is an identity*: a STRIPS-1-1 task **is** an asynchronous Boolean automata network whose
events are unary one-literal canalyzing controls (guard `x_{p.var} = p.val`, update
`x_{e.var} := e.val`); plans are legal schedules, `minLen` the shortest schedule, the interaction graph
is the variable projection of the literal digraph.

*Why no theorem transfers*: every length theorem in that line (Robert 1980 acyclic ⇒ `f^n`; Shih–Dong
local acyclicity; Goles–Olivos / Ruz energy ⇒ `O(|V|²)`) has the form "a polynomial-range Φ decreases
at **every** step, hence **every** run is short". `PolyExc` needs **some** run short. Universal-run
theorems cannot give existential-run bounds, and Robert's acyclicity hypothesis is already
`Witness.IsRank` (`2n²`) in the tree.

*Obstruction, machine-checked* (`Strips11/L4Energy.lean`): two actions writing opposite values of one
variable with compatible guards create a 2-cycle, so **no** `Φ : State → ℕ` decreasing at every step
exists, even on reachable states —
`path6_not_descends_reachable : ¬ ∃ Φ, DescendsReach Path6.T Φ`, with the 2-cycle on `0^6 ↔ 100000`.
The engine family that fixes the constant 6 has 14 such conflicts (12 on the hub) for n = 6..11. The
potential method is therefore not merely insufficient at the extremum: it is **impossible** there.

## L3. Reconfiguration-graph diameters — NO TRANSFER (obstruction quantified)

*Setup*: the fragment is a **guarded-flip reconfiguration graph**: the guard on a flip is a disjunction
over producers of a single literal and must hold only at the moment of the move, so the reachable set
carries no invariant and can be the whole cube (`Path8` reaches all 256 states). `PolyPlans` is a
**directed** diameter statement (`Witness.ReachBound`).

*Sources examined*: Cereceda–van den Heuvel–Johnson 2011 (3-colourings, Θ(n²), via cycle-weight
invariants); Feghali–Johnson–Paulusma (k ≥ Δ+2 ⇒ O(n²)); Bonamy et al. (chordal, ≤ 2n²);
Bonsma–Cereceda 2009 (Ω(2^N) for k ≥ 4); Bonamy–Bousquet (Cereceda's conjecture, open for d = 2);
Gopalan–Kolaitis–Maneva–Papadimitriou 2009 (tight ⇒ diameter ≤ 2n; non-tight ⇒ exponential).

*Two obstructions.*  (i) **Slack**: every O(n²) theorem needs a spare coordinate (k ≥ Δ+2, a non-tight
instance, an extra colour), and the machine-checked `polyPlans_iff_totalGoal` shows the hard case sits
at **zero slack** — total goals, no spare coordinate — so the hypothesis is exactly what fails.
(ii) **Invariants**: they need an invariant of a symmetric solution set (cycle weights, topological
obstructions); our fragment has none. The Bonsma–Cereceda exponential construction needs a genuinely
conjunctive guard and does not compile: our blocking predicate is conjunctive in *form* (width = number
of producers) but is not an invariant, so nothing is forced.

*Quantified*: the symmetrised reachable-set distance to the very states that are the directed
eccentricity is **3, 5, 5** for `Path6`, `Path7`, `Cert8b` (directed 39, 49, 59). The content of the
problem is **entirely directional**, which is why undirected diameter bounds cannot help at all.

## L1, L2, L5, L6, L7, L8 — pending

Petri nets, MAPF / token sliding, planning complexity, other small-solution results, transformation
semigroups (Cerný-type shortest words), free-choice nets. Entries will be added as they are judged.
