# sec64: structure of the M2 forcing chains

Scripts: `chains.py` (analysis, 4 worker processes), `report.py` (this README), `results.json` (per-instance raw numbers), `run.log`.

## Setup

* Instances: all 69 rows of `ro/sec55/part1.json` plus P_13, P_14, engine_13, engine_14 (cap 300 plans) and two-goal family n=8..12 (`sec57/tgfam.py`); 78 instances in total. Init = 0^n.
* Shortest plans: geodesic-DAG enumeration (`sec50/lib.py`). If the number of shortest plans is <= cap (2000), ALL plans are analysed (`full`=yes); otherwise 2000 plans are sampled uniformly at random (distinct) and the instance is flagged `sampled`. So rank min/max below are exact only for `full` rows; for sampled rows they are over the sample.
* Per triple (x,b,c,d): window [b,d) minus c; Dep' exactly as in ForcedAlt.lean; Past = backward closure of R2 (BFS layers; layer index = distance to R2). Chain = shortest Dep'-path from a start in R1 u {b} to R2; chain length counts steps (>=2 since R2 is not in R1 u {b}).
* Total triples analysed: 3046493; **M2 failures: 0** (lemma never violated).

## Item 1: M2 sanity check

0 failures over 3046493 triples in 78 instances (33 full, 45 sampled). No bug indication.

## Item 2: where do minimal forcing chains start?

Per triple: which start types admit a chain at all (Past meets b / R1):

| class | count | share |
|---|---|---|
| (a) only b in Past | 1002180 | 32.9% |
| (b) only R1 in Past | 1037719 | 34.1% |
| both b and R1 in Past | 1006594 | 33.0% |

When both are available, which start gives the strictly shortest chain:

| shortest start | count |
|---|---|
| b | 153509 |
| R1 element | 750430 |
| tie | 102655 |

First edge out of the start on some shortest chain from that start (a type is counted once per triple if available; a triple can have several; priority-free):

| start | edge type | #triples with such a shortest chain |
|---|---|---|
| b | RW | 2008774 |
| b | WW | 0 |
| b | WR | 0 |
| R1 | WW | 1819407 |
| R1 | WR | 262273 |
| R1 | RW | 0 |

Notation: WW = next step writes the same variable as s; WR = next step reads the variable s writes (and it is not x); RW = next step writes the variable s reads.
Structural facts (confirmed by counts): from b the only possible edge is RW (b writes x, Dep' removes the x-writer->x-reader reason, and WW on x is impossible inside the window): the next step writes b's precondition variable p ("pushed from above"). From s in R1 (s reads x) RW is impossible (only writes of x are c, d, outside the window), so the edge is WW or WR; WW is available in 1819407 of the 2044313 R1-chains' triples, WR in 262273.

Conclusion: chains starting at b and chains starting in R1 are both common (about 1/3 of triples each are forced to one type, 1/3 admit both); among triples with both, the R1 start is the shorter one 5 times as often as the b start. No RW-type start from R1 ever occurs; WW is by far the dominant first edge from R1.

## Item 4a: chain length distribution (chosen shortest chain, steps)

| length | all | start in R1 | start b |
|---|---|---|---|
| 2 | 2406682 | 1671381 | 735301 |
| 3 | 382600 | 136642 | 245958 |
| 4 | 105290 | 42378 | 62912 |
| 5 | 104947 | 37409 | 67538 |
| 6 | 44948 | 2994 | 41954 |
| 7 | 2026 | 0 | 2026 |

(Chosen start: R1 on ties.) Maximum chain length over all data is 7; length 2 (a single edge into R2) is 79% of all triples.

## Item 3: rank test (per instance)

rank(e) = min(index among writes of its variable from the start, from the end), 1-based. For each triple the min rank is taken over four sets: A = Past u {b}; B = (Past minus R2) u {b}; A' = Past; B' = Past minus R2 (99 / shown as inf if the set is empty). Per plan: max over triples; per instance: `min` over plans = exists-plan version, `max` over plans = for-all version. Columns give A | B | A' | B'.

| instance | n | L | #plans | analysed | exists (min over plans of max over triples) A/B/A'/B' | forall (max) A/B/A'/B' | nest depth | max branching |
|---|---|---|---|---|---|---|---|---|
| 28:ClassMax.actL | 2 | 3 | 1 | 1 | 0/0/0/0 | 0/0/0/0 | 1 | 0 |
| 21:A7Ladder.actL | 3 | 6 | 1 | 1 | 1/1/1/1 | 1/1/1/1 | 1 | 0 |
| 29:ClassMax.actL | 3 | 7 | 1 | 1 | 1/1/1/1 | 1/1/1/1 | 1 | 0 |
| 25:C1Refute.actL | 4 | 14 | 2 | 2 | 2/2/2/2 | 2/2/2/2 | 1 | 0 |
| 30:ClassMax.actL | 4 | 15 | 1 | 1 | 2/2/2/2 | 2/2/2/2 | 2 | 2 |
| 33:Closed14.actL | 4 | 14 | 2 | 2 | 2/2/2/2 | 2/2/2/2 | 1 | 0 |
| 42:M7Gate.actL | 4 | 6 | 2 | 2 | 1/1/1/1 | 1/1/1/1 | 1 | 0 |
| 48:RingMax.actL | 4 | 12 | 2 | 2 | 1/1/2/2 | 1/1/2/2 | 1 | 0 |
| 20:Refute5 | 5 | 12 | 4 | 4 | 2/3/2/3 | 2/3/2/3 | 2 | 2 |
| 22:A7Ladder.actL | 5 | 24 | 2 | 2 | 3/3/3/3 | 3/3/3/3 | 2 | 3 |
| 31:ClassMax.actL | 5 | 24 | 2 | 2 | 3/3/3/3 | 3/3/3/3 | 2 | 3 |
| 40:M5Cert.actL | 5 | 29 | 8 | 8 | 3/4/3/4 | 3/4/3/4 | 3 | 7 |
| 49:RingMax.actL | 5 | 19 | 143 | 143 | 2/2/2/2 | 2/2/2/2 | 2 | 2 |
| 0:engine_cert_n6 | 6 | 26 | 320 | 320 | 3/5/3/5 | 3/5/3/5 | 2 | 2 |
| 14:engTask_L1 | 6 | 16 | 44 | 44 | 2/3/2/3 | 2/3/2/3 | 2 | 2 |
| 17:Path6 | 6 | 39 | 486 | 486 | 3/5/3/5 | 3/5/3/5 | 4 | 14 |
| 23:A7Ladder.actL | 6 | 31 | 3341 | 2000 (sampled) | 3/3/3/3 | 3/3/3/3 | 3 | 5 |
| 34:Copy6.actL | 6 | 22 | 2960 | 2000 (sampled) | 2/2/2/2 | 2/2/2/2 | 3 | 5 |
| 46:N6Attains.actL | 6 | 31 | 2880 | 2000 (sampled) | 3/6/3/6 | 3/6/3/6 | 4 | 6 |
| 50:RingMax.actL | 6 | 27 | 286 | 286 | 2/2/2/2 | 3/3/3/3 | 2 | 3 |
| 54:SingleSCC6.actL | 6 | 36 | 360 | 360 | 3/3/3/3 | 3/4/3/4 | 4 | 14 |
| 55:TwoGate.actL | 6 | 7 | 1 | 1 | 0/0/0/0 | 0/0/0/0 | 1 | 0 |
| 63:VCPMonoNeg.actL | 6 | 13 | 110 | 110 | 1/1/1/1 | 1/1/1/1 | 1 | 0 |
| 7:P_6 | 6 | 30 | 136 | 136 | 2/2/2/2 | 3/3/3/3 | 3 | 3 |
| 18:Path7 | 7 | 49 | 29760 | 2000 (sampled) | 4/5/4/5 | 4/5/4/5 | 4 | 17 |
| 1:engine_cert_n7 | 7 | 38 | 140800 | 2000 (sampled) | 4/7/4/7 | 4/7/4/7 | 3 | 11 |
| 24:A7Ladder.actL | 7 | 41 | 286 | 286 | 3/3/3/3 | 4/4/4/4 | 3 | 5 |
| 37:Grne2.actL | 7 | 30 | 35200 | 2000 (sampled) | 3/5/3/5 | 3/5/3/5 | 3 | 11 |
| 41:M7Cert.actL | 7 | 49 | 691200 | 2000 (sampled) | 4/5/4/5 | 4/5/4/5 | 4 | 17 |
| 43:M7Gate.actL | 7 | 12 | 84 | 84 | 1/1/1/1 | 1/1/1/1 | 1 | 0 |
| 51:RingMax.actL | 7 | 34 | 1733264 | 2000 (sampled) | 2/2/2/2 | 3/3/3/3 | 3 | 6 |
| 60:VCP78.actL | 7 | 30 | 752220 | 2000 (sampled) | 2/2/2/2 | 2/2/2/2 | 4 | 9 |
| 8:P_7 | 7 | 35 | 1783600 | 2000 (sampled) | 2/2/2/2 | 3/3/3/3 | 4 | 6 |
| 15:engTask_L3 | 8 | 41 | 105283200 | 2000 (sampled) | 4/7/4/7 | 4/7/4/7 | 3 | 11 |
| 19:Path8 | 8 | 52 | 9092160 | 2000 (sampled) | 3/3/3/3 | 4/4/4/4 | 4 | 7 |
| 26:Cert8Two.actL | 8 | 27 | 5 | 5 | 2/3/2/3 | 2/3/2/3 | 1 | 0 |
| 27:Cert8b.actL | 8 | 59 | 2442000 | 2000 (sampled) | 5/5/5/5 | 5/5/5/5 | 4 | 23 |
| 2:engine_cert_n8 | 8 | 51 | 742272000 | 2000 (sampled) | 5/9/5/9 | 5/9/5/9 | 3 | 11 |
| 36:Excess8.actL | 8 | 56 | 111000 | 2000 (sampled) | 5/5/5/5 | 5/5/5/5 | 4 | 23 |
| 44:M8Cert.actL | 8 | 52 | 9092160 | 2000 (sampled) | 3/3/3/3 | 4/4/4/4 | 4 | 7 |
| 47:Record52.actL | 8 | 52 | 2.2e+09 | 2000 (sampled) | 5/9/5/9 | 5/9/5/9 | 4 | 12 |
| 52:RingMax.actL | 8 | 44 | 23178480 | 2000 (sampled) | 2/2/2/2 | 4/4/4/4 | 3 | 7 |
| 53:SCC8.actL | 8 | 52 | 9092160 | 2000 (sampled) | 3/3/3/3 | 4/4/4/4 | 4 | 7 |
| 57:TwoGoal8.actL | 8 | 25 | 5 | 5 | 2/3/2/3 | 2/3/2/3 | 1 | 0 |
| 58:TwoGoal8b.actL | 8 | 36 | 8 | 8 | 3/4/3/4 | 3/4/3/4 | 1 | 0 |
| 61:VCP78.actL | 8 | 39 | 1.3e+09 | 2000 (sampled) | 2/2/2/2 | 3/3/3/3 | 4 | 13 |
| 65:sec25/adv/lc_8.txt#1 | 8 | 39 | 86203392 | 2000 (sampled) | 1/2/1/2 | 2/3/2/3 | 4 | 13 |
| 66:sec25/adv/ls_8.txt#1 | 8 | 21 | 224224 | 2000 (sampled) | 1/1/1/1 | 1/1/1/1 | 1 | 0 |
| 9:P_8 | 8 | 49 | 5386640 | 2000 (sampled) | 2/2/2/2 | 4/4/4/4 | 3 | 7 |
| fam:twogoal_8 | 8 | 36 | 1 | 1 | 3/4/3/4 | 3/4/3/4 | 1 | 0 |
| 10:P_9 | 9 | 56 | 3.9e+13 | 2000 (sampled) | 2/2/2/2 | 4/4/4/4 | 4 | 12 |
| 35:EngCert9.actL | 9 | 65 | 5.1e+13 | 2000 (sampled) | 6/11/6/11 | 6/11/6/11 | 4 | 14 |
| 39:M3Rec9.actL | 9 | 54 | 2.7e+09 | 2000 (sampled) | 4/4/4/4 | 4/4/4/4 | 4 | 8 |
| 3:engine_cert_n9 | 9 | 65 | 5.1e+13 | 2000 (sampled) | 6/11/6/11 | 6/11/6/11 | 4 | 14 |
| 45:M9Cert.actL | 9 | 62 | 23178480 | 2000 (sampled) | 3/3/3/3 | 5/5/5/5 | 4 | 7 |
| 59:TwoGoal9.actL | 9 | 45 | 1 | 1 | 4/5/4/5 | 4/5/4/5 | 1 | 0 |
| 62:VCP9.actL | 9 | 51 | 223638456 | 2000 (sampled) | 4/4/4/4 | 4/4/4/4 | 5 | 22 |
| fam:twogoal_9 | 9 | 45 | 1 | 1 | 4/5/4/5 | 4/5/4/5 | 1 | 0 |
| 11:P_10 | 10 | 72 | 4.6e+14 | 2000 (sampled) | 3/3/3/3 | 5/5/5/5 | 5 | 11 |
| 16:engTask_L5 | 10 | 70 | 6.8e+18 | 2000 (sampled) | 6/11/6/11 | 6/11/6/11 | 4 | 17 |
| 32:CloCert10.actL | 10 | 29 | 527546092 | 2000 (sampled) | 1/3/1/3 | 2/3/2/3 | 4 | 7 |
| 38:M10Cert.actL | 10 | 77 | 1.1e+15 | 2000 (sampled) | 3/4/3/4 | 4/4/4/4 | 5 | 11 |
| 4:engine_cert_n10 | 10 | 80 | 4.7e+19 | 2000 (sampled) | 7/13/7/13 | 7/13/7/13 | 4 | 17 |
| 56:TwoGoal10.actL | 10 | 55 | 1 | 1 | 5/5/5/5 | 5/5/5/5 | 1 | 0 |
| 64:sec25/adv/lc_10.txt#1 | 10 | 33 | 1.8e+13 | 2000 (sampled) | 1/1/1/1 | 3/4/3/4 | 4 | 6 |
| fam:twogoal_10 | 10 | 55 | 1 | 1 | 5/5/5/5 | 5/5/5/5 | 1 | 0 |
| 12:P_11 | 11 | 81 | 3.0e+24 | 2000 (sampled) | 3/3/3/3 | 5/5/5/5 | 6 | 16 |
| 5:engine_cert_n11 | 11 | 96 | 6.6e+26 | 2000 (sampled) | 8/15/8/15 | 8/15/8/15 | 5 | 20 |
| 67:sec28/lcpF_e_n11.txt#1 | 11 | 32 | 290113765 | 2000 (sampled) | 1/2/1/2 | 2/2/2/2 | 3 | 6 |
| fam:twogoal_11 | 11 | 66 | 1 | 1 | 5/6/5/6 | 5/6/5/6 | 1 | 0 |
| 13:P_12 | 12 | 99 | 2.2e+26 | 2000 (sampled) | 4/4/4/4 | 6/6/6/6 | 5 | 18 |
| 68:sec28/lcpG_a_n12.txt#1 | 12 | 31 | 1.1e+10 | 2000 (sampled) | 2/4/2/4 | 2/4/2/4 | 3 | 5 |
| 6:engine_cert_n12 | 12 | 113 | 1.4e+35 | 2000 (sampled) | 9/17/9/17 | 9/17/9/17 | 5 | 23 |
| fam:twogoal_12 | 12 | 78 | 1 | 1 | 5/6/5/6 | 5/6/5/6 | 1 | 0 |
| fam:P_13 | 13 | 110 | 2.0e+39 | 300 (sampled) | 4/4/4/4 | 6/6/6/6 | 6 | 20 |
| fam:engine_13 | 13 | 131 | 5.1e+44 | 300 (sampled) | 10/19/10/19 | 10/19/10/19 | 6 | 26 |
| fam:P_14 | 14 | 130 | 1.3e+42 | 300 (sampled) | 5/5/5/5 | 7/7/7/7 | 6 | 23 |
| fam:engine_14 | 14 | 150 | 3.2e+55 | 300 (sampled) | 11/21/11/21 | 11/21/11/21 | 6 | 28 |

Worst case over all instances (78): exists-version A/B/A'/B' = 11/21/11/21; forall-version = 11/21/11/21.

Worst case over full-enumeration instances only (33): exists-version A/B/A'/B' = 5/6/5/6; forall-version = 5/6/5/6.

Note rows with value 0: instances with no triple at all (every variable written <= 2 times).

## Item 4b: window nesting ("window forest")

For a triple window W=[b,d] of x with its chosen chain, children = triple windows [b',d'] of OTHER variables with b<b', d'<d containing a chain step (b'<=e<=d'); depth is computed recursively (leaf = 1). `nest depth` = max over plans and triples; `max branching` = max number of children.
Triples with at least one child window: 1412953 of 3046493 (46.4%).

Max nest depth over all instances: 6; max branching: 28.


## Conclusions / surprises

1. M2 holds on every one of the 3046493 triples (0 failures).
2. **The rank<=3 hypothesis for the forcing chain is FALSE as stated.** Over the fully enumerated instances the worst min-rank (variant A = Past u {b}) is 5 (6 for B, excluding R2). On the sampled families it grows with n: engine_cert n9..n12 give 6,7,8,9 and engine_13/14 give 10, 11 (about n-3; for the engine the exists value equals the for-all value in the sample, so choosing another shortest plan did not help). P_n: exists-value 2,3,3,4,4,5 for n=9..14, for-all value 4,5,5,6,6,7 (slow growth). Variant B (excluding R2) is worse (21 at engine_14).
3. Typical bad triple (engine_cert_n10, x=4): window writes 4 0 5 1 4 2 4; the chain is b -> R2-step of length 2 (RW edge: the R2 step writes 2 = b's precondition variable). Both ends are mid-rank writes (rank 7 and 13-ish); the low-rank writes in the window (0,5,1) are NOT in Past. Consistent with sec59 `fut.py`: low-rank witnesses are concurrent steps, not causal predecessors of R2.
4. Chains are short: length 2 in 78% of triples, max 7. From b the first edge is always RW (precondition-pushing); from R1 it is mostly WW, less often WR, never RW.
5. Nesting: max depth 6, max branching 28 (engine_14); about 46% of triples have at least one nested child window containing a chain event. Depth saturates at 6 for the larger P_n/engine instances in this sample, branching grows with n.
6. Implication: charging the chain to a rank<=3 write cannot work using Past alone; the bound must either charge the chain endpoints differently (e.g. amortise reuse of the same (b -> R2-step) pair across windows) or use concurrent low-rank steps (scheduling freedom) as in sec59.

Caveats: sampled rows (cap 2000 of astronomically many plans; 300 for the n=13/14 families) give lower bounds for the for-all column and upper bounds for the exists column. For nesting statistics a single chain per triple is chosen deterministically (lowest index); edge-type counts consider all shortest chains from the start.
