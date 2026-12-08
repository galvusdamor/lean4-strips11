# sec65: charging maps on M2 triples

Scripts: `charge.py` (4 worker processes, reuses `sec64/chains.py` instance list, `sec50/lib.py` enumeration; same caps: all plans if <=2000 (`full`), else 2000 sampled; 300 for n=13/14 families; seed 1), `report.py` (this README), `results.json`, `run.log`. Cells are `min..max` over analysed plans (single number if equal).

Definitions per triple (x,b,c,d) (as in sec64): R1-forced-WW = exists s in R1, s' in R2 consecutive writes of one variable y. b-only = Past cap R1 empty. (R1-forced-WW implies s in Past, so b-only is a subset of not-R1-forced-WW.)
Q2 map: pick (s,s') with smallest s' (then smallest s); image = y-triple (y_prev, s, s') if s is not y's first write, else no image (`noprev`). Path length counted in triples (nodes); roots = triples with no preimage; the image has strictly smaller d, so the map is acyclic and every maximal path starts at a root.
Q3: b-only triple, p = precondition var of b, e = first write of p in Past; key = (p, p_prev = last write of p before b, e); branching = max number of distinct x whose b-only triples share a key.

## Table (per instance)

| instance | n | #plans | analysed | triples | #b-only | #not-WW | noprev (WW triples with no image) | collisions (Q2a) | #roots | longest path (nodes) | Q3 branching | Q3 no e |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 28:ClassMax.actL | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 21:A7Ladder.actL | 3 | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 1 | 1 | 0 | 0 |
| 29:ClassMax.actL | 3 | 1 | 1 | 1 | 1 | 1 | 0 | 0 | 1 | 1 | 1 | 0 |
| 25:C1Refute.actL | 4 | 2 | 2 | 6 | 0 | 0 | 3 | 0 | 3 | 3 | 0 | 0 |
| 30:ClassMax.actL | 4 | 1 | 1 | 7 | 5 | 7 | 0 | 0 | 7 | 1 | 1 | 0 |
| 33:Closed14.actL | 4 | 2 | 2 | 6 | 0 | 0 | 3 | 0 | 3 | 3 | 0 | 0 |
| 42:M7Gate.actL | 4 | 2 | 2 | 1 | 0 | 0 | 1 | 0 | 1 | 1 | 0 | 0 |
| 48:RingMax.actL | 4 | 2 | 2 | 4 | 0 | 0 | 2 | 0 | 2 | 2 | 0 | 0 |
| 20:Refute5 | 5 | 4 | 4 | 4 | 2 | 3 | 1 | 0 | 4 | 1 | 1 | 0 |
| 22:A7Ladder.actL | 5 | 2 | 2 | 14 | 0 | 2 | 3 | 0 | 5 | 4 | 0 | 0 |
| 31:ClassMax.actL | 5 | 2 | 2 | 14 | 0 | 2 | 3 | 0 | 5 | 4 | 0 | 0 |
| 40:M5Cert.actL | 5 | 8 | 8 | 19 | 12 | 17 | 0 | 0 | 17 | 2 | 1 | 0 |
| 49:RingMax.actL | 5 | 143 | 143 | 9 | 0 | 0 | 4 | 0 | 4 | 3 | 0 | 0 |
| 0:engine_cert_n6 | 6 | 320 | 320 | 15 | 9 | 11 | 1 | 0 | 12 | 2 | 1 | 0 |
| 14:engTask_L1 | 6 | 44 | 44 | 7 | 4 | 5 | 1 | 0 | 6 | 2 | 1 | 0 |
| 17:Path6 | 6 | 486 | 486 | 27 | 17 | 25 | 0 | 0 | 25 | 2 | 1 | 0 |
| 23:A7Ladder.actL | 6 | 3.34e+03 | 2000 (sampled) | 19 | 0 | 2 | 4 | 0 | 6 | 5 | 0 | 0 |
| 34:Copy6.actL | 6 | 2.96e+03 | 2000 (sampled) | 11 | 0 | 0 | 2..3 | 0 | 2..3 | 4..8 | 0 | 0 |
| 46:N6Attains.actL | 6 | 2.88e+03 | 2000 (sampled) | 19 | 12 | 15 | 1 | 0 | 16 | 2 | 1 | 0 |
| 50:RingMax.actL | 6 | 286 | 286 | 15 | 0 | 0 | 5 | 0 | 5 | 5 | 0 | 0 |
| 54:SingleSCC6.actL | 6 | 360 | 360 | 24 | 16 | 22 | 0 | 0 | 22 | 2 | 1 | 0 |
| 55:TwoGate.actL | 6 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 63:VCPMonoNeg.actL | 6 | 110 | 110 | 3 | 0 | 0 | 2 | 0 | 2 | 2 | 0 | 0 |
| 7:P_6 | 6 | 136 | 136 | 18 | 0 | 0 | 5 | 0 | 5 | 8 | 0 | 0 |
| 18:Path7 | 7 | 2.98e+04 | 2000 (sampled) | 35 | 22 | 35 | 0 | 0 | 35 | 1 | 1 | 0 |
| 1:engine_cert_n7 | 7 | 1.41e+05 | 2000 (sampled) | 25 | 14..16 | 19 | 1 | 0 | 20 | 2 | 1 | 0 |
| 24:A7Ladder.actL | 7 | 286 | 286 | 27 | 0 | 2 | 5 | 0 | 7 | 6 | 0 | 0 |
| 37:Grne2.actL | 7 | 3.52e+04 | 2000 (sampled) | 17 | 10..11 | 13 | 1 | 0 | 14 | 2 | 1 | 0 |
| 41:M7Cert.actL | 7 | 6.91e+05 | 2000 (sampled) | 35 | 22..23 | 34..35 | 0 | 0 | 34..35 | 1..2 | 1 | 0 |
| 43:M7Gate.actL | 7 | 84 | 84 | 3 | 0 | 1 | 1 | 0 | 2 | 2 | 0 | 0 |
| 51:RingMax.actL | 7 | 1.73e+06 | 2000 (sampled) | 20 | 0 | 0 | 5 | 0 | 5 | 6 | 0 | 0 |
| 60:VCP78.actL | 7 | 7.52e+05 | 2000 (sampled) | 17 | 3 | 3 | 2 | 0 | 5 | 6..10 | 1 | 0 |
| 8:P_7 | 7 | 1.78e+06 | 2000 (sampled) | 21 | 0 | 0 | 6 | 0 | 6 | 8 | 0 | 0 |
| 15:engTask_L3 | 8 | 1.05e+08 | 2000 (sampled) | 26 | 14..16 | 19 | 2 | 0 | 21 | 2 | 1 | 0 |
| 19:Path8 | 8 | 9.09e+06 | 2000 (sampled) | 36 | 0 | 0 | 7 | 0 | 7 | 12 | 0 | 0 |
| 26:Cert8Two.actL | 8 | 5 | 5 | 12 | 12 | 12 | 0 | 0 | 12 | 1 | 1 | 0 |
| 27:Cert8b.actL | 8 | 2.44e+06 | 2000 (sampled) | 43 | 30 | 43 | 0 | 0 | 43 | 1 | 1 | 0 |
| 2:engine_cert_n8 | 8 | 7.42e+08 | 2000 (sampled) | 36 | 19..23 | 27 | 2 | 0 | 29 | 2 | 1 | 0 |
| 36:Excess8.actL | 8 | 1.11e+05 | 2000 (sampled) | 40 | 29 | 40 | 0 | 0 | 40 | 1 | 1 | 0 |
| 44:M8Cert.actL | 8 | 9.09e+06 | 2000 (sampled) | 36 | 0 | 0 | 7 | 0 | 7 | 12 | 0 | 0 |
| 47:Record52.actL | 8 | 2.23e+09 | 2000 (sampled) | 36 | 20..24 | 28 | 1 | 0 | 29 | 2 | 1 | 0 |
| 52:RingMax.actL | 8 | 2.32e+07 | 2000 (sampled) | 28 | 0 | 0 | 7 | 0 | 7 | 7 | 0 | 0 |
| 53:SCC8.actL | 8 | 9.09e+06 | 2000 (sampled) | 36 | 0 | 0 | 7 | 0 | 7 | 12 | 0 | 0 |
| 57:TwoGoal8.actL | 8 | 5 | 5 | 10 | 10 | 10 | 0 | 0 | 10 | 1 | 1 | 0 |
| 58:TwoGoal8b.actL | 8 | 8 | 8 | 21 | 21 | 21 | 0 | 0 | 21 | 1 | 1 | 0 |
| 61:VCP78.actL | 8 | 1.28e+09 | 2000 (sampled) | 24 | 0 | 0 | 4..5 | 0 | 4..5 | 6..12 | 0 | 0 |
| 65:sec25/adv/lc_8.txt#1 | 8 | 8.62e+07 | 2000 (sampled) | 23 | 16..19 | 23 | 0 | 0 | 23 | 1 | 1 | 0 |
| 66:sec25/adv/ls_8.txt#1 | 8 | 2.24e+05 | 2000 (sampled) | 6 | 3..4 | 5 | 1 | 0 | 6 | 1 | 1 | 0 |
| 9:P_8 | 8 | 5.39e+06 | 2000 (sampled) | 33 | 0 | 0 | 7 | 0 | 7 | 12 | 0 | 0 |
| fam:twogoal_8 | 8 | 1 | 1 | 21 | 21 | 21 | 0 | 0 | 21 | 1 | 1 | 0 |
| 10:P_9 | 9 | 3.91e+13 | 2000 (sampled) | 38 | 0 | 0 | 8 | 0 | 8 | 12 | 0 | 0 |
| 35:EngCert9.actL | 9 | 5.05e+13 | 2000 (sampled) | 48 | 25..29 | 35 | 3 | 0 | 38 | 2 | 1 | 0 |
| 39:M3Rec9.actL | 9 | 2.7e+09 | 2000 (sampled) | 36 | 10 | 27 | 2 | 0 | 29 | 2 | 1 | 0 |
| 3:engine_cert_n9 | 9 | 5.05e+13 | 2000 (sampled) | 48 | 25..29 | 35 | 3 | 0 | 38 | 2 | 1 | 0 |
| 45:M9Cert.actL | 9 | 2.32e+07 | 2000 (sampled) | 44 | 0 | 2 | 7 | 0 | 9 | 8 | 0 | 0 |
| 59:TwoGoal9.actL | 9 | 1 | 1 | 28 | 27 | 28 | 0 | 0 | 28 | 1 | 1 | 0 |
| 62:VCP9.actL | 9 | 2.24e+08 | 2000 (sampled) | 33 | 17..22 | 27..30 | 0 | 0 | 27..30 | 3 | 1..2 | 0 |
| fam:twogoal_9 | 9 | 1 | 1 | 28 | 28 | 28 | 0 | 0 | 28 | 1 | 1 | 0 |
| 11:P_10 | 10 | 4.56e+14 | 2000 (sampled) | 52 | 0 | 0 | 9 | 0 | 9 | 16 | 0 | 0 |
| 16:engTask_L5 | 10 | 6.81e+18 | 2000 (sampled) | 51 | 25..29 | 35 | 4 | 0 | 39 | 3 | 1 | 0 |
| 32:CloCert10.actL | 10 | 5.28e+08 | 2000 (sampled) | 11 | 4 | 4 | 4 | 0 | 8 | 3 | 1 | 0 |
| 38:M10Cert.actL | 10 | 1.08e+15 | 2000 (sampled) | 57 | 0 | 0 | 9 | 0 | 9 | 16 | 0 | 0 |
| 4:engine_cert_n10 | 10 | 4.75e+19 | 2000 (sampled) | 61 | 31..35 | 43 | 4 | 0 | 47 | 3 | 1 | 0 |
| 56:TwoGoal10.actL | 10 | 1 | 1 | 36 | 36 | 36 | 0 | 0 | 36 | 1 | 1 | 0 |
| 64:sec25/adv/lc_10.txt#1 | 10 | 1.84e+13 | 2000 (sampled) | 14 | 4..6 | 7..8 | 3..4 | 0 | 11..12 | 2..3 | 1 | 0 |
| fam:twogoal_10 | 10 | 1 | 1 | 36 | 36 | 36 | 0 | 0 | 36 | 1 | 1 | 0 |
| 12:P_11 | 11 | 3.04e+24 | 2000 (sampled) | 59 | 0 | 0 | 10 | 0 | 10 | 16 | 0 | 0 |
| 5:engine_cert_n11 | 11 | 6.57e+26 | 2000 (sampled) | 75 | 37..41 | 51 | 5 | 0 | 56 | 4 | 1 | 0 |
| 67:sec28/lcpF_e_n11.txt#1 | 11 | 2.9e+08 | 2000 (sampled) | 11 | 6..7 | 11 | 0 | 0 | 11 | 1 | 1 | 0 |
| fam:twogoal_11 | 11 | 1 | 1 | 45 | 45 | 45 | 0 | 0 | 45 | 1 | 1 | 0 |
| 13:P_12 | 12 | 2.19e+26 | 2000 (sampled) | 75 | 0 | 0 | 11 | 0 | 11 | 20 | 0 | 0 |
| 68:sec28/lcpG_a_n12.txt#1 | 12 | 1.07e+10 | 2000 (sampled) | 14 | 7..9 | 11..13 | 1..2 | 0 | 13..14 | 1..2 | 1 | 0 |
| 6:engine_cert_n12 | 12 | 1.42e+35 | 2000 (sampled) | 90 | 43..47 | 59 | 6 | 0 | 65 | 5 | 1 | 0 |
| fam:twogoal_12 | 12 | 1 | 1 | 55 | 55 | 55 | 0 | 0 | 55 | 1 | 1 | 0 |
| fam:P_13 | 13 | 2.03e+39 | 300 (sampled) | 84 | 0 | 0 | 12 | 0 | 12 | 20 | 0 | 0 |
| fam:engine_13 | 13 | 5.08e+44 | 300 (sampled) | 106 | 49..53 | 67 | 7 | 0 | 74 | 6 | 1 | 0 |
| fam:P_14 | 14 | 1.29e+42 | 300 (sampled) | 102 | 0 | 0 | 13 | 0 | 13 | 24 | 0 | 0 |
| fam:engine_14 | 14 | 3.16e+55 | 300 (sampled) | 123 | 55..59 | 75 | 8 | 0 | 83 | 7 | 1 | 0 |

## Aggregates
* Instances: 78; full: 33.
* Max over all plans of #collisions (injectivity failures): 0; max preimage count: 1.
* Instances with a plan with zero b-only triples: 33 of 78; instances with a plan with zero not-WW triples: 27.
* Among 76 instances having triples: zero-b-only plan exists in 31; zero-not-WW plan exists in 25.
* Q3: max branching over all: 2; Q3 'no e in Past' (max over plans/instances): 0.

## Scaling of longest charge path (min..max over plans)
* engine (fam n=13,14): n=13: 6, n=14: 7
* engine_cert: n=6: 2, n=7: 2, n=8: 2, n=9: 2, n=10: 3, n=11: 4, n=12: 5
* P_n fam n=13,14: n=13: 20, n=14: 24
* P_n (sec55): n=6: 8, n=7: 8, n=8: 12, n=9: 12, n=10: 16, n=11: 16, n=12: 20
* two-goal: n=8: 1, n=9: 1, n=10: 1, n=11: 1, n=12: 1

(The aggregate line "zero-b-only plan exists in 33 of 78" counts the 2 instances with no triples; among the 76 with triples it is 31, so 45 instances have b-only triples in EVERY analysed plan.)

## Conclusions (factual)

Caveat: sampled rows (45 of 78) give min/max over the 2000 (300) sampled plans only; full rows (33) are exact.

Q1.
* A shortest plan with ZERO b-only triples exists in 31 of the 76 instances having triples, and there #b-only = 0 in EVERY analysed plan (no instance has plans differing on whether b-only triples occur). A zero-not-WW plan exists in 25 instances (a subset of those, as it must be since b-only is a subset of not-WW); the other 6 have zero b-only but some not-WW (WW-less, WR-start) triples. So b-only triples can be avoided on P_n, A7Ladder-type, ring and similar instances, but NOT in general.
* 45 instances have b-only triples in every analysed plan, including full-enumeration ones (e.g. engine_cert_n6, #b-only = 9 in all 320 plans; Path6 17, SingleSCC6 16, ClassMax L=7 n=3, TwoGoal8/8b/10, Cert8Two, M5Cert, Refute5). The count is ~half of all triples for the engine (engine_14: 55..59 of 123 triples, 75 not-WW) and ALL triples for the two-goal family (every triple b-only, e.g. 55 of 55 at n=12). Hence "choose a plan with no b-only / no non-WW triples" is false as a general statement (counterexamples among full instances).
* Even in sampled engine families the min over plans is far from 0 and grows linearly in n (b-only min: 9,14,19,25,31,37,43,49,55 for n=6..14).

Q2.
* (a) Injectivity: 0 collisions in every analysed plan of every instance (max preimage count 1). The map triple -> image triple is injective in all data.
* (b) The map is acyclic (d strictly decreases). Number of maximal paths = number of roots (injective, so paths are disjoint; roots = every triple with no preimage); table column "#roots". Longest path (nodes):
  - P_n: 8,8,12,12,16,16,20,20,24 for n=6..14 (min=max over plans): linear (~2n-4 for even n), with only n-1 roots. All triples are R1-forced-WW and in P_n the paths cover all triples; the long paths are intrinsic to the family, not to plan choice.
  - engine_cert: 2,2,2,2,3,4,5 for n=6..12; engine fam 6,7 for n=13,14 (min=max over plans): grows about n-7 but stays short; most triples are roots because most are not WW-forced.
  - two-goal family: 1 for all n (all triples are not R1-forced-WW, no image at all).
* Best vs worst plan: min and max of longest path coincide on the P_n, engine and two-goal families (table shows single numbers), so plan choice does not reduce path length there.
* Triples that are WW-forced but have no image (s is the first write of y) are counted in `noprev` (P_n: n-1, engine small).

Q3.
* Branching (max number of distinct x whose b-only triples share the pushed pair (p, p_prev, e)) is at most 2 over all instances and plans (2 only for VCP9.actL), and exactly 1 for engine and two-goal families (and 0 where no b-only triples). A first Past write of p = pv[b] always exists (never "no e"), as predicted by the RW-edge structure.
* So the pushed map is nearly injective: at most 2-to-1 in the data.

Caveat on Q2/Q3: the maps were not composed (WW-image and pushed-image chains were analysed separately), as requested; nothing here yet bounds how WW paths and pushed pairs interact.
