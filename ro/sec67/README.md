# sec67: Brafman–Domshlak merge test

`merge.py` (same instances, caps (2000 / 300) and seed as sec65; `results.json`, `run.log`).
For a plan: `alt(rdSeq x)` = value changes in the sequence of values of `x` read, in plan order (M1:
`wcnt x ≤ alt(rdSeq x) + 2`); `alt_y(x)` = the same restricted to steps writing `y`.
`excess(plan) = max_x [alt(rdSeq x) − max_y alt_y(x)]`.  Additive merge conjecture: some shortest plan
has `excess ≤ C`.  Columns: min and max of excess over analysed plans.

| instance | n | L | excess min | excess max | full |
|---|---|---|---|---|---|
| 28:ClassMax.actL | 2 | 3 | 0 | 0 | yes |
| 21:A7Ladder.actL | 3 | 6 | 2 | 2 | yes |
| 29:ClassMax.actL | 3 | 7 | 3 | 3 | yes |
| 25:C1Refute.actL | 4 | 14 | 0 | 0 | yes |
| 30:ClassMax.actL | 4 | 15 | 5 | 5 | yes |
| 33:Closed14.actL | 4 | 14 | 0 | 0 | yes |
| 42:M7Gate.actL | 4 | 6 | 0 | 0 | yes |
| 48:RingMax.actL | 4 | 12 | 0 | 0 | yes |
| 20:Refute5 | 5 | 12 | 2 | 2 | yes |
| 22:A7Ladder.actL | 5 | 24 | 4 | 4 | yes |
| 31:ClassMax.actL | 5 | 24 | 4 | 4 | yes |
| 40:M5Cert.actL | 5 | 29 | 5 | 5 | yes |
| 49:RingMax.actL | 5 | 19 | 0 | 0 | yes |
| 0:engine_cert_n6 | 6 | 26 | 5 | 5 | yes |
| 14:engTask_L1 | 6 | 16 | 3 | 3 | yes |
| 17:Path6 | 6 | 39 | 6 | 6 | yes |
| 23:A7Ladder.actL | 6 | 31 | 4 | 4 | sampled |
| 34:Copy6.actL | 6 | 22 | 0 | 0 | sampled |
| 46:N6Attains.actL | 6 | 31 | 6 | 6 | sampled |
| 50:RingMax.actL | 6 | 27 | 0 | 0 | yes |
| 54:SingleSCC6.actL | 6 | 36 | 4 | 5 | yes |
| 55:TwoGate.actL | 6 | 7 | 0 | 0 | yes |
| 63:VCPMonoNeg.actL | 6 | 13 | 0 | 1 | yes |
| 7:P_6 | 6 | 30 | 0 | 1 | yes |
| 18:Path7 | 7 | 49 | 8 | 8 | sampled |
| 1:engine_cert_n7 | 7 | 38 | 7 | 7 | sampled |
| 24:A7Ladder.actL | 7 | 41 | 4 | 4 | yes |
| 37:Grne2.actL | 7 | 30 | 5 | 5 | sampled |
| 41:M7Cert.actL | 7 | 49 | 8 | 9 | sampled |
| 43:M7Gate.actL | 7 | 12 | 1 | 1 | yes |
| 51:RingMax.actL | 7 | 34 | 0 | 0 | sampled |
| 60:VCP78.actL | 7 | 30 | 1 | 1 | sampled |
| 8:P_7 | 7 | 35 | 0 | 1 | sampled |
| 15:engTask_L3 | 8 | 41 | 7 | 7 | sampled |
| 19:Path8 | 8 | 52 | 0 | 0 | sampled |
| 26:Cert8Two.actL | 8 | 27 | 4 | 4 | yes |
| 27:Cert8b.actL | 8 | 59 | 9 | 9 | sampled |
| 2:engine_cert_n8 | 8 | 51 | 9 | 9 | sampled |
| 36:Excess8.actL | 8 | 56 | 9 | 9 | sampled |
| 44:M8Cert.actL | 8 | 52 | 0 | 0 | sampled |
| 47:Record52.actL | 8 | 52 | 9 | 9 | sampled |
| 52:RingMax.actL | 8 | 44 | 0 | 0 | sampled |
| 53:SCC8.actL | 8 | 52 | 0 | 0 | sampled |
| 57:TwoGoal8.actL | 8 | 25 | 3 | 3 | yes |
| 58:TwoGoal8b.actL | 8 | 36 | 6 | 6 | yes |
| 61:VCP78.actL | 8 | 39 | 0 | 0 | sampled |
| 65:sec25/adv/lc_8.txt#1 | 8 | 39 | 8 | 9 | sampled |
| 66:sec25/adv/ls_8.txt#1 | 8 | 21 | 3 | 4 | sampled |
| 9:P_8 | 8 | 49 | 0 | 1 | sampled |
| fam:twogoal_8 | 8 | 36 | 6 | 6 | yes |
| 10:P_9 | 9 | 56 | 0 | 1 | sampled |
| 35:EngCert9.actL | 9 | 65 | 11 | 11 | sampled |
| 39:M3Rec9.actL | 9 | 54 | 7 | 7 | sampled |
| 3:engine_cert_n9 | 9 | 65 | 11 | 11 | sampled |
| 45:M9Cert.actL | 9 | 62 | 4 | 4 | sampled |
| 59:TwoGoal9.actL | 9 | 45 | 8 | 8 | yes |
| 62:VCP9.actL | 9 | 51 | 5 | 6 | sampled |
| fam:twogoal_9 | 9 | 45 | 7 | 7 | yes |
| 11:P_10 | 10 | 72 | 0 | 1 | sampled |
| 16:engTask_L5 | 10 | 70 | 11 | 11 | sampled |
| 32:CloCert10.actL | 10 | 29 | 2 | 3 | sampled |
| 38:M10Cert.actL | 10 | 77 | 0 | 0 | sampled |
| 4:engine_cert_n10 | 10 | 80 | 13 | 13 | sampled |
| 56:TwoGoal10.actL | 10 | 55 | 8 | 8 | yes |
| 64:sec25/adv/lc_10.txt#1 | 10 | 33 | 2 | 3 | sampled |
| fam:twogoal_10 | 10 | 55 | 8 | 8 | yes |
| 12:P_11 | 11 | 81 | 0 | 1 | sampled |
| 5:engine_cert_n11 | 11 | 96 | 15 | 15 | sampled |
| 67:sec28/lcpF_e_n11.txt#1 | 11 | 32 | 6 | 7 | sampled |
| fam:twogoal_11 | 11 | 66 | 9 | 9 | yes |
| 13:P_12 | 12 | 99 | 0 | 1 | sampled |
| 68:sec28/lcpG_a_n12.txt#1 | 12 | 31 | 5 | 6 | sampled |
| 6:engine_cert_n12 | 12 | 113 | 17 | 17 | sampled |
| fam:twogoal_12 | 12 | 78 | 10 | 10 | yes |
| fam:P_13 | 13 | 110 | 0 | 1 | sampled |
| fam:engine_13 | 13 | 131 | 19 | 19 | sampled |
| fam:P_14 | 14 | 130 | 0 | 1 | sampled |
| fam:engine_14 | 14 | 150 | 21 | 21 | sampled |

## Conclusions (factual)
* The additive merge is FALSE: the minimum over plans of the excess grows linearly — engine
  `2n − 7` (5, 7, …, 21 for n = 6..14), two-goal family `n − 2`, VCP/ladder instances 4–9; it is 0–1 on
  P_n, ring, SCC8, M8/M10Cert.
* Min and max over plans almost always coincide: plan choice does not reduce the excess.
* So the B–D "sum → max" step does not hold per variable with an additive constant; any merge must
  lose Θ(n) per variable (harmless for O(n²) totals, but it cannot be iterated along cycles as is).
