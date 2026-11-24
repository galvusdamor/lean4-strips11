# sec66: combined charge map with the LAST-write pushed charge

Scripts: `charge.py` (copy of `sec65/charge.py` with the additions below; same instances, caps and seed),
`report.py` (prints `table.md`), `results.json`, `run.log`. Cells are `min..max` over analysed plans
(`(s)` = sampled).

Motivation (VCP9, the only branching-2 case of sec65): the two pushed readers `x = 3` and `x = 1` share
the p-phase of `p = 6` but their forcing chains end at DIFFERENT writes of `p` (`x = 3`: the chain is
`b -> 43` with `43` itself in R2; `x = 1`: `b -> 43 -> 46 -> 49`, `49` in R2).

Fact used (provable, see AGENDA §6): for a b-only triple `(x,b,c,d)` with `p = pv(b)`, the p-writes in
`Past` are exactly the p-writes in `(b, e*]` for `e* :=` the last p-write in `Past` (every p-write after
`b` depends on `b` by RW, consecutive p-writes are WW-dependent).  So sec65's "first p-write in Past" was
just the first p-write after `b`, and its key `(p, p_prev, e)` was the p-phase containing `b`.

New columns:
* `q3l`: max number of distinct `x` whose b-only triples have the same `(p, e*)`; `q3lsame`: max number
  of b-only triples of ONE `x` with the same `(p, e*)`.
* Combined map `img`: WW-forced triple -> `(y_prev, s, s')` (as sec65); otherwise b-only triple ->
  p's triple ENDING at `e*` (`(p_{-2}, p_{-1}, e*)`), if `e*` is at least p's third write.  Both images
  end strictly earlier than `d`, so the map is acyclic.
* `coll`: collisions of the combined map (sum over targets of preimages − 1); `maxpre`: max in-degree.
* `pterm`: b-only triples whose `e*` is p's first or second write (no image); `noprev`: WW-forced
  triples with `s` = y's first write (no image); `other`: triples that are neither WW-forced nor b-only
  (WR/RW start inside R1, no image yet).
* `nroots`, `longest`: roots and longest path (nodes) of the combined map.

## Table

| instance | n | analysed | nt | bonly | q3 | q3l | q3lsame | coll | maxpre | pterm | noprev | other | nroots | longest |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 28:ClassMax.actL | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 21:A7Ladder.actL | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 1 |
| 29:ClassMax.actL | 3 | 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 1 | 1 |
| 25:C1Refute.actL | 4 | 2 | 6 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 3 | 0 | 3 | 3 |
| 30:ClassMax.actL | 4 | 1 | 7 | 5 | 1 | 1 | 1 | 0 | 1 | 3 | 0 | 2 | 5 | 2 |
| 33:Closed14.actL | 4 | 2 | 6 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 3 | 0 | 3 | 3 |
| 42:M7Gate.actL | 4 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 1 |
| 48:RingMax.actL | 4 | 2 | 4 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 2 | 0 | 2 | 2 |
| 20:Refute5 | 5 | 4 | 4 | 2 | 1 | 1 | 1 | 0 | 0 | 2 | 1 | 1 | 4 | 1 |
| 22:A7Ladder.actL | 5 | 2 | 14 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 3 | 2 | 5 | 4 |
| 31:ClassMax.actL | 5 | 2 | 14 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 3 | 2 | 5 | 4 |
| 40:M5Cert.actL | 5 | 8 | 19 | 12 | 1 | 1 | 1 | 1 | 2 | 3 | 0 | 5 | 9 | 4..5 |
| 49:RingMax.actL | 5 | 143 | 9 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 4 | 0 | 4 | 3 |
| 0:engine_cert_n6 | 6 | 320 | 15 | 9 | 1 | 1 | 1 | 0 | 1 | 2..3 | 1 | 2 | 5..6 | 4..7 |
| 14:engTask_L1 | 6 | 44 | 7 | 4 | 1 | 1 | 1 | 0 | 1 | 2..3 | 1 | 1 | 4..5 | 2..3 |
| 17:Path6 | 6 | 486 | 27 | 17 | 1 | 1 | 1 | 1 | 2 | 4 | 0 | 8 | 13 | 4 |
| 23:A7Ladder.actL | 6 | 2000 (s) | 19 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 4 | 2 | 6 | 5 |
| 34:Copy6.actL | 6 | 2000 (s) | 11 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 2..3 | 0 | 2..3 | 4..8 |
| 46:N6Attains.actL | 6 | 2000 (s) | 19 | 12 | 1 | 1 | 1 | 1 | 2 | 3..4 | 1 | 3 | 8..9 | 5..7 |
| 50:RingMax.actL | 6 | 286 | 15 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 5 | 0 | 5 | 5 |
| 54:SingleSCC6.actL | 6 | 360 | 24 | 16 | 1 | 1 | 1 | 0 | 1 | 4 | 0 | 6 | 10 | 4 |
| 55:TwoGate.actL | 6 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 63:VCPMonoNeg.actL | 6 | 110 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 2 | 0 | 2 | 2 |
| 7:P_6 | 6 | 136 | 18 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 5 | 0 | 5 | 8 |
| 18:Path7 | 7 | 2000 (s) | 35 | 22 | 1 | 1 | 1 | 0 | 1 | 3 | 0 | 13 | 16 | 7 |
| 1:engine_cert_n7 | 7 | 2000 (s) | 25 | 14..16 | 1 | 1 | 1 | 0..1 | 1..2 | 3 | 1 | 3..5 | 8..9 | 6..11 |
| 24:A7Ladder.actL | 7 | 286 | 27 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 5 | 2 | 7 | 6 |
| 37:Grne2.actL | 7 | 2000 (s) | 17 | 10..11 | 1 | 1 | 1 | 0 | 1 | 3 | 1 | 2..3 | 6..7 | 4..7 |
| 41:M7Cert.actL | 7 | 2000 (s) | 35 | 22..23 | 1 | 1 | 1 | 0..1 | 1..2 | 3..4 | 0 | 12..13 | 16..17 | 7 |
| 43:M7Gate.actL | 7 | 84 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 1 | 2 | 2 |
| 51:RingMax.actL | 7 | 2000 (s) | 20 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 5 | 0 | 5 | 6 |
| 60:VCP78.actL | 7 | 2000 (s) | 17 | 3 | 1 | 1 | 1 | 0 | 1 | 3 | 2 | 0 | 5 | 6..10 |
| 8:P_7 | 7 | 2000 (s) | 21 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 6 | 0 | 6 | 8 |
| 15:engTask_L3 | 8 | 2000 (s) | 26 | 14..16 | 1 | 1 | 1 | 0..1 | 1..2 | 3 | 2 | 3..5 | 9..10 | 6..11 |
| 19:Path8 | 8 | 2000 (s) | 36 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 7 | 0 | 7 | 12 |
| 26:Cert8Two.actL | 8 | 5 | 12 | 12 | 1 | 1 | 1 | 0 | 1 | 5 | 0 | 0 | 5 | 3 |
| 27:Cert8b.actL | 8 | 2000 (s) | 43 | 30 | 1 | 1 | 1 | 0 | 1 | 4 | 0 | 13 | 17 | 8 |
| 2:engine_cert_n8 | 8 | 2000 (s) | 36 | 19..23 | 1 | 1 | 1 | 0..3 | 1..2 | 3 | 2 | 4..8 | 12..13 | 7..15 |
| 36:Excess8.actL | 8 | 2000 (s) | 40 | 29 | 1 | 1 | 1 | 0 | 1 | 4 | 0 | 11 | 15 | 8 |
| 44:M8Cert.actL | 8 | 2000 (s) | 36 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 7 | 0 | 7 | 12 |
| 47:Record52.actL | 8 | 2000 (s) | 36 | 20..24 | 1 | 1 | 1 | 0..3 | 1..2 | 4 | 1 | 4..8 | 12..13 | 7..15 |
| 52:RingMax.actL | 8 | 2000 (s) | 28 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 7 | 0 | 7 | 7 |
| 53:SCC8.actL | 8 | 2000 (s) | 36 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 7 | 0 | 7 | 12 |
| 57:TwoGoal8.actL | 8 | 5 | 10 | 10 | 1 | 1 | 1 | 0 | 1 | 5 | 0 | 0 | 5 | 3 |
| 58:TwoGoal8b.actL | 8 | 8 | 21 | 21 | 1 | 1 | 1 | 0 | 1 | 6 | 0 | 0 | 6 | 6 |
| 61:VCP78.actL | 8 | 2000 (s) | 24 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 4..5 | 0 | 4..5 | 6..12 |
| 65:sec25/adv/lc_8.txt#1 | 8 | 2000 (s) | 23 | 16..19 | 1 | 1 | 1 | 0 | 1 | 5..7 | 0 | 4..7 | 11..13 | 3 |
| 66:sec25/adv/ls_8.txt#1 | 8 | 2000 (s) | 6 | 3..4 | 1 | 1 | 1 | 0 | 0 | 3..4 | 1 | 1..2 | 6 | 1 |
| 9:P_8 | 8 | 2000 (s) | 33 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 7 | 0 | 7 | 12 |
| fam:twogoal_8 | 8 | 1 | 21 | 21 | 1 | 1 | 1 | 0 | 1 | 6 | 0 | 0 | 6 | 6 |
| 10:P_9 | 9 | 2000 (s) | 38 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 8 | 0 | 8 | 12 |
| 35:EngCert9.actL | 9 | 2000 (s) | 48 | 25..29 | 1 | 1 | 1 | 1..4 | 2 | 3 | 3 | 6..10 | 16..17 | 9..19 |
| 39:M3Rec9.actL | 9 | 2000 (s) | 36 | 10 | 1 | 1 | 1 | 0 | 1 | 2 | 2 | 17 | 21 | 6 |
| 3:engine_cert_n9 | 9 | 2000 (s) | 48 | 25..29 | 1 | 1 | 1 | 1..4 | 2 | 3 | 3 | 6..10 | 16..17 | 9..19 |
| 45:M9Cert.actL | 9 | 2000 (s) | 44 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 7 | 2 | 9 | 8 |
| 59:TwoGoal9.actL | 9 | 1 | 28 | 27 | 1 | 1 | 1 | 0 | 1 | 6 | 0 | 1 | 7 | 7 |
| 62:VCP9.actL | 9 | 2000 (s) | 33 | 17..22 | 1..2 | 1 | 1 | 0 | 1 | 5..6 | 0 | 7..11 | 13..16 | 4..8 |
| fam:twogoal_9 | 9 | 1 | 28 | 28 | 1 | 1 | 1 | 0 | 1 | 7 | 0 | 0 | 7 | 7 |
| 11:P_10 | 10 | 2000 (s) | 52 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 9 | 0 | 9 | 16 |
| 16:engTask_L5 | 10 | 2000 (s) | 51 | 25..29 | 1 | 1 | 1 | 1..4 | 2 | 3 | 4 | 6..10 | 17..18 | 9..19 |
| 32:CloCert10.actL | 10 | 2000 (s) | 11 | 4 | 1 | 1 | 1 | 0 | 1 | 4 | 4 | 0 | 8 | 3 |
| 38:M10Cert.actL | 10 | 2000 (s) | 57 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 9 | 0 | 9 | 16 |
| 4:engine_cert_n10 | 10 | 2000 (s) | 61 | 31..35 | 1 | 1 | 1 | 2..5 | 2 | 3 | 4 | 8..12 | 20..21 | 11..23 |
| 56:TwoGoal10.actL | 10 | 1 | 36 | 36 | 1 | 1 | 1 | 0 | 1 | 8 | 0 | 0 | 8 | 8 |
| 64:sec25/adv/lc_10.txt#1 | 10 | 2000 (s) | 14 | 4..6 | 1 | 1 | 1 | 1 | 2 | 2 | 3..4 | 1..4 | 8..10 | 3..4 |
| fam:twogoal_10 | 10 | 1 | 36 | 36 | 1 | 1 | 1 | 0 | 1 | 8 | 0 | 0 | 8 | 8 |
| 12:P_11 | 11 | 2000 (s) | 59 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 10 | 0 | 10 | 16 |
| 5:engine_cert_n11 | 11 | 2000 (s) | 75 | 37..41 | 1 | 1 | 1 | 3..6 | 2 | 3 | 5 | 10..14 | 24..25 | 13..27 |
| 67:sec28/lcpF_e_n11.txt#1 | 11 | 2000 (s) | 11 | 6..7 | 1 | 1 | 1 | 0 | 1 | 3 | 0 | 4..5 | 7..8 | 3..4 |
| fam:twogoal_11 | 11 | 1 | 45 | 45 | 1 | 1 | 1 | 0 | 1 | 9 | 0 | 0 | 9 | 9 |
| 13:P_12 | 12 | 2000 (s) | 75 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 11 | 0 | 11 | 20 |
| 68:sec28/lcpG_a_n12.txt#1 | 12 | 2000 (s) | 14 | 7..9 | 1 | 1 | 1 | 0 | 1 | 5 | 1..2 | 4..5 | 10..12 | 2..3 |
| 6:engine_cert_n12 | 12 | 2000 (s) | 90 | 43..47 | 1 | 1 | 1 | 4..7 | 2 | 3 | 6 | 12..16 | 28..29 | 15..31 |
| fam:twogoal_12 | 12 | 1 | 55 | 55 | 1 | 1 | 1 | 0 | 1 | 10 | 0 | 0 | 10 | 10 |
| fam:P_13 | 13 | 300 (s) | 84 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 12 | 0 | 12 | 20 |
| fam:engine_13 | 13 | 300 (s) | 106 | 49..53 | 1 | 1 | 1 | 5..8 | 2 | 3 | 7 | 14..18 | 32..33 | 17..33 |
| fam:P_14 | 14 | 300 (s) | 102 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 13 | 0 | 13 | 24 |
| fam:engine_14 | 14 | 300 (s) | 123 | 55..59 | 1 | 1 | 1 | 6..9 | 2 | 3 | 8 | 16..20 | 36..37 | 19..39 |

* max nt: 123
* max bonly: 59
* max q3: 2
* max q3l: 1
* max q3lsame: 1
* max coll: 9
* max maxpre: 2
* max pterm: 10
* max noprev: 13
* max other: 20
* max nroots: 37
* max longest: 39

## Conclusions (factual)

* The last-write pushed charge is INJECTIVE on every analysed plan of every instance (`q3l = q3lsame = 1`),
  including VCP9 (sec65's only branching-2 case).
* The combined map is NOT injective: collisions are always one WW preimage plus one pushed preimage of
  the same target, in-degree ≤ 2 everywhere; on the engine they grow linearly (max 1,3,4,5,6,7,8,9 for
  n = 7..14), and on P_n, Path8, two-goal they are 0.
* Two-goal family: every triple is b-only, the combined map has `n−2` roots, longest path `n−2`, and
  #triples `= (n−2)(n−1)/2`: the paths are 1, 2, …, n−2 long. The quadratic length of the family is
  exactly "O(n) charge paths of length O(n)".
* Engine: longest path 19..39 at n = 14 (about 1.4n..2.8n), roots ~2.6n, `other` 2n−8..2n−4 (min..max),
  `pterm` 3.

## Counterexample to injectivity in general (`gadget.py`)

The injectivity above is a property of the instance zoo, not a theorem.  Gadget with `k` readers
(variables `p`, constant `K = 1`, and per reader `x, r, y, w`; init `y = 1`, `K = 1`, rest 0; goals
`x = 1, w = 1, y = 1`):

    e  : K=1 -> p:=1          (p's only write)
    b  : p=0 -> x:=1          R1 : x=1 -> r:=1          c : K=1 -> x:=0
    g  : p=1 -> y:=0          h  : y=0 -> w:=1          R2 : x=0 -> y:=1        d : r=1 -> x:=1

`w` needs `y = 0`, which needs `p = 1` (irreversible); `y` must return to 1 via `R2` (needs `x = 0`);
`x` must end at 1, and `d` needs `r = 1`, which needs an earlier `x = 1`, available only through `b`
(needs `p = 0`, i.e. before `e`).  BFS: `L = 7k + 1` (k = 1, 2, 3: 8, 15, 22), every shortest plan
has the k triples `(b, c, d)`, all b-only, all with the same `(p, e*) = (p, e)`: one flip pushes k
readers.  Here `e` is p's first write, so these are terminals and the length stays linear; but the
pushed in-degree of a write of `p` is bounded only by the number of readers of `p` (the
Brafman–Domshlak sum, now in the "successor-pushed" direction).
