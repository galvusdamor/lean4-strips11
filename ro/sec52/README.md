# sec52: payment rule "earliest payer" on type-(b) laps

    python3 ro/sec52/run.py 12     # ~7 s -> out.json, run.out   (pay.py = analysis; reuses sec51/tok.py token tracking)
Same tasks/plan sets as sec51 (exhaustive if <= 20000 shortest plans: engine n=6, P_6, Path6, Refute5; else 2000 uniform
samples, dedup'd). Type (b) lap: another token w on the twin literal y of z's old literal during the window (same window
convention as sec51; B is tested independently of A/C). Charge = payer occupancy with smallest visit index (ties: earliest
arrival). Edge z<-w with multiplicity = #laps of z charged to w. Type (d) = no A, no B, no C.
out.json also holds up to 3 explicit lap examples per task with idx>2 (plan, token, var, old lit, return lit, j1, j2,
[(payer, visit idx)...]); fields `noidx2`.

## Table (pooled over examined plans)
| task | #laps(b) | laps w/o payer | collisions | charged idx histogram | max idx | plans with mutual pair | longest path (max) | max walk | max b-laps/tok | d laps (same/twin) | d/tok max |
|---|---|---|---|---|---|---|---|---|---|---|---|
| engine6 | 3120 | 320 | 0 | 1:2160 2:960 | 2 | 320/320 | 2 | 10 | 8 | 0/320 | 1 |
| engine7 | 30720 | 3055 | 0 | 1..4 | 4 | all | 2 | 14 | 12 | 0/3055 | 1 |
| engine8 | 42453 | 3999 | 0 | 1,2,3,4,6 | 6 | all | 3 | 18 | 16 | 0/3999 | 1 |
| engine9 | 53883 | 5060 | 0 | up to 8 | 8 | all | 3 | 22 | 20 | 0/5060 | 1 |
| engine10 | 65503 | 5981 | 0 | up to 10 | 10 | all | 3 | 26 | 24 | 0/5981 | 1 |
| engine11 | 76979 | 6998 | 0 | up to 12 | 12 | all | 3 | 30 | 28 | 0/6998 | 1 |
| engine12 | 88503 | 7993 | 0 | up to 14 | 14 | all | 3 | 34 | 32 | 0/7993 | 1 |
| P_6..P_12 | ~5k each (356 at n=6) | 292..9518 | 0 | all idx 1 | 1 | none | 2 | n+2 | 2 | 0/all (1 per plan-ish) | 1 |
| Path6 | 8532 | 1296 | 0 | 1:4482 2:2484 3:1404 4:162 | 4 | 486/486 | 4 | 15 | 8 | 0/918 | 2 |
| Path7 | 54012 | 0 | 0 | 1:23148 2:19290 3:11574 | 3 | all | 4 | 15 | 11 | none | 0 |
| Path8 | 20032 | 2000 | 0 | all idx 1 | 1 | none | 2 | 18 | 10 | 0/2000 | 1 |
| Refute5 | 16 | 4 | 0 | all idx 1 | 1 | none | 1 | 6 | 4 | 0/4 | 1 |
Fraction of charged laps with idx>2 on engine: 0 (n=6), .14 (7), .21, .25, .27, .29, .30 (n=12). Max idx = 2n-10 for n>=7.
Ratio max_z (#b-laps(z)) / (sum_{w!=z} #vars(w)): engine .54-.64, Path6 .53, Path7 .61, P_n <=.105, Path8 .30, Refute5 .67.
Payers of the heaviest token (walk length vs count) are listed in out.json `heaviest_payers`.

## Answers
(A) Injectivity: YES in all ~600k laps (0 collisions on every task). Index bound: NO. Visit index 1 only on P_n, Path8,
Refute5; engine needs idx up to 2n-10 (idx<=2 only at n=6), Path6 up to 4, Path7 up to 3. So "laps <= sum_w #vars(w)" is NOT
obtained via index <=2; but injectivity into all (w,v-visit) occupancies holds, and the b-laps of z are bounded by roughly
.6 * sum_w #vars(w) here. Also many laps are NOT type (b) at all (type (a)/(c) only; "laps w/o payer" column), so
type (b) alone does not cover all laps (P_n: more non-b than b laps).
(B) Heavy tokens (walk >= 2n): heavy->heavy payment edges are 0 on all tasks except engine n=12 (559 edges; walk 2n=24 =
max walk 34 range) and Path6 (2430 edges; 2n=12 vs walks 14-15). Mutual pairs (z<-w and w<-z) occur in EVERY plan of
engine and Path6/Path7 (not only heavy ones); none on P_n, Path8, Refute5. Payers of the heaviest token on the engine are of
all walk lengths 2..(~n*2) (see out.json), mostly light (walk<2n) but heavy ones appear at n=12. Payment graph is cyclic in
exactly the plans with mutual pairs; longest path (simple path if cyclic) <= 3 on engine, 4 on Path6/7, <=2 on P_n:
bounded, does not grow with n.
(C) Yes, engine n>=7 (frac .14-.30), Path6, Path7. Smallest explicit case (engine_cert_n7): plan
[7,4,5,8,1,9,2,5,6,10,12,7,4,3,8,0,1,2,5,6,15,11,7,4,5,13,8,9,1,2,3,6,7,10,4,3,8,1], token 1 leaves var 4 at step 23,
returns step 28 on same literal (4,1); only payer is token 2 at its visit 3 of var 4 (idx 3, none <=2).
Path7: token 1 var 1, plan in out.json, payers visit idx 3 only ([2,3],[2,4] -> min 3).
Type (d): ALWAYS twin returns (0 same-literal returns), at most 1 per token on engine/P_n/Path8/Refute5, 2 on Path6 (a
constant, but small sample of shapes); total per plan: engine 2, P_n ~2.

## Caveats
Sampled plans for most tasks; "mutual pair" counts a pair of tokens with edges both directions under the min-index charge
only (not any payer). Longest path for cyclic graphs is the longest simple path (brute force). "laps(b)" counts laps
with B true regardless of A. Heavy threshold 2n; heavy mutual-pay not separated from general mutual (only heavy->heavy edge
totals recorded). Charge ties: earliest arrival.
