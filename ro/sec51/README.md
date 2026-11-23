# sec51: token identities (Theorem A regression) and laps on extremal shortest plans

    python3 ro/sec51/run.py 12     # ~12 s, 1 process -> out.json, run.out ; table.md is the table below
Code: tok.py (regression -> M/S per relevant step, forward token tracking, lap classification), run.py (plans via
sec50 lib/tasks: exhaustive if <= 20000 shortest plans else 2000 uniform samples via path counting, dedup'd).
Tasks: engine_cert n=6..12, P_6..12, Path6/7/8, Refute5 (same loaders as sec50; engTask omitted).

Definitions. Backward pass from the goal: P pending; relevant step (p,e), e in P: SPLIT if p in P\{e}, else MOVE;
P' = (P\{e}) u {p}. Forward: initial tokens = P0 (asserted subset of init implicitly; all checks passed by construction),
a move transfers the token p->e, a split keeps the token on p and creates a NEW token on e. Occupancy states:
token on literal during states [a,d] (state i = after i steps). Visits (tok,var) = entries into var, incl. initial
occupancy/creation. Lap = return to a var visited before (so laps(tok,var) = visits-1); window W = states between
leaving and re-entering. (a) token split at a step strictly inside the window; (b) another token on the twin literal
in W; (c) another token on the same literal in W; (d) none. Reported "non-a" = laps lacking (a).

## Table (min-max over examined shortest plans)
| task | n | L | #shortest | examined | k | splits | max walk (min-max over plans) | max visits/(tok,var) (min-max) | max non-a laps/token | max non-a laps/(tok,var) | type-d laps (all plans) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| engine_cert_n6 | 6 | 26 | 320 | exhaustive | 6 | 4-4 | 10-10 | 5-5 | 8-8 | 4-4 | 320 |
| engine_cert_n7 | 7 | 38 | 1.41e+05 | sample1989 | 7 | 5-5 | 14-14 | 7-7 | 12-12 | 6-6 | 3055 |
| engine_cert_n8 | 8 | 51 | 7.42e+08 | sample2000 | 8 | 6-6 | 18-18 | 9-9 | 16-16 | 8-8 | 3999 |
| engine_cert_n9 | 9 | 65 | 5.05e+13 | sample2000 | 9 | 7-7 | 22-22 | 11-11 | 20-20 | 10-10 | 5060 |
| engine_cert_n10 | 10 | 80 | 4.75e+19 | sample2000 | 10 | 8-8 | 26-26 | 13-13 | 24-24 | 12-12 | 5981 |
| engine_cert_n11 | 11 | 96 | 6.57e+26 | sample2000 | 11 | 9-9 | 30-30 | 15-15 | 28-28 | 14-14 | 6998 |
| engine_cert_n12 | 12 | 113 | 1.42e+35 | sample2000 | 12 | 10-10 | 34-34 | 17-17 | 32-32 | 16-16 | 7993 |
| P_6 | 6 | 30 | 136 | exhaustive | 6 | 5-5 | 8-8 | 2-2 | 1-1 | 1-1 | 188 |
| P_7 | 7 | 35 | 1.78e+06 | sample1998 | 7 | 6-6 | 9-9 | 2-2 | 1-1 | 1-1 | 3080 |
| P_8 | 8 | 49 | 5.39e+06 | sample2000 | 8 | 7-7 | 10-10 | 2-2 | 1-1 | 1-1 | 3341 |
| P_9 | 9 | 56 | 3.91e+13 | sample2000 | 9 | 8-8 | 11-11 | 2-2 | 1-1 | 1-1 | 3587 |
| P_10 | 10 | 72 | 4.56e+14 | sample2000 | 10 | 9-9 | 12-12 | 2-2 | 1-1 | 1-1 | 3987 |
| P_11 | 11 | 81 | 3.04e+24 | sample2000 | 11 | 10-10 | 13-13 | 2-2 | 1-1 | 1-1 | 4296 |
| P_12 | 12 | 99 | 2.19e+26 | sample2000 | 12 | 11-11 | 14-14 | 2-2 | 1-1 | 1-1 | 4506 |
| Path6 | 6 | 39 | 486 | exhaustive | 5 | 3-4 | 14-15 | 5-6 | 7-8 | 4-5 | 918 |
| Path7 | 7 | 49 | 2.98e+04 | sample1929 | 7 | 5-5 | 15-15 | 5-5 | 11-11 | 4-4 | 0 |
| Path8 | 8 | 52 | 9.09e+06 | sample2000 | 8 | 7-7 | 16-18 | 3-4 | 2-3 | 2-3 | 2000 |
| Refute5 | 5 | 12 | 4 | exhaustive | 3 | 1-1 | 6-6 | 3-3 | 4-4 | 2-2 | 4 |

Pooled lap-type counts and visit histograms per task are in out.json (laptypes, vis_hist, samelit, dcases).

## Findings
* NO constant c. Engine: min over plans of max visits = 2n-7 (5,7,9,...,17 for n=6..12; same for every plan),
  max walk = 4n-14 (10..34), non-a laps per token 4n-16, per (token,var) 2n-8, tokens k=n, splits n-2.
  So on the engine one token revisits one variable ~2n times, linear in n; the extra visits are NOT paid by the token's own
  splits (the max-visit token pair has all 2n-8 laps non-a, the token's own splits do not fall in those windows).
* P_n: every plan has max visits exactly 2 (c=2), max walk n+2, k=n, splits n-1, non-a laps per token 1.
  The single non-a lap per plan is type (d): a token travels around the whole cycle and re-enters var 0/1 on the TWIN literal
  (a flip of a goal var through the cycle); other laps are type (a) with (b)/(c).
* Path6: max visits 5-6, walk 14-15; Path7: visits 5, walk 15; Path8: visits 3-4, walk 16-18; Refute5: visits 3, walk 6. No
  clear scaling from three Path points (Path instances are different presentations, not a family).
* Type (d) laps (no split by the token, no other token on either literal of the var while away) are NOT absent: engine 2 per plan
  (e.g. n=6, token 0 leaves var 0 at step 2, returns on the twin literal (0,1)? as listed in dcases), P_n 1-2 per plan,
  Path6/8, Refute5 (e.g. plan [5,2,3,6,0,7,1,3,4,5,8,2]: token 0 (0,0)->(4,0)->(1,0)->(0,1)). Path7 has none. They are
  returns to the TWIN literal (var flipped by a round trip), so they are not "deletable" laps (the flip is needed); in
  engine/P_n they are flips realised by cycle traffic. Hence the (d)-deletion hypothesis is false as stated.
* Scaling summary: engine maxwalk 4n-14, maxvis 2n-7; P_n maxwalk n+2, maxvis 2.

## Caveats
Samples (2000 uniform, dedup'd) for all but n=6 engine, P_6, Path6, Refute5 (exhaustive). Engine plan set is highly
uniform (min=max), so "exists a plan with small visits" is witnessed only by exhaustive sets (n=6) / samples: other shortest
plans may exist unsampled but metrics were constant over 2000 samples. Only SHORTEST plans, token identity is the
greedy "move/split by regression" one (a split keeps identity on the old literal; the alternative assignment is not tried).
A flip within a var (p,e same var) counts as visit+lap; none observed to matter.
