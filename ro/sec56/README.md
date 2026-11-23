# sec56: max minLen vs goal size c (c=2,3,4), annealing lower bounds

Files: an.c (C annealer; BFS over 2^n, actions (pre lit, eff lit), init 0^n, c-literal goal; moves: action
replace/mutate/add/delete, goal literal change; score = minLen + 0.002*#visited), jobs.sh/joblist.txt/q2.txt
(job lists), fam.py (my TwoGoal rebuild: WRONG, gives n+2 not n(n+1)/2 -- unused), seed3.py (lean seed + best
extra goal literal), verify.py (independent python BFS check via ro/sec50/lib.py), walks.py (token walks via
ro/sec51/tok.py), out/*.txt (instances: `a pv pb ev eb`, `g var val`), best.json (best per (n,c)),
walks_n9_c3.txt.
Self actions (pre var = eff var, e.g. seed toggles) ARE allowed, as in TwoGoal8b/9/10 (they use them);
NoSelf was not imposed.  Lean seeds extracted from TwoGoal8b/9/10.lean -> lean{8,9,10}.txt (reproduce 36/45/55).

Best minLen found (lower bounds; n(n+1)/2 and n^3/6 for reference):
| n | n(n+1)/2 | n^3/6 | c=2 | c=3 | c=4 |
|---|---|---|---|---|---|
| 6 | 21 | 36 | 21 | 34 | 36 |
| 7 | 28 | 57 | 28 | 42 | 36 |
| 8 | 36 | 85 | 36 | 54 | 47 |
| 9 | 45 | 121 | 45 | 64 | 54 |
| 10 | 55 | 167 | 55 (lean) | 59 (seeded, short run) | - |
Runs: random starts 3 seeds each (8-15M iters, M=4n actions), seeded runs for c=3 (lean instance + best extra
literal gave only +1: 37/46/56, then annealed -> 54/64/59), extra random c=3 seeds at n=8 (43,38,44) and n=9 (49).
Results vary hugely by seed, so c=3 and c=4 numbers are weak lower bounds (c=4 especially under-searched).
Known unrestricted maxima (HANDOFF): 39 at n=6, 44 at n=7, 51 at n=8: the c=3 values 34/42/54 are already
at or above these at n=7,8 (54 > 51 at n=8 -- note: this would be a new overall record if HANDOFF's 51 is current; check).
Independently verified by python BFS: n=6 (34), 7 (42), 8 (54), 9 (64), 10 (59).

Findings:
* c=3 clearly EXCEEDS the c=2 triangular value at every n tried: 34/42/54/64 vs 21/28/36/45 (ratio ~1.5).
  So the c=2 value n(n+1)/2 is NOT a universal ceiling; the "universal quadratic law n^2/2+O(n)" is not supported
  by these data (c=3 at n=9: 64 = 0.79 n^2).  Still well below n^3/6 (121 at n=9); the growth 34,42,54,64 (diffs
  8,12,10) fits ~n^2 with a larger constant as well as anything; data cannot separate n^2 from n^3/6 scaling.
* Seeding c=3 from TwoGoal + one literal gives only +1 (37/46/56) -> the winning c=3 instances are not
  TwoGoal-extensions; annealing found different structures.
* c=4 found less than c=3 (search budget, not a true property).
* Hand-designed nested sweep: NOT done (time spent on the annealer; the annealer's c=3 results dominate it).
* Token walks of best c=3 instance at n=9 (L=64; goal x5=1,x8=1,x1=0; 31 actions): see walks_n9_c3.txt: 3 tokens
  with 18, 29, 15 moves, 2 splits; token 1 makes ~4 passes over the chain x1,x7,x6,x4 (+x8,x3), i.e. repeated
  sweeps by a 1-token interleaved with a 0-token (x4,x6,x7,x1 chain) -- the nested-repeat structure the question asks for.
  Length 64 > 45 (c=2 max found at n=9).

## Coordinator note (2026-11-23)
The "new record" remark is wrong: known shortest-plan lengths exceed these c=3 values — n=7: >= 50
(literature), n=8: Cert8b 59 and the certified engine 51 / Excess8 56, n=9: engine 65 (ro/sec55/part1.out).
So c = 3 (about 0.8 n^2 here) sits inside the known quadratic envelope; no sign of cubic growth, but the
search is too noisy to exclude it.
