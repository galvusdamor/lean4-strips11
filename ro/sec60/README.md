# sec60: annealing over stacked translation-invariant STRIPS-1-1 templates
stack.c (round 1: convexity of L at last 3 K) and stack2.c (round 2: min convexity over all k>=4, monotone L, L(2)>=2).
Template = actions (pre lit, eff lit) with literal (level offset in {-1,0,1,2}, local var, value), NoSelf; per-level goal/init
templates with separate top/bottom overrides. verify.py = independent Python BFS of a template JSON (`python3 verify.py t.json Kmax`).
Results: round 1 maximisers were boundary artefacts (r=3 L=0,3,3,18,19; r=4 5,9,9,15,13; r=5 5,6,20,18; non-monotone for K>=5).
Round 2: r=3 best is linear L=4,7,10,13,16,19 (K=2..7, slope 3; Python-verified); r=4 best 8,8,9,11 (K=2..5); r=5 jump 3,3,18 at K=4 then 6 at K=5.
Nothing super-linear in K for fixed r.  (r=2 round 2 produced nothing admissible.)

## Coordinator summary (2026-11-23)
No fixed-gadget stacked template (r ≤ 6, K ≤ 7) gave super-linear L(K); best admissible r = 3
template is exactly linear (4,7,…,19).  Random template search cannot find a deliberate 2:1 gear
stack; the open design is the "two-exposure" split-teeth stack (HANDOFF §50 last entries).
