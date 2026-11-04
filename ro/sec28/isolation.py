"""Isolation lemma I1 (clone lemma with d = 1, refreshing identities; HANDOFF.md section 28d).
At every time t, for every token X: let m = moves of X since its identity was born, plus 1 if X was
born as the new copy of a split.  If m >= 2, no other token may sit on a literal z with an action
z -> pos(X).  Checks this on sampled shortest plans.
Usage (from the project dir): python3 ro/sec28/isolation.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, lit
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
arcs = {}
for pv, pb, ev, eb in acts: arcs.setdefault((ev, eb), set()).add((pv, pb))
dist, par = bfs(n, acts); res = Counter(); ex = None
for pl in sample_shortest(n, acts, dist, u, N, random.Random(73)):
    P0, steps = regress(n, acts, pl, u)
    at = {l: i for i, l in enumerate(P0)}; nt = len(P0); mv = {i: 0 for i in range(nt)}
    def check(t):
        global ex
        for x, X in at.items():
            if mv[X] >= 2:
                bad = [z for z in arcs.get(x, ()) if z in at and at[z] != X]
                res['violation' if bad else 'ok'] += 1
                if bad and ex is None: ex = (t, lit(x), [lit(z) for z in bad], mv[X])
    check(0)
    for t, (kind, p, e) in enumerate(steps):
        if kind == 'split':
            at[e] = nt; mv[nt] = 1; nt += 1          # new copy: counts 1
            at[p] = nt; mv[nt] = 0; nt += 1          # stay copy renamed: counts 0
        else:
            X = at.pop(p); at[e] = X; mv[X] += 1
        check(t + 1)
print(dict(res), 'first violation:', ex)
