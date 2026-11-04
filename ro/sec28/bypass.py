"""Bypass lemma check (HANDOFF.md section 28b).  Consecutive literal-level changes k1 < k2 out of p by
the same token X.  c = first event on var(p) after k1, v2 = last event on var(e2) before k2 (e2 = exit
of k2).  Lemma: in a shortest run, v2 exists and is causally >= c.  Also reports whether c is made by
another token (the Return lemma says it must be).
Usage (from the project dir): python3 ro/sec28/bypass.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(37)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]
                if tk[k2][0] == X:
                    c = next(j for j in range(k1 + 1, k2) if p[0] in (steps[j][1][0], steps[j][2][0]))
                    v2 = [j for j in range(k2) if e[0] in (steps[j][1][0], steps[j][2][0])]
                    v2 = v2[-1] if v2 else None
                    res[('c by other' if tk[c][0] != X else 'c BY X',
                         'no v2' if v2 is None else ('v2 >= c' if (below[v2] >> c) & 1 else 'v2 NOT >= c'))] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res, key=str): print(k, res[k])
