"""Conjecture BF (HANDOFF.md section 29): if a literal-level change k1 out of p is a repeat departure of
its token, then past(k1) minus past(k1-) contains a novelty event (k1- = last var(p) event before k1).
Variant BF0: the same for every repeat departure (change or not).
Usage (from the project dir): python3 ro/sec28/bf.py "<actions>" <far> [N] [--show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); res = Counter(); ex = None
for pl in sample_shortest(n, acts, dist, u, N, random.Random(127)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        chg = p in litlast and litlast[p] != e
        litlast[p] = e
        if i in nov: continue
        prev = [j for j in range(i) if p[0] in (steps[j][1][0], steps[j][2][0])]
        base = below[prev[-1]] if prev else 0
        w = [f for f in nov if (below[i] >> f) & 1 and not (base >> f) & 1]
        res[('change' if chg else 'no change', 'ok' if w else 'FAIL')] += 1
        if chg and not w and ex is None: ex = (P0, steps, tk, i, prev[-1] if prev else None, base, below, nov)
print(dict(sorted(res.items())))
if '--show' in sys.argv and ex:
    P0, steps, tk, k1, km, base, below, nov = ex
    print('BF failure at k1 = %d (k1- = %s), token %d' % (k1, km, tk[k1][0]))
    for j in range(len(steps)):
        if ((below[k1] >> j) & 1 and not (base >> j) & 1) or j == km:
            kd, x, y = steps[j]
            print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in nov else '', ' (k1-)' if j == km else ' (k1)' if j == k1 else ''))
