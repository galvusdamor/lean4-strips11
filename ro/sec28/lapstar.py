"""LapStar (HANDOFF.md section 29): for consecutive departures a < g of the same token identity from a
literal x (any exits), is there a novelty event in past(g) minus past(a-)?  (a- = last var(x) event
before a.)  Split by whether the exits differ (token-level change) or agree (a pure lap).
Usage (from the project dir): python3 ro/sec28/lapstar.py "<actions>" <far> [N] [--show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter(); ex = None; hist = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(131)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        T = tk[g][0]
        if (T, x) in last:
            a = last[(T, x)]
            prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
            base = below[prev[-1]] if prev else 0
            w = sum(1 for f in nov if (below[g] >> f) & 1 and not (base >> f) & 1)
            kind2 = 'exit change' if steps[a][2] != e else 'pure lap'
            res[(kind2, 'ok' if w else 'FAIL')] += 1
            hist[(kind2, min(w, 5))] += 1
            if kind2 == 'pure lap' and (ex is None or w < ex[0]): ex = (w, P0, steps, tk, a, g, prev[-1] if prev else None, base, below, set(nov))
        last[(T, x)] = g
print(dict(sorted(res.items())), 'witness histogram', dict(sorted(hist.items())))
if '--show' in sys.argv and ex:
    w, P0, steps, tk, a, g, am, base, below, nov = ex
    print('tightest pure lap (%d witnesses): a=%d g=%d a-=%s token %d' % (w, a, g, am, tk[a][0]))
    for j in range(len(steps)):
        if ((below[g] >> j) & 1 and not (base >> j) & 1) or j == am:
            kd, x, y = steps[j]
            print('   %2d %-5s tok %2d %4s -> %-4s %s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in nov else ''))
