"""Hard core of LapStar (HANDOFF.md section 29): consecutive departures a < g of one token from x where
a itself is a repeat departure (the token is on at least its second lap) and the token's walk from a
back to x consists only of repeat departures.  Witness counts in past(g) minus past(a-), split into:
own walk, crossing side (events touching var(x) between a and g, and their pasts), and the rest.
Usage (from the project dir): python3 ro/sec28/lapcore.py "<actions>" <far> [N] [--show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter(); tight = None
for pl in sample_shortest(n, acts, dist, u, N, random.Random(137)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        T = tk[g][0]
        if (T, x) in last:
            a = last[(T, x)]
            walk = [j for j in range(a, g) if tk[j][0] == T and steps[j][0] == 'move']
            if a not in nov and not any(j in nov for j in walk):
                prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
                base = below[prev[-1]] if prev else 0
                w = [f for f in nov if (below[g] >> f) & 1 and not (base >> f) & 1]
                res[('exit change' if steps[a][2] != e else 'pure lap', min(len(w), 5))] += 1
                if tight is None or len(w) < tight[0]:
                    tight = (len(w), P0, steps, tk, a, g, prev[-1] if prev else None, base, below, nov)
        last[(T, x)] = g
print(dict(sorted(res.items())))
if '--show' in sys.argv and tight:
    w, P0, steps, tk, a, g, am, base, below, nov = tight
    T = tk[a][0]
    print('tightest core lap (%d witnesses): a=%d g=%d a-=%s token %d walk: %s' % (w, a, g, am, T,
          ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '') for j in range(len(steps)) if tk[j][0] == T and steps[j][0] == 'move')))
    for j in range(len(steps)):
        if ((below[g] >> j) & 1 and not (base >> j) & 1) or j == am:
            kd, xx, y = steps[j]
            print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(xx), lit(y), 'NOV' if j in nov else '', ' (a-)' if j == am else ' (a)' if j == a else ' (g)' if j == g else ''))
