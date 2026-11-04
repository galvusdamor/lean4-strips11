"""Hard-core LapStar windows whose crossing token is old (HANDOFF.md section 30): print the window
Gamma = past(g) minus past(a-) with the witnesses and the crossing token's walk, for the tightest one.
Usage (from the project dir): python3 ro/sec28/oldcross_show.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); best = None; where = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 199)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1]); last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[g][0]
        if (X, x) in last:
            a = last[(X, x)]
            walk = [j for j in range(a, g) if tk[j][0] == X and steps[j][0] == 'move']
            if a not in nov and not any(j in nov for j in walk):
                c = next(j for j in range(a + 1, g) if x[0] in (steps[j][1][0], steps[j][2][0]))
                if steps[c][0] == 'split': continue
                Z = tk[c][0]; xh = steps[c][2]
                cp = next((j for j in range(c + 1, g) if steps[j][0] == 'move' and steps[j][1] == xh and tk[j][0] == Z), None)
                if cp is None or cp in nov: continue
                prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
                base = below[prev[-1]] if prev else 0
                G = [j for j in range(m) if (below[g] >> j) & 1 and not (base >> j) & 1]
                w = [j for j in G if j in nov]
                zw = [j for j in w if tk[j][0] == Z]
                where[('witness on Z' if zw else 'witness not on Z', 'on X exit-g chain' if any((below[max(jj for jj in range(g) if e[0] in (steps[jj][1][0], steps[jj][2][0]))] >> f) & 1 for f in w) else '-')] += 1
                if best is None or len(w) < best[0]: best = (len(w), P0, steps, tk, a, g, c, Z, prev[-1] if prev else None, G, nov)
        last[(X, x)] = g
print(dict(sorted(where.items())))
if best:
    w, P0, steps, tk, a, g, c, Z, am, G, nov = best
    X = tk[a][0]
    walk = lambda T: ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '') for j in range(len(steps)) if tk[j][0] == T and steps[j][0] == 'move')
    print('tightest: %d witnesses, a=%d g=%d crossing c=%d by Z=tok %d; X=tok %d' % (w, a, g, c, Z, X))
    print('  X walk:', walk(X)); print('  Z walk:', walk(Z))
    for j in sorted(set(G) | ({am} if am is not None else set())):
        kd, xx, y = steps[j]
        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(xx), lit(y), 'NOV' if j in nov else '', ' (a-)' if j == am else ' (a)' if j == a else ' (c)' if j == c else ' (g)' if j == g else ''))
