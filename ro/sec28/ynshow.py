"""Print case-D windows with k2 made by Y != X (HANDOFF.md section 28b), with the full walks of X and
Y, to look for the exchange behind conjecture YN.
Usage (from the project dir): python3 ro/sec28/ynshow.py "<actions>" <far> [N] [show]"""
import sys, random
sys.path.insert(0, '.')
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 100
show = int(sys.argv[4]) if len(sys.argv) > 4 else 2
dist, par = bfs(n, acts); seen = set(); k = 0
for pl in sample_shortest(n, acts, dist, u, N, random.Random(59)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]; Yt = tk[k2][0]
                D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                ds = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X and j not in nov]
                if ds and Yt != X:
                    key = tuple(steps[j] for j in sorted(set(D) | {k1}))
                    if key in seen: continue
                    seen.add(key); k += 1
                    if k > show: break
                    walk = lambda T: ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '')
                                              for j in range(m) if tk[j][0] == T and steps[j][0] == 'move')
                    print('=== p=%s k1=%d k2=%d X=%d Y=%d   (* = novelty)' % (lit(p), k1, k2, X, Yt))
                    print('  X walk:', walk(X)); print('  Y walk:', walk(Yt))
                    print('  departures from p:', [(j, tk[j][0], lit(steps[j][2])) for j in range(k2 + 1) if steps[j][0] == 'move' and steps[j][1] == p])
                    for j in sorted(set(D) | {k1}):
                        kd, x, y = steps[j]
                        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in nov else '', ' (k1)' if j == k1 else ' (k2)' if j == k2 else ''))
            prevchg[p] = i
        litlast[p] = e
    if k > show: break
