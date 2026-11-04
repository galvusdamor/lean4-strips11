"""Case D with Y != X (HANDOFF.md section 28b): k1 = X: p -> b, X leaves b inside Delta by a repeat,
k2 made by another token Y that entered p at y.  Where are the witnesses?  v2 = last var(e2) event
before k2.
Usage (from the project dir): python3 ro/sec28/yne.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
plans = sample_shortest(n, acts, dist, u, N, random.Random(47))
for pl in plans:
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    def has(j, k1): return any((below[j] >> f) & 1 and not (below[k1] >> f) & 1 for f in nov)
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
                if tk[k2][0] != X:
                    D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                    ds = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X and not tk[j][1]]
                    if ds:
                        # the event that put Y's identity on p: an entry, or a split from p (renaming)
                        y = max(j for j in range(k1 + 1, k2) if steps[j][2] == p or (steps[j][0] == 'split' and steps[j][1] == p))
                        res[('y' if has(y, k1) else '-', 'Y entry novel' if y in nov else 'Y entry REPEAT')] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res): print(k, res[k])
