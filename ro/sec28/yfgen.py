"""Is conjecture YF a general fact?  For all consecutive literal-level changes k1 < k2 out of p
with k2 by Y != k1's token X: is k2 Y's first departure from p?  Split by case D (X leaves b inside
Delta by a repeat), by 'X stays on b' and by 'X leaves b by a first departure'.
Usage (from the project dir): python3 ro/sec28/yfgen.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(67)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]; Yt = tk[k2][0]
                if Yt != X:
                    D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                    dep = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X]
                    cls = 'X stays on b' if not dep else ('X leaves b: first dep' if dep[0] in nov else 'CASE D')
                    res[(cls, 'k2 first dep of Y' if k2 in nov else 'k2 REPEAT')] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res): print(' ', k, res[k])
