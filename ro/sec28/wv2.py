"""Step-aside-and-return case-D windows (HANDOFF.md section 28b): is there a witness in past(v2) minus
past(k1) (v2 = last var(e2) event before k2), and/or in past(r) minus past(k1) (r = X's return into p)?
Usage (from the project dir): python3 ro/sec28/wv2.py "<actions>" <far> [N] [bfs]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
ALL = "all" in sys.argv
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
plans = sample_shortest(n, acts, dist, u, N, random.Random(41))
pl = []; w = u
while w: w, k = par[w]; pl.append(k)
plans.append(pl[::-1])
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
                if tk[k2][0] == X:
                    dd = next(j for j in range(k1 + 1, k2) if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X)
                    if ALL or not tk[dd][1]:   # case D (or all with ALL)
                        v2 = max(j for j in range(k2) if e[0] in (steps[j][1][0], steps[j][2][0]))
                        r = max(j for j in range(k1 + 1, k2) if steps[j][2] == p)
                        c = next(j for j in range(k1 + 1, k2) if p[0] in (steps[j][1][0], steps[j][2][0]))
                        incr = any((below[v2] >> f) & 1 and not (below[c] >> f) & 1 for f in nov) or c in nov
                        res[('v2' if has(v2, k1) else '-', 'c-chain' if has(c, k1) else '-',
                             'c..v2 or c itself' if incr else '-')] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res): print(k, res[k])
