"""Where are the witnesses of case-D windows? (HANDOFF.md section 28b)
For case-D windows (k1's token X leaves b = eff(k1) inside Delta by a repeat departure d):
  Y=X?  : is k2 made by X itself (X returns to p)?
  W1    : novelty in past(d) minus past(k1)
  W2    : novelty in past(c) minus past(k1), c = first entry into var(p) after k1
  W3    : novelty in past(y) minus past(k1), y = entry of k2's token into p
Usage (from the project dir): python3 ro/sec28/caseDloc.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(19)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    def has(j, k1): return any((below[j] >> f) & 1 and not (below[k1] >> f) & 1 for f in nov)
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
                D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                ds = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X and not tk[j][1]]
                if ds:
                    d = ds[0]
                    c = next(j for j in range(k1 + 1, k2 + 1) if steps[j][2][0] == p[0])
                    y = max(j for j in range(k1 + 1, k2) if steps[j][2] == p)
                    res[('Y=X' if tk[k2][0] == X else 'Y!=X', 'W1' if has(d, k1) else '-',
                         'W2' if has(c, k1) else '-', 'W3' if has(y, k1) else '-')] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res): print(k, res[k])
