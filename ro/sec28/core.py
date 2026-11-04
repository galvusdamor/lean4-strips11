"""The hard core of ConjD* (HANDOFF.md section 29): consecutive changes k1 < k2 out of p where k1 is a
repeat departure of its token X (X old at p) and X leaves b = eff(k1) inside past(k2) by a repeat.
Counts these windows and the witnesses in past(k2) minus past(k1-); prints the tightest.
Usage (from the project dir): python3 ro/sec28/core.py "<actions>" <far> [N] [--show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); res = Counter(); tight = None
for pl in sample_shortest(n, acts, dist, u, N, random.Random(113)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
                if k1 not in nov:
                    D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                    dep = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X]
                    if dep and dep[0] not in nov:
                        prev = [j for j in range(k1) if p[0] in (steps[j][1][0], steps[j][2][0])]
                        base = below[prev[-1]] if prev else 0
                        w = [f for f in nov if (below[k2] >> f) & 1 and not (base >> f) & 1]
                        res[('Y=X' if tk[k2][0] == X else 'Y!=X', min(len(w), 6))] += 1
                        if tight is None or len(w) < tight[0]:
                            tight = (len(w), P0, steps, tk, k1, k2, prev[-1] if prev else None, base, below, nov)
            prevchg[p] = i
        litlast[p] = e
print(dict(sorted(res.items())))
if '--show' in sys.argv and tight:
    _, P0, steps, tk, k1, k2, km, base, below, nov = tight
    X = tk[k1][0]
    print('tightest core window (%d, %d], k1- = %s, X = tok %d walk:' % (k1, k2, km, X),
          ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '') for j in range(len(steps)) if tk[j][0] == X and steps[j][0] == 'move'))
    G = [j for j in range(len(steps)) if (below[k2] >> j) & 1 and not (base >> j) & 1]
    for j in sorted(set(G) | ({km} if km is not None else set())):
        kd, x, y = steps[j]
        tag = ' (k1-)' if j == km else ' (k1)' if j == k1 else ' (k2)' if j == k2 else (' [b-side]' if j < k1 and (below[k1] >> j) & 1 else '')
        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in nov else '', tag))
