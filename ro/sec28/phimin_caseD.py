"""Do case-D windows occur in Phi-minimal shortest plans?  (HANDOFF.md section 28f)
Samples N shortest plans, keeps those of minimum Phi = sum_t |P_t|, and counts consecutive-change
windows by type: Delta touches var(b) (ConjD windows), case D (k1's token leaves b in Delta by a
repeat), with/without witness.
Usage (from the project dir): python3 ro/sec28/phimin_caseD.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts)
runs = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(97)):
    P0, steps = regress(n, acts, pl, u)
    size = len(P0); phi = 0
    for kind, p, e in steps:
        phi += size
        if kind == 'split': size += 1
    runs.append((phi, P0, steps))
mn = min(r[0] for r in runs); mins = [r for r in runs if r[0] == mn]
res = Counter(); best = [None, None]
for phi, P0, steps in mins:
    tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
                D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                touch = any(b[0] in (steps[j][1][0], steps[j][2][0]) for j in D if k1 < j < k2)
                dep = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X]
                cls = 'case D' if dep and dep[0] not in nov else ('touches var(b)' if touch else 'no var(b)')
                wit = [j for j in D if j in nov]
                res[(cls, 'witnesses=%d' % min(len(wit), 9))] += 1
                if cls == 'case D' and (best[0] is None or len(wit) < best[0]):
                    best[0] = len(wit); best[1] = (P0, steps, tk, k1, k2, D, wit, nov)
            prevchg[p] = i
        litlast[p] = e
print('min Phi %d: %d of %d sampled plans;' % (mn, len(mins), len(runs)), dict(sorted(res.items())))
if best[1] and '--show' in sys.argv:
    from spcheck import lit
    P0, steps, tk, k1, k2, D, wit, nov = best[1]
    X = tk[k1][0]
    print('tightest case-D window (%d, %d], witnesses %s; X = tok %d walk:' % (k1, k2, wit, X),
          ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '') for j in range(len(steps)) if tk[j][0] == X and steps[j][0] == 'move'))
    for j in sorted(set(D) | {k1}):
        kd, x, y = steps[j]
        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in nov else '', ' (k1)' if j == k1 else ' (k2)' if j == k2 else ''))
