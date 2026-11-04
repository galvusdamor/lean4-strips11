"""Conjecture ConjD* (HANDOFF.md section 29): for consecutive literal-level changes k1 < k2 out of p,
some novelty event lies in past(k2) minus past(k1-), where k1- is the last event on var(p) before
k1 (none: past(k1-) is empty).  Checked on sampled shortest plans (all plans, not only Phi-min),
next to the original causal-past form.
Usage (from the project dir): python3 ro/sec28/conjdstar.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); res = Counter(); minw = 99; tight = None
for pl in sample_shortest(n, acts, dist, u, N, random.Random(109)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i
                prev = [j for j in range(k1) if p[0] in (steps[j][1][0], steps[j][2][0])]
                base = below[prev[-1]] if prev else 0
                w_star = sum(1 for f in nov if (below[k2] >> f) & 1 and not (base >> f) & 1)
                w_orig = sum(1 for f in nov if (below[k2] >> f) & 1 and not (below[k1] >> f) & 1)
                res[('ConjD* ' + ('ok' if w_star else 'FAIL'), 'causal-past ' + ('ok' if w_orig else 'FAIL'))] += 1
                if w_star < minw or (w_star == minw and tight is None):
                    tight = (P0, steps, tk, k1, k2, prev[-1] if prev else None, base, below, nov)
                minw = min(minw, w_star)
            prevchg[p] = i
        litlast[p] = e
print(dict(sorted(res.items())), 'min ConjD* witnesses', minw)

if '--show' in sys.argv and tight:
    from spcheck import lit
    P0, steps, tk, k1, k2, km, base, below, nov = tight
    print('tightest window (%d, %d], k1- = %s' % (k1, k2, km))
    G = [j for j in range(len(steps)) if (below[k2] >> j) & 1 and not (base >> j) & 1]
    X = tk[k1][0]
    print('  X = tok %d walk:' % X, ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '') for j in range(len(steps)) if tk[j][0] == X and steps[j][0] == 'move'))
    for j in sorted(set(G) | ({km} if km is not None else set())):
        kd, x, y = steps[j]
        tag = ' (k1-)' if j == km else ' (k1)' if j == k1 else ' (k2)' if j == k2 else (' [b-side]' if j < k1 and (below[k1] >> j) & 1 else '')
        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in nov else '', tag))
