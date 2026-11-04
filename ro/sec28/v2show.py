"""Show the tightest conjecture-V2 windows (HANDOFF.md section 28b): k1 < k2 consecutive changes out
of p by the same token X; c = first var(p) event after k1; v2 = last var(e2) event before k2.
Prints Gamma2 = past(v2) minus past(c), plus c and the witnesses.
Usage (from the project dir): python3 ro/sec28/v2show.py "<actions>" <far> [N] [show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 100
show = int(sys.argv[4]) if len(sys.argv) > 4 else 3
dist, par = bfs(n, acts); cand = []; hist = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(43)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i
                if tk[k2][0] == tk[k1][0]:
                    c = next(j for j in range(k1 + 1, k2) if p[0] in (steps[j][1][0], steps[j][2][0]))
                    v2 = max(j for j in range(k2) if e[0] in (steps[j][1][0], steps[j][2][0]))
                    G = [j for j in range(m) if (below[v2] >> j) & 1 and not (below[c] >> j) & 1]
                    w = [f for f in G if f in nov] + ([c] if c in nov else [])
                    hist[len(w)] += 1
                    cand.append((len(w), len(G), pl, k1, k2, c, v2, G, w))
            prevchg[p] = i
        litlast[p] = e
print('witness count histogram', sorted(hist.items()))
cand.sort(key=lambda x: (x[0], x[1])); seen = set(); k = 0
for (nw, nG, pl, k1, k2, c, v2, G, w) in cand:
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps)
    key = tuple(steps[j] for j in sorted(set(G) | {k1, c, k2}))
    if key in seen: continue
    seen.add(key); k += 1
    if k > show: break
    print('--- k1=%d c=%d v2=%d k2=%d witnesses %s' % (k1, c, v2, k2, w))
    for j in sorted(set(G) | {k1, c, k2}):
        kd, x, y = steps[j]
        tag = {k1: ' (k1)', c: ' (c)', v2: ' (v2)', k2: ' (k2)'}.get(j, '')
        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(x), lit(y), 'NOV' if j in w else '', tag))
