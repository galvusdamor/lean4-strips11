"""Reduction of conjecture D (HANDOFF.md section 28c).
(1) V2tok: for consecutive departures a < k of the same token X from p with different exits b, e
    (a token-level change), X leaving b by a repeat departure inside (a, k): c = first var(p) event
    after a, v2 = last var(e) event before k.  Is c novel or is there novelty in past(v2) minus past(c)?
(2) Residual Y != X case: case-D windows with k2 by Y != X, k2 a repeat departure of Y from p, and
    Y's previous departure y0 from p before k1.  Count them and their witness counts.
Usage (from the project dir): python3 ro/sec28/reduce.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); r1 = Counter(); r2 = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(61)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    touch = lambda j, v: v in (steps[j][1][0], steps[j][2][0])
    # (1) token-level changes
    last = {}
    for k, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        T = tk[k][0]
        if (T, p) in last:
            a = last[(T, p)]; b = steps[a][2]
            if b != e:
                dd = next((j for j in range(a + 1, k) if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == T), None)
                if dd is not None and dd not in nov:
                    c = next(j for j in range(a + 1, k) if touch(j, p[0]))
                    vs = [j for j in range(k) if touch(j, e[0])]
                    if not vs: r1['no v2'] += 1
                    else:
                        v2 = vs[-1]
                        ok = c in nov or any((below[v2] >> f) & 1 and not (below[c] >> f) & 1 for f in nov)
                        r1['ok' if ok else 'FAIL'] += 1
        last[(T, p)] = k
    # (2) residual case
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]; Yt = tk[k2][0]
                D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                ds = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X and j not in nov]
                if ds and Yt != X:
                    if k2 in nov: r2['k2 first departure of Y'] += 1
                    else:
                        y0 = max(j for j in range(k2) if steps[j][0] == 'move' and steps[j][1] == p and tk[j][0] == Yt)
                        r2['y0 after k1' if y0 > k1 else 'RESIDUAL (y0 before k1)'] += 1
            prevchg[p] = i
        litlast[p] = e
print('V2tok:', dict(r1), ' Y!=X case D:', dict(r2))
