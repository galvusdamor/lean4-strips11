"""Revisit conjecture R (HANDOFF.md section 28b): token X enters b at step a (move or birth by split
counts only for moves here), its next departure d from b is a repeat departure.  Is there a novelty
event in past(d) minus past(a)?  Variants: 'all' revisits, and those whose entry a is a
literal-level change at its source literal.
Usage (from the project dir): python3 ro/sec28/revisit.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter(); ex = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(23)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    litlast = {}; chg = set()
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'move':
            if p in litlast and litlast[p] != e: chg.add(i)
            litlast[p] = e
    for a in range(m):
        if steps[a][0] != 'move': continue
        X = tk[a][0]; b = steps[a][2]
        d = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X), None)
        if d is None or tk[d][1]: continue           # no departure, or a first departure
        w = sum(1 for f in nov if (below[d] >> f) & 1 and not (below[a] >> f) & 1)
        key = ('entry is change' if a in chg else 'entry not change', 'ok' if w else 'NO WITNESS')
        res[key] += 1
        if not w and len(ex) < 2: ex.append((pl, a, d))
for k in sorted(res): print(k, res[k])
for pl, a, d in ex:
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps)
    print('example a=%d d=%d' % (a, d))
    for i in range(max(0, a - 2), d + 1):
        k, x, y = steps[i]; print('   %2d %-5s tok %2d %4s -> %-4s %s' % (i, k, tk[i][0], lit(x), lit(y), 'NOV' if k == 'split' or tk[i][1] else ''))
