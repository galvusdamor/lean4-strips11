"""Conjecture R' windows (HANDOFF.md section 28b): entry a = X: p -> b is a literal-level change at
p; X's next departure d from b is a repeat.  Prints the windows Gamma = past(d) minus past(a) with the
fewest witnesses, with X's full walk and the previous departures from p.
Usage (from the project dir): python3 ro/sec28/revisit2.py "<actions>" <far> [N] [show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 100
show = int(sys.argv[4]) if len(sys.argv) > 4 else 3
dist, par = bfs(n, acts); hist = Counter(); best = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(29)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    litlast = {}; chg = set()
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'move':
            if p in litlast and litlast[p] != e: chg.add(i)
            litlast[p] = e
    for a in sorted(chg):
        X = tk[a][0]; b = steps[a][2]
        d = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X), None)
        if d is None or tk[d][1]: continue
        G = [j for j in range(m) if (below[d] >> j) & 1 and not (below[a] >> j) & 1]
        w = [f for f in nov if f in G]
        hist[(len(w), len(G))] += 1
        best.append((len(w), len(G), pl, a, d, G, w))
print('(witnesses, |Gamma|): count', sorted(hist.items()))
best.sort(key=lambda x: (x[0], x[1])); seen = set()
for (nw, nG, pl, a, d, G, w) in best:
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps)
    key = tuple(steps[j] for j in G)
    if key in seen: continue
    seen.add(key)
    if len(seen) > show: break
    X = tk[a][0]
    print('--- a=%d d=%d witnesses %s |Gamma|=%d  X=%d walk:' % (a, d, w, nG, X),
          ' '.join('%d:%s>%s' % (j, lit(steps[j][1]), lit(steps[j][2])) for j in range(m if False else len(steps)) if tk[j][0] == X and steps[j][0] == 'move'))
    print('    departures from p before a:', [(j, tk[j][0], lit(steps[j][2])) for j in range(a) if steps[j][0] == 'move' and steps[j][1] == steps[a][1]])
    for j in sorted(set(G) | {a}):
        k, x, y = steps[j]; print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, k, tk[j][0], lit(x), lit(y), 'NOV' if k == 'split' or tk[j][1] else '', ' (a)' if j == a else ''))
