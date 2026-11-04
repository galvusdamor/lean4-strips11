"""Tightest cases of Lemma U (HANDOFF.md section 29): departures a of token X from x that are followed
by another departure of X from x; witnesses in past(a) minus past(a-).  Prints a histogram and the
tightest examples with X's walk.
Usage (from the project dir): python3 ro/sec28/utight.py "<actions>" <far> [N] [show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
show = int(sys.argv[4]) if len(sys.argv) > 4 else 2
dist, par = bfs(n, acts); hist = Counter(); cases = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(163)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    for a, (kind, x, e) in enumerate(steps):
        if kind != 'move' or a in nov: continue
        X = tk[a][0]
        g = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and steps[j][1] == x and tk[j][0] == X), None)
        if g is None: continue
        prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
        base = below[prev[-1]] if prev else 0
        w = [f for f in nov if (below[a] >> f) & 1 and not (base >> f) & 1]
        hist[min(len(w), 5)] += 1
        cases.append((len(w), P0, steps, tk, a, g, prev[-1] if prev else None, base, below, nov))
print('witness histogram', dict(sorted(hist.items())))
cases.sort(key=lambda c: c[0]); seen = set(); k = 0
for (w, P0, steps, tk, a, g, am, base, below, nov) in cases:
    key = tuple(steps[j] for j in range(len(steps)) if (below[a] >> j) & 1 and not (base >> j) & 1)
    if key in seen: continue
    seen.add(key); k += 1
    if k > show: break
    X = tk[a][0]
    print('--- %d witnesses, a=%d (a-=%s), next departure g=%d; X=tok %d walk: %s' % (w, a, am, g, X,
          ' '.join('%d:%s>%s%s' % (j, lit(steps[j][1]), lit(steps[j][2]), '*' if j in nov else '') for j in range(len(steps)) if tk[j][0] == X and steps[j][0] == 'move')))
    for j in range(len(steps)):
        if ((below[a] >> j) & 1 and not (base >> j) & 1) or j == am:
            kd, xx, y = steps[j]
            print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(xx), lit(y), 'NOV' if j in nov else '', ' (a-)' if j == am else ' (a)' if j == a else ''))
