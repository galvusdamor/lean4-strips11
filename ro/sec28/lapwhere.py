"""Where does the LapStar witness come from?  (HANDOFF.md section 29)  For consecutive departures a < g
of token X from x: (i) a is paid (novelty in past(a) minus past(a-)); (ii) else X's walk from a to g
contains a first departure of X; (iii) else novelty elsewhere in past(g) minus past(a-); (iv) none.
Usage (from the project dir): python3 ro/sec28/lapwhere.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(173)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[g][0]
        if (X, x) in last:
            a = last[(X, x)]
            prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
            base = below[prev[-1]] if prev else 0
            if any((below[a] >> f) & 1 and not (base >> f) & 1 for f in nov): res['(i) a paid'] += 1
            elif any(j in nov for j in range(a + 1, g) if tk[j][0] == X and steps[j][0] == 'move'): res['(ii) walk has FD'] += 1
            elif any((below[g] >> f) & 1 and not (base >> f) & 1 for f in nov): res['(iii) elsewhere'] += 1
            else: res['(iv) NONE'] += 1
        last[(X, x)] = g
print(dict(sorted(res.items())))
