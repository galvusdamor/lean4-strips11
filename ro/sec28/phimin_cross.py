"""In Phi-minimal shortest plans (minimum over N samples), hard-core LapStar laps (a repeat, X's walk
back all repeats): is the crossing token Z (first var(x) event after a) old at the crossed literal
(it departed it before), and is its departure from it a first departure?  (HANDOFF.md section 30)
Usage (from the project dir): python3 ro/sec28/phimin_cross.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); runs = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(191)):
    P0, steps = regress(n, acts, pl, u); size = len(P0); phi = 0
    for kind, p, e in steps:
        phi += size
        if kind == 'split': size += 1
    runs.append((phi, P0, steps))
mn = min(r[0] for r in runs)
def classify(P0, steps, res):
    tk = tokens(P0, steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[g][0]
        if (X, x) in last:
            a = last[(X, x)]
            walk = [j for j in range(a, g) if tk[j][0] == X and steps[j][0] == 'move']
            if a not in nov and not any(j in nov for j in walk):
                c = next(j for j in range(a + 1, g) if x[0] in (steps[j][1][0], steps[j][2][0]))
                if steps[c][0] == 'split': res['crossing is a split'] += 1; continue
                Z = tk[c][0]; xh = steps[c][2]
                cp = next((j for j in range(c + 1, g) if steps[j][0] == 'move' and steps[j][1] == xh and tk[j][0] == Z), None)
                if cp is None: res['crossing token leaves by split/renamed'] += 1; continue
                res['crossing departure ' + ('FIRST' if cp in nov else 'repeat (Z old at x^)')] += 1
        last[(X, x)] = g
rmin = Counter(); rall = Counter()
for phi, P0, steps in runs:
    classify(P0, steps, rall)
    if phi == mn: classify(P0, steps, rmin)
print('  Phi-min:', dict(sorted(rmin.items())), '| all:', dict(sorted(rall.items())))
