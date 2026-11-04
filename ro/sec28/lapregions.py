"""Where is the LapStar witness?  (HANDOFF.md section 29)  For hard-core LapStar windows (a < g
consecutive departures of one token from x, a and the token's walk back all repeats), test the
regions (each minus past(a-)): Ra = past of the last var(exit a) event before a; Rg = past of the
last var(exit g) event before g; Rc = past of the first var(x) event after a (the crossing).
Usage (from the project dir): python3 ro/sec28/lapregions.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(139)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    touch = lambda j, v: v in (steps[j][1][0], steps[j][2][0])
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        T = tk[g][0]
        if (T, x) in last:
            a = last[(T, x)]
            walk = [j for j in range(a, g) if tk[j][0] == T and steps[j][0] == 'move']
            if a not in nov and not any(tk[j][1] for j in walk):
                prev = [j for j in range(a) if touch(j, x[0])]
                base = below[prev[-1]] if prev else 0
                def has(ev):
                    return ev is not None and any((below[ev] >> f) & 1 and not (base >> f) & 1 for f in nov)
                va = [j for j in range(a) if touch(j, steps[a][2][0])]
                vg = [j for j in range(g) if touch(j, e[0])]
                c = next((j for j in range(a + 1, g) if touch(j, x[0])), None)
                res[('Ra' if has(va[-1] if va else None) else '-', 'Rg' if has(vg[-1] if vg else None) else '-',
                     'Rc' if has(c) else '-')] += 1
        last[(T, x)] = g
for k in sorted(res): print('  ', k, res[k])
