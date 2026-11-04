"""After an unpaid repeat departure a of token X from x (HANDOFF.md section 29): does anyone enter x
again?  Does anything touch var(x) again?  Does anyone depart x again?
Usage (from the project dir): python3 ro/sec28/xafter.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(157)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    for a, (kind, x, e) in enumerate(steps):
        if kind != 'move' or a in nov: continue
        prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
        base = below[prev[-1]] if prev else 0
        if any((below[a] >> f) & 1 and not (base >> f) & 1 for f in nov): continue
        later = [j for j in range(a + 1, m) if x[0] in (steps[j][1][0], steps[j][2][0])]
        enter_x = any(steps[j][2] == x for j in later)
        dep_x = any(steps[j][1] == x for j in later)
        res[('var(x) touched later' if later else 'var(x) never touched again',
             'x entered again' if enter_x else '-', 'x departed again' if dep_x else '-')] += 1
for k in sorted(res): print('  ', k, res[k])
