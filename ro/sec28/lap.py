"""Lap conjecture L (HANDOFF.md section 28d): for every closed walk of a token identity (leaves x at a,
next returns to x at r), is there a novelty event in past(r) minus past(a)?  Variants: counting a
itself, and requiring the walk's own moves to be repeats.
Usage (from the project dir): python3 ro/sec28/lap.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 150
dist, par = bfs(n, acts); res = Counter(); ex = None
for pl in sample_shortest(n, acts, dist, u, N, random.Random(83)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    for a in range(m):
        if steps[a][0] != 'move': continue
        X = tk[a][0]; x = steps[a][1]
        r = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and tk[j][0] == X and steps[j][2] == x), None)
        if r is None: continue
        w = [f for f in nov if (below[r] >> f) & 1 and not (below[a] >> f) & 1]
        res[('witness' if w else ('only a itself' if a in nov else 'NONE'))] += 1
        if not w and a not in nov and ex is None:
            ex = (pl, a, r)
print(dict(res))
if ex:
    pl, a, r = ex; P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps)
    print('example lap a=%d r=%d' % (a, r))
    for j in range(len(steps)):
        if (below[r] >> j) & 1 and not (below[a] >> j) & 1 or j == a:
            kd, x, y = steps[j]; print('   %2d %-5s tok %2d %4s -> %-4s' % (j, kd, tk[j][0], lit(x), lit(y)))
