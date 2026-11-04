"""Pass-throughs (HANDOFF.md section 29): departures a of token X from x whose causal past since X's
arrival a- contains no novelty other than possibly a itself.  Does X return to x later?  Split by
whether a itself is a first departure (FD) or a repeat.
Usage (from the project dir): python3 ro/sec28/passthru.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(151)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    for a, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[a][0]
        prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
        base = below[prev[-1]] if prev else 0
        if any((below[a] >> f) & 1 and not (base >> f) & 1 for f in nov if f != a): continue
        r = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and steps[j][2] == x and tk[j][0] == X), None)
        res[('a FD' if a in nov else 'a repeat', 'X returns' if r is not None else 'never returns')] += 1
for k in sorted(res): print('  ', k, res[k])
