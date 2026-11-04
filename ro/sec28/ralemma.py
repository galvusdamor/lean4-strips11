"""Ra-lemma (HANDOFF.md section 29): for a repeat departure a of token X from x with no novelty in
past(a) minus past(a-) ('unpaid' departure), what does X do afterwards?  Classes: X never departs x
again; X returns and departs again with a first departure somewhere on its walk; X returns with an
all-repeat walk (the claimed impossible case).
Usage (from the project dir): python3 ro/sec28/ralemma.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(149)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    for a, (kind, x, e) in enumerate(steps):
        if kind != 'move' or a in nov: continue
        X = tk[a][0]
        prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
        base = below[prev[-1]] if prev else 0
        if any((below[a] >> f) & 1 and not (base >> f) & 1 for f in nov): continue   # paid
        g = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and steps[j][1] == x and tk[j][0] == X), None)
        if g is None:
            r = next((j for j in range(a + 1, m) if steps[j][0] == 'move' and steps[j][2] == x and tk[j][0] == X), None)
            v = [j for j in range(a) if steps[a][2][0] in (steps[j][1][0], steps[j][2][0])]
            simple = (not v) or ((base >> v[-1]) & 1) == 1
            res[('unpaid a: never departs again', 'X never returns' if r is None else 'X returns and stays',
                 'exit free at arrival' if simple else 'exit freed by repeats')] += 1
            continue
        walk = [j for j in range(a, g) if tk[j][0] == X and steps[j][0] == 'move']
        res['unpaid a: X returns, walk has first departure' if any(j in nov for j in walk)
            else 'unpaid a: X returns by REPEATS'] += 1
for k in sorted(res): print('  ', k, res[k])
