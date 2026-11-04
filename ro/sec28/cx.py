"""Conjecture CX (HANDOFF.md section 28f): in Phi-minimal shortest plans, what is the crossing c (first
var(p) event after k1) of step-aside windows (k2 made by k1's token X)?  Classified as a split into
var(p), a move that is a first departure, or a repeat move; separately for case D and the rest.
Also compares with all sampled plans.
Usage (from the project dir): python3 ro/sec28/cx.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
dist, par = bfs(n, acts); runs = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(101)):
    P0, steps = regress(n, acts, pl, u)
    size = len(P0); phi = 0
    for kind, p, e in steps:
        phi += size
        if kind == 'split': size += 1
    runs.append((phi, P0, steps))
mn = min(r[0] for r in runs)
def classify(P0, steps, res):
    tk = tokens(P0, steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
                if tk[k2][0] == X:
                    dd = next(j for j in range(k1 + 1, k2) if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X)
                    c = next(j for j in range(k1 + 1, k2) if p[0] in (steps[j][1][0], steps[j][2][0]))
                    kc = 'c split' if steps[c][0] == 'split' else ('c first dep' if c in nov else 'c REPEAT')
                    res[('case D' if dd not in nov else 'not D', kc)] += 1
            prevchg[p] = i
        litlast[p] = e
rmin = Counter(); rall = Counter()
for phi, P0, steps in runs:
    classify(P0, steps, rall)
    if phi == mn: classify(P0, steps, rmin)
print('  Phi-min plans:', dict(sorted(rmin.items())))
print('  all sampled:  ', dict(sorted(rall.items())))
