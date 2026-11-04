"""LapStar windows vs choice changes (HANDOFF.md section 30, hypothesis L-nc): for consecutive
departures a < g of one token identity from literal x, Γ = past(g) minus past(a-).  Count novelty
events (splits, token-level first departures) and token-level choice changes (a departure of (T, p)
whose exit differs from T's previous exit from p) in Γ.  Histogram of (novelty, changes), capped at 3.
Usage (from the project dir): python3 ro/sec28/lapnc.py "<actions>" <far> [N]"""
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
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    lex = {}; cc = set()
    for j, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        T = tk[j][0]
        if (T, x) in lex and lex[(T, x)] != e: cc.add(j)
        lex[(T, x)] = e
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        T = tk[g][0]
        if (T, x) in last:
            a = last[(T, x)]
            prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
            base = below[prev[-1]] if prev else 0
            gam = [j for j in range(m) if (below[g] >> j) & 1 and not (base >> j) & 1]
            res[(min(3, sum(j in nov for j in gam)), min(3, sum(j in cc for j in gam)))] += 1
        last[(T, x)] = g
print('(novelty, changes) in Γ:', dict(sorted(res.items())))
