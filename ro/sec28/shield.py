"""In step-aside-and-return windows of case D (HANDOFF.md section 28d): where does the last occupant of
var(e2) sit before it leaves at v2: on e2 itself or on its twin (a shield)?  And is that occupant
old (>= 2 moves since birth, or a new copy with >= 1)?
Usage (from the project dir): python3 ro/sec28/shield.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 150
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(79)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
                if tk[k2][0] == X:
                    dd = next(j for j in range(k1 + 1, k2) if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X)
                    if dd not in nov:
                        v2 = max(j for j in range(k2) if e[0] in (steps[j][1][0], steps[j][2][0]))
                        kd, a, ee = steps[v2]
                        where = 'on e2' if a == e else ('on twin of e2 (shield)' if a[0] == e[0] else 'v2 enters var(e2)??')
                        c = next(j for j in range(k1 + 1, k2) if p[0] in (steps[j][1][0], steps[j][2][0]))
                        res[(where, 'shield leaves by FIRST departure' if v2 in nov else 'shield leaves by repeat',
                             'c novel' if c in nov else 'c repeat', 'c = v2' if c == v2 else 'c < v2')] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res): print(' ', k, res[k])
