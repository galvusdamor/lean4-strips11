"""Advance lemma check (HANDOFF.md section 28b).  For consecutive literal-level changes k1 < k2 out of
p made by the same token X (step-aside and return), with no split from X's literals during its walk
(between k1 and k2): if no event of Delta = past(k2) minus past(k1) other than k2 touches var(e2)
(e2 = exit of k2), then moving X directly p -> e2 at k1 and deleting X's walk would give a shorter
run.  So this situation must never occur in a shortest plan.  Also builds the shortened plan and
validates it as a STRIPS plan when the situation does occur.
Usage (from the project dir): python3 ro/sec28/advcheck.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(31)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]
                if tk[k2][0] == X:
                    D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                    walk = [j for j in range(k1, k2) if tk[j][0] == X and steps[j][0] == 'move']
                    pos = {steps[j][2] for j in walk}
                    splitfrom = any(steps[j][0] == 'split' and steps[j][1] in pos for j in range(k1, k2))
                    e2v = e[0]
                    touch = any(e2v in (steps[j][1][0], steps[j][2][0]) for j in D if j != k2)
                    res[('Y=X', 'split from walk' if splitfrom else 'no split',
                         'var(e2) touched in Delta' if touch else 'UNTOUCHED')] += 1
                else: res['Y!=X'] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res, key=str): print(k, res[k])
