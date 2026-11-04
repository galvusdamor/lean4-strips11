"""Case D with Y != X (HANDOFF.md section 28c): how does Y's identity get onto p?  Classifies the
event y that puts Y on p: a split into p (from whose literal: X's current literal or another
token's), a split from p (renaming), or a move into p.
Usage (from the project dir): python3 ro/sec28/yorigin.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(71)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    # the token on each literal before each step
    at = {l: ('init', l) for l in P0}; before = []
    for kind, a, e in steps:
        before.append(dict(at))
        if kind == 'split':
            at[e] = 'new'; at[a] = 'new2'
        else:
            at[e] = at.pop(a)
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]; Yt = tk[k2][0]
                if Yt != X:
                    D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                    dep = [j for j in D if steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X]
                    if dep and dep[0] not in nov:
                        y = max(j for j in range(k1 + 1, k2) if steps[j][2] == p or (steps[j][0] == 'split' and steps[j][1] == p))
                        kd, a, e2 = steps[y]
                        if kd == 'split' and e2 == p:
                            # whose literal is the split's source?  X's identity just before y?
                            srcX = any(tk[j][0] == X and steps[j][2] == a for j in range(k1, y))
                            res[('split into p', 'from X\'s literal' if srcX else 'from another token')] += 1
                        elif kd == 'split': res[('split from p',)] += 1
                        else: res[('move into p', 'novel' if y in nov else 'REPEAT')] += 1
            prevchg[p] = i
        litlast[p] = e
for k in sorted(res): print(' ', k, res[k])
