"""Split relocation (HANDOFF.md section 30).  A split s creates token W on w (new copy on eff, or the
renamed staying copy on pre); W makes no move until its first move c1: w -> xh; at time c1 another
token Z sits on a literal z with an action z -> xh.  Then W's creation can be moved to c1 as the split
z -> xh: for a new copy the run gets shorter, for a staying copy Phi drops by c1 - s.
Counts relocatable splits in Phi-min plans vs others, and whether plans with an old crossing of a
hard-core lap always contain a relocatable split.
Usage (from the project dir): python3 ro/sec28/reloc.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
into = {}
for pv, pb, ev, eb in acts: into.setdefault((ev, eb), set()).add((pv, pb))
dist, par = bfs(n, acts)
def analyse(pl):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    # positions over time
    at = {l: ('i', l) for l in P0}; conf = []; born = {}
    nt = len(P0)
    for i, (kind, p, e) in enumerate(steps):
        conf.append(dict(at))
        if kind == 'split':
            T = tk[i][0]; at[e] = T; born[T] = ('new', i, e)
            S = T + 1; at[p] = S; born[S] = ('stay', i, p)
        else:
            T = at.pop(p); at[e] = T
    reloc = []
    for T, (how, s, w) in born.items():
        c1 = next((j for j in range(s + 1, m) if steps[j][0] == 'move' and tk[j][0] == T), None)
        if c1 is None: continue
        xh = steps[c1][2]
        C = conf[c1]
        if any(z in C and C[z] != T for z in into.get(xh, ())): reloc.append((how, s, c1))
    # old crossing of a hard-core lap
    last = {}; old = False
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[g][0]
        if (X, x) in last:
            a = last[(X, x)]
            walk = [j for j in range(a, g) if tk[j][0] == X and steps[j][0] == 'move']
            if a not in nov and not any(j in nov for j in walk):
                c = next(j for j in range(a + 1, g) if x[0] in (steps[j][1][0], steps[j][2][0]))
                if steps[c][0] != 'split':
                    Z = tk[c][0]; xh = steps[c][2]
                    cp = next((j for j in range(c + 1, g) if steps[j][0] == 'move' and steps[j][1] == xh and tk[j][0] == Z), None)
                    if cp is not None and cp not in nov: old = True
        last[(X, x)] = g
    size = len(P0); phi = 0
    for kind, p, e in steps:
        phi += size
        if kind == 'split': size += 1
    return phi, reloc, old
rows = [analyse(pl) for pl in sample_shortest(n, acts, dist, u, N, random.Random(197))]
mn = min(r[0] for r in rows); res = Counter()
for phi, reloc, old in rows:
    res[('Phi-min' if phi == mn else 'other', 'relocatable: ' + ','.join(sorted({h for h, _, _ in reloc})) if reloc else 'no relocatable',
         'OLD CROSSING' if old else '-')] += 1
for k in sorted(res): print('  ', k, res[k])
