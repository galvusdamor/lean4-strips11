"""Size of the LapStar window Gamma = past(g) minus past(a-) in the hard core (a a repeat, X's walk back
all repeats): number of tokens moving in Gamma, number of events, number of witnesses
(HANDOFF.md section 30).  Prints the smallest windows.
Usage (from the project dir): python3 ro/sec28/lapsize.py "<actions>" <far> [N] [show]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 500
show = int(sys.argv[4]) if len(sys.argv) > 4 else 1
dist, par = bfs(n, acts); hist = Counter(); cases = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(181)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[g][0]
        if (X, x) in last:
            a = last[(X, x)]
            walk = [j for j in range(a, g) if tk[j][0] == X and steps[j][0] == 'move']
            if a not in nov and not any(j in nov for j in walk):
                prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
                base = below[prev[-1]] if prev else 0
                G = [j for j in range(m) if (below[g] >> j) & 1 and not (base >> j) & 1]
                toks = {tk[j][0] for j in G}
                w = [j for j in G if j in nov]
                hist[(len(toks), min(len(w), 4))] += 1
                cases.append((len(toks), len(G), P0, steps, tk, a, g, prev[-1] if prev else None, G, nov))
        last[(X, x)] = g
print('(tokens in Gamma, witnesses): count', dict(sorted(hist.items())))
cases.sort(key=lambda c: (c[0], c[1])); seen = set(); k = 0
for (nt, ng, P0, steps, tk, a, g, am, G, nov) in cases:
    key = tuple(steps[j] for j in G)
    if key in seen: continue
    seen.add(key); k += 1
    if k > show: break
    print('--- %d tokens, %d events; a=%d g=%d a-=%s, X = tok %d' % (nt, ng, a, g, am, tk[a][0]))
    for j in sorted(set(G) | ({am} if am is not None else set())):
        kd, xx, y = steps[j]
        print('   %2d %-5s tok %2d %4s -> %-4s %s%s' % (j, kd, tk[j][0], lit(xx), lit(y), 'NOV' if j in nov else '', ' (a-)' if j == am else ' (a)' if j == a else ' (g)' if j == g else ''))
