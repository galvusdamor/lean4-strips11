"""Case D statistics (HANDOFF.md section 28, Delay lemma): for every causal-past Sep+ window
(k1, k2] (refreshing splits) in sampled shortest plans, does k1's token X depart b = eff(k1) inside
Delta by a repeat (non-first) departure?  Reports the minimum witness count of case-D windows and of the others.
Usage (from the project dir): python3 ro/sec28/caseD.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csepx import windows
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 300
dist, par = bfs(n, acts); mins = {}; cnt = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(13)):
    P0, steps = regress(n, acts, pl, u); ws, tk = windows(P0, steps)
    for (k1, k2, p, D, wit) in ws:
        X = tk[k1][0]; b = steps[k1][2]
        caseD = any(steps[j][0] == 'move' and steps[j][1] == b and tk[j][0] == X and not tk[j][1] for j in D)
        key = 'D' if caseD else 'not D'
        cnt[key] += 1; mins[key] = min(mins.get(key, 99), len(wit))
print(dict(cnt), 'min witnesses', mins)
