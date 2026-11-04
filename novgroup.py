"""Group sampled shortest plans by novelty count and causal-past Sep+ (refreshing splits) violation
(HANDOFF.md section 28, conjecture N).  Usage: python3 novgroup.py "<actions>" <far bits> [N]"""
import sys, random
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import csep
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
dist, par = bfs(n, acts); c = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(11)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps)
    nov = sum(1 for i, s in enumerate(steps) if s[0] == 'split' or tk[i][1])
    c[(nov, bool(csep(P0, steps, past=True)))] += 1
print("dist", dist[u], " (novelty, violates): count")
for k in sorted(c): print(" ", k, c[k])
