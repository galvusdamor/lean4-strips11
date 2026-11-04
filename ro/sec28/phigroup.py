"""Conjecture Φ (HANDOFF.md section 28): a shortest plan minimising Φ = Σ_t |P_t| (total token-time
of the TG run, i.e. splits as late as possible) satisfies causal-past Sep+ (refreshing splits).
Groups sampled shortest plans by Φ and violation.  Usage: python3 ro/sec28/phigroup.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest
from csep import csep
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); c = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(11)):
    P0, steps = regress(n, acts, pl, u)
    size = len(P0); phi = 0
    for kind, p, e in steps:
        phi += size
        if kind == 'split': size += 1
    c[(phi, bool(csep(P0, steps, past=True)))] += 1
mn = min(k[0] for k in c)
print("min Φ", mn, "violating at min:", c[(mn, True)], "of", c[(mn, True)] + c[(mn, False)],
      "| violators' Φ:", sorted({k[0] for k in c if k[1]}), "| Φ range", mn, max(k[0] for k in c))
