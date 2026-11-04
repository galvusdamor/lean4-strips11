"""LapStar and Lemma UW on many random small instances, with ALL shortest plans enumerated (up to a
cap) (HANDOFF.md section 29).  Random actions (no self-flips), start 0^n, every reachable full
target.  Usage (from the project dir): python3 ro/sec28/smallexh.py <n> <instances> <seed>"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import bfs, regress, all_shortest, tokens
from csep import causal
n, K, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); res = Counter()
for inst in range(K):
    acts = []
    for _ in range(rng.randint(n, 3 * n)):
        pv = rng.randrange(n); ev = rng.randrange(n)
        while ev == pv: ev = rng.randrange(n)
        acts.append((pv, rng.randrange(2), ev, rng.randrange(2)))
    dist, par = bfs(n, acts)
    for u in dist:
        if dist[u] < 4: continue
        for pl in all_shortest(n, acts, dist, u, cap=200):
            P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
            nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
            last = {}
            for g, (kind, x, e) in enumerate(steps):
                if kind != 'move': continue
                X = tk[g][0]
                if (X, x) in last:
                    a = last[(X, x)]
                    prev = [j for j in range(a) if x[0] in (steps[j][1][0], steps[j][2][0])]
                    base = below[prev[-1]] if prev else 0
                    lap = any((below[g] >> f) & 1 and not (base >> f) & 1 for f in nov)
                    paid = any((below[a] >> f) & 1 and not (base >> f) & 1 for f in nov)
                    walkfd = any(j in nov for j in range(a + 1, g) if tk[j][0] == X and steps[j][0] == 'move')
                    res['LapStar ' + ('ok' if lap else 'FAIL')] += 1
                    res['UW ' + ('ok' if paid or walkfd else 'FAIL')] += 1
                    if not lap or not (paid or walkfd):
                        print('VIOLATION', 'LapStar' if not lap else 'UW', 'instance', inst, 'acts', acts, 'target', u, 'plan', pl); sys.stdout.flush()
                last[(X, x)] = g
print('n=%d instances=%d' % (n, K), dict(sorted(res.items())))
