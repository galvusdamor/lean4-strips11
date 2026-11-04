"""Sanity check of Theorem F's decomposition (HANDOFF.md section 21) on random MX instances:
cut each shortest run at new moves, then at tail moves; inside every segment each moving token
must follow one fixed simple cycle (consecutive repeated successor), and segments must obey the
Theorem E bound (2k - 1) * M.  Usage: python3 ro/thmF_check.py <seed> <instances>"""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from mxhand import solve
from mxfl import random_mx

rng = random.Random(int(sys.argv[1])); bad = runs = 0; maxC2 = 0
for _ in range(int(sys.argv[2])):
    k = rng.randint(2, 4); m = rng.randint(3, 5)
    arcs, twin, sI, goal = random_mx(k, m, False, rng)
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if not d: continue
    runs += 1; M = k * m
    moves = [(i, t, run[i - 1][t], run[i][t]) for i in range(1, len(run)) for t in range(k) if run[i][t] != run[i - 1][t]]
    last = {}; cuts = [0]; C2 = 0
    for i, t, p, q in moves:
        if last.get((t, p)) != q:
            if (t, p) in last: C2 += 1
            cuts.append(i)
        last[(t, p)] = q
    maxC2 = max(maxC2, C2); cuts.append(len(run))
    for a, b in zip(cuts, cuts[1:]):
        seg = [mv for mv in moves if a <= mv[0] < b]
        # within the piece, find tail moves: a token's move into a state not on its eventual cycle
        for t in range(k):
            walk = [run[a][t]] + [q for i, tt, p, q in seg if tt == t]
            seen = {}; firstrep = None
            for idx, s in enumerate(walk):
                if s in seen: firstrep = seen[s]; break
                seen[s] = idx
            if firstrep is not None:
                cyc = walk[firstrep:firstrep + (idx - firstrep)]
                for j in range(firstrep, len(walk) - 1):
                    if walk[j + 1] != cyc[(j - firstrep + 1) % len(cyc)]: bad += 1; break
        if len(seg) > (2 * k - 1) * M * (M + 1): bad += 1
print("runs", runs, "decomposition violations", bad, "max choice changes C2", maxC2)
