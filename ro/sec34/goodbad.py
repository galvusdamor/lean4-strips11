"""Good/bad structure of BFS-shortest MX runs with start options (good = s_I side)."""
import sys, random
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxfl import random_mx
from mxhand import solve
from collections import Counter
seed = int(sys.argv[1]); trials = int(sys.argv[2])
rng = random.Random(seed)
blocks = Counter(); gb = Counter(); worst = None; nrun = 0; laterGood = 0; laterGoodViol = 0
for _ in range(trials):
    k = rng.randint(2, 5); m = rng.randint(3, 6); cyc = rng.random() < 0.3
    arcs, twin, sI, goal = random_mx(k, m, cyc, rng)
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if d is None or d < 3: continue
    nrun += 1
    for t in range(k):
        w = [run[0][t]] + [run[i][t] for i in range(1, len(run)) if run[i][t] != run[i-1][t]]
        pat = ''.join('G' if (t, s) in sI else 'B' for s in w)
        # number of maximal blocks
        nb = 1 + sum(1 for a, b in zip(pat, pat[1:]) if a != b)
        blocks[nb] += 1
        # number of bad->good transitions after start
        g = sum(1 for a, b in zip(pat, pat[1:]) if a == 'B' and b == 'G')
        gb[g] += 1
        if worst is None or nb > worst[0]: worst = (nb, d, pat)
print('runs', nrun, 'blocks per walk', sorted(blocks.items()))
print('bad->good returns per walk', sorted(gb.items()))
print('worst', worst)
