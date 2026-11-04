import sys, random
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxhand import solve
exec(open('dchain.py').read().split("K = int(sys.argv[1])")[0])
K = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
arcs, twin = build(K)
pairs = sorted({tuple(sorted((a, b))) for a, b in twin.items()})
best = (-1,)
for it in range(N):
    sI = {p[rng.randrange(2)] for p in pairs}
    for t in range(len(arcs)):
        for s in arcs[t]:
            if (t, s) not in twin and rng.random() < 0.3: sI.add((t, s))
    if any(not any((t, s) in sI for s in arcs[t]) for t in range(len(arcs))): continue
    goal = [rng.choice(list(arcs[t])) for t in range(len(arcs))]
    r = solve(arcs, twin, sI, goal, want_run=True)
    if r[0] is not None and r[0] > best[0]: best = (r[0], r[1], sI, goal)
d, run, sI, goal = best
print('len', d, 'goal', goal)
mv = [sum(1 for i in range(1, len(run)) if run[i][t] != run[i-1][t]) for t in range(len(arcs))]
print('moves per token (left chain then right chain):', mv)
for P in run: print(' ', P)
