"""Adversarial search for many visits of one (token,state) in SHORTEST MX runs (exact BFS)."""
import sys, random
from collections import Counter
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxhand import solve
rng = random.Random(int(sys.argv[1])); iters = int(sys.argv[2]); kmax = int(sys.argv[3])
def rand_inst():
    k = rng.randint(3, kmax); m = rng.randint(3, 5)
    arcs = []
    for t in range(k):
        a = {s: [s2 for s2 in range(m) if s2 != s and rng.random() < 0.4] for s in range(m)}
        for s in range(m):
            if not a[s]: a[s] = [(s + 1) % m]
        arcs.append(a)
    slots = [(t, s) for t in range(k) for s in range(m)]; rng.shuffle(slots); twin = {}; used = set()
    for x in slots:
        if x in used: continue
        cand = [y for y in slots if y[0] != x[0] and y not in used]
        if not cand or rng.random() < 0.15: continue
        y = rng.choice(cand); used |= {x, y}; twin[x] = y; twin[y] = x
    sI = {(t, s) for t in range(k) for s in range(m) if (t, s) not in twin and s == 0}
    for x, y in twin.items():
        if x < y: sI.add(x if rng.random() < 0.5 else y)
    goal = [rng.randrange(m) for _ in range(k)]
    return [k, m, arcs, twin, sI, goal]
def score(inst):
    k, m, arcs, twin, sI, goal = inst
    if any(not any((t, s) in sI for s in range(m)) for t in range(k)): return 0, None
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if d is None: return 0, None
    V = Counter((t, run[0][t]) for t in range(k))
    for i in range(1, len(run)):
        for t in range(k):
            if run[i][t] != run[i - 1][t]: V[(t, run[i][t])] += 1
    return max(V.values()), (d, run)
def mutate(inst):
    k, m, arcs, twin, sI, goal = inst
    arcs = [{s: list(v) for s, v in a.items()} for a in arcs]; twin = dict(twin); sI = set(sI); goal = list(goal)
    r = rng.random()
    if r < 0.4:
        t = rng.randrange(k); s = rng.randrange(m); s2 = rng.randrange(m)
        if s2 != s:
            if s2 in arcs[t][s] and len(arcs[t][s]) > 1: arcs[t][s].remove(s2)
            elif s2 not in arcs[t][s]: arcs[t][s].append(s2)
    elif r < 0.6:
        x = (rng.randrange(k), rng.randrange(m)); y = (rng.randrange(k), rng.randrange(m))
        if x[0] != y[0]:
            for z in (x, y):
                if z in twin: o = twin[z]; del twin[o]; del twin[z]; sI.discard(o); sI.discard(z)
            twin[x] = y; twin[y] = x; sI.add(x)
    elif r < 0.8:
        x = rng.choice(list(twin)) if twin else None
        if x: y = twin[x]; sI.discard(x); sI.discard(y); sI.add(x if rng.random() < 0.5 else y)
    else: goal[rng.randrange(k)] = rng.randrange(m)
    return [k, m, arcs, twin, sI, goal]
cur = rand_inst(); cs, _ = score(cur); best = (cs, cur)
for it in range(iters):
    cand = rand_inst() if rng.random() < 0.05 else mutate(cur)
    s, ex = score(cand)
    if s >= cs: cur, cs = cand, s
    if s > best[0]: best = (s, cand); print('iter', it, 'max visits', s, 'shortest length', ex[0], flush=True)
print('best', best[0])
