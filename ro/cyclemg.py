import random, sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__))))
from collections import deque
from mxhand import solve
rng = random.Random(int(sys.argv[1])); bad = tested = 0; worst_ratio = 0
for it in range(int(sys.argv[2])):
    k = rng.randint(2, 5); ms = [rng.randint(2, 6) for _ in range(k)]
    arcs = [{s: [(s + 1) % m] for s in range(m)} for m in ms]
    slots = [(t, s) for t in range(k) for s in range(ms[t])]; rng.shuffle(slots)
    twin = {}; sI = set()
    while len(slots) >= 2:
        a = slots.pop(); cand = [b for b in slots if b[0] != a[0]]
        if not cand or rng.random() < 0.1: continue
        b = rng.choice(cand); slots.remove(b); twin[a] = b; twin[b] = a
        sI.add(a if rng.random() < 0.5 else b)
    for t in range(k):
        if not any((t, s) in sI for s in range(ms[t])): sI.add((t, rng.randrange(ms[t])))
    goal = [rng.randrange(m) for m in ms]
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if d is None: continue
    tested += 1
    moves = [sum(1 for i in range(1, len(run)) if run[i][t] != run[i - 1][t]) for t in range(k)]
    # token graph components and distances
    adj = {t: set() for t in range(k)}
    for (t, s), (u, s2) in twin.items(): adj[t].add(u)
    seen = set()
    for t0 in range(k):
        if t0 in seen: continue
        comp = []; q = [t0]; seen.add(t0)
        while q:
            x = q.pop(); comp.append(x)
            for y in adj[x]:
                if y not in seen: seen.add(y); q.append(y)
        full = [t for t in comp if moves[t] >= ms[t]]     # token made >= one full revolution
        if len(full) == len(comp): bad += 1; print("component where every token revolves fully", ms, twin, sorted(sI), goal, moves)
        # revolution bound: R_t <= dist(t, some token with < 1 revolution) + 1
        zero = [t for t in comp if moves[t] < ms[t]]
        dist = {t: 0 for t in zero}; q = deque(zero)
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in comp and y not in dist: dist[y] = dist[x] + 1; q.append(y)
        for t in comp:
            R = moves[t] // ms[t]
            if R > dist.get(t, 99) + 1: bad += 1; print("revolution bound violated", t, R, dist.get(t))
    worst_ratio = max(worst_ratio, d / sum(ms))
print("tested", tested, "violations", bad, "max run / M", round(worst_ratio, 2))
