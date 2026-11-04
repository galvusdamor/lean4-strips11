import random, sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__))))
from mxhand import solve
from mxfl import check
rng = random.Random(int(sys.argv[1]))
best = (0, None); viol = 0; tried = 0
for it in range(int(sys.argv[2])):
    k = int(sys.argv[3]); ms = [rng.randint(3, 7) for _ in range(k)]
    arcs = [{s: [(s + 1) % m] for s in range(m)} for m in ms]
    slots = [(t, s) for t in range(k) for s in range(ms[t])]; rng.shuffle(slots)
    twin = {}; sI = set()
    while len(slots) >= 2:
        a = slots.pop(); cand = [b for b in slots if b[0] != a[0]]
        if not cand or rng.random() < 0.15: continue
        b = rng.choice(cand); slots.remove(b); twin[a] = b; twin[b] = a
        sI.add(a if rng.random() < 0.5 else b)
    for t in range(k):
        if not any((t, s) in sI for s in range(ms[t])): sI.add((t, 0))
    goal = [rng.randrange(m) for m in ms]
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if d is None: continue
    tried += 1
    b, mx = check(run)
    if b: viol += 1
    if (mx, d) > (best[0], best[1][0] if best[1] else 0): best = (mx, (d, ms, twin, sorted(sI), goal, b))
print("k=%d instances %d violations %d  best max visits %d: run=%d ms=%s violations=%d" % (k, tried, viol, best[0], best[1][0], best[1][1], best[1][5]))
