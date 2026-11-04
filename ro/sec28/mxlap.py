"""LapStar on MX runs (HANDOFF.md section 30): random cycle-MX (or general MX with random digraphs),
shortest run from mxhand.solve.  Variables: a twin pair is one variable, an unpaired state its own.
Events: token moves; causally dependent if they share a variable.  Novelty: first departure of a
token from a state.  LapStar for consecutive departures a < g of token t from state s: a novelty
event in past(g) minus past(a-), a- = last event on var(s) before a.
Usage (from the project dir): python3 ro/sec28/mxlap.py <seed> <instances> [cycle|general] [kmax] [mmax]"""
import random, sys
sys.path.insert(0, '.')
from collections import Counter
from mxhand import solve
seed, K = int(sys.argv[1]), int(sys.argv[2])
mode = sys.argv[3] if len(sys.argv) > 3 else 'cycle'
kmax = int(sys.argv[4]) if len(sys.argv) > 4 else 5
mmax = int(sys.argv[5]) if len(sys.argv) > 5 else 6
rng = random.Random(seed); res = Counter(); maxrev = 0
for it in range(K):
    k = rng.randint(2, kmax); ms = [rng.randint(2, mmax) for _ in range(k)]
    if mode == 'cycle':
        arcs = [{s: [(s + 1) % m] for s in range(m)} for m in ms]
    else:
        arcs = [{s: sorted(set(rng.sample(range(m), rng.randint(1, min(2, m))) ) - {s}) or [(s + 1) % m] for s in range(m)} for m in ms]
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
    if d is None or d < 3: continue
    var = {}
    for t in range(k):
        for s in range(ms[t]):
            if (t, s) in var: continue
            var[(t, s)] = len(var)
            if (t, s) in twin: var[twin[(t, s)]] = var[(t, s)]
    ev = []
    for i in range(1, len(run)):
        for t in range(k):
            if run[i][t] != run[i - 1][t]: ev.append((t, run[i - 1][t], run[i][t]))
    m = len(ev); below = [0] * m; lastv = {}
    for j, (t, s, s2) in enumerate(ev):
        b = 1 << j
        for v in {var[(t, s)], var[(t, s2)]}:
            if v in lastv: b |= below[lastv[v]]
            lastv[v] = j
        below[j] = b
    seen = set(); nov = set()
    for j, (t, s, s2) in enumerate(ev):
        if (t, s) not in seen: nov.add(j); seen.add((t, s))
    for t in range(k): maxrev = max(maxrev, sum(1 for e in ev if e[0] == t) // ms[t])
    last = {}
    for g, (t, s, s2) in enumerate(ev):
        if (t, s) in last:
            a = last[(t, s)]
            prev = [j for j in range(a) if var[(ev[j][0], ev[j][1])] == var[(t, s)] or var[(ev[j][0], ev[j][2])] == var[(t, s)]]
            base = below[prev[-1]] if prev else 0
            w = sum(1 for f in nov if (below[g] >> f) & 1 and not (base >> f) & 1)
            res['LapStar ' + ('ok' if w else 'FAIL')] += 1
            if not w: print('VIOLATION', ms, arcs, twin, sorted(sI), goal, 'run', run, 'pair', a, g); sys.stdout.flush()
        last[(t, s)] = g
print(mode, 'instances', K, dict(res), 'max revolutions of a token', maxrev)
