"""Random instances + random long runs: reduce with two-block (fast) first, then top-region MTB only.
Report the max visit count R* at which top-region MTB gets stuck."""
import sys, random
from collections import Counter
from mtb import mtb
from twoblock import positions, valid, reduce_two_block
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); steps = int(sys.argv[3]); kmax = int(sys.argv[4])
def topK(run, start, twin, k):
    V = Counter((t, s) for t, s in enumerate(start))
    for (t, a, b) in run: V[(t, b)] += 1
    mx = Counter()
    for (t, s), v in V.items(): mx[t] = max(mx[t], v)
    out = []
    for th in sorted(set(mx.values()), reverse=True):
        T = {t for t in mx if mx[t] >= th}
        par = {t: t for t in T}
        def f(x):
            while par[x] != x: x = par[x]
            return x
        for (t, s), o in twin.items():
            if t in T and o[0] in T: par[f(t)] = f(o[0])
        comps = {}
        for t in T: comps.setdefault(f(t), set()).add(t)
        out.extend(comps.values())
    return max(V.values()), out
stuckR = Counter()
for tr in range(trials):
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
    for _ in range(30):
        P = [rng.randrange(m) for _ in range(k)]
        if all(not (twin.get((t, P[t])) and P[twin[(t, P[t])][0]] == twin[(t, P[t])][1]) for t in range(k)): break
    else: continue
    cur = list(P); run = []
    for i in range(steps):
        en = [(t, s) for t in range(k) for s in arcs[t][cur[t]] if not (twin.get((t, s)) and cur[twin[(t, s)][0]] == twin[(t, s)][1])]
        if not en: break
        t, s = rng.choice(en); run.append((t, cur[t], s)); cur[t] = s
    # top-region MTB only
    while True:
        R, comps = topK(run, P, twin, k)
        pos = positions(run, P); n = len(run); found = None
        for K in comps:
            for t1 in range(n):
                for t2 in range(t1 + 1, n + 1):
                    new = mtb(run, P, twin, K, t1, t2, pos)
                    if new is not None: found = new; break
                if found: break
            if found: break
        if found is None: stuckR[R] += 1; break
        run = found
print('stuck at R* histogram:', sorted(stuckR.items()))
