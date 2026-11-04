"""Adversarial search: maximise the max number of visits of a (token,state) in two-block-minimal runs
obtained by reducing random long runs; instances: random digraph MX (k tokens, m states each)."""
import sys, random
from collections import Counter
from twoblock import reduce_two_block, reduce_all, valid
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
    return k, m, arcs, twin
def score(inst, runs=4, steps=300):
    k, m, arcs, twin = inst; best = (0, None)
    for _ in range(runs):
        for _ in range(30):
            P = [rng.randrange(m) for _ in range(k)]
            if all(not (twin.get((t, P[t])) and P[twin[(t, P[t])][0]] == twin[(t, P[t])][1]) for t in range(k)): break
        else: return best
        cur = list(P); mv = []
        for i in range(steps):
            en = [(t, s) for t in range(k) for s in arcs[t][cur[t]] if not (twin.get((t, s)) and cur[twin[(t, s)][0]] == twin[(t, s)][1])]
            if not en: break
            t, s = rng.choice(en); mv.append((t, cur[t], s)); cur[t] = s
        red = reduce_all(mv, P, twin)
        V = Counter((t, s) for t, s in enumerate(P))
        for (t, a, b) in red: V[(t, b)] += 1
        sc = max(V.values())
        if sc > best[0]: best = (sc, (P, red))
    return best
def mutate(inst):
    k, m, arcs, twin = inst
    arcs = [{s: list(v) for s, v in a.items()} for a in arcs]; twin = dict(twin)
    r = rng.random()
    if r < 0.5:
        t = rng.randrange(k); s = rng.randrange(m); s2 = rng.randrange(m)
        if s2 != s:
            if s2 in arcs[t][s] and len(arcs[t][s]) > 1: arcs[t][s].remove(s2)
            elif s2 not in arcs[t][s]: arcs[t][s].append(s2)
    else:
        x = (rng.randrange(k), rng.randrange(m)); y = (rng.randrange(k), rng.randrange(m))
        if x[0] != y[0]:
            for z in (x, y):
                if z in twin: del twin[twin[z]]; del twin[z]
            twin[x] = y; twin[y] = x
    return (k, m, arcs, twin)
cur = rand_inst(); cs, cex = score(cur); best = (cs, cur, cex)
for it in range(iters):
    if rng.random() < 0.05: cand = rand_inst()
    else: cand = mutate(cur)
    s, ex = score(cand)
    if s >= cs: cur, cs = cand, s
    if s > best[0]: best = (s, cand, ex); print('iter', it, 'max visits', s, 'reduced run length', len(ex[1]), flush=True)
print('best max visits', best[0])
k, m, arcs, twin = best[1]; P, red = best[2]
print('k', k, 'm', m, 'arcs', arcs); print('twin', twin); print('start', P); print('run', red)
