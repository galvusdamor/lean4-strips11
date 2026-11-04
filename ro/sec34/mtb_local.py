"""For random runs with a (token,state) visited >= 4 times: is there an MTB shortcut whose interval
lies inside the window [v1, v4] of four consecutive visits, with K a small set (subsets of size <= 2
of the tokens moving in the window, plus the window's 'returners')?  Report statistics."""
import sys, random, itertools
from collections import Counter
from mtb import mtb
from twoblock import positions, valid
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); steps = int(sys.argv[3]); kmax = int(sys.argv[4])
res = Counter(); kinds = Counter()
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
    pos = positions(run, P)
    # entries per (token,state)
    ent = {}
    for i, (t, a, b) in enumerate(run): ent.setdefault((t, b), []).append(i)
    for (X, h), lst in ent.items():
        if len(lst) < 4: continue
        for q in range(len(lst) - 3):
            v1, v4 = lst[q], lst[q + 3]
            movers = sorted({run[i][0] for i in range(v1, v4 + 1)})
            found = None
            cands = [frozenset([x]) for x in movers] + [frozenset(c) for c in itertools.combinations(movers, 2)]
            for K in cands:
                for t1 in range(v1, v4 + 1):
                    for t2 in range(t1 + 1, v4 + 2):
                        if mtb(run, P, twin, set(K), t1, t2, pos) is not None: found = (K, t1, t2); break
                    if found: break
                if found: break
            res['found' if found else 'none'] += 1
            if found: kinds[(len(found[0]), X in found[0])] += 1
            break   # one window per (token,state)
print('windows with a local small-K shortcut:', dict(res)); print('(|K|, contains X):', dict(kinds))
