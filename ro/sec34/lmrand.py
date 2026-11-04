"""LM sanity check: random FE-MX instances, random long valid runs (random walks), reduce by
rescheduled single-token lap deletions; compare the local minimum with the exact shortest run."""
import sys, random, subprocess
from mutual import instance
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); steps = int(sys.argv[3])
FE = {'p': ['p2'], 'p2': ['e', 'f'], 'e': ['p'], 'f': ['p']}
worst = (0, None)
for tr in range(trials):
    k = rng.randint(3, 6)
    toks = [('T%d' % i, list(FE), FE) for i in range(k)]
    slots = [(t, s) for t in range(k) for s in FE]; rng.shuffle(slots); tw = []; used = set()
    for a in slots:
        if a in used: continue
        cand = [b for b in slots if b[0] != a[0] and b not in used and b != a]
        if not cand or rng.random() < 0.15: continue
        b = rng.choice(cand); used |= {a, b}; tw.append((a, b))
    twin = {}
    for a, b in tw: twin[a] = b; twin[b] = a
    # random valid start
    for _ in range(50):
        P = [rng.choice(list(FE)) for _ in range(k)]
        if all(not (twin.get((t, P[t])) and P[twin[(t, P[t])][0]] == twin[(t, P[t])][1]) for t in range(k)): break
    else: continue
    W = [[P[t]] for t in range(k)]; times = [[-1] for _ in range(k)]
    cur = list(P)
    for i in range(steps):
        en = [(t, s) for t in range(k) for s in FE[cur[t]] if not (twin.get((t, s)) and cur[twin[(t, s)][0]] == twin[(t, s)][1])]
        if not en: break
        t, s = rng.choice(en); cur[t] = s; W[t].append(s); times[t].append(len(times[t]) and i)
    WW = [list(zip(W[t], [-1] + [x for x in times[t][1:]])) for t in range(k)]
    gid = {}
    for t in range(k):
        for st in FE: gid[(t, st)] = len(gid)
    Sg = len(gid); ownr = [0] * Sg; twg = [-1] * Sg
    for (t, st), g in gid.items():
        ownr[g] = t; o = twin.get((t, st))
        if o: twg[g] = gid[o]
    def schedulable(W):
        if max(len(w) for w in W) > 250: return False
        inp = ['%d %d' % (k, Sg), ' '.join(map(str, ownr)), ' '.join(map(str, twg))]
        for t in range(k): inp.append(' '.join([str(len(W[t]))] + [str(gid[(t, x)]) for x, _ in W[t]]))
        for t in range(k): inp.append(' '.join('%.1f' % tm for _, tm in W[t]))
        out = subprocess.run(['./sched3'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
        return out[0] == '1'
    if not schedulable(WW): print('warning: original not schedulable'); continue
    while True:
        best = None
        for t in rng.sample(range(k), k):
            w = WW[t]
            for i in range(len(w)):
                for j in range(len(w) - 1, i, -1):
                    if w[i][0] != w[j][0]: continue
                    W2 = list(WW); W2[t] = w[:i + 1] + w[j + 1:]
                    if schedulable(W2): best = W2; break
                if best: break
            if best: break
        if not best: break
        WW = best
    L = sum(len(w) - 1 for w in WW)
    inp = instance(toks, tw, {(t, P[t]) for t in range(k)}) + ' '.join(str(list(FE).index(cur[t])) for t in range(k)) + '\n'
    d = int(subprocess.run(['./mxbfs2'], input=inp, capture_output=True, text=True).stdout.strip())
    print('k', k, 'random run', sum(len(w) - 1 for w in W), 'lap-minimal', L, 'shortest', d, flush=True)
    if L - d > worst[0]: worst = (L - d, (k, L, d))
print('worst excess', worst)
