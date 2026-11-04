"""Doubling ladder: two doublers X_j, Y_j per level, so no doubler is a cut vertex.  Ring j (between
level j lobes and level j+1 P) is an 8-cycle: X_j.e-c1-L1.p, L1.p2-c3-Y_j.e, Y_j.f-c4-L2.p2, L2.p-c2-X_j.f
with L1 = X_{j+1}, L2 = Y_{j+1} (bottoms B, B' at level K).  Top: X_0.p ~ Y_0.p, X_0.p2 ~ Y_0.p2.
Local search for live periodic doubling runs, then rescheduled single-token lap deletions."""
import sys, random, copy, subprocess
from mutual import instance
K = int(sys.argv[1]); seed = int(sys.argv[2]); rng = random.Random(seed)
toks, tw = [], []
def tok(name, arcs): toks.append((name, list(arcs), arcs)); return len(toks) - 1
FE = lambda: {'p': ['p2'], 'p2': ['e', 'f'], 'e': ['p'], 'f': ['p']}
TOP = lambda: {'p': ['e', 'f'], 'e': ['p'], 'f': ['p']}
X = [tok('X%d' % j, TOP() if j == 0 else FE()) for j in range(K)]; Y = [tok('Y%d' % j, TOP() if j == 0 else FE()) for j in range(K)]
Bx = tok('B', {'h': ['p'], 'p': ['p2'], 'p2': ['g'], 'g': []}); By = tok("B'", {'h': ['p'], 'p': ['p2'], 'p2': ['g'], 'g': []})
X.append(Bx); Y.append(By)
chains = {}
for j in range(K):
    L1, L2 = X[j + 1], Y[j + 1]
    for nm, (u, us), (l, ls) in (('c1', (X[j], 'e'), (L1, 'p')), ('c3', (Y[j], 'e'), (L1, 'p2')),
                                  ('c4', (Y[j], 'f'), (L2, 'p2')), ('c2', (X[j], 'f'), (L2, 'p'))):
        c = tok('%s_%d' % (nm, j), {'a': ['b'], 'b': ['a']}); chains[(nm, j)] = c
        tw.append(((u, us), (c, 'b'))); tw.append(((c, 'a'), (l, ls)))
tw.append(((X[0], 'p'), (Y[0], 'p')))
twin = {}
for a, b in tw: twin[a] = b; twin[b] = a
lockof = {}
for a, b in tw: lockof[a] = lockof[b] = tuple(sorted((a, b)))
k = len(toks)
n = [2 ** (K - 1 - j) for j in range(K)]   # periods of ring j
def rot(p, r): return p[r:] + p[:r]
def params_random():
    P = {}
    for j in range(K):
        for D in (X[j], Y[j]): P[D] = (rng.random() < 0.5, rng.randrange(6))
    for c in chains.values(): P[c] = (False, rng.randrange(2))
    P['prio'] = [rng.random() for _ in range(k)]
    return P
def walks_of(P):
    W = [None] * k
    for j in range(K):
        for D in (X[j], Y[j]):
            o, r = P[D]
            pat = (['p', 'p2', 'e', 'p', 'p2', 'f'] if o else ['p', 'p2', 'f', 'p', 'p2', 'e']) if j else (['p', 'e', 'p', 'f'] if o else ['p', 'f', 'p', 'e'])
            W[D] = rot(pat, r % len(pat)) * n[j]
    for (nm, j), c in chains.items(): W[c] = rot(['a', 'b'], P[c][1]) * n[j]
    for t in range(k):
        if W[t] is not None: W[t] = W[t] + [W[t][0]]
    W[Bx] = ['h', 'p', 'p2', 'g']; W[By] = ['h', 'p', 'p2', 'g']
    return W
def simulate(walks, prio):
    I = [0] * k; start = [w[0] for w in walks]
    for t in range(k):
        o = twin.get((t, start[t]))
        if o and start[o[0]] == o[1]: return None
    first = {}
    for l in set(lockof.values()):
        st = [x[0] for x in l if start[x[0]] == x[1]]
        first[l] = st[0] if st else None
    cnt = {(t, start[t]): 1 for t in range(k)}; moves = []
    while True:
        en = []
        for t in range(k):
            if I[t] + 1 >= len(walks[t]): continue
            s = walks[t][I[t] + 1]; o = twin.get((t, s))
            if o:
                if walks[o[0]][I[o[0]]] == o[1]: continue
                l = lockof[(t, s)]; ct = cnt.get((t, s), 0); cu = cnt.get(o, 0); f = first[l]
                if f is None: f = t
                if not ((f == t and ct == cu) or (f == o[0] and cu == ct + 1)): continue
            en.append(t)
        if not en: break
        t = max(en, key=lambda x: prio[x]); I[t] += 1; s = walks[t][I[t]]
        cnt[(t, s)] = cnt.get((t, s), 0) + 1
        if (t, s) in lockof and first[lockof[(t, s)]] is None: first[lockof[(t, s)]] = t
        moves.append((t, walks[t][I[t] - 1], s))
    if any(I[t] != len(walks[t]) - 1 for t in range(k)): return None
    return moves
def progress(walks, prio):
    mv = simulate(walks, prio)
    return (len(mv), mv) if mv else (-1, None)
def mutate(P):
    Q = copy.deepcopy(P); key = rng.choice(list(Q.keys()))
    if key == 'prio': Q['prio'][rng.randrange(k)] = rng.random()
    elif key in chains.values(): Q[key] = (False, 1 - Q[key][1])
    else: Q[key] = (rng.random() < 0.5, rng.randrange(6))
    return Q
found = None
for restart in range(int(sys.argv[3])):
    P = params_random(); W = walks_of(P); L, mv = progress(W, P['prio'])
    for it in range(300):
        if mv: break
        Q = mutate(P); W2 = walks_of(Q); L2, mv2 = progress(W2, Q['prio'])
        # accept if not worse in number of completed tokens (proxy: try random walk)
        P, W, L, mv = (Q, W2, L2, mv2) if rng.random() < 0.5 or mv2 else (P, W, L, mv)
    if mv: found = (W, mv); break
if not found: print('no live periodic run found'); sys.exit()
W, mv = found
print('K', K, 'tokens', k, 'live periodic run length', len(mv), flush=True)
start = {(t, W[t][0]) for t in range(k)}
if K <= 2:
    inp = instance(toks, tw, start) + ' '.join(str(toks[t][1].index(W[t][-1])) for t in range(k)) + '\n'
    print('BFS shortest', subprocess.run(['./mxbfs2'], input=inp, capture_output=True, text=True).stdout.strip(), flush=True)
times = [[-1] for _ in range(k)]
for i, (t, a, b) in enumerate(mv): times[t].append(i)
WW = [list(zip(W[t], times[t])) for t in range(k)]
gid = {}
for t, (nm, sts, a) in enumerate(toks):
    for st in sts: gid[(t, st)] = len(gid)
Sg = len(gid); ownr = [0] * Sg; twg = [-1] * Sg
for (t, st), g in gid.items():
    ownr[g] = t
    o = twin.get((t, st))
    if o: twg[g] = gid[o]
def schedulable(W):
    inp = ['%d %d' % (k, Sg), ' '.join(map(str, ownr)), ' '.join(map(str, twg))]
    for t in range(k): inp.append(' '.join([str(len(W[t]))] + [str(gid[(t, x)]) for x, _ in W[t]]))
    for t in range(k): inp.append(' '.join('%.1f' % tm for _, tm in W[t]))
    out = subprocess.run(['./sched3'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
    return out[0] == '1'
def total(W): return sum(len(w) - 1 for w in W)
assert schedulable(WW)
while True:
    best = None
    for t in range(k):
        w = WW[t]
        for i in range(len(w)):
            for j in range(len(w) - 1, i, -1):
                if w[i][0] != w[j][0]: continue
                W2 = list(WW); W2[t] = w[:i + 1] + w[j + 1:]
                if schedulable(W2): best = (W2, toks[t][0], j - i); break
            if best: break
        if best: break
    if not best: break
    WW = best[0]; print('delete', best[1], best[2], '->', total(WW), flush=True)
print('final length', total(WW))
for t in range(k): print('%-6s' % toks[t][0], ' '.join(x for x, _ in WW[t]))
