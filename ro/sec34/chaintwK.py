"""Mutual-top chain, K=3, m=1.  Build periodic doubling walks (R1: 4 periods, R2: 2, R3: 1) with random
phases and first users; simulate (marked graph: greedy completes iff live); test closed-configuration
cuts in every ring; for runs twisted in all rings with >= 2 periods, compare with exact BFS shortest."""
import sys, random, subprocess
from mutual import build, instance
K, m = int(sys.argv[3]), 1
toks, tw = build(K, m)
tid = {n: i for i, (n, s, a) in enumerate(toks)}
twin = {}
for a, b in tw: twin[a] = b; twin[b] = a
rng = random.Random(int(sys.argv[2]))
periods = {j: 2 ** (K - j) for j in range(1, K + 1)}
def rot(p, r): return p[r:] + p[:r]
def make():
    W = {}
    for side in 'LR':
        o = rng.random() < 0.5
        W[side + 'X'] = rot(['p', 'e', 'p', 'f'] if o else ['p', 'f', 'p', 'e'], rng.randrange(4)) * periods[1]
        for j, name in [(j, side + 'T%d' % j) for j in range(1, K)]:
            o = rng.random() < 0.5
            pat = ['p', 'p2', 'e', 'p', 'p2', 'f'] if o else ['p', 'p2', 'f', 'p', 'p2', 'e']
            W[name] = rot(pat, rng.randrange(6)) * periods[j + 1]
        W[side + 'B'] = ['h', 'p', 'p2', 'g']
        for j in range(1, K + 1):
            for lobe in 'ef':
                W[side + 'c%d%s0' % (j, lobe)] = rot(['a', 'b'], rng.randrange(2)) * periods[j]
    walks = []
    for n, s, a in toks:
        w = W[n]
        if not n.endswith('B'): w = w + [w[0]]
        walks.append(w)
    return walks
def simulate(walks):
    k = len(walks); I = [0] * k
    start = [w[0] for w in walks]
    for t in range(k):
        o = twin.get((t, start[t]))
        if o and start[o[0]] == o[1]: return None
    lockof = {}
    for a, b in tw: lockof[a] = lockof[b] = tuple(sorted((a, b)))
    first = {}
    for l in set(lockof.values()):
        st = [x[0] for x in l if start[x[0]] == x[1]]
        first[l] = st[0] if st else None
    cnt = {}
    for t in range(k): cnt[(t, start[t])] = 1
    moves = []
    while True:
        en = []
        for t in range(k):
            if I[t] + 1 >= len(walks[t]): continue
            s = walks[t][I[t] + 1]; o = twin.get((t, s))
            if o:
                if walks[o[0]][I[o[0]]] == o[1]: continue
                l = lockof[(t, s)]; ct = cnt.get((t, s), 0); cu = cnt.get(o, 0)
                f = first[l]
                if f is None: f = t
                if not ((f == t and ct == cu) or (f == o[0] and cu == ct + 1)): continue
            en.append(t)
        if not en: break
        t = rng.choice(en); I[t] += 1; s = walks[t][I[t]]
        cnt[(t, s)] = cnt.get((t, s), 0) + 1
        if (t, s) in lockof and first[lockof[(t, s)]] is None: first[lockof[(t, s)]] = t
        moves.append((t, walks[t][I[t] - 1], s))
    if any(I[t] != len(walks[t]) - 1 for t in range(k)): return None
    return moves
def ring_cut(moves, walks, ring):
    """ring: list of (token, state) Q positions.  Is there a cut with all simultaneously?"""
    k = len(walks); n = len(moves)
    # causal predecessors: same token; lock alternation (departure of previous stay -> entry of next)
    pred = [set() for _ in range(n)]
    lastmove = {}; lockhist = {}
    pos = [w[0] for w in walks]
    lockof = {}
    for a, b in tw: lockof[a] = lockof[b] = tuple(sorted((a, b)))
    lastdep = {}  # lock -> index of last departure from it
    for i, (t, a, b) in enumerate(moves):
        if t in lastmove: pred[i].add(lastmove[t])
        if (t, b) in lockof:
            l = lockof[(t, b)]
            if l in lastdep: pred[i].add(lastdep[l])
        if (t, a) in lockof: lastdep[lockof[(t, a)]] = i
        lastmove[t] = i
    anc = []
    for i in range(n):
        s = set()
        for p in pred[i]: s |= anc[p]; s.add(p)
        anc.append(s)
    # stays: for token t at state s: list of (entry index or -1, departure index or n)
    stays = {}
    for (t, s) in ring:
        L = []; cur = walks[t][0]; ent = -1
        for i, (tt, a, b) in enumerate(moves):
            if tt != t: continue
            if a == s: L.append((ent, i))
            ent = i
        if walks[t][-1] == s: L.append((ent, n))
        stays[(t, s)] = L
    import itertools
    keys = list(ring)
    for combo in itertools.product(*[stays[x] for x in keys]):
        ok = True
        for (e1, d1) in combo:
            if d1 == n: continue
            for (e2, d2) in combo:
                if e2 >= 0 and (d1 == e2 or d1 in anc[e2]): ok = False; break
            if not ok: break
        if ok: return True
    return False
trials = int(sys.argv[1]); live = 0; tw_all = 0
for it in range(trials):
    walks = make()
    mv = simulate(walks)
    if mv is None: continue
    live += 1
    twisted = True
    for side in 'LR':
        for j in range(1, K):
            U = tid[side + (['X'] + ['T%d' % i for i in range(1, K)])[j - 1]]; L = tid[side + (['T%d' % i for i in range(1, K)] + ['B'])[j - 1]]
            c = tid[side + 'c%de0' % j]; d = tid[side + 'c%df0' % j]
            Qp = [(U, 'e'), (c, 'a'), (L, 'p2'), (d, 'b')]; Qm = [(U, 'f'), (d, 'a'), (L, 'p'), (c, 'b')]
            if ring_cut(mv, walks, Qp) or ring_cut(mv, walks, Qm): twisted = False; break
        if not twisted: break
    if not twisted: continue
    tw_all += 1
    start = {(t, walks[t][0]) for t in range(len(walks))}
    inp = instance(toks, tw, start) + ' '.join(str(toks[t][1].index(walks[t][-1])) for t in range(len(walks))) + '\n'
    d = subprocess.run(['./mxbfs2'], input=inp, capture_output=True, text=True).stdout.strip() if K <= 3 else 'skipped'
    print('twisted run length', len(mv), 'BFS shortest', d, flush=True)
print('live', live, 'twisted everywhere', tw_all)
