"""Local search for doubling-chain runs (depth K, mutual top) that are twisted in every ring with
>= 2 periods.  Parameters: walk phases/orders and a priority vector for the greedy interleaving."""
import sys, random
sys.argv = [sys.argv[0], '0', sys.argv[2], sys.argv[1]] + sys.argv[3:]
exec(open('chaintwK.py').read().split('trials = int(sys.argv[1])')[0])
import copy
names = [n for n, s, a in toks]
def params_random():
    P = {}
    for side in 'LR':
        P[side + 'X'] = (rng.random() < 0.5, rng.randrange(4))
        for j in range(1, K): P[side + 'T%d' % j] = (rng.random() < 0.5, rng.randrange(6))
        for j in range(1, K + 1):
            for lobe in 'ef': P[side + 'c%d%s0' % (j, lobe)] = (False, rng.randrange(2))
    P['prio'] = [rng.random() for _ in toks]
    return P
def walks_of(P):
    W = {}
    for side in 'LR':
        o, r = P[side + 'X']
        W[side + 'X'] = rot(['p', 'e', 'p', 'f'] if o else ['p', 'f', 'p', 'e'], r) * periods[1]
        for j in range(1, K):
            o, r = P[side + 'T%d' % j]
            W[side + 'T%d' % j] = rot(['p', 'p2', 'e', 'p', 'p2', 'f'] if o else ['p', 'p2', 'f', 'p', 'p2', 'e'], r) * periods[j + 1]
        W[side + 'B'] = ['h', 'p', 'p2', 'g']
        for j in range(1, K + 1):
            for lobe in 'ef':
                W[side + 'c%d%s0' % (j, lobe)] = rot(['a', 'b'], P[side + 'c%d%s0' % (j, lobe)][1]) * periods[j]
    out = []
    for n in names:
        w = W[n]
        if not n.endswith('B'): w = w + [w[0]]
        out.append(w)
    return out
_choice = rng.choice
def score(P):
    walks = walks_of(P)
    prio = P['prio']
    rng.choice = lambda en: max(en, key=lambda t: prio[t]) if en and isinstance(en[0], int) else _choice(en)
    mv = simulate(walks)
    rng.choice = _choice
    if mv is None: return -1, None, None
    tw_n = 0
    for side in 'LR':
        for j in range(1, K):
            U = tid[side + (['X'] + ['T%d' % i for i in range(1, K)])[j - 1]]; L = tid[side + (['T%d' % i for i in range(1, K)] + ['B'])[j - 1]]
            c = tid[side + 'c%de0' % j]; d = tid[side + 'c%df0' % j]
            Qp = [(U, 'e'), (c, 'a'), (L, 'p2'), (d, 'b')]; Qm = [(U, 'f'), (d, 'a'), (L, 'p'), (c, 'b')]
            if not (ring_cut(mv, walks, Qp) or ring_cut(mv, walks, Qm)): tw_n += 1
    return tw_n, mv, walks
def mutate(P):
    Q = copy.deepcopy(P); key = rng.choice(list(Q.keys()))
    if key == 'prio': Q['prio'][rng.randrange(len(toks))] = rng.random()
    else:
        o, r = Q[key]
        if 'X' in key: Q[key] = (rng.random() < 0.5, rng.randrange(4))
        elif 'T' in key: Q[key] = (rng.random() < 0.5, rng.randrange(6))
        else: Q[key] = (o, 1 - r)
    return Q
target = 2 * (K - 1); best = -2
for restart in range(int(sys.argv[4]) if len(sys.argv) > 4 else 200):
    P = params_random(); s, mv, w = score(P)
    for it in range(400):
        Q = mutate(P); s2, mv2, w2 = score(Q)
        if s2 >= s: P, s, mv, w = Q, s2, mv2, w2
        if s == target: break
    if s > best: best = s; print('restart', restart, 'twisted rings', s, 'of', target, flush=True)
    if s == target:
        print('FULLY TWISTED run length', len(mv), 'walk lengths', [len(x) - 1 for x in w]); break
