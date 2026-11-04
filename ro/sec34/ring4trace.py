"""Single traces of the isolated 4-ring: fixed walks AND fixed first user per lock, strict
alternation enforced.  For each live trace report which closed configurations are cuts."""
import itertools
from collections import deque
twin = {(0, 'p'): (1, 'a'), (1, 'a'): (0, 'p'), (0, 'p2'): (2, 'a'), (2, 'a'): (0, 'p2'),
        (3, 'e'): (1, 'b'), (1, 'b'): (3, 'e'), (3, 'f'): (2, 'b'), (2, 'b'): (3, 'f')}
locks = {}
for (t, s), (u, s2) in twin.items(): locks[(t, s)] = frozenset([(t, s), (u, s2)])
Qp, Qm = ('p2', 'a', 'b', 'e'), ('p', 'b', 'a', 'f')
def explore(walks, first):
    k = len(walks)
    # last user per lock: initialised to the non-first user, so the first user must go first
    LK = sorted(set(locks.values()), key=str)
    init_last = tuple(first[l] for l in LK)  # first[l] = the token that must NOT go first
    start = ((0,) * k, init_last)
    # a token at its start state already "uses" that lock
    I0, last0 = start
    last0 = list(last0)
    for t in range(k):
        s = walks[t][0]
        if (t, s) in locks: last0[LK.index(locks[(t, s)])] = t
    start = (I0, tuple(last0))
    seen = {start}; q = deque([start]); hit = set()
    def conf(I): return tuple(walks[t][I[t]] for t in range(k))
    while q:
        I, last = q.popleft(); P = conf(I)
        if P in (Qp, Qm): hit.add(P)
        for t in range(k):
            if I[t] + 1 >= len(walks[t]): continue
            s = walks[t][I[t] + 1]
            o = twin.get((t, s))
            nl = last
            if o is not None:
                if P[o[0]] == o[1]: continue
                li = LK.index(locks[(t, s)])
                if last[li] == t: continue  # strict alternation
                nl = last[:li] + (t,) + last[li + 1:]
            J = (I[:t] + (I[t] + 1,) + I[t + 1:], nl)
            if J not in seen: seen.add(J); q.append(J)
    end = tuple(len(w) - 1 for w in walks)
    return any(I == end for I, _ in seen), hit
N = 3
LK = sorted(set(locks.values()), key=str)
owners = [sorted(t for t, s in l) for l in LK]
P0 = ('d', 'a', 'a', 'u')
for ys in itertools.product('ab', repeat=2):
  for ls in ('d', 'p', 'p2'):
    P0 = (ls, ys[0], ys[1], 'u')
    if any(twin.get((t, P0[t])) is not None and P0[twin[(t, P0[t])][0]] == twin[(t, P0[t])][1] for t in range(4)): continue
    for order in ('ef', 'fe'):
        Lw = {'d': ['d', 'p', 'p2'], 'p': ['p', 'p2', 'd'], 'p2': ['p2', 'd', 'p']}[ls] * N + [ls]
        Yw = [ys[0], 'b' if ys[0] == 'a' else 'a'] * N + [ys[0]]
        Ypw = [ys[1], 'b' if ys[1] == 'a' else 'a'] * N + [ys[1]]
        Uw = ['u', order[0], 'u', order[1]] * N + ['u']
        res = []
        for ch in itertools.product((0, 1), repeat=len(LK)):
            first = {l: owners[i][ch[i]] for i, l in enumerate(LK)}
            fin, hit = explore([Lw, Yw, Ypw, Uw], first)
            if fin: res.append((ch, sorted(hit)))
        print(P0, order, [(c, len(h)) for c, h in res])
