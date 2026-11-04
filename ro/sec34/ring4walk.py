"""Fixed walks on the isolated 4-ring; explore all linearisations (index tuples) under MX rules.
Report: can all walks finish, and is a closed configuration Q+/Q- ever a reachable cut?"""
import itertools
from collections import deque
twin = {(0, 'p'): (1, 'a'), (1, 'a'): (0, 'p'), (0, 'p2'): (2, 'a'), (2, 'a'): (0, 'p2'),
        (3, 'e'): (1, 'b'), (1, 'b'): (3, 'e'), (3, 'f'): (2, 'b'), (2, 'b'): (3, 'f')}
Qp, Qm = ('p2', 'a', 'b', 'e'), ('p', 'b', 'a', 'f')
def explore(walks):
    k = len(walks)
    start = (0,) * k
    def conf(I): return tuple(walks[t][I[t]] for t in range(k))
    seen = {start}; q = deque([start]); hitQ = set()
    while q:
        I = q.popleft(); P = conf(I)
        if P in (Qp, Qm): hitQ.add(P)
        for t in range(k):
            if I[t] + 1 < len(walks[t]):
                s = walks[t][I[t] + 1]; o = twin.get((t, s))
                if o is not None and P[o[0]] == o[1]: continue
                J = I[:t] + (I[t] + 1,) + I[t + 1:]
                if J not in seen: seen.add(J); q.append(J)
    end = tuple(len(w) - 1 for w in walks)
    return end in seen, hitQ, len(seen)
N = 4
for ys in itertools.product('ab', repeat=2):
  for ls in ('d', 'p', 'p2'):
    for order in ('ef', 'fe'):
      for us in ('u',):
        Lw = {'d': ['d', 'p', 'p2'], 'p': ['p', 'p2', 'd'], 'p2': ['p2', 'd', 'p']}[ls] * N + [ls]
        Yw = [ys[0], 'b' if ys[0] == 'a' else 'a'] * N + [ys[0]]
        Ypw = [ys[1], 'b' if ys[1] == 'a' else 'a'] * N + [ys[1]]
        Uw = ['u', order[0], 'u', order[1]] * N + ['u']
        P0 = (ls, ys[0], ys[1], 'u')
        if any(twin.get((t, P0[t])) is not None and P0[twin[(t, P0[t])][0]] == twin[(t, P0[t])][1] for t in range(4)): continue
        fin, hit, n = explore([Lw, Yw, Ypw, Uw])
        print('start', P0, 'D_i order', order, 'finishes', fin, 'closed cuts', sorted(hit), 'states', n)
