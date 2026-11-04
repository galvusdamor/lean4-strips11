"""Ring with m cycle tokens on each side: L=D_{i-1} (d->p->p2->d), U=D_i (u->e|f->u),
left chain Y_1..Y_m (a<->b) from e down to p, right chain from f down to p2.
Enumerate start configs, D_i lobe order, first user per lock; for live single traces report the
number of closed configurations (Q+/Q-) that are cuts."""
import itertools, sys
from collections import deque
m = int(sys.argv[1]); N = int(sys.argv[2])
# tokens: 0 = L, 1..m = left chain (1 next to U), m+1..2m = right chain, 2m+1 = U
k = 2 * m + 2; U = k - 1
twin = {}
def pair(a, b): twin[a] = b; twin[b] = a
for side, first_tok, low in ((0, 1, 'p'), (1, m + 1, 'p2')):
    chain = list(range(first_tok, first_tok + m))
    pair((U, 'e' if side == 0 else 'f'), (chain[0], 'b'))
    for x, y in zip(chain, chain[1:]): pair((x, 'a'), (y, 'b'))
    pair((chain[-1], 'a'), (0, low))
locks = {}
for a, b in twin.items(): locks[a] = frozenset([a, b])
LK = sorted(set(locks.values()), key=str)
li = {l: i for i, l in enumerate(LK)}
owners = [sorted(t for t, s in l) for l in LK]
# closed configs: every token holds the lock toward its successor in one orientation
def closed(P):
    f = []
    for t in range(k):
        o = twin.get((t, P[t]))
        if o is None: return False
        f.append(o[0])
    # closed iff f is a permutation forming one cycle through all tokens, or any f-cycle
    seen = set(); x = 0
    for _ in range(k + 1): x = f[x]
    cyc = set(); y = x
    while True:
        cyc.add(y); y = f[y]
        if y == x: break
    return len(cyc) >= 3
def explore(walks, first):
    I0 = (0,) * k
    last = [first[i] for i in range(len(LK))]
    for t in range(k):
        s = walks[t][0]
        if (t, s) in locks: last[li[locks[(t, s)]]] = t
    start = (I0, tuple(last))
    seen = {start}; q = deque([start]); hit = 0
    while q:
        I, last = q.popleft(); P = tuple(walks[t][I[t]] for t in range(k))
        if all(twin.get((t, P[t])) for t in range(k)) and closed(P): hit += 1
        for t in range(k):
            if I[t] + 1 >= len(walks[t]): continue
            s = walks[t][I[t] + 1]; o = twin.get((t, s)); nl = last
            if o is not None:
                if P[o[0]] == o[1]: continue
                j = li[locks[(t, s)]]
                if last[j] == t: continue
                nl = last[:j] + (t,) + last[j + 1:]
            J = (I[:t] + (I[t] + 1,) + I[t + 1:], nl)
            if J not in seen: seen.add(J); q.append(J)
    end = tuple(len(w) - 1 for w in walks)
    return any(I == end for I, _ in seen), hit
def valid(P): return all(twin.get((t, P[t])) is None or P[twin[(t, P[t])][0]] != twin[(t, P[t])][1] for t in range(k))
robust = 0
for ls in ('d', 'p', 'p2'):
  for ys in itertools.product('ab', repeat=2 * m):
    P0 = (ls,) + ys + ('u',)
    if not valid(P0): continue
    summary = {}
    for order in ('ef', 'fe'):
        Lw = {'d': ['d', 'p', 'p2'], 'p': ['p', 'p2', 'd'], 'p2': ['p2', 'd', 'p']}[ls] * N + [ls]
        cw = [[y, 'b' if y == 'a' else 'a'] * N + [y] for y in ys]
        Uw = ['u', order[0], 'u', order[1]] * N + ['u']
        walks = [Lw] + cw + [Uw]
        res = set()
        for ch in itertools.product((0, 1), repeat=len(LK)):
            first = [owners[i][c] for i, c in enumerate(ch)]
            fin, hit = explore(walks, first)
            if fin: res.add(hit > 0)
        summary[order] = res
    if summary['ef'] | summary['fe'] and True not in (summary['ef'] | summary['fe']):
        robust += 1; print('ROBUSTLY TWISTED start', P0, summary)
    elif summary['ef'] | summary['fe']:
        pass
print('m', m, 'robustly twisted starts:', robust)
