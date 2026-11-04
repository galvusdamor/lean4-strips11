"""Isolated 4-ring: L = D_{i-1} (down -> p -> p2 -> down), Y (a <-> b), Y' (a <-> b),
U = D_i (up -> e -> up, up -> f -> up).  Locks: p~Ya, p2~Y'a, e~Yb, f~Y'b.
Which configurations lie on periodic regimes (every token advances) that avoid the closed
configurations Q+ = (p2, a, b, e) and Q- = (p, b, a, f)?"""
import itertools
L = {'d': ['p'], 'p': ['p2'], 'p2': ['d']}
Y = {'a': ['b'], 'b': ['a']}
U = {'u': ['e', 'f'], 'e': ['u'], 'f': ['u']}
toks = [L, Y, Y, U]
twin = {(0, 'p'): (1, 'a'), (1, 'a'): (0, 'p'), (0, 'p2'): (2, 'a'), (2, 'a'): (0, 'p2'),
        (3, 'e'): (1, 'b'), (1, 'b'): (3, 'e'), (3, 'f'): (2, 'b'), (2, 'b'): (3, 'f')}
def ok(P): return all(twin.get((t, P[t])) is None or P[twin[(t, P[t])][0]] != twin[(t, P[t])][1] for t in range(4))
confs = [P for P in itertools.product(*[list(x) for x in toks]) if ok(P)]
Qp, Qm = ('p2', 'a', 'b', 'e'), ('p', 'b', 'a', 'f')
print(len(confs), 'configs; Q+ valid', ok(Qp), 'Q- valid', ok(Qm))
def succ(P, banned):
    for t in range(4):
        for s in toks[t][P[t]]:
            T = P[:t] + (s,) + P[t + 1:]
            if ok(T) and T not in banned: yield t, s, T
# strongly connected components of the graph without Q+/Q-
banned = {Qp, Qm}
nodes = [P for P in confs if P not in banned]
import sys
sys.setrecursionlimit(10000)
idx, low, st, on, comps, c = {}, {}, [], set(), [], [0]
def dfs(v):
    idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
    for _, _, w in succ(v, banned):
        if w not in idx: dfs(w); low[v] = min(low[v], low[w])
        elif w in on: low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = st.pop(); on.discard(w); comp.append(w)
            if w == v: break
        comps.append(comp)
for v in nodes:
    if v not in idx: dfs(v)
for comp in comps:
    if len(comp) < 2: continue
    S = set(comp)
    movers = {t for v in comp for t, s, w in succ(v, banned) if w in S}
    lobes = {s for v in comp for t, s, w in succ(v, banned) if w in S and t == 3}
    print('SCC size', len(comp), 'movers', sorted(movers), 'D_i lobes used', sorted(lobes))
    for v in sorted(comp): print('   ', v)
