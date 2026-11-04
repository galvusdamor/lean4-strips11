"""Exhaustive check for window deletions (one window per token) on the fully twisted K=3 chain run
found with seed 21.  Valid families are verified by simulating the shortened run."""
import sys
sys.argv = [sys.argv[0], '25000', '21']
src = open('chaintw2.py').read().split('trials = int(sys.argv[1])')[0]
exec(src)
trials = 25000
found = None
for it in range(trials):
    walks = make(); mv = simulate(walks)
    if mv is None: continue
    ok = True
    for side in 'LR':
        for j in (1, 2):
            U = tid[side + ['X', 'T1', 'T2'][j - 1]]; L = tid[side + ['T1', 'T2', 'B'][j - 1]]
            c = tid[side + 'c%de0' % j]; d = tid[side + 'c%df0' % j]
            Qp = [(U, 'e'), (c, 'a'), (L, 'p2'), (d, 'b')]; Qm = [(U, 'f'), (d, 'a'), (L, 'p'), (c, 'b')]
            if ring_cut(mv, walks, Qp) or ring_cut(mv, walks, Qm): ok = False; break
        if not ok: break
    if ok: found = (walks, mv); break
walks, mv = found
k = len(walks); N = len(mv)
print('run length', N)
# stays per token: (state, arrive index or -1, depart index or N)
stays = []
for t in range(k):
    L = []; cur = walks[t][0]; arr = -1
    for i, (tt, a, b) in enumerate(mv):
        if tt != t: continue
        L.append((a, arr, i)); arr = i
    L.append((walks[t][-1], arr, N))
    stays.append(L)
wins = [[(i, j) for i in range(len(stays[t])) for j in range(i + 1, len(stays[t])) if stays[t][i][0] == stays[t][j][0]] for t in range(k)]
def span(t, w): i, j = w; return stays[t][i][2], stays[t][j][1]   # deleted move indices [dep_i, arr_j]
def valid(W):
    dele = set()
    for t, w in W.items():
        a, b = span(t, w)
        dele |= {x for x in range(a, b + 1) if mv[x][0] == t}
    pos = [w[0] for w in walks]
    for x in range(N):
        if x in dele: continue
        t, a, b = mv[x]
        if pos[t] != a: return False
        o = twin.get((t, b))
        if o and pos[o[0]] == o[1]: return False
        pos[t] = b
    return True
nodes = 0
def dfs(W):
    global nodes
    nodes += 1
    for z, w in W.items():
        h = stays[z][w[0]][0]; o = twin.get((z, h))
        if not o: continue
        u, hs = o; a, b = span(z, w)
        E = [x for x in range(a, b + 1) if mv[x][0] == u and mv[x][2] == hs]
        if not E: continue
        if u in W:
            ua, ub = span(u, W[u])
            if all(ua <= e <= ub for e in E): continue
            return None
        for wu in wins[u]:
            ua, ub = span(u, wu)
            if all(ua <= e <= ub for e in E):
                W2 = dict(W); W2[u] = wu
                r = dfs(W2)
                if r: return r
        return None
    return W if valid(W) else None
for z in range(k):
    for w in wins[z]:
        r = dfs({z: w})
        if r: print('VALID WINDOW FAMILY', {toks[t][0]: v for t, v in r.items()}); sys.exit()
print('no valid window family; dfs nodes', nodes)
