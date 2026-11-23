import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'sec51'))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'sec50'))
from tok import tokens
from collections import Counter

def longest_path(k, edges):
    adj = {i: set() for i in range(k)}
    for (z, w) in edges: adj[z].add(w)   # z <- w : arc z->w
    state = {}; memo = {}; cyc = [False]
    def dfs(u):
        if u in memo: return memo[u]
        if state.get(u) == 1: cyc[0] = True; return 0
        state[u] = 1; b = 0
        for x in adj[u]: b = max(b, 1 + dfs(x))
        state[u] = 2; memo[u] = b; return b
    L = max((dfs(u) for u in range(k)), default=0)
    if not cyc[0]: return L, False
    best = [0]; import itertools
    cnt = [0]
    def sp(u, seen, d):
        cnt[0] += 1
        if cnt[0] > 2000000: return
        best[0] = max(best[0], d)
        for x in adj[u]:
            if x not in seen: seen.add(x); sp(x, seen, d + 1); seen.discard(x)
    for u in range(k): sp(u, {u}, 0)
    return best[0], True

def analyse(n, acts, plan, goal):
    T = tokens(n, acts, plan, goal); walks = T['walks']; k = len(walks)
    spl = {}
    for t, i in T['splits']: spl.setdefault(t, []).append(i)
    occ = {}   # lit -> (tok, a, d, visitindex of var)
    vidx = {}
    for t, w in enumerate(walks):
        c = Counter()
        for pos, (lit, a, d) in enumerate(w):
            c[lit[0]] += 1; vidx[(t, pos)] = c[lit[0]]
            occ.setdefault(lit, []).append((t, a, d, pos))
    res = dict(k=k, walklen=[len(w) - 1 for w in walks], nB=0, nnotB=0, charges={}, collisions=0,
               idxhist=Counter(), noidx2=[], edges=Counter(), payers_all={}, lapsB=Counter(), dlaps=Counter(),
               dsame=Counter(), nlaps=Counter(), lapsvars=Counter(), nonA_noB=0)
    charged = {}
    for t, w in enumerate(walks):
        vv = {}
        for idx, (lit, a, d) in enumerate(w):
            v = lit[0]
            if v in vv:
                last = vv[v]; j1 = w[last][2]; j2 = a - 1; W = (j1 + 1, j2)
                y = (v, 1 - w[last][0][1])
                A = any(j1 < s < j2 for s in spl.get(t, ()))
                B = [(o, ao, do, pos) for o, ao, do, pos in occ.get(y, ()) if o != t and ao <= W[1] and W[0] <= do]
                C = any(o != t and ao <= W[1] and W[0] <= do for o, ao, do, pos in occ.get(lit, ()))
                res['nlaps'][t] += 1
                if B:
                    res['nB'] += 1; res['lapsB'][t] += 1
                    cands = sorted((vidx[(o, pos)], ao, o, pos) for o, ao, do, pos in B)
                    ch = cands[0]; res['idxhist'][ch[0]] += 1
                    key = (ch[2], ch[3])
                    if key in charged: res['collisions'] += 1
                    charged[key] = (t, idx)
                    res['edges'][(t, ch[2])] += 1
                    for c in cands: res['payers_all'].setdefault(t, set()).add(c[2])
                    if ch[0] > 2: res['noidx2'].append((t, v, w[last][0], lit, j1, j2, [(c[2], c[0]) for c in cands]))
                    res['lapsvars'][(t, v)] += 1
                else:
                    res['nnotB'] += 1
                    if not A and not C:
                        res['dlaps'][t] += 1; res['dsame'][lit == w[last][0]] += 1
                    if not A: res['nonA_noB'] += 1
            vv[v] = idx
    res['nvars'] = [len({l[0] for l, a, d in w}) for w in walks]
    return res
