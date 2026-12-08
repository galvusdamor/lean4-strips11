"""Token identities by regression (Theorem A) and lap classification."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'sec50'))
from collections import Counter

def tokens(n, acts, plan, goal):
    L = len(plan)
    P = set((v, b) for v, b in goal.items())
    kind = [None] * L           # 'M' / 'S' / None (irrelevant)
    for i in range(L - 1, -1, -1):
        pv, pb, ev, eb = acts[plan[i]]
        p, e = (pv, pb), (ev, eb)
        if e in P and p != e:
            Q = P - {e}
            kind[i] = 'S' if p in Q else 'M'
            P = Q | {p}
        elif e in P:   # no-op action p==e: irrelevant
            pass
    P0 = P
    # forward
    holder = {}; walks = []     # walk: list of [lit, arrive_state, depart_state or None]
    parent = []
    for lit in sorted(P0):
        holder[lit] = len(walks); walks.append([[lit, 0, None]]); parent.append(None)
    nsplit = 0; splits = []   # (parent token, step)
    for i in range(L):
        if kind[i] is None: continue
        pv, pb, ev, eb = acts[plan[i]]; p, e = (pv, pb), (ev, eb)
        t = holder[p]
        if kind[i] == 'M':
            del holder[p]; walks[t][-1][2] = i; walks[t].append([e, i + 1, None]); holder[e] = t
        else:
            k = len(walks); walks.append([[e, i + 1, None]]); parent.append(t); holder[e] = k
            splits.append((t, i)); nsplit += 1
    for t in holder.values(): pass
    for w in walks: w[-1][2] = L
    return dict(P0=P0, walks=walks, splits=splits, kind=kind)

def analyse_plan(n, acts, plan, goal):
    T = tokens(n, acts, plan, goal)
    walks = T['walks']; k = len(walks)
    spl = {}
    for t, i in T['splits']: spl.setdefault(t, []).append(i)
    # occupancy of literals: lit -> list of (token, a, d)
    occ = {}
    for t, w in enumerate(walks):
        for lit, a, d in w: occ.setdefault(lit, []).append((t, a, d))
    maxvis = 0; vis_hist = Counter(); maxwalk = 0; nmoves = 0
    laps = []   # (token, var, types, same_literal)
    nonA_tok = Counter(); nonA_tv = Counter()
    for t, w in enumerate(walks):
        maxwalk = max(maxwalk, len(w) - 1); nmoves += len(w) - 1
        vv = {}
        for idx, (lit, a, d) in enumerate(w):
            v = lit[0]
            if v in vv:
                # lap: left v at step j1 (depart of the last visit), return at step a-1
                last = vv[v]
                j1 = w[last][2]; j2 = a - 1
                W = (j1 + 1, j2)
                A = any(j1 < s < j2 for s in spl.get(t, ()))
                B = any(o != t and ao <= W[1] and W[0] <= do for o, ao, do in occ.get((v, 1 - lit[1]), ()))
                C = any(o != t and ao <= W[1] and W[0] <= do for o, ao, do in occ.get(lit, ()))
                laps.append((t, v, (A, B, C), lit == w[last][0]))
                if not A: nonA_tok[t] += 1; nonA_tv[(t, v)] += 1
                vv[v] = idx
            else:
                vv[v] = idx
        c = Counter(lit[0] for lit, a, d in w)
        for v, x in c.items(): vis_hist[x] += 1; maxvis = max(maxvis, x)
    return dict(k=k, nsplit=len(T['splits']), maxwalk=maxwalk, nmoves=nmoves, maxvis=maxvis, vis_hist=vis_hist,
                laps=laps, maxnonA_tok=max(nonA_tok.values(), default=0), maxnonA_tv=max(nonA_tv.values(), default=0),
                T=T)
