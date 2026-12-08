"""Shared library: shortest-plan enumeration/sampling and the sec50 metrics.
Action = (pv,pb,ev,eb): precondition literal (pv=pb), effect literal (ev:=eb).
Task = (n, acts, goal) with goal = dict var->val (partial assignment), init = 0^n."""
import random
from collections import deque

def build(n, acts, goal, init=0):
    N = 1 << n
    gmask = sum(1 << v for v in goal); gval = sum(b << v for v, b in goal.items())
    isgoal = [(s & gmask) == gval for s in range(N)]
    fwd = [[] for _ in range(N)]
    rev = [[] for _ in range(N)]
    for s in range(N):
        for ai, (pv, pb, ev, eb) in enumerate(acts):
            if ((s >> pv) & 1) == pb:
                t = (s | (1 << ev)) if eb else (s & ~(1 << ev))
                if t != s:
                    fwd[s].append((t, ai)); rev[t].append(s)
    INF = 10**9
    d = [INF] * N; dq = deque()
    for s in range(N):
        if isgoal[s]: d[s] = 0; dq.append(s)
    while dq:
        t = dq.popleft()
        for s in rev[t]:
            if d[s] == INF: d[s] = d[t] + 1; dq.append(s)
    if d[init] >= INF: return None
    # geodesic DAG successors (multi-edges kept: distinct actions are distinct plans)
    succ = {}
    cnt = {}
    order = sorted((s for s in range(N) if d[s] < INF), key=lambda s: d[s])
    for s in order:
        if d[s] == 0: cnt[s] = 1; succ[s] = []; continue
        succ[s] = [(t, a) for t, a in fwd[s] if d[t] == d[s] - 1]
        cnt[s] = sum(cnt[t] for t, a in succ[s])
    return dict(n=n, acts=acts, init=init, d=d, succ=succ, cnt=cnt, L=d[init], nplans=cnt[init])

def enum_plans(G, limit=None):
    out = []
    def rec(s, pl):
        if limit is not None and len(out) >= limit: return
        if G['d'][s] == 0: out.append(tuple(pl)); return
        for t, a in G['succ'][s]:
            pl.append(a); rec(t, pl); pl.pop()
    rec(G['init'], [])
    return out

def sample_plan(G, rng):
    s = G['init']; pl = []
    while G['d'][s] > 0:
        r = rng.randrange(G['cnt'][s])
        for t, a in G['succ'][s]:
            if r < G['cnt'][t]: pl.append(a); s = t; break
            r -= G['cnt'][t]
    return tuple(pl)

def metrics(n, acts, plan, cyc=None):
    L = len(plan)
    pre = [acts[a][0] for a in plan]; wv = [acts[a][2] for a in plan]
    wl = [(acts[a][2], acts[a][3]) for a in plan]
    wcnt = [0] * n
    for v in wv: wcnt[v] += 1
    # consumer: first k>i, before next write of wv[i] (k may equal nxt: reads precede writes), reading wv[i]
    cons = [None] * L
    for i in range(L):
        v = wv[i]
        for k in range(i + 1, L):
            if pre[k] == v: cons[i] = k; break
            if wv[k] == v: break
        # note: a step k writing v that also reads v (self action) is caught by the pre test first
    # Sw
    last = {}; sw = 0
    for i in range(L):
        c = plan[cons[i]] if cons[i] is not None else None
        l = wl[i]
        if l in last and last[l] != c: sw += 1
        last[l] = c
    # laps over chain heads
    isimg = set(c for c in cons if c is not None)
    def laps(i):
        vs = []
        while i is not None: vs.append(wv[i]); i = cons[i]
        return len(vs) - len(set(vs))
    heads = [i for i in range(L) if i not in isimg]
    slaps = sum(laps(i) for i in heads)
    # cyclic writes: var on a cycle of Dep' (read var -> write var, no self loops)
    if cyc is None: cyc = cyclic_vars(n, acts)
    cw = sum(1 for v in wv if v in cyc)
    return dict(L=L, Sw=sw, maxw=max(wcnt), slaps=slaps, maxlaps=max((laps(i) for i in heads), default=0), cyc=cw)

def cyclic_vars(n, acts):
    adj = [set() for _ in range(n)]
    for pv, pb, ev, eb in acts:
        if pv != ev: adj[pv].add(ev)
    reach = []
    for s in range(n):
        seen = set(); st = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        reach.append(seen)
    return set(v for v in range(n) if v in reach[v])

def agg(n, acts, plans):
    cyc = cyclic_vars(n, acts)
    ms = [metrics(n, acts, p, cyc) for p in plans]
    r = {}
    for k in ('Sw', 'maxw', 'slaps', 'cyc'):
        r[k + '_min'] = min(m[k] for m in ms); r[k + '_max'] = max(m[k] for m in ms)
    r['maxlaps_max'] = max(m['maxlaps'] for m in ms)
    return r

def analyse(name, n, acts, goal, limit=100000, nsamp=20000, seed=1):
    G = build(n, acts, goal)
    if G is None: return None
    if G['nplans'] <= limit: plans = enum_plans(G); mode = 'exhaustive'
    else:
        rng = random.Random(seed); plans = list({sample_plan(G, rng) for _ in range(nsamp)}); mode = 'sample%d' % len(plans)
    r = agg(n, acts, plans)
    r.update(name=name, n=n, L=G['L'], nplans=G['nplans'], mode=mode, nacts=len(acts))
    return r
