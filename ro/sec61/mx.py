"""Exact MX solver: tokens move on own digraphs; a token may not ENTER a state whose twin is occupied.
inst: dict token -> list of arcs (s,t) (state names are global strings, owned by one token);
twins: list of (s,t) pairs; start: dict token->state; goal: dict token->state (partial ok)."""
from collections import deque
def solve(arcs, twins, start, goal, maxstates=5_000_000):
    toks=sorted(arcs); tw={}
    for a,b in twins: tw[a]=b; tw[b]=a
    out={t:{} for t in toks}
    for t in toks:
        for s,u in arcs[t]: out[t].setdefault(s,[]).append(u)
    s0=tuple(start[t] for t in toks)
    def isgoal(c): return all(c[i]==goal[t] for i,t in enumerate(toks) if t in goal)
    prev={s0:None}; q=deque([s0])
    while q:
        c=q.popleft()
        if isgoal(c):
            path=[]; x=c
            while x is not None: path.append(x); x=prev[x][0] if prev[x] else None
            return path[::-1], toks
        occ=set(c)
        for i,t in enumerate(toks):
            for u in out[t].get(c[i],[]):
                if tw.get(u) in occ: continue
                d=c[:i]+(u,)+c[i+1:]
                if d not in prev:
                    prev[d]=(c,); q.append(d)
                    if len(prev)>maxstates: raise RuntimeError('too big')
    return None, toks
def moves(path,toks):
    cnt={t:0 for t in toks}
    for a,b in zip(path,path[1:]):
        for i,t in enumerate(toks):
            if a[i]!=b[i]: cnt[t]+=1
    return cnt
