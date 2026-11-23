"""MX solver with DP over all shortest runs.  Same semantics as ro/sec61/mx.py.
analyse(...) -> (L, nruns, {token:(min,max)} move counts over all shortest runs) or None."""
def analyse(arcs, twins, start, goal, maxstates=300000, tokcount=None):
    toks=sorted(arcs); tw={}
    for a,b in twins: tw[a]=b; tw[b]=a
    out=[{} for t in toks]
    for i,t in enumerate(toks):
        for s,u in arcs[t]: out[i].setdefault(s,[]).append(u)
    n=len(toks)
    s0=tuple(start[t] for t in toks)
    gi=[(i,goal[t]) for i,t in enumerate(toks) if t in goal]
    isg=lambda c: all(c[i]==g for i,g in gi)
    dist={s0:0}; layer=[s0]; d=0
    preds={}   # state -> list of (pred, token index)
    while layer:
        if any(isg(c) for c in layer): break
        nxt=[]
        for c in layer:
            occ=set(c)
            for i in range(n):
                for u in out[i].get(c[i],()):
                    if tw.get(u) in occ: continue
                    e=c[:i]+(u,)+c[i+1:]
                    if e not in dist:
                        dist[e]=d+1; nxt.append(e); preds[e]=[(c,i)]
                        if len(dist)>maxstates: return 'big'
                    elif dist[e]==d+1: preds[e].append((c,i))
        layer=nxt; d+=1
    if not layer: return None
    goals=[c for c in layer if isg(c)]
    # forward DP per token: min/max count and number of paths
    order=sorted(dist,key=dist.get)
    cnt={s0:1}; mn={s0:(0,)*n}; mx={s0:(0,)*n}
    for c in order:
        if dist[c]==0 or dist[c]>d or c not in preds: continue
        tot=0; lo=None; hi=None
        for p,i in preds[c]:
            tot+=cnt[p]
            l=list(mn[p]); l[i]+=1
            h=list(mx[p]); h[i]+=1
            lo=l if lo is None else [min(a,b) for a,b in zip(lo,l)]
            hi=h if hi is None else [max(a,b) for a,b in zip(hi,h)]
        cnt[c]=tot; mn[c]=tuple(lo); mx[c]=tuple(hi)
    tot=sum(cnt[g] for g in goals)
    lo=[min(mn[g][i] for g in goals) for i in range(n)]
    hi=[max(mx[g][i] for g in goals) for i in range(n)]
    return d, tot, {t:(lo[i],hi[i]) for i,t in enumerate(toks)}
