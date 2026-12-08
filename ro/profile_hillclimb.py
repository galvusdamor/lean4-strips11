"""Hill-climb on max_v wcnt with an EXHAUSTIVE single-action neighbourhood.

Seeds: the known extremal families (engine at n=7,8; Cert8b at n=8; the n=8 engine).
Convention: init = 0^n, goal = the farthest state (as the extremal families define it).
Neighbourhood: replace one action by any of the 4n(n-1) actions, add one, or drop one.
This tests whether the engine is LOCALLY OPTIMAL for the write profile -- which nobody
has checked, because the recorded ratios came from inspecting length-extremal families.
"""
from collections import deque

def allacts(n):
    return [((u,p),(v,c)) for u in range(n) for v in range(n) if u!=v for p in (0,1) for c in (0,1)]

def score(n, acts):
    N=1<<n
    fwd=[[] for _ in range(N)]
    for s in range(N):
        for (u,p),(v,c) in acts:
            if ((s>>u)&1)==p and ((s>>v)&1)!=c:
                fwd[s].append(((s & ~(1<<v)) | (c<<v), v))
    d=[-1]*N; d[0]=0; q=deque([0])
    while q:
        s=q.popleft()
        for t,_ in fwd[s]:
            if d[t]<0: d[t]=d[s]+1; q.append(t)
    ecc=max(d); 
    if ecc<=0: return 0,0
    tgt=d.index(ecc)
    BIG=10**12
    lo=[[BIG]*N for _ in range(n)]; hi=[[-1]*N for _ in range(n)]
    for v in range(n): lo[v][0]=0; hi[v][0]=0
    order=sorted((s for s in range(N) if d[s]>=0), key=lambda s: d[s])
    for s in order:
        for t,v in fwd[s]:
            if d[t]!=d[s]+1: continue
            for w in range(n):
                add=1 if w==v else 0
                if lo[w][s]<BIG and lo[w][s]+add<lo[w][t]: lo[w][t]=lo[w][s]+add
                if hi[w][s]>=0 and hi[w][s]+add>hi[w][t]: hi[w][t]=hi[w][s]+add
    return ecc, max(hi[w][tgt] for w in range(n))

ENG = lambda n: [((2,1),(0,0)),((1,1),(4,1)),((4,1),(2,0)),((3,1),(4,0)),((4,1),(1,1)),
                 ((0,0),(4,0)),((4,0),(1,0)),((2,0),(4,1)),((4,0),(2,1)),((2,1),(3,1)),
                 ((1,0),(0,1)),((1,0),(3,0)),((0,1),(5,1)),((3,0),(5,0))] + \
                [((j-1,0),(j,0)) for j in range(6,n)] + [((j-1,1),(j,1)) for j in range(6,n)]

def climb(n, seed, rounds=8):
    A=set(seed); L,M=score(n,A); pool=allacts(n)
    print(f"  seed: minLen={L} max_v wcnt={M}  |A|={len(A)}   4n={4*n}")
    for r in range(rounds):
        best=(M,L,None)
        base=list(A)
        cand=[]
        for a in base:
            for b in pool:
                if b in A: continue
                cand.append((A-{a})|{b})
            cand.append(A-{a})
        for b in pool:
            if b not in A: cand.append(A|{b})
        for B in cand:
            L2,M2=score(n,B)
            if (M2,L2)>(best[0],best[1]): best=(M2,L2,B)
        if best[2] is None:
            print(f"  round {r}: LOCAL OPTIMUM at max_v wcnt={M} minLen={L}"); break
        A=best[2]; M,L=best[0],best[1]
        print(f"  round {r}: improved to max_v wcnt={M} minLen={L} |A|={len(A)}")
    return A,L,M

for n in (7,8):
    print(f"=== n={n} (4n={4*n})")
    A,L,M=climb(n, ENG(n))
    print(f"  final: max_v wcnt={M}, minLen={L}, within 4n: {M<=4*n}")
