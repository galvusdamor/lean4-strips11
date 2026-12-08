from collections import deque
HUB = [((2,1),(0,0)), ((1,1),(4,1)), ((4,1),(2,0)), ((3,1),(4,0)),
       ((4,1),(1,1)), ((0,0),(4,0)), ((4,0),(1,0)), ((2,0),(4,1)),
       ((4,0),(2,1)), ((2,1),(3,1)), ((1,0),(0,1)), ((1,0),(3,0))]
def fam_acts(n):
    a = list(HUB) + [((0,1),(5,1)), ((3,0),(5,0))]
    for j in range(6, n):
        a += [((j-1,0),(j,0)), ((j-1,1),(j,1))]
    return a

def run(n):
    acts = fam_acts(n); N = 1 << n
    fwd = [[] for _ in range(N)]
    for s in range(N):
        for (u,p),(v,c) in acts:
            if ((s>>u)&1)==p and ((s>>v)&1)!=c:
                fwd[s].append(((s & ~(1<<v)) | (c<<v), v))
    INF = 10**9
    d = [INF]*N; d[0]=0; dq=deque([0])
    while dq:
        s = dq.popleft()
        for t,_ in fwd[s]:
            if d[t]==INF: d[t]=d[s]+1; dq.append(t)
    reach=[s for s in range(N) if d[s]<INF]
    ecc=max(d[s] for s in reach); far=[s for s in reach if d[s]==ecc]
    target=far[0]
    # geodesic DAG: edge s->t with d[t]=d[s]+1.  Sweep in increasing d from 0.
    BIG=10**12
    lo=[[BIG]*N for _ in range(n)]; hi=[[-1]*N for _ in range(n)]
    for v in range(n): lo[v][0]=0; hi[v][0]=0
    order=sorted(reach, key=lambda s: d[s])
    for s in order:
        for t,v in fwd[s]:
            if d[t]!=d[s]+1: continue
            for w in range(n):
                add=1 if w==v else 0
                if lo[w][s]<BIG and lo[w][s]+add<lo[w][t]: lo[w][t]=lo[w][s]+add
                if hi[w][s]>=0 and hi[w][s]+add>hi[w][t]: hi[w][t]=hi[w][s]+add
    return ecc, [hi[w][target] for w in range(n)], [lo[w][target] for w in range(n)], len(far)

print("  n   ecc(0^n)  (n^2+11n-50)/2   max hi   4n-13   argmax  profile=lo..hi")
for n in range(6, 21):
    ecc, hi, lo, nf = run(n)
    print(f"{n:3d} {ecc:9d} {(n*n+11*n-50)//2:15d} {max(hi):9d} {4*n-13:7d}   v={hi.index(max(hi))}   "
          + " ".join(f"{a}..{b}" for a,b in zip(lo,hi)))
