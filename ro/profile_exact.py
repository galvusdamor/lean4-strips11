"""Exact min/max per-variable write count over ALL shortest plans, for a task given
as an action list.  Usage: python3 profileN.py"""
from collections import deque
import sys

def profile(n, acts, init, goal):
    N=1<<n
    fwd=[[] for _ in range(N)]
    for s in range(N):
        for (u,p),(v,c) in acts:
            if ((s>>u)&1)==p and ((s>>v)&1)!=c:
                fwd[s].append(((s & ~(1<<v)) | (c<<v), v))
    gsum=sum(b<<i for i,b in enumerate(goal))
    INF=10**9
    # reverse BFS from goal to get dist-to-goal
    rev=[[] for _ in range(N)]
    for s in range(N):
        for t,v in fwd[s]: rev[t].append((s,v))
    d=[INF]*N; d[gsum]=0; dq=deque([gsum])
    while dq:
        t=dq.popleft()
        for s,_ in rev[t]:
            if d[s]==INF: d[s]=d[t]+1; dq.append(s)
    i0=sum(b<<i for i,b in enumerate(init))
    if d[i0]>=INF: return None
    # geodesic DAG: edge s->t with d[s]=d[t]+1; sweep increasing d from init
    reach=[s for s in range(N) if d[s]<INF]
    order=sorted(reach, key=lambda s: -d[s])   # d = dist TO goal: geodesic goes d -> d-1
    BIG=10**12
    lo=[[BIG]*N for _ in range(n)]; hi=[[-1]*N for _ in range(n)]
    for v in range(n): lo[v][i0]=0; hi[v][i0]=0
    for s in order:
        for t,v in fwd[s]:
            if d[t]!=d[s]-1: continue
            for w in range(n):
                add=1 if w==v else 0
                if lo[w][s]<BIG and lo[w][s]+add<lo[w][t]: lo[w][t]=lo[w][s]+add
                if hi[w][s]>=0 and hi[w][s]+add>hi[w][t]: hi[w][t]=hi[w][s]+add
    return d[i0], [hi[w][gsum] for w in range(n)], [lo[w][gsum] for w in range(n)]

if __name__=="__main__":
    # Cert8b: n=8, init 0^8, goal 01010001 (index0..7) per goalL
    acts=[((0,0),(6,1)),((0,1),(3,1)),((1,0),(5,0)),((1,1),(2,1)),((1,1),(3,1)),
          ((2,0),(1,0)),((2,0),(6,0)),((2,1),(0,1)),((2,1),(4,1)),((3,0),(1,0)),
          ((3,0),(7,0)),((3,1),(4,1)),((4,0),(2,0)),((4,0),(3,0)),((4,1),(5,1)),
          ((5,0),(4,0)),((5,1),(1,1)),((6,0),(2,0)),((6,1),(7,1)),((7,0),(1,0)),
          ((7,1),(0,0)),((7,1),(3,1)),((7,1),(6,1))]
    # goalL: x0=1, x1=0, x2=0, x3=0, x4=1, x5=0, x6=1, x7=0
    goal=[1,0,0,0,1,0,1,0]
    init=[0]*8
    r=profile(8, acts, init, goal)
    print("minLen =", r[0], " (record: 59)")
    print("profile hi (max over shortest plans):", r[1], " max =", max(r[1]))
    print("profile lo (min over shortest plans):", r[2])
    print("4n =", 4*8)
