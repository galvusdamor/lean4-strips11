"""W(T) = min over ALL solving plans of (writes of variable 4), by BFS on (state, capped count).
This decides whether the n=6 value is 7 (m1) or 11 (Rounds.lean / Rec6 / my DP)."""
from collections import deque
HUB = [((2,1),(0,0)),((1,1),(4,1)),((4,1),(2,0)),((3,1),(4,0)),((4,1),(1,1)),
       ((0,0),(4,0)),((4,0),(1,0)),((2,0),(4,1)),((4,0),(2,1)),((2,1),(3,1)),
       ((1,0),(0,1)),((1,0),(3,0))]
def fam(n):
    a=list(HUB)+[((0,1),(5,1)),((3,0),(5,0))]
    for j in range(6,n): a += [((j-1,0),(j,0)),((j-1,1),(j,1))]
    return a
def farthest(n, acts):
    N=1<<n; fwd=[[] for _ in range(N)]
    for s in range(N):
        for (u,p),(v,c) in acts:
            if ((s>>u)&1)==p and ((s>>v)&1)!=c: fwd[s].append(((s&~(1<<v))|(c<<v)))
    d=[-1]*N; d[0]=0; q=deque([0])
    while q:
        s=q.popleft()
        for t in fwd[s]:
            if d[t]<0: d[t]=d[s]+1; q.append(t)
    e=max(d); return d.index(e), e
def W(n, acts, goal):
    """min over all plans of the number of writes of variable 4"""
    N=1<<n; fwd=[[] for _ in range(N)]
    for s in range(N):
        for (u,p),(v,c) in acts:
            if ((s>>u)&1)==p and ((s>>v)&1)!=c: fwd[s].append(((s&~(1<<v))|(c<<v), 1 if v==4 else 0))
    for k in range(0, 60):
        # reachability of goal from 0 with total writes of var 4 <= k
        seen={(0,0)}; q=deque([(0,0)]); ok=False
        while q:
            s,c=q.popleft()
            if s==goal: ok=True; break
            for t,w in fwd[s]:
                if c+w<=k and (t,c+w) not in seen: seen.add((t,c+w)); q.append((t,c+w))
        if ok: return k
    return None
print("  n   L   minLen(fam)  max over SHORTEST plans   m1 formula 7+8*(L//2)   4n-13   W=min over ALL plans")
for n in range(6,12):
    acts=fam(n); goal,ecc=farthest(n,acts); L=n-5
    # max over shortest plans from my DP
    import subprocess
    print(f"{n:3d} {L:3d} {ecc:11d}   {'see engine3':>18}   {7+8*(L//2):17d}   {4*n-13:6d}   {W(n,acts,goal)}")
