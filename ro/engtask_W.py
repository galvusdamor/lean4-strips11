"""Faithful reconstruction of Strips11.M10Engine.engTask L, and the exact value of
W = min over ALL solving plans of (writes of hub cell 4).  Compares m1's law
7+8*(L/2) with the tree's blen."""
from collections import deque
HUBLIST=[(2,1,0,0),(1,1,4,1),(4,1,2,0),(3,1,4,0),(4,1,1,1),(0,0,4,0),
         (4,0,1,0),(2,0,4,1),(4,0,2,1),(2,1,3,1),(1,0,0,1),(1,0,3,0)]
def patB(m,i): return (m-i)%2==1
def engtask(L):
    n=5+L; acts=[]
    for (pi,pv,ei,ev) in HUBLIST: acts.append(((pi,pv),(ei,ev)))      # hub cells 0..4
    acts.append(((0,1),(5,1)))                                        # emitP: hub0=T -> t0:=T
    acts.append(((3,0),(5,0)))                                        # emitM: hub3=F -> t0:=F
    for k in range(L-1):
        acts.append(((5+k,0),(5+k+1,0)))                              # tAct k false (k+1) false
        acts.append(((5+k,1),(5+k+1,1)))                              # tAct k true  (k+1) true
    goal={i:1 for i in range(5)}
    for i in range(L): goal[5+i]=1 if patB(L,i) else 0
    return n, acts, goal
def solve_info(n, acts, goal):
    N=1<<n
    gi=sum(b<<i for i,b in goal.items())
    fwd=[[] for _ in range(N)]
    for s in range(N):
        for (u,p),(v,c) in acts:
            if ((s>>u)&1)==p and ((s>>v)&1)!=c: fwd[s].append(((s&~(1<<v))|(c<<v), 1 if v==4 else 0))
    # minLen: BFS from 0
    d=[-1]*N; d[0]=0; q=deque([0])
    while q:
        s=q.popleft()
        for t,_ in fwd[s]:
            if d[t]<0: d[t]=d[s]+1; q.append(t)
    # W: least k with goal reachable using <= k writes of var 4
    Wv=None
    for k in range(0,120):
        seen={(0,0)}; qq=deque([(0,0)]); ok=False
        while qq:
            s,c=qq.popleft()
            if s==gi: ok=True; break
            for t,w in fwd[s]:
                if c+w<=k and (t,c+w) not in seen: seen.add((t,c+w)); qq.append((t,c+w))
        if ok: Wv=k; break
    return d[gi], Wv
def blen(L):
    m=L//2
    return (2*m*m+21*m+15) if L%2==0 else (2*m*m+23*m+16)
print(" L  n   minLen   blen L   W=min all plans   7+8*(L//2)   4L+7   agree?")
for L in range(1,7):
    n,acts,goal=engtask(L)
    Lmin,W=solve_info(n,acts,goal)
    f=7+8*(L//2)
    print(f"{L:2d} {n:3d} {Lmin:8d} {blen(L):8d} {W:17d} {f:13d} {4*L+7:6d}   W==f:{W==f}  minLen==blen:{Lmin==blen(L)}")
