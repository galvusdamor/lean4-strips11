import sys, itertools
from collections import deque

def actions(n):
    """Return list of (name, guard(list of (i,val)), eff(i,val))."""
    A=[]
    if n>=1: A.append(('seedUp',[(0,1)],(0,1)))
    for i in range(0,n-1): A.append(('up%d'%i,[(i,1)],(i+1,1)))
    if n>=2: A.append(('seedDn',[(n-2,1)],(n-2,0)))
    for i in range(1,n-1): A.append(('dn%d'%i,[(i,0)],(i-1,0)))
    j=1
    while 2*j<=n-1:
        A.append(('jumpUp%d'%j,[(n-j,1)],(j,1))); j+=1
    j=1
    while 2*j<=n-2:
        A.append(('jumpDn%d'%j,[(j-1,0)],(n-2-j,0))); j+=1
    return A

def bits(s,n): return tuple((s>>i)&1 for i in range(n))

def goal_mask(n):
    return ((n//2-1,0),(n//2,1))

def solves(s,n):
    (a,av),(b,bv)=goal_mask(n)
    return ((s>>a)&1)==av and ((s>>b)&1)==bv

def bfs(n,start):
    A=actions(n)
    dist={start:0}; par={start:None}
    q=deque([start])
    while q:
        s=q.popleft()
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t = (s|(1<<i)) if v else (s & ~(1<<i))
                if t not in dist:
                    dist[t]=dist[s]+1; par[t]=(s,nm); q.append(t)
    return dist,par,A

def path_to(par,t):
    out=[]
    while par[t] is not None:
        s,nm=par[t]; out.append((nm,t)); t=s
    return out[::-1]

for n in range(2,10):
    st=(1<<n)-1
    dist,par,A=bfs(n,st)
    best=min((dist[s],s) for s in dist if solves(s,n))
    tri=(n-1)*n//2
    print("n=%d  d(1^n,goal)=%d  tri(n-1)=%d  match=%s  #states=%d"%(n,best[0],tri,best[0]==tri,len(dist)))

print("=== reachable from 1^n, sorted by dist ===")
for n in [6,7]:
    st=(1<<n)-1
    dist,par,A=bfs(n,st)
    print("---- n=%d"%n)
    for s in sorted(dist,key=lambda s:(dist[s],s)):
        print("%2d  %s"%(dist[s],''.join(map(str,bits(s,n)))[::-1]))
