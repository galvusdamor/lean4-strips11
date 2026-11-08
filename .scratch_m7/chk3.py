from collections import deque
def mk(n, drop=()):
    A=[]
    A.append(('seedUp',[(0,1)],(0,1)))
    for i in range(0,n-1): A.append(('up%d'%i,[(i,1)],(i+1,1)))
    A.append(('seedDn',[(n-2,1)],(n-2,0)))
    for i in range(1,n-1): A.append(('dn%d'%i,[(i,0)],(i-1,0)))
    j=1
    while 2*j<=n-1: A.append(('jumpUp%d'%j,[(n-j,1)],(j,1))); j+=1
    j=1
    while 2*j<=n-2: A.append(('jumpDn%d'%j,[(j-1,0)],(n-2-j,0))); j+=1
    return [a for a in A if a[0] not in drop]
def reach(n,A,start):
    D={start:0}; q=deque([start])
    while q:
        s=q.popleft()
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t=(s|(1<<i)) if v else (s&~(1<<i))
                if t not in D: D[t]=D[s]+1; q.append(t)
    return D
n=6; st=(1<<n)-1
full=reach(n,mk(n),st); nod=reach(n,mk(n,('dn1',)),st)
print("full reachable:",len(full)," without dn1:",len(nod))
print("states in full but not without dn1 (dist from start):")
for s in sorted(full,key=lambda s:(full[s])):
    if s not in nod:
        print("  %2d  %s"%(full[s],''.join(str((s>>i)&1) for i in range(n))))
print("goal states reachable without dn1:",[ ''.join(str((s>>i)&1) for i in range(n)) for s in nod if ((s>>2)&1)==0 and ((s>>3)&1)==1])
