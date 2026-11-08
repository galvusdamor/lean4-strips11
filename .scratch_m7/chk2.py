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
def solve(n,A,start):
    D={start:0}; par={start:None}; q=deque([start])
    best=None
    while q:
        s=q.popleft()
        if ((s>>(n//2-1))&1)==0 and ((s>>(n//2))&1)==1:
            return D[s],s,par
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t=(s|(1<<i)) if v else (s&~(1<<i))
                if t not in D: D[t]=D[s]+1; par[t]=(s,nm); q.append(t)
    return None,None,par
for n in [6,7,8]:
    st=(1<<n)-1
    d,s,par=solve(n,mk(n),(0<<0)|st)
    print("n=%d full=%s"%(n,d))
    for drop in [('dn1',),('up0',),('up1',),('jumpDn1',),('jumpUp1',),('seedUp',)]:
        d2,s2,_=solve(n,mk(n,drop),st)
        print("   drop %-10s -> %s"%(drop[0],d2))
