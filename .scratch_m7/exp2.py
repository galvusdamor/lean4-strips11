from collections import deque
def mk(n, relax=()):
    A=[]
    A.append(('seedUp',[(0,1)],(0,1)))
    for i in range(0,n-1): A.append(('up%d'%i,[(i,1)],(i+1,1)))
    A.append(('seedDn',[(n-2,1)],(n-2,0)))
    for i in range(1,n-1): A.append(('dn%d'%i,[(i,0)],(i-1,0)))
    ju_all = 'JUside' in relax; jd_all = 'JDside' in relax
    ju_g = [] if 'JUguard' in relax else None
    jd_g = [] if 'JDguard' in relax else None
    if ju_all:
        for j in range(1,n): A.append(('jumpUp%d'%j, ju_g if ju_g is not None else [(n-j,1)],(j,1)))
    else:
        j=1
        while 2*j<=n-1: A.append(('jumpUp%d'%j, ju_g if ju_g is not None else [(n-j,1)],(j,1))); j+=1
    if jd_all:
        for j in range(1,n-1): A.append(('jumpDn%d'%j, jd_g if jd_g is not None else [(j-1,0)],(n-2-j,0)))
    else:
        j=1
        while 2*j<=n-2: A.append(('jumpDn%d'%j, jd_g if jd_g is not None else [(j-1,0)],(n-2-j,0))); j+=1
    return A
def mind(n,A,start):
    D={start:0}; q=deque([start])
    while q:
        s=q.popleft()
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t=(s|(1<<i)) if v else (s&~(1<<i))
                if t not in D: D[t]=D[s]+1; q.append(t)
    v=[D[s] for s in D if ((s>>(n//2-1))&1)==0 and ((s>>(n//2))&1)==1]
    return min(v) if v else None
print("%-6s %-4s %-8s %-8s %-8s %-8s %-8s"%("n","full","JUside","JDside","JUguard","JDguard","all"))
for n in range(5,12):
    st=(1<<n)-1
    row=[mind(n,mk(n),st), mind(n,mk(n,('JUside',)),st), mind(n,mk(n,('JDside',)),st),
         mind(n,mk(n,('JUguard',)),st), mind(n,mk(n,('JDguard',)),st), mind(n,mk(n,('JUside','JDside')),st)]
    print("%-6d %-4s %-8s %-8s %-8s %-8s %-8s"%(n,*[str(x) for x in row]))
