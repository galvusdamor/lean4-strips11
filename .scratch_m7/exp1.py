from collections import deque
def mk(n, kinds=('seedUp','up','seedDn','dn','jumpUp','jumpDn'), alljump=False):
    A=[]
    if 'seedUp' in kinds: A.append(('seedUp',[(0,1)],(0,1)))
    if 'up' in kinds:
        for i in range(0,n-1): A.append(('up%d'%i,[(i,1)],(i+1,1)))
    if 'seedDn' in kinds: A.append(('seedDn',[(n-2,1)],(n-2,0)))
    if 'dn' in kinds:
        for i in range(1,n-1): A.append(('dn%d'%i,[(i,0)],(i-1,0)))
    if 'jumpUp' in kinds:
        if alljump:
            for j in range(1,n): A.append(('jumpUp%d'%j,[(n-j,1)],(j,1)))
        else:
            j=1
            while 2*j<=n-1: A.append(('jumpUp%d'%j,[(n-j,1)],(j,1))); j+=1
    if 'jumpDn' in kinds:
        if alljump:
            for j in range(1,n-1): A.append(('jumpDn%d'%j,[(j-1,0)],(n-2-j,0)))
        else:
            j=1
            while 2*j<=n-2: A.append(('jumpDn%d'%j,[(j-1,0)],(n-2-j,0))); j+=1
    return A
def dist(n,A,start):
    D={start:0}; q=deque([start])
    while q:
        s=q.popleft()
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t=(s|(1<<i)) if v else (s&~(1<<i))
                if t not in D: D[t]=D[s]+1; q.append(t)
    return D
def goalok(n,s): return ((s>>(n//2-1))&1)==0 and ((s>>(n//2))&1)==1
def mind(n,A,start=1<<0):
    D=dist(n,A,start)
    v=[D[s] for s in D if goalok(n,s)]
    return min(v) if v else None
for n in range(4,10):
    st=(1<<n)-1
    full=mind(n,mk(n),st)
    out=["n=%d full=%s"%(n,full)]
    out.append(" alljump=%s"%mind(n,mk(n,alljump=True),st))
    for kind in ['seedUp','up','seedDn','dn','jumpUp','jumpDn']:
        ks=[k for k in ('seedUp','up','seedDn','dn','jumpUp','jumpDn') if k!=kind]
        out.append("  -%s=%s"%(kind,mind(n,mk(n,ks),st)))
    print(' | '.join(out))
