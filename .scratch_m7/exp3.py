from collections import deque
import importlib.util
spec=importlib.util.spec_from_file_location("e2","exp2.py")
# reuse mk from exp2 by copy
def mk(n):
    A=[]
    A.append(('seedUp',[(0,1)],(0,1)))
    for i in range(0,n-1): A.append(('up%d'%i,[(i,1)],(i+1,1)))
    A.append(('seedDn',[(n-2,1)],(n-2,0)))
    for i in range(1,n-1): A.append(('dn%d'%i,[(i,0)],(i-1,0)))
    j=1
    while 2*j<=n-1: A.append(('jumpUp%d'%j,[(n-j,1)],(j,1))); j+=1
    j=1
    while 2*j<=n-2: A.append(('jumpDn%d'%j,[(j-1,0)],(n-2-j,0))); j+=1
    return A
def reach(n,A,start):
    D={start:0}; q=deque([start])
    while q:
        s=q.popleft()
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t=(s|(1<<i)) if v else (s&~(1<<i))
                if t not in D: D[t]=D[s]+1; q.append(t)
    return D
for n in range(4,11):
    st=(1<<n)-1; A=mk(n)
    names=[a[0] for a in A]
    forced=[]
    for nm in names:
        A2=[a for a in A if a[0]!=nm]
        D=reach(n,A2,st)
        if not any(((s>>(n//2-1))&1)==0 and ((s>>(n//2))&1)==1 for s in D):
            forced.append(nm)
    print("n=%2d k=%d forced actions: %s"%(n,n//2,forced))
