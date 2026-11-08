from collections import deque
def mkall(n):
    A=[]
    A.append(('seedUp',[(0,1)],(0,1)))
    for i in range(0,n-1): A.append(('up%d'%i,[(i,1)],(i+1,1)))
    A.append(('seedDn',[(n-2,1)],(n-2,0)))
    for i in range(1,n-1): A.append(('dn%d'%i,[(i,0)],(i-1,0)))
    for j in range(1,n): A.append(('jumpUp%d'%j,[(n-j,1)],(j,1)))
    for j in range(1,n-1): A.append(('jumpDn%d'%j,[(j-1,0)],(n-2-j,0)))
    return A
def bfs(n,A,start):
    D={start:0}; par={start:None}; q=deque([start])
    while q:
        s=q.popleft()
        for (nm,g,(i,v)) in A:
            if all(((s>>k)&1)==vv for k,vv in g):
                t=(s|(1<<i)) if v else (s&~(1<<i))
                if t not in D: D[t]=D[s]+1; par[t]=(s,nm); q.append(t)
    return D,par
for n in [6,7,8]:
    st=(1<<n)-1; A=mkall(n)
    D,par=bfs(n,A,st)
    best=min((D[s],s) for s in D if ((s>>(n//2-1))&1)==0 and ((s>>(n//2))&1)==1)
    s=best[1]; path=[]
    while par[s] is not None:
        p,nm=par[s]; path.append((nm,s)); s=p
    print("n=%d alljump dist=%d plan:"%(n,best[0]))
    for nm,t in path[::-1]:
        flag=''
        import re
        m=re.match(r'jumpUp(\d+)',nm)
        if m and 2*int(m.group(1))>n-1: flag=' <== PHANTOM (side cond fails)'
        m=re.match(r'jumpDn(\d+)',nm)
        if m and 2*int(m.group(1))>n-2: flag=' <== PHANTOM (side cond fails)'
        print("   %-9s %s%s"%(nm,''.join(str((t>>i)&1) for i in range(n)),flag))
