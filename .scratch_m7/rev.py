from bfs import actions, goal_mask
from collections import deque
def revdist(n):
    A=actions(n)
    # predecessors: for each state t and action a with a's effect not conflicting: s differs from t possibly at eff.var
    D={}
    q=deque()
    goalstates=[s for s in range(1<<n) if (((s>>(n//2-1))&1)==0 and ((s>>(n//2))&1)==1)]
    for s in goalstates:
        D[s]=0; q.append(s)
    while q:
        t=q.popleft()
        for (nm,g,(i,v)) in A:
            # candidate predecessors s: s agrees with t except at i where s_i can be anything (if a.pre satisfied)
            for sv in (0,1):
                s=(t & ~(1<<i)) | (sv<<i)
                if s in D: continue
                if not all(((s>>k)&1)==vv for k,vv in g): continue
                if ((t>>i)&1)!=v: continue
                D[s]=D[t]+1; q.append(s)
    return D,A

for n in [6]:
    D,A=revdist(n)
    print("==== n=%d : %d states with a path to goal (of %d)"%(n,len(D),1<<n))
    for s in sorted(D,key=lambda s:(-D[s],s)):
        if True:
            print("%2d  %s"%(D[s],''.join(str((s>>i)&1) for i in range(n))))
