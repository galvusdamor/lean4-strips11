import sys,random
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec50')
from lib import build, enum_plans, sample_plan
from collections import defaultdict, Counter
def gadget(k):
    p,K=0,1; acts=[(K,1,p,1)]; goal={}; init=1<<K
    for i in range(k):
        x,r,y,w=2+4*i,3+4*i,4+4*i,5+4*i
        init|=1<<y
        acts+=[(p,0,x,1),(x,1,r,1),(K,1,x,0),(p,1,y,0),(y,0,w,1),(x,0,y,1),(r,1,x,1)]
        goal.update({x:1,w:1,y:1})
    return 2+4*k,acts,goal,init
def bonly(acts,plan):
    L=len(plan); pv=[acts[a][0] for a in plan]; ev=[acts[a][2] for a in plan]
    W=defaultdict(list)
    for t in range(L): W[ev[t]].append(t)
    keys=defaultdict(list); ntr=0
    for x,ts in W.items():
        for k in range(len(ts)-2):
            ntr+=1
            b,c,d=ts[k],ts[k+1],ts[k+2]
            R2=[j for j in range(c+1,d) if pv[j]==x]; R1=set(j for j in range(b+1,c) if pv[j]==x)
            past=set(R2); fr=list(R2)
            while fr:
                j=fr.pop()
                for i in range(b,j):
                    if i==c or i in past: continue
                    if ev[i]==ev[j] or pv[i]==ev[j] or (ev[i]==pv[j] and ev[i]!=x):
                        past.add(i); fr.append(i)
            if past & R1: continue
            p=pv[b]; el=max(t for t in past if ev[t]==p)
            keys[(p,el)].append(x)
    return ntr,keys
for k in [1,2,3]:
    n,acts,goal,init=gadget(k)
    G=build(n,acts,goal,init)
    print('k',k,'n',n,'L',G['L'],'nplans',G['nplans'])
    rng=random.Random(0)
    pl=sample_plan(G,rng)
    print(' plan',[acts[a] for a in pl]); print(' triples/keys',bonly(acts,pl))
