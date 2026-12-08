import sys,os,random
D='/home/gregor/Workspace/projects/strips/ro'
sys.path.insert(0,D+'/sec50'); sys.path.insert(0,D+'/sec51')
from tasks import all_tasks
from lib import build, sample_plan
from tok import tokens
from collections import defaultdict
def occ(T,L):
    # occupancy intervals per token: list of (lit, a, d) states a..d
    return T['walks']
def pab(n,acts,plan,goal):
    T=tokens(n,acts,plan,goal); W=T['walks']; L=len(plan)
    # for each (token, var): list of visits (lit,a,d)
    best=0; arg=None; per=defaultdict(int)
    for z,w in enumerate(W):
        byv=defaultdict(list)
        for lit,a,d in w: byv[lit[0]].append((lit,a,d))
        for v,vis in byv.items():
            for (l1,a1,d1),(l2,a2,d2) in zip(vis,vis[1:]):
                # window states d1..a2 ; payers: tokens on twin of l1 in window
                tw=(v,1-l1[1]); pay=set()
                for u,wu in enumerate(W):
                    if u==z: continue
                    for lit,a,d in wu:
                        if lit==tw and a<=a2 and d>=d1: pay.add(u)
                for u in pay: per[(z,u,v)]+=1
    m=max(per.values(),default=0)
    k=[key for key,val in per.items() if val==m][:1]
    mutual=max((min(per[(z,u,v)],per.get((u,z,v),0)) for (z,u,v) in list(per)),default=0)
    return m,k,mutual,len(W)
rng=random.Random(3)
for name,n,acts,goal in all_tasks(12):
    if name.startswith('engTask'): continue
    G=build(n,acts,goal)
    res=[pab(n,acts,sample_plan(G,rng),goal) for _ in range(30)]
    print(name, "max per-(z,w,v) paid laps:", max(r[0] for r in res), "min over plans:",min(r[0] for r in res), "mutual(min both dirs):",max(r[2] for r in res), "example",res[0][1])
