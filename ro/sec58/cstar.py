import sys,json,random,time
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec50')
from lib import build, sample_plan, enum_plans
BIG=10**6
def needc(n,acts,plan):
    W=[[] for _ in range(n)]
    ev=[acts[a][2] for a in plan]
    for t,v in enumerate(ev): W[v].append(t)
    rank=[0]*len(plan)
    for ts in W:
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)
    worst=0
    for x,ts in enumerate(W):
        for k in range(len(ts)-2):
            a,b=ts[k],ts[k+2]; c=BIG
            for t in range(a+1,b):
                if ev[t]!=x and rank[t]<c: c=rank[t]
            if c>worst:
                worst=c
    return worst
def greedy_plan(G,rng,w):
    # random-feature greedy rule on geodesic DAG; w=(w_age,w_cnt,w_noise,w_rem)
    n=G['n'];acts=G['acts'];s=G['init'];pl=[];last=[-1]*n;cnt=[0]*n;t=0
    while G['d'][s]>0:
        best=None;bk=None
        for (s2,a) in G['succ'][s]:
            v=acts[a][2]
            k=w[0]*(t-last[v])+w[1]*cnt[v]+w[2]*rng.random()+w[3]*G['cnt'][s2]**0.3
            if bk is None or k>bk: bk=k;best=(s2,a)
        s,a=best;pl.append(a);v=acts[a][2];last[v]=t;cnt[v]+=1;t+=1
    return tuple(pl)
def states(G,plan):
    s=G['init'];out=[s]
    for a in plan:
        pv,pb,ev,eb=G['acts'][a]
        s=(s|(1<<ev)) if eb else (s&~(1<<ev));out.append(s)
    return out
def local(G,plan,cur,rng,iters):
    n=G['n'];acts=G['acts'];L=len(plan)
    for _ in range(iters):
        if cur<=1: break
        c=rng.randrange(L)
        st=states(G,plan[:c])[-1]
        # resample suffix
        s=st;pl=list(plan[:c])
        while G['d'][s]>0:
            r=rng.randrange(G['cnt'][s])
            for t,a in G['succ'][s]:
                if r<G['cnt'][t]: pl.append(a);s=t;break
                r-=G['cnt'][t]
        v=needc(n,acts,pl)
        if v<=cur: plan,cur=tuple(pl),v
    return plan,cur
def estimate(G,rng,nrand,ngreedy,nlocal,nstart=3):
    n=G['n'];acts=G['acts']
    cand=[]
    for _ in range(nrand):
        p=sample_plan(G,rng);cand.append((needc(n,acts,p),p))
    mean=sum(min(c,10) for c,_ in cand)/len(cand)
    for _ in range(ngreedy):
        w=(rng.choice([-1,0,1])*rng.random(),rng.choice([-1,0,1])*rng.random(),rng.random()*rng.choice([0,0.5,3]),rng.choice([-1,0,1])*rng.random())
        p=greedy_plan(G,rng,w);cand.append((needc(n,acts,p),p))
    cand.sort(key=lambda x:x[0])
    best=cand[0][0]
    for c,p in cand[:nstart]:
        p2,c2=local(G,p,c,rng,nlocal)
        best=min(best,c2)
    return best,mean
def mkG(n,acts,goal):
    return build(n,acts,goal)
def exhaustive(G,limit=100000):
    if G['nplans']>limit: return None
    return min(needc(G['n'],G['acts'],p) for p in enum_plans(G))
