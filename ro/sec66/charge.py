import sys, json, random
from collections import Counter, defaultdict
from multiprocessing import Pool
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec64')
from chains import instances, build, enum_plans, sample_plan

def analyse_plan(n, acts, plan):
    L=len(plan)
    pv=[acts[a][0] for a in plan]; ev=[acts[a][2] for a in plan]
    W=defaultdict(list)
    for t in range(L): W[ev[t]].append(t)
    idx={}  # idx[t]= position of t among writes of its var
    for v,ts in W.items():
        for k,t in enumerate(ts): idx[t]=k
    P0=[0]*L; Wp=[0]*L
    cumw=defaultdict(int); cump=defaultdict(int)
    for j in range(L):
        P0[j]=cumw[ev[j]]|cump[ev[j]]
        Wp[j]=cumw[pv[j]]
        cumw[ev[j]]|=1<<j; cump[pv[j]]|=1<<j
    def bits(m):
        while m:
            l=m&-m; yield l.bit_length()-1; m^=l
    wins=[(u,ts[k],ts[k+1],ts[k+2]) for u,ts in W.items() for k in range(len(ts)-2)]
    img={}; bonly=0; nonww=0; noprev=0
    q3=defaultdict(set); q3none=0; q3l=defaultdict(list); pterm=0
    for (x,b,c,d) in wins:
        Wm=((1<<d)-1)&~((1<<b)-1)&~(1<<c)
        R1=0;R2=0
        for k in range(b+1,c):
            if pv[k]==x: R1|=1<<k
        for k in range(c+1,d):
            if pv[k]==x: R2|=1<<k
        seen=R2; fr=R2
        while fr:
            nx=0
            for j in bits(fr): nx|=P0[j]|(Wp[j] if pv[j]!=x else 0)
            nx&=Wm&~seen; seen|=nx; fr=nx
        past=seen
        isb = not (past&R1)
        # R1-forced WW
        best=None
        for s in bits(R1):
            y=ev[s]; ts=W[y]; k=idx[s]
            if k+1<len(ts) and ts[k+1] in bits_set(R2):
                cand=(ts[k+1],s)
                if best is None or cand<best: best=cand
        if isb:
            bonly+=1
            p=pv[b]
            es=[t for t in bits(past) if ev[t]==p]
            if not es: q3none+=1
            else:
                e=min(es)
                ts=W[p]; k=bisect_left(ts,b)  # ts[k-1] last write before b
                pp=ts[k-1] if k>0 else None
                q3[(p,pp,e)].add(x)
                el=max(es); ke=idx[el]
                q3l[(p,el)].append(x)
                if best is None:
                    if ke>=2: img[(x,b,c,d)]=(p,W[p][ke-2],W[p][ke-1],el)
                    else: pterm+=1
        if best is None:
            nonww+=1
        if best is not None:
            sp,s=best; y=ev[s]; k=idx[s]
            if k==0: noprev+=1
            else: img[(x,b,c,d)]=(y,W[y][k-1],s,sp)
    # collisions, paths
    pre=Counter(img.values())
    coll=sum(v-1 for v in pre.values()); maxpre=max(pre.values(),default=0)
    wset=set(wins)
    assert all(v in wset for v in img.values())
    memo={}
    def ln(t):
        # nodes from t following images
        if t in memo: return memo[t]
        r=1+(ln(img[t]) if t in img else 0); memo[t]=r; return r
    roots=[t for t in wins if t not in pre]
    longest=max((ln(t) for t in roots),default=0)
    # path lengths measured in edges = nodes-1 ; report nodes
    q3b=max((len(v) for v in q3.values()),default=0)
    q3lb=max((len(set(v)) for v in q3l.values()),default=0)
    q3lsame=max((max(Counter(v).values()) for v in q3l.values()),default=0)
    other=len(wins)-len(img)-noprev-pterm
    return dict(nt=len(wins),bonly=bonly,nonww=nonww,noprev=noprev,coll=coll,maxpre=maxpre,
                nroots=len(roots),longest=longest,q3=q3b,q3none=q3none,nimg=len(img),q3l=q3lb,q3lsame=q3lsame,pterm=pterm,other=other)

from bisect import bisect_left
_cache={}
def bits_set(m):
    return _S(m)
class _S:
    def __init__(s,m): s.m=m
    def __contains__(s,t): return (s.m>>t)&1==1

def run(inst):
    name,n,acts,goal,cap=inst
    G=build(n,acts,goal)
    if G is None: return name,None
    np_=G['nplans']
    if np_<=cap: plans=enum_plans(G); full=True
    else:
        rng=random.Random(1); S=set(); tries=0
        while len(S)<cap and tries<cap*5: S.add(sample_plan(G,rng)); tries+=1
        plans=list(S); full=False
    rs=[analyse_plan(n,acts,p) for p in plans]
    keys=['nt','bonly','nonww','noprev','coll','maxpre','nroots','longest','q3','q3none','q3l','q3lsame','pterm','other']
    res=dict(name=name,n=n,L=G['L'],nplans=np_,analysed=len(plans),full=full)
    for k in keys:
        res[k+'_min']=min(r[k] for r in rs); res[k+'_max']=max(r[k] for r in rs)
    res['zero_b_plans']=sum(r['bonly']==0 for r in rs)
    res['zero_nonww_plans']=sum(r['nonww']==0 for r in rs)
    res['allcoll0']=all(r['coll']==0 for r in rs)
    print(name,n,len(plans),{k:(res[k+'_min'],res[k+'_max']) for k in keys},flush=True)
    return name,res

if __name__=='__main__':
    ins=instances(); ins.sort(key=lambda i:-i[1])
    with Pool(4) as P: out=P.map(run,ins,chunksize=1)
    json.dump([r for _,r in out if r],open('results.json','w'))
