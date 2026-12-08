import sys,json,random,time,math,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lib55 import *
SEED=sys.argv[4] if len(sys.argv)>4 else None
obj=sys.argv[1]; ns=[int(x) for x in sys.argv[2].split(',')]; budget=float(sys.argv[3])  # seconds per n
OUT=os.path.dirname(os.path.abspath(__file__))
def rand_act(n,rng):
    while True:
        pv,ev=rng.randrange(n),rng.randrange(n)
        if pv!=ev: return (pv,rng.randrange(2),ev,rng.randrange(2))
def mutate(acts,n,rng):
    a=list(acts); k=rng.choice([1,1,1,2,3])
    for _ in range(k):
        r=rng.random()
        if r<0.35 and len(a)<4*n: a.append(rand_act(n,rng))
        elif r<0.6 and len(a)>n: a.pop(rng.randrange(len(a)))
        else:
            i=rng.randrange(len(a)); x=list(a[i]); j=rng.randrange(4)
            if j in(0,2):
                nv=rng.randrange(n)
                other=x[2] if j==0 else x[0]
                if nv==other: continue
                x[j]=nv
            else: x[j]^=1
            a[i]=tuple(x)
    return list(dict.fromkeys(a))
def mk(acts,n,mask,rng,nrand):
    d,e=farthest(n,acts)
    if e<3 and SEED is None: return None
    far=[s for s in range(1<<n) if d[s]==e]
    st=far[0] if SEED is None else SEEDST
    goal={v:(st>>v)&1 for v in range(n) if (mask>>v)&1}
    if not goal: return None
    G=build(n,acts,goal)
    if G is None or G['L']<3: return None
    return G,goal
def score(acts,n,mask,rng,nrand):
    r=mk(acts,n,mask,rng,nrand)
    if r is None: return None
    G,goal=r
    e=estimate(G,goal,nrand,rng)
    if obj=='pa': s=e['pa']+0.02*e['walk']/n+0.0005*e['L']
    else: s=e['walk']/n+0.1*e['pa']
    return s,e,goal
for n in ns:
    rng=random.Random(1000+n+(7 if obj=='walk' else 0)); t_end=time.time()+budget
    best=(-1,None);evals=0;restarts=0
    while time.time()<t_end:
        restarts+=1
        acts=list(dict.fromkeys(rand_act(n,rng) for _ in range(rng.randint(n+2,2*n+4))))
        mask=(1<<n)-1
        if SEED:
            row=[x for x in json.load(open(OUT+'/part1.json'))['rows'] if x['name']==SEED][0]
            acts=[tuple(a) for a in row['acts']]; SEEDST=sum(v<<int(k) for k,v in row['goal'].items()); mask=sum(1<<int(k) for k in row['goal'])
        cur=None
        while cur is None and time.time()<t_end:
            if not SEED: acts=mutate(acts,n,rng)
            cur=score(acts,n,mask,rng,30)
        if cur is None: break
        if cur[0]>best[0]: best=(cur[0],dict(acts=acts,mask=mask,goal=cur[2],e=cur[1]))
        T=0.3; stall=0; seg_end=min(t_end,time.time()+budget/6)
        while time.time()<seg_end:
            na=mutate(acts,n,rng); nm=mask
            if rng.random()<0.15 and SEED is None: nm=mask^(1<<rng.randrange(n))
            c=score(na,n,nm,rng,30); evals+=1
            if c is None: continue
            if c[0]>=cur[0] or rng.random()<math.exp((c[0]-cur[0])/T):
                acts,mask,cur=na,nm,c
                if cur[0]>best[0]:
                    best=(cur[0],dict(acts=acts,mask=mask,goal=cur[2],e=cur[1]))
            T=max(0.05,T*0.999)
    # re-evaluate best with 200 random plans
    if best[1] is None: continue
    b=best[1];acts=b['acts'];G,goal=mk(acts,n,b['mask'],rng,0)
    e2=estimate(G,goal,200,random.Random(9))
    rec=dict(n=n,obj=obj,evals=evals,restarts=restarts,acts=acts,goal={str(k):v for k,v in goal.items()},L=G['L'],est30=b['e'],est200=e2,nacts=len(acts))
    json.dump(rec,open(f'{OUT}/adv_{obj}_n{n}{'_seed' if SEED else ''}.json','w'))
    print(obj,SEED,'n',n,'evals',evals,'L',G['L'],'|goal|',len(goal),'est30',{k:b['e'][k] for k in('pa','walk','r52','r2','rnd')},'est200',{k:e2[k] for k in('pa','walk','r52','r2','rnd')},'walk/n %.2f'%(e2['walk']/n),flush=True)
