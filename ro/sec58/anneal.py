import sys,json,random,time
from cstar import *
seedrows={r['name']:r for r in json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))['rows']}
def randtask(n,rng):
    m=rng.randint(n+2,3*n)
    acts=[]
    while len(acts)<m:
        pv=rng.randrange(n);ev=rng.randrange(n)
        if pv!=ev:
            a=(pv,rng.randint(0,1),ev,rng.randint(0,1))
            if a not in acts: acts.append(a)
    k=rng.choice([n,n,n-1,n-2,n//2]);vs=rng.sample(range(n),max(1,k))
    return acts,{v:rng.randint(0,1) for v in vs}
def mutate(n,acts,goal,rng):
    acts=list(acts);goal=dict(goal)
    r=rng.random()
    if r<0.5:
        i=rng.randrange(len(acts));pv,pb,ev,eb=acts[i]
        j=rng.randrange(4)
        if j==0:pv=rng.randrange(n)
        elif j==1:pb^=1
        elif j==2:ev=rng.randrange(n)
        else:eb^=1
        if pv==ev: return acts,goal
        if (pv,pb,ev,eb) in acts: return acts,goal
        acts[i]=(pv,pb,ev,eb)
    elif r<0.65:
        pv=rng.randrange(n);ev=rng.randrange(n)
        if pv!=ev and len(acts)<4*n:
            a=(pv,rng.randint(0,1),ev,rng.randint(0,1))
            if a not in acts: acts.append(a)
    elif r<0.8:
        if len(acts)>n: acts.pop(rng.randrange(len(acts)))
    else:
        v=rng.randrange(n)
        if v in goal and rng.random()<0.4:
            if len(goal)>1: del goal[v]
        else: goal[v]=rng.randint(0,1)
    return acts,goal
def run(n,secs,seed,start,out):
    rng=random.Random(seed);t0=time.time()
    if start: 
        r=seedrows[start];acts=[tuple(a) for a in r['acts']];goal={int(k):v for k,v in r['goal'].items()};n=r['n']
    else: acts,goal=randtask(n,rng)
    G=mkG(n,acts,goal)
    while G is None or G['L']<n:
        acts,goal=randtask(n,rng);G=mkG(n,acts,goal)
    def sc(G):
        e,m=estimate(G,rng,30,10,20,2);return e+m/100,e
    cur,ce=sc(G);rec=[];best=0;it=0;T=0.3
    while time.time()-t0<secs:
        it+=1
        a2,g2=mutate(n,acts,goal,rng)
        if a2==acts and g2==goal: continue
        G2=mkG(n,a2,g2)
        if G2 is None or G2['L']<n: continue
        s2,e2=sc(G2)
        if s2>=cur or rng.random()<2.718**((s2-cur)/T):
            acts,goal,cur,ce,G=a2,g2,s2,e2,G2
            if e2>=3 and e2>=best:
                e5,_=estimate(G,rng,500,50,300,5)
                if e5>=best and e5>=3:
                    best=e5
                    rec.append(dict(n=n,L=G['L'],est=e5,acts=acts,goal=goal,start=start))
                    print(n,start,'RECORD',e5,'L',G['L'],'it',it,flush=True)
    return dict(n=n,start=start,seed=seed,iters=it,final_est=ce,best=best,records=rec[-3:])
if __name__=='__main__':
    jobs=json.loads(sys.argv[1]);secs=float(sys.argv[2]);out=sys.argv[3]
    res=[]
    for j in jobs:
        r=run(j.get('n'),secs,j.get('seed',1),j.get('start'),out);res.append(r)
        json.dump(res,open(out,'w'))
        print('done',j,r['best'],r['final_est'],r['iters'],flush=True)
