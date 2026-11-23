import sys,json,random
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec50')
from lib import build, sample_plan
def needc(n,acts,plan):
    # writes per variable with ranks
    W={v:[] for v in range(n)}
    for t,ai in enumerate(plan): W[acts[ai][2]].append(t)
    rank={}
    for v,ts in W.items():
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)   # 1 = first or last
    worst=0
    for x,ts in W.items():
        for k in range(len(ts)-2):
            a,b=ts[k],ts[k+2]   # same value window
            inside=[rank[t] for t in range(a+1,b) if acts[plan[t]][2]!=x]
            c=min(inside) if inside else 10**6
            worst=max(worst,c)
    return worst
d=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))
rows=d['rows']
rng=random.Random(5)
res=[]
for r in rows:
    n=r['n']; acts=[tuple(a) for a in r['acts']]
    g=r.get('goal')
    if g is None: continue
    goal={int(k):v for k,v in g.items()} if isinstance(g,dict) else {int(a):b for a,b in g}
    G=build(n,acts,goal)
    if G is None: continue
    vals=[needc(n,acts,sample_plan(G,rng)) for _ in range(min(100,G['nplans']))]
    res.append((r['name'],n,G['L'],min(vals),max(vals)))
    print(r['name'],n,G['L'],'c needed min/max over plans:',min(vals),max(vals),flush=True)
