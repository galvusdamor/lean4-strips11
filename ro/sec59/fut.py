import sys,json,random
exec(open('perwin2.py').read().split("d=json.load")[0])
def desc(pred,L):
    succ=[set() for _ in range(L)]
    for j in range(L):
        for i in pred[j]: succ[i].add(j)
    des=[set() for _ in range(L)]
    for i in range(L-1,-1,-1):
        for j in succ[i]: des[i]|=des[j]|{j}
    return des
def check(n,acts,plan):
    L=len(plan); pred=deps(acts,plan); des=desc(pred,L)
    W={v:[] for v in range(n)}
    for t,ai in enumerate(plan): W[acts[ai][2]].append(t)
    rank={}
    for v,ts in W.items():
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)
    worst_odd=0; worst_any=0; none=0
    for x,ts in W.items():
        for k in range(len(ts)-2):
            a,b,d=ts[k],ts[k+1],ts[k+2]
            D=[t for t in des[b] if t!=d and t not in des[d]]
            cnt={}
            for t in D:
                y=acts[plan[t]][2]
                if y!=x: cnt[y]=cnt.get(y,0)+1
            odd=[y for y,c in cnt.items() if c%2]
            if not odd: none+=1; continue
            worst_odd=max(worst_odd,min(rank[t] for t in D if acts[plan[t]][2] in odd))
            worst_any=max(worst_any,min(rank[t] for t in D if acts[plan[t]][2]!=x))
    return none,worst_odd,worst_any
d=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))
rng=random.Random(4); N=0; WO=0; WA=0
for r in d['rows']:
    n=r['n']; acts=[tuple(a) for a in r['acts']]; goal={int(k):v for k,v in r['goal'].items()}
    G=build(n,acts,goal)
    if G is None or G['L']<10: continue
    for _ in range(10):
        no,wo,wa=check(n,acts,sample_plan(G,rng)); N+=no; WO=max(WO,wo); WA=max(WA,wa)
    print(r['name'],n,G['L'],'odd-rank',wo,'any-rank',wa,flush=True)
print("windows w/o odd var in causal future:",N,"worst odd-witness rank:",WO,"worst any-write rank:",WA)
