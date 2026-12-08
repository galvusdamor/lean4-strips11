import sys,json,random
exec(open('perwin2.py').read().split("d=json.load")[0])
def parity_check(n,acts,plan):
    pred=deps(acts,plan); anc=closure(pred); L=len(plan)
    W={v:[] for v in range(n)}
    for t,ai in enumerate(plan): W[acts[ai][2]].append(t)
    rank={}
    for v,ts in W.items():
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)
    noodd=0; worst=0; tot=0
    for x,ts in W.items():
        for k in range(len(ts)-2):
            a,d=ts[k],ts[k+2]; tot+=1
            C=[t for t in range(L) if t not in anc[a] and t!=a and d not in anc[t] and t!=d]
            cnt={}
            for t in C:
                y=acts[plan[t]][2]
                if y!=x: cnt[y]=cnt.get(y,0)+1
            odd=[y for y,c in cnt.items() if c%2]
            if not odd: noodd+=1; continue
            r=min(rank[t] for t in C if acts[plan[t]][2] in odd)
            worst=max(worst,r)
    return noodd,worst,tot
d=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))
rng=random.Random(4); NO=0; WR=0
for r in d['rows']:
    n=r['n']; acts=[tuple(a) for a in r['acts']]; goal={int(k):v for k,v in r['goal'].items()}
    G=build(n,acts,goal)
    if G is None or G['L']<10: continue
    for _ in range(10):
        no,w,tot=parity_check(n,acts,sample_plan(G,rng)); NO+=no; WR=max(WR,w)
        if w>3: print("rank of odd witness >3:",r['name'],w,flush=True)
print("windows with no odd-parity variable:",NO,"  worst min-rank among odd-parity variables' writes in C:",WR)
