import sys,json,random
exec(open('perwin2.py').read().split("d=json.load")[0])
def rare(n,acts,plan):
    pred=deps(acts,plan); anc=closure(pred); L=len(plan)
    W={v:[] for v in range(n)}
    for t,ai in enumerate(plan): W[acts[ai][2]].append(t)
    wc={v:len(ts) for v,ts in W.items()}
    worst=0
    for x,ts in W.items():
        for k in range(len(ts)-2):
            a,d=ts[k],ts[k+2]
            C=[t for t in range(L) if acts[plan[t]][2]!=x and t not in anc[a] and t!=a and d not in anc[t] and t!=d]
            worst=max(worst,min((wc[acts[plan[t]][2]] for t in C),default=99))
    return worst,max(wc.values())
d=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))
rng=random.Random(4); WR=0
for r in d['rows']:
    n=r['n']; acts=[tuple(a) for a in r['acts']]; goal={int(k):v for k,v in r['goal'].items()}
    G=build(n,acts,goal)
    if G is None or G['L']<10: continue
    res=[rare(n,acts,sample_plan(G,rng)) for _ in range(5)]
    w=max(x[0] for x in res); WR=max(WR,w)
    print(r['name'],n,G['L'],'min wcnt of a concurrent write (worst window):',w,' max wcnt:',res[0][1],flush=True)
print("WORST",WR)
