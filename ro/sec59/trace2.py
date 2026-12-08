import sys,json,random
exec(open('flc.py').read().split("d=json.load")[0])
def deps(acts,plan):
    L=len(plan); pred=[set() for _ in range(L)]
    for j in range(L):
        pj,_,ej,_=acts[plan[j]]
        for i in range(j):
            pi,_,ei,_=acts[plan[i]]
            if ei==ej or ei==pj or pi==ej: pred[j].add(i)
    return pred
def best_lin(n,acts,plan,rng,iters=4000,restarts=3):
    pred=deps(acts,plan); best=needc(n,acts,plan)
    for r in range(restarts):
        L=len(plan); done=set(); cur=[]
        while len(cur)<L:
            av=[j for j in range(L) if j not in done and pred[j]<=done]
            j=rng.choice(av); done.add(j); cur.append(plan[j])
        cv=needc(n,acts,cur)
        for it in range(iters):
            i=rng.randrange(L-1); a,b=acts[cur[i]],acts[cur[i+1]]
            if a[2]==b[2] or a[2]==b[0] or a[0]==b[2]: continue
            q=cur[:i]+[cur[i+1],cur[i]]+cur[i+2:]; v=needc(n,acts,q)
            if v<=cv: cur,cv=q,v
        best=min(best,cv)
    return best
d=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))
rng=random.Random(9); worst=0
for r in d['rows']:
    n=r['n']; acts=[tuple(a) for a in r['acts']]; goal={int(k):v for k,v in r['goal'].items()}
    G=build(n,acts,goal)
    if G is None or G['L']<10: continue
    vals=[best_lin(n,acts,sample_plan(G,rng),rng,iters=1500,restarts=2) for _ in range(6)]
    worst=max(worst,max(vals))
    print(r['name'],n,G['L'],"max over 6 plans of best-relinearisation need:",max(vals),vals,flush=True)
print("WORST",worst)
