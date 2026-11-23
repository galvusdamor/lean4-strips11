import sys,random
exec(open('deep.py').read().split("def show")[0])
def deps(plan):
    # step j depends on earlier i if they share a variable touched (read or write) and at least one writes it
    L=len(plan); pred=[set() for _ in range(L)]
    for j in range(L):
        pj,_,ej,_=acts[plan[j]]
        for i in range(j):
            pi,_,ei,_=acts[plan[i]]
            if ei==ej or ei==pj or pi==ej: pred[j].add(i)
    return pred
def rand_lin(plan,pred,rng,bias=None):
    L=len(plan); done=set(); out=[]
    while len(out)<L:
        av=[j for j in range(L) if j not in done and pred[j]<=done]
        j=rng.choice(av); done.add(j); out.append(plan[j])
    return out
def valid(p):
    s=0
    for ai in p:
        pv,pb,ev,eb=acts[ai]
        if (s>>pv)&1!=pb: return False
        s=(s|(1<<ev)) if eb else (s&~(1<<ev))
    return all(((s>>v)&1)==b for v,b in goal.items())
pred=deps(bad)
best=99
for _ in range(3000):
    q=rand_lin(bad,pred,rng)
    assert valid(q)
    best=min(best,needc(n,acts,q))
print("bad plan need",needc(n,acts,bad),"-> best over 3000 random re-linearisations of its trace:",best)
# local search over linearisations: adjacent swaps of independent steps
import itertools
cur=list(bad); cv=needc(n,acts,cur)
for it in range(20000):
    i=rng.randrange(len(cur)-1)
    a,b=acts[cur[i]],acts[cur[i+1]]
    if a[2]==b[2] or a[2]==b[0] or a[0]==b[2]: continue
    q=cur[:i]+[cur[i+1],cur[i]]+cur[i+2:]
    v=needc(n,acts,q)
    if v<=cv: cur,cv=q,v
print("local search over adjacent independent swaps:",cv)
