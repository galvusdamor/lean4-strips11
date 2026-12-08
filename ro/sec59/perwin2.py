import sys,json,random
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

def deps(acts,plan):
    L=len(plan); pred=[set() for _ in range(L)]
    for j in range(L):
        pj,_,ej,_=acts[plan[j]]
        for i in range(j):
            pi,_,ei,_=acts[plan[i]]
            if ei==ej or ei==pj or pi==ej: pred[j].add(i)
    return pred

def closure(pred):
    L=len(pred); anc=[set() for _ in range(L)]
    for j in range(L):
        for i in pred[j]: anc[j]|=anc[i]|{i}
    return anc
def perwin(n,acts,plan):
    pred=deps(acts,plan); anc=closure(pred); L=len(plan)
    W={v:[] for v in range(n)}
    for t,ai in enumerate(plan): W[acts[ai][2]].append(t)
    rank={}
    for v,ts in W.items():
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)
    worst=0
    for x,ts in W.items():
        for k in range(len(ts)-2):
            a,d=ts[k],ts[k+2]
            # candidates t: other var, not ancestor-or-equal of a, not descendant-or-equal of d
            cand=[rank[t] for t in range(L) if acts[plan[t]][2]!=x and t not in anc[a] and t!=a and d not in anc[t] and t!=d]
            worst=max(worst,min(cand) if cand else 99)
    return worst
d=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))
rng=random.Random(4); W=0
for r in d['rows']:
    n=r['n']; acts=[tuple(a) for a in r['acts']]; goal={int(k):v for k,v in r['goal'].items()}
    G=build(n,acts,goal)
    if G is None or G['L']<10: continue
    vals=[perwin(n,acts,sample_plan(G,rng)) for _ in range(20)]
    W=max(W,max(vals))
    if max(vals)>=3: print(r['name'],n,G['L'],"per-window c (max over 20 plans):",max(vals),flush=True)
print("WORST per-window c over all instances and plans:",W)
