import sys,random
exec(open('flc.py').read().split("d=json.load")[0])
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec50')
from tasks import eng_fam, farthest_goal
n=10; acts=eng_fam(n); goal=farthest_goal(n,acts); G=build(n,acts,goal)
rng=random.Random(3)
def windows(plan):
    W={v:[] for v in range(n)}
    for t,ai in enumerate(plan): W[acts[ai][2]].append(t)
    rank={}
    for v,ts in W.items():
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)
    out=[]
    for x,ts in W.items():
        for k in range(len(ts)-2):
            a,b=ts[k],ts[k+2]
            ins=[rank[t] for t in range(a+1,b) if acts[plan[t]][2]!=x]
            out.append((min(ins) if ins else 99,x,k,a,b))
    return out,rank
good=bad=None
for _ in range(400):
    p=sample_plan(G,rng); c=needc(n,acts,p)
    if c<=2 and good is None: good=p
    if c>=7 and bad is None: bad=p
def show(p,label):
    out,rank=windows(p); out.sort(reverse=True)
    print(label,"need",out[0][0])
    s=''.join(str(acts[a][2]) for a in p); print(" write seq:",s)
    print(" ranks    :",''.join(str(min(rank[t],9)) for t in range(len(p))))
    for w in out[:3]: print("  window c=%d x=%d k=%d steps %d..%d"%w)
show(good,"GOOD"); show(bad,"BAD")
print("acts:",[(i,f"{a[0]}{'+' if a[1] else '-'}->{a[2]}{'+' if a[3] else '-'}") for i,a in enumerate(acts)])
