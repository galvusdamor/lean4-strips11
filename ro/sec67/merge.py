"""sec67: B-D merge test. For a plan, alt(rdSeq x) = number of value changes in the sequence of
values of x read (in plan order); per-reader alt_y = same restricted to actions writing y.
excess(plan) = max_x [alt(rdSeq x) - max_y alt_y(x)]; also ratio-free 'sumgap' = max_x [sum_y alt_y - max_y alt_y].
Report min/max over analysed plans (same instances/caps as sec65)."""
import sys, json, random
from collections import defaultdict
from multiprocessing import Pool
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec64')
from chains import instances, build, enum_plans, sample_plan
def alt(s): return sum(1 for a,b in zip(s,s[1:]) if a!=b)
def stats(acts,plan):
    rd=defaultdict(list); rdy=defaultdict(lambda: defaultdict(list))
    for a in plan:
        pv,pb,ev,eb=acts[a]; rd[pv].append(pb); rdy[pv][ev].append(pb)
    ex=0; per={}
    for x,s in rd.items():
        A=alt(s); M=max(alt(t) for t in rdy[x].values())
        ex=max(ex,A-M); per[x]=(A,M)
    return ex
def run(inst):
    name,n,acts,goal,cap=inst
    G=build(n,acts,goal)
    if G is None: return None
    if G['nplans']<=cap: plans=enum_plans(G); full=True
    else:
        rng=random.Random(1); plans=list({sample_plan(G,rng) for _ in range(cap)}); full=False
    E=[stats(acts,p) for p in plans]
    r=dict(name=name,n=n,L=G['L'],full=full,analysed=len(plans),exmin=min(E),exmax=max(E))
    print(r,flush=True); return r
if __name__=='__main__':
    with Pool(4) as P: out=[r for r in P.map(run,instances(),chunksize=1) if r]
    json.dump(out,open('results.json','w'))
