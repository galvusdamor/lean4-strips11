import sys,random
exec(open('flc.py').read().split("d=json.load")[0])
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec50')
from tasks import pn, eng_fam, farthest_goal
sys.path.insert(0,'.')
from tgfam import fam
rng=random.Random(11)
def run(name,n,acts,goal,ns):
    G=build(n,acts,goal)
    vals=[needc(n,acts,sample_plan(G,rng)) for _ in range(ns)]
    print(name,n,G['L'],'min',min(vals),'hist',sorted({v:vals.count(v) for v in set(vals)}.items()),flush=True)
for n in range(12,17):
    a,g=pn(n); run('P',n,a,g,300)
for n in (13,14):
    a=eng_fam(n); run('engine',n,a,farthest_goal(n,a),300)
for n in (11,12,13,14):
    a,g=fam(n); run('twogoal',n,a,g,100)
