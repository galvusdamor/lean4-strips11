import json,random
from cstar import *
rows=json.load(open('/home/gregor/Workspace/projects/strips/ro/sec55/part1.json'))['rows']
rng=random.Random(1);out=[]
for r in rows:
    n=r['n'];acts=[tuple(a) for a in r['acts']];goal={int(k):v for k,v in r['goal'].items()}
    G=mkG(n,acts,goal)
    if G is None: continue
    e,m=estimate(G,rng,100,20,100,3)
    out.append((r['name'],n,G['L'],e,round(m,1)));print(out[-1],flush=True)
json.dump(out,open('baseline.json','w'))
