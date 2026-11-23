import sys,random
exec(open(__file__.replace('pab2.py','pab.py')).read().split('rng=random.Random(3)')[0])
from lib import enum_plans
rng=random.Random(7)
for name,n,acts,goal in all_tasks(12):
    if name.startswith('engTask'): continue
    G=build(n,acts,goal)
    plans=enum_plans(G,limit=5000)
    if plans is None or len(plans)>=5000:
        plans=[sample_plan(G,rng) for _ in range(400)]; how='400 samples'
    else: how=f'all {len(plans)}'
    vals=[pab(n,acts,p,goal)[0] for p in plans]
    from collections import Counter
    print(name, how, 'min',min(vals),'hist',sorted(Counter(vals).items()))
