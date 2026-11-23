import sys,json,random,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lib55 import *
rows=json.load(open('part1.json'))['rows']
names=sys.argv[1:] or ['TwoGoal10.actL','TwoGoal9.actL','TwoGoal8b.actL','Cert8b.actL','Excess8.actL','Path7']
rng=random.Random(5)
for x in rows:
    if x['name'] not in names: continue
    n=x['n'];acts=[tuple(a) for a in x['acts']];goal={int(k):v for k,v in x['goal'].items()}
    G=build(n,acts,goal)
    best=(99,99);hist={}
    for i in range(3000):
        r=pa_walk(n,acts,sample_plan(G,rng),goal); hist[r[0]]=hist.get(r[0],0)+1; best=min(best,r[:2])
    # random-priority rules: key=(w1*lw[eff]+w2*lw[pre] , random action priority)
    pr=None
    for i in range(1000):
        pri=[rng.random() for _ in acts]; w1=rng.choice([-1,0,1,2]);w2=rng.choice([-1,0,1,2]);ws=rng.random()*3
        K['RX']=lambda a,ac,lw,pri=pri,w1=w1,w2=w2:(w1*lw[ac[a][2]]+w2*lw[ac[a][0]],pri[a])
        r=pa_walk(n,acts,walk_rule(G,'RX'),goal); hist['rule%d'%r[0]]=hist.get('rule%d'%r[0],0)+1; best=min(best,r[:2])
    print(x['name'],'n',n,'L',G['L'],'best (PA,walk) over 3000 random + 1000 random-rule plans:',best,'hist',hist,flush=True)
