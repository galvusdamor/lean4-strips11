import sys,random,statistics,time
D='/home/gregor/Workspace/projects/strips/ro'
sys.path.insert(0,D+'/sec50'); sys.path.insert(0,D+'/sec51')
from tasks import all_tasks
from lib import build, enum_plans
from tok import tokens
from collections import defaultdict
def pabm(n,acts,plan,goal):
    T=tokens(n,acts,plan,goal); W=T['walks']
    per=defaultdict(int)
    for z,w in enumerate(W):
        byv=defaultdict(list)
        for lit,a,d in w: byv[lit[0]].append((lit,a,d))
        for v,vis in byv.items():
            for (l1,a1,d1),(l2,a2,d2) in zip(vis,vis[1:]):
                tw=(v,1-l1[1]); pay=set()
                for u,wu in enumerate(W):
                    if u==z: continue
                    for lit,a,d in wu:
                        if lit==tw and a<=a2 and d>=d1: pay.add(u)
                for u in pay: per[(z,u,v)]+=1
    return max(per.values(),default=0), per, max(len(w)-1 for w in W)
# forward rules: lw[v] = index of last step writing v (-1 = never). Key: smaller preferred. Tie -> smallest action index.
KEYS={
 'R1':lambda a,acts,lw:(-lw[acts[a][0]],a),
 'R2':lambda a,acts,lw:(lw[acts[a][0]],a),
 'R3':lambda a,acts,lw:(a,),
 'R4':lambda a,acts,lw:(-a,),
 'R5':lambda a,acts,lw:(lw[acts[a][2]],a),
 'R6':lambda a,acts,lw:(-lw[acts[a][2]],a),
}
def walk(G,rule,rng=None):
    n=G['n'];acts=G['acts'];s=G['init'];lw=[-1]*n;pl=[];i=0
    while G['d'][s]>0:
        c=G['succ'][s]
        if rule=='R7': t,a=rng.choice(c)
        else: t,a=min(c,key=lambda ta:KEYS[rule](ta[1],acts,lw))
        pl.append(a); lw[acts[a][2]]=i; i+=1; s=t
    return tuple(pl)
if __name__=='__main__':
    rng=random.Random(5); rows=[]
    for name,n,acts,goal in all_tasks(12):
        if name.startswith('engTask'): continue
        G=build(n,acts,goal); t0=time.time(); r={}
        for R in ['R1','R2','R3','R4','R5','R6']:
            m,_,w=pabm(n,acts,walk(G,R),goal); r[R]=(m,w)
        res=[pabm(n,acts,walk(G,'R7',rng),goal) for _ in range(50)]
        gs=[x[0] for x in res]; ws=[x[2] for x in res]
        r['R7']=(min(gs),statistics.median(gs),max(gs),max(ws))
        print(name,'L',G['L'],' '.join(f"{R}:{r[R][0]}/{r[R][1]}" for R in ['R1','R2','R3','R4','R5','R6']),'R7 g min/med/max %s/%s/%s walk max %s'%r['R7'],'%.0fs'%(time.time()-t0),flush=True)
