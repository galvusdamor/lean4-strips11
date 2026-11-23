"""sec55: fast pair-alternation estimate PA*(T) (R52, R2, random shortest plans)."""
import sys, random
D='/home/gregor/Workspace/projects/strips/ro'
sys.path.insert(0,D+'/sec50'); sys.path.insert(0,D+'/sec51'); sys.path.insert(0,D+'/sec54')
from lib import build, sample_plan
from tok import tokens
from collections import defaultdict, deque
import rules, keys2
K=rules.KEYS

def pa_walk(n,acts,plan,goal):
    """(PA of plan = max g(z,w,v), max token walk length, #tokens)."""
    W=tokens(n,acts,plan,goal)['walks']
    occ=defaultdict(list)
    for u,w in enumerate(W):
        for lit,a,d in w: occ[lit].append((u,a,d))
    per=defaultdict(int); mw=0
    for z,w in enumerate(W):
        mw=max(mw,len(w)-1)
        last={}
        for lit,a,d in w:
            v=lit[0]
            if v in last:
                l1,d1=last[v]
                pay=set(u for u,a2,d2 in occ[(v,1-l1[1])] if u!=z and a2<=a and d2>=d1)
                for u in pay: per[(z,u,v)]+=1
            last[v]=(lit,d)
    return max(per.values(),default=0), mw, len(W)

def walk_rule(G,rule):
    acts=G['acts'];s=G['init'];lw=[-1]*G['n'];pl=[];i=0
    while G['d'][s]>0:
        t,a=min(G['succ'][s],key=lambda ta:K[rule](ta[1],acts,lw))
        pl.append(a); lw[acts[a][2]]=i; i+=1; s=t
    return tuple(pl)

def estimate(G,goal,nrand,rng):
    n=G['n'];acts=G['acts']
    r52=pa_walk(n,acts,walk_rule(G,'R52'),goal)
    r2=pa_walk(n,acts,walk_rule(G,'R2'),goal)
    rs=[pa_walk(n,acts,sample_plan(G,rng),goal) for _ in range(nrand)]
    allr=[r52,r2]+rs
    best=min((r[0],r[1]) for r in allr)
    return dict(pa=best[0],walk=best[1],r52=r52[0],r2=r2[0],rnd=min((r[0] for r in rs),default=99),
                minwalk=min(r[1] for r in allr),w52=r52[1],w2=r2[1],L=G['L'])

def farthest(n,acts):
    N=1<<n; d=[-1]*N; d[0]=0; q=deque([0])
    while q:
        s=q.popleft()
        for pv,pb,ev,eb in acts:
            if ((s>>pv)&1)==pb:
                t=(s|(1<<ev)) if eb else (s&~(1<<ev))
                if d[t]<0: d[t]=d[s]+1; q.append(t)
    return d,max(d)
