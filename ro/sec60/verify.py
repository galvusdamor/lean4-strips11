import json,sys
from collections import deque
def inst(T,K):
    r=T['r'];acts=[]
    for (d1,a1,b1),(d2,a2,b2) in T['actions']:
        for j in range(K):
            l1,l2=j+d1,j+d2
            if 0<=l1<K and 0<=l2<K: acts.append((l1*r+a1,b1,l2*r+a2,b2))
    st=0;goal={}
    for j in range(K):
        kind='top' if j==K-1 else 'bot' if j==0 else 'mid'
        for a in range(r):
            if T['init'][kind][a]: st|=1<<(j*r+a)
            g=T['goal'][kind][a]
            if g!=2: goal[j*r+a]=g
    return acts,st,goal
def L(T,K):
    acts,st,goal=inst(T,K)
    gm=sum(1<<v for v in goal);gv=sum(1<<v for v,g in goal.items() if g)
    seen={st};q=[st];d=0
    while q:
        nq=[]
        for u in q:
            if u&gm==gv:return d
            for pv,pb,ev,eb in acts:
                if (u>>pv)&1==pb:
                    w=(u|1<<ev) if eb else u&~(1<<ev)
                    if w not in seen:seen.add(w);nq.append(w)
        q=nq;d+=1
    return None
if __name__=="__main__":
    T=json.load(open(sys.argv[1]));print([L(T,k) for k in range(2,int(sys.argv[2])+1)])
