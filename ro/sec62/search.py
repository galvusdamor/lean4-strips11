import sys, random, json, time
sys.path.insert(0,'.')
from mx2 import analyse
import os
RELAY=os.environ.get('RELAY')=='1'
LOWER_FREE=['Q1','Q2','R1','R2'] if RELAY else ['y1','y2','R1','R2']
def lower():
    both=lambda a,b:[(a,b),(b,a)]
    if RELAY:
        return ({'z':both('y1','P')+both('P','y2'),'w':both("P'",'x'),'v':both('X','R1')+both('X','R2'),'u1':both('Q1','Y1'),'u2':both('Q2','Y2')},
            [('P',"P'"),('x','X'),('y1','Y1'),('y2','Y2')],{'z':'y1','w':"P'",'v':'X','u1':'Q1','u2':'Q2'},{'z':'y1','w':"P'",'v':'X','u1':'Q1','u2':'Q2'})
    return ({'z':both('y1','P')+both('P','y2'),'w':both("P'",'x'),'v':both('X','R1')+both('X','R2')},
            [('P',"P'"),('x','X')],{'z':'y1','w':"P'",'v':'X'},{'z':'y1','w':"P'",'v':'X'})
def rnd_inst(rng):
    k=rng.randint(3,6); ntok=rng.randint(1,3)
    G={'d':{'n':k,'path':True}}
    for i in range(ntok): G['t%d'%i]={'n':rng.randint(2,5),'path':False,
        'arcs':None}
    for t,g in G.items():
        if not g['path']:
            n=g['n']; arcs=set()
            for a in range(n):
                for b in range(n):
                    if a!=b and rng.random()<0.45: arcs.add((a,b))
            if not arcs: arcs.add((0,1))
            g['arcs']=sorted(arcs); g['start']=rng.randrange(n)
    states=[(t,i) for t,g in G.items() for i in range(g['n'])]
    return {'G':G,'tw':rnd_tw(rng,states)}
def rnd_tw(rng,states):
    slots=LOWER_FREE+states
    tw={}
    used=set()
    for s in states:
        if rng.random()<0.6:
            c=rng.choice(slots)
            if c==s or c in used or s in used: continue
            used.add(c); used.add(s); tw[s]=c
    return tw
def build(inst):
    arcs,twins,start,goal=lower()
    arcs=dict(arcs); start=dict(start); goal=dict(goal); twins=list(twins)
    nm=lambda s: s if isinstance(s,str) else '%s%d'%s
    for t,g in inst['G'].items():
        if g['path']:
            arcs[t]=[(nm((t,i)),nm((t,i+1))) for i in range(g['n']-1)]
            start[t]=nm((t,0)); goal[t]=nm((t,g['n']-1))
        else:
            arcs[t]=[(nm((t,a)),nm((t,b))) for a,b in g['arcs']]
            start[t]=goal[t]=nm((t,g['start']))
    for s,c in inst['tw'].items(): twins.append((nm(s),nm(c)))
    return arcs,twins,start,goal
def score(inst):
    r=analyse(*build(inst),maxstates=150000)
    if r is None or r=='big': return (-1,0),None
    L,n,mm=r
    return (mm['z'][0],-L),r
def mutate(inst,rng):
    I=json.loads(json.dumps(inst),object_pairs_hook=dict)
    # json turns tuple keys; use string repr instead -> handled by copy below
    return I
import copy
def deep(inst):
    return {'G':copy.deepcopy(inst['G']),'tw':dict(inst['tw'])}
def mut(inst,rng):
    I=deep(inst); G=I['G']
    r=rng.random()
    states=[(t,i) for t,g in G.items() for i in range(g['n'])]
    if r<0.45:
        s=rng.choice(states)
        c=rng.choice(LOWER_FREE+states+[None]*3)
        # clear existing links of s and c
        for a,b in list(I['tw'].items()):
            if a in (s,c) or b in (s,c): del I['tw'][a]
        if c is not None and c!=s: I['tw'][s]=c
    elif r<0.8:
        t=rng.choice([x for x in G if not G[x]['path']] or [None])
        if t is None: return I
        g=G[t]; a=rng.randrange(g['n']); b=rng.randrange(g['n'])
        if a!=b:
            if (a,b) in g['arcs']:
                if len(g['arcs'])>1: g['arcs'].remove((a,b))
            else: g['arcs'].append((a,b))
    elif r<0.9:
        t=rng.choice(list(G)); g=G[t]
        if not g['path']: g['start']=rng.randrange(g['n'])
    else:
        # change size of a token: re-sample whole inst for that token (keep simple): add/remove last state
        t=rng.choice(list(G)); g=G[t]
        if g['path']:
            nn=max(3,min(6,g['n']+rng.choice([-1,1])))
            if nn<g['n']:
                for s in list(I['tw']):
                    if (t,g['n']-1) in (s,I['tw'][s]): del I['tw'][s]
            g['n']=nn
        else:
            nn=max(2,min(5,g['n']+rng.choice([-1,1])))
            if nn<g['n']:
                for s in list(I['tw']):
                    if (t,g['n']-1) in (s,I['tw'][s]): del I['tw'][s]
                g['arcs']=[(a,b) for a,b in g['arcs'] if a<nn and b<nn] or [(0,1)]
                g['start']=min(g['start'],nn-1)
            g['n']=nn
    return I
if __name__=='__main__':
    seed=int(sys.argv[1]); T=float(sys.argv[2]); rng=random.Random(seed)
    t0=time.time(); best=((-1,0),None,None); ev=0
    while time.time()-t0<T:
        cur=rnd_inst(rng); sc,r=score(cur); ev+=1
        stall=0
        while stall<150 and time.time()-t0<T:
            nx=mut(cur,rng); s2,r2=score(nx); ev+=1
            if s2>=sc:
                stall=0 if s2>sc else stall+1
                cur,sc,r=nx,s2,r2
            else: stall+=1
        if sc>best[0]:
            best=(sc,cur,r); print(seed,'best z',sc,r,'ev',ev,flush=True)
            json.dump({'inst':{'G':best[1]['G'],'tw':[[list(a),list(b) if isinstance(b,tuple) else b] for a,b in best[1]['tw'].items()]},'res':[best[2][0],best[2][1],best[2][2]]},open('best_%d.json'%seed,'w'))
    print('done',ev)
