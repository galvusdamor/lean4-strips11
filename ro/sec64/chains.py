import sys, json, random, pickle
from collections import Counter, defaultdict
from multiprocessing import Pool
R='/home/gregor/Workspace/projects/strips/ro'
sys.path.insert(0,R+'/sec50'); sys.path.insert(0,R+'/sec57')
from lib import build, enum_plans, sample_plan
from tasks import pn, eng_fam, farthest_goal
from tgfam import fam
CAP=2000

def instances():
    d=json.load(open(R+'/sec55/part1.json'))
    out=[]
    for k,r in enumerate(d['rows']):
        out.append((f"{k}:{r['name']}", r['n'], [tuple(a) for a in r['acts']], {int(v):b for v,b in r['goal'].items()}, CAP))
    for n in (13,14):
        a,g=pn(n); out.append((f"fam:P_{n}",n,a,g,300))
        a=eng_fam(n); out.append((f"fam:engine_{n}",n,a,farthest_goal(n,a),300))
    for n in (8,9,10,11,12):
        a,g=fam(n); out.append((f"fam:twogoal_{n}",n,a,g,CAP))
    return out

def analyse_plan(n, acts, plan, st):
    L=len(plan)
    pv=[acts[a][0] for a in plan]; ev=[acts[a][2] for a in plan]
    W=defaultdict(list)
    for t in range(L): W[ev[t]].append(t)
    rank={}
    for v,ts in W.items():
        m=len(ts)
        for r,t in enumerate(ts): rank[t]=min(r+1,m-r)
    # earlier-writer masks: wb[j][v] = mask of i<j with ev_i==v
    # P0[j]: i<j with ev_i==ev_j or pv_i==ev_j
    P0=[0]*L; Wp=[0]*L  # Wp[j] = mask of i<j with ev_i==pv_j
    cumw=defaultdict(int); cump=defaultdict(int)
    for j in range(L):
        P0[j]=cumw[ev[j]]|cump[ev[j]]
        Wp[j]=cumw[pv[j]]
        cumw[ev[j]]|=1<<j; cump[pv[j]]|=1<<j
    def pred(j,x):
        return P0[j] | (Wp[j] if pv[j]!=x else 0)
    def bits(m):
        while m:
            l=m&-m; yield l.bit_length()-1; m^=l
    windows=[]  # (u,b,c,d)
    for u,ts in W.items():
        for k in range(len(ts)-2): windows.append((u,ts[k],ts[k+1],ts[k+2]))
    info={}
    for (x,b,c,d) in windows:
        Wm=((1<<d)-1) & ~((1<<b)-1) & ~(1<<c)
        R1=0;R2=0
        for k in range(b+1,c):
            if pv[k]==x: R1|=1<<k
        for k in range(c+1,d):
            if pv[k]==x: R2|=1<<k
        layers=[R2]; seen=R2
        while layers[-1]:
            nxt=0
            for j in bits(layers[-1]): nxt|=pred(j,x)
            nxt&=Wm&~seen
            if not nxt: break
            seen|=nxt; layers.append(nxt)
        past=seen
        S1=R1|(1<<b)
        if not (past&S1):
            st['M2fail']+=1; continue
        st['triples']+=1
        db=dr=None
        for k,Ly in enumerate(layers):
            if db is None and Ly>>b&1: db=k
            if dr is None and Ly&R1: dr=k
        if db is not None and dr is not None: cls='both'
        elif db is not None: cls='a_only'
        else: cls='b_only'
        st['cls_'+cls]+=1
        if cls=='both':
            st['short_'+('b' if db<dr else 'R1' if dr<db else 'tie')]+=1
        # chosen start for chain: prefer R1 on tie
        if cls=='a_only' or (cls=='both' and db<dr): s=b; k=db; stype='b'
        else:
            k=dr; s=next(bits(layers[k]&R1)); stype='R1'
        # first-edge availability for chosen start, and for both start types
        def edge_types(s,k):
            ts=set()
            if k==0: return ts
            for t in bits(layers[k-1]):
                if pred(t,x)>>s&1:
                    if ev[s]==ev[t]: ts.add('WW')
                    if pv[t]==ev[s] and ev[s]!=x: ts.add('WR')   # ev_s==pv_t
                    if pv[s]==ev[t]: ts.add('RW')
            return ts
        for ss,kk,lab in ((b,db,'b'),(None,dr,'R1')):
            if kk is None: continue
            if lab=='b': ts=edge_types(b,kk)
            else:
                ts=set()
                for s2 in bits(layers[kk]&R1): ts|=edge_types(s2,kk)
            for t in ts: st[f'edge_{lab}_{t}']+=1
            if not ts: st[f'edge_{lab}_none(len1)']+=1
        # chain (chosen deterministic)
        chain=[s]; cur=s
        for kk in range(k-1,-1,-1):
            t=next(t for t in bits(layers[kk]) if pred(t,x)>>cur&1)
            chain.append(t); cur=t
        assert chain[-1]>>0 is not None and (R2>>chain[-1])&1
        clen=len(chain)
        st['len_%d'%clen]+=1
        st['len_'+stype+'_%d'%clen]+=1
        # ranks
        def mr(mask,withb):
            v=min((rank[i] for i in bits(mask)),default=99)
            return min(v,rank[b]) if withb else v
        rk=(mr(past,True),mr(past&~R2,True),mr(past,False),mr(past&~R2,False))
        info[(x,b,c,d)]=dict(chain=chain,rk=rk,vars=[ev[i] for i in chain],stype=stype)
    global LAST; LAST=(info,ev,pv)
    # nesting
    memo={}
    def nest(w):
        if w in memo: return memo[w]
        x,b,c,d=w
        ch=set(info[w]['chain']); kids=[]
        for w2 in info:
            if w2[0]!=x and b<w2[1] and w2[3]<d and any(w2[1]<=e<=w2[3] for e in ch): kids.append(w2)
        dep=1+max((nest(k)[0] for k in kids),default=0)
        res=(dep,len(kids)); memo[w]=res; return res
    maxdep=1;maxbr=0
    for w in info:
        dp,br=nest(w); maxdep=max(maxdep,dp); maxbr=max(maxbr,br)
        if br>0: st['win_with_kids']+=1
        # does chain contain a variable u with window nested?
    # plan-level rank maxima
    pr=[0,0,0,0]
    for w,v in info.items():
        for i in range(4): pr[i]=max(pr[i],v['rk'][i])
    return pr,maxdep,maxbr,len(info)

def run(inst):
    name,n,acts,goal,cap=inst
    G=build(n,acts,goal)
    if G is None: return name,None
    np_=G['nplans']
    if np_<=cap: plans=enum_plans(G); full=True
    else:
        rng=random.Random(1); S=set()
        tries=0
        while len(S)<cap and tries<cap*5: S.add(sample_plan(G,rng)); tries+=1
        plans=list(S); full=False
    st=Counter(); prs=[]; deps=[]; brs=[]
    for p in plans:
        pr,md,mb,nt=analyse_plan(n,acts,p,st)
        prs.append(pr); deps.append(md); brs.append(mb)
    res=dict(name=name,n=n,L=G['L'],nplans=np_,analysed=len(plans),full=full,st=dict(st),
        rk_min=[min(p[i] for p in prs) for i in range(4)],rk_max=[max(p[i] for p in prs) for i in range(4)],
        maxdep=max(deps),maxbr=max(brs))
    print(name,res['L'],np_,len(plans),'M2fail',st['M2fail'],'rk_min',res['rk_min'],'rk_max',res['rk_max'],'dep',res['maxdep'],'br',res['maxbr'],flush=True)
    return name,res

if __name__=='__main__':
    ins=instances()
    ins.sort(key=lambda i:-i[1])
    with Pool(4) as P: out=P.map(run,ins,chunksize=1)
    json.dump([r for _,r in out if r],open('results.json','w'))
