import re,os,sys,json,random,glob
sys.path.insert(0,os.path.dirname(__file__))
from lib55 import *
from tasks import all_tasks
ROOT='/home/gregor/Workspace/projects/strips'
def eval_init(body,n):
    b=body.strip().replace('(v : ℕ)','v').replace('(i : ℕ)','v')
    if 'match' in b:
        arms=re.findall(r'\|\s*(\d+|_)\s*=>\s*(true|false)',b)
        if not arms: return None
        dflt=0;mp={}
        for k,val in arms:
            if k=='_': dflt=1 if val=='true' else 0
            else: mp[int(k)]=1 if val=='true' else 0
        return [mp.get(v,dflt) for v in range(n)]
    m=re.search(r'!\[([^\]]*)\]',b)
    if m: return [1 if x.strip()=='true' else 0 for x in m.group(1).split(',')]
    m=re.search(r'fun\s+(\w+)\s*=>\s*(.*)',b,re.S)
    if not m: return None
    var,e=m.group(1),m.group(2).strip()
    if e in('false','true'): return [1 if e=='true' else 0]*n
    e=e.replace('decide','').replace('≠','!=').replace('∨',' or ').replace('∧',' and ').replace('¬',' not ')
    e=re.sub(r'(?<![!=<>])=(?!=)','==',e)
    e=re.sub(r'\b%s\b'%var,'V',e)
    if re.search(r'[A-Za-z_]',re.sub(r'\b(V|or|and|not|true|false)\b','',e)): return None
    e=e.replace('true','True').replace('false','False')
    try: return [1 if eval(e,{},{'V':v}) else 0 for v in range(n)]
    except Exception: return None
def lean_tasks():
    out=[]
    for f in sorted(glob.glob(ROOT+'/lean/Strips11/*.lean')):
        t=open(f).read()
        acs=[(m.start(),m.group(1),int(m.group(2)),m.group(3)) for m in re.finditer(r'def (actL\w*) *: *List \(Action \(Fin (\d+)\)\) *:= *\[(.*?)\]\s*\n',t,re.S)]
        gls=[(m.start(),m.group(1),int(m.group(2)),m.group(3)) for m in re.finditer(r'def (goalL\w*) *: *List \(Lit \(Fin (\d+)\)\) *:= *\[(.*?)\]',t,re.S)]
        ins=[(m.start(),m.group(0)) for m in re.finditer(r'def init\w* *:[^\n]*(?:\n(?!\s*\n)[^\n]*)*',t)]
        for pos,name,n,body in acs:
            acts=[(int(m[1]),1 if m[2]=='true' else 0,int(m[3]),1 if m[4]=='true' else 0) for m in re.finditer(r'⟨⟨(\d+), (true|false)⟩, ⟨(\d+), (true|false)⟩⟩',body)]
            cands=[g for g in gls if g[2]==n]
            if not cands: continue
            g=min(cands,key=lambda g:abs(g[0]-pos))
            goal={int(m[1]):1 if m[2]=='true' else 0 for m in re.finditer(r'⟨(\d+), (true|false)⟩',g[3])}
            ic=[i for i in ins if (re.search(r'Fin (\d+)',i[1].split(':=')[0]) is None or int(re.search(r'Fin (\d+)',i[1].split(':=')[0]).group(1))==n)]
            init=None
            if ic:
                i=min(ic,key=lambda i:abs(i[0]-pos))
                if ':=' in i[1]: init=eval_init(i[1].split(':=',1)[1],n)
                tag='init='+''.join(map(str,init)) if init else 'init?(assumed 0)'
            else:
                mi=re.search(r'init := fun _ => (true|false)',t)
                if mi and mi.group(1)=='true': init=[1]*n
                tag='inline init all-%s'%('1' if init else '0')
            if init is None: init=[0]*n
            out.append((os.path.basename(f)[:-5]+'.'+name,n,acts,goal,init,tag))
    return out
def txt_tasks():
    out=[]
    for f in sorted(glob.glob(ROOT+'/ro/**/*.txt',recursive=True)):
        L=open(f).read().split('\n')
        for i,l in enumerate(L):
            if l.startswith('actions:') and i>0:
                fm=re.search(r'far=([01]+)',L[i-1])
                if not fm: continue
                far=fm.group(1);n=len(far);acts=[];ok=True
                for tok in l[8:].split():
                    mm=re.fullmatch(r'(~?)(\d+)->(~?)(\d+)',tok)
                    if not mm: ok=False;break
                    acts.append((int(mm[2]),0 if mm[1] else 1,int(mm[4]),0 if mm[3] else 1))
                if not ok or n>12: continue
                d,e=farthest(n,acts); st=d.index(e)
                out.append((os.path.relpath(f,ROOT+'/ro')+'#%d'%i,n,acts,{v:(st>>v)&1 for v in range(n)},[0]*n,'init0,recomputed farthest goal (ecc %d)'%e))
    return out
def normalise(n,acts,goal,init):
    f=lambda v,b:b^init[v]
    return [(pv,f(pv,pb),ev,f(ev,eb)) for pv,pb,ev,eb in acts],{v:f(v,b) for v,b in goal.items()}
if __name__=='__main__':
    rng=random.Random(11)
    items=[(name,n,acts,goal,[0]*n,'sec50') for name,n,acts,goal in all_tasks(12)]
    items+=lean_tasks(); items+=txt_tasks()
    seen=set();rows=[];skip=[]
    for name,n,acts,goal,init,tag in items:
        if n>12: continue
        acts,goal=normalise(n,acts,goal,init)
        acts=[a for a in acts if not (a[0]==a[2] and a[1]==a[3])]
        if any(a[0]==a[2] for a in acts): skip.append((name,'self-action'));continue
        if not goal: skip.append((name,'empty goal'));continue
        key=(n,tuple(sorted(set(acts))),tuple(sorted(goal.items())))
        if key in seen: continue
        seen.add(key)
        G=build(n,acts,goal)
        if G is None: skip.append((name,'unsolvable from init'));continue
        if G['L']==0: skip.append((name,'L=0'));continue
        e=estimate(G,goal,200,rng)
        rows.append(dict(name=name,n=n,nacts=len(acts),tag=tag,**e,ratio=e['walk']/n,acts=acts,goal=goal))
        print('%-34s n=%2d L=%3d PA*<=%d (R52 %d R2 %d rnd %d) walk %d walk/n %.2f %s'%(name,n,G['L'],e['pa'],e['r52'],e['r2'],e['rnd'],e['walk'],e['walk']/n,tag),flush=True)
    json.dump(dict(rows=rows,skipped=skip),open(os.path.dirname(os.path.abspath(__file__))+'/part1.json','w'))
    print('skipped',len(skip),skip[:40])
