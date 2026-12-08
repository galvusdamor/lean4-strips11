import sys,random,json
sys.path.insert(0,'../sec50');sys.path.insert(0,'../sec51')
from lib import build,sample_plan
from tok import tokens
from verify import load
fn=sys.argv[1];n=int(sys.argv[2]);A,G=load(fn)
g=build(n,A,G);print("minLen",g['L'],"nacts",len(A),"goal",G,"nplans",g['nplans'])
pl=sample_plan(g,random.Random(1))
print("plan acts:",[A[i] for i in pl][:0], "len",len(pl))
T=tokens(n,A,pl,G)
print("P0 (initial regressed literals):",sorted(T['P0']))
for t,w in enumerate(T['walks']):
    print("token",t,"moves",len(w)-1,"path:"," ".join(f"{'x%d=%d'%l}@{a}" for l,a,d in w))
print("splits",T['splits'])
