import sys
sys.path.insert(0,'../sec50')
from lib import build, enum_plans
from tmpl import instance
from hand import one_hot
tm = one_hot(0, 2, 'handshake')
names=['xa','xb','xc','hab','hbc','hca']
for k in (2,3):
    n, acts, init, gm, gv = instance(tm, k)
    goal = {v:(gv>>v)&1 for v in range(n) if gm>>v&1}
    G = build(n, acts, goal, init)
    pl = enum_plans(G, 5)[0]
    per = {}
    for a in pl: per[acts[a][2]//6] = per.get(acts[a][2]//6,0)+1
    print("k",k,"L",G['L'],"#shortest plans",G['nplans'],"actions per level",sorted(per.items()))
    if k==2:
        f=lambda v:'T' if v==n-1 else f"L{v//6}.{names[v%6]}"
        for a in pl:
            p,pb,e,eb=acts[a]; print("  ",f(p),"=",pb,"->",f(e),":=",eb)
