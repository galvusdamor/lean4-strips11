from rules import *
from collections import Counter
for name,n,acts,goal in all_tasks(7):
    if name in('engine_cert_n6','engine_cert_n7','Path6','Path7'):
        G=build(n,acts,goal); h=Counter()
        for p in enum_plans(G): h[pabm(n,acts,p,goal)[0]]+=1
        print(name,G['nplans'],'min',min(h),'hist',sorted(h.items()),flush=True)
