import keys2
from rules import *
import rules
for name,n,acts,goal in all_tasks(12):
    if name!='engine_cert_n12': continue
    G=build(n,acts,goal)
    for R in ('R52','R2'):
        p=walk(G,R); m,per,w=pabm(n,acts,p,goal)
        T=tokens(n,acts,p,goal)
        print(R,'max g',m,'max walk',w,'tokens',len(T['walks']),'splits',len(T['splits']))
        for (z,u,v),c in sorted(per.items()):
            if c>=2: print('  z=%d (start %s, %d moves) w=%d var=%d g=%d'%(z,T['walks'][z][0][0],len(T['walks'][z])-1,u,v,c))
        print('  #pairs g=1:',sum(1 for c in per.values() if c==1))
