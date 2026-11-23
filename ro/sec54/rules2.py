from rules import *
import rules
K=rules.KEYS
K['R2b']=lambda a,acts,lw:(lw[acts[a][0]],-a)
K['R25']=lambda a,acts,lw:(lw[acts[a][0]],lw[acts[a][2]],a)
K['R52']=lambda a,acts,lw:(lw[acts[a][2]],lw[acts[a][0]],a)
K['R2m5']=lambda a,acts,lw:(lw[acts[a][0]],-lw[acts[a][2]],a)
K['R5m2']=lambda a,acts,lw:(lw[acts[a][2]],-lw[acts[a][0]],a)
K['R2max']=lambda a,acts,lw:(lw[acts[a][0]],-lw[acts[a][2]],-a)
if __name__=="__main__": pass
names=['R2','R2b','R25','R52','R2m5','R5m2','R5']
for name,n,acts,goal in all_tasks(14):
    if name.startswith('engTask'): continue
    G=build(n,acts,goal)
    print(name,' '.join(f"{R}:{pabm(n,acts,walk(G,R),goal)[0]}" for R in names),flush=True)
