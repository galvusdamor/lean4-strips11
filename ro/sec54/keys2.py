from rules import *
import rules
K=rules.KEYS
K['R2b']=lambda a,acts,lw:(lw[acts[a][0]],-a)
K['R25']=lambda a,acts,lw:(lw[acts[a][0]],lw[acts[a][2]],a)
K['R52']=lambda a,acts,lw:(lw[acts[a][2]],lw[acts[a][0]],a)
K['R2m5']=lambda a,acts,lw:(lw[acts[a][0]],-lw[acts[a][2]],a)
K['R5m2']=lambda a,acts,lw:(lw[acts[a][2]],-lw[acts[a][0]],a)
K['R2max']=lambda a,acts,lw:(lw[acts[a][0]],-lw[acts[a][2]],-a)
