import itertools
from mx2 import analyse
def both(a,b): return [(a,b),(b,a)]
res=[]
# lower: sgI with relays; holder evictor slots R1_0,R2_0 to be twinned with upper states
# upper: sgI copy (z1,w1,v1,d driver) but w1 laps P'1 -> D1 -> x1 -> D2 -> P'1 (directed)
upper_slots={'z1':['y1_1','P_1','y2_1'],'v1':['R1_1','R2_1']}
for wdir in ('cyc','both'):
  for evict in itertools.permutations(['y1_1','y2_1','R1_1','R2_1','U0_1','T1_1',None,None],2):
    arcs={'z0':both('y1_0','P_0')+both('P_0','y2_0'),'w0':both('Pp_0','x_0'),
          'v0':both('X_0','R1_0')+both('X_0','R2_0'),
          'u1':both('Q1','Y1'),'u2':both('Q2','Y2'),
          'z1':both('y1_1','P_1')+both('P_1','y2_1'),
          'v1':both('X_1','R1_1')+both('X_1','R2_1'),
          'd':[('U0_1','Y1_1'),('Y1_1','T1_1'),('T1_1','Y2_1')]}
    if wdir=='cyc': arcs['w1']=[('Pp_1','D1'),('D1','x_1'),('x_1','D2'),('D2','Pp_1')]
    else: arcs['w1']=both('Pp_1','D1')+both('D1','x_1')+both('x_1','D2')+both('D2','Pp_1')
    twins=[('P_0','Pp_0'),('x_0','X_0'),('y1_0','Y1'),('y2_0','Y2'),('Q1','D1'),('Q2','D2'),
           ('P_1','Pp_1'),('x_1','X_1'),('y1_1','Y1_1'),('y2_1','Y2_1')]
    used={'P_1','x_1','y1_1','y2_1','Y1_1','Y2_1','Pp_1','X_1'}
    ok=True; extra=[]
    for slot,e in zip(['R1_0','R2_0'],evict):
        if e is None: continue
        if e in used: ok=False; break
        extra.append((slot,e)); used.add(e)
    if not ok: continue
    rest=[('R1_1','T1_1'),('R2_1','U0_1')]
    twins2=twins+extra+[p for p in rest if p[0] not in used and p[1] not in used]
    start={'z0':'y1_0','w0':'Pp_0','v0':'X_0','u1':'Q1','u2':'Q2','z1':'y1_1','w1':'Pp_1','v1':'X_1','d':'U0_1'}
    goal=dict(start); goal['d']='Y2_1'
    r=analyse(arcs,twins2,start,goal)
    if r and r!='big':
        L,nr,mv=r; res.append((mv['z0'][0],mv['z1'][0],L,wdir,evict,mv))
res.sort(key=lambda x:(x[0],x[1]),reverse=True)
for x in res[:8]: print(x)
