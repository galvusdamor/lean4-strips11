from mx import solve, moves
import itertools
def both(a,b): return [(a,b),(b,a)]
def run(z1path, z1bidir, extra_twins_choice, z1start, z1goal):
    arcs={
      'z0':both('y1_0','P_0')+both('P_0','y2_0'),'w0':both("Pp_0",'x_0'),'v0':both('X_0','R1_0')+both('X_0','R2_0'),
      'z1':[],'w1':both("Pp_1",'x_1'),'v1':both('X_1','R1_1')+both('X_1','R2_1'),
      'u1':[('U0_1','Y1_1'),('Y1_1','T1_1'),('T1_1','Y2_1')]}
    for a,b in zip(z1path,z1path[1:]):
        arcs['z1'] += both(a,b) if z1bidir else [(a,b)]
    twins=[('P_0','Pp_0'),('x_0','X_0'),('P_1','Pp_1'),('x_1','X_1'),('y1_1','Y1_1'),('y2_1','Y2_1'),('R1_1','T1_1'),('R2_1','U0_1')]
    twins+=extra_twins_choice
    start={'z0':'y1_0','w0':'Pp_0','v0':'X_0','z1':z1start,'w1':'Pp_1','v1':'X_1','u1':'U0_1'}
    goal={'z0':'y1_0','w0':'Pp_0','v0':'X_0','z1':z1goal,'w1':'Pp_1','v1':'X_1','u1':'Y2_1'}
    p,t=solve(arcs,twins,start,goal)
    return (len(p)-1, moves(p,t)) if p else None
# z1 path: y1_1 - A - P_1 - B - y2_1 ; level-0 teeth/evictor states among A,B and extra
best=None
cands=['A','B','C']
for path in (['y1_1','A','P_1','B','y2_1'],['y1_1','A','B','P_1','C','y2_1'],['C','y1_1','A','P_1','B','y2_1'],['y1_1','A','P_1','B','y2_1','C']):
    states=[s for s in path if s in cands]
    roles=['y1_0','y2_0','R1_0','R2_0']
    for assign in itertools.permutations(roles+[None]*(len(states)), len(states)):
        tw=[(s,r) for s,r in zip(states,assign) if r]
        if len(tw)<3: continue
        for bid in (True,False):
            r=run(path,bid,tw,'y1_1','y1_1' if bid else path[-1])
            if r and (best is None or r[1]['z0']>best[0][1]['z0']):
                best=(r,path,tw,bid); print(r,path,tw,bid,flush=True)
