from mx import solve, moves
def both(a,b): return [(a,b),(b,a)]
arcs={'z':both('y1','P')+both('P','y2'),'w':both("P'",'x'),'v':both('X','R1')+both('X','R2'),
      'u':[('U0','Y1'),('Y1','T1'),('T1','Y2')]}
twins=[('P',"P'"),('x','X'),('y1','Y1'),('y2','Y2'),('R1','T1'),('R2','U0')]
start={'z':'y1','w':"P'",'v':'X','u':'U0'}; goal={'z':'y1','w':"P'",'v':'X','u':'Y2'}
p,t=solve(arcs,twins,start,goal); print(len(p)-1, moves(p,t))
