import sys; sys.path.insert(0,'.')
from mx2 import analyse
def both(a,b): return [(a,b),(b,a)]
arcs={'z':both('y1','P')+both('P','y2'),'w':both("P'",'x'),'v':both('X','R1')+both('X','R2'),
      'u':[('U0','Y1'),('Y1','T1'),('T1','Y2')]}
twins=[('P',"P'"),('x','X'),('y1','Y1'),('y2','Y2'),('R1','T1'),('R2','U0')]
start={'z':'y1','w':"P'",'v':'X','u':'U0'}; goal={'z':'y1','w':"P'",'v':'X','u':'Y2'}
print(analyse(arcs,twins,start,goal))
