"""Upper level = copy of sgI (z',w',v',driver d); extra 'tooth' states attached to z',w',v' carry the twins of the
lower free slots y1,y2,R1,R2.  Enumerate attachments and slot assignments."""
import sys, itertools, json
sys.path.insert(0,'.')
from mx2 import analyse
both=lambda a,b:[(a,b),(b,a)]
SLOTS=['y1','y2','R1','R2']
# attachment points: name -> (token, arcs relative)
EXTRAS={'A':('zz',[('y1u','A'),('A','Pu')]),   # inserted between y1u and Pu (replaces edge)
        'B':('zz',[('Pu','B'),('B','y2u')]),
        'C':('zz',[('y1u','C')]),'D':('zz',[('y2u','D')]),
        'E':('ww',[('xu','E')]),'F':('ww',[('Pwu','F')]),
        'G':('vv',[('R1u','G')]),'H':('vv',[('R2u','H')]),'I':('vv',[('Xu','I')])}
def build(assign):  # assign: dict extra->slot
    zz=both('y1u','Pu')+both('Pu','y2u')
    ww=both('Pwu','xu'); vv=both('Xu','R1u')+both('Xu','R2u')
    ex={}
    for e in assign:
        tok,arcs=EXTRAS[e]
        ex.setdefault(tok,[]).append((e,arcs))
    def rem(lst,a,b):
        return [x for x in lst if x not in ((a,b),(b,a))]
    if 'A' in assign: zz=rem(zz,'y1u','Pu')+both('y1u','A')+both('A','Pu')
    if 'B' in assign: zz=rem(zz,'Pu','y2u')+both('Pu','B')+both('B','y2u')
    if 'C' in assign: zz+=both('y1u','C')
    if 'D' in assign: zz+=both('y2u','D')
    if 'E' in assign: ww+=both('xu','E')
    if 'F' in assign: ww+=both('Pwu','F')
    if 'G' in assign: vv+=both('R1u','G')
    if 'H' in assign: vv+=both('R2u','H')
    if 'I' in assign: vv+=both('Xu','I')
    arcs={'z':both('y1','P')+both('P','y2'),'w':both("P'",'x'),'v':both('X','R1')+both('X','R2'),
          'zz':zz,'ww':ww,'vv':vv,'dd':[('U0u','Y1u'),('Y1u','T1u'),('T1u','Y2u')]}
    twins=[('P',"P'"),('x','X'),('Pu','Pwu'),('xu','Xu'),('y1u','Y1u'),('y2u','Y2u'),('R1u','T1u'),('R2u','U0u')]
    twins+=[(e,s) for e,s in assign.items()]
    start={'z':'y1','w':"P'",'v':'X','zz':'y1u','ww':'Pwu','vv':'Xu','dd':'U0u'}
    goal=dict(start); goal['dd']='Y2u'
    return arcs,twins,start,goal
if __name__=='__main__':
    part=int(sys.argv[1]); nparts=int(sys.argv[2])
    names=list(EXTRAS); best=0; cnt=0
    combos=[]
    for sl in itertools.product(names+[None],repeat=4):
        ex=[e for e in sl if e]
        if len(set(ex))!=len(ex) or len(ex)<2: continue
        combos.append(sl)
    for idx,sl in enumerate(combos):
        if idx%nparts!=part: continue
        assign={e:SLOTS[i] for i,e in enumerate(sl) if e}
        r=analyse(*build(assign),maxstates=400000)
        cnt+=1
        if r and r!='big':
            z=r[2]['z'][0]
            if z>best or z>=6: best=max(best,z); print(assign,r,flush=True)
    print('done',cnt)
