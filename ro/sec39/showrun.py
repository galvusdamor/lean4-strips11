# Parse a hubforced instance block and print one shortest run minimising entries of token tt into state 0.
import sys, re
from collections import deque
def parse(lines):
    toks=[]; start=[]
    for l in lines:
        if l.startswith('T'):
            m=re.match(r'T(\d+) start (\d+):(.*)',l); start.append(int(m.group(2)))
            sts=re.findall(r'\[(\d+)~(\S+) ->(\d*)\]',m.group(3))
            toks.append([(tw, [int(c) for c in arcs]) for (_,tw,arcs) in sts])
        if l.startswith('target'): target=[int(x) for x in l.split()[1:]]
    return toks,start,target
def main(fn,idx,tt):
    blocks=open(fn).read().split('k=')[1:]
    lines=('k='+blocks[idx]).splitlines()
    toks,start,target=parse(lines)
    k=len(toks)
    tw={}
    for t in range(k):
        for j,(w,_) in enumerate(toks[t]):
            if w!='-':
                a,b=w[1:].split('.'); tw[(t,j)]=(int(a),int(b))
    def valid(c):
        for t in range(k):
            o=tw.get((t,c[t]))
            if o and c[o[0]]==o[1]: return False
        return True
    def succ(c):
        for t in range(k):
            for j in toks[t][c[t]][1]:
                o=tw.get((t,j))
                if o and c[o[0]]==o[1] and o[0]!=t: continue
                c2=list(c); c2[t]=j; yield t,j,tuple(c2)
    c0=tuple(start); dist={c0:0}; order=[c0]; dq=deque([c0])
    while dq:
        c=dq.popleft()
        for t,j,c2 in succ(c):
            if c2 not in dist: dist[c2]=dist[c]+1; order.append(c2); dq.append(c2)
    INF=10**9; g={c0:0}; par={}
    for c in order:
        for t,j,c2 in succ(c):
            if dist.get(c2)==dist[c]+1:
                v=g[c]+(1 if (t==tt and j==0) else 0)
                if v<g.get(c2,INF): g[c2]=v; par[c2]=(c,t,j)
    c=tuple(target); path=[]
    while c!=c0: p,t,j=par[c]; path.append((t,j,c)); c=p
    path.reverse()
    print('instance:'); print('\n'.join(lines[1:k+2]))
    print('length',dist[tuple(target)],'min hub entries of T%d:'%tt,g[tuple(target)])
    print('   ',c0)
    for t,j,c in path: print('T%d->%d'%(t,j),c, '  <hub' if j==0 and t<2 else '')
main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
