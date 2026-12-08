import sys
sys.path.insert(0,'../sec50')
from lib import build
def load(fn):
    A=[];G={}
    for l in open(fn):
        p=l.split()
        if p[0]=='a':A.append(tuple(map(int,p[1:])))
        elif p[0]=='g':G[int(p[1])]=int(p[2])
    return A,G
if __name__=="__main__":
    fn=sys.argv[1];n=int(sys.argv[2]);A,G=load(fn)
    g=build(n,A,G);print(g['L'],len(A),G)
