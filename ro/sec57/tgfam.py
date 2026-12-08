import sys
sys.path.insert(0,'/home/gregor/Workspace/projects/strips/ro/sec50')
from lib import build
def fam(n):
    A=[(i,1,i+1,1) for i in range(n-1)] + [(i,0,i-1,0) for i in range(1,n)]
    A += [(0,0,0,1),(n-2,1,n-2,0)]
    A += [(n-j,1,j,1) for j in range(1,n) if 2*j<=n-1]
    A += [(j-1,0,n-2-j,0) for j in range(1,n) if 2*j<=n-2]
    return A,{n//2-1:0,n//2:1}
if __name__=='__main__':
    for n in range(4,15):
        A,g=fam(n); G=build(n,A,g)
        print(n, G and G['L'], n*(n+1)//2)
