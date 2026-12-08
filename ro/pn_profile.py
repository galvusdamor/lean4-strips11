"""P_n of the literature (and of Strips11.PnAll.P): 2(n-1) chain actions + twist + chord = 2n+1.
Independent computation of minLen and the exact write profile."""
from collections import deque
from profileN import profile

def altF(a,j): return False if j<a else ((j-a)%2==0)
def glF(n,j):
    if n%2==0: return (j==0) or (j==2) or altF(3,j)
    else:      return (j==0) or (j==2) or (j==3) or altF(4,j)

def Pn(n):
    acts=[]
    for i in range(n-1):
        for b in (0,1):
            acts.append(((i,b),(i+1,b)))            # aOP i b
    acts.append(((n-1,1),(0,0)))                    # wAct false : (n-1, !b)->0:=b with b=0 -> pre (n-1,1)
    acts.append(((n-1,0),(0,1)))                    # wAct true
    acts.append(((2,0),(0,1)))                      # kAct
    goal=[1 if glF(n,j) else 0 for j in range(n)]
    return acts, goal

print("  n   minLen   record      profile(max_v wcnt)   record W   sum==minLen")
rec={6:30,7:35,8:49,9:56,10:72,11:81,12:99}
for n in range(6,13):
    acts,goal=Pn(n)
    r=profile(n, acts, [0]*n, goal)
    if r is None: print(f"{n:3d}  UNSOLVABLE"); continue
    L,hi,lo=r
    Wrec = n+1 if n%2==0 else n
    print(f"{n:3d} {L:7d} {rec.get(n,'-'):>9} {max(hi):15d}        {Wrec:6d}   {sum(hi)==L}  profile={hi}")
