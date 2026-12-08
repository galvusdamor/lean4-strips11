import random, sys
from hillclimb import score, allacts, ENG
random.seed(20260110)
n=7; pool=allacts(n)
# random restarts: small action sets, climb with a CHEAP objective first (max_v wcnt)
def climb_cheap(A, rounds=6):
    L,M=score(n,A)
    for r in range(rounds):
        best=None
        for a in list(A):
            for b in pool:
                if b in A: continue
                B=(A-{a})|{b}; L2,M2=score(n,B)
                if M2>M or (M2==M and L2>L):
                    if best is None or (M2,L2)>(best[0],best[1]): best=(M2,L2,B)
        if best is None: break
        M,L,A=best[0],best[1],best[2]
    return L,M,A
res=[]
for t in range(6):
    k=random.randint(10,20)
    A=set(random.sample(pool,k))
    L,M,A2=climb_cheap(A, rounds=4)
    res.append((M,L,len(A2)))
    print(f"restart {t}: seed k={k} -> max_v wcnt={M}, minLen={L}, |A|={len(A2)}")
print("\nbest over restarts: max_v wcnt =", max(r[0] for r in res), " (engine seed gives 15, 4n =", 4*n, ")")
