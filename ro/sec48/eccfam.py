import subprocess
def tgecc(n, acts, sI, c=-1):
    inp = "%d %d\n" % (n, len(acts))
    for (pv,pb),(ev,eb) in acts: inp += "%d %d %d %d\n" % (pv,pb,ev,eb)
    inp += "%d %d\n" % (sI, c)
    return subprocess.run(['.scratch/tgecc'], input=inp, capture_output=True, text=True).stdout.strip()

print("=== vernier (L, sI = all A-side except k..2k-1 B-side), eccentricity over ALL goals")
for L in [4,5,6,7,8,9,10,11]:
    n = L+1
    acts = [((i % L,1),((i+1) % L,1)) for i in range(L)]
    def Bl(j): 
        j %= (L+1); return (L,0) if j==L else (j,0)
    acts += [(Bl(j), Bl(j+1)) for j in range(L+1)]
    for k in [1, L//4, L//2]:
        if k < 1: continue
        sI = (1<<n)-1
        for j in range(k, min(2*k, n)): sI &= ~(1<<j)
        print("L=%2d n=%2d k=%2d " % (L,n,k), tgecc(n, acts, sI), flush=True)
