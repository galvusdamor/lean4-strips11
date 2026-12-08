import subprocess, sys
def build(L):
    n = L + 1
    acts = []
    A = lambda i: (i % L, 1)
    def B(j):
        j %= (L+1); return (L, 0) if j == L else (j, 0)
    acts += [(A(i), A(i+1)) for i in range(L)]
    acts += [(B(j), B(j+1)) for j in range(L+1)]
    return n, acts
def run(n, acts, sI, c):
    inp = "%d %d\n" % (n, len(acts))
    for (pv,pb),(ev,eb) in acts: inp += "%d %d %d %d\n" % (pv,pb,ev,eb)
    inp += "%d %d\n" % (sI, c)
    out = subprocess.run(['.scratch/tgecc'], input=inp, capture_output=True, text=True)
    return out.stdout.strip() or out.stderr.strip()
for L in [4,5,6,7,8,9,10,11]:
    n, acts = build(L)
    for k in range(1, (L+1)//2 + 1):
        sI = 0
        for i in range(n): sI |= 1 << i
        for j in range(k, 2*k): sI &= ~(1 << j)
        for c in [n-1, n-2, n-3]:
            print("L=%2d n=%2d k=%d  %s" % (L, n, k, run(n, acts, sI, c)), flush=True)
