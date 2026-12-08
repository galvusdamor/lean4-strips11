"""Is our conjecture the same functional as Cerny's?

Cerny automaton C_n: states 0..n-1; letter a: 0->1, m->m (m>0); letter b: m -> m+1 mod n.
  reset threshold rt(C_n) = (n-1)^2   [Cerny 1964]
Question: what is the DIRECTED DIAMETER of C_n?  If it is linear, then the extremal
objects of Cerny's conjecture are NOT extremal for a diameter question.
"""
from collections import deque
from itertools import product

def cerny(n):
    S=list(range(n))
    a=[ (1 if q==0 else q) for q in S ]
    b=[ (q+1)%n for q in S ]
    return S, {'a':a,'b':b}

def reset_threshold(n, S, letters):
    """BFS on the SUBSET automaton from full set to a singleton."""
    full=frozenset(S); target_size=1
    dist={full:0}; q=deque([full])
    while q:
        X=q.popleft()
        if len(X)==target_size: return dist[X]
        for L in letters.values():
            Y=frozenset(L[x] for x in X)
            if Y not in dist: dist[Y]=dist[X]+1; q.append(Y)
    return None

def directed_diameter(n, S, letters):
    """max over ordered pairs of shortest word length (word must work from p to q)."""
    best=0; pair=None
    for p in S:
        dist={p:0}; q=deque([p])
        while q:
            x=q.popleft()
            for L in letters.values():
                y=L[x]
                if y not in dist: dist[y]=dist[x]+1; q.append(y)
        for t,d in dist.items():
            if d>best: best,pair=d,(p,t)
    return best,pair

print("n   (n-1)^2  reset_threshold  directed_diameter  diameter_pair")
for n in range(2,11):
    S,letters=cerny(n)
    rt=reset_threshold(n,S,letters)
    D,pair=directed_diameter(n,S,letters)
    print(f"{n:2d} {  (n-1)**2:8d} {rt:16d} {D:18d}   {pair}")

print()
print("For scale: is the diameter <= n-1 for every n?  and rt = (n-1)^2 ?")
ok=all(directed_diameter(n,*cerny(n)[::1][:2][0:1]+ (cerny(n)[1],))[0] <= n-1 for n in range(2,11))
print("diameter <= n-1 for n=2..10:", ok)
