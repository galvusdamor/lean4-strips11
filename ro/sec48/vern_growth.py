"""Vernier instances with FEW holes: pure-move (TX) distance vs STRIPS-1-1 distance.
n = L+1 variables; literals A_i=(i,1) (i<L), B_j=(j,0) (j<L), B_L=(L,0).
Tokens: 2k. Holes in the goal: (L+1) - 2k.
"""
import sys
from collections import deque
sys.path.insert(0,'.')
from tg import strips_dist
from ringcar2 import run

def build(L):
    n = L + 1
    A = lambda i: (i % L, 1)
    B = lambda j: (L, 0) if (j % (L+1)) == L else (j % (L+1), 0)
    acts = [(A(i), A(i+1)) for i in range(L)] + [(B(j), B(j+1)) for j in range(L+1)]
    twin = {}
    for i in range(L):
        twin[('A', i)] = ('B', i); twin[('B', i)] = ('A', i)
    return n, acts, twin

def lit(A_or_B, i):  # map to bitmask convention: variable v true = A-side
    return (i, 1) if A_or_B == 'A' else (i, 0)

def bit(v, b): return 1 << v if b else 0

for L in [4,5,6,7,8,9,10,11,12]:
    n, acts, twin = build(L)
    for k in range(1, (L+1)//2 + 1):
        # start: A_0..A_{k-1}, B_k..B_{2k-1}; goal: alternating
        sI = 0
        for i in range(n): sI |= bit(i, 1)     # default A-side everywhere
        for j in range(k, 2*k): sI &= ~bit(j, 1)   # B tokens at B_k..B_{2k-1}
        G = {}
        for i in range(k): G[2*i] = 1; G[2*i+1] = 0
        if 2*k > L: break
        d = strips_dist(n, acts, sI, G)
        s = frozenset([('A', i) for i in range(k)] + [('B', i) for i in range(k, 2*k)])
        g = frozenset([('A', 2*i) for i in range(k)] + [('B', 2*i+1) for i in range(k)])
        tx = run(L, L+1, twin, s, g)
        holes = n - 2*k
        print("L=%2d n=%2d k=%d holes=%d  STRIPS=%s  TX=%s" % (L, n, k, holes, d, None if tx is None else len(tx)-1), flush=True)
