"""The vernier carousel as a STRIPS-1-1 instance (HANDOFF.md section 23).  Variable i < L has
literals A_i = (i, 1) and B_i = (i, 0); B's passing place is variable L with B_L = (L, 0) (its
other literal is isolated).  Arcs A_i -> A_{i+1 mod L}, B_i -> B_{i+1} (mod L+1).  s_I makes the
start tokens' literals true (positions without tokens: value 1 by default).  Goal: the
alternating pattern on 2k variables.  Compares the shortest STRIPS plan (= TG with cheats) with
the pure-move carousel path.  Usage: python3 vernier_strips.py <L> <kmax>"""
import sys
from tg import strips_dist
from ringcar2 import run

L, kmax = int(sys.argv[1]), int(sys.argv[2])
n = L + 1
A = lambda i: (i % L, 1)
def B(j):
    j %= (L + 1); return (L, 0) if j == L else (j, 0)
acts = [(A(i), A(i + 1)) for i in range(L)] + [(B(j), B(j + 1)) for j in range(L + 1)]
for k in range(2, kmax + 1):
    if 2 * k > L: break
    sI = 0
    for i in range(n): sI |= 1 << i          # default value 1 (A side) everywhere, w = 1 (isolated literal)
    for j in range(k, 2 * k): sI &= ~(1 << j)  # B tokens at B_k .. B_{2k-1}
    G = {}
    for i in range(k): G[2 * i] = 1; G[2 * i + 1] = 0
    d = strips_dist(n, acts, sI, G)
    twin = {}
    for i in range(L): twin[('A', i)] = ('B', i); twin[('B', i)] = ('A', i)
    s = frozenset([('A', i) for i in range(k)] + [('B', i) for i in range(k, 2 * k)])
    g = frozenset([('A', 2 * i) for i in range(k)] + [('B', 2 * i + 1) for i in range(k)])
    tx = run(L, L + 1, twin, s, g)
    print("L=%d k=%d: STRIPS shortest plan %s   pure-move carousel path %s" % (L, k, d, None if tx is None else len(tx) - 1), flush=True)
