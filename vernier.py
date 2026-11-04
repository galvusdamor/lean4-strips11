"""Vernier carousels (HANDOFF.md section 23): ring A of length L and ring B of length L + 1 with
twins A i <-> B i (i < L), so B position L is the only passing place.  Start: colours in one
cyclic order; goal: a different order.  Exact BFS; reports moves and laps per token as k grows.
Usage: python3 vernier.py <L> <kmax>"""
import sys
from ringcar2 import run, laps

L, kmax = int(sys.argv[1]), int(sys.argv[2])
for k in range(1, kmax + 1):
    twin = {}
    for i in range(L): twin[('A', i)] = ('B', i); twin[('B', i)] = ('A', i)
    # start: k A-tokens then k B-tokens in consecutive index blocks; goal: alternating colours
    s = frozenset([('A', i) for i in range(k)] + [('B', i) for i in range(k, 2 * k)])
    g = frozenset([('A', 2 * i) for i in range(k)] + [('B', 2 * i + 1) for i in range(k)])
    if 2 * k > L: break
    path = run(L, L + 1, twin, s, g)
    if path is None: print("k=%d unreachable" % k); continue
    lp = laps(path, L, L + 1)
    print("L=%d k=%d (k tokens per ring): shortest path %d, per token %.2f moves = %.2f laps, max laps of one token %d" %
          (L, k, len(path) - 1, (len(path) - 1) / (2 * k), (len(path) - 1) / (2 * k * L), lp[0]), flush=True)
