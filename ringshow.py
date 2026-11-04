"""Replay a dumped two-carousel instance (from ringadv.py ... dump.pkl): print the twin matching,
start/goal, and the shortest path as ring pictures with per-token move counts (HANDOFF.md §22).
Usage: python3 ringshow.py <dump.pkl>"""
import pickle, sys
from ringcar2 import run, laps

LA, kA, LB, kB, (twin, s, g) = pickle.load(open(sys.argv[1], "rb"))
path = run(LA, LB, twin, s, g)
print("LA=%d kA=%d LB=%d kB=%d  shortest path %d, laps/max moves %s" % (LA, kA, LB, kB, len(path) - 1, laps(path, LA, LB)))
print("twins:", sorted((a[1], b[1]) for a, b in twin.items() if a[0] == 'A'))
def pic(c):
    ra = "".join("o" if ('A', i) in c else "." for i in range(LA))
    rb = "".join("o" if ('B', j) in c else "." for j in range(LB))
    return ra + " | " + rb
for i, c in enumerate(path): print("%3d %s" % (i, pic(c)))
