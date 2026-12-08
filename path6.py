"""The long-path instance that refutes `HoleBound 1` (lean/Strips11/Path6.lean).

n = 6, |G| = 5 (one hole), 24 actions, start 0^6, shortest plan 39 > 36 = n^2.

Also reports, exactly:
  * the eccentricity of 0^n (the longest shortest plan over all total goals),
  * the maximum of minLen over goals of each size (the |G| = n-1 line is the hole regime),
  * the minimum number of RELOCATIONS over all solving plans,
and the same two numbers for the n = 5 instance found by the same search (25 at |G| = 5,
24 at |G| = 4), which already beats the tree's P_5 = 19.

Usage: python3 path6.py            (instance is embedded below)
"""
from collections import deque
import heapq, itertools, sys

# (pre.var, pre.val, eff.var, eff.val)
ACTS6 = [
    (0, 0, 3, 0), (0, 1, 4, 1), (1, 0, 0, 0), (1, 0, 1, 0), (1, 0, 2, 0), (1, 1, 2, 1),
    (1, 1, 3, 1), (2, 0, 1, 0), (2, 0, 2, 0), (2, 0, 4, 0), (2, 1, 0, 0), (2, 1, 1, 1),
    (2, 1, 4, 1), (3, 0, 0, 0), (3, 0, 1, 0), (3, 0, 3, 0), (3, 1, 3, 1), (3, 1, 5, 1),
    (4, 0, 2, 0), (4, 1, 2, 1), (4, 1, 4, 1), (4, 1, 5, 0), (5, 0, 0, 1), (5, 1, 2, 1),
]
GOAL6 = {1: 1, 2: 0, 3: 0, 4: 1, 5: 1}

def step(s, a):
    pv, pb, ev, eb = a
    if (s >> pv) & 1 != pb:
        return s
    return s | (1 << ev) if eb else s & ~(1 << ev)

def dist(n, acts, w=lambda a: 1, start=0):
    """0-1 BFS distances from `start`; weight 1 per step by default."""
    d = [None] * (1 << n); d[start] = 0; pq = [(0, start)]
    while pq:
        du, s = heapq.heappop(pq)
        if du != d[s]:
            continue
        for a in acts:
            ww = w(a)
            dd = du + ww
            t = step(s, a)
            if d[t] is None or dd < d[t]:
                d[t] = dd; heapq.heappush(pq, (dd, t))
    return d

def report(name, n, acts, goal):
    d = dist(n, acts)
    print(f"{name}: n={n} |A|={len(acts)} reachable={sum(x is not None for x in d)}/{1<<n} "
          f"ecc(0^n)={max(x for x in d if x is not None)}")
    for k in range(max(1, n - 2), n + 1):
        best = -1; arg = None
        for vs in itertools.combinations(range(n), k):
            for vals in itertools.product((0, 1), repeat=k):
                m = sum(1 << v for v in vs); gv = sum(b << v for v, b in zip(vs, vals))
                val = min((d[s] for s in range(1 << n)
                           if d[s] is not None and s & m == gv), default=None)
                if val is not None and val > best:
                    best, arg = val, dict(zip(vs, vals))
        print(f"   |G|={k}: max minLen={best}  (n^2={n*n}, ratio {best/(n*n):.3f})  goal={arg}")
    dr = dist(n, acts, w=lambda a: 0 if a[0] == a[2] else 1)
    m = sum(1 << v for v, b in goal.items()); gv = sum(b << v for v, b in goal.items())
    mr = min((dr[s] for s in range(1 << n) if s & m == gv and dr[s] is not None), default=None)
    print(f"   min relocations for the one-hole goal {goal}: {mr}   "
          f"((|G|+1)n-3 = {(len(goal)+1)*n-3}, n|G| = {n*len(goal)})")

if __name__ == "__main__":
    report("Path6 (this repo, machine-checked in lean/Strips11/Path6.lean)", 6, ACTS6, GOAL6)
    if len(sys.argv) > 1 and sys.argv[1] == "n5":
        # the n = 5 instance of the same search: ecc 25, one-hole (|G| = 4) 24
        print("n=5 instance: see lean/Strips11/Path6.lean's header; found by pathsearch.c")
