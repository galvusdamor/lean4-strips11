"""Engine + two-lane track (HANDOFF.md section 16).  The hub of the n = 11 maxflip instance
(variables 5, 6, 7, 8, 10 renamed h0..h4) emits + tokens via h0 -> c1 and - tokens via ~h3 -> ~c1
into a two-lane track c1 -> ... -> cL (lanes on the same variables).  Goal: hub as in the instance,
track alternating, ending with + at cL.  Prints the shortest plan length for each L.
Usage: python3 engine.py <Lmax>"""
import sys
from collections import deque


def instance(L):
    # hub variables: h0=5, h1=6, h2=7, h3=8, h4=10 ; track variables c1..cL = 5..5+L-1
    H = {"5": 0, "6": 1, "7": 2, "8": 3, "10": 4}
    lit = lambda s: (H[s.lstrip("~")], 0 if s.startswith("~") else 1)
    hub = "7->~5 6->10 10->~7 8->~10 10->6 ~5->~10 ~10->~6 ~7->10 ~10->7 7->8 ~6->5 ~6->~8"
    acts = [tuple(map(lit, a.split("->"))) for a in hub.split()]
    c = lambda i, b: (4 + i, b)
    acts += [((0, 1), c(1, 1)), ((3, 0), c(1, 0))]
    acts += [(c(i, b), c(i + 1, b)) for i in range(1, L) for b in (0, 1)]
    n = 5 + L
    goal = {0: 1, 1: 1, 2: 1, 3: 1, 4: 1}
    for i in range(1, L + 1):
        goal[4 + i] = 1 if (L - i) % 2 == 0 else 0
    return n, acts, goal


def shortest(n, acts, goal, start=0):
    gm = sum(1 << v for v in goal); gv = sum(b << v for v, b in goal.items())
    dist = {start: 0}; q = deque([start])
    while q:
        u = q.popleft()
        if u & gm == gv: return dist[u]
        for (pv, pb), (ev, eb) in acts:
            if (u >> pv) & 1 == pb:
                w = u | (1 << ev) if eb else u & ~(1 << ev)
                if w not in dist: dist[w] = dist[u] + 1; q.append(w)
    return None


if __name__ == "__main__":
    prev = None
    for L in range(1, int(sys.argv[1]) + 1):
        n, acts, goal = instance(L)
        d = shortest(n, acts, goal)
        print("L=%d n=%d shortest=%s diff=%s" % (L, n, d, None if prev is None or d is None else d - prev)); prev = d
