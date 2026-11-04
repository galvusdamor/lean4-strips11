"""Check: STRIPS-1-1 shortest plans == shortest runs of the regression token game.

Literal = (var, val).  Action = (pre literal, eff literal), var(pre) may equal var(eff) only as
the self-flip (not v -> v).
Token game: configuration = partial assignment P (var -> val), the literals still needed.
Forward step with action (p -> e), p in P:
  move : P - p + e   (var(e) not assigned in P - p)
  split: P + e       (var(e) not assigned in P, p != e's twin)
Start: any P0 that is a subset of s_I.  Goal: P = G exactly (G full or partial).
"""
import random, sys
from collections import deque
from itertools import product


def strips_dist(n, acts, sI, G):
    # BFS over full states; G partial dict
    start = sI
    dist = {start: 0}
    q = deque([start])
    while q:
        s = q.popleft()
        if all(((s >> v) & 1) == b for v, b in G.items()):
            return dist[s]
        for (pv, pb), (ev, eb) in acts:
            if ((s >> pv) & 1) != pb:
                continue
            t = (s | (1 << ev)) if eb else (s & ~(1 << ev))
            if t not in dist:
                dist[t] = dist[s] + 1
                q.append(t)
    return None


def tg_dist(n, acts, sI, G):
    # configurations as tuples over {None,0,1}; multi-source BFS from all subsets of sI
    goal = tuple(G.get(v) for v in range(n))
    dist = {}
    q = deque()
    for mask in range(1 << n):
        P = tuple(((sI >> v) & 1) if (mask >> v) & 1 else None for v in range(n))
        dist[P] = 0
        q.append(P)
    while q:
        P = q.popleft()
        if P == goal:
            return dist[P]
        for (pv, pb), (ev, eb) in acts:
            if P[pv] != pb:
                continue
            # move
            L = list(P)
            L[pv] = None
            if L[ev] is None:
                L[ev] = eb
                T = tuple(L)
                if T not in dist:
                    dist[T] = dist[P] + 1
                    q.append(T)
            # split
            if P[ev] is None:
                L = list(P)
                L[ev] = eb
                T = tuple(L)
                if T not in dist:
                    dist[T] = dist[P] + 1
                    q.append(T)
    return None


def rand_inst(n, m, partial):
    acts = set()
    while len(acts) < m:
        pv = random.randrange(n)
        pb = random.randrange(2)
        if random.random() < 0.1:
            acts.add(((pv, pb), (pv, 1 - pb)))
            continue
        ev = random.randrange(n)
        if ev == pv:
            continue
        acts.add(((pv, pb), (ev, random.randrange(2))))
    sI = random.randrange(1 << n)
    if partial:
        G = {v: random.randrange(2) for v in range(n) if random.random() < 0.6}
    else:
        G = {v: random.randrange(2) for v in range(n)}
    return sorted(acts), sI, G


if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    bad = 0
    tot = 0
    solv = 0
    for it in range(3000):
        n = random.randint(2, 6)
        m = random.randint(n, 4 * n)
        acts, sI, G = rand_inst(n, m, random.random() < 0.5)
        a = strips_dist(n, acts, sI, G)
        b = tg_dist(n, acts, sI, G)
        tot += 1
        solv += a is not None
        if a != b:
            bad += 1
            if bad < 5:
                print("MISMATCH", n, acts, bin(sI), G, a, b)
    print("tested", tot, "solvable", solv, "mismatches", bad)
