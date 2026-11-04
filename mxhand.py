"""Hand-built MX instances (HANDOFF.md section 13).

An MX instance: tokens with private digraphs, a twin matching on (token, state) pairs, the
s_I literals (start options), and one goal state per token.  `solve` is a BFS over position
tuples and returns the shortest run length (= shortest STRIPS plan by Theorem C').
"""
import sys
from collections import deque
from itertools import product


def solve(arcs, twin, sI, goal, want_run=False):
    """arcs[t]: dict state -> list of states; twin: dict (t, s) -> (t', s'); sI: set of (t, s)."""
    k = len(arcs)
    starts = [[s for s in arcs[t] if (t, s) in sI] for t in range(k)]
    par = {}
    q = deque()
    for P in product(*starts):
        par[P] = None; q.append(P)
    goal = tuple(goal)
    while q:
        P = q.popleft()
        if P == goal:
            run = [P]
            while par[P] is not None:
                P = par[P]; run.append(P)
            return (len(run) - 1, run[::-1]) if want_run else len(run) - 1
        for t in range(k):
            for s2 in arcs[t][P[t]]:
                o = twin.get((t, s2))
                if o is not None and P[o[0]] == o[1]:
                    continue
                T = P[:t] + (s2,) + P[t + 1:]
                if T not in par:
                    par[T] = P; q.append(T)
    return (None, None) if want_run else None


def pair(twin, a, b):
    twin[a] = b; twin[b] = a


def rings(k, top_goal="1", sI_side="c"):
    """Local Chinese rings: bit i is the undirected path 0 - c1 - c2 - 1.
    Twins c1_i <-> 0_{i-1}, c2_i <-> 1_{i-2}.  Start all 0, goal: top bit 1, others 0."""
    path = {"0": ["c1"], "c1": ["0", "c2"], "c2": ["c1", "1"], "1": ["c2"]}
    arcs = [path for _ in range(k)]
    twin = {}
    sI = {(i, "0") for i in range(k)}
    for i in range(k):
        if i >= 1:
            pair(twin, (i, "c1"), (i - 1, "0"))
        if i >= 2:
            pair(twin, (i, "c2"), (i - 2, "1"))
            sI.add((i, "c2") if sI_side == "c" else (i - 2, "1"))
    goal = ["0"] * (k - 1) + [top_goal]
    return arcs, twin, sI, goal


if __name__ == "__main__":
    for side in "c1":
        print("rings, s_I side of (c2_i, 1_{i-2}) =", side, ":",
              [solve(*rings(k, sI_side=side)) for k in range(2, 9)])
