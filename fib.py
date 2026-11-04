"""Fibonacci gear family: can two-level fan-in make shortest STRIPS-1-1 plans exponential?

Token T_i (i = 0 bottom .. k-1 top) lives on a private directed cycle made of segments
U1 U2 D1 D2 (each of length s, segments without partner omitted).  U1 of T_i is the twin of
D1 of T_{i+1}, U2 of T_i the twin of D2 of T_{i+2}; `rev` reverses the pairing order.  Twins
are one variable, so T_i on a U1 literal blocks T_{i+1} on the paired D1 literal and vice versa.
Literals without partner have their twin outside every track.

s_I: the start literal of every track, and for each paired variable the literal on the side
`side` ("U" or "D").  Each track's component has |G ∩ K| = 1, so a run holds exactly one token
per track (tokens never disappear; splits stay inside the component).  TG is therefore TX with
each token starting anywhere in s_I ∩ track.  Goals: T_{k-1} at the far end of its cycle,
every other token back on its start literal.  Usage: python3 fib.py
"""
import sys
from collections import deque
from itertools import product


def build(k, s, order, rev, side):
    tracks, twin = [], {}
    for i in range(k):
        segs = {"U1": i + 1 < k, "U2": i + 2 < k, "D1": i >= 1, "D2": i >= 2}
        tracks.append([(i, g, t) for g in order if segs[g] for t in range(s)])
    for i in range(k):
        for g, d, j in (("U1", "D1", i + 1), ("U2", "D2", i + 2)):
            if j < k:
                for t in range(s):
                    a, b = (i, g, t), (j, d, s - 1 - t if rev else t)
                    twin[a] = b; twin[b] = a
    sI = set()
    for i, tr in enumerate(tracks):
        sI.add(tr[0])
        for l in tr:
            if l in twin and l[1][0] == side and twin[l] != tracks[twin[l][0]][0] and l != tr[0]:
                sI.add(l)
    starts = [[p for p, l in enumerate(tr) if l in sI] for tr in tracks]
    goal = tuple(0 if i < k - 1 else len(tracks[i]) // 2 for i in range(k))
    return tracks, twin, starts, goal


def solve(k, s, order, rev, side):
    tracks, twin, starts, goal = build(k, s, order, rev, side)
    pos = [{l: p for p, l in enumerate(tr)} for tr in tracks]
    def free(P, i, l):
        if l not in twin:
            return True
        j = twin[l][0]
        return tracks[j][P[j]] != twin[l]
    par = {}
    q = deque()
    for P in product(*starts):
        if all(free(P, i, tracks[i][P[i]]) for i in range(k)):
            par[P] = None; q.append(P)
    while q:
        P = q.popleft()
        if P == goal:
            steps = [0] * k; d = 0
            while par[P] is not None:
                P, i = par[P]; steps[i] += 1; d += 1
            return d, steps
        for i in range(k):
            nxt = (P[i] + 1) % len(tracks[i])
            if free(P, i, tracks[i][nxt]):
                T = P[:i] + (nxt,) + P[i + 1:]
                if T not in par:
                    par[T] = (P, i); q.append(T)
    return None, None


if __name__ == "__main__":
    orders = ["U1 U2 D1 D2", "U1 D1 U2 D2", "U1 D2 U2 D1", "D1 U1 D2 U2"]
    for s in (1, 2):
        for o in orders:
            for rev in (False, True):
                for side in "UD":
                    row = []
                    for k in range(2, 7 if s == 2 else 8):
                        d, st = solve(k, s, o.split(), rev, side)
                        row.append(d)
                    print("s=%d order=%-12s rev=%d sI-side=%s  L(k=2..) =" % (s, o, rev, side), row)
                    sys.stdout.flush()
