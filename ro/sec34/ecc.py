"""For an MX instance (arcs, twin) and every choice of s_I sides, multi-source BFS from all start
configurations; report the maximum finite distance (= longest shortest run over all goals)."""
import sys, itertools
from collections import deque

def ecc_all(arcs, twin, private_start, limit=None):
    k = len(arcs)
    st = [list(a) for a in arcs]
    idx = [{s: i for i, s in enumerate(st[t])} for t in range(k)]
    succ = [[[idx[t][s2] for s2 in arcs[t][s]] for s in st[t]] for t in range(k)]
    tw = [[None] * len(st[t]) for t in range(k)]
    for (t, s), (u, s2) in twin.items(): tw[t][idx[t][s]] = (u, idx[u][s2])
    pairs = sorted({tuple(sorted((a, b))) for a, b in twin.items()})
    best = (-1, None)
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        sI = {p[b] for p, b in zip(pairs, bits)} | set(private_start)
        starts = [[idx[t][s] for s in st[t] if (t, s) in sI] for t in range(k)]
        if any(not x for x in starts): continue
        dist = {}
        q = deque()
        for P in itertools.product(*starts):
            ok = all(tw[t][P[t]] is None or P[tw[t][P[t]][0]] != tw[t][P[t]][1] for t in range(k))
            if ok and P not in dist: dist[P] = 0; q.append(P)
        mx, arg = 0, None
        while q:
            P = q.popleft(); d = dist[P]
            if d > mx: mx, arg = d, P
            for t in range(k):
                for s2 in succ[t][P[t]]:
                    o = tw[t][s2]
                    if o is not None and P[o[0]] == o[1]: continue
                    T = P[:t] + (s2,) + P[t + 1:]
                    if T not in dist: dist[T] = d + 1; q.append(T)
        if mx > best[0]:
            best = (mx, (sorted(sI), tuple(st[t][arg[t]] for t in range(k))))
    return best
