"""Edelkamp-Jonsson scaling system P_n (arXiv 2602.08708): eccentricity of 0^n (HANDOFF.md section 16).
Literal graph: the twisted cycle 0 -> 1 -> ... -> n-1 -> ~0 -> ~1 -> ... -> ~(n-1) -> 0 plus the chord ~2 -> 0.
Usage: python3 pn.py <n_max>"""
import sys
from collections import deque


def pn(n, chord=True):
    A = [((i - 1, 1), (i, 1)) for i in range(1, n)] + [((i - 1, 0), (i, 0)) for i in range(1, n)]
    A += [((n - 1, 0), (0, 1)), ((n - 1, 1), (0, 0))]
    if chord:
        A.append(((2, 0), (0, 1)))
    return A


def ecc(n, A, start=0):
    dist = {start: 0}; q = deque([start]); far = start
    while q:
        u = q.popleft()
        for (pv, pb), (ev, eb) in A:
            if (u >> pv) & 1 == pb:
                w = u | (1 << ev) if eb else u & ~(1 << ev)
                if w not in dist:
                    dist[w] = dist[u] + 1; q.append(w); far = w
    return dist[far], far, len(dist)


if __name__ == "__main__":
    for n in range(4, int(sys.argv[1]) + 1):
        d, far, cnt = ecc(n, pn(n))
        d2, far2, cnt2 = ecc(n, pn(n, False))
        print(n, "P_n:", d, format(far, "0%db" % n)[::-1], cnt, "| without chord:", d2, cnt2)
