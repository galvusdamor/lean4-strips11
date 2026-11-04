"""Lemma S test (HANDOFF.md section 17) on all shortest paths of small random read-once systems:
if r = R(j, v) toggles exactly once inside a j-interval of value v, that toggle is r's first or last.
Usage: python3 ro/lemmaS.py <seed>"""
import random, sys
from collections import deque, Counter
random.seed(int(sys.argv[1])); stats = Counter(); shown = 0
for _ in range(700):
    k = random.randint(3, 6)
    n1 = [0] * k; n0 = [0] * k; R = {}
    for j in range(k):
        for v in (0, 1):
            if random.random() < 0.85:
                i = random.choice([x for x in range(k) if x != j])
                (n1 if v else n0)[i] |= 1 << j; R[(j, v)] = i
    nb = lambda u: [(u ^ (1 << i), i) for i in range(k) if u & n1[i] == n1[i] and u & n0[i] == 0]
    dist = {0: 0}; q = deque([0])
    while q:
        u = q.popleft()
        for w, i in nb(u):
            if w not in dist: dist[w] = dist[u] + 1; q.append(w)
    def allpaths(t, cap=300):
        if t == 0: return [[]]
        out = []
        for w, i in nb(t):
            if dist.get(w) == dist[t] - 1:
                out += [p + [i] for p in allpaths(w, cap)]
                if len(out) > cap: break
        return out
    for t in dist:
        for p in allpaths(t)[:300]:
            T = {b: [pos for pos, x in enumerate(p) if x == b] for b in range(k)}
            for j in range(k):
                for a, b in zip(T[j], T[j][1:]):
                    v = len([x for x in T[j] if x <= a]) % 2
                    r = R.get((j, v))
                    inI = [pos for pos in T[r] if a < pos < b]
                    if len(inI) == 1:
                        ok = inI[0] in (T[r][0], T[r][-1])
                        stats["once, first/last" if ok else "once, MID (violation)"] += 1
                        if not ok and shown < 2: shown += 1; print("violation", k, j, (a, b), r, p, n1, n0)
                    else:
                        stats["twice or more"] += 1
print(dict(stats))
