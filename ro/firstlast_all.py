import random, sys
from collections import deque
random.seed(int(sys.argv[1]))
viol = tested = 0
for _ in range(600):
    k = random.randint(3, 6)
    n1 = [0] * k; n0 = [0] * k; R = {}
    for j in range(k):
        for v in (0, 1):
            if random.random() < 0.85:
                i = random.choice([x for x in range(k) if x != j])
                (n1 if v else n0)[i] |= 1 << j; R[(j, v)] = i
    succ = {j: {R[(j, v)] for v in (0, 1) if (j, v) in R} for j in range(k)}
    def reach(j):
        s = set(); st = [j]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in s: s.add(y); st.append(y)
        return s
    RC = [reach(j) for j in range(k)]
    nb = lambda u: [(u ^ (1 << i), i) for i in range(k) if u & n1[i] == n1[i] and u & n0[i] == 0]
    dist = {0: 0}; q = deque([0])
    while q:
        u = q.popleft()
        for w, i in nb(u):
            if w not in dist: dist[w] = dist[u] + 1; q.append(w)
    def allpaths(t):           # all shortest paths 0 -> t as bit sequences
        if t == 0: return [[]]
        out = []
        for w, i in nb(t):
            if dist.get(w) == dist[t] - 1:
                out += [p + [i] for p in allpaths(w)]
                if len(out) > 400: break
        return out
    for t in dist:
        for p in allpaths(t)[:400]:
            tested += 1
            first = {}; last = {}
            for pos, b in enumerate(p): first.setdefault(b, pos); last[b] = pos
            special = set(first.values()) | set(last.values())
            for j in range(k):
                ts = [pos for pos, b in enumerate(p) if b == j]
                for a, b in zip(ts, ts[1:]):
                    if not any(pos in special and p[pos] in RC[j] and p[pos] != j for pos in range(a + 1, b)):
                        viol += 1
                        if viol <= 3: print("viol", k, j, (a, b), p, sorted(RC[j]))
print("shortest paths tested", tested, "violations", viol)
