import random, sys
from collections import deque
random.seed(int(sys.argv[1]))
viol = tested = 0; viol_any = 0
for _ in range(2500):
    k = random.randint(3, 8)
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
    par = {0: None}; q = deque([0])
    while q:
        u = q.popleft()
        for i in range(k):
            if u & n1[i] == n1[i] and u & n0[i] == 0:
                w = u ^ (1 << i)
                if w not in par: par[w] = (u, i); q.append(w)
    for t in par:
        p = []; u = t
        while par[u]: u, i = par[u]; p.append(i)
        p.reverse(); tested += 1
        first = {}; last = {}
        for pos, b in enumerate(p):
            first.setdefault(b, pos); last[b] = pos
        special = {pos for pos in first.values()} | {pos for pos in last.values()}
        for j in range(k):
            ts = [pos for pos, b in enumerate(p) if b == j]
            for a, b in zip(ts, ts[1:]):
                inside = [pos for pos in range(a + 1, b) if pos in special and p[pos] in RC[j] and p[pos] != j]
                if not inside:
                    viol += 1
                    if viol <= 3: print("viol k=%d j=%d interval=(%d,%d) path=%s reach=%s" % (k, j, a, b, p, sorted(RC[j])))
print("paths", tested, "intervals without a first/last toggle of reach(j):", viol)
