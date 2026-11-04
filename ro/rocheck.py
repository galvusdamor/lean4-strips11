import random, sys
from collections import deque
def bfs(k, n1, n0):
    par = {0: None}; q = deque([0])
    while q:
        u = q.popleft()
        for i in range(k):
            if u & n1[i] == n1[i] and u & n0[i] == 0:
                w = u ^ (1 << i)
                if w not in par: par[w] = (u, i); q.append(w)
    return par
def path(par, t):
    p = []
    while par[t]: t, i = par[t]; p.append(i)
    return p[::-1]
random.seed(int(sys.argv[1]))
viol_h = viol_r = tested = cyc = 0; worst = {}
for _ in range(3000):
    k = random.randint(3, 8)
    n1 = [0] * k; n0 = [0] * k; R = {}
    for j in range(k):
        for v in (0, 1):
            if random.random() < 0.8:
                i = random.choice([x for x in range(k) if x != j])
                (n1 if v else n0)[i] |= 1 << j; R[(j, v)] = i
    succ = {j: {R[(j, v)] for v in (0, 1) if (j, v) in R} for j in range(k)}
    def reach(j):
        s = set(); st = [j]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in s: s.add(y); st.append(y)
        s.discard(j); return s
    def h(j, seen=()):
        if j in seen: return float("inf")
        return max([0] + [1 + h(y, seen + (j,)) for y in succ[j]])
    H = [h(j) for j in range(k)]; Rs = [len(reach(j)) for j in range(k)]
    cyclic = any(x == float("inf") for x in H); cyc += cyclic
    par = bfs(k, n1, n0)
    for t in par:
        p = path(par, t); tested += 1
        for j in range(k):
            c = p.count(j)
            if c > max(1, 2 * H[j]): viol_h += 1
            if c > max(1, 2 * Rs[j]):
                viol_r += 1
                if viol_r <= 3: print("reach violation", k, j, c, Rs[j], n1, n0, t)
            key = Rs[j]; worst[key] = max(worst.get(key, 0), c)
print("paths tested", tested, "systems with cyclic reader graph", cyc)
print("violations of c_j <= max(1,2h(j)):", viol_h, "  of c_j <= max(1,2|reach(j)|):", viol_r)
print("max toggles by |reach(j)|:", dict(sorted(worst.items())))
