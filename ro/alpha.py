import random, sys
from collections import deque
random.seed(int(sys.argv[1]))
viol = tested = 0; worst = 0
for _ in range(2000):
    k = random.randint(3, 8)
    n1 = [0] * k; n0 = [0] * k; R = {}
    for j in range(k):
        for v in (0, 1):
            if random.random() < 0.85:
                i = random.choice([x for x in range(k) if x != j])
                (n1 if v else n0)[i] |= 1 << j; R[(j, v)] = i
    succ = {j: {R[(j, v)] for v in (0, 1) if (j, v) in R} for j in range(k)}
    def cl(j):
        s = {j}; st = [j]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in s: s.add(y); st.append(y)
        return s
    C = [cl(j) for j in range(k)]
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
        for x in range(k):
            for y in range(x + 1, k):
                s = [b for b in p if b in (x, y)]
                a = sum(1 for u_, v_ in zip(s, s[1:]) if u_ != v_)
                bound = 2 * len(C[x] | C[y]) - 2
                worst = max(worst, a - bound)
                if a > bound:
                    viol += 1
                    if viol <= 3: print("viol", k, x, y, a, bound, sorted(C[x]), sorted(C[y]), p)
print("paths", tested, "alpha violations", viol, "max excess", worst)
