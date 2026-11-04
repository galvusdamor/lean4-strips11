"""First/last lemma and Lemma S on structured read-once systems (HANDOFF.md section 17): layered systems and
random perturbations of the window-2 chain, k up to 12, all BFS-tree shortest paths from 0^k.
Usage: python3 ro/firstlast_struct.py <seed>"""
import random, sys
from collections import deque


badS = [0]


def check(k, n1, n0):
    R = {}
    for i in range(k):
        for j in range(k):
            if (n1[i] >> j) & 1: R[(j, 1)] = i
            if (n0[i] >> j) & 1: R[(j, 0)] = i
    succ = {j: {R[(j, v)] for v in (0, 1) if (j, v) in R} for j in range(k)}
    RC = []
    for j in range(k):
        s = set(); st = [j]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in s: s.add(y); st.append(y)
        s.discard(j); RC.append(s)
    par = {0: None}; q = deque([0]); order = []
    while q:
        u = q.popleft(); order.append(u)
        for i in range(k):
            if u & n1[i] == n1[i] and u & n0[i] == 0:
                w = u ^ (1 << i)
                if w not in par: par[w] = (u, i); q.append(w)
    bad = 0
    for t in order[-300:]:                      # the farthest states
        p = []; u = t
        while par[u]: u, i = par[u]; p.append(i)
        p.reverse()
        first = {}; last = {}
        for pos, b in enumerate(p): first.setdefault(b, pos); last[b] = pos
        special = set(first.values()) | set(last.values())
        T = {b: [pos for pos, x in enumerate(p) if x == b] for b in range(k)}
        for j in range(k):
            ts = T[j]
            for a, b in zip(ts, ts[1:]):
                if not any(pos in special and p[pos] in RC[j] for pos in range(a + 1, b)):
                    bad += 1
                v = len([x for x in ts if x <= a]) % 2
                r = R.get((j, v))
                inI = [pos for pos in T[r] if a < pos < b] if r is not None else []
                if len(inI) == 1 and inI[0] not in (T[r][0], T[r][-1]):
                    badS[0] += 1
    return bad, len(par)


def readonce_ok(k, n1, n0):
    for j in range(k):
        if sum((n1[i] >> j) & 1 for i in range(k)) > 1 or sum((n0[i] >> j) & 1 for i in range(k)) > 1: return False
    return all(not (((n1[i] | n0[i]) >> i) & 1) for i in range(k))


if __name__ == "__main__":
    random.seed(int(sys.argv[1])); total = 0; systems = 0
    for w, d in ((2, 5), (3, 4), (4, 3), (2, 6)):
        k = w * d; n1 = [0] * k; n0 = [0] * k
        for l in range(1, d):
            for a in range(w):
                n1[l * w + a] |= 1 << ((l - 1) * w + a); n0[l * w + a] |= 1 << ((l - 1) * w + (a + 1) % w)
        b, cnt = check(k, n1, n0); total += b; systems += 1
        print("layered w=%d d=%d: violations %d (states %d)" % (w, d, b, cnt))
    for _ in range(60):
        k = random.randint(8, 12)
        n1 = [0] + [1 << (i - 1) for i in range(1, k)]
        n0 = [0, 0] + [1 << (i - 2) for i in range(2, k)]
        for _ in range(random.randint(1, 6)):          # random read-once perturbations
            j, v, i = random.randrange(k), random.randrange(2), random.randrange(k)
            m1, m0 = n1[:], n0[:]
            for x in range(k):                          # remove the current reader of (j, v)
                if v: m1[x] &= ~(1 << j)
                else: m0[x] &= ~(1 << j)
            if i != j:
                if v: m1[i] |= 1 << j
                else: m0[i] |= 1 << j
            if readonce_ok(k, m1, m0): n1, n0 = m1, m0
        b, cnt = check(k, n1, n0); total += b; systems += 1
    print("systems", systems, "total FL violations", total, "Lemma S violations", badS[0])
