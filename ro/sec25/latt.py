# Rigid two-ring systems: is the set of reachable *lifted* configurations closed under
# componentwise min / max of the tokens' own lifts?  (Lattice property => lap-freeness.)
import random, sys, itertools
from collections import deque
def run(N, k, pi, seed):
    rng = random.Random(seed)
    posB = {v: i for i, v in enumerate(pi)}
    def alt(occA, occB, order):
        seq = [0 if v in occA else 1 for v in order if v in occA or v in occB]
        return all(seq[i] != seq[(i + 1) % len(seq)] for i in range(len(seq)))
    # random isolated start
    for _ in range(10000):
        vs = rng.sample(range(N), 2 * k); A = set(vs[:k]); B = set(vs[k:])
        if alt(A, B, list(range(N))) and alt(A, B, pi): break
    else: return None
    A0 = sorted(A); B0 = sorted(B, key=lambda v: posB[v])
    # lifted state: A lifts (positions in A order, increasing), B lifts (positions in B order)
    start = tuple(A0) + tuple(posB[v] for v in B0)
    def decode(s):
        occA = {s[i] % N for i in range(k)}; occB = {pi[s[k + j] % N] for j in range(k)}
        return occA, occB
    def valid(s):
        occA, occB = decode(s)
        if len(occA) < k or len(occB) < k or occA & occB: return False
        if not (alt(occA, occB, list(range(N))) and alt(occA, occB, pi)): return False
        xa = s[:k]; yb = s[k:]
        # lifted order: tokens keep cyclic order and never wrap past each other
        if any(not (xa[i] < xa[i + 1]) for i in range(k - 1)) or not (xa[-1] < xa[0] + N): return False
        if any(not (yb[i] < yb[i + 1]) for i in range(k - 1)) or not (yb[-1] < yb[0] + N): return False
        return True
    seen = {start}; dq = deque([start]); LIM = 2 * N
    while dq:
        s = dq.popleft()
        for i in range(2 * k):
            t = list(s); t[i] += 1; t = tuple(t)
            if t[i] - start[i] > LIM or t in seen: continue
            # the move must also be a legal single step: new cell free (validity covers twin/occupancy)
            if valid(t): seen.add(t); dq.append(t)
    S = list(seen); bad = 0
    for _ in range(4000):
        a, b = rng.choice(S), rng.choice(S)
        mn = tuple(min(p, q) for p, q in zip(a, b)); mx = tuple(max(p, q) for p, q in zip(a, b))
        if mn not in seen or mx not in seen: bad += 1
    return len(S), bad
N, k = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(1); tot = 0; badinst = 0
for trial in range(int(sys.argv[3])):
    pi = [0] + rng.sample(range(1, N), N - 1)
    r = run(N, k, pi, trial)
    if r is None: continue
    tot += 1; badinst += r[1] > 0
    if r[1]: print('pi', pi, 'states', r[0], 'non-closed pairs', r[1])
print('instances', tot, 'non-lattice', badinst)
