# Rigid two-ring walks: how far can two tokens' displacements drift apart?  For random long isolated
# walks, max over token pairs and over time intervals of |d_X - d_Y| (in moves), in units of N.
import random, sys
def walk(N, k, rng, steps):
    pi = [0] + rng.sample(range(1, N), N - 1); posB = {v: i for i, v in enumerate(pi)}
    def alt(occA, occB, order):
        seq = [0 if v in occA else 1 for v in order if v in occA or v in occB]
        return all(seq[i] != seq[(i + 1) % len(seq)] for i in range(len(seq)))
    for _ in range(2000):
        vs = rng.sample(range(N), 2 * k); A = vs[:k]; B = vs[k:]
        if alt(set(A), set(B), list(range(N))) and alt(set(A), set(B), pi): break
    else: return None
    succ = [lambda v: (v + 1) % N, lambda v: pi[(posB[v] + 1) % N]]
    toks = [0] * k + [1] * k; pos = A + B; disp = [[0] for _ in toks]
    for step in range(steps):
        occ = set(pos); cand = []
        for i, r in enumerate(toks):
            w = succ[r](pos[i])
            if w in occ: continue
            nA = {pos[j] for j in range(2 * k) if toks[j] == 0}; nB = {pos[j] for j in range(2 * k) if toks[j] == 1}
            if r == 0: nA = (nA - {pos[i]}) | {w}
            else: nB = (nB - {pos[i]}) | {w}
            if alt(nA, nB, list(range(N))) and alt(nA, nB, pi): cand.append((i, w))
        if not cand: break
        i, w = rng.choice(cand); pos[i] = w
        for j in range(2 * k): disp[j].append(disp[j][-1] + (j == i))
    T = len(disp[0]); best = 0
    for a in range(2 * k):
        for b in range(2 * k):
            if a == b: continue
            d = [disp[a][t] - disp[b][t] for t in range(T)]
            # max over intervals of (d[t2]-d[t1]) = max rise
            lo = d[0]; mr = 0
            for x in d: lo = min(lo, x); mr = max(mr, x - lo)
            best = max(best, mr)
    return best / N, disp[0][-1] / N
N, k, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(9)
mx = 0; long_ = 0
for _ in range(T):
    r = walk(N, k, rng, 3000)
    if r and r[1] > 2: long_ += 1; mx = max(mx, r[0])
print('walks with > 2 laps', long_, 'max drift (laps)', mx)
