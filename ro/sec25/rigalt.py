# Rigid two-ring walks: do the entries into each variable alternate between ring A and ring B?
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
    toks = [0] * k + [1] * k; pos = A + B; last = {v: (0 if v in A else 1 if v in B else None) for v in range(N)}
    conv = 0; ent = 0; moved = [0] * (2 * k)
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
        i, w = rng.choice(cand); pos[i] = w; moved[i] += 1
        if last[w] is not None:
            ent += 1
            if last[w] == toks[i]: conv += 1
        last[w] = toks[i]
    return conv, ent, min(moved) / N
N, k, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(4)
C = E = 0; lapped = 0
for _ in range(T):
    r = walk(N, k, rng, 2000)
    if r: C += r[0]; E += r[1]; lapped += r[2] >= 1
print(N, k, 'entries', E, 'same-ring consecutive entries', C, 'walks where all lapped', lapped)
