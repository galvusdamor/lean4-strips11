# Rigid two-ring systems: take random isolated walks in which every token completes >= 1 lap;
# apply "skip the first lap" (each token waits at its start cell until its original trajectory
# returns there, then follows it).  Is the result always a valid move sequence (variables hold
# <= 1 token, ring order kept)?  Isolation is NOT required of the modified run (TG does not need it).
import random, sys
def trial(N, k, rng):
    pi = [0] + rng.sample(range(1, N), N - 1); posB = {v: i for i, v in enumerate(pi)}
    def alt(occA, occB, order):
        seq = [0 if v in occA else 1 for v in order if v in occA or v in occB]
        return all(seq[i] != seq[(i + 1) % len(seq)] for i in range(len(seq)))
    for _ in range(2000):
        vs = rng.sample(range(N), 2 * k); A = vs[:k]; B = vs[k:]
        if alt(set(A), set(B), list(range(N))) and alt(set(A), set(B), pi): break
    else: return None
    # tokens: (ring, variable); A-succ v+1, B-succ pi[posB[v]+1]
    succ = [lambda v: (v + 1) % N, lambda v: pi[(posB[v] + 1) % N]]
    toks = [(0, v) for v in A] + [(1, v) for v in B]
    pos = [v for _, v in toks]; start = pos[:]; moves = [0] * len(toks); hist = [[] for _ in toks]  # hist: times of entering cells
    events = []   # (token, newcell)
    for step in range(20000):
        cand = []
        occ = set(pos)
        for i, (r, _) in enumerate(toks):
            w = succ[r](pos[i])
            if w in occ: continue
            newA = {pos[j] for j in range(len(toks)) if toks[j][0] == 0}; newB = {pos[j] for j in range(len(toks)) if toks[j][0] == 1}
            if r == 0: newA = (newA - {pos[i]}) | {w}
            else: newB = (newB - {pos[i]}) | {w}
            if alt(newA, newB, list(range(N))) and alt(newA, newB, pi): cand.append((i, w))
        if not cand: return None
        i, w = rng.choice(cand); pos[i] = w; moves[i] += 1; events.append((i, w))
        if all(m >= N + 2 for m in moves): break
    else: return None
    # skip-first-lap: token i ignores its first N moves (waits at start), then performs the rest
    cnt = [0] * len(toks); cur = start[:]
    for (i, w) in events:
        cnt[i] += 1
        if cnt[i] <= N: continue
        # token i moves from cur[i] to w; check w's variable is free among current positions
        others = {cur[j] for j in range(len(toks)) if j != i}
        if w in others: return ('INVALID', pi, A, B, events)
        cur[i] = w
    return 'ok'
N, k, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(5)
res = {}
for _ in range(T):
    r = trial(N, k, rng)
    key = r if isinstance(r, str) or r is None else 'INVALID'
    res[key] = res.get(key, 0) + 1
    if key == 'INVALID' and res[key] == 1: print('example pi', r[1], 'A', r[2], 'B', r[3])
print(res)
