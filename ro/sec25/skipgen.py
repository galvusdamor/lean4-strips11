# General carousels (R rings of length L, K[r] tokens, random cross twins): random walks through
# isolated configurations until every token has made >= L+2 moves; then apply "skip the first lap"
# and check validity (no two tokens on one variable; no two tokens on one cell).  Also: random
# walks WITHOUT isolation as a control.
import random, sys
def trial(R, L, K, rng, iso, steps=30000):
    NP = R * L; twin = {}
    cells = list(range(NP)); rng.shuffle(cells)
    for i in range(0, NP - 1, 2):
        a, b = cells[i], cells[i + 1]
        if a // L != b // L and rng.random() < TP: twin[a] = b; twin[b] = a
    def isolated(occ):
        for r in range(R):
            toks = sorted(c % L for c in occ if c // L == r)
            if len(toks) < 2: continue
            for a, b in zip(toks, toks[1:] + [toks[0] + L]):
                if not any(twin.get(r * L + j % L) in occ for j in range(a + 1, b)): return False
        return True
    for _ in range(3000):
        pos = []
        for r in range(R): pos += [r * L + c for c in rng.sample(range(L), K[r])]
        occ = set(pos)
        if all(twin.get(c) not in occ for c in pos) and (not iso or isolated(occ)): break
    else: return None
    start = pos[:]; ev = []; cnt = [0] * len(pos)
    for s in range(steps):
        occ = set(pos); cand = []
        for i, c in enumerate(pos):
            w = (c // L) * L + (c % L + 1) % L
            if w in occ or twin.get(w) in occ: continue
            n = (occ - {c}) | {w}
            if iso and not isolated(n): continue
            cand.append((i, w))
        if not cand: return None
        i, w = rng.choice(cand); pos[i] = w; cnt[i] += 1; ev.append((i, w))
        if min(cnt) >= L + 2: break
    else: return None
    c2 = [0] * len(pos); cur = start[:]
    for i, w in ev:
        c2[i] += 1
        if c2[i] <= L: continue
        occ = {cur[j] for j in range(len(pos)) if j != i}
        if w in occ or twin.get(w) in occ: return 'INVALID'
        cur[i] = w
    return 'ok'
TP = float(sys.argv[6]) if len(sys.argv) > 6 else 0.85
R, L = int(sys.argv[1]), int(sys.argv[2]); K = list(map(int, sys.argv[3].split(','))); T = int(sys.argv[4]); iso = sys.argv[5] == 'iso'
rng = random.Random(3); res = {}
for _ in range(T):
    r = trial(R, L, K, rng, iso); res[r] = res.get(r, 0) + 1
print(R, L, K, 'iso' if iso else 'noiso', res)
