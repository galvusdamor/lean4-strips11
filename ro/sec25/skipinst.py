# Skip-first-lap test on a saved carousel.c instance: many random isolated walks from its start
# (and from random isolated starts) until every token has made >= L+2 moves.
import random, sys, re
txt = open(sys.argv[1]).read(); T = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
R, L = map(int, re.search(r'R=(\d+) L=(\d+)', txt).groups())
K = list(map(int, re.search(r'k=([\d,]+)', txt).group(1).split(',')))
twin = {}
for a, i, b, j in re.findall(r'([A-Z])(\d+)-([A-Z])(\d+)', txt.split('twins:')[1].split('\n')[0]):
    p, q = (ord(a) - 65) * L + int(i), (ord(b) - 65) * L + int(j); twin[p] = q; twin[q] = p
st = [(ord(a) - 65) * L + int(i) for a, i in re.findall(r'([A-Z])(\d+)', txt.split('start:')[1].split('\n')[0])]
def isolated(occ):
    for r in range(R):
        toks = sorted(c % L for c in occ if c // L == r)
        if len(toks) < 2: continue
        for a, b in zip(toks, toks[1:] + [toks[0] + L]):
            if not any(twin.get(r * L + j % L) in occ for j in range(a + 1, b)): return False
    return True
res = {}; maxcnt = 0
for t in range(T):
    pos = st[:]; start = pos[:]; ev = []; cnt = [0] * len(pos); out = None
    for s in range(20000):
        occ = set(pos); cand = []
        for i, c in enumerate(pos):
            w = (c // L) * L + (c % L + 1) % L
            if w in occ or twin.get(w) in occ: continue
            n = (occ - {c}) | {w}
            if isolated(n): cand.append((i, w))
        if not cand: out = 'stuck'; break
        i, w = rng.choice(cand); pos[i] = w; cnt[i] += 1; ev.append((i, w))
        if min(cnt) >= L + 2: break
    else: out = 'nolap'
    if out is None:
        c2 = [0] * len(pos); cur = start[:]; out = 'ok'
        for i, w in ev:
            c2[i] += 1
            if c2[i] <= L: continue
            occ = {cur[j] for j in range(len(pos)) if j != i}
            if w in occ or twin.get(w) in occ: out = 'INVALID'; break
            cur[i] = w
    res[out] = res.get(out, 0) + 1
print(sys.argv[1].split('/')[-1], res)
