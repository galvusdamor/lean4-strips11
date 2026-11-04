# For convoys on isolated shortest paths (all good targets of a carousel.c result): which tokens
# supply the slack?  For a convoy at variable (a on ring A, b on ring B), consecutive A-entries into
# a at t1 (X leaves... ) and t2 with no B-entry into b: when B is dense, report whether, at some time
# in [t1, t2], the B-gap containing b holds the marker of a token from a sweeper ring (or of a
# standing token), versus only dense tokens' markers.
import sys, re
sys.argv = [sys.argv[0], sys.argv[1]]
exec(open('carshow2.py').read().split("far = max(good")[0])
K = {}
for r in range(R): K[r] = sum(1 for (rr, i) in start if rr == r)
stat = {'sweeper-variable': 0, 'dense-dense, sweeper marker in gap': 0, 'dense-dense, only dense markers': 0}
def gap_markers(cfg, r, cell):   # markers (twin positions of occupied cells) in the gap of ring r containing cell
    toks = sorted(i for (rr, i) in cfg if rr == r)
    if len(toks) < 2: return None
    i = cell[1]
    lo = max([t for t in toks if t < i], default=toks[-1] - L); hi = min([t for t in toks if t > i], default=toks[0] + L)
    out = []
    for j in range(lo + 1, hi):
        c = (r, j % L); t = twin.get(c)
        if t in cfg: out.append(t)
    return out
for T in good:
    pth = []; u = T
    while good[u]: u0, p, q = good[u]; pth.append((p, q)); u = u0
    pth.reverse(); cfgs = [set(start)]
    for p, q in pth: cfgs.append((cfgs[-1] - {p}) | {q})
    last = {}
    for step, (p, q) in enumerate(pth):
        if q not in twin: continue
        v = frozenset([q, twin[q]])
        if v in last and last[v][0] == q[0]:
            b = twin[q]; t1 = last[v][1]
            if K[b[0]] < 2: stat['sweeper-variable'] += 1
            else:
                sw = False
                for t in range(t1, step + 2):
                    ms = gap_markers(cfgs[t], b[0], b) or []
                    if any(K[m[0]] < 2 for m in ms): sw = True
                stat['dense-dense, sweeper marker in gap' if sw else 'dense-dense, only dense markers'] += 1
        last[v] = (q[0], step + 1)
print(sys.argv[1].split('/')[-1], stat)
