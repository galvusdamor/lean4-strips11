"""Reduce long runs using ONLY multi-token two-block shortcuts with K = an H-component
(high-count region with a gap).  Report whether the top region can always be shortened."""
import sys
from collections import Counter
from mtb import mtb
from twoblock import positions, valid
which = sys.argv[1]
src = open('twoblock_test.py').read().split("start = [w[0] for w in walks]")[0]
exec(src)
start = [w[0] for w in walks]
names = [n for n, s, a in toks]
def H_components(run):
    V = Counter((t, s) for t, s in enumerate(start))
    for (t, a, b) in run: V[(t, b)] += 1
    vals = set(V.values()); Rs = max(vals)
    mx = Counter()
    for (t, s), v in V.items(): mx[t] = max(mx[t], v)
    out = []
    for th in sorted(set(mx.values()), reverse=True):
        toksH = {t for t in mx if mx[t] >= th}
        H = {x for x, v in V.items() if x[0] in toksH}
        out.extend(comps_of(toksH, H))
    return Rs, out
def comps_of(toksH, H):
    # components via twin pairs among H states
    par = {t: t for t in toksH}
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for (t, s) in H:
        o = twin.get((t, s))
        if o and o[0] in toksH: par[f(t)] = f(o[0])
    comps = {}
    for t in toksH: comps.setdefault(f(t), set()).add(t)
    return list(comps.values())
run = mv; step = 0
while True:
    Rs, comps = H_components(run)
    pos = positions(run, start); n = len(run); found = None
    for K in comps:
        for t1 in range(n):
            for t2 in range(t1 + 1, n + 1):
                new = mtb(run, start, twin, K, t1, t2, pos)
                if new is not None: found = (K, t1, t2, new); break
            if found: break
        if found: break
    if not found:
        print('STUCK at length', n, 'R*', Rs, 'H-components', [[names[t] for t in K] for K in comps]); break
    K, t1, t2, new = found
    step += 1
    print('step', step, 'R*', Rs, 'K', [names[t] for t in K], 'interval', (t1, t2), 'length', n, '->', len(new), flush=True)
    run = new
