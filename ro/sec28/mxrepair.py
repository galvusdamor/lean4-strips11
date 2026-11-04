"""How start options repair a TX LapStar violation (HANDOFF.md section 30).  Input: an MXCLOSE block
from mxlap (instance + TX run, row 0 = fixed start).  Prints the TX and MX (start options) lengths,
the starts of an MX shortest run, and that run.
Usage (from the project dir): python3 ro/sec28/mxrepair.py <file> [block index, default last]"""
import re, sys
sys.path.insert(0, '.')
from mxhand import solve
text = open(sys.argv[1]).read()
blocks = re.split(r"(?m)^MXCLOSE: ", text)[1:]
blk = blocks[int(sys.argv[2]) if len(sys.argv) > 2 else -1]
arcs = []; twin = {}; sI = set(); goal = []
for line in blk.splitlines():
    m = re.match(r"\s*T(\d+): goal (\d+);(.*)", line)
    if not m: continue
    t = int(m[1]); goal.append(int(m[2])); d = {}
    for s, st, p, q, a in re.findall(r"\[(\d+)(\*?)(?: ~T(\d+)\.(\d+))? ->(\d*)\]", m[3]):
        s = int(s); d[s] = [int(c) for c in a]
        if st: sI.add((t, s))
        if p: twin[(t, s)] = (int(p), int(q))
    arcs.append(d)
rows = [tuple(int(x) for x in mm[1].split()) for mm in re.finditer(r"(?m)^\s*\d+:((?:[ \t]+\d+)+)$", blk)]
print(blk.splitlines()[0])
for line in blk.splitlines()[1:len(arcs) + 1]: print(line)
dT, runT = solve(arcs, twin, {(t, s) for t, s in enumerate(rows[0])}, goal, want_run=True)
dM, runM = solve(arcs, twin, sI, goal, want_run=True)
print('TX length', dT, 'start', runT[0]); print('MX length', dM, 'start', runM[0])
print('tokens with a different start:', [t for t in range(len(arcs)) if runT[0][t] != runM[0][t]])
for i, r in enumerate(runM): print('  MX %2d:' % i, *r)
# LapStar windows with 0 witnesses in the TX run (rows), as in mxlap.c lapcheck
def var(t, s): return min((t, s), twin[(t, s)]) if (t, s) in twin else (t, s)
def viol(rows):
    ev = [(t, r0[t], r1[t]) for r0, r1 in zip(rows, rows[1:]) for t in range(len(r0)) if r0[t] != r1[t]]
    below = []; lastv = {}; seen = set(); fd = []; ldep = {}; prevv = []; out = []
    for j, (t, s, s2) in enumerate(ev):
        b = 1 << j; prevv.append(lastv.get(var(t, s)))
        for v in {var(t, s), var(t, s2)}:
            if v in lastv: b |= below[lastv[v]]
            lastv[v] = j
        below.append(b); fd.append((t, s) not in seen); seen.add((t, s))
        if (t, s) in ldep:
            a = ldep[(t, s)]; am = prevv[a]; base = below[am] if am is not None else 0
            if not any(fd[f] and (b >> f) & 1 and not (base >> f) & 1 for f in range(j + 1)):
                gam = [f for f in range(j + 1) if (b >> f) & 1 and not (base >> f) & 1]
                out.append((t, s, a, j, [ev[f] for f in gam]))
        ldep[(t, s)] = j
    return ev, out
evT, vT = viol(rows)
print('TX violations:', len(vT))
for t, s, a, g, gam in vT[:3]: print('  token', t, 'state', s, 'events', a, g, 'Γ:', gam)
evM, vM = viol(runM); print('MX run violations:', len(vM))
