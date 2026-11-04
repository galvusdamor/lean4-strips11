"""(★★) reduction of a TX LapStar violation (HANDOFF.md section 30): restrict the TX run to past(g),
compute its end configuration Q, and compare shortest runs to Q from the fixed start (TX) and with
start options (MX).  Prints an MX shortest run to Q.
Usage (from the project dir): python3 ro/sec28/corecut.py <mxclose-file> <token> <state> <a-event> <g-event>"""
import re, sys
sys.path.insert(0, '.')
from mxhand import solve
text = open(sys.argv[1]).read(); T, X, A, Gv = map(int, sys.argv[2:6])
arcs = []; twin = {}; sI = set()
for line in text.splitlines():
    m = re.match(r"\s*T(\d+): goal (\d+);(.*)", line)
    if not m: continue
    t = int(m[1]); d = {}
    for s, st, p, q, a in re.findall(r"\[(\d+)(\*?)(?: ~T(\d+)\.(\d+))? ->(\d*)\]", m[3]):
        s = int(s); d[s] = [int(c) for c in a]
        if st: sI.add((t, s))
        if p: twin[(t, s)] = (int(p), int(q))
    arcs.append(d)
rows = [tuple(int(x) for x in mm[1].split()) for mm in re.finditer(r"(?m)^\s*\d+:((?:[ \t]+\d+)+)$", text)]
k = len(arcs)
def var(t, s): return min((t, s), twin[(t, s)]) if (t, s) in twin else (t, s)
ev = [(t, r0[t], r1[t]) for r0, r1 in zip(rows, rows[1:]) for t in range(k) if r0[t] != r1[t]]
below = []; lastv = {}
for j, (t, s, s2) in enumerate(ev):
    b = 1 << j
    for v in {var(t, s), var(t, s2)}:
        if v in lastv: b |= below[lastv[v]]
        lastv[v] = j
    below.append(b)
past = [j for j in range(len(ev)) if (below[Gv] >> j) & 1]
Q = list(rows[0])
for j in past: Q[ev[j][0]] = ev[j][2]
print('|past(g)| =', len(past), 'events; Q =', tuple(Q))
print('past(g):', [ev[j] for j in past])
dT = solve(arcs, twin, {(t, s) for t, s in enumerate(rows[0])}, Q)
dM, runM = solve(arcs, twin, sI, Q, want_run=True)
print('shortest to Q: TX', dT, ' MX', dM, ' start options', sorted(sI))
for i, r in enumerate(runM): print('  MX %2d:' % i, *r)
