"""Dissect a LapStar violation from mxlap (TX run printed after the instance): events, the window
A = past(a-), B = past(g), the events of B \\ A with exits and choice changes.
Usage (from the project dir): python3 ro/sec28/txlapshow.py <file> <token> <state> <dep1> <dep2>"""
import re, sys
text = open(sys.argv[1]).read(); T, X, D1, D2 = map(int, sys.argv[2:6])
arcs = []; twin = {}
for line in text.splitlines():
    m = re.match(r"\s*T(\d+): goal (\d+);(.*)", line)
    if not m: continue
    t = int(m[1])
    for s, st, p, q, a in re.findall(r"\[(\d+)(\*?)(?: ~T(\d+)\.(\d+))? ->(\d*)\]", m[3]):
        if p: twin[(t, int(s))] = (int(p), int(q))
rows = [tuple(int(x) for x in m[2].split()) for m in re.finditer(r"^\s*(\d+):((?:[ \t]+\d+)+)$", text, re.M)]
k = len(rows[0]); var = {}
def V(t, s):
    if (t, s) not in var:
        var[(t, s)] = len(var) // 1 if (t, s) not in twin or twin[(t, s)] not in var else var[twin[(t, s)]]
        if (t, s) in twin and twin[(t, s)] not in var: var[twin[(t, s)]] = var[(t, s)]
    return var[(t, s)]
ev = []
for i in range(1, len(rows)):
    for t in range(k):
        if rows[i][t] != rows[i - 1][t]: ev.append((t, rows[i - 1][t], rows[i][t], i))
below = []; lastv = {}
for j, (t, s, s2, _) in enumerate(ev):
    b = 1 << j
    for v in {V(t, s), V(t, s2)}:
        if v in lastv: b |= below[lastv[v]]
        lastv[v] = j
    below.append(b)
g = [j for j, e in enumerate(ev) if e[0] == T and e[1] == X and e[3] == D2][0]
a = [j for j, e in enumerate(ev) if e[0] == T and e[1] == X and e[3] == D1][0]
am = max(j for j in range(a) if V(T, X) in (V(ev[j][0], ev[j][1]), V(ev[j][0], ev[j][2])))
print('a-', am, ev[am], 'a', a, ev[a], 'g', g, ev[g])
lastexit = {}; firstdep = set()
for j, (t, s, s2, i) in enumerate(ev):
    tag = []
    if (t, s) not in lastexit: tag.append('FIRST')
    elif lastexit[(t, s)] != s2: tag.append('CHANGE(was ->%d)' % lastexit[(t, s)])
    inA = (below[am] >> j) & 1; inB = (below[g] >> j) & 1
    print('%3d step %2d  T%d %d->%d  var %d->%d  %s %s' % (j, i, t, s, s2, V(t, s), V(t, s2),
          'A' if inA else ('B\\A' if inB else '-'), ' '.join(tag)))
    lastexit[(t, s)] = s2
