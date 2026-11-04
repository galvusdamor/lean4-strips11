"""Parse an mxadv instance print and show one BFS-shortest run with start options (HANDOFF.md section 30).
Usage: python3 ro/sec28/mxshow.py <file with the 'T0: goal ...' lines>"""
import sys, re, itertools
from collections import deque
toks = []
for line in open(sys.argv[1]):
    m = re.match(r'\s*T(\d+): goal (\d+);(.*)', line)
    if not m: continue
    st = []
    for s, star, part, arcs in re.findall(r'\[(\d+)(\*?)(?: ~T(\d+\.\d+))? ->(\d*)\]', m.group(3)):
        st.append((int(s), star == '*', tuple(map(int, part.split('.'))) if part else None, [int(c) for c in arcs]))
    toks.append((int(m.group(2)), st))
k = len(toks)
starts = [[s for s, star, _, _ in st if star] for _, st in toks]
goal = tuple(g for g, _ in toks)
def ok(c):
    for a in range(k):
        p = toks[a][1][c[a]][2]
        if p and c[p[0]] == p[1]: return False
    return True
src = [c for c in itertools.product(*starts) if ok(c)]
par = {c: None for c in src}; q = deque(src)
while q:
    c = q.popleft()
    if c == goal: break
    for a in range(k):
        for s2 in toks[a][1][c[a]][3]:
            p = toks[a][1][s2][2]
            if p and c[p[0]] == p[1]: continue
            d = c[:a] + (s2,) + c[a + 1:]
            if d not in par: par[d] = c; q.append(d)
run = [goal]
while par[run[-1]] is not None: run.append(par[run[-1]])
run.reverse()
for i, c in enumerate(run): print('  %2d: %s' % (i, ' '.join(map(str, c))))
