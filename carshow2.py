# isofull replay of a carousel.c result: BFS in the FULL configuration graph; a configuration is
# good if a shortest path to it runs through isolated configurations only.  Takes a farthest good
# configuration, prints per-token moves (tokens tracked by ring order) and optionally the path.
# Usage: python3 carshow2.py <file> [show]
import sys, re
from collections import deque
txt = open(sys.argv[1]).read()
R, L = map(int, re.search(r'R=(\d+) L=(\d+)', txt).groups())
twin = {}
for a, i, b, j in re.findall(r'([A-Z])(\d+)-([A-Z])(\d+)', txt.split('twins:')[1].split('\n')[0]):
    p, q = (ord(a) - 65, int(i)), (ord(b) - 65, int(j)); twin[p] = q; twin[q] = p
start = frozenset((ord(a) - 65, int(i)) for a, i in re.findall(r'([A-Z])(\d+)', txt.split('start:')[1].split('\n')[0]))
def isolated(occ):
    for r in range(R):
        toks = sorted(i for (rr, i) in occ if rr == r)
        if len(toks) < 2: continue
        for a, b in zip(toks, toks[1:] + [toks[0] + L]):
            if not any(twin.get((r, j % L)) in occ for j in range(a + 1, b)): return False
    return True
def moves(occ):
    for (r, i) in occ:
        q = (r, (i + 1) % L)
        if q in occ or twin.get(q) in occ: continue
        yield (r, i), q, frozenset((occ - {(r, i)}) | {q})
dist = {start: 0}; order = [start]; dq = deque([start])
while dq:
    u = dq.popleft()
    for p, q, n in moves(u):
        if n not in dist: dist[n] = dist[u] + 1; order.append(n); dq.append(n)
good = {start: None}
for u in order:
    if u not in good: continue
    for p, q, n in moves(u):
        if dist[n] == dist[u] + 1 and n not in good and isolated(n): good[n] = (u, p, q)
far = max(good, key=lambda c: dist[c])
path = []; u = far
while good[u]: u0, p, q = good[u]; path.append((p, q)); u = u0
path.reverse()
where = {c: c for c in start}; cnt = {c: 0 for c in start}
for p, q in path:
    t = [t for t in where if where[t] == p][0]; where[t] = q; cnt[t] += 1
print('configs', len(dist), 'good', len(good), 'ecc', len(path), ' max laps/token %.2f' % (max(cnt.values()) / L))
for t in sorted(cnt): print('  token start', t, 'moves', cnt[t], 'laps %.2f' % (cnt[t] / L))
if len(sys.argv) > 2:
    cfg = set(start)
    draw = lambda occ: ' | '.join(''.join('X' if (r, i) in occ else ('+' if twin.get((r, i)) in occ else '.') for i in range(L)) for r in range(R))
    print(draw(cfg))
    for p, q in path: cfg = (cfg - {p}) | {q}; print(draw(cfg), '  ', p, '->', q)
# convoys: for every good configuration, along its isolated shortest path, record per variable the
# sequence of rings that enter it; a convoy is two consecutive entries by the same ring
conv = {}; tot = 0
for T in good:
    pth = []; u = T
    while good[u]: u0, p, q = good[u]; pth.append(q); u = u0
    pth.reverse(); seq = {}
    for q in pth:
        if q not in twin: continue
        v = frozenset([q, twin[q]]); seq.setdefault(v, []).append(q[0])
    for v, s in seq.items():
        for x, y in zip(s, s[1:]):
            tot += 1
            if x == y:
                other = [c[0] for c in v if c[0] != x]; key = (x, other[0] if other else x)
                conv[key] = conv.get(key, 0) + 1
print('consecutive entry pairs', tot, ' convoys (ring, other ring of the variable):', conv)
# per-path statistics over all good targets: convoys on the path (ring-ring variables only), moves
maxc = 0; worst = None
for T in good:
    pth = []; u = T
    while good[u]: u0, p, q = good[u]; pth.append(q); u = u0
    pth.reverse(); last = {}; c = 0
    for q in pth:
        if q not in twin: continue
        v = frozenset([q, twin[q]])
        if last.get(v) == q[0]: c += 1
        last[v] = q[0]
    if c > maxc: maxc = c; worst = (len(pth), c)
print('max convoys on one isolated shortest path:', maxc, '(path length, convoys)', worst)
