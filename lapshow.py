# Replay a lapfree.c instance: parse rings/twins/start/target, BFS with labelled tokens, print a
# shortest path to the target and each token's displacement.  Usage: python3 lapshow.py <file> [noiso]
import sys, re
from collections import deque
lines = open(sys.argv[1]).read().split('\n')
iso = len(sys.argv) < 3
def parse(block):
    twin, occ = {}, set(); R = len(block)
    for r, ln in enumerate(block):
        cells = re.findall(r'([X.])(\d+\.\d+|\s{3})', ln.split(':', 1)[1])
        for i, (o, t) in enumerate(cells):
            if o == 'X': occ.add((r, i))
            if t.strip(): a, b = map(int, t.split('.')); twin[(r, i)] = (a, b)
        L = len(cells)
    return R, L, twin, occ
si = lines.index('  start:'); ti = lines.index('  worst target:')
R, L, twin, S0 = parse(lines[si + 1: si + 1 + (ti - si - 1)])
_, _, _, T0 = parse(lines[ti + 1: ti + 1 + (ti - si - 1)])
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
        n = (occ - {(r, i)}) | {q}
        if iso and not isolated(n): continue
        yield (r, i), q, n
start = frozenset(S0); par = {start: None}; dq = deque([start])
while dq:
    u = dq.popleft()
    if u == frozenset(T0): break
    for p, q, n in moves(u):
        n = frozenset(n)
        if n not in par: par[n] = (u, p, q); dq.append(n)
path = []; u = frozenset(T0)
while par[u]: u0, p, q = par[u]; path.append((p, q)); u = u0
path.reverse()
pos = {c: c for c in S0}; disp = {c: 0 for c in S0}   # token named by start cell
where = {c: c for c in S0}
for p, q in path:
    tok = [t for t in where if where[t] == p][0]; where[tok] = q; disp[tok] += 1
print('length', len(path), 'L', L)
for t in sorted(disp): print('token', t, 'moves', disp[t], 'end', where[t])
cfg = set(S0)
def draw(occ):
    return ' | '.join(''.join('X' if (r, i) in occ else '.' for i in range(L)) for r in range(R))
print(draw(cfg))
for p, q in path:
    cfg = (cfg - {p}) | {q}; print(draw(cfg), '  ', p, '->', q)
