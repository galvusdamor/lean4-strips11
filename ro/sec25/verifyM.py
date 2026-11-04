# Independent check of the zero-slack M window (instance printed by mxall, k = 4, m = 4).
from collections import deque
from itertools import product
arcs = {0: {0: [3], 1: [0, 2, 3], 2: [1], 3: [2]},
        1: {0: [2, 3], 1: [0], 2: [0, 3], 3: []},
        2: {0: [1], 1: [0, 3], 2: [1, 3], 3: [2]},
        3: {0: [2, 3], 1: [3], 2: [1], 3: [0]}}
tw = {(0, 1): (2, 3), (0, 2): (3, 2), (0, 3): (3, 1), (2, 1): (3, 3), (2, 2): (3, 0)}
tw.update({v: k for k, v in list(tw.items())})
sI = {(0, 3), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)}          # starred states
goal = (1, 3, 2, 1)
def ok(c): return all(tw.get((z, c[z])) not in {(w, c[w]) for w in range(4)} for z in range(4))
starts = [c for c in product(*[[s for s in range(4) if (z, s) in sI] for z in range(4)]) if ok(c)]
dist = {c: 0 for c in starts}; dq = deque(starts)
while dq:
    c = dq.popleft()
    for z in range(4):
        for s in arcs[z][c[z]]:
            d = c[:z] + (s,) + c[z + 1:]
            if ok(d) and d not in dist: dist[d] = dist[c] + 1; dq.append(d)
print('BFS distance to goal:', dist.get(goal))
run = [(3,3,2,3),(2,3,2,3),(1,3,2,3),(0,3,2,3),(0,3,3,3),(0,3,3,0),(0,3,3,2),(0,3,3,1),(0,3,2,1),(0,3,1,1),
       (0,3,0,1),(0,3,0,3),(0,3,0,0),(0,3,1,0),(3,3,1,0),(2,3,1,0),(1,3,1,0),(1,3,1,2),(1,3,1,1),(2,3,1,1),
       (2,3,3,1),(2,3,2,1),(1,3,2,1)]
valid = run[0] in starts and all(ok(c) for c in run) and all(
    sum(a != b for a, b in zip(c, d)) == 1 and d[[i for i in range(4) if c[i] != d[i]][0]] in arcs[[i for i in range(4) if c[i] != d[i]][0]][c[[i for i in range(4) if c[i] != d[i]][0]]]
    for c, d in zip(run, run[1:]))
print('run valid:', valid, 'length', len(run) - 1, 'ends at goal:', run[-1] == goal)
departed = set(); fd = []
for i, (c, d) in enumerate(zip(run, run[1:]), 1):
    z = [k for k in range(4) if c[k] != d[k]][0]
    if (z, c[z]) not in departed: departed.add((z, c[z])); fd.append(i)
    if z == 0 and c[z] == 2: print('T0 departs state 2 at step', i)
print('first departures at steps', fd)
