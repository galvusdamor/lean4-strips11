# Hand-built 2-token MX: t: s1 <-> q -> s2 ; u: path u0 > A(=tw s1) > x > B(=tw q) > y > C(=tw s2) > z
from collections import deque
t_arcs = {'s1': ['q'], 'q': ['s1', 's2'], 's2': []}
u_arcs = {'u0': ['A'], 'A': ['x'], 'x': ['B'], 'B': ['y'], 'y': ['C'], 'C': ['z'], 'z': []}
tw = {'s1': 'A', 'q': 'B', 's2': 'C'}; twi = {v: k for k, v in tw.items()}
start, goal = ('s1', 'u0'), ('s2', 'z')
par = {start: None}; dq = deque([start])
while dq:
    c = dq.popleft()
    if c == goal: break
    a, b = c
    for n in t_arcs[a]:
        if tw.get(n) != b and (n, b) not in par: par[(n, b)] = c; dq.append((n, b))
    for n in u_arcs[b]:
        if twi.get(n) != a and (a, n) not in par: par[(a, n)] = c; dq.append((a, n))
p = []; c = goal
while c: p.append(c); c = par[c]
print(len(p) - 1, list(reversed(p)))
