import sys, re
from collections import deque
txt = open(sys.argv[1]).read().splitlines()
S = int(re.search(r'S=(\d+)', txt[0]).group(1)); tok = int(re.search(r'\(token (\d+)\)', txt[0]).group(1))
lines = [l for l in txt if l.startswith('T')]; k = len(lines)
tw = {}; arc = {}; st = []
for t, l in enumerate(lines):
    st.append(int(re.search(r'start (\d)', l).group(1)))
    for j, part, a in re.findall(r'\[(\d)~(\S+?) ->(\d*)\]', l):
        j = int(j); arc[(t, j)] = [int(x) for x in a]
        if part != '-':
            u, s = re.match(r'T(\d+)\.(\d)', part).groups(); tw[(t, j)] = (int(u), int(s))
target = tuple(int(x) for x in txt[-1].split()[1:])
start = tuple(st)
def nbrs(c):
    for t in range(k):
        for j in arc[(t, c[t])]:
            o = tw.get((t, j))
            if o and c[o[0]] == o[1]: continue
            yield t, c[:t] + (j,) + c[t+1:]
dist = {start: 0}; q = deque([start]); order = [start]
while q:
    c = q.popleft()
    for t, d in nbrs(c):
        if d not in dist: dist[d] = dist[c] + 1; q.append(d); order.append(d)
INF = 10**9; g = {c: INF for c in dist}; g[start] = 0; par = {}
for c in order:
    for t, d in nbrs(c):
        if dist[d] == dist[c] + 1 and g[c] + (t == tok) < g[d]: g[d] = g[c] + (t == tok); par[d] = c
path = [target]
while path[-1] != start: path.append(par[path[-1]])
path = path[::-1]
print('dist', dist[target], 'forced moves of T%d' % tok, g[target])
for t in range(k):
    w = [path[0][t]] + [path[i][t] for i in range(1, len(path)) if path[i][t] != path[i-1][t]]
    print('T%d walk' % t, ''.join(map(str, w)), ' twins', {j: tw.get((t, j)) for j in range(S)})
