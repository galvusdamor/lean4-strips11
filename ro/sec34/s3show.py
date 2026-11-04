import sys, re
from collections import deque, Counter
lines = open(sys.argv[1]).read().splitlines()[1:]
k = len(lines); tw = {}; arc = {}; st = []
for t, l in enumerate(lines):
    st.append(int(re.search(r'start (\d)', l).group(1)))
    for j, part, a in re.findall(r'\[(\d)~(\S+?) ->(\d*)\]', l):
        j = int(j); arc[(t, j)] = [int(x) for x in a]
        if part != '-':
            u, s = re.match(r'T(\d+)\.(\d)', part).groups(); tw[(t, j)] = (int(u), int(s))
start = tuple(st); par = {start: None}; q = deque([start]); last = start
while q:
    c = q.popleft(); last = c
    for t in range(k):
        for j in arc[(t, c[t])]:
            o = tw.get((t, j))
            if o and c[o[0]] == o[1]: continue
            d = c[:t] + (j,) + c[t+1:]
            if d not in par: par[d] = c; q.append(d)
path = [last]
while par[path[-1]] is not None: path.append(par[path[-1]])
path = path[::-1]
print('ecc', len(path) - 1)
for t in range(k):
    w = [path[0][t]] + [path[i][t] for i in range(1, len(path)) if path[i][t] != path[i-1][t]]
    print('T%d' % t, ''.join(map(str, w)), 'twins', {j: tw.get((t, j)) for j in range(3)})
seq = []
for i in range(1, len(path)):
    for t in range(k):
        if path[i][t] != path[i-1][t]: seq.append('%d:%d>%d' % (t, path[i-1][t], path[i][t]))
print(' '.join(seq))
