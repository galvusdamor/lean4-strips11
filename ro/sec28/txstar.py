"""ConjD* in TX (fixed start configuration, moves only; HANDOFF.md section 29) on an MX instance
file that contains a run (the start is the run's row 0).  BFS over token configurations; all
shortest runs to the goal configuration are sampled and checked.
Usage (from the project dir): python3 ro/sec28/txstar.py <mx-instance-file> [N]"""
import sys, re, random
sys.path.insert(0, '.')
from collections import deque, Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import tokens
from csep import causal
from mxcheck import encode
text = open(sys.argv[1]).read()
N = int(sys.argv[2]) if len(sys.argv) > 2 else 500
toks = []
for line in text.splitlines():
    m = re.match(r"\s*T(\d+): goal (\d+);(.*)", line)
    if not m: continue
    states = re.findall(r"\[(\d+)(\*?)(?: ~T(\d+)\.(\d+))? ->(\d*)\]", m[3])
    toks.append((int(m[2]), [(st == "*", None if p == "" else (int(p), int(q)), [int(c) for c in arcs])
                             for _, st, p, q, arcs in states]))
row0 = [int(x) for x in re.search(r"^[ \t]*0:((?:[ \t]+\d+)+)", text, re.M)[1].split()]
n, acts2, sI, G = encode(toks)
# variable/literal of each token state, recomputed as in encode
var = {}; k = 0
for t, (_, sts) in enumerate(toks):
    for s, (star, part, _) in enumerate(sts):
        if (t, s) in var: continue
        var[(t, s)] = (k, 1)
        if part: var[part] = (k, 0)
        k += 1
start = frozenset(var[(t, s)] for t, s in enumerate(row0))
goal = frozenset(var[(t, g)] for t, (g, _) in enumerate(toks))
moves = [(a, b) for a, b in acts2]
def succ(P):
    for a, b in moves:
        if a in P and not any(l[0] == b[0] for l in P if l != a):
            yield (a, b), (P - {a}) | {b}
dist = {start: 0}; q = deque([start]); par = {}
while q:
    P = q.popleft()
    for st, Q in succ(P):
        if Q not in dist: dist[Q] = dist[P] + 1; q.append(Q)
if goal not in dist: print('goal unreachable in TX'); sys.exit()
print('TX shortest run length', dist[goal])
rng = random.Random(11); res = Counter(); minw = 99
pred = {}
for P in dist:
    for st, Q in succ(P):
        if dist.get(Q) == dist[P] + 1: pred.setdefault(Q, []).append((P, st))
for _ in range(N):
    Q = goal; steps = []
    while Q != start:
        P, st = rng.choice(pred[Q]); steps.append(('move', st[0], st[1])); Q = P
    steps.reverse()
    P0 = sorted(start); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if tk[i][1]]
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i
                prev = [j for j in range(k1) if p[0] in (steps[j][1][0], steps[j][2][0])]
                base = below[prev[-1]] if prev else 0
                w = sum(1 for f in nov if (below[k2] >> f) & 1 and not (base >> f) & 1)
                res['ConjD* ' + ('ok' if w else 'FAIL')] += 1; minw = min(minw, w)
            prevchg[p] = i
        litlast[p] = e
print(dict(res), 'min witnesses', minw)
