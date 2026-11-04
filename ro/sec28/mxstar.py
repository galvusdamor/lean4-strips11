"""ConjD* on an MX instance encoded as STRIPS-1-1 (Theorem C', mxcheck.py), i.e. in the full token
game with start options (HANDOFF.md section 29).  Works with an arbitrary initial state and a partial
goal: shortest plans to the goal are sampled from the BFS layers, regressed from the goal literals.
Usage (from the project dir): python3 ro/sec28/mxstar.py <mx-instance-file> [N]"""
import sys, re, random
sys.path.insert(0, '.')
from collections import deque, Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import tokens, lit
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
n, acts2, sI, G = encode(toks)
acts = [(a[0], a[1], b[0], b[1]) for a, b in acts2]
print('MX instance: %d tokens, n = %d variables, %d actions' % (len(toks), n, len(acts)))
def ok(s): return all(((s >> v) & 1) == b for v, b in G.items())
dist = {sI: 0}; q = deque([sI]); order = [sI]
while q:
    s = q.popleft()
    for pv, pb, ev, eb in acts:
        if (s >> pv) & 1 != pb: continue
        t = s | (1 << ev) if eb else s & ~(1 << ev)
        if t not in dist: dist[t] = dist[s] + 1; q.append(t); order.append(t)
goals = [s for s in dist if ok(s)]
if not goals: print('unsolvable'); sys.exit()
L = min(dist[s] for s in goals); targets = [s for s in goals if dist[s] == L]
print('shortest plan length', L, 'goal states at that distance', len(targets))
rng = random.Random(7)
def sample(u):
    v = u; pl = []
    while v != sI:
        c = []
        for k, (pv, pb, ev, eb) in enumerate(acts):
            if ((v >> ev) & 1) != eb: continue
            for bit in (0, 1):
                w = (v & ~(1 << ev)) | (bit << ev)
                if dist.get(w, -1) == dist[v] - 1 and (w >> pv) & 1 == pb: c.append((w, k))
        v, k = rng.choice(c); pl.append(k)
    return pl[::-1]
def regress(pl):
    R = {v: b for v, b in G.items()}; kinds = [None] * len(pl)
    for i in range(len(pl) - 1, -1, -1):
        pv, pb, ev, eb = acts[pl[i]]
        if R.get(ev, None) != eb: return None          # irrelevant step: not a shortest plan for G
        del R[ev]
        if R.get(pv, None) == pb: kinds[i] = 'split'
        else: kinds[i] = 'move'; R[pv] = pb
    P0 = [(v, b) for v, b in R.items()]
    steps = [(kinds[i], (acts[a][0], acts[a][1]), (acts[a][2], acts[a][3])) for i, a in enumerate(pl)]
    return P0, steps
res = Counter(); minw = 99
for _ in range(N):
    r = regress(sample(rng.choice(targets)))
    if r is None: res['irrelevant'] += 1; continue
    P0, steps = r; tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [i for i in range(m) if steps[i][0] == 'split' or tk[i][1]]
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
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
