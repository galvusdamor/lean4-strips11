"""Gear trains of carousels (HANDOFF.md section 22): three rings A-B-C with cross twins between
A and B and between B and C, several anonymous tokens per ring, exact BFS.  Annealing over twins
and start/goal maximises the laps of one token; reports laps per token for each ring (does the
chain amplify rotation?).  Usage: python3 ringchain.py <seed> <seconds> <L> <kA> <kB> <kC> [dump]"""
import random, sys, time, math, pickle
from collections import deque

rng = random.Random(int(sys.argv[1])); secs = float(sys.argv[2]); L = int(sys.argv[3]); K = dict(zip("ABC", map(int, sys.argv[4:7])))
P = {r: [(r, i) for i in range(L)] for r in "ABC"}


def run(twin, s, g):
    par = {s: None}; q = deque([s])
    while q:
        u = q.popleft()
        if u == g:
            path = [u]
            while par[u] is not None: u = par[u]; path.append(u)
            return path[::-1]
        for p in u:
            p2 = (p[0], (p[1] + 1) % L)
            if p2 in u: continue
            w = (u - {p}) | {p2}; t = twin.get(p2)
            if t is not None and t != p and t in w: continue
            if w not in par: par[w] = u; q.append(w)
    return None


def stats(path):
    moves = {r: 0 for r in "ABC"}; cur = {p: p for p in path[0]}; mv = {p: 0 for p in path[0]}
    for a, b in zip(path, path[1:]):
        src = next(iter(a - b)); dst = next(iter(b - a)); moves[src[0]] += 1
        tok = next(t for t, p in cur.items() if p == src); cur[tok] = dst; mv[tok] += 1
    return max(mv.values()) // L, {r: round(moves[r] / (K[r] * L), 2) for r in "ABC"}


def ok(c, twin): return all(twin.get(p) not in c for p in c)


def conf():
    return frozenset(sum((rng.sample(P[r], K[r]) for r in "ABC"), []))


def score(inst):
    twin, s, g = inst
    if not (ok(s, twin) and ok(g, twin)): return -1, None
    path = run(twin, s, g)
    if path is None: return -1, None
    st = stats(path); return st[0] * 1000 + len(path), st


twin = {}
for x, y in zip(rng.sample(P["A"], L), rng.sample(P["B"], L)):
    if rng.random() < 0.5: twin[x] = y; twin[y] = x
for x, y in zip(rng.sample(P["B"], L), rng.sample(P["C"], L)):
    if x not in twin and rng.random() < 0.9: twin[x] = y; twin[y] = x
inst = (twin, conf(), conf()); sc, st = score(inst); best = (sc, st, inst); t0 = time.time()
while time.time() - t0 < secs:
    tw, s, g = dict(inst[0]), set(inst[1]), set(inst[2]); r = rng.random()
    if r < 0.4:
        a, b = rng.choice([("A", "B"), ("B", "C")]); x, y = rng.choice(P[a]), rng.choice(P[b])
        for z in (x, y):
            if z in tw: w = tw.pop(z); tw.pop(w, None)
        if rng.random() < 0.85: tw[x] = y; tw[y] = x
    else:
        c = s if r < 0.7 else g; x = rng.choice(sorted(c)); y = rng.choice(P[x[0]])
        if y not in c: c.discard(x); c.add(y)
    new = (tw, frozenset(s), frozenset(g)); s2, st2 = score(new)
    T = 300 * (1 - (time.time() - t0) / secs) + 1
    if s2 >= sc or rng.random() < math.exp((s2 - sc) / T): inst, sc = new, s2
    if sc > best[0]: best = (sc, st2, inst)
print("L=%d k=%s best: path %d, max laps of one token %s, laps per token by ring %s" % (L, K, best[0] % 1000, best[1][0] if best[1] else None, best[1][1] if best[1] else None))
if len(sys.argv) > 7: pickle.dump((L, K, best[2]), open(sys.argv[7], "wb"))
