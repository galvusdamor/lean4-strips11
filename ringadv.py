"""Annealing adversary for two carousels with cross twins (HANDOFF.md section 22, obstruction II):
mutate the twin matching and the start/goal configurations of ringcar2's model to maximise the
laps of one token in a shortest path (then path length).
Usage: python3 ringadv.py <seed> <seconds> <LA> <kA> <LB> <kB> [dump.pkl]"""
import random, sys, time, math
from ringcar2 import run, laps

rng = random.Random(int(sys.argv[1])); secs = float(sys.argv[2]); LA, kA, LB, kB = map(int, sys.argv[3:7])
PA = [('A', i) for i in range(LA)]; PB = [('B', j) for j in range(LB)]


def ok(c, twin): return all(twin.get(p) not in c for p in c)


def score(inst):
    twin, s, g = inst
    if not (ok(s, twin) and ok(g, twin)): return -1, None
    path = run(LA, LB, twin, s, g)
    if path is None: return -1, None
    lp = laps(path, LA, LB)
    return lp[0] * 1000 + len(path), lp


def mutate(inst):
    twin, s, g = dict(inst[0]), set(inst[1]), set(inst[2]); r = rng.random()
    if r < 0.4:
        a, b = rng.choice(PA), rng.choice(PB)
        for x in (a, b):
            if x in twin: y = twin.pop(x); twin.pop(y, None)
        if rng.random() < 0.85: twin[a] = b; twin[b] = a
    else:
        c = s if r < 0.7 else g
        x = rng.choice(sorted(c)); pool = PA if x[0] == 'A' else PB
        y = rng.choice(pool)
        if y not in c: c.discard(x); c.add(y)
    return twin, frozenset(s), frozenset(g)


twin = {}
for a, b in zip(rng.sample(PA, min(LA, LB)), rng.sample(PB, min(LA, LB))): twin[a] = b; twin[b] = a
inst = (twin, frozenset(rng.sample(PA, kA) + rng.sample(PB, kB)), frozenset(rng.sample(PA, kA) + rng.sample(PB, kB)))
sc, lp = score(inst); best = (sc, lp); BEST_INST = inst; t0 = time.time()
while time.time() - t0 < secs:
    new = mutate(inst); s2, lp2 = score(new)
    T = 300 * (1 - (time.time() - t0) / secs) + 1
    if s2 >= sc or rng.random() < math.exp((s2 - sc) / T): inst, sc = new, s2
    if sc > best[0]: best = (sc, lp2); BEST_INST = new; print("laps %d (moves of one token %d), path length %d" % (lp2[0], lp2[1], sc % 1000), flush=True)
print("done: max laps %s (LA=%d kA=%d LB=%d kB=%d)" % (best[1], LA, kA, LB, kB))
if len(sys.argv) > 7:
    import pickle; pickle.dump((LA, kA, LB, kB, BEST_INST), open(sys.argv[7], "wb"))
