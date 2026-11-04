"""Annealing over cycle-cover instances (every literal on one simple directed cycle) maximising the
eccentricity of s_I = 0^n; checks the per-phase unused-arc property on the 40 farthest targets of
every accepted instance (HANDOFF.md section 20).  Genome: a cyclic order of the 2n literals cut
into cycles.  Usage: python3 cyctg_adv.py <n> <seconds> <seed> [single]   (single: check every cycle on its own)"""
import random, sys, time, math
from collections import deque
from revisits import tg_run
from cyctg import groups


def build(order, cuts):
    cycles = []; prev = 0
    for c in sorted(cuts) + [len(order)]:
        if c - prev >= 2: cycles.append(order[prev:c])
        prev = c
    acts = [(c[j], c[(j + 1) % len(c)]) for c in cycles for j in range(len(c))]
    return acts, cycles


def ecc(n, acts):
    par = {0: None}; q = deque([0]); last = 0
    while q:
        u = q.popleft(); last = u
        for (pv, pb), (ev, eb) in acts:
            if (u >> pv) & 1 == pb:
                w = u | (1 << ev) if eb else u & ~(1 << ev)
                if w not in par: par[w] = u; q.append(w)
    d = 0; u = last
    while par[u] is not None: u = par[u]; d += 1
    return d, list(par)


def check(n, acts, cycles, targets, single=False):
    G = [[ci] for ci in range(len(cycles))] if single else groups(cycles); bad = 0
    for t in targets:
        P0, steps = tg_run(n, acts, t, 0)
        phases = [[]]
        for kind, p, e in steps:
            if kind == "split": phases.append([])
            else: phases[-1].append((p, e))
        for ph in phases:
            used = set(ph)
            for g in G:
                arcs = [(c[j], c[(j + 1) % len(c)]) for ci in g for c in [cycles[ci]] for j in range(len(c))]
                if all(a in used for a in arcs): bad += 1
    return bad


if __name__ == "__main__":
    SINGLE = len(sys.argv) > 4
    n, secs = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
    order = [(v, b) for v in range(n) for b in (0, 1)]; rng.shuffle(order)
    cuts = set(rng.sample(range(1, 2 * n), rng.randint(0, 3)))
    acts, cycles = build(order, cuts); sc, reach = ecc(n, acts); best = (sc, order[:], set(cuts)); t0 = time.time(); bad = 0; checked = 0
    while time.time() - t0 < secs:
        o2 = order[:]; c2 = set(cuts); r = rng.random()
        if r < 0.6: i, j = rng.sample(range(2 * n), 2); o2[i], o2[j] = o2[j], o2[i]
        elif r < 0.8: c2 ^= {rng.randrange(1, 2 * n)}
        else: i = rng.randrange(2 * n); x = o2.pop(i); o2.insert(rng.randrange(2 * n), x)
        a2, cy2 = build(o2, c2); s2, reach2 = ecc(n, a2)
        T = 2.0 * (1 - (time.time() - t0) / secs) + 0.05
        if s2 >= sc or rng.random() < math.exp((s2 - sc) / T):
            order, cuts, sc = o2, c2, s2
            if s2 >= best[0] - 2:
                bad += check(n, a2, cy2, reach2[-40:], SINGLE); checked += 1
            if sc > best[0]: best = (sc, order[:], set(cuts))
    acts, cycles = build(best[1], best[2])
    print("n=%d best eccentricity %d  cycles %s  instances checked %d  phase violations %d" % (n, best[0], [len(c) for c in cycles], checked, bad))


def laps(n, acts, cycles, targets):
    """Largest number of complete laps a single token makes within one pure-move phase."""
    cyc_of = {l: c for c in cycles for l in c}; best = 0
    for t in targets:
        P0, steps = tg_run(n, acts, t, 0)
        at = {l: i for i, l in enumerate(P0.items())}; nt = len(at); mv = {}
        for kind, p, e in steps:
            if kind == "split":
                mv = {}; T = nt; nt += 1           # new phase: reset per-phase move counts
            else:
                T = at.pop(p); mv[T] = mv.get(T, 0) + 1
                best = max(best, mv[T] // len(cyc_of[e]))
            at[e] = T
    return best
