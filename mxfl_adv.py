"""Adversarial search against the MX first/last lemma (HANDOFF.md section 18): annealing over MX
instances (k tokens, m states, random digraphs or cycles) maximising the largest number of visits
of one token to one state (+ run length / 100); every evaluated instance is checked for violations.
Usage: python3 mxfl_adv.py <k> <m> <seconds> <seed> [cyc]"""
import random, sys, time, math
from mxhand import solve
from mxfl import check


def mutate(inst, k, m, cyc, rng):
    arcs, twin, sI, goal = [dict((s, list(v)) for s, v in a.items()) for a in inst[0]], dict(inst[1]), set(inst[2]), list(inst[3])
    r = rng.random()
    if r < 0.35 and not cyc:
        t, s, s2 = rng.randrange(k), rng.randrange(m), rng.randrange(m)
        if s != s2:
            if s2 in arcs[t][s]: arcs[t][s].remove(s2)
            else: arcs[t][s].append(s2)
    elif r < 0.7:
        a = (rng.randrange(k), rng.randrange(m)); b = (rng.randrange(k), rng.randrange(m))
        for x in (a, b):
            if x in twin: y = twin.pop(x); twin.pop(y, None); sI.discard(x); sI.discard(y)
        if a[0] != b[0] and rng.random() < 0.8:
            twin[a] = b; twin[b] = a; sI.add(a if rng.random() < 0.5 else b)
    elif r < 0.85:
        a = (rng.randrange(k), rng.randrange(m))
        if a in twin:
            b = twin[a]
            if a in sI: sI.discard(a); sI.add(b)
            else: sI.discard(b); sI.add(a)
    else:
        goal[rng.randrange(k)] = rng.randrange(m)
    for t in range(k):
        if not any((t, s) in sI for s in range(m)): sI.add((t, 0)); twin.pop((t, 0), None)
    return arcs, twin, sI, goal


def evaluate(inst):
    d, run = solve(*inst, want_run=True)
    if d is None: return -1, 0, None
    b, mx = check(run)
    return mx + d / 100.0, b, run


if __name__ == "__main__":
    k, m, secs, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); cyc = len(sys.argv) > 5
    rng = random.Random(seed)
    arcs = [{s: ([(s + 1) % m] if cyc else [s2 for s2 in range(m) if s2 != s and rng.random() < 0.4]) for s in range(m)} for _ in range(k)]
    inst = (arcs, {}, {(t, 0) for t in range(k)}, [rng.randrange(m) for _ in range(k)])
    sc, _, _ = evaluate(inst); best = (sc, inst); t0 = time.time(); viol = evals = 0
    while time.time() - t0 < secs:
        new = mutate(inst, k, m, cyc, rng); s2, b, run = evaluate(new); evals += 1
        if b:
            viol += 1
            if viol <= 2: print("VIOLATION", new, run)
        T = 0.5 * (1 - (time.time() - t0) / secs) + 0.02
        if s2 >= sc or rng.random() < math.exp((s2 - sc) / T): inst, sc = new, s2
        if sc > best[0]: best = (sc, inst)
    print("k=%d m=%d cyc=%s evals=%d violations=%d best: max visits %d, run %d" % (k, m, cyc, evals, viol, int(best[0]), round((best[0] % 1) * 100)))
