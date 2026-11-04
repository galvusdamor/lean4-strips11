"""First/last test for MX runs (HANDOFF.md section 18): between consecutive visits of token t to
state s, does some (token, state) pair have its first or last visit?  If always, MX runs have
length at most M(2M + 1) for M states in total.  Input: mx.c output files.
Usage: python3 mxfl.py <mx output files>"""
import sys
from mxcheck import parse
from mxhand import solve


def to_solve_args(toks):
    arcs = [{s: arcs_ for s, (_, _, arcs_) in enumerate(sts)} for _, sts in toks]
    twin = {(t, s): part for t, (_, sts) in enumerate(toks) for s, (_, part, _) in enumerate(sts) if part}
    sI = set()
    for t, (_, sts) in enumerate(toks):
        for s, (star, part, _) in enumerate(sts):
            if star: sI.add((t, s))
    goal = [g for g, _ in toks]
    return arcs, twin, sI, goal


def check(run):
    k = len(run[0]); E = {}
    for t in range(k): E.setdefault((t, run[0][t]), []).append(0)
    for i in range(1, len(run)):
        for t in range(k):
            if run[i][t] != run[i - 1][t]: E.setdefault((t, run[i][t]), []).append(i)
    special = {}
    for key, ts in E.items():
        special.setdefault(ts[0], set()).add(key); special.setdefault(ts[-1], set()).add(key)
    bad = 0
    for key, ts in E.items():
        for a, b in zip(ts, ts[1:]):
            if not any(k2 != key for i in range(a + 1, b + 1) for k2 in special.get(i, ())): bad += 1
    return bad, max(len(ts) for ts in E.values())


if __name__ == "__main__":
    tot = 0
    for f in sys.argv[1:]:
        L, toks = parse(open(f).read())
        if L <= 0: continue
        arcs, twin, sI, goal = to_solve_args(toks)
        d, run = solve(arcs, twin, sI, goal, want_run=True)
        bad, mx = check(run); tot += bad
        print(f.split("/")[-1], "k=%d run=%d violations=%d max visits=%d states=%d" % (len(toks), d, bad, mx, sum(len(s) for _, s in toks)))
    print("total violations", tot)


def random_mx(k, m, cyc, rng):
    """Random MX instance: k tokens with m states; directed cycle or random digraph; random twin
    matching across tokens; each pair puts one side into s_I; unpaired home = state 0."""
    if cyc:
        arcs = [{s: [(s + 1) % m] for s in range(m)} for _ in range(k)]
    else:
        arcs = [{s: [s2 for s2 in range(m) if s2 != s and rng.random() < 0.35] for s in range(m)} for _ in range(k)]
    slots = [(t, s) for t in range(k) for s in range(m)]; rng.shuffle(slots)
    twin = {}; sI = set()
    while len(slots) >= 2:
        a = slots.pop()
        cand = [b for b in slots if b[0] != a[0]]
        if not cand or rng.random() < 0.25: continue
        b = rng.choice(cand); slots.remove(b); twin[a] = b; twin[b] = a
        sI.add(a if rng.random() < 0.5 else b)
    for t in range(k):
        if (t, 0) not in twin: sI.add((t, 0))
    goal = [rng.randrange(m) for _ in range(k)]
    return arcs, twin, sI, goal


def random_test(seed, trials=3000):
    import random
    rng = random.Random(seed); tot = bad = 0; worst = 0
    for _ in range(trials):
        k = rng.randint(2, 4); m = rng.randint(3, 6); cyc = rng.random() < 0.5
        arcs, twin, sI, goal = random_mx(k, m, cyc, rng)
        d, run = solve(arcs, twin, sI, goal, want_run=True)
        if d is None or d < 2: continue
        tot += 1; b, mx = check(run); worst = max(worst, mx)
        if b:
            bad += 1
            if bad <= 2: print("violation: k=%d m=%d cyc=%s run=%d" % (k, m, cyc, d), arcs, twin, sorted(sI), goal, run)
    print("seed", seed, "solvable runs", tot, "with violations", bad, "max visits", worst)
