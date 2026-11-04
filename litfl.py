"""First/last test for literal entries in TG runs (HANDOFF.md section 18).  A TG run (regressed
shortest plan) enters literal l at time 0 (if l is in P0) and whenever a move or split puts a
token on l.  Claim tested: between two consecutive entries into l there is a first or last entry
of some other literal.  Also reports the maximum number of entries into one literal vs 4n + 1.
Usage: python3 litfl.py engine <Lmax> | python3 litfl.py rand <seed> | python3 litfl.py file <f>"""
import random, sys
from revisits import tg_run, parse
from engine import instance


def entries(P0, steps):
    E = {}
    for l in P0.items(): E.setdefault(l, []).append(0)
    for t, (kind, p, e) in enumerate(steps, 1): E.setdefault(e, []).append(t)
    return E


def check(P0, steps, n):
    E = entries(P0, steps)
    first = {l: ts[0] for l, ts in E.items()}; last = {l: ts[-1] for l, ts in E.items()}
    special = {}
    for l in E:
        special.setdefault(first[l], set()).add(l); special.setdefault(last[l], set()).add(l)
    bad = 0
    for l, ts in E.items():
        for a, b in zip(ts, ts[1:]):
            if not any(m != l for t in range(a + 1, b) for m in special.get(t, ())): bad += 1
    return bad, max(len(ts) for ts in E.values())


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        for L in range(2, int(sys.argv[2]) + 1, 2):
            n, acts, goal = instance(L)
            g = sum(b << v for v, b in goal.items())
            P0, steps = tg_run(n, acts, g)
            bad, mx = check(P0, steps, n)
            print("L=%d n=%d plan=%d violations=%d max entries=%d 4n+1=%d" % (L, n, len(steps), bad, mx, 4 * n + 1))
    elif sys.argv[1] == "file":
        n, acts, goal = parse(sys.argv[2]); P0, steps = tg_run(n, acts, goal)
        print("plan", len(steps), "violations, max entries:", check(P0, steps, n))
    else:
        from tg import rand_inst
        from flips import bfs
        random.seed(int(sys.argv[2])); tot = bad = 0
        for _ in range(400):
            n = random.randint(3, 7)
            acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
            par = bfs(n, acts, sI)
            for t in list(par)[-20:]:
                P0, steps = tg_run(n, acts, t, sI); tot += 1
                bad += check(P0, steps, n)[0] > 0
        print("runs", tot, "runs with violations", bad)
