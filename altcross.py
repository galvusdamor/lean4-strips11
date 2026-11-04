"""Crossing alternation in carousels (HANDOFF.md section 23): in shortest runs of multi-token rings
with cross twins, do the uses of each crossing variable alternate between the two rings?  A *use*
is a token entering one of the variable's literals.  Reports violations (two consecutive uses by
the same ring) and their shape.  Usage: python3 altcross.py <seed> <instances> <LA> <kA> <LB> <kB> | pkl <file>"""
import random, sys, pickle
from ringcar2 import run


def check(twin, path):
    uses = {}
    for a, b in zip(path, path[1:]):
        dst = next(iter(b - a))
        if dst in twin:
            key = frozenset([dst, twin[dst]]); uses.setdefault(key, []).append(dst[0])
    bad = 0; worst = 0
    for key, seq in uses.items():
        run_len = 1
        for x, y in zip(seq, seq[1:]):
            if x == y: bad += 1; run_len += 1; worst = max(worst, run_len)
            else: run_len = 1
    return bad, worst, sum(len(s) for s in uses.values())


if __name__ == "__main__":
    if sys.argv[1] == "pkl":
        LA, kA, LB, kB, (twin, s, g) = pickle.load(open(sys.argv[2], "rb"))
        path = run(LA, LB, twin, s, g); print("same-ring consecutive uses, longest block, total uses:", check(twin, path))
    else:
        rng = random.Random(int(sys.argv[1])); LA, kA, LB, kB = map(int, sys.argv[3:7]); tot = bad = 0; wb = 0
        for _ in range(int(sys.argv[2])):
            A = [('A', i) for i in range(LA)]; B = [('B', j) for j in range(LB)]; rng.shuffle(A); rng.shuffle(B)
            twin = {}
            for a, b in zip(A, B):
                if rng.random() < 0.85: twin[a] = b; twin[b] = a
            ok = lambda c: all(twin.get(p) not in c for p in c)
            def rc():
                for _ in range(200):
                    c = frozenset(rng.sample([('A', i) for i in range(LA)], kA) + rng.sample([('B', j) for j in range(LB)], kB))
                    if ok(c): return c
            s, g = rc(), rc()
            if s is None or g is None: continue
            path = run(LA, LB, twin, s, g)
            if path is None: continue
            tot += 1; b, w, u = check(twin, path); bad += b > 0; wb = max(wb, w)
        print("runs", tot, "runs with same-ring consecutive uses", bad, "longest same-ring block", wb)
