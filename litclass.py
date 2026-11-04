"""Classify literal-level choice changes of a shortest TG run (HANDOFF.md section 28):
(a) the departing token leaves l for the first time; (b) token-level choice change (the token's
own previous exit from l differs); (c) routing: the token repeats its own previous exit, another
token used a different exit in between.  Usage: python3 litclass.py engine <L> | random <n> <inst> <seed>"""
import sys, random
from revisits import tg_run
from convcheck import rand_acts, sample_plan, tg


def classify(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    litlast = {}; toklast = {}; cnt = {'a': 0, 'b': 0, 'c': 0}
    for kind, p, e in steps:
        if kind == 'split': T = nt; nt += 1
        else:
            T = at.pop(p)
            if p in litlast and litlast[p] != e:
                if (T, p) not in toklast: cnt['a'] += 1
                elif toklast[(T, p)] != e: cnt['b'] += 1
                else: cnt['c'] += 1
            litlast[p] = e; toklast[(T, p)] = e
        at[e] = T
    return cnt


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        for L in map(int, sys.argv[2:]):
            n, acts, goal = instance(L); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
            print("engine L=%d n=%d plan=%d" % (L, n, len(steps)), classify(P0, steps))
    else:
        n, I, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed)
        tot = {'a': 0, 'b': 0, 'c': 0}
        for _ in range(I):
            acts = rand_acts(n, rng, rng.randrange(n, 3 * n))
            for _ in range(5):
                goal = rng.randrange(1 << n); plan = sample_plan(n, acts, 0, goal, rng)
                if not plan: continue
                P0, steps = tg(n, plan, goal)
                for k, v in classify(P0, steps).items(): tot[k] += v
        print("random n=%d" % n, tot)


def sprime(P0, steps):
    """Windows between consecutive literal-level new moves out of l (first departure from l by
    anyone, or exit change): count those without any token-level first departure inside."""
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    litlast = {}; toklast = set(); prevnew = {}; tokfd = []; wins = bad = 0; minw = 99
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'split': T = nt; nt += 1
        else:
            T = at.pop(p)
            if (T, p) not in toklast: tokfd.append(i); toklast.add((T, p))
            new = p not in litlast or litlast[p] != e
            if new:
                if p in prevnew:
                    a = prevnew[p]; w = sum(1 for f in tokfd if a < f < i); wins += 1
                    minw = min(minw, w); bad += (w == 0)
                prevnew[p] = i
            litlast[p] = e
        at[e] = T
    return wins, bad, minw
