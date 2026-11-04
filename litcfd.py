"""Literal-level choice-change lemma (HANDOFF.md section 25).  A move out of literal l is *new* if it
is the first departure from l (by any token) or goes to a different successor than the previous
departure from l.  Lemma (conjecture): between two consecutive new moves out of l, some literal of
the weakly connected component of l or of the component of ~l is departed for the first time.
Checks engine instances and random shortest plans.  Usage: python3 litcfd.py engine <L> | random <n> <instances> <seed>"""
import sys, random
from revisits import tg_run
from convcheck import rand_acts, sample_plan, tg


def comps(n, acts):
    par = {}
    def f(x):
        while par.setdefault(x, x) != x: x = par[x]
        return x
    for p, e in acts: par[f(p)] = f(e)
    return {(v, b): f((v, b)) for v in range(n) for b in (0, 1)}


def check(n, acts, P0, steps):
    cp = comps(n, acts); departed = set(); last = {}; prevnew = {}; fd = []; wins = bad = 0; badg = badgs = 0; spl = []
    for i, (kind, p, e) in enumerate(steps):
        if kind == "split": spl.append(i); continue
        new = p not in departed or last[p] != e
        if p not in departed: departed.add(p); fd.append((i, p))
        if new:
            if p in prevnew:
                a = prevnew[p]; wins += 1; C = {cp[p], cp[(p[0], 1 - p[1])]}
                if not [1 for (j, l) in fd if a < j < i and l != p and cp[l] in C]: bad += 1
                g = [1 for (j, l) in fd if a < j < i and l != p]
                if not g: badg += 1
                if not g and not [1 for j in spl if a < j < i]: badgs += 1
            prevnew[p] = i
        last[p] = e
    return wins, bad, badg, badgs


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        n, acts, goal = instance(int(sys.argv[2])); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
        print("engine L=%s n=%d plan=%d windows=%d violations: component-local %d, global FD %d, global FD or split %d" % ((sys.argv[2], n, len(steps)) + check(n, acts, P0, steps)))
    else:
        n, I, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed); W = B = 0
        for _ in range(I):
            acts = rand_acts(n, rng, rng.randrange(n, 3 * n))
            for _ in range(5):
                goal = rng.randrange(1 << n); plan = sample_plan(n, acts, 0, goal, rng)
                if not plan: continue
                P0, steps = tg(n, plan, goal); w, b, _, _ = check(n, acts, P0, steps); W += w; B += b
        print("random n=%d windows=%d violations=%d" % (n, W, B))
