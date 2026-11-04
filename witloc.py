"""Where do the S' witnesses sit?  For each literal-level change at l (step k), with j the last
move out of l before k and k' the previous new move out of l:
  A: some first departure (token-level) from neg(l) in (j,k)
  B: some first departure in (j,k)
  C: some first departure in (k',k)   (= S')
Usage: python3 witloc.py engine L... | random n inst seed"""
import sys, random
from revisits import tg_run
from convcheck import rand_acts, sample_plan, tg


def neg(l): return (l[0], 1 - l[1])


def witloc(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    litlast = {}; lastdep = {}; toklast = set(); prevnew = {}; fd = []  # (i, literal)
    cnt = {'chg': 0, 'A': 0, 'B': 0, 'C': 0}; ex = []
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'split': T = nt; nt += 1
        else:
            T = at.pop(p)
            if (T, p) not in toklast: fd.append((i, p)); toklast.add((T, p))
            new = p not in litlast or litlast[p] != e
            if new and p in litlast:
                j = lastdep[p]; kp = prevnew[p]; cnt['chg'] += 1
                A = any(j < f < i and q == neg(p) for f, q in fd)
                B = any(j < f < i for f, q in fd)
                C = any(kp < f < i for f, q in fd)
                cnt['A'] += A; cnt['B'] += B; cnt['C'] += C
                if not B and len(ex) < 3: ex.append((i, p, j, kp))
            if new: prevnew[p] = i
            litlast[p] = e; lastdep[p] = i
        at[e] = T
    return cnt, ex


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        for L in map(int, sys.argv[2:]):
            n, acts, goal = instance(L); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
            print("engine L=%d" % L, *witloc(P0, steps))
    else:
        n, I, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed)
        tot = {'chg': 0, 'A': 0, 'B': 0, 'C': 0}
        for _ in range(I):
            acts = rand_acts(n, rng, rng.randrange(n, 3 * n))
            for _ in range(5):
                goal = rng.randrange(1 << n); plan = sample_plan(n, acts, 0, goal, rng)
                if not plan: continue
                P0, steps = tg(n, plan, goal)
                c, _ = witloc(P0, steps)
                for k, v in c.items(): tot[k] += v
        print("random n=%d" % n, tot)
