"""Token-literal first/last test (HANDOFF.md section 18).  Token identities in a TG run: a move
carries the token; at a split the token on p either stays (convention 'stay') or moves on to e
(convention 'go').  A visit of token T to literal l = an interval during which T sits on l.
Claim tested: between two consecutive visits of T to l (T leaves l and later returns), some move
or split creates a first or last visit of some token to some literal.  Implies at most
4n^2 + 1 visits per (token, literal) and plans of length O(n^4).
Usage: python3 tokfl.py engine <Lmax> <conv> | rand <seed> <conv> | file <f> <conv>"""
import random, sys
from revisits import tg_run, parse
from engine import instance


def visits(P0, steps, conv):
    at = {}; ntok = 0; V = {}          # V[(T, l)] = list of entry times
    for l in P0.items():
        at[l] = ntok; V.setdefault((ntok, l), []).append(0); ntok += 1
    for t, (kind, p, e) in enumerate(steps, 1):
        if kind == "move":
            T = at.pop(p)
        elif conv == "stay":
            T = ntok; ntok += 1
        else:
            T = at[p]; at[p] = ntok; V.setdefault((ntok, p), []).append(t); ntok += 1
        at[e] = T; V.setdefault((T, e), []).append(t)
    return V


def check(P0, steps, conv, minev=False):
    V = visits(P0, steps, conv)
    special = {}
    for key, ts in V.items():
        special.setdefault(ts[0], set()).add(key); special.setdefault(ts[-1], set()).add(key)
    bad = 0; mx = 0; mn = None
    for key, ts in V.items():
        mx = max(mx, len(ts))
        for a, b in zip(ts, ts[1:]):
            cnt = sum(1 for t in range(a + 1, b + 1) for k2 in special.get(t, ()) if k2 != key)
            mn = cnt if mn is None else min(mn, cnt)
            if cnt == 0:
                bad += 1
    return (bad, mx, mn) if minev else (bad, mx)


if __name__ == "__main__":
    mode, arg, conv = sys.argv[1], sys.argv[2], sys.argv[3]
    if mode == "engine":
        for L in range(2, int(arg) + 1, 2):
            n, acts, goal = instance(L)
            P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
            print("L=%d n=%d plan=%d violations, max visits per (token, literal): %s" % (L, n, len(steps), check(P0, steps, conv)))
    elif mode == "file":
        n, acts, goal = parse(arg); P0, steps = tg_run(n, acts, goal)
        print("plan", len(steps), "violations, max visits:", check(P0, steps, conv))
    else:
        from tg import rand_inst
        from flips import bfs
        random.seed(int(arg)); tot = bad = 0
        for _ in range(400):
            n = random.randint(3, 7)
            acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
            par = bfs(n, acts, sI)
            for t in list(par)[-20:]:
                P0, steps = tg_run(n, acts, t, sI); tot += 1
                bad += check(P0, steps, conv)[0] > 0
        print("runs", tot, "runs with violations", bad)


def check_all(n, acts, conv, start=0, limit=None):
    """TLFL on the BFS-tree plans to every reachable state; returns (#runs, #runs with violations, max visits)."""
    from flips import bfs
    par = bfs(n, acts, start); runs = bad = mx = 0
    for t in (list(par) if limit is None else list(par)[-limit:]):
        P0, steps = tg_run(n, acts, t, start); runs += 1
        b, m = check(P0, steps, conv); bad += b > 0; mx = max(mx, m)
    return runs, bad, mx
