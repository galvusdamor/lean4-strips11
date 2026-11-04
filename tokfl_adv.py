"""Adversarial search for violations of the token-literal first/last claim (HANDOFF.md section 18).
Annealing over STRIPS-1-1 instances (start 0^n); score = 100 * violating intervals (BFS-tree plans to
the 30 farthest states) + longest plan - 3 * fewest witness events in a revisit interval.
Usage: python3 tokfl_adv.py <n> <seconds> <seed> <conv>"""
import random, sys, time, math
from revisits import tg_run
from tokfl import check
from flips import bfs


def rand_act(n):
    pv, pb = random.randrange(n), random.randrange(2)
    if random.random() < 0.1: return ((pv, pb), (pv, 1 - pb))
    ev = random.choice([x for x in range(n) if x != pv])
    return ((pv, pb), (ev, random.randrange(2)))


def score(n, acts, conv):
    par = bfs(n, acts, 0); far = list(par)[-30:]; bad = 0; L = 0; mn = 99
    for t in far:
        P0, steps = tg_run(n, acts, t, 0)
        b, _, m = check(P0, steps, conv, True); bad += b; L = max(L, len(steps))
        if m is not None: mn = min(mn, m)
    return 100 * bad + L - 3 * min(mn, 10)


if __name__ == "__main__":
    n, secs, conv = int(sys.argv[1]), float(sys.argv[2]), sys.argv[4]
    random.seed(int(sys.argv[3]))
    A = [rand_act(n) for _ in range(2 * n)]; sc = score(n, A, conv); best = (sc, A[:]); t0 = time.time(); it = 0
    while time.time() - t0 < secs:
        B = A[:]; r = random.random()
        if r < 0.3 and len(B) < 6 * n: B.append(rand_act(n))
        elif r < 0.5 and len(B) > 2: B.pop(random.randrange(len(B)))
        else: B[random.randrange(len(B))] = rand_act(n)
        s2 = score(n, B, conv); T = 3.0 * (1 - (time.time() - t0) / secs) + 0.01
        if s2 >= sc or random.random() < math.exp((s2 - sc) / T): A, sc = B, s2
        if sc > best[0]: best = (sc, A[:])
        it += 1
    print("n=%d conv=%s iterations=%d best score=%.1f (violations=%d)" % (n, conv, it, best[0], int(best[0] // 100)))
    if best[0] >= 100: print("instance:", best[1])
