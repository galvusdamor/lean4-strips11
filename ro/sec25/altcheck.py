"""Bounded-alternation variants (HANDOFF.md section 26).  For every novelty-free interval I (no split and
no first departure from a literal), and every literal l, look at the exits of the departures from l
inside I.  Reports the max number of exit changes among departures inside I, and whether a pattern
A..B..A (return to an abandoned exit) occurs inside I.  Usage: engine <L> | random <n> <inst> <seed>"""
import sys, random
from revisits import tg_run
from convcheck import rand_acts, sample_plan, tg


def scan(steps):
    departed = set(); cur = {}; mx = 0; aba = 0; ex = None
    def close():
        nonlocal mx, aba, ex
        for l, seq in cur.items():
            ch = sum(1 for a, b in zip(seq, seq[1:]) if a[0] != b[0])
            mx = max(mx, ch)
            seen = []
            for e, tok in seq:
                if seen and seen[-1] != e and e in seen:
                    aba += 1
                    if ex is None: ex = (l, seq)
                    break
                if not seen or seen[-1] != e: seen.append(e)
        cur.clear()
    for i, (kind, p, e, tok) in enumerate(steps):
        if kind == "split" or p not in departed:
            close()
            if kind != "split": departed.add(p)
            continue
        cur.setdefault(p, []).append((e, tok))
    close(); return mx, aba, ex


def withtok(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at); out = []
    for kind, p, e in steps:
        if kind == "split": T = nt; nt += 1
        else: T = at.pop(p)
        at[e] = T; out.append((kind, p, e, T))
    return out


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        n, acts, goal = instance(int(sys.argv[2])); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
        print("engine L=%s" % sys.argv[2], scan(withtok(P0, steps)))
    else:
        n, I, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed); M = A = 0
        for _ in range(I):
            acts = rand_acts(n, rng, rng.randrange(n, 3 * n))
            for _ in range(5):
                goal = rng.randrange(1 << n); plan = sample_plan(n, acts, 0, goal, rng)
                if not plan: continue
                P0, steps = tg(n, plan, goal); m, a, _ = scan(withtok(P0, steps)); M = max(M, m); A += a
        print("random n=%d max changes inside an interval=%d ABA=%d" % (n, M, A))
