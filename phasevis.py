"""Per-phase revisits (HANDOFF.md section 20): within one pure-move phase (between consecutive
splits) of a TG run, how often does one token visit one literal?  Token identities: a move carries
the token; a split starts a new phase and creates a new token (the token on p stays).
Usage: python3 phasevis.py file <f>... | engine <Lmax> | rand <seed>"""
import sys, glob, random
from revisits import tg_run, parse


def phase_max(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    cnt = {(i, l): 1 for l, i in at.items()}; best = 1
    for kind, p, e in steps:
        if kind == "split":
            cnt = {(T, l): 1 for l, T in at.items()}            # new phase: current positions count once
            T = nt; nt += 1
        else:
            T = at.pop(p)
        at[e] = T; cnt[(T, e)] = cnt.get((T, e), 0) + 1; best = max(best, cnt[(T, e)])
    return best


def all_targets(n, acts, start=0, limit=None):
    from flips import bfs
    par = bfs(n, acts, start); ts = list(par)
    return ts if limit is None else ts[-limit:]


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        for L in range(2, int(sys.argv[2]) + 1, 2):
            n, acts, goal = instance(L)
            P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
            print("engine L=%d n=%d plan=%d max visits of a (token, literal) within one phase: %d" % (L, n, len(steps), phase_max(P0, steps)))
    elif sys.argv[1] == "file":
        overall = 0
        for f in sys.argv[2:]:
            try: n, acts, goal = parse(f)
            except Exception: continue
            if n > 12: continue
            m = 0
            for t in all_targets(n, acts, limit=300):
                P0, steps = tg_run(n, acts, t, 0); m = max(m, phase_max(P0, steps))
            overall = max(overall, m); print(f.split("/")[-1], "n=%d max per-phase visits %d" % (n, m))
        print("overall max", overall)
