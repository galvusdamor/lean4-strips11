"""Theorem J quantities of a shortest TG run (HANDOFF.md section 25): plan length, choice changes
C2, and convoys (consecutive entries into the same literal of a variable with no entry into its
twin literal in between; an upper bound for the two-sided pattern breaks D).
Usage: python3 thmJ_decomp.py engine <L> | file <f>"""
import sys
from revisits import tg_run, parse


def quantities(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    last = {}; c2 = 0; lastent = {}; conv = 0; ent = 0
    for kind, p, e in steps:
        if kind == "split": T = nt; nt += 1
        else:
            T = at.pop(p)
            if (T, p) in last and last[(T, p)] != e: c2 += 1
            last[(T, p)] = e
        at[e] = T
        v = e[0]; ent += 1
        if lastent.get(v) == e: conv += 1
        lastent[v] = e
    return c2, conv, ent


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        n, acts, goal = instance(int(sys.argv[2])); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
    else:
        n, acts, goal = parse(sys.argv[2]); P0, steps = tg_run(n, acts, goal)
    c2, conv, ent = quantities(P0, steps)
    print("n=%d plan=%d choice changes=%d convoys=%d (of %d entries)" % (n, len(steps), c2, conv, ent))
