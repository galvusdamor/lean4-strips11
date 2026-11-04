"""Per-variable flip counts in shortest STRIPS-1-1 plans vs. reachability in the variable graph
(HANDOFF.md section 16).  Variable graph: arc var(p) -> var(e) for every action p -> e (a reader
of x is an action with precondition on x).  Cancellation lemma: between two consecutive flips of x
some action with precondition (x, current value) fires.  Tested bound: flips(x) <= max(1, 2|reach(x)|),
reach(x) = variables reachable from x, excluding x unless x lies on a cycle (then included).
Usage: python3 flips.py <seed> | python3 flips.py file <eccs output>"""
import random, sys
from collections import deque
from tg import rand_inst


def bfs(n, acts, start):
    par = {start: None}; q = deque([start])
    while q:
        u = q.popleft()
        for (pv, pb), (ev, eb) in acts:
            if (u >> pv) & 1 == pb:
                w = u | (1 << ev) if eb else u & ~(1 << ev)
                if w not in par: par[w] = (u, ev); q.append(w)
    return par


def flip_counts(par, t, n):
    c = [0] * n
    while par[t]: t, v = par[t]; c[v] += 1
    return c


def reach_sizes(n, acts):
    succ = {x: set() for x in range(n)}
    for (pv, _), (ev, _) in acts:
        succ[pv].add(ev)
    out = []
    for x in range(n):
        s = set(); st = [x]
        while st:
            y = st.pop()
            for z in succ[y]:
                if z not in s: s.add(z); st.append(z)
        out.append(len(s))
    return out


def check(n, acts, start, stats):
    par = bfs(n, acts, start); R = reach_sizes(n, acts)
    for t in par:
        c = flip_counts(par, t, n)
        for x in range(n):
            stats["max"][R[x]] = max(stats["max"].get(R[x], 0), c[x])
            if c[x] > max(1, 2 * R[x]):
                stats["viol"] += 1
                if stats["viol"] <= 3: print("violation", n, acts, start, t, x, c[x], R[x])
        stats["paths"] += 1


if __name__ == "__main__":
    stats = {"viol": 0, "paths": 0, "max": {}}
    if sys.argv[1] == "file":
        import re
        txt = open(sys.argv[2]).read()
        lit = lambda s: (int(s.lstrip("~")), 0 if s.startswith("~") else 1)
        acts = [tuple(map(lit, a.split("->"))) for a in re.findall(r"actions:(.*)", txt)[-1].split()]
        n = len(re.findall(r"far=([01]+)", txt)[-1])
        check(n, acts, 0, stats)
    else:
        random.seed(int(sys.argv[1]))
        for _ in range(1500):
            n = random.randint(2, 7)
            acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
            check(n, acts, sI, stats)
    print("paths", stats["paths"], "violations", stats["viol"], "max flips by |reach|:", dict(sorted(stats["max"].items())))
