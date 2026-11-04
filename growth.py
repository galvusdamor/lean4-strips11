"""Collapse lemma and hypothesis H_c (HANDOFF.md section 14): every solvable STRIPS-1-1 instance has a TG run
that keeps at most c tokens in every weak component of the literal graph, followed by a final
pure-growth phase (splits only).  A pure-growth phase from C to G exists iff C ⊆ G and every
literal of G \\ C is reachable from C in the literal graph restricted to G.
Usage: python3 growth.py <seed>
"""
import random, sys
from collections import deque
from tg import strips_dist, rand_inst


def comps(n, acts):
    par = {}
    def f(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for p, e in acts:
        par[f(p)] = f(e)
    return f


def grows(C, G, acts):
    """Pure growth from configuration C (set of literals) to G (set of literals)?"""
    if not C <= G:
        return False
    seen = set(C); q = deque(C)
    while q:
        x = q.popleft()
        for p, e in acts:
            if p == x and e in G and e not in seen:
                seen.add(e); q.append(e)
    return seen == G


def rooted(n, acts, G, f):
    """Components K whose goal literals all lie below one goal literal in G's induced graph."""
    Gs = set(G.items()); out = set()
    for K in {f(l) for l in Gs}:
        GK = {l for l in Gs if f(l) == K}
        for r in GK:
            if grows({r}, GK, acts):
                out.add(K); break
    return out


def solvable_c(n, acts, sI, G, c, only=None):
    """only=None: cap every component at c tokens; otherwise cap only the components in `only`."""
    f = comps(n, acts)
    Gs = set(G.items())
    def ok(P):
        cnt = {}
        for v, b in enumerate(P):
            if b is not None:
                k = f((v, b)); cnt[k] = cnt.get(k, 0) + 1
                if cnt[k] > c and (only is None or k in only):
                    return False
        return True
    seen = set(); q = deque()
    for mask in range(1 << n):
        P = tuple(((sI >> v) & 1) if (mask >> v) & 1 else None for v in range(n))
        if ok(P):
            seen.add(P); q.append(P)
    while q:
        P = q.popleft()
        if grows({(v, b) for v, b in enumerate(P) if b is not None}, Gs, acts):
            return True
        for (pv, pb), (ev, eb) in acts:
            if P[pv] != pb:
                continue
            for keep in (False, True):
                if keep and ev == pv:
                    continue
                L = list(P)
                if not keep:
                    L[pv] = None
                if L[ev] is not None:
                    continue
                L[ev] = eb; T = tuple(L)
                if T not in seen and ok(T):
                    seen.add(T); q.append(T)
    return False


if __name__ == "__main__":
    random.seed(int(sys.argv[1]))
    stats = {}; coll = {}
    for _ in range(1500):
        n = random.randint(2, 6)
        acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
        s = strips_dist(n, acts, sI, G) is not None
        key = (s,) + tuple(solvable_c(n, acts, sI, G, c) for c in (1, 2))
        stats[key] = stats.get(key, 0) + 1
        R = rooted(n, acts, G, comps(n, acts))
        k2 = (s, solvable_c(n, acts, sI, G, 1, only=R), len(R) > 0)
        coll[k2] = coll.get(k2, 0) + 1
    print("(solvable, H_1, H_2) -> count:", stats)
    print("collapse lemma, (solvable, rooted components capped at 1 token, some rooted) -> count:", coll)
