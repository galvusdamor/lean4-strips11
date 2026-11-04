"""Macro-step certificates for STRIPS-1-1 (token game TG, HANDOFF.md section 1).

A certificate is (P0, steps) with P0 a subset of s_I and each step one of
  ("split", p, e) : token on p clones onto e along an arc p -> e, var(e) free;
  ("walk", l, l') : the token on l walks to l' along arcs of the literal graph, every literal
                    on the way having a variable not held by another token.
It is valid iff the final configuration equals G.  A walk is checked by one BFS, so the
certificate is checked in O(#steps * |actions|) time, independent of walk lengths.  Expanding
each walk into a shortest path gives a TG run, hence a plan (Theorem A).

M(I) = least number of steps of a certificate.  Literals: (var, val); configurations: tuples
over {None, 0, 1}.
"""
import random, sys, time
from collections import deque
from tg import strips_dist, rand_inst


def walk_targets(P, l, acts):
    """Literals reachable by the token on l while all other tokens stand still: target -> path."""
    occ = {v for v, b in enumerate(P) if b is not None and v != l[0]}
    par = {l: None}
    q = deque([l])
    while q:
        x = q.popleft()
        for p, e in acts:
            if p == x and e[0] not in occ and e not in par:
                par[e] = (x, (p, e))
                q.append(e)
    return par


def path(par, t):
    out = []
    while par[t] is not None:
        t, a = par[t]
        out.append(a)
    return out[::-1]


def verify(n, acts, sI, G, cert):
    """Returns the expanded action sequence if the certificate is valid, else None."""
    P0, steps = cert
    if any(((sI >> v) & 1) != b for v, b in P0.items()):
        return None
    P = [P0.get(v) for v in range(n)]
    plan = []
    for kind, x, y in steps:
        if P[x[0]] != x[1]:
            return None
        if kind == "split":
            if (x, y) not in acts or P[y[0]] is not None:
                return None
            plan.append((x, y))
        else:
            par = walk_targets(tuple(P), x, acts)
            if y not in par:
                return None
            plan += path(par, y)
            P[x[0]] = None
        P[y[0]] = y[1]
    if tuple(P) != tuple(G.get(v) for v in range(n)):
        return None
    return plan


def run_configs(n, acts, cert):
    """The TG run (list of configurations) of a valid certificate, walks expanded."""
    P0, steps = cert
    P = [P0.get(v) for v in range(n)]
    run = [tuple(P)]
    for kind, x, y in steps:
        moves = [(x, y)] if kind == "split" else path(walk_targets(tuple(P), x, set(acts)), y)
        for p, e in moves:
            if kind == "walk":
                P[p[0]] = None
            P[e[0]] = e[1]
            run.append(tuple(P))
    return run


def alternations(n, run):
    """Per variable: how often its token polarity switches (x held, later ~x held, ...)."""
    out = []
    for v in range(n):
        seq = [P[v] for P in run if P[v] is not None]
        out.append(sum(a != b for a, b in zip(seq, seq[1:])))
    return out


def apply_plan(sI, plan):
    s = sI
    for (pv, pb), (ev, eb) in plan:
        if ((s >> pv) & 1) != pb:
            return None
        s = (s | (1 << ev)) if eb else (s & ~(1 << ev))
    return s


def min_cert(n, acts, sI, G):
    """BFS over configurations with macro steps; returns a certificate with M(I) steps."""
    acts = set(acts)
    goal = tuple(G.get(v) for v in range(n))
    par = {}
    q = deque()
    for mask in range(1 << n):
        P = tuple(((sI >> v) & 1) if (mask >> v) & 1 else None for v in range(n))
        par[P] = None
        q.append(P)
    while q:
        P = q.popleft()
        if P == goal:
            steps = []
            while par[P] is not None:
                P, st = par[P]
                steps.append(st)
            return {v: b for v, b in enumerate(P) if b is not None}, steps[::-1]
        for v, b in enumerate(P):
            if b is None:
                continue
            l = (v, b)
            for t in walk_targets(P, l, acts):
                if t == l:
                    continue
                L = list(P); L[v] = None; L[t[0]] = t[1]; T = tuple(L)
                if T not in par:
                    par[T] = (P, ("walk", l, t)); q.append(T)
            for p, e in acts:
                if p == l and P[e[0]] is None:
                    L = list(P); L[e[0]] = e[1]; T = tuple(L)
                    if T not in par:
                        par[T] = (P, ("split", l, e)); q.append(T)
    return None


def check(seed, count=1500):
    """Round trip: min_cert solvable iff STRIPS solvable; certificate verifies; plan reaches G."""
    random.seed(seed)
    bad = 0; hist = {}
    for _ in range(count):
        n = random.randint(2, 6)
        acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
        d = strips_dist(n, acts, sI, G)
        c = min_cert(n, acts, sI, G)
        if (d is None) != (c is None):
            bad += 1; continue
        if c is None:
            continue
        plan = verify(n, set(acts), sI, G, c)
        s = None if plan is None else apply_plan(sI, plan)
        if s is None or any(((s >> v) & 1) != b for v, b in G.items()):
            bad += 1
        k = len(c[1]); hist[(n, k)] = hist.get((n, k), 0) + 1
    print("errors", bad)
    print("(n, M) histogram", dict(sorted(hist.items())))


def climb(n, secs, seed, obj="M"):
    """Local search over instances (s_I = 0^n, total goal) maximising M (obj="M") or the
    largest per-variable alternation count (obj="alt"), then plan length."""
    random.seed(seed)
    lits = [(v, b) for v in range(n) for b in (0, 1)]
    def ract():
        p = random.choice(lits)
        e = random.choice([l for l in lits if l[0] != p[0]] + [(p[0], 1 - p[1])])
        return (p, e)
    def score(acts, G):
        c = min_cert(n, acts, 0, G)
        if c is None:
            return (-1, 0), None
        main = len(c[1]) if obj == "M" else max(alternations(n, run_configs(n, acts, c)))
        return (main, strips_dist(n, acts, 0, G)), c
    best = ((-1, 0), None, None, None)
    t0 = time.time()
    while time.time() - t0 < secs:
        acts = {ract() for _ in range(2 * n)}
        G = {v: random.randrange(2) for v in range(n)}
        sc, c = score(acts, G)
        for _ in range(3000):
            if time.time() - t0 > secs:
                break
            A2 = set(acts); G2 = dict(G); r = random.random()
            if r < 0.35:
                A2.add(ract())
            elif r < 0.6 and len(A2) > 1:
                A2.discard(random.choice(sorted(A2)))
            elif r < 0.9 and A2:
                A2.discard(random.choice(sorted(A2))); A2.add(ract())
            else:
                v = random.randrange(n); G2[v] = 1 - G2[v]
            s2, c2 = score(A2, G2)
            if s2 >= sc or random.random() < 0.02:
                acts, G, sc, c = A2, G2, s2, c2
                if sc > best[0]:
                    best = (sc, sorted(acts), dict(G), c)
    return best


def show(l):
    return ("" if l[1] else "~") + "x%d" % l[0]


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:   # climb n secs seed [M|alt]
        n, secs, seed = int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
        obj = sys.argv[5] if len(sys.argv) > 5 else "M"
        (sc, L), acts, G, (P0, steps) = climb(n, secs, seed, obj)
        alt = alternations(n, run_configs(n, acts, (P0, steps)))
        print("n=%d  %s=%d  M=%d  shortest plan=%d  alternations=%s  |A|=%d  G=%s" % (
              n, obj, sc, len(steps), L, alt, len(acts), "".join(str(G[v]) for v in range(n))))
        print("  actions:", " ".join(show(p) + "->" + show(e) for p, e in acts))
        print("  P0:", " ".join(show(l) for l in sorted(P0.items())))
        for kind, x, y in steps:
            print("  %-5s %s -> %s" % (kind, show(x), show(y)))
