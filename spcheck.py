"""Independent check of an S'/W/Sep violation reported by litsp.c / litw.c (HANDOFF.md section 28).
Input: the 'actions:' line and the target bits ('far=') printed by the adversary.
BFS from the all-false state; the plan to the target is regressed into a TG run (Theorem A), and
the run is checked for
  S'  : between consecutive literal-level new moves out of l, a token-level first departure;
  W   : between the last move out of l and an exit change at l, a token-level first departure;
  Sep : between two exit changes at l, a token-level first departure;
  Sep+: between two exit changes at l (right end included), a first departure or a split.
With --all, every shortest plan is enumerated (up to a cap) and the conjectures are checked on each,
since the NP reduction only needs *some* shortest solution to satisfy Sep.
Usage: python3 spcheck.py "<actions>" <far bits> [--all]"""
import sys
from collections import deque


def parse(s):
    acts = []
    for tok in s.split():
        p, e = tok.split('->')
        pb = 0 if p.startswith('~') else 1; pv = int(p.lstrip('~'))
        eb = 0 if e.startswith('~') else 1; ev = int(e.lstrip('~'))
        acts.append((pv, pb, ev, eb))
    return acts


def bfs(n, acts):
    dist = {0: 0}; par = {}; q = deque([0])
    while q:
        u = q.popleft()
        for k, (pv, pb, ev, eb) in enumerate(acts):
            if (u >> pv) & 1 != pb: continue
            v = u | (1 << ev) if eb else u & ~(1 << ev)
            if v not in dist: dist[v] = dist[u] + 1; par[v] = (u, k); q.append(v)
    return dist, par


def regress(n, acts, plan, u):
    R = [(u >> v) & 1 for v in range(n)]; kind = [0] * len(plan)
    for i in range(len(plan) - 1, -1, -1):
        pv, pb, ev, eb = acts[plan[i]]
        R[ev] = -1
        if R[pv] == pb: kind[i] = 1
        else: kind[i] = 0; R[pv] = pb
    P0 = [(v, R[v]) for v in range(n) if R[v] >= 0]
    steps = [('split' if kind[i] else 'move', (acts[a][0], acts[a][1]), (acts[a][2], acts[a][3]))
             for i, a in enumerate(plan)]
    return P0, steps


FRESH2 = False   # split convention: True = a split refreshes the token that stays as well


def tokens(P0, steps):
    """Token id of every step (the moving token, or the new token of a split), and whether the step
    is a token-level first departure."""
    at = {l: i for i, l in enumerate(P0)}; nt = len(at); seen = set(); out = []
    for kind, p, e in steps:
        if kind == 'split':
            T = nt; nt += 1; f = False
            if FRESH2: at[p] = nt; nt += 1
        else:
            T = at.pop(p); f = (T, p) not in seen; seen.add((T, p))
        at[e] = T; out.append((T, f))
    return out


def lit(l): return ('' if l[1] else '~') + str(l[0])


def show(P0, steps, a, b, l):
    tk = tokens(P0, steps)
    print("  P0:", ' '.join(lit(x) for x in P0))
    for i in range(max(0, a - 3), b + 1):
        kind, p, e = steps[i]; T, f = tk[i]
        mark = '<-- l' if p == l and kind == 'move' else ''
        print("  %3d %-5s tok %2d %4s -> %-4s %s %s" % (i, kind, T, lit(p), lit(e), 'FD' if f else '  ', mark))


def check(P0, steps):
    at = {l: i for i, l in enumerate(P0)}; nt = len(at)
    litlast = {}; lastdep = {}; prevnew = {}; prevchg = {}; seen = set(); fd = []
    viol = {'S1': [], 'W': [], 'Sep': [], 'Sep+': []}; nov = []   # nov: first departures and splits
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'split':
            T = nt; nt += 1; nov.append(i)
            if FRESH2: at[p] = nt; nt += 1
        else:
            T = at.pop(p)
            if (T, p) not in seen: seen.add((T, p)); fd.append(i); nov.append(i)
            new = p not in litlast or litlast[p] != e
            chg = p in litlast and litlast[p] != e
            if new and p in prevnew and not any(prevnew[p] < f < i for f in fd): viol['S1'].append((prevnew[p], i, p))
            if chg and not any(lastdep[p] < f < i for f in fd): viol['W'].append((lastdep[p], i, p))
            if chg and p in prevchg and not any(prevchg[p] < f < i for f in fd): viol['Sep'].append((prevchg[p], i, p))
            if chg and p in prevchg and not any(prevchg[p] < f <= i for f in nov): viol['Sep+'].append((prevchg[p], i, p))
            if new: prevnew[p] = i
            if chg: prevchg[p] = i
            litlast[p] = e; lastdep[p] = i
        at[e] = T
    return viol


def all_shortest(n, acts, dist, u, cap=20000):
    """All shortest plans to u (backwards over BFS layers), up to cap."""
    preds = {}
    def pr(v):
        if v not in preds:
            out = []
            for k, (pv, pb, ev, eb) in enumerate(acts):
                for bit in (0, 1):   # previous value of ev
                    w = (v & ~(1 << ev)) | (bit << ev)
                    if dist.get(w, -1) != dist[v] - 1: continue
                    if (w >> pv) & 1 != pb: continue
                    if ((w | (1 << ev)) if eb else (w & ~(1 << ev))) != v: continue
                    out.append((w, k))
            preds[v] = out
        return preds[v]
    res = []
    def rec(v, suffix):
        if len(res) >= cap: return
        if v == 0: res.append(list(reversed(suffix))); return
        for w, k in pr(v): rec(w, suffix + [k])
    rec(u, [])
    return res


def sample_shortest(n, acts, dist, u, N, rng):
    """N random shortest plans to u (random predecessor at each layer)."""
    out = []
    for _ in range(N):
        v = u; pl = []
        while v != 0:
            c = []
            for k, (pv, pb, ev, eb) in enumerate(acts):
                for bit in (0, 1):
                    w = (v & ~(1 << ev)) | (bit << ev)
                    if dist.get(w, -1) != dist[v] - 1 or (w >> pv) & 1 != pb: continue
                    if ((w | (1 << ev)) if eb else (w & ~(1 << ev))) != v: continue
                    c.append((w, k))
            v, k = rng.choice(c); pl.append(k)
        out.append(pl[::-1])
    return out


def cmax(P0, steps):
    """Smallest c with Sep+_c: longest chain of consecutive changes at one literal without
    novelty (first departure or split) in between (right ends included)."""
    at = {l: i for i, l in enumerate(P0)}; nt = len(at); seen = set(); litlast = {}
    chain = {}; nov_since = {}; best = 0
    for i, (kind, p, e) in enumerate(steps):
        novel = False
        if kind == 'split':
            T = nt; nt += 1; novel = True
            if FRESH2: at[p] = nt; nt += 1
        else:
            T = at.pop(p)
            if (T, p) not in seen: seen.add((T, p)); novel = True
        if novel:
            for l in nov_since: nov_since[l] = True
        if kind == 'move' and p in litlast and litlast[p] != e:
            chain[p] = 1 if nov_since.get(p, True) else chain[p] + 1
            nov_since[p] = False; best = max(best, chain[p])
        if kind == 'move': litlast[p] = e
        at[e] = T
    return best


if __name__ == "__main__":
    acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
    flips = [a for a in acts if a[0] == a[2]]
    print("n=%d actions=%d self-flips=%d" % (n, len(acts), len(flips)))
    dist, par = bfs(n, acts)
    plan = []; w = u
    while w != 0: w, k = par[w]; plan.append(k)
    plan.reverse()
    P0, steps = regress(n, acts, plan, u)
    print("BFS plan length", len(plan), "= dist", dist[u])
    v = check(P0, steps)
    print("BFS run violations:", {k: len(x) for k, x in v.items()}, "first:", {k: x[:2] for k, x in v.items()})
    for name in ('S1', 'Sep', 'Sep+'):
        for (a, b, p) in v[name][:1]:
            print("%s window (%d, %d) at literal %s:" % (name, a, b, lit(p)))
            show(P0, steps, a, b, p)
    if '--all' in sys.argv:
        plans = all_shortest(n, acts, dist, u)
        tot = {'S1': 0, 'W': 0, 'Sep': 0, 'Sep+': 0}
        for pl in plans:
            vv = check(*regress(n, acts, pl, u))
            for k in tot: tot[k] += bool(vv[k])
        print("shortest plans checked:", len(plans), "plans violating:", tot)
    if '--sample' in sys.argv:
        import random
        N = int(sys.argv[sys.argv.index('--sample') + 1]); rng = random.Random(1)
        cs = [cmax(*regress(n, acts, pl, u)) for pl in sample_shortest(n, acts, dist, u, N, rng)]
        from collections import Counter
        print("sampled %d shortest plans: Sep+_c needs c =" % N, dict(sorted(Counter(cs).items())),
              "BFS plan needs c =", cmax(P0, steps))
