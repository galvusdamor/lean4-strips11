"""Clone-shortcut lemma (HANDOFF.md section 24), checked on shortest TG runs of random instances.

Lemma.  In a shortest TG run let X be a token (stay convention) and t0 the time of X's last split
before T, or of X's creation if X has not split.  If at time T some other token Z sits on a
literal z with a path z = l0 -> l1 -> ... -> ld = pos_X(T) of actions whose inner variables
var(l1..l_{d-1}) are free at T, then  moves_X(t0, T] + [X created by a split, no split since] <= d.
(Proof: delete X's trajectory after t0 -- if t0 is X's split p -> e, turn it into the move
p -> e -- and insert at time T the split l0 -> l1 by Z plus d - 1 moves.)
Usage: python3 clonecheck.py <seed> [instances]"""
import random, sys
from collections import deque
from tg import rand_inst


def tg_run(n, acts, sI, G):
    goal = tuple(G.get(v) for v in range(n))
    par = {}; q = deque()
    for mask in range(1 << n):
        P = tuple(((sI >> v) & 1) if (mask >> v) & 1 else None for v in range(n))
        par[P] = None; q.append(P)
    while q:
        P = q.popleft()
        if P == goal: break
        for (pv, pb), (ev, eb) in acts:
            if P[pv] != pb: continue
            L = list(P); L[pv] = None
            if L[ev] is None:
                L[ev] = eb; T = tuple(L)
                if T not in par: par[T] = (P, "move", (pv, pb), (ev, eb)); q.append(T)
            if P[ev] is None:
                L = list(P); L[ev] = eb; T = tuple(L)
                if T not in par: par[T] = (P, "split", (pv, pb), (ev, eb)); q.append(T)
    else:
        return None
    steps = []; P = goal
    while par[P]: P0, kind, p, e = par[P]; steps.append((kind, p, e)); P = P0
    steps.reverse()
    return P, steps


def check(n, acts, P0, steps):
    succ = {}
    for p, e in acts: succ.setdefault(p, []).append(e)
    at = {}; info = []                      # info[x] = [created_by_split, moves, has_split]
    for v, b in enumerate(P0):
        if b is not None: at[(v, b)] = len(info); info.append([0, 0, False])
    bad = tight = checks = 0
    for kind, p, e in steps:
        if kind == "move":
            x = at.pop(p); at[e] = x; info[x][1] += 1
        else:
            x = at[p]; info[x] = [0, 0, False]   # spawner: count again from its last split
            at[e] = len(info); info.append([1, 0, False])
        occ = {l[0] for l in at}
        for lit, x in at.items():
            # BFS from other tokens' literals through free variables to lit
            dist = {}; dq = deque()
            for l2, y in at.items():
                if y != x: dist[l2] = 0; dq.append(l2)
            d = None
            while dq and d is None:
                u = dq.popleft()
                for w in succ.get(u, []):
                    if w == lit: d = dist[u] + 1; break
                    if w[0] in occ or w in dist: continue
                    dist[w] = dist[u] + 1; dq.append(w)
            if d is None: continue
            checks += 1; cost = info[x][0] + info[x][1]
            if cost > d: bad += 1
            elif cost == d and cost > 0: tight += 1
    return bad, tight, checks


if __name__ == "__main__":
    random.seed(int(sys.argv[1])); N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    tot = [0, 0, 0]; runs = 0
    for _ in range(N):
        n = random.randint(3, 7)
        acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
        r = tg_run(n, acts, sI, G)
        if r is None: continue
        runs += 1
        for i, c in enumerate(check(n, acts, *r)): tot[i] += c
    print("runs %d  checks %d  violations %d  tight %d" % (runs, tot[2], tot[0], tot[1]))
