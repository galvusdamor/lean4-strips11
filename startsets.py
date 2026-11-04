# Theorem C': if every weak component K of the literal graph has |G ∩ K| <= 1, then TG equals
# TX with start sets: one token per goal component, starting anywhere in s_I ∩ K, moves only.
# (Tokens never disappear and splits stay inside a component, so the token count of K is
# constant and equal to |G ∩ K|; components with no goal literal never hold a token.)
import random, sys
from collections import deque
from itertools import product
from tg import strips_dist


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


def reach_txs(n, sI, G, acts, f):
    goalc = {f(l): l for l in G}
    cs = sorted(goalc)
    opts = [[(v, sI[v]) for v in range(n) if f((v, sI[v])) == c] for c in cs]
    seen = set(); q = deque()
    for choice in product(*opts):
        if len({v for v, b in choice}) < len(choice):
            continue
        P = [None] * n
        for v, b in choice:
            P[v] = b
        P = tuple(P); seen.add(P); q.append(P)
    goal = tuple(dict(G).get(v) for v in range(n))
    while q:
        P = q.popleft()
        if P == goal:
            return True
        for (pv, pb), (ev, eb) in acts:
            if P[pv] == pb and (P[ev] is None or ev == pv):
                L = list(P); L[pv] = None; L[ev] = eb; T = tuple(L)
                if T not in seen:
                    seen.add(T); q.append(T)
    return False


if __name__ == "__main__":
    random.seed(int(sys.argv[1]))
    tested = agree = 0; hist = {}
    while tested < 3000:
        n = random.randint(3, 7)
        acts = list({((random.randrange(n), random.randrange(2)), (random.randrange(n), random.randrange(2)))
                     for _ in range(random.randint(n, 3 * n))})
        acts = [(p, e) for p, e in acts if p != e]
        f = comps(n, acts)
        roots = list({f((v, b)) for v in range(n) for b in (0, 1)})
        random.shuffle(roots)
        G, used = [], set()
        for c in roots[:random.randint(1, len(roots))]:
            lits = [(v, b) for v in range(n) for b in (0, 1) if f((v, b)) == c and v not in used]
            if lits:
                l = random.choice(lits); G.append(l); used.add(l[0])
        sI = tuple(random.randrange(2) for _ in range(n))
        tested += 1
        sIint = sum(b << v for v, b in enumerate(sI))
        a = strips_dist(n, acts, sIint, dict(G)) is not None; b = reach_txs(n, sI, G, acts, f)
        agree += a == b; hist[(a, b)] = hist.get((a, b), 0) + 1
    print("tested", tested, "agree", agree, hist)
