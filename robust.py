# Robustness: if every weak component K of the literal graph has |A∩K| = |B∩K| <= 1 and every
# s_I literal of an A-empty variable lies in a component with |B∩K| = 0, then TG == TX.
import random, sys
from rush import reach_tx, reach_tg
random.seed(int(sys.argv[1]))
def comps(n, acts):
    par = {}
    def f(x):
        par.setdefault(x, x)
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for v in range(n):
        for b in (0, 1): f((v, b))
    for p, e in acts: par[f(p)] = f(e)
    return f
tested = agree = 0; hist = {}
for it in range(20000):
    n = random.randint(3, 7)
    acts = list({((random.randrange(n), random.randrange(2)), (random.randrange(n), random.randrange(2)))
                 for _ in range(random.randint(n, 3 * n))})
    acts = [(p, e) for p, e in acts if p[0] != e[0] or p[1] != e[1]]
    f = comps(n, acts)
    roots = list({f((v, b)) for v in range(n) for b in (0, 1)})
    random.shuffle(roots)
    tok = set(roots[:random.randint(1, len(roots))])     # components that carry one token
    def pick(cs):
        P = [None] * n; used = set()
        for c in cs:
            lits = [(v, b) for v in range(n) for b in (0, 1) if f((v, b)) == c and P[v] is None]
            if not lits: return None
            v, b = random.choice(lits); P[v] = b
        return tuple(P)
    A = pick(tok); B = pick(tok)
    if A is None or B is None: continue
    sI = []
    ok = True
    for v in range(n):
        if A[v] is not None: sI.append(A[v]); continue
        free = [b for b in (0, 1) if f((v, b)) not in tok]
        if not free: ok = False; break
        sI.append(random.choice(free))
    if not ok: continue
    tested += 1
    tx = reach_tx(A, B, acts); tg = reach_tg(n, tuple(sI), B, acts)
    agree += tx == tg; hist[(tx, tg)] = hist.get((tx, tg), 0) + 1
print("tested", tested, "agree", agree, hist)
