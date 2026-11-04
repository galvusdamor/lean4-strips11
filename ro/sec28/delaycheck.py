"""Machine check of the Delay lemma (HANDOFF.md section 28a) on sampled shortest plans.
For every pair of consecutive literal-level changes k1 < k2 out of p (refreshing splits) where
k1's token X stays on b = eff(k1) throughout Delta = past(k2) minus past(k1):
  P1: the var(p) event e before k1 is not X's arrival at p (move/split into p) - the lemma says
      such a plan would not be shortest;
  P2: postponing the events between k1 and k2 outside past(k2) to just after k2, and moving k1's
      action to just before k2, gives a valid plan of the same length.  Its TG run has smaller
      Phi = sum_t |P_t| whenever Delta has no splits (in particular for every violation).
Usage (from the project dir): python3 ro/sec28/delaycheck.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal


def valid(acts, plan, u):
    s = 0
    for k in plan:
        pv, pb, ev, eb = acts[k]
        if (s >> pv) & 1 != pb: return False
        s = s | (1 << ev) if eb else s & ~(1 << ev)
    return s == u


def phi(P0, steps):
    size = len(P0); f = 0
    for kind, p, e in steps:
        f += size
        if kind == 'split': size += 1
    return f


acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 300
dist, par = bfs(n, acts); res = Counter()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(17)):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps)
    f0 = phi(P0, steps); m = len(steps)
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e and p in prevchg:
            k1, k2 = prevchg[p], i; X = tk[k1][0]; b = steps[k1][2]
            past1 = [j for j in range(m) if (below[k1] >> j) & 1]
            D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
            if not any(b[0] in (steps[j][1][0], steps[j][2][0]) for j in D if j != k2) and steps[k2][2][0] != b[0]:
                prev = [j for j in range(k1) if p[0] in (steps[j][1][0], steps[j][2][0])]
                ek = 'initial' if not prev else ('arrival' if steps[prev[-1]][2] == p else
                     'split from p' if steps[prev[-1]][0] == 'split' and steps[prev[-1]][1] == p else 'other')
                # pi_lin: keep everything up to k1 in place; postpone the events between k1 and k2
                # that are not in past(k2) to just after k2.  Delta has no splits in a violation,
                # so this can only lower Phi.  pi': move k1 to just before k2.
                mid = [j for j in range(k1 + 1, k2) if j in set(D)]
                post = [j for j in range(k1 + 1, k2) if j not in set(D)]
                order = list(range(k1)) + mid + [k1, k2] + post + list(range(k2 + 1, m))
                new = [pl[j] for j in order]
                ok = valid(acts, new, u)
                f1 = phi(*regress(n, acts, new, u)) if ok else None
                spl = any(steps[j][0] == 'split' for j in D)
                res[(ek, 'valid' if ok else 'INVALID', 'Delta has split' if spl else 'no split',
                     'phi down' if ok and f1 < f0 else 'phi NOT down')] += 1
            prevchg[p] = i
        elif p in litlast and litlast[p] != e: prevchg[p] = i
        litlast[p] = e
print(dict(res))
