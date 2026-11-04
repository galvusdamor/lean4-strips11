"""For causal-past Sep+ (refreshing) violators (HANDOFF.md section 28, conjecture N): check the
shape 'the var(p) event before k1 is a split p -> a', and try the swap
    split p->a (s) ... move p->b (k1) ... x->p (entry) move p->c (k2)
 => move p->a (s) ... x->p (entry) split p->b, move p->c
i.e. the actions of s and k1 trade places: s becomes the move p->a, and the split p->b is inserted
right before k2 (k1 removed).  The candidate plan is validated by executing it as a STRIPS plan
(same length), and its novelty and causal-past Sep+ are compared.
Usage (from the project dir): python3 ro/sec28/swapcheck.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import csep


def valid(acts, plan, u):
    s = 0
    for k in plan:
        pv, pb, ev, eb = acts[k]
        if (s >> pv) & 1 != pb: return False
        s = s | (1 << ev) if eb else s & ~(1 << ev)
    return s == u


def novelty(P0, steps):
    tk = tokens(P0, steps)
    return sum(1 for i, s in enumerate(steps) if s[0] == 'split' or tk[i][1])


acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); res = Counter(); done = set()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(11)):
    if tuple(pl) in done: continue
    done.add(tuple(pl))
    P0, steps = regress(n, acts, pl, u); bad = csep(P0, steps, past=True)
    if not bad: continue
    nov0 = novelty(P0, steps)
    for (k1, k2, p) in bad:
        prev = [i for i in range(k1) if steps[i][1][0] == p[0] or steps[i][2][0] == p[0]]
        s = prev[-1] if prev else None
        if s is None or steps[s][0] != 'split' or steps[s][1] != p:
            res['shape: other'] += 1; continue
        # in the plan, step i uses action pl[i]; the swap: s uses k1's... no: s becomes move p->a
        # (same action as the split, but now its regression kind will be 'move'), k1's action
        # (p->b) is moved to just before k2.
        new = pl[:k1] + pl[k1 + 1:k2] + [pl[k1]] + pl[k2:]
        if not valid(acts, new, u): res['shape ok, swap invalid'] += 1; continue
        P1, st1 = regress(n, acts, new, u)
        res[('swap valid', 'novelty %+d' % (novelty(P1, st1) - nov0),
             'still violates' if csep(P1, st1, past=True) else 'fixed')] += 1
print(dict(res))
