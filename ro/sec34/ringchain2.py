"""Twisted-ring doubler chain (all states twinned).  Ring i: D_{i-1}, Y_i, D_i, Y'_i.
D_0: h -> p -> p2 -> g (h, g private).  D_i (0<i<K): p -> p2 -> {e, e'} -> p.  D_K: e <-> e'.
Y_i: ya <-> yb, ya ~ p(D_{i-1}), yb ~ e(D_i); Y'_i: ya' ~ p2(D_{i-1}), yb' ~ e'(D_i).
Random s_I sides and goals; report the longest shortest run per K."""
import sys, random
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxhand import solve

def build(K):
    arcs, twin = [], {}
    def pair(a, b): twin[a] = b; twin[b] = a
    D = [len(arcs)]; arcs.append({'h': ['p'], 'p': ['p2'], 'p2': ['g'], 'g': []})
    Y, Yp = [None], [None]
    for i in range(1, K + 1):
        y = len(arcs); arcs.append({'a': ['b'], 'b': ['a']})
        yp = len(arcs); arcs.append({'a': ['b'], 'b': ['a']})
        d = len(arcs)
        if i < K:
            arcs.append({'p': ['p2'], 'p2': ['e', 'f'], 'e': ['p'], 'f': ['p']})
        else:
            arcs.append({'e': ['f'], 'f': ['e']})
        pair((y, 'a'), (D[-1], 'p')); pair((yp, 'a'), (D[-1], 'p2'))
        pair((y, 'b'), (d, 'e')); pair((yp, 'b'), (d, 'f'))
        D.append(d); Y.append(y); Yp.append(yp)
    return arcs, twin

if __name__ == '__main__':
    K = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
    arcs, twin = build(K)
    pairs = sorted({tuple(sorted((a, b))) for a, b in twin.items()})
    best = (-1, None, None)
    for it in range(N):
        sI = {p[rng.randrange(2)] for p in pairs}
        sI.add((0, 'h'))
        if any(not any((t, s) in sI for s in arcs[t]) for t in range(len(arcs))): continue
        goal = [rng.choice(list(arcs[t])) for t in range(len(arcs))]
        d = solve(arcs, twin, sI, goal)
        if d is not None and d > best[0]: best = (d, sorted(sI), goal)
    print('K', K, 'tokens', len(arcs), 'best', best[0], best[1], best[2])
