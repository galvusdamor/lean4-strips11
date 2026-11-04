"""Doubler chain with a mutual top (HANDOFF §32): X1 (shared {p}) and X1' (shared {not p}) twinned
at p; each figure-eight's two lobe states are twinned with the two shared-path states of the
figure-eight one level down; the bottom is a 2-cycle token.  Sample start sides and goals; report
the longest shortest run per depth K."""
import sys, random
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxhand import solve

def build(K):
    arcs, twin = [], {}
    def pair(a, b): twin[a] = b; twin[b] = a
    def side(top_state_pair_partner):
        toks = []
        # top figure-eight: shared P0, lobes c, d (length 1)
        t = len(arcs); arcs.append({'P0': ['c', 'd'], 'c': ['P0'], 'd': ['P0']}); toks.append(t)
        for lvl in range(1, K):
            t = len(arcs)
            arcs.append({'P0': ['P1'], 'P1': ['c', 'd'], 'c': ['P0'], 'd': ['P0']}); toks.append(t)
        t = len(arcs); arcs.append({'u0': ['u1'], 'u1': ['u0']}); toks.append(t)
        for a, b in zip(toks, toks[1:]):
            if b == toks[-1]:
                pair((a, 'c'), (b, 'u0')); pair((a, 'd'), (b, 'u1'))
            else:
                pair((a, 'c'), (b, 'P0')); pair((a, 'd'), (b, 'P1'))
        return toks
    L = side(None); R = side(None)
    pair((L[0], 'P0'), (R[0], 'P0'))
    return arcs, twin

K = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
arcs, twin = build(K)
pairs = sorted({tuple(sorted((a, b))) for a, b in twin.items()})
best = (-1, None)
for it in range(N):
    sI = {p[rng.randrange(2)] for p in pairs}
    for t in range(len(arcs)):
        for s in arcs[t]:
            if (t, s) not in twin and rng.random() < 0.3: sI.add((t, s))
    if any(not any((t, s) in sI for s in arcs[t]) for t in range(len(arcs))): continue
    goal = [rng.choice(list(arcs[t])) for t in range(len(arcs))]
    d = solve(arcs, twin, sI, goal)
    if d is not None and d > best[0]: best = (d, sorted(sI), goal)
print('K', K, 'tokens', len(arcs), 'best', best[0])
