# Hand-built MX instances: BFS, sample shortest runs with random tie-breaking, check the local
# choice-change lemma (between consecutive new moves of (t, q), t or the owner of twin(q) makes a
# first departure).  Instance: dict token -> (arcs dict, start, goal); twins: list of pairs
# ((token, state), (token, state)).  Usage: import and call check(inst, twins, samples).
import random
from collections import deque
def check(inst, twins, samples=200, seed=1, verbose=True):
    toks = sorted(inst); tw = {}
    for a, b in twins: tw[a] = b; tw[b] = a
    start = tuple(inst[z][1] for z in toks); goal = tuple(inst[z][2] for z in toks)
    def ok(cfg):
        occ = {(z, cfg[i]) for i, z in enumerate(toks)}
        return all(tw.get(c) not in occ for c in occ)
    assert ok(start)
    dist = {start: 0}; dq = deque([start]); preds = {}
    while dq:
        c = dq.popleft()
        occ = {(z, c[i]) for i, z in enumerate(toks)}
        for i, z in enumerate(toks):
            for n in inst[z][0].get(c[i], []):
                if tw.get((z, n)) in occ: continue
                d = c[:i] + (n,) + c[i + 1:]
                if d not in dist: dist[d] = dist[c] + 1; dq.append(d)
                if dist[d] == dist[c] + 1: preds.setdefault(d, []).append(c)
    if goal not in dist: print('unsolvable'); return None
    L = dist[goal]; rng = random.Random(seed); viol = 0
    for s in range(samples):
        run = [goal]
        while run[-1] != start: run.append(rng.choice(preds[run[-1]]))
        run.reverse()
        # moves
        mv = []
        for c, d in zip(run, run[1:]):
            i = [j for j in range(len(toks)) if c[j] != d[j]][0]; mv.append((toks[i], c[i], d[i]))
        departed = set(); last = {}; prevnew = {}; fds = []
        for tm, (z, p, n) in enumerate(mv):
            isnew = (z, p) not in departed or last[(z, p)] != n
            if (z, p) not in departed: fds.append((tm, z, p)); departed.add((z, p))
            if isnew:
                if (z, p) in prevnew:
                    a = prevnew[(z, p)]; partner = tw.get((z, p), (None,))[0]
                    wit = [f for f in fds if a < f[0] < tm and (f[1], f[2]) != (z, p) and f[1] in (z, partner)]
                    if not wit:
                        viol += 1
                        if verbose and viol <= 1:
                            print('VIOLATION: token', z, 'state', p, 'new moves at', a, tm, 'partner', partner)
                            for k2, m2 in enumerate(mv): print('   ', k2, m2)
                prevnew[(z, p)] = tm
            last[(z, p)] = n
    print('shortest length', L, 'violating sampled runs', viol, 'of', samples)
    return viol
if __name__ == '__main__':
    # k = 2 example of section 25 (no violation expected: u is novel)
    inst = {'t': ({'s1': ['q'], 'q': ['s1', 's2']}, 's1', 's2'),
            'u': ({'u0': ['A'], 'A': ['x'], 'x': ['B'], 'B': ['y'], 'y': ['C'], 'C': ['z']}, 'u0', 'z')}
    check(inst, [(('t', 's1'), ('u', 'A')), (('t', 'q'), ('u', 'B')), (('t', 's2'), ('u', 'C'))])
