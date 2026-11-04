"""Ladder instances: exact BFS eccentricity (longest shortest run over all goals) for random s_I sides."""
import sys, random, subprocess
from mutual import instance
K = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
toks, tw = [], []
def tok(name, arcs): toks.append((name, list(arcs), arcs)); return len(toks) - 1
FE = lambda: {'p': ['p2'], 'p2': ['e', 'f'], 'e': ['p'], 'f': ['p']}
X = [tok('X%d' % j, FE()) for j in range(K)]; Y = [tok('Y%d' % j, FE()) for j in range(K)]
X.append(tok('B', {'h': ['p'], 'p': ['p2'], 'p2': ['g'], 'g': []})); Y.append(tok("B'", {'h': ['p'], 'p': ['p2'], 'p2': ['g'], 'g': []}))
for j in range(K):
    for nm, (u, us), (l, ls) in (('c1', (X[j], 'e'), (X[j + 1], 'p')), ('c3', (Y[j], 'e'), (X[j + 1], 'p2')),
                                  ('c4', (Y[j], 'f'), (Y[j + 1], 'p2')), ('c2', (X[j], 'f'), (Y[j + 1], 'p'))):
        c = tok('%s_%d' % (nm, j), {'a': ['b'], 'b': ['a']})
        tw.append(((u, us), (c, 'b'))); tw.append(((c, 'a'), (l, ls)))
tw.append(((X[0], 'p'), (Y[0], 'p'))); tw.append(((X[0], 'p2'), (Y[0], 'p2')))
best = -1
for it in range(N):
    sI = {pr[rng.randrange(2)] for pr in tw}
    for t, (n, sts, a) in enumerate(toks):
        if 'h' in sts: sI.add((t, 'h'))
    if any(not any((t, s) in sI for s in sts) for t, (n, sts, a) in enumerate(toks)): continue
    r = subprocess.run(['./mxbfs'], input=instance(toks, tw, sI), capture_output=True, text=True)
    f = r.stdout.split()
    if not f: print('bfs failed', r.stderr[:200]); break
    d = int(f[0])
    if d > best: best = d; print('it', it, 'best', d, flush=True)
print('K', K, 'tokens', len(toks), 'best', best)
