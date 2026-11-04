"""Mutual top X ~ X' at p; under each, K rings with m 2-cycle chain tokens per side.
Sample s_I sides at random, run mxbfs for the eccentricity (longest shortest run over goals)."""
import sys, random, subprocess

def build(K, m):
    toks = []   # list of (name, states(list), arcs(dict))
    tw = []
    def tok(name, arcs):
        toks.append((name, list(arcs), arcs)); return len(toks) - 1
    tops = []
    for side in 'LR':
        X = tok(side + 'X', {'p': ['e', 'f'], 'e': ['p'], 'f': ['p']})
        tops.append(X)
        U = X
        for j in range(1, K + 1):
            if j < K:
                L = tok(side + 'T%d' % j, {'p': ['p2'], 'p2': ['e', 'f'], 'e': ['p'], 'f': ['p']})
            else:
                L = tok(side + 'B', {'h': ['p'], 'p': ['p2'], 'p2': ['g'], 'g': []})
            for lobe, low in (('e', 'p'), ('f', 'p2')):
                prev = (U, lobe)
                for i in range(m):
                    c = tok(side + 'c%d%s%d' % (j, lobe, i), {'a': ['b'], 'b': ['a']})
                    tw.append((prev, (c, 'b'))); prev = (c, 'a')
                tw.append((prev, (L, low)))
            U = L
    tw.append(((tops[0], 'p'), (tops[1], 'p')))
    return toks, tw

def instance(toks, tw, sI):
    out = [str(len(toks))]
    for name, sts, arcs in toks:
        out.append(str(len(sts)))
        for s in sts: out.append(' '.join([str(len(arcs[s]))] + [str(sts.index(x)) for x in arcs[s]]))
    out.append(str(len(tw)))
    for (t, s), (u, v) in tw:
        out.append('%d %d %d %d' % (t, toks[t][1].index(s), u, toks[u][1].index(v)))
    for t, (name, sts, arcs) in enumerate(toks):
        S = [sts.index(s) for s in sts if (t, s) in sI]
        out.append(' '.join([str(len(S))] + [str(x) for x in S]))
    return '\n'.join(out) + '\n'

if __name__ == '__main__':
    K, m, N, seed = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    toks, tw = build(K, m)
    best = (-1,)
    for it in range(N):
        sI = {pr[rng.randrange(2)] for pr in tw}
        for t, (name, sts, arcs) in enumerate(toks):
            if 'h' in sts: sI.add((t, 'h'))
        if any(not any((t, s) in sI for s in sts) for t, (n, sts, a) in enumerate(toks)): continue
        r = subprocess.run(['./mxbfs'], input=instance(toks, tw, sI), capture_output=True, text=True)
        f = r.stdout.split()
        d = int(f[0])
        if d > best[0]:
            conf = [toks[t][1][int(x)] for t, x in enumerate(f[2:])]
            best = (d, sorted((toks[t][0], s) for t, s in sI), conf)
            print('it', it, 'best', d, flush=True)
    print('K', K, 'm', m, 'tokens', len(toks), 'best', best)
