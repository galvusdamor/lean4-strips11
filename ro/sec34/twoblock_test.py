import sys
from twoblock import reduce_two_block, valid
which = sys.argv[1]
if which == 'chain':
    sys.argv = [sys.argv[0], '25000', '21']
    exec(open('chaintw2.py').read().split('trials = int(sys.argv[1])')[0])
    for it in range(25000):
        walks = make(); mv = simulate(walks)
        if mv is None: continue
        ok = True
        for side in 'LR':
            for j in (1, 2):
                U = tid[side + ['X', 'T1', 'T2'][j - 1]]; L = tid[side + ['T1', 'T2', 'B'][j - 1]]
                c = tid[side + 'c%de0' % j]; d = tid[side + 'c%df0' % j]
                Qp = [(U, 'e'), (c, 'a'), (L, 'p2'), (d, 'b')]; Qm = [(U, 'f'), (d, 'a'), (L, 'p'), (c, 'b')]
                if ring_cut(mv, walks, Qp) or ring_cut(mv, walks, Qm): ok = False; break
            if not ok: break
        if ok: break
else:
    K_ = int(sys.argv[2]); seed = sys.argv[3]
    script = 'ladder.py' if which == 'ladder' else 'ladmx.py'
    sys.argv = [sys.argv[0], str(K_), seed, '0']
    exec(open(script).read().split('found = None')[0])
    for tries in range(5000):
        P = params_random(); walks = walks_of(P); mv = simulate(walks, P['prio'])
        if mv: break
start = [w[0] for w in walks]
assert valid(mv, start, twin)
log = []
red = reduce_two_block(mv, start, twin, log)
print(which, sys.argv[1:], 'length', len(mv), '-> two-block-minimal', len(red), 'steps', len(log))
from collections import Counter
V = Counter((t, s) for t, s in enumerate(start))
for (t, a, b) in red: V[(t, b)] += 1
print('  max visits per (token,state) in two-block-minimal run:', max(V.values()),
      ' histogram:', sorted(Counter(V.values()).items()))
