import sys, subprocess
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
start = {(t, walks[t][0]) for t in range(len(walks))}
inp = instance(toks, tw, start) + ' '.join(str(toks[t][1].index(walks[t][-1])) for t in range(len(walks))) + '\n'
out = subprocess.run(['./mxbfs3'], input=inp, capture_output=True, text=True).stdout.split('\n')
path = [list(map(int, l.split())) for l in out[1:] if l.strip()][::-1]
short = [[toks[t][1][path[0][t]]] for t in range(len(walks))]
for a, b in zip(path, path[1:]):
    for t in range(len(walks)):
        if a[t] != b[t]: short[t].append(toks[t][1][b[t]])
for t in range(len(walks)):
    print('%-7s long(%2d) %-50s short(%d) %s' % (toks[t][0], len(walks[t]) - 1, ''.join(x if len(x) == 1 else x[-1].upper() for x in walks[t]), len(short[t]) - 1, ' '.join(short[t])))
