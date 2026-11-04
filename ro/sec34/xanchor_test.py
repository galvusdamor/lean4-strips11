"""Apply the extended anchor deletion to long runs (twisted chains, ladders) at many cuts."""
import sys, random
from collections import Counter
from xanchor import trace_edges, downclose, attempt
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
    names = [n for n, s, a in toks]
else:
    K_ = int(sys.argv[2]); seed = sys.argv[3]
    sys.argv = [sys.argv[0], str(K_), seed, '0']
    exec(open('ladder.py').read().split('found = None')[0])
    for tries in range(5000):
        P = params_random(); walks = walks_of(P); mv = simulate(walks, P['prio'])
        if mv: break
    names = [n for n, s, a in toks]
start = [w[0] for w in walks]
lockof = {}
for a, b in tw: lockof[a] = lockof[b] = tuple(sorted((a, b)))
n = len(mv); k = len(start)
# visit counts and H-region with a gap
V = Counter((t, s) for t in range(k) for s in [start[t]])
for (t, a, b) in mv: V[(t, b)] += 1
vals = sorted(set(V.values()), reverse=True); Rs = vals[0]
d = 0
while Rs - d - 1 in vals: d += 1
H = {x for x, v in V.items() if v >= Rs - d}
print('run length', n, 'R*', Rs, 'Delta', d, 'H-states', sorted((names[t], s) for t, s in H))
Ktok = sorted({t for t, s in H})
print('K =', [names[t] for t in Ktok])
pred = trace_edges(mv, start, twin, lockof)
succ = [set() for _ in range(n)]
for i in range(n):
    for p in pred[i]: succ[p].add(i)
res = Counter(); example = None
for tcut in range(0, n):
    C = set(range(tcut))
    # shrink: K-tokens at non-H states must have a maximal last arrival in C
    changed = True
    while changed:
        changed = False
        posC = list(start); lastC = {}
        for i in sorted(C):
            t, a, b = mv[i]; posC[t] = b; lastC[t] = i
        for z in Ktok:
            if (z, posC[z]) in H: continue
            a = lastC.get(z)
            if a is None: continue
            fut = {s for s in succ[a] if s in C}
            if fut:
                # remove the strict future of a inside C
                st = list(fut); rem = set(fut)
                while st:
                    x = st.pop()
                    for y in succ[x]:
                        if y in C and y not in rem: rem.add(y); st.append(y)
                C -= rem; changed = True; break
    r = attempt(mv, start, twin, lockof, Ktok, C)
    res[r[0]] += 1
    if r[0] == 'ok' and example is None: example = (tcut, len(C), r[1])
    if r[0] in ('cycle', 'replay-pos', 'replay-blocked', 'needs-cover'):
        print('cut', tcut, '->', r)
print(dict(res)); print('first ok (cut, |C|, moves removed):', example)
