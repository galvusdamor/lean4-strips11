"""How do Phi-minimal plans avoid old crossing tokens?  (HANDOFF.md section 30)  Take a shortest plan with
a hard-core lap crossed by an old token; find the latest prefix length j from which a shortest
completion with lower Phi exists (random completions); print the original and the best completion
from that point.
Usage (from the project dir): python3 ro/sec28/crossfix.py "<actions>" <far> [K]"""
import sys, random
sys.path.insert(0, '.')
from collections import deque
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
K = int(sys.argv[3]) if len(sys.argv) > 3 else 400
dist, par = bfs(n, acts)
def apply(s, k):
    pv, pb, ev, eb = acts[k]
    if (s >> pv) & 1 != pb: return None
    return s | (1 << ev) if eb else s & ~(1 << ev)
succ = {s: [(k, t) for k in range(len(acts)) for t in [apply(s, k)] if t is not None and t in dist] for s in dist}
pred = {}
for s in succ:
    for k, t in succ[s]: pred.setdefault(t, []).append(s)
rd = {u: 0}; q = deque([u])
while q:
    t = q.popleft()
    for s in pred.get(t, []):
        if s not in rd: rd[s] = rd[t] + 1; q.append(s)
def phi(pl):
    P0, steps = regress(n, acts, pl, u); size = len(P0); f = 0
    for kind, p, e in steps:
        f += size
        if kind == 'split': size += 1
    return f
def oldcross(pl):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1]); last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        X = tk[g][0]
        if (X, x) in last:
            a = last[(X, x)]
            walk = [j for j in range(a, g) if tk[j][0] == X and steps[j][0] == 'move']
            if a not in nov and not any(j in nov for j in walk):
                c = next(j for j in range(a + 1, g) if x[0] in (steps[j][1][0], steps[j][2][0]))
                if steps[c][0] != 'split':
                    Z = tk[c][0]; xh = steps[c][2]
                    cp = next((j for j in range(c + 1, g) if steps[j][0] == 'move' and steps[j][1] == xh and tk[j][0] == Z), None)
                    if cp is not None and cp not in nov: return (a, g, c, cp)
        last[(X, x)] = g
    return None
into = {}
for pv, pb, ev, eb in acts: into.setdefault((ev, eb), set()).add((pv, pb))
def hasreloc(pl):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); m = len(steps)
    at = {l: ('i', l) for l in P0}; conf = []; born = {}
    for i, (kind, p, e) in enumerate(steps):
        conf.append(dict(at))
        if kind == 'split':
            T = tk[i][0]; at[e] = T; born[T] = (i, e); at[p] = T + 1; born[T + 1] = (i, p)
        else:
            T = at.pop(p); at[e] = T
    for T, (s, w) in born.items():
        c1 = next((j for j in range(s + 1, m) if steps[j][0] == 'move' and tk[j][0] == T), None)
        if c1 is None: continue
        if any(z in conf[c1] and conf[c1][z] != T for z in into.get(steps[c1][2], ())): return True
    return False
rng = random.Random(3)
want_noreloc = '--noreloc' in sys.argv
pl = next(p for p in sample_shortest(n, acts, dist, u, 8000, rng) if oldcross(p) and (not want_noreloc or not hasreloc(p)))
L = len(pl); f0 = phi(pl); oc = oldcross(pl)
states = [0]
for k in pl: states.append(apply(states[-1], k))
def complete(j):
    cur = states[j]; comp = []
    while cur != u:
        opts = [(k, t) for k, t in succ[cur] if rd.get(t, 10**9) == rd[cur] - 1]
        k, t = rng.choice(opts); comp.append(k); cur = t
    return pl[:j] + comp
best = None
for j in range(L, -1, -1):
    cands = [complete(j) for _ in range(K)]
    lower = [c for c in cands if phi(c) < f0 and oldcross(c) is None]
    if lower: best = (j, min(lower, key=phi)); break
def show(p, title):
    P0, steps = regress(n, acts, p, u); tk = tokens(P0, steps)
    print(title, 'Phi', phi(p), 'old crossing', oldcross(p), 'P0', ' '.join(lit(x) for x in P0))
    for i, (kd, a, b) in enumerate(steps):
        print('   %2d %-5s tok %2d %4s -> %-4s %s' % (i, kd, tk[i][0], lit(a), lit(b), 'NOV' if kd == 'split' or tk[i][1] else ''))
show(pl, 'ORIGINAL (old crossing at a,g,c,c\' = %s)' % (oc,))
if best: print('latest prefix with a lower-Phi completion: j =', best[0]); show(best[1], 'REPAIRED')
