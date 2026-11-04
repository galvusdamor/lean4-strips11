"""Check the separating-arc lemma on random shortest MX runs: if X moves g -> h where partner(g) and
partner(h) lie in different components of Gamma - X (or g is untwinned), X never visits h again."""
import sys, random
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxfl import random_mx
from mxhand import solve
def comps_without(k, edges, X):
    par = list(range(k))
    def f(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for a, b in edges:
        if X in (a, b): continue
        par[f(a)] = f(b)
    return f
rng = random.Random(int(sys.argv[1])); tested = viol = runs = 0
for _ in range(int(sys.argv[2])):
    k = rng.randint(3, 6); m = rng.randint(3, 6); cyc = rng.random() < 0.3
    arcs, twin, sI, goal = random_mx(k, m, cyc, rng)
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if d is None or d < 3: continue
    runs += 1
    edges = {(t, u) for (t, s), (u, s2) in twin.items()}
    for i in range(1, len(run)):
        X = next(t for t in range(k) if run[i][t] != run[i - 1][t]); g, h = run[i - 1][X], run[i][X]
        f = comps_without(k, edges, X)
        pg, ph = twin.get((X, g)), twin.get((X, h))
        sep = pg is None or (ph is not None and f(pg[0]) != f(ph[0]))
        if not sep: continue
        tested += 1
        if any(run[j][X] == h and run[j - 1][X] != h for j in range(i + 1, len(run))):
            viol += 1; print('VIOLATION', arcs, twin, sorted(sI), goal, run, 'at', i)
print('runs', runs, 'separating traversals tested', tested, 'violations', viol)
