import sys
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxcheck import parse
from mxfl import to_solve_args
from mxhand import solve
from collections import Counter
for f in sys.argv[1:]:
    L, toks = parse(open(f).read())
    arcs, twin, sI, goal = to_solve_args(toks)
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    k = len(arcs)
    print(f, 'len', d)
    for t in range(k):
        w = [run[0][t]] + [run[i][t] for i in range(1, len(run)) if run[i][t] != run[i-1][t]]
        pat = ''.join(('G' if (t, s) in sI else 'b') + str(s) for s in w)
        vis = Counter(w)
        print('  T%d' % t, pat, 'maxvis', max(vis.values()))
