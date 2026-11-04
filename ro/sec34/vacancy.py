"""Vacancy (cause) chains in shortest MX runs: lengths and repeated slots."""
import sys, random
sys.path.insert(0, '/home/gregor/Workspace/projects/strips')
from mxfl import random_mx
from mxhand import solve
def chains(run, twin):
    k = len(run[0]); moves = []
    for i in range(1, len(run)):
        t = next(t for t in range(k) if run[i][t] != run[i - 1][t])
        moves.append((i, t, run[i - 1][t], run[i][t]))
    cause = {}
    for j, (i, t, a, b) in enumerate(moves):
        if not any(m[1] == t and m[3] == a for m in moves[j + 1:]): continue  # last departure
        o = twin.get((t, a))
        assert o is not None, 'return to a private state'
        nxt = next(jj for jj in range(j + 1, len(moves)) if moves[jj][1] == o[0] and moves[jj][3] == o[1])
        cause[j] = nxt
    pred = {v: u for u, v in cause.items()}
    assert len(pred) == len(cause)
    out = []
    for j in range(len(moves)):
        if j in pred: continue
        ch = [j]
        while ch[-1] in cause: ch.append(cause[ch[-1]])
        out.append([(moves[x][1], moves[x][2]) for x in ch])
    return out
rng = random.Random(int(sys.argv[1])); tot = 0; worst = 0; rep = 0; longest = None
for _ in range(int(sys.argv[2])):
    k = rng.randint(2, 5); m = rng.randint(3, 6); cyc = rng.random() < 0.5
    arcs, twin, sI, goal = random_mx(k, m, cyc, rng)
    d, run = solve(arcs, twin, sI, goal, want_run=True)
    if d is None or d < 2: continue
    tot += 1
    for ch in chains(run, twin):
        if len(ch) > worst: worst = len(ch); longest = (d, ch)
        if len(set(ch)) < len(ch): rep += 1
print('runs', tot, 'longest chain', worst, 'chains with a repeated slot', rep)
print('example', longest)
