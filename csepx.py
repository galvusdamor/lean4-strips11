"""Inspect causal-past Sep+ windows with few witnesses (HANDOFF.md section 28).
For consecutive literal-level changes k1 < k2 at l, Delta = past(k2) minus past(k1); witnesses are
the novelty events (first departures, splits) in Delta.  Prints windows with <= W witnesses,
listing Delta in run order with token ids.  Uses refreshing splits.
Usage: python3 csepx.py "<actions>" <far bits> [W] [--sample N]"""
import sys, random
import spcheck
from spcheck import parse, bfs, regress, tokens, sample_shortest, lit
from csep import causal
spcheck.FRESH2 = True


def windows(P0, steps):
    below = causal(steps); tk = tokens(P0, steps)
    nov = [i for i, (kind, p, e) in enumerate(steps) if kind == 'split' or tk[i][1]]
    litlast = {}; prevchg = {}; out = []
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1 = prevchg[p]
                D = [j for j in range(i + 1) if (below[i] >> j) & 1 and not (below[k1] >> j) & 1]
                out.append((k1, i, p, D, [f for f in nov if f in D]))
            prevchg[p] = i
        litlast[p] = e
    return out, tk


def dump(P0, steps, k1, k2, p, D, wit, tk):
    print("window (%d,%d] at %s, |Delta|=%d, witnesses %s" % (k1, k2, lit(p), len(D), wit))
    for j in sorted(set(D) | {k1}):
        kind, a, b = steps[j]; T, f = tk[j]
        print("   %3d %-5s tok %2d %4s -> %-4s %s%s" % (j, kind, T, lit(a), lit(b),
              'NOV' if (kind == 'split' or f) else '   ', '  (k1)' if j == k1 else ''))


if __name__ == "__main__":
    acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
    Wmax = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3].isdigit() else 1
    dist, par = bfs(n, acts); plan = []; w = u
    while w: w, k = par[w]; plan.append(k)
    plans = [plan[::-1]]
    if '--sample' in sys.argv:
        plans += sample_shortest(n, acts, dist, u, int(sys.argv[sys.argv.index('--sample') + 1]), random.Random(3))
    shown = 0
    for pl in plans:
        P0, steps = regress(n, acts, pl, u); ws, tk = windows(P0, steps)
        for (k1, k2, p, D, wit) in ws:
            if len(wit) <= Wmax and shown < 6:
                shown += 1; print("P0:", ' '.join(lit(x) for x in P0)); dump(P0, steps, k1, k2, p, D, wit, tk)
