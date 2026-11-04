"""Causal Sep+ (HANDOFF.md section 28).  Steps on disjoint variable sets {var pre, var eff} commute;
the causal order is the transitive closure of 'earlier and sharing a variable'.  For consecutive
literal-level changes k1 < k2 at l, causal Sep+ asks for a novelty event f (token-level first
departure or split) that is not causally <= k1 and not causally > k2, i.e. one that some
interleaving of the same trace puts into (k1, k2].  This is invariant under re-interleaving.
Causal-past Sep+ (past=True) asks for f in the causal past of k2 but not in that of k1; it charges
each change to a distinct novelty event per literal, so it bounds C like Sep+.
Usage: python3 csep.py "<actions>" <far bits> [--sample N]"""
import sys, random
from spcheck import parse, bfs, regress, tokens, sample_shortest


def causal(steps):
    """below[j] = set of i <= j with i causally <= j (as a bitmask)."""
    m = len(steps); below = [0] * m; lastv = {}
    for j, (kind, p, e) in enumerate(steps):
        b = 1 << j
        for v in {p[0], e[0]}:
            if v in lastv: b |= below[lastv[v]]
            lastv[v] = j
        below[j] = b
    return below


def csep(P0, steps, past=False):
    below = causal(steps); tk = tokens(P0, steps)
    nov = [i for i, (kind, p, e) in enumerate(steps) if kind == 'split' or tk[i][1]]
    litlast = {}; prevchg = {}; bad = []
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1 = prevchg[p]
                if past:   # witness in the causal past of k2, not in that of k1
                    ok = any((below[i] >> f) & 1 and not (below[k1] >> f) & 1 for f in nov)
                else:
                    ok = any(not (below[k1] >> f) & 1 and not (below[f] >> i) & 1 or f == i for f in nov
                             if f != k1)
                if not ok: bad.append((k1, i, p))
            prevchg[p] = i
        litlast[p] = e
    return bad


if __name__ == "__main__":
    acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
    dist, par = bfs(n, acts); plan = []; w = u
    while w: w, k = par[w]; plan.append(k)
    plan.reverse()
    print("BFS plan: causal Sep+ violations", csep(*regress(n, acts, plan, u)),
          "causal-past Sep+ violations", csep(*regress(n, acts, plan, u), past=True))
    if '--sample' in sys.argv:
        N = int(sys.argv[sys.argv.index('--sample') + 1]); rng = random.Random(2)
        runs = [regress(n, acts, pl, u) for pl in sample_shortest(n, acts, dist, u, N, rng)]
        c1 = sum(bool(csep(*r)) for r in runs); c2 = sum(bool(csep(*r, past=True)) for r in runs)
        print("sampled %d shortest plans: causal Sep+ violated in %d, causal-past Sep+ violated in %d" % (N, c1, c2))
