"""Choice-change lemma in general TG runs (HANDOFF.md section 24).  Token identities by the stay
convention.  For each window between consecutive new moves of (X, q) (X's first departure from
literal q, then departures to a different successor than the previous one) check
  global: some other (token, literal) pair makes its first departure inside the window;
  local : such a first departure is made by X or by a token that occupies var(q) in the window;
  split : a split happens inside the window.
Usage: python3 tgcfd.py engine <L> | file <eccs output> | random <seed> <count>"""
import sys, random
from revisits import tg_run, parse


def windows(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    occ = [dict((l[0], at[l]) for l in at)]                 # var -> token, per time
    last = {}; new = {}; fd = []; splits = []
    for i, (kind, p, e) in enumerate(steps, 1):
        if kind == "split": T = nt; nt += 1; splits.append(i)
        else:
            T = at.pop(p)
            if (T, p) not in last: fd.append((i, (T, p))); new.setdefault((T, p), []).append(i)
            elif last[(T, p)] != e: new.setdefault((T, p), []).append(i)
            last[(T, p)] = e
        at[e] = T
        occ.append(dict((l[0], at[l]) for l in at))
    for (X, q), ts in new.items():
        for a, b in zip(ts, ts[1:]):
            users = {occ[i].get(q[0]) for i in range(a, b + 1)} - {None}
            wit = [w for (i, w) in fd if a < i < b and w != (X, q)]
            yield (X, q, a, b, bool(wit), any(w[0] == X or w[0] in users for w in wit),
                   any(a < s < b for s in splits))


def report(name, P0, steps):
    W = list(windows(P0, steps))
    g = sum(w[4] for w in W); l = sum(w[5] for w in W); s = sum(w[6] for w in W)
    bad = [w for w in W if not w[4] and not w[6]]
    print("%s: plan %d, windows %d, global witness %d, local witness %d, split inside %d, neither FD nor split %d"
          % (name, len(steps), len(W), g, l, s, len(bad)))
    return len(W), g, l, s, len(bad)


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        n, acts, goal = instance(int(sys.argv[2])); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
        report("engine %s" % sys.argv[2], P0, steps)
    elif sys.argv[1] == "file":
        for f in sys.argv[2:]:
            n, acts, goal = parse(f); P0, steps = tg_run(n, acts, goal); report(f.split("/")[-1], P0, steps)
    else:
        from tg import rand_inst
        from clonecheck import tg_run as tgr
        random.seed(int(sys.argv[2])); tot = [0] * 5
        for _ in range(int(sys.argv[3])):
            n = random.randint(3, 7)
            acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
            r = tgr(n, acts, sI, G)
            if r is None: continue
            P0 = {v: b for v, b in enumerate(r[0]) if b is not None}
            W = list(windows(P0, r[1]))
            for w in W:
                tot[0] += 1; tot[1] += w[4]; tot[2] += w[5]; tot[3] += w[6]; tot[4] += (not w[4] and not w[6])
        print("random: windows %d, global witness %d, local witness %d, split inside %d, neither %d" % tuple(tot))
