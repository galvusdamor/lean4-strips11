"""Where is the witness of the choice-change lemma (HANDOFF.md sections 22-24)?  For every window
between consecutive new moves of a pair (t, q) in the BFS run of random MX instances, list the
first departures inside the window and classify the nearest-in-Delta one:
  'self'      : another state of t,
  'partner'   : the token u owning twin(q),
  'd=r'       : a token at distance r from t in the interaction graph Delta.
Also tests the candidate localisation 'some witness belongs to t or to a token that t's walk in
the window interacts with directly (a twin of a state t visits in the window)'.
Usage: python3 cfdloc.py <seed> <instances>"""
import random, sys
from collections import Counter, deque
from mxhand import solve


def rand_mx(k, m):
    arcs = [{s: [x for x in range(m) if x != s and random.random() < 0.4] for s in range(m)} for _ in range(k)]
    twin = {}; sI = set()
    states = [(t, s) for t in range(k) for s in range(m)]; random.shuffle(states)
    for (t, s) in states:
        if (t, s) in twin or random.random() < 0.25: continue
        cands = [(u, x) for (u, x) in states if u != t and (u, x) not in twin]
        if not cands: continue
        o = random.choice(cands); twin[(t, s)] = o; twin[o] = (t, s)
        sI.add((t, s) if random.random() < 0.5 else o)
    for t in range(k):
        h = random.randrange(m)
        if (t, h) not in twin: sI.add((t, h))
    goal = [random.randrange(m) for _ in range(k)]
    return arcs, twin, sI, goal


def windows(run):
    k = len(run[0]); last = {}; fd = []; new = {}
    for i in range(1, len(run)):
        for t in range(k):
            p, q = run[i - 1][t], run[i][t]
            if p == q: continue
            if (t, p) not in last: fd.append((i, (t, p))); new.setdefault((t, p), []).append(i)
            elif last[(t, p)] != q: new.setdefault((t, p), []).append(i)
            last[(t, p)] = q
    for key, ts in new.items():
        for a, b in zip(ts, ts[1:]):
            yield key, a, b, [w for (i, w) in fd if a < i < b and w != key]


if __name__ == "__main__":
    random.seed(int(sys.argv[1])); N = int(sys.argv[2])
    cls = Counter(); local_fail = 0; nwin = 0; viol = 0
    for _ in range(N):
        k = random.randint(3, 5); m = random.randint(3, 5)
        arcs, twin, sI, goal = rand_mx(k, m)
        d, run = solve(arcs, twin, sI, goal, want_run=True)
        if not d: continue
        adj = {t: set() for t in range(k)}
        for (t, s), (u, x) in twin.items(): adj[t].add(u)
        for (t, q), a, b, wit in windows(run):
            nwin += 1
            if not wit: viol += 1; continue
            dist = {t: 0}; dq = deque([t])
            while dq:
                x = dq.popleft()
                for y in adj[x]:
                    if y not in dist: dist[y] = dist[x] + 1; dq.append(y)
            u = twin.get((t, q), (None,))[0]
            best = min(wit, key=lambda w: dist.get(w[0], 99))
            c = "self" if best[0] == t else "partner" if best[0] == u else "d=%d" % dist.get(best[0], 99)
            cls[c] += 1
            visited = {run[i][t] for i in range(a, b + 1)}
            near = {t} | {twin[(t, s)][0] for s in visited if (t, s) in twin}
            if not any(w[0] in near for w in wit): local_fail += 1
    print("windows %d  cfd violations %d  nearest witness %s  'direct contact' localisation fails %d" %
          (nwin, viol, dict(cls), local_fail))
