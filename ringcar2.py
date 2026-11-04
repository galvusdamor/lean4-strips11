"""Two carousels with cross twins (HANDOFF.md section 22, obstruction II): rings A (length LA) and
B (length LB), kA and kB anonymous tokens moving forward, a random matching of twins between A's
and B's positions (plus optional twins inside a ring).  Exact BFS between random configurations;
reports the largest number of laps one token makes in a shortest path (identities by order on
each ring).  Usage: python3 ringcar2.py <seed> <instances> <LA> <kA> <LB> <kB>"""
import random, sys
from collections import deque


def run(LA, LB, twin, start, goal):
    # positions: ('A', i) / ('B', j); configuration: frozenset of positions
    def nxt(p): return (p[0], (p[1] + 1) % (LA if p[0] == 'A' else LB))
    par = {start: None}; q = deque([start])
    while q:
        u = q.popleft()
        if u == goal:
            path = [u]
            while par[u] is not None: u = par[u]; path.append(u)
            return path[::-1]
        for p in u:
            p2 = nxt(p)
            if p2 in u: continue
            w = (u - {p}) | {p2}
            t = twin.get(p2)
            if t is not None and t != p and t in w: continue
            if w not in par: par[w] = u; q.append(w)
    return None


def laps(path, LA, LB):
    cur = {p: p for p in path[0]}; moved = {p: 0 for p in path[0]}
    for a, b in zip(path, path[1:]):
        src = next(iter(a - b)); dst = next(iter(b - a))
        tok = next(t for t, p in cur.items() if p == src); cur[tok] = dst; moved[tok] += 1
    return max(moved[t] // (LA if t[0] == 'A' else LB) for t in moved), max(moved.values())


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); LA, kA, LB, kB = map(int, sys.argv[3:7]); best = (0, 0); tested = 0
    for _ in range(int(sys.argv[2])):
        A = [('A', i) for i in range(LA)]; B = [('B', j) for j in range(LB)]; rng.shuffle(A); rng.shuffle(B)
        twin = {}
        for a, b in zip(A, B):
            if rng.random() < 0.85: twin[a] = b; twin[b] = a
        def ok(c): return all(twin.get(p) not in c for p in c)
        def rand_conf():
            for _ in range(200):
                c = frozenset(rng.sample([('A', i) for i in range(LA)], kA) + rng.sample([('B', j) for j in range(LB)], kB))
                if ok(c): return c
        s, g = rand_conf(), rand_conf()
        if s is None or g is None: continue
        path = run(LA, LB, twin, s, g)
        if path is None: continue
        tested += 1; lp = laps(path, LA, LB)
        if lp > best: best = lp; print("new max: laps %d (moves of one token %d), path length %d" % (lp[0], lp[1], len(path) - 1), flush=True)
    print("tested", tested, "max laps of one token", best[0], "(LA=%d kA=%d LB=%d kB=%d)" % (LA, kA, LB, kB))
