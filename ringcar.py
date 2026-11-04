"""Pure carousels (HANDOFF.md section 22, obstruction II): one or two directed rings of literals,
anonymous tokens moving forward, a random twin involution on the literals (twins exclude each
other), moves only.  Exact BFS between random configurations with the same token count; reports
the largest number of laps a single token makes in a shortest path (identities by order
preservation on each ring).  Usage: python3 ringcar.py <seed> <instances> <L> <k>"""
import random, sys
from collections import deque


def shortest(L, twin, start, goal):
    """Configurations: frozensets of positions on one ring 0..L-1."""
    def ok(c): return all(twin.get(p) not in c for p in c)
    par = {start: None}; q = deque([start])
    while q:
        u = q.popleft()
        if u == goal:
            path = [u]
            while par[u] is not None: u = par[u]; path.append(u)
            return path[::-1]
        for p in u:
            p2 = (p + 1) % L
            if p2 in u: continue
            w = (u - {p}) | {p2}
            if twin.get(p2) in w and twin.get(p2) != p2: continue
            if w not in par: par[w] = u; q.append(w)
    return None


def laps(path, L):
    """Track tokens by order: unwrap each token's position; max (moves // L)."""
    pos = sorted(path[0]); moved = {p: 0 for p in pos}; cur = {p: p for p in pos}   # token id = start pos
    for a, b in zip(path, path[1:]):
        src = next(iter(a - b)); dst = next(iter(b - a))
        tok = next(t for t, p in cur.items() if p == src)
        cur[tok] = dst; moved[tok] += 1
    return max(moved.values()) // L, max(moved.values())


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); L, k = int(sys.argv[3]), int(sys.argv[4]); best = (0, 0); tested = 0
    for _ in range(int(sys.argv[2])):
        lits = list(range(L)); rng.shuffle(lits); twin = {}
        for i in range(0, L - 1, 2):
            if rng.random() < 0.8: twin[lits[i]] = lits[i + 1]; twin[lits[i + 1]] = lits[i]
        def rand_conf():
            for _ in range(100):
                c = frozenset(rng.sample(range(L), k))
                if all(twin.get(p) not in c for p in c): return c
        s, g = rand_conf(), rand_conf()
        if s is None or g is None: continue
        path = shortest(L, twin, s, g)
        if path is None: continue
        tested += 1; lp = laps(path, L)
        if lp > best: best = lp; print("new max: laps %d (moves of one token %d), L=%d k=%d, path length %d" % (lp[0], lp[1], L, k, len(path) - 1), flush=True)
    print("tested", tested, "max laps of one token", best[0], "max moves of one token", best[1], "(L=%d)" % L)
