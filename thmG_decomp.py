"""Theorem G decomposition of TG runs (HANDOFF.md section 22): cut at splits, new moves and tail
moves; classify segments as carousel (two moving tokens' cycles share a literal) or carousel-free;
report counts and lengths.  Usage: python3 thmG_decomp.py engine <L> | file <f>"""
import sys
from revisits import tg_run, parse


def decompose(P0, steps):
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    last = {}; ev = []                       # ev[i]: (token, p, e, kind) per step
    for kind, p, e in steps:
        if kind == "split": T = nt; nt += 1; ev.append((T, p, e, "split"))
        else:
            T = at.pop(p)
            new = last.get((T, p)) != e
            last[(T, p)] = e; ev.append((T, p, e, "new" if new else "rep"))
        at[e] = T
    # pieces: cut before splits and new moves
    pieces = []; cur = []
    for x in ev:
        if x[3] in ("split", "new") and cur: pieces.append(cur); cur = []
        cur.append(x)
    if cur: pieces.append(cur)
    segs = []
    for pc in pieces:
        # within a piece, a token's move is a tail move until it first repeats a literal in the piece
        seen = {}; seg = []
        for x in pc:
            T, p, e, k = x
            s = seen.setdefault(T, [p])
            tail = e not in s
            s.append(e)
            if tail and seg: segs.append(seg); seg = []
            seg.append(x)
        if seg: segs.append(seg)
    out = []
    for sg in segs:
        cyc = {}
        for T, p, e, k in sg: cyc.setdefault(T, set()).update([p, e])
        movers = [T for T in cyc]
        carousel = any(cyc[a] & cyc[b] for i, a in enumerate(movers) for b in movers[i + 1:])
        out.append((len(sg), carousel))
    return out


if __name__ == "__main__":
    if sys.argv[1] == "engine":
        from engine import instance
        n, acts, goal = instance(int(sys.argv[2])); P0, steps = tg_run(n, acts, sum(b << v for v, b in goal.items()))
    else:
        n, acts, goal = parse(sys.argv[2]); P0, steps = tg_run(n, acts, goal)
    segs = decompose(P0, steps)
    car = [l for l, c in segs if c]; free = [l for l, c in segs if not c]
    print("n=%d plan=%d segments=%d  carousel segments=%d (total length %d, max %d)  carousel-free max length %d" %
          (n, len(steps), len(segs), len(car), sum(car), max(car or [0]), max(free or [0])))
