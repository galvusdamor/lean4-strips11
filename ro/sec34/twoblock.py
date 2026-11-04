"""Two-block shortcut (generalised separating-arc lemma).

For a lap of token X between two entries into h (steps a1 < r, both moves of X into h), choose a set S
of other tokens.  New run: prefix before a1; the S-moves of steps a1+1..r (others frozen at their
step-a1 positions, X still on g); X's move into h; the remaining non-X moves of a1+1..r (S frozen at
their end positions, X on h); suffix.  Valid iff
  (C1) no S-move enters the twin of a frozen position of a non-S token at time a1 (incl. X on g),
  (C2) no rest-move enters the twin of an S-token's position after r, nor twin(h).
X's arrival is always valid (original steps a1 and r).  Feasibility is a closure computation."""

def lap_candidates(run_moves, start):
    """yield (X, a1, r): X enters h at a1 and again at r (next entry into h)."""
    k = len(start)
    entries = {}
    for i, (t, a, b) in enumerate(run_moves):
        entries.setdefault((t, b), []).append(i)
    for (t, h), lst in entries.items():
        for a1, r in zip(lst, lst[1:]):
            yield t, h, a1, r

def positions(run_moves, start):
    pos = [list(start)]
    cur = list(start)
    for (t, a, b) in run_moves:
        cur = list(cur); cur[t] = b; pos.append(cur)
    return pos   # pos[i] = configuration before move i

def two_block(run_moves, start, twin, X, h, a1, r, pos=None):
    if pos is None: pos = positions(run_moves, start)
    k = len(start)
    before = pos[a1]          # configuration before X's move at a1 (X on g)
    after = pos[r + 1]        # configuration after X's return at r
    g = before[X]
    inter = [run_moves[i] for i in range(a1 + 1, r + 1)]
    others = [j for j in range(k) if j != X]
    targets = {j: [b for (t, a, b) in inter if t == j] for j in others}
    tw = lambda t, s: twin.get((t, s))
    forced_in, forced_out = set(), set()
    for j in others:
        for b in targets[j]:
            o = tw(j, b)
            if o == (X, g): forced_out.add(j)          # an S-move would hit X on g
            if o == (X, h): forced_in.add(j)           # a rest-move would hit X on h
    # implication i in S => j in S  when (i in S, j not in S) violates C1 or C2
    imp = {i: set() for i in others}
    for i in others:
        for j in others:
            if i == j: continue
            bad = any(tw(i, b) == (j, before[j]) for b in targets[i]) or \
                  any(tw(j, b) == (i, after[i]) for b in targets[j])
            if bad: imp[i].add(j)
    S = set(forced_in); st = list(S)
    while st:
        x = st.pop()
        for y in imp[x]:
            if y not in S: S.add(y); st.append(y)
    if S & forced_out: return None
    return S

def apply_two_block(run_moves, start, X, a1, r, S):
    inter = list(range(a1 + 1, r + 1))
    new = run_moves[:a1]
    new += [run_moves[i] for i in inter if run_moves[i][0] in S]
    new.append(run_moves[a1])
    new += [run_moves[i] for i in inter if run_moves[i][0] not in S and run_moves[i][0] != X]
    new += run_moves[r + 1:]
    return new

def valid(run_moves, start, twin):
    cur = list(start)
    for (t, a, b) in run_moves:
        if cur[t] != a: return False
        o = twin.get((t, b))
        if o and cur[o[0]] == o[1]: return False
        cur[t] = b
    return True

def reduce_two_block(run_moves, start, twin, log=None):
    steps = 0
    while True:
        pos = positions(run_moves, start)
        done = False
        for (X, h, a1, r) in lap_candidates(run_moves, start):
            S = two_block(run_moves, start, twin, X, h, a1, r, pos)
            if S is None: continue
            new = apply_two_block(run_moves, start, X, a1, r, S)
            assert valid(new, start, twin), 'invalid two-block shortcut'
            assert len(new) < len(run_moves)
            if log is not None: log.append((X, a1, r, len(run_moves) - len(new)))
            run_moves = new; steps += 1; done = True; break
        if not done: return run_moves

def k_two_block(run_moves, start, twin, t1, t2, pos=None):
    """K-two-block shortcut between times t1 < t2 (configurations pos[t1], pos[t2]): K = tokens at the
    same state at t1 and t2 that move in between; others split into S (moved first) and R (after).
    Returns (K, S) or None."""
    if pos is None: pos = positions(run_moves, start)
    k = len(start); c1, c2 = pos[t1], pos[t2]
    inter = run_moves[t1:t2]
    movers = {t for (t, a, b) in inter}
    K = {t for t in movers if c1[t] == c2[t]}
    tw = lambda t, s: twin.get((t, s))
    targets = {j: [b for (t, a, b) in inter if t == j] for j in range(k)}
    while True:
        bad = {z for z in K for j in range(k) if j not in K for b in targets[j] if tw(j, b) == (z, c1[z])}
        if not bad: break
        K -= bad
    if not K: return None
    others = [j for j in range(k) if j not in K]
    imp = {i: set() for i in others}
    for i in others:
        for j in others:
            if i == j: continue
            if any(tw(i, b) == (j, c1[j]) for b in targets[i]) or any(tw(j, b) == (i, c2[i]) for b in targets[j]):
                imp[i].add(j)
    # any S is fine as long as it is closed; S = empty is closed: check R-moves vs S(empty): need only
    # K-blocking which was excluded.  So S = {} always works if no other constraint: verify by replay.
    return K, set()

def apply_k_two_block(run_moves, t1, t2, K, S):
    inter = run_moves[t1:t2]
    return run_moves[:t1] + [m for m in inter if m[0] in S] + [m for m in inter if m[0] not in S and m[0] not in K] + run_moves[t2:]

def reduce_all(run_moves, start, twin, log=None):
    while True:
        new = reduce_two_block(run_moves, start, twin, log)
        pos = positions(new, start); n = len(new); found = None
        for t1 in range(n):
            for t2 in range(t1 + 1, n + 1):
                r = k_two_block(new, start, twin, t1, t2, pos)
                if r is None: continue
                K, S = r
                cand = apply_k_two_block(new, t1, t2, K, S)
                if len(cand) < n and valid(cand, start, twin): found = cand; break
            if found: break
        if not found: return new
        if log is not None: log.append(('K', len(new) - len(found)))
        run_moves = found
