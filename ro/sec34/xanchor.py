"""Test the extended anchor deletion (window deletion + prepone for just-arrived tokens) literally.

Given a valid MX run (list of moves), a set K of tokens and a cut C (downset of the trace):
  * every K-token z has C-state h_z; its window = its moves after C up to its first return to h_z;
  * type (a): z's partner stays at twin(h_z) inside z's window must all be deleted (covered);
  * type (b): z's last move a_z in C is maximal in C; kept partner stays are preponed before a_z.
Build G' (trace minus deleted moves, merged stays) + prepone edges, check acyclicity, linearise, and
replay the new run under MX rules from the same start; report whether it is valid and shorter."""
import itertools

def trace_edges(moves, start, twin, lockof):
    """predecessor lists: token order + lock order (departure of a stay -> arrival of the next stay)."""
    n = len(moves); pred = [set() for _ in range(n)]
    last = {}; lastdep = {}
    for i, (t, a, b) in enumerate(moves):
        if t in last: pred[i].add(last[t])
        lb = lockof.get((t, b))
        if lb is not None and lb in lastdep: pred[i].add(lastdep[lb])
        la = lockof.get((t, a))
        if la is not None: lastdep[la] = i
        last[t] = i
    return pred

def downclose(S, pred):
    st = list(S); C = set(S)
    while st:
        x = st.pop()
        for p in pred[x]:
            if p not in C: C.add(p); st.append(p)
    return C

def attempt(moves, start, twin, lockof, K, C, verbose=False):
    n = len(moves); k = len(start)
    pred = trace_edges(moves, start, twin, lockof)
    succ = [set() for _ in range(n)]
    for i in range(n):
        for p in pred[i]: succ[p].add(i)
    # C-state of each token
    pos = list(start); lastC = {}
    for i in sorted(C):
        t, a, b = moves[i]; pos[t] = b; lastC[t] = i
    # windows
    deleted = set(); window_end = {}
    for z in K:
        h = pos[z]; ev = [i for i in range(n) if i not in C and moves[i][0] == z]
        ret = next((i for i in ev if moves[i][2] == h), None)
        if ret is None: return 'no-return', z
        window_end[z] = ret
        deleted |= {i for i in ev if i <= ret}
    # types and prepone edges
    extra = []  # (from, to)
    for z in K:
        h = pos[z]; o = twin.get((z, h))
        if o is None: continue
        w, hs = o
        # partner stays at hs: arrivals i with moves[i]=(w, *, hs) ; departure = next move of w
        wev = [i for i in range(n) if moves[i][0] == w]
        arrz = lastC.get(z)
        # z's merged period: from its C-stay to its return; partner arrivals strictly inside
        lo = arrz if arrz is not None else -1
        inside = [i for i in wev if moves[i][2] == hs and i > lo and i < window_end[z]]
        kept = [i for i in inside if i not in deleted]
        if not kept: continue
        # type (b) requirement
        if arrz is None or any(s in C for s in succ[arrz]):
            return 'needs-cover', z
        for ai in kept:
            dep = next((j for j in wev if j > ai), None)
            if dep is None: return 'partner-never-leaves', z
            if dep in deleted: continue
            extra.append((dep, arrz))
    # build G' adjacency over kept events: recompute trace of the kept moves in original order,
    # then add prepone edges; check acyclicity via topological sort
    keep = [i for i in range(n) if i not in deleted]
    kept_moves = [moves[i] for i in keep]
    # recompute lock-order edges for the kept sequence but with preponed stays handled by the extra
    # edges: simplest faithful check = topological sort with priorities, then replay
    idx = {i: j for j, i in enumerate(keep)}
    # predecessor relation of G': token order among kept + lock order among kept stays (in original order)
    p2 = trace_edges(kept_moves, start, twin, lockof)
    # remove lock edges that the prepone must reverse: for preponed partner stay (arr ai .. dep), the
    # original order had z's C-stay before it; in kept_moves, z's merged stay departure is d_z (after)
    adj = [set(x) for x in p2]
    for (dep, arrz) in extra:
        if dep in idx and arrz in idx: adj[idx[arrz]].add(idx[dep])
    # drop edges that contradict the preponement: an edge from z's departure (merged stay) into the
    # partner's arrival ai is removed (lock order is now partner first)
    # (in kept_moves z has no departure between arrz and the window end, so no such edge exists.)
    indeg = [len(a) for a in adj]; out = [[] for _ in keep]
    for j, a in enumerate(adj):
        for p in a: out[p].append(j)
    ready = [j for j in range(len(keep)) if indeg[j] == 0]; order = []
    import heapq
    heapq.heapify(ready)
    while ready:
        j = heapq.heappop(ready); order.append(j)
        for q in out[j]:
            indeg[q] -= 1
            if indeg[q] == 0: heapq.heappush(ready, q)
    if len(order) != len(keep): return 'cycle', None
    # replay under MX rules
    cur = list(start)
    for j in order:
        t, a, b = kept_moves[j]
        if cur[t] != a: return 'replay-pos', (t, a, cur[t])
        o = twin.get((t, b))
        if o and cur[o[0]] == o[1]: return 'replay-blocked', (t, b)
        cur[t] = b
    return 'ok', len(moves) - len(keep)
