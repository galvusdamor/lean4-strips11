"""Multi-token two-block shortcut.  Interval = moves t1..t2-1.  Each z in K is either
  parked: state at t1 == state at t2 (all its interval moves deleted, it sits on that state), or
  arrival: its first interval move g->h is kept, h == state at t2, its other interval moves deleted.
Other tokens: S-block first (K at t1 states), then the K-arrivals (original order), then the R-block
(K at t2 states).  Validity is checked by replay."""
from twoblock import positions, valid

def mtb(run, start, twin, K, t1, t2, pos):
    k = len(start); c1, c2 = pos[t1], pos[t2]
    inter = list(range(t1, t2))
    tw = lambda t, s: twin.get((t, s))
    kind = {}; arr = {}
    for z in K:
        zm = [i for i in inter if run[i][0] == z]
        if not zm: return None
        if c1[z] == c2[z]: kind[z] = 'park'
        elif run[zm[0]][2] == c2[z]: kind[z] = 'arr'; arr[z] = zm[0]
        else: return None
    others = [j for j in range(k) if j not in K]
    targets = {j: [run[i][2] for i in inter if run[i][0] == j] for j in others}
    fin, fout = set(), set()
    for j in others:
        for b in targets[j]:
            o = tw(j, b)
            if o is None or o[0] not in K: continue
            z = o[0]
            if kind[z] == 'park' and o[1] == c1[z]: return None
            if kind[z] == 'arr':
                if o[1] == c1[z]: fout.add(j)      # z still on g during the S-block
                if o[1] == c2[z]: fin.add(j)       # z on h during the R-block
    for z in arr:
        h = c2[z]; o = tw(z, h)
        if o is None or o[0] in K: continue
        j = o[0]
        if c2[j] == o[1]: fout.add(j)
        if c1[j] == o[1]: fin.add(j)
    imp = {i: set() for i in others}
    for i in others:
        for j in others:
            if i != j and (any(tw(i, b) == (j, c1[j]) for b in targets[i]) or any(tw(j, b) == (i, c2[i]) for b in targets[j])):
                imp[i].add(j)
    S = set(fin); st = list(S)
    while st:
        x = st.pop()
        for y in imp[x]:
            if y not in S: S.add(y); st.append(y)
    if S & fout: return None
    new = run[:t1] + [run[i] for i in inter if run[i][0] in S] + [run[arr[z]] for z in sorted(arr, key=lambda z: arr[z])] \
          + [run[i] for i in inter if run[i][0] not in S and run[i][0] not in K] + run[t2:]
    if len(new) >= len(run) or not valid(new, start, twin): return None
    return new

def find_mtb(run, start, twin, K, maxspan=None):
    pos = positions(run, start); n = len(run)
    for t1 in range(n):
        for t2 in range(t1 + 1, n + 1 if maxspan is None else min(n, t1 + maxspan) + 1):
            new = mtb(run, start, twin, K, t1, t2, pos)
            if new is not None: return t1, t2, new
    return None
