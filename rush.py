# 1x1 Rush Hour as pure token game (TX) vs. as STRIPS-1-1 (TG with omission/phantoms/splits).
import random, sys
from collections import deque
def board(R, C, pblock):
    cells = [(r, c) for r in range(R) for c in range(C) if random.random() > pblock]
    idx = {x: i for i, x in enumerate(cells)}
    acts = []
    for (r, c), i in idx.items():
        for (dr, dc, o) in ((0, 1, 0), (1, 0, 1)):   # o=0 horizontal, 1 vertical
            j = idx.get((r + dr, c + dc))
            if j is not None:
                acts.append(((i, o), (j, o))); acts.append(((j, o), (i, o)))
    return len(cells), acts
def succ_tx(P, acts):
    for (pv, pb), (ev, eb) in acts:
        if P[pv] == pb and (P[ev] is None or ev == pv):   # ev == pv: self-flip
            L = list(P); L[pv] = None; L[ev] = eb; yield tuple(L)
def reach_tx(A, B, acts):
    seen = {A}; q = deque([A])
    while q:
        P = q.popleft()
        if P == B: return True
        for T in succ_tx(P, acts):
            if T not in seen: seen.add(T); q.append(T)
    return False
def reach_tg(n, sI, B, acts):
    seen = set(); q = deque()
    for mask in range(1 << n):
        P = tuple(sI[v] if mask >> v & 1 else None for v in range(n))
        seen.add(P); q.append(P)
    while q:
        P = q.popleft()
        if P == B: return True
        for (pv, pb), (ev, eb) in acts:
            if P[pv] != pb: continue
            if P[ev] is None or ev == pv:
                for keep in ((False,) if ev == pv else (False, True)):
                    L = list(P)
                    if not keep: L[pv] = None
                    L[ev] = eb
                    T = tuple(L)
                    if T not in seen: seen.add(T); q.append(T)
    return False
if __name__ == "__main__":
  random.seed(int(sys.argv[1]))
  stats = {}
  for it in range(400):
      n, acts = board(3, 3, 0.15)
      if n < 4: continue
      k = random.randint(2, n - 1)
      occ = random.sample(range(n), k)
      A = tuple(random.randrange(2) if v in occ else None for v in range(n))
      # target: random configuration with same number of cars per orientation-free count
      occ2 = random.sample(range(n), k)
      B = tuple(random.randrange(2) if v in occ2 else None for v in range(n))
      sI = tuple(A[v] if A[v] is not None else random.randrange(2) for v in range(n))
      tx = reach_tx(A, B, acts); tg = reach_tg(n, sI, B, acts)
      stats[(tx, tg)] = stats.get((tx, tg), 0) + 1
  print("(TX reachable, STRIPS solvable): count ->", stats)
