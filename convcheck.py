"""Convoy lemma check (HANDOFF.md section 25): in a shortest TG run, consecutive entries into a
variable (moves or splits into one of its literals; the initial occupant counts as an entry) always
use opposite literals.  Random STRIPS-1-1 instances, random targets, shortest plans sampled with
random tie-breaking.  Also reports literal-level and token-level choice changes.
Usage: python3 convcheck.py <n> <instances> <seed>"""
import random, sys
from collections import deque


def rand_acts(n, rng, m):
    acts = []
    for _ in range(m):
        pv = rng.randrange(n); pb = rng.randrange(2)
        if rng.random() < 0.1: acts.append(((pv, pb), (pv, 1 - pb))); continue
        ev = rng.randrange(n - 1); ev += ev >= pv; acts.append(((pv, pb), (ev, rng.randrange(2))))
    return acts


def sample_plan(n, acts, start, goal, rng):
    dist = {start: 0}; q = deque([start]); pred = {}
    while q:
        u = q.popleft()
        for a in acts:
            (pv, pb), (ev, eb) = a
            if (u >> pv) & 1 != pb: continue
            w = u | (1 << ev) if eb else u & ~(1 << ev)
            if w not in dist: dist[w] = dist[u] + 1; q.append(w)
            if dist[w] == dist[u] + 1: pred.setdefault(w, []).append((u, a))
    if goal not in dist: return None
    plan = []; u = goal
    while u != start: u, a = rng.choice(pred[u]); plan.append(a)
    plan.reverse(); return plan


def tg(n, plan, goal):
    R = {v: (goal >> v) & 1 for v in range(n)}; steps = []
    for (p, e) in reversed(plan):
        del R[e[0]]; kind = "split" if R.get(p[0]) == p[1] else "move"; R[p[0]] = p[1]
        steps.append((kind, p, e))
    steps.reverse(); return R, steps


def analyse(P0, steps):
    lastent = {v: (v, b) for v, b in P0.items()}; conv = 0
    at = {l: i for i, l in enumerate(P0.items())}; nt = len(at)
    tok_last = {}; lit_last = {}; c2tok = c2lit = 0
    for kind, p, e in steps:
        if lastent.get(e[0]) == e: conv += 1
        lastent[e[0]] = e
        if kind == "split": T = nt; nt += 1
        else:
            T = at.pop(p)
            if (T, p) in tok_last and tok_last[(T, p)] != e: c2tok += 1
            tok_last[(T, p)] = e
            if p in lit_last and lit_last[p] != e: c2lit += 1
            lit_last[p] = e
        at[e] = T
    return conv, c2tok, c2lit


if __name__ == "__main__":
  n, I, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed)
  tot = viol = 0; mx = (0, 0)
  for _ in range(I):
      acts = rand_acts(n, rng, rng.randrange(n, 3 * n))
      for _ in range(5):
          goal = rng.randrange(1 << n); plan = sample_plan(n, acts, 0, goal, rng)
          if not plan: continue
          P0, steps = tg(n, plan, goal); conv, c2t, c2l = analyse(P0, steps); tot += 1
          if conv:
              viol += 1
              if viol <= 2: print("CONVOY", acts, goal, plan)
          mx = (max(mx[0], c2t), max(mx[1], c2l))
  print("n=%d plans=%d with convoys=%d  max token-level choice changes=%d  max literal-level=%d" % (n, tot, viol, mx[0], mx[1]))
