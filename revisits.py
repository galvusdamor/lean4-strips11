"""Token trajectories of a shortest plan (HANDOFF.md section 16): regress the plan into a TG run,
follow token identities (a move carries the token, a split creates a new one) and count literal
revisits per token.  Input: an eccs/ecc output file (uses its last 'far=' state as the goal).
Usage: python3 revisits.py <file>"""
import re, sys
from collections import deque


def parse(path):
    txt = open(path).read()
    far = re.findall(r"far=([01]+)", txt)[-1]
    lit = lambda s: (int(s.lstrip("~")), 0 if s.startswith("~") else 1)
    acts = [tuple(map(lit, a.split("->"))) for a in re.findall(r"actions:(.*)", txt)[-1].split()]
    return len(far), acts, int(far, 2)


def tg_run(n, acts, goal, start=0):
    par = {start: None}; q = deque([start])
    while q:
        u = q.popleft()
        if u == goal: break
        for (pv, pb), (ev, eb) in acts:
            if (u >> pv) & 1 == pb:
                w = u | (1 << ev) if eb else u & ~(1 << ev)
                if w not in par: par[w] = (u, ((pv, pb), (ev, eb))); q.append(w)
    plan = []; u = goal
    while par[u]: u, a = par[u]; plan.append(a)
    plan.reverse()
    R = {v: (goal >> v) & 1 for v in range(n)}; steps = []
    for (p, e) in reversed(plan):
        del R[e[0]]; kind = "split" if R.get(p[0]) == p[1] else "move"; R[p[0]] = p[1]
        steps.append((kind, p, e))
    steps.reverse()
    return R, steps          # R = initial configuration P0


def trajectories(P0, steps):
    at = {}; traj = []
    for v, b in P0.items():
        at[(v, b)] = len(traj); traj.append([(v, b)])
    for kind, p, e in steps:
        if kind == "move":
            t = at.pop(p)
        else:
            t = len(traj); traj.append([p])
        at[e] = t; traj[t].append(e)
    return traj


if __name__ == "__main__":
    n, acts, goal = parse(sys.argv[1])
    P0, steps = tg_run(n, acts, goal)
    tr = trajectories(P0, steps)
    rev = [len(t) - len(set(t)) for t in tr]
    print("n=%d plan=%d tokens=%d  moves per token %s  revisits per token %s" %
          (n, len(steps), len(tr), [len(t) - 1 for t in tr], rev))
