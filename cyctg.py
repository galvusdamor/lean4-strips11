"""Token game on instances whose literal graph is a disjoint union of simple directed cycles
(HANDOFF.md section 20).  Random cycle covers of the 2n literals; shortest plans by BFS from s_I to
every reachable state (full goals); regressed to TG runs.  Reports per run: arc uses (moves and
splits along each cycle arc) and checks "in every pure-move phase, every group of cycles linked by
shared variables has an arc no move uses".  Usage: python3 cyctg.py <seed> <instances> [nmax]"""
import random, sys
from collections import deque
from revisits import tg_run


def cycle_instance(n, rng, maxlen=None):
    lits = [(v, b) for v in range(n) for b in (0, 1)]; rng.shuffle(lits)
    acts = []; cycles = []; i = 0
    while i < len(lits):
        L = rng.randint(2, maxlen or len(lits))
        cyc = lits[i:i + L]; i += L
        if len(cyc) >= 2:
            cycles.append(cyc)
            acts += [(cyc[j], cyc[(j + 1) % len(cyc)]) for j in range(len(cyc))]
    return acts, cycles


def groups(cycles):
    par = list(range(len(cycles)))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    where = {}
    for ci, c in enumerate(cycles):
        for (v, b) in c:
            if v in where: par[f(ci)] = f(where[v])
            else: where[v] = ci
    out = {}
    for ci in range(len(cycles)): out.setdefault(f(ci), []).append(ci)
    return list(out.values())


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 7
    runs = viol = 0; maxuse = 0; longest = (0, None)
    for _ in range(int(sys.argv[2])):
        n = rng.randint(3, nmax)
        acts, cycles = cycle_instance(n, rng)
        sI = rng.randrange(1 << n)
        par = {sI: None}; q = deque([sI])
        while q:
            u = q.popleft()
            for (pv, pb), (ev, eb) in acts:
                if (u >> pv) & 1 == pb:
                    w = u | (1 << ev) if eb else u & ~(1 << ev)
                    if w not in par: par[w] = u; q.append(w)
        G = groups(cycles)
        for t in list(par)[-15:]:
            P0, steps = tg_run(n, acts, t, sI); runs += 1
            if len(steps) > longest[0]: longest = (len(steps), n)
            use = {}
            for kind, p, e in steps: use[(p, e)] = use.get((p, e), 0) + 1
            maxuse = max([maxuse] + list(use.values()))
            phases = [[]]
            for kind, p, e in steps:
                if kind == "split": phases.append([])
                else: phases[-1].append((p, e))
            for ph in phases:
                pu = {}
                for a in ph: pu[a] = pu.get(a, 0) + 1
                for g in G:
                    arcs = [(c[j], c[(j + 1) % len(c)]) for ci in g for c in [cycles[ci]] for j in range(len(c))]
                    if all(pu.get(a, 0) >= 1 for a in arcs):
                        viol += 1
                        if viol <= 2: print("phase in which a group uses every arc (moves):", [cycles[ci] for ci in g], "sI", sI, "target", t, "steps", steps)
    print("runs", runs, "phase-groups with every arc moved along", viol, "max uses of one arc", maxuse, "longest plan", longest)
