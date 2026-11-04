"""Theorem D (HANDOFF.md section 14): goal reduction to one literal per source SCC.

Let H be the literal graph restricted to the goal literals G and R a set with one literal from
each source strongly connected component of H.  Then, with R used as a partial goal,
    G solvable iff R solvable,   and   L(s_I, R) <= L(s_I, G) <= L(s_I, R) + |G \\ R|.
Proof: in a TG run to G keep only the tokens that are ancestors of the tokens ending in R (all
other tokens only block, and splits stay inside a component); conversely, after reaching R,
all of G \\ R is regrown by splits along arcs of H, whose variables are free because G is
consistent.  (The upper bound is not tight: goal literals true in s_I may start as tokens.)
Usage: python3 reduce.py <seed>
"""
import random, sys
from tg import strips_dist, rand_inst


def source_reps(G, acts):
    """One literal per source SCC of the literal graph restricted to the goal literals."""
    Gs = set(G.items())
    adj = {l: [e for p, e in acts if p == l and e in Gs] for l in Gs}
    def reach(l):
        seen = {l}; st = [l]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y); st.append(y)
        return seen
    R = {l: reach(l) for l in Gs}
    reps, covered = [], set()
    for l in sorted(Gs):          # l is in a source SCC iff everything reaching l is reached by l
        if l in covered:
            continue
        if all(l not in R[x] or x in R[l] for x in Gs):
            reps.append(l)
            covered |= {x for x in R[l] if l in R[x]}
    return dict(reps)


if __name__ == "__main__":
    random.seed(int(sys.argv[1]))
    bad = tested = reduced = 0
    for _ in range(3000):
        n = random.randint(2, 7)
        acts, sI, G = rand_inst(n, random.randint(n, 4 * n), random.random() < 0.5)
        R = source_reps(G, acts)
        a, b = strips_dist(n, acts, sI, G), strips_dist(n, acts, sI, R)
        tested += 1; reduced += len(R) < len(G)
        if (a is None) != (b is None) or (a is not None and not b <= a <= b + len(G) - len(R)):
            bad += 1
            if bad <= 3:
                print("MISMATCH", n, acts, sI, G, R, a, b)
    print("tested", tested, "goal actually reduced", reduced, "mismatches", bad)
