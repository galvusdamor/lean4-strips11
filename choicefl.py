"""Choice-change lemma test (HANDOFF.md section 22, obstruction I): in a shortest MX run, between
two consecutive new moves of the same (token, state) pair (its first departure, then its choice
changes), does some other pair make its first departure?  If always, choice changes are at most
M per pair and MX runs are polynomial by Theorem F.  Usage: python3 choicefl.py <mx/mxadv output files>"""
import re, sys
from mxcheck import parse
from mxhand import solve
from mxfl import to_solve_args


def check(run):
    k = len(run[0]); last = {}; firstdep = {}; newmoves = {}
    for i in range(1, len(run)):
        for t in range(k):
            p, q = run[i - 1][t], run[i][t]
            if p == q: continue
            if (t, p) not in last: firstdep[(t, p)] = i; newmoves.setdefault((t, p), []).append(i)
            elif last[(t, p)] != q: newmoves.setdefault((t, p), []).append(i)
            last[(t, p)] = q
    fd_times = sorted((i, key) for key, i in firstdep.items())
    bad = 0; c2 = sum(len(v) - 1 for v in newmoves.values())
    for key, ts in newmoves.items():
        for a, b in zip(ts, ts[1:]):
            if not any(a < i < b and k2 != key for i, k2 in fd_times): bad += 1
    return bad, c2


if __name__ == "__main__":
    tot = 0
    for f in sys.argv[1:]:
        for b in re.split(r"\n(?=k=)", open(f).read().strip()):
            b = b.replace("longest shortest run", "run")
            b = re.sub(r"^k=\d+ m=\d+ mode=.*?best: run=(\d+).*", r"k=0 run = \1", b, count=1, flags=re.M)
            try: L, toks = parse(b)
            except Exception: continue
            if L <= 0 or len(toks) > 7: continue
            d, run = solve(*to_solve_args(toks), want_run=True)
            if d is None: continue
            bad, c2 = check(run); tot += bad
            print(f.split("/")[-1], "k=%d run=%d choice changes=%d violations=%d" % (len(toks), d, c2, bad))
    print("total violations", tot)
