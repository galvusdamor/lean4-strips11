"""Validate mx.c: parse its printed instance, encode it as STRIPS-1-1, compare shortest plans.

Encoding: a paired state couple is one variable (state of the lower token = value 1, its
partner = value 0); an unpaired state u is a variable whose value-0 literal is isolated.  s_I
holds the starred literals and value 0 for unpaired, unstarred states.  Goal: one literal per
token.  Usage: python3 mxcheck.py <mx output files>
"""
import re, sys
from tg import strips_dist


def parse(text):
    head = text.splitlines()[0]
    L = int(re.search(r"run = (-?\d+)", head)[1])
    toks = []
    for line in text.splitlines()[1:]:
        m = re.match(r"\s*T(\d+): goal (\d+);(.*)", line)
        states = re.findall(r"\[(\d+)(\*?)(?: ~T(\d+)\.(\d+))? ->(\d*)\]", m[3])
        toks.append((int(m[2]), [(st == "*", None if p == "" else (int(p), int(q)), [int(c) for c in arcs])
                                 for _, st, p, q, arcs in states]))
    return L, toks


def encode(toks):
    var, sI, n = {}, {}, 0
    for t, (_, sts) in enumerate(toks):
        for s, (star, part, _) in enumerate(sts):
            if (t, s) in var:
                continue
            var[(t, s)] = (n, 1)
            sI[n] = 1 if star else 0
            if part:
                var[part] = (n, 0)
                if toks[part[0]][1][part[1]][0]:
                    sI[n] = 0
            n += 1
    acts = [(var[(t, s)], var[(t, s2)]) for t, (_, sts) in enumerate(toks)
            for s, (_, _, arcs) in enumerate(sts) for s2 in arcs]
    G = dict(var[(t, g)] for t, (g, _) in enumerate(toks))
    return n, acts, sum(b << v for v, b in sI.items()), G


if __name__ == "__main__":
    for f in sys.argv[1:]:
        L, toks = parse(open(f).read())
        n, acts, sI, G = encode(toks)
        d = strips_dist(n, acts, sI, G)
        print(f, "n=%d" % n, "mx:", L, "strips:", d, "OK" if d == (None if L < 0 else L) else "MISMATCH")
