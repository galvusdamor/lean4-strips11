#!/usr/bin/env python3
"""Inventory of the theorems of the Strips11 development, from the source.

Returns, for every `theorem`/`lemma` declared in Strips11/*.lean, its fully
qualified name (namespace blocks are tracked), the file it is declared in, and
its statement as written (the text between the name and the proof).
"""
import re
import sys
from pathlib import Path

NS = re.compile(r"^namespace\s+(\S+)\s*$")
SEC = re.compile(r"^(?:noncomputable\s+|private\s+|protected\s+)?section\b(?:\s+(\S+))?\s*$")
END = re.compile(r"^end\b(?:\s+(\S+))?\s*$")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?"
                  r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+|local\s+)*"
                  r"(theorem|lemma)\s+([^\s:{(\[]+)")
STOP = re.compile(r"\s(:=|by\b)")


def inventory(root: Path):
    out = []
    for p in sorted(root.glob("*.lean")):
        lines = p.read_text().splitlines()
        stack = []  # list of (kind, name)
        i = 0
        while i < len(lines):
            line = lines[i]
            m = NS.match(line)
            if m:
                stack.append(("ns", m.group(1)))
                i += 1
                continue
            m = SEC.match(line)
            if m:
                stack.append(("sec", m.group(1) or ""))
                i += 1
                continue
            m = END.match(line)
            if m:
                stack.pop()
                i += 1
                continue
            m = DECL.match(line)
            if m and not line.startswith("private"):
                ns = ".".join(n for k, n in stack if k == "ns" and n)
                short = m.group(2)
                full = (ns + "." + short) if ns else short
                # statement: from the end of the name to `:=` / `by` at depth 0
                stmt = []
                rest = line[m.end():]
                j = i
                cur = rest
                while True:
                    hit = STOP.search(cur)
                    if hit:
                        stmt.append(cur[: hit.start()])
                        break
                    stmt.append(cur)
                    j += 1
                    if j >= len(lines):
                        break
                    cur = lines[j]
                out.append({
                    "name": full,
                    "file": p.name,
                    "line": i + 1,
                    "stmt": " ".join(" ".join(stmt).split()),
                })
                i += 1
                continue
            i += 1
    return out


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "Strips11"
    inv = inventory(root)
    print(f"{len(inv)} theorems", file=sys.stderr)
    for t in inv:
        print(f"{t['name']}\t{t['file']}\t{t['line']}\t{t['stmt'][:90]}")
