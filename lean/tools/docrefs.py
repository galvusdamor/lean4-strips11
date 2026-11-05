#!/usr/bin/env python3
"""Report identifier references in docstrings that match no declaration.

Reads every `.lean` file under the root, collects the names it declares and every
backticked token inside a docstring (aggregate doc comments included), and prints
the tokens that are not a suffix of any declared name -- i.e. stale references to
theorems that were renamed or never existed.  Heuristic: it checks names, not
scoping, so a hit is a question to look at, not a proof of a defect.
"""
import re
import sys
from pathlib import Path

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+|partial\s+|unsafe\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+"
    r"([^\s:{(]+[^\s:{(\[]*)")
TICK = re.compile(r"`([A-Za-z_][A-Za-z0-9_.']*)`")
TOKENLIKE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")


def declared(root: Path):
    names = set()
    for p in root.glob("*.lean"):
        for l in p.read_text().splitlines():
            m = DECL.match(l)
            if m:
                for part in m.group(2).split("."):
                    names.add(part)
    return names


def main():
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "Strips11"
    names = declared(root)
    missing = {}
    for p in sorted(root.glob("*.lean")):
        for i, l in enumerate(p.read_text().splitlines(), 1):
            for tok in TICK.findall(l):
                if not TOKENLIKE.match(tok):
                    continue
                last = tok.split(".")[-1]
                if last in names or tok in names:
                    continue
                # ignore the metavariables and short names a mathematical
                # docstring uses in backticks (`n`, `l`, `s`, ...)
                if not (len(last) >= 5 or ("_" in last)) or len(last) < 4:
                    continue
                missing.setdefault(tok, []).append(f"{p.name}:{i}")
    for tok, sites in sorted(missing.items(), key=lambda kv: -len(kv[1])):
        print(f"{tok:42s} {len(sites):3d}  {sites[0]}")
    print(f"-- {len(missing)} unresolved docstring identifiers", file=sys.stderr)


if __name__ == "__main__":
    main()
