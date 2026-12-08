#!/usr/bin/env python3
"""Build order for the Strips11 development, computed from the `import` lines.

Usage: order.py <dir-with-.lean-files>   -> prints module stems, dependencies first.
Local modules are the .lean files in the directory; anything else (Mathlib, ...)
is external and ignored.  An import of a missing local module (an unqualified
import such as `import RelocPot`) and an import cycle are hard errors.
"""
import re
import sys
from pathlib import Path

IMPORT = re.compile(r"^\s*import\s+(\S+)\s*$")


def main() -> int:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "Strips11")
    files = sorted(root.glob("*.lean"))
    stem = {p.stem for p in files}
    deps = {}
    bad = []
    for p in files:
        ds = []
        for line in p.read_text().splitlines():
            m = IMPORT.match(line)
            if not m:
                continue
            mod = m.group(1)
            if mod.startswith("Strips11."):
                mod = mod[len("Strips11."):]
                if mod not in stem:
                    bad.append((p.name, m.group(1)))
            if mod in stem and mod != p.stem:
                ds.append(mod)
        deps[p.stem] = ds
    if bad:
        for f, m in bad:
            print(f"{f}: import of missing local module {m}", file=sys.stderr)
        return 1
    order = []
    state = {}

    def visit(n, stack):
        s = state.get(n, 0)
        if s == 2:
            return
        if s == 1:
            raise SystemExit("import cycle: " + " -> ".join(stack + [n]))
        state[n] = 1
        for d in sorted(deps[n]):
            visit(d, stack + [n])
        state[n] = 2
        order.append(n)

    for p in files:
        visit(p.stem, [])
    print("\n".join(order))
    return 0


if __name__ == "__main__":
    sys.exit(main())
