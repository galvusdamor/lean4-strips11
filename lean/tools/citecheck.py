#!/usr/bin/env python3
"""Check that theorem names cited in HANDOFF.md actually exist in the Lean tree.

The record's most repeated failure mode is a **cited but not integrated** name: a
declaration quoted in an addendum that exists only in a member directory
(addendum 268(1) `flipT_minLen_exact`, 270(C10) `chain_L_le_one`), or a name that
never existed outside a docstring (`M2Delta.wcnt_le_source`, found by this tool on
its first run).  `#print axioms` cannot catch any of them, because the name is
never mentioned to Lean.  This tool does, without invoking Lean: it builds the
inventory of declared theorems from the sources (`tools/theorems.py`) and matches
each cited name.

Matching rule.  A cited token `X.y` is

  * **qualified** if some declared name ends with `.X.y` (the qualifier is right);
  * **WEAK**      if some declared name ends in `.y` but not `.X.y` — the
                  declaration exists, the qualifier in the record is wrong, or the
                  token is a module name rather than a namespace;
  * **MISSING**   if no declared name ends in `.y`.

Only MISSING is an error, and it is the failure mode that matters.  WEAK is
reported because the standing rule is to cite by *qualified* name.

Usage (from anywhere in the repository):

    python3 lean/tools/citecheck.py                 # addenda from 200 on
    python3 lean/tools/citecheck.py --from 269      # only the recent ones
    python3 lean/tools/citecheck.py --all

Exit status 0 if nothing is MISSING, 1 otherwise.

Caveats, and the second one matters for the historical addenda:

  * a name resolving is not a statement being true, and this tool says nothing about
    hypotheses.  Cite by qualified name AND hypothesis count (`#check @name`);
  * the tool cannot tell "cited as a tree theorem" from "cited as a member's
    result".  Addenda 60-90 routinely describe *judged member files* with Lean names
    that were never integrated (`Free.free_six_versus_honest_thirtynine`,
    `Witness.polyPlans_iff_exists_liveRepair`, ...).  For those, MISSING is expected
    and correct; read the surrounding sentence before treating it as an error.
"""
import argparse
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from theorems import inventory, NS, SEC, END  # noqa: E402

# definitions are cited as often as theorems (`Path6.T`, `M4Chip.ChipCycle`), and
# `tools/theorems.py` deliberately inventories only theorem/lemma, so scan them here.
DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)?"
                 r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+|local\s+|"
                 r"partial\s+|unsafe\s+)*"
                 r"(?:def|abbrev|structure|inductive|class)\s+([^\s:{(\[]+)")


def defined_names(root):
    out = set()
    for p in sorted(root.glob('*.lean')):
        stack = []
        for line in p.read_text().splitlines():
            m = NS.match(line)
            if m:
                stack.append(('ns', m.group(1)))
                pre = '.'.join(n for k, n in stack if k == 'ns' and n)
                out.add(pre)  # namespaces are cited too (`M4VCP.V8`)
                continue
            m = SEC.match(line)
            if m:
                stack.append(('sec', m.group(1) or ''))
                continue
            m = END.match(line)
            if m:
                if stack:
                    stack.pop()
                continue
            m = DEF.match(line)
            if m and not line.startswith('private'):
                ns = '.'.join(n for k, n in stack if k == 'ns' and n)
                out.add((ns + '.' + m.group(1)) if ns else m.group(1))
    return out

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HANDOFF = os.path.join(REPO, 'HANDOFF.md')
SRC = os.path.join(REPO, 'lean', 'Strips11')

ADDENDUM_RE = re.compile(r'^### §48 addendum (\d+)', re.M)
# Foo.bar, Foo.bar.baz, optionally in backticks
CITE_RE = re.compile(r'`?([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+)`?')
SKIP_SUFFIX = ('.lean', '.py', '.md', '.tsv', '.c', '.txt')
SKIP_TOKENS = {'e.g', 'i.e', 'cf', 'resp', 'etc', 'vs'}
# fields of `Task`/`Action`/`Lit`: `Path6.T.Solves` is a projection, not a declaration
TASK_FIELDS = {'Solves', 'Solvable', 'Valid', 'init', 'goal', 'acts', 'var', 'val', 'pre', 'eff'}
# library prefixes: they match Foo.bar but are not the project's declarations
NON_PROJECT = {
    'Classical', 'Nat', 'List', 'Finset', 'Bool', 'Fin', 'Int', 'Set', 'Function',
    'Fintype', 'Decidable', 'Prop', 'Type', 'Option', 'Prod', 'Sum', 'Strips11',
    'Quot', 'Set', 'Filter', 'Order', 'Cardinal', 'Equiv', 'Sigma', 'ULift',
    'Iff', 'Eq', 'And', 'Or', 'Not', 'Exists', 'Subtype', 'PLift', 'HAdd', 'HSub',
}


def addendum_blocks(text):
    starts = [m.start() for m in ADDENDUM_RE.finditer(text)]
    out = []
    for i, s in enumerate(starts):
        e = starts[i + 1] if i + 1 < len(starts) else len(text)
        n = int(re.search(r'addendum (\d+)', text[s:s + 80]).group(1))
        out.append((n, text[s:e]))
    return out


def cited_names(body):
    names = set()
    for m in CITE_RE.finditer(body):
        tok = m.group(1)
        if tok.endswith(SKIP_SUFFIX) or tok.lower() in SKIP_TOKENS:
            continue
        parts = tok.split('.')
        # a library name (`Function.Injective.iterate`, `Classical.choice`) is not ours
        if parts[0] in NON_PROJECT:
            continue
        # `T.Valid`, `L.length`, `G.Nonempty`, `eff.var`: a variable and a projection.
        # Project namespaces all start with an upper-case letter.
        if len(parts) < 2 or len(parts[0]) == 1 or not parts[0][0].isupper():
            continue
        # placeholders used as examples (`DelFirst.x`, `Foo.bar`) and Task projections
        # (`Path6.T.Solves`) are not citations of declarations
        if len(parts[-1]) == 1 or parts[-1].lower() in {'foo', 'bar', 'baz', 'qux'}:
            continue
        if len(parts) >= 3 and parts[-1] in TASK_FIELDS:
            continue
        names.add('.'.join(parts))
    return sorted(names)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--from', dest='lo', type=int, default=200,
                    help='first addendum to scan (default 200)')
    ap.add_argument('--to', dest='hi', type=int, default=10 ** 9)
    ap.add_argument('--all', action='store_true', help='scan every addendum')
    ap.add_argument('--file', dest='path', default=None,
                    help='scan this markdown file instead of the addenda of HANDOFF.md '
                         '(RESULTS.md, PLAN.md); the whole file is one block')
    args = ap.parse_args()

    declared = sorted({d['name'] for d in inventory(Path(SRC))} | defined_names(Path(SRC)))
    if not declared:
        print(f'no theorems found under {SRC}', file=sys.stderr)
        return 1
    last = {}
    for d in declared:
        last.setdefault(d.rsplit('.', 1)[-1], []).append(d)

    text = open(HANDOFF, encoding='utf-8').read()
    blocks = addendum_blocks(text)
    if not blocks:
        print('no addenda found in HANDOFF.md', file=sys.stderr)
        return 1
    lo = 0 if args.all else args.lo
    if args.path:
        # RESULTS.md and PLAN.md are prose, not addenda: one block, no numbering.
        src = args.path if os.path.isabs(args.path) else os.path.join(REPO, args.path)
        body = open(src, encoding='utf-8').read()
        label = os.path.relpath(src, REPO)
    else:
        body = '\n'.join(b for n, b in blocks if lo <= n <= args.hi)
        label = None
    names = cited_names(body)
    if not names:
        print('no cited names found', file=sys.stderr)
        return 1

    def variants(tok):
        """also try `P_n` as `P` (math notation for a family indexed by n)"""
        yield tok
        head, _, tail = tok.rpartition('.')
        m = re.match(r'^(.*)_[A-Za-z0-9]$', tail)
        if m and head:
            yield head + '.' + m.group(1)

    ok, weak, missing = [], [], []
    for tok in names:
        hit_ok = hit_weak = None
        for var in variants(tok):
            tail = var.rsplit('.', 1)[-1]
            cands = last.get(tail, [])
            if any(c.endswith('.' + var) for c in cands):
                hit_ok = var
                break
            if cands and hit_weak is None:
                hit_weak = (var, cands)
        if hit_ok:
            ok.append(tok)
        elif hit_weak:
            weak.append((tok, hit_weak[1]))
        else:
            missing.append(tok)

    hi = '' if args.hi >= 10 ** 9 else f'-{args.hi}'
    where = label if label else f'addenda {lo}{hi}'
    print(f'scanned {where}: {len(names)} distinct cited names against '
          f'{len(declared)} declared theorems')
    print(f'  qualified correctly: {len(ok)}')
    if weak:
        print(f'  WEAK ({len(weak)}) - declaration exists, qualifier in the record does not match:')
        for tok, cands in weak[:12]:
            print(f'    {tok}  ->  {cands[0]}' + (' (+more)' if len(cands) > 1 else ''))
        if len(weak) > 12:
            print(f'    ... and {len(weak) - 12} more')
    if missing:
        print(f'  MISSING ({len(missing)}): ' + ', '.join(missing))
        print('  These are cited in the record but are NOT declared in lean/Strips11/.')
        print('  Either integrate them or label them member-verified.')
        return 1
    print('  no cited name is missing from the tree')
    return 0


if __name__ == '__main__':
    sys.exit(main())
