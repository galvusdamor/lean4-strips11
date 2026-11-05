#!/usr/bin/env python3
"""Generate lean/Audit.lean: the audit of the whole development.

Part 1  `#print axioms` for every theorem declared in lean/Strips11/*.lean
Part 2  `#check @` (kernel signature) for every headline theorem, i.e. every
        theorem whose docstring opens with a bold sentence, plus the definitions
        and equivalences that state the question (KEY below)
Part 3  `#check @` for the vocabulary of the question
Part 4  `#deps`: the direct development-dependencies of every theorem, from the
        kernel (statement + proof), which is the corollary graph of STATUS.md

    python3 tools/gen_audit.py            # write lean/Audit.lean
    python3 tools/gen_audit.py --check    # fail if lean/Audit.lean is out of date
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from theorems import inventory  # noqa: E402

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent            # tools/ sits next to Strips11/ and Audit.lean

# The definitions and equivalences that state the question (P1, P2, P3) and the
# sufficient conditions that are known.
KEY = [
    "Strips11.Witness.PolyPlans",
    "Strips11.Witness.polyPlans_iff_polyRuns",
    "Strips11.Witness.PolyReloc",
    "Strips11.Witness.polyPlans_iff_polyReloc",
    "Strips11.Witness.ReachBound",
    "Strips11.Witness.polyPlans_iff_reachBound",
    "Strips11.Witness.polyPlans_iff_zeroTotalBound",
    "Strips11.LastStep.polyPlans_iff_totalGoal",
    "Strips11.Witness.polyPlans_iff_totalGoalBound",
    "Strips11.Witness.polyPlans_iff_partialGoalBound",
    "Strips11.Reverse.polyPlans_iff_peelRelocPoly",
    "Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly",
    "Strips11.Witness.InNP",
    "Strips11.Witness.inNP_of_polyPlans",
    "Strips11.Increment.GRne",
    "Strips11.Increment.inNP_of_GRne",
    "Strips11.Witness.HoleBound",
    "Strips11.Witness.inNP_of_holeBound",
    "Strips11.Witness.RepairBound",
    "Strips11.Witness.inNP_of_repairBound",
    "Strips11.Witness.inNP_of_polyReloc",
    "Strips11.Bounds.inNP_of_goal_card_le",
]

UNION_HEADER = """/-
The union check: every module of the development imported into one file.

A file that elaborates on its own can still clash with a sibling (two modules
declaring the same name), so "each file builds" is not the same as "the tree
builds".  This module is the whole tree; `Audit.lean` imports it, and `check.sh`
builds it, so a duplicate declaration between two modules fails the build.

**Generated** by `tools/gen_audit.py`; do not edit by hand.  It carries no
mathematics of its own.
-/
"""


def write_union(root: Path) -> Path:
    """Regenerate Strips11/Union.lean so that it always imports every module."""
    mods = sorted(p.stem for p in root.glob("*.lean") if p.stem != "Union")
    text = UNION_HEADER + "\n".join(f"import Strips11.{m}" for m in mods) + "\n"
    target = root / "Union.lean"
    if not target.exists() or target.read_text() != text:
        target.write_text(text)
    return target


DEPS = r'''
/-! ### Part 4: direct dependencies (`#deps`) -/

open Lean Elab Command

/-- `#deps` prints one line per theorem of `Strips11`:
`DEP <name> <tab> <direct development dependency>,...`, where the dependencies are the
constants of `Strips11` that the theorem's statement or its proof term mentions.  This
is the corollary graph that `STATUS.md` renders. -/
elab "#deps" : command => do
  let env ← getEnv
  let mine : Name → Bool := fun n => n.toString.startsWith "Strips11."
  let acc := env.constants.fold (fun (acc : Array (Name × Array Name)) n ci =>
      if !mine n then acc
      else
        match ci with
        | .thmInfo _ =>
          let ds := ci.getUsedConstantsAsSet.toArray.filter mine
          acc.push (n, ds.qsort Name.lt)
        | _ => acc) #[]
  let acc := acc.qsort (fun x y => Name.lt x.1 y.1)
  for (n, ds) in acc do
    logInfo m!"DEP\t{n}\t{String.intercalate "," (ds.toList.map toString)}"

#deps
'''


def headline(root: Path):
    """(file, short name) of every theorem whose docstring opens with a bold sentence."""
    import re
    DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?"
                      r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+)*"
                      r"(theorem|lemma)\s+([^\s:{(]+[^\s:{(\[]*)")
    heads = set()
    for p in sorted(root.glob("*.lean")):
        lines = p.read_text().splitlines()
        for i, l in enumerate(lines):
            m = DECL.match(l)
            if not m:
                continue
            j = i - 1
            while j >= 0 and lines[j].strip() == "":
                j -= 1
            if j < 0 or not lines[j].strip().endswith("-/"):
                continue
            k = j
            while k >= 0 and "/--" not in lines[k]:
                k -= 1
            if k < 0:
                continue
            doc = "\n".join(lines[k:j + 1])
            body = doc[doc.index("/--") + 3:].lstrip()
            if body.startswith("**"):
                heads.add((p.name, m.group(2)))
    return heads


def generate() -> str:
    root = LEAN / "Strips11"
    write_union(root)
    inv = inventory(root)
    heads = headline(root)
    out = ["/-",
           "The audit of the whole development.  **Generated** by `tools/gen_audit.py`;",
           "do not edit by hand, and do not add a theorem to the tree without re-running it",
           "(`check.sh` fails if this file is out of date).",
           "",
           "Part 1 prints, for every theorem of `Strips11`, the axioms it depends on.",
           "Part 2 prints the kernel signature (`#check @`) of every headline theorem,",
           "i.e. of every theorem whose docstring opens with a bold sentence, and of the",
           "definitions and equivalences that state the question.",
           "Part 3 records the vocabulary of the question.",
           "Part 4 prints the direct development-dependencies of every theorem.",
           "-/",
           "import Strips11.Union",
           "import Lean.Util.FoldConsts",
           "",
           "/-! ### Part 1: axioms of every theorem -/",
           ""]
    cur = None
    for t in inv:
        if t["file"] != cur:
            cur = t["file"]
            out.append("")
            out.append(f"-- {cur}")
        out.append(f"#print axioms {t['name']}")
    out += ["", "/-! ### Part 2: exact statements of the headline theorems -/", ""]
    cur = None
    for t in inv:
        if (t["file"], t["name"].split(".")[-1]) not in heads:
            continue
        if t["file"] != cur:
            cur = t["file"]
            out.append("")
            out.append(f"-- {cur}")
        out.append(f"#check @{t['name']}")
    out += ["", "/-! ### Part 3: the vocabulary of the question -/", ""]
    out += [f"#check @{d}" for d in KEY]
    out += [DEPS, ""]
    return "\n".join(out)


def main():
    text = generate()
    target = LEAN / "Audit.lean"
    if "--check" in sys.argv:
        cur = target.read_text() if target.exists() else ""
        if cur != text:
            print("Audit.lean is out of date: run tools/gen_audit.py", file=sys.stderr)
            return 1
        print("Audit.lean is up to date")
        return 0
    target.write_text(text)
    print(f"wrote {target} ({len(text.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
