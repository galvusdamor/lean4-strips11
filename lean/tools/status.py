#!/usr/bin/env python3
"""Generate lean/STATUS.md from the sources and from the output of `Audit.lean`.

    ./check.sh                       # builds everything, writes .check/audit.log
    python3 tools/status.py          # renders STATUS.md from that log

Every statement, every axiom list and every dependency in the generated sections is
taken from the build: the statements from the source text of the declaration, the
axioms from `#print axioms`, the dependencies from the kernel (`#deps`).
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from theorems import inventory  # noqa: E402
from gen_audit import headline, KEY  # noqa: E402

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
STD = ["propext", "Classical.choice", "Quot.sound"]

CORE = r"""# STATUS -- the machine-checked base of the STRIPS-1-1 witness question

**Generated** by `tools/status.py` from the sources and from a full build
(`./check.sh`, which runs `Audit.lean`).  Do not edit the generated sections by hand.

* @@NFILES@@ modules under `Strips11/`, @@NTHM@@ theorems.
* Every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`: no
  `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no user `axiom` anywhere
  (from `#print axioms` on every theorem, Part 1 of `Audit.lean`; `check.sh` fails the
  build otherwise).  `tools/gen_audit.py --check` makes sure no theorem escapes the audit.
* `./check.sh` builds every file in an order computed from the `import` graph, then
  `Strips11/Union.lean` (all modules in one file -- the check that catches a duplicate
  declaration between siblings) and then `Audit.lean`.

Layout of this document: §1 the question and its three equivalent forms, §2 the
unconditional polynomial classes, §3 the reductions (a sufficient condition => NP
membership), §4 the vacuous statements and their repairs (the audit's A3),
§5 quarantine, §6 the corollary graph, §7 the complete inventory (every theorem,
its file, its exact statement, its axioms).

---

## §1. The question, in three machine-checked equivalent forms

STRIPS-1-1: `n` Boolean variables, an action `(p, e)` has exactly one precondition
literal and one effect literal, a state is a total assignment (`Strips11.Task` in
`Strips11/Basic.lean`).  Plan existence is NP-hard (Bylander 1994).  The open
question is whether it is in NP, and it has three equivalent formulations here:

**(P1) polynomial plan length.**  `Strips11.Witness.PolyPlans` (`Strips11/Cost.lean`):
some polynomial bounds the length of a shortest plan of every solvable `n`-variable task.
This is the *small solution hypothesis*.

**(P2) polynomial relocations.**  `Strips11.Witness.PolyReloc` (`Strips11/RelocNP.lean`):
some polynomial bounds the number of *relocation* steps (a step that writes a variable it
does not read) of a solving plan.  Equivalence with (P1):
`Strips11.Witness.polyPlans_iff_polyReloc`.  The bridge is the counting identity of
`Strips11/RelocSum.lean`: a shortest no-op-free plan has

    |pi| = (self-flip steps) + relocations,   self-flips <= n,

which is the machine-checked form of `|pi| <= relocCount pi + n`:
`Strips11.RelocSum.length_le_relocCount_add` is exactly `pi.length <= relocCount pi + n`
for a plan that minimises relocations among the solving plans (and is no-op free), and
`Strips11.RelocSum.exists_solve_length_le` turns `<= R` relocations into a plan of length
`<= R + n`.

**(P3) polynomial directed diameter from `0^n`.**  `Strips11.Witness.ReachBound`
(`Strips11/Normalize.lean`): for a fixed set `A` of unary actions, every state reachable
from `0^n` is reachable in at most `p n` steps.  Equivalence with (P1):
`Strips11.Witness.polyPlans_iff_reachBound` (via `polyPlans_iff_zeroTotalBound`, the
complement-normalisation `Strips11/TotalGoal.lean`, `Strips11/Normalize.lean`).
The *one-hole* form of (P3) is `Strips11.Witness.HoleBound C` (`Strips11/HoleBound.lean`):
every solvable task whose goal occupies at most `n - 1` variables has a plan of length at
most `C n^2`, and `Strips11.Witness.inNP_of_holeBound` turns it into NP membership.

**No small constant is available.**  `Strips11.Path6.not_holeBound_one` (`Strips11/Path6.lean`)
is a solvable 6-variable task with `|G| = 5` whose shortest plan is `39 > 36 = n^2`, so
`HoleBound 1` is false, and `Strips11.Path6.holeBound_const_ge_two` gives `HoleBound C -> 2 <= C`:
an integral constant is at least 2.  The same instance has 39 relocations, which refutes
`reloc <= (|G|+1)n - 3` (`Path6.not_hasReloc_33`) and `reloc <= n|G|` (`Path6.not_hasReloc_30`)
as well.  The extremal instances at small `n` are long-path instances, not the scaling families of
HANDOFF section 16; the published optima are 29 (n = 5, proved), 39 (n = 6, verified), >= 50
(n = 7).

Other equivalent forms, all machine-checked (the `iff` theorems of Part 2 of `Audit.lean`):

| form | Lean statement |
|---|---|
| token-game runs | `Strips11.Witness.polyPlans_iff_polyRuns` |
| every polynomial increment `f` (not only `C*n`) | `Strips11.Increment.polyPlans_iff_exists_GRpoly`, `Strips11.Increment.polyPlans_iff_exists_GRpolyU` |
| polynomial hole bound | `Strips11.Increment.polyPlans_iff_exists_HoleBoundPoly` |
| polynomial relocation marginal | `Strips11.Increment.polyPlans_iff_exists_RelocMarg`, `Strips11.Increment.polyReloc_iff_exists_RelocMarg` |
| total goals only | `Strips11.LastStep.polyPlans_iff_totalGoal`, `Strips11.Witness.polyPlans_iff_totalGoalBound` |
| partial goals only | `Strips11.Witness.polyPlans_iff_partialGoalBound` |
| one hole, canonical start and size | `Strips11.Witness.holeBound_iff_canonical`, `Strips11.Witness.holeBound_one_normalForm` |
| total-goal and hole regimes inter-reduce | `Strips11.Witness.holeBound_one_of_totalGoalBound_sq`, `Strips11.Witness.totalGoalBound_sq_succ_of_holeBound_one` |
| peel relocations | `Strips11.Reverse.polyPlans_iff_peelRelocPoly`, `Strips11.Witness.polyPlans_iff_totalGoalPeelRelocPoly` |
| relocation currency, one hole | `Strips11.RelocCore.relocPartialConj_iff_oneHole`, `Strips11.RelocCore.holeBound_two_of_oneHole` |

The dictionary of the three forms, collected in one file with the constant-level links that
the notes only assert in prose, is `Strips11/FormDict.lean`; the WLOG reductions of the open
target (start `0^n`, goal of size exactly `n-1`) are in `Strips11/TargetForm.lean`.

**A proof of any one of them decides the question in the strong sense**: it puts plan
existence in NP, and with Bylander's NP-hardness STRIPS-1-1 becomes NP-complete.

## §2. Unconditional polynomial classes (proved outright, no hypothesis)

| class | Lean theorem | bound |
|---|---|---|
| ranked / acyclic literal digraph | `Strips11.Witness.exists_plan_length_le_two_n_sq` | `2 n^2` |
| copy-rank: no cycle through a copy action, i.e. some rank decreases along every non-flip action | `Strips11.Witness.exists_plan_length_le_of_copyRank` | `n*B + B*n`, and `Strips11.Witness.exists_plan_length_le_four_n_sq` for `B = 2n` |
| fixed goal size `goal.card` | `Strips11.Bounds.minLen_le_pow_goal_card` | `(2n+1)^goal.card` |
| supply class (a precondition supplied by an earlier write) | `Strips11.Increment.exists_plan_le_card` | `goal.card <= n` |
| every action reads the variable it writes | `Strips11.Witness.minLen_le_card_of_selfFlip` | `n` |
| goal of at most one literal | `Strips11.Witness.minLen_le_two_n_of_goal_card_le_one` | `2n` |

Each of these contains the previous one where it should: `Strips11.Witness.copyRank_of_isRank`
(ranked `=>` copy-rank), `Strips11.Witness.copyRank_of_selfFlip` (self-flip `=>` copy-rank),
`Strips11.Increment.supplyCert_of_spawnCert` (spawn `=>` supply).  The copy-rank class is the
widest unconditional class in the tree, and its boundary is exactly the hypothesis a
counterexample has to break: a cycle through a copy action.

## §2b. What is refuted, machine-checked

The conjectures that fitted the extremal data are **false**, and each refutation is a theorem
of the tree together with a certified exact optimum -- a relocation potential table checked at
every state, so the lower bound is a proof, not a search result.

| conjecture | refutation | witness |
|---|---|---|
| `relocCount pi <= n * goal.card` for a solving plan (`Witness.RelocGoalBound`, `Strips11/FormDict.lean`) | `Strips11.RefuteGoal.not_relocGoalBound`, `Strips11.HoleSix.not_reloc_le_n_mul_goalCard` | `T6`, the 19 actions of the extremal `Hole8.T8` with the goal cut to six literals: `n = 8`, `goal.card = 6`, every solving plan has `>= 51` relocations (`HoleSix.T6_reloc_lower`), one has exactly `51` (`HoleSix.plan51_solves6`), and `8 * 6 = 48` (`HoleSix.T6_violates`) |
| `minLen T <= n * goal.card` (the same bound in plan-length currency) | `Strips11.RefuteGoal.not_len_le_n_mul_goalCard`, `Strips11.HoleSix.no_len_le_n_mul_goalCard` | the same `T6`, `HoleSix.T6_minLen : minLen T6 = 51` |
| `HoleBound 1` (one hole: plans `<= n^2`) | `Strips11.Path6.not_holeBound_one`; in fact `Strips11.Path6.holeBound_const_ge_two : HoleBound C -> 2 <= C` | `Path6.T`: `n = 6`, `goal.card = 5`, `Path6.T_minLen : minLen T = 39 > 36 = 6^2`, and every solving plan has `>= 39` relocations (`Path6.T_minReloc`) |
| `Increment.GRne 2` | `Strips11.Grne2.not_GRne_two` | `Grne2.E7`: `n = 7`, `minLen E7 = 30`, every goal literal has deletion increment `>= 18 > 2 * 7` (`Grne2.E7_every_deletion_expensive`, `Grne2.E7_increment_profile`) |
| `Witness.GR C`, for every `C` | `Strips11.Increment.not_GR` | a solvable task with empty goal has no goal literal to delete |
| `Witness.Dichotomy c1 c2`, for every pair | `Strips11.Increment.not_Dichotomy` | `Increment.dichotomyOn_nonvacuous` shows the repaired form is satisfiable |
| `GR 0`, `GR 1`, `GR 2`, `GRU`, and `minLen <= 2n` | `Strips11.Refute.not_GR_zero`, `Strips11.Refute.not_GR_one`, `Strips11.not_GR_two`, `Strips11.Refute.not_GRU`, `Strips11.Refute.not_linear_bound_two`, `Strips11.not_GRne_one`, `Strips11.Refute.not_GRne` | explicit witnesses on `n = 4, 5, 6` variables |

Two consequences.  (i) The constant in the one-hole form `HoleBound C` is at least `2`, not
`1` (`Strips11.Path6.holeBound_const_ge_two`); the weaker constant-level bound
`Strips11.Witness.le_of_holeBound : HoleBound C -> 51 <= 64 * C` still records the `0.797`
lower bound of `Hole8.T8`, and `Strips11.Witness.not_holeBound_of_mul_lt` is its
contrapositive; (ii) the conjecture `reloc <= n * goal.card` of the notes is **dead** at intermediate goal
sizes, so the surviving statement in relocation currency is `PolyReloc` (P2 of §1) itself.
Nothing here touches P1/P2/P3, which quantify over *polynomials*.

The relocation refutation is formalised twice, in `Strips11/Hole6.lean` and in
`Strips11/RefuteGoal.lean`; the `RefuteGoal` version uses a cheap bound on the state encoding
(`Finset.sum_le_sum`) and elaborates in seconds, while the `Hole6` version carries a `decide`
proof over all 256 states through the whole case analysis and needs several GB.  Both build
here; a reviewer short of memory should read `RefuteGoal.lean`.

## §3. Reductions: a sufficient condition gives NP membership

Each row is a machine-checked implication from a local statement to (P1)/(NP membership).
**Some of the hypotheses are now refuted** -- the rows marked *refuted* below are vacuous and
must not be cited as routes.  The live targets are the rows not so marked, in particular
`Increment.GRne C`, `Witness.HoleBound C` (with `C >= 2`: `Path6.holeBound_const_ge_two`),
`RelocCore.RelocGR C`, `Increment.GRpoly f`, `Bounds.RelocBoundSharp`
(`reloc <= n(|G|+2)`, `RelocRefute.inNP_of_relocBoundSharp`) and `Rounds.QuadWrites 2`.

| hypothesis | Lean theorem | consequence |
|---|---|---|
| `Increment.GRne C` (some goal literal is cheap to delete) | `Strips11.Increment.inNP_of_GRne` | NP membership |
| `Witness.HoleBound C` (one-hole regime) | `Strips11.Witness.inNP_of_holeBound` | NP membership |
| `Witness.RepairBound` (repair from every `Phi >= 1` state) | `Strips11.Witness.inNP_of_repairBound` | NP membership |
| `Witness.PolyReloc` (P2) | `Strips11.Witness.inNP_of_polyReloc` | NP membership |
| `Bounds` fixed-goal-size transfer | `Strips11.Bounds.inNP_of_goal_card_le` | NP membership |
| `Increment.DichotomyOn Realises c1 c2` | `Strips11.Increment.dichotomy_product_bound_on` | linear product `kappa*sigma <= max c1 c2 * n` |
| `Witness.RelocHoleSq` (relocations in the one-hole regime, quadratic) | `Strips11.Witness.inNP_of_relocHoleSq` | NP membership, and `HoleBound 1` (`holeBound_one_of_relocHoleSq`) -- **refuted**: `Strips11.not_relocHoleSq` (`RefuteHole.lean`), since `Path6` needs 39 > 30 = n(n-1) relocations |
| `Witness.RelocGoalBound` (relocations `<= n * goal.card`) | `Strips11.Witness.inNP_of_relocGoalBound` | NP membership -- **refuted**, see §2b |
| `RelocCore.RelocOneHole` (one-hole relocation conjecture) | `Strips11.RelocCore.inNP_of_oneHole` | NP membership; it even gives `HoleBound 2` (`holeBound_two_of_oneHole`) -- **refuted**: `Strips11.M8.not_relocOneHole`, `not_relocOneHoleSharp`, `not_relocPartialConj`, `not_relocConj`, `not_relocQuadConj` (`M8RelocRefute.lean`), all from `Path6`'s 39 relocations |
| `RelocCore.RelocGR C` (relocations per deleted goal literal) | `Strips11.RelocCore.inNP_of_relocGR` | NP membership |
| no task has every goal literal trapped | `Strips11.RelocCore.inNP_of_no_allTrapped` | NP membership -- **false on exact data**: both extremal families sit in the all-trapped region (HANDOFF addendum 61), so this is not a route |
| `Increment.GRpoly f` with `f` polynomial | `Strips11.Increment.inNP_of_GRpoly` | NP membership |

## §4. Vacuous statements and their repairs (audit item A3)

Two statements in the tree have an unsatisfiable hypothesis and are **not** progress; each has
a repaired version that is the live statement, and both the vacuity and the repair are
machine-checked.  A third statement is a duplicate of a repaired one and is flagged below.

| vacuous statement | why it is vacuous | repaired statement (live) |
|---|---|---|
| `Strips11.Witness.GR C` and the theorems carrying it: `minLen_le_of_GR`, `polyPlans_of_GR`, `inNP_of_GR` (`Strips11/Residual.lean`) | `Strips11.Increment.not_GR`: a solvable task with empty goal has no goal literal, so `GR C` is false for every `C` | `Strips11.Increment.GRne C` with `minLen_le_of_GRne`, `polyPlans_of_GRne`, `inNP_of_GRne` (`Strips11/Hamming.lean`) |
| `Strips11.Witness.Dichotomy c1 c2` and `dichotomy_product_bound` (`Strips11/Dichotomy.lean`) | `Strips11.Increment.not_Dichotomy`: it quantifies over arbitrary `TrapData`, not over data a task realises, so it is false for every `c1, c2` | `Strips11.Increment.DichotomyOn Realises c1 c2` with `dichotomy_product_bound_on`, satisfiable by `dichotomyOn_nonvacuous` |
| `Strips11.GRne` (`Strips11/Negative.lean`) and `Witness.HoleGRne` (`Strips11/HoleBound.lean`) | not vacuous: two further copies of the repaired residual, written before `Increment.GRne` existed | they are *definitionally* the same proposition as `Increment.GRne` (`Strips11/GRneAlias.lean`: `grne_negative_iff_increment`, `holeGRne_iff_increment`, `grpoly_iff_increment`, and `grne_of_grpoly_of_le` for the polynomial version `Increment.GRpoly`), so the replacement is exact and the names can never drift; new work must use the `Increment` name |

The vacuous statements are kept (they are the skeleton of the deletion chain and are used
by the repaired proofs) and each carries a docstring that says so and names the repair.
Nothing in this development is progress on the question by way of `Witness.GR` or
`Witness.Dichotomy`.

## §5. Quarantine

Nothing is quarantined: every file of `Strips11/` elaborates, `Strips11/Union.lean`
imports all of them, and `Audit.lean` audits all of them.  The two defects of the audit
that motivated this check are fixed in the tree and are checked by `check.sh`:

* `Strips11/Hole8.lean` imported `RelocPot` unqualified (`import RelocPot`); it is now
  `import Strips11.RelocPot` (`tools/order.py` rejects a local import that names no file);
* `run_append_singleton`/`valid_append_singleton` were declared both in
  `Strips11/Reloc.lean` and in `Strips11/Negative.lean`; the `Negative.lean` copies are
  now primed (`run_append_singleton'`, `valid_append_singleton'`), and
  `Strips11/Union.lean` would catch a recurrence.

**Memory.**  A `lean` process on this development holds 2-3 GB of Mathlib before it
elaborates anything, and the machine is shared, so a build can be killed for memory under
load -- that is what the audit meant by "files that fail for memory".  `check.sh` therefore
retries a file up to three times with a pause, and reports a failure only after three
attempts; `Strips11/Hole6.lean` and `Strips11/Negative.lean` are the two heaviest (a
`decide` proof over all 256 states of the `T8` action set, and 59 theorems of token-game
combinatorics).  `Strips11/RefuteGoal.lean` proves the same relocation refutation as
`Hole6.lean` from a cheap encoding bound and elaborates in seconds.

## §6. Corollary graph

For every headline theorem (docstring opening with a bold sentence) this lists the
development constants its *statement or proof term* mentions directly, taken from the
kernel by `#deps` in Part 4 of `Audit.lean`.  Read "A <- B, C" as "the proof of A uses B
and C directly", i.e. A is a corollary of B and C one step down.

"""


def parse_log(path: Path):
    axioms = {}
    deps = {}
    checks = {}
    cur = None
    # `#print axioms` wraps long axiom lists onto continuation lines that begin with a space;
    # join them so every theorem keeps its entry in the inventory.
    raw = path.read_text().replace("\n ", " ")
    for line in raw.splitlines():
        m = re.match(r"^'(.*)' depends on axioms: \[(.*)\]$", line)
        if m:
            axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
            continue
        m = re.match(r"^'(.*)' does not depend on any axioms$", line)
        if m:
            axioms[m.group(1)] = []
            continue
        if line.startswith("DEP\t"):
            _, name, ds = line.split("\t")
            deps[name] = [d for d in ds.split(",") if d]
            continue
        m = re.match(r"^@?([A-Za-z0-9_'.]+) : (.*)$", line)
        if m and line.startswith(("@", "Strips11")):
            cur = m.group(1)
            checks[cur] = [m.group(2)]
            continue
        if line.startswith("  ") and cur:
            checks[cur].append(line.strip())
            continue
        cur = None
    return axioms, deps, checks


def axiom_str(a):
    return ", ".join(a) if a else "none"


def wrap(s, width=100, indent="    "):
    words = s.split()
    lines, cur = [], ""
    for w in words:
        if len(cur) + len(w) + 1 > width:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + " " + w) if cur else w
    if cur:
        lines.append(cur)
    return "\n".join(indent + l for l in lines)


def main():
    log = Path(sys.argv[1]) if len(sys.argv) > 1 else LEAN / ".check" / "audit.log"
    root = LEAN / "Strips11"
    inv = inventory(root)
    heads = headline(root)
    axioms, deps, checks = parse_log(log)
    files = sorted({t["file"] for t in inv})
    names = {t["name"] for t in inv}

    missing = [t["name"] for t in inv if t["name"] not in axioms]
    if missing:
        print(f"WARNING: {len(missing)} theorems without an axiom entry: {missing[:5]}",
              file=sys.stderr)
    nonstd = {k: v for k, v in axioms.items() if any(a not in STD for a in v)}

    nmods = len(list(root.glob('*.lean')))
    out = [CORE.replace('@@NFILES@@', str(nmods)).replace('@@NTHM@@', str(len(inv)))]

    # §6 corollary graph
    for f in files:
        ts = [t for t in inv if t["file"] == f]
        hd = [t for t in ts if (t["file"], t["name"].split(".")[-1]) in heads]
        if not hd:
            continue
        out.append(f"**`{f}`**\n")
        for t in hd:
            ds = [d for d in deps.get(t["name"], []) if d in names]
            if ds:
                out.append(f"* `{t['name']}` <- " + ", ".join(f"`{d}`" for d in ds))
            else:
                out.append(f"* `{t['name']}` <- (nothing of this development)")
        out.append("")

    # SS7 complete inventory
    out.append("---\n\n## §7. Complete inventory: every theorem, its file, its statement, its axioms\n")
    out.append("Starred entries are the headline theorems of §6 (docstring opening with a bold\n"
               "sentence).  The statement is the source text of the declaration after its name, i.e.\n"
               "the exact statement as written (the kernel form of the headline theorems is Part 2 of\n"
               "`Audit.lean`).\n")
    for f in files:
        ts = [t for t in inv if t["file"] == f]
        out.append(f"\n### `Strips11/{f}` ({len(ts)} theorems)\n")
        for t in ts:
            star = "*" if (t["file"], t["name"].split(".")[-1]) in heads else ""
            ax = axioms.get(t["name"])
            out.append(f"* {star}`{t['name']}`")
            out.append(f"  * axioms: {axiom_str(ax) if ax is not None else 'NOT AUDITED'}")
            out.append(f"  * statement:\n\n```\n{wrap(t['name'].split('.')[-1] + ' ' + t['stmt'])}\n```")
        out.append("")

    out.append("---\n")
    out.append(f"**Axiom summary.**  {len(axioms)} theorems audited, "
               f"{len(nonstd)} using an axiom outside the standard three "
               f"({', '.join(STD)}).")
    if nonstd:
        for k, v in sorted(nonstd.items()):
            out.append(f"* `{k}`: {axiom_str(v)}")
    out.append("")
    target = LEAN / "STATUS.md"
    target.write_text("\n".join(out))
    print(f"wrote {target}: {len(out)} blocks, {len(inv)} theorems, "
          f"{len(nonstd)} non-standard axioms", file=sys.stderr)


if __name__ == "__main__":
    main()
