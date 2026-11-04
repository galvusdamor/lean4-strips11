# Uncommitted Lean work (not yet in the lean4-strips build)

Both files compiled cleanly on their own (`lake env lean <file>`, no sorry, standard axioms per
their agents), but the full `lake build StripsOneOne` that would check them together was killed
for low memory on 2026-11-04 (MXGear's `decide +kernel` certificates are heavy, ~4 CPU-min).
Base: lean4-strips branch `negative-preconditions`, commit 1863d2a.

* `StripsOneOne/MXGear.lean` (namespace `MX.Gear`, hardness round 16): `pair_recur`, `lock_pay`,
  `lock_min`, `remade_out`; certified 4-token switch gear `sgI` / `sg_forced`.
* `StripsOneOne/MXHoldGraph.lean` (namespace `MX.ZeroPlayer`, upper-bound round 21): train advance
  (`train_shortest`), lap principle (`exc_off`), hold graph (`elim_rest`, `hold_cycle`),
  `mutual_once` / `hub_pin_once` (switch/hub gears cannot repeat), `remade_reduce`
  (L ≤ (R+1)·m(2k+3)).
* `integrate.patch`: the README row and import for MXGear (apply with `git apply`); MXHoldGraph
  still needs its import (`import StripsOneOne.MXHoldGraph` after MXRetime) and a README row.

To integrate: copy both files into `lean4-strips/StripsOneOne/`, apply the patch, add the
MXHoldGraph import, run `lake build StripsOneOne`, check axioms, commit.
