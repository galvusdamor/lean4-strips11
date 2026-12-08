# lean-mx: the MX Lean development (HANDOFF §1–§47)

Sources copied from the local repository `lean4-strips/` (branch `negative-preconditions`, commit
`1863d2a`, a fork of github.com/AmosNico/lean4-strips; `Strips/` is the upstream library,
`StripsOneOne/` is this project's work).  Build artefacts (`.lake/`) are not included.

* Build: `lake build StripsOneOne` (toolchain in `lean-toolchain`, Mathlib from `lake-manifest.json`).
* `StripsOneOne/MXHoldGraph.lean` is integrated (lean4-strips commit after `1863d2a`, full build and
  axiom check 2026-11-23).
* `StripsOneOne/MXGear.lean` is NOT imported: its `decide +kernel` certificates exhaust memory on this
  machine even when built alone (exit 137, 2026-11-23).  Its general lemmas (`lock_min`, `remade_out`)
  could be split off from the certified instance `sgI` if needed.
* Every other module was built with `lake build StripsOneOne`, no `sorry`, standard axioms only.
