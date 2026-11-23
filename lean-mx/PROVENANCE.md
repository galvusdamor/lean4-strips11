# lean-mx: the MX Lean development (HANDOFF §1–§47)

Sources copied from the local repository `lean4-strips/` (branch `negative-preconditions`, commit
`1863d2a`, a fork of github.com/AmosNico/lean4-strips; `Strips/` is the upstream library,
`StripsOneOne/` is this project's work).  Build artefacts (`.lake/`) are not included.

* Build: `lake build StripsOneOne` (toolchain in `lean-toolchain`, Mathlib from `lake-manifest.json`).
* `StripsOneOne/MXGear.lean` and `StripsOneOne/MXHoldGraph.lean` compile on their own but are not yet
  imported by `StripsOneOne.lean` (the joint build was killed for low memory on 2026-11-04; see
  `wip/lean4-strips/README.md` for the integration patch).
* Every other module was built with `lake build StripsOneOne`, no `sorry`, standard axioms only.
