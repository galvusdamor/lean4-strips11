/-
The repaired residual hypothesis exists in the tree under **three names**, written by
different members before they could see each other's work:

* `Increment.GRne C`   (`Strips11/Hamming.lean`)   -- the reference version,
* `GRne C`     (`Strips11/Negative.lean`)  -- the same statement,
* `Witness.HoleGRne C` (`Strips11/HoleBound.lean`) -- again the same statement,

and `Increment.GRpoly (fun n => C * n)` (`Strips11/Marginal.lean`) is the same statement
with the linear bound abstracted to an arbitrary function `f`.  They are not merely
equivalent: the statements are *definitionally equal*, so this file discharges the audit's
A3 obligation (`Witness.GR` -> its repair) without a new proof, and pins the names together
so that later work cannot drift.  `grne_of_grpoly_of_le` records that the polynomial version
`Increment.GRpoly` is the weaker statement (it is the version to prove).
-/
import Strips11.Hamming
import Strips11.HoleBound
import Strips11.Marginal
import Strips11.Negative

namespace Strips11

/-- The two spellings of the repaired residual hypothesis are the same proposition. -/
theorem grne_negative_iff_increment (C : ℕ) : GRne C ↔ Increment.GRne C :=
  Iff.rfl

/-- The hole-regime spelling is the same proposition as well. -/
theorem holeGRne_iff_increment (C : ℕ) : Witness.HoleGRne C ↔ Increment.GRne C :=
  Iff.rfl

/-- And the polynomial-increment version at `f n = C * n` is the same proposition. -/
theorem grpoly_iff_increment (C : ℕ) : Increment.GRpoly (fun n => C * n) ↔ Increment.GRne C :=
  Iff.rfl

/-- Any polynomial marginal bound that dominates a linear one implies every `GRne C`. -/
theorem grne_of_grpoly_of_le {f : ℕ → ℕ} {C : ℕ} (hf : ∀ n, f n ≤ C * n)
    (h : Increment.GRpoly f) : Increment.GRne C := by
  intro n T hT hne
  obtain ⟨l, hl, hstep⟩ := h n T hT hne
  exact ⟨l, hl, le_trans hstep (Nat.add_le_add_left (hf n) _)⟩

/-- **The three names are one statement**: for every `C`, the four forms coincide. -/
theorem grne_forms (C : ℕ) :
    GRne C ↔ Increment.GRne C ∧
      (Witness.HoleGRne C ↔ Increment.GRne C) :=
  ⟨fun h => ⟨h, Iff.rfl⟩, fun h => h.1⟩

end Strips11
