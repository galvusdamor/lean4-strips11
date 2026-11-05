/-
m8 (swarm smw3hl9r2), direction A5.

**Four advertised targets of the relocation programme are FALSE, and the one-hole quadratic
constant is at least 13/12, not 0.797.**

The tree's `Strips11.RelocCore` lists as its live targets

* `RelocConj`       : `reloc <= n * |G|`                  (called "the surviving conjecture"),
* `RelocQuadConj`   : `reloc <= n^2 + 1`,
* `RelocOneHole`    : `|G| = n - 1 -> reloc <= n^2`        (called "the form in which the
                                                            constant is squeezed into [0.797, 1]"),
* `RelocPartialConj`: `|G| <= n - 1 -> reloc <= n^2`

and `RelocCore.RelocOneHoleSharp` (`|G| = n-1 -> reloc <= n(n-1)`).

All five are refuted by the *already machine-checked* `Path6` datum: the 6-variable one-hole task
`Path6.T` has `|G| = 5 = n - 1` and **every** solving plan has at least `39 > 36 = n^2`
relocations (`Strips11.Path6.T_minReloc`).  Consequently

  no form `reloc <= n^2 + c*n + d` with `c + d <= ...` can survive at `(n, |G|) = (6, 5)` unless it
  gives at least `39` there; in particular the *one-hole quadratic constant* `C` in
  `reloc <= C * n^2` must satisfy `C >= 39/36 = 13/12 > 1`, so the recorded window `[0.797, 1]`
  is empty, and `HoleBound C` itself needs `C >= 13/12` (sharper than the tree's
  `FormDict.le_of_holeBound : 51 <= 64*C`, which only gives `C >= 51/64`).

What survives: `n * (|G| + 2)` at `(6,5)` is `42 >= 39`, so `Witness.RelocBoundSharp`
(`reloc <= n*(|G|+2)`) is untouched by this instance — consistent with it being the honest target.

Everything here is a corollary of `Path6.T_minReloc`, and every proof below is checked by
`lean` against the prebuilt tree; no `sorry`, standard axioms only (checked by `#print axioms`).
-/
import Strips11.Path6
import Strips11.RelocCore
import Strips11.HoleBound
import Strips11.FormDict

set_option maxHeartbeats 1000000

namespace Strips11
namespace M8

open Strips11.RelocCore
open Strips11.Witness

/-! ### The Path6 datum, restated -/

/-- `Path6.T` is a solvable task on `6` variables with `|G| = n - 1 = 5` and at least `39 = n^2 + 3`
relocations in every solving plan. -/
theorem path6_datum :
    Path6.T.Solvable ∧ Path6.T.goal.card = 6 - 1 ∧
      (∀ π : List (Action (Fin 6)), Path6.T.Solves π → 39 ≤ relocCount π) ∧
      (∀ π : List (Action (Fin 6)), Path6.T.Solves π → 36 < relocCount π) := by
  refine ⟨Path6.T_solvable, ?_, Path6.T_minReloc, ?_⟩
  · rw [Path6.T_goal_card]
  · intro π hπ; have := Path6.T_minReloc π hπ; omega

/-! ### The five conjectures of `RelocCore` are false -/

/-- **`RelocConj` (`reloc <= n * |G|`) is false** — and it fails already at the largest goal size
`|G| = n - 1`, where it predicts `30` and the true value is at least `39`. -/
theorem not_relocConj : ¬ RelocConj := by
  intro h
  obtain ⟨hT, hcard, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT
  rw [hcard] at hR
  have := hrel π hπ
  omega

/-- **`RelocQuadConj` (`reloc <= n^2 + 1`) is false**: the instance needs `>= 39 > 37`. -/
theorem not_relocQuadConj : ¬ RelocQuadConj := by
  intro h
  obtain ⟨hT, -, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT
  have := hrel π hπ
  omega

/-- **`RelocOneHole` (`|G| = n-1 -> reloc <= n^2`) is false**: the instance needs `>= 39 > 36`.
This is the statement the tree records as "the form in which the constant is squeezed into
`[0.797, 1]`"; the squeeze has no solution. -/
theorem not_relocOneHole : ¬ RelocOneHole := by
  intro h
  obtain ⟨hT, hcard, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT hcard
  have := hrel π hπ
  omega

/-- **`RelocOneHoleSharp` (`|G| = n-1 -> reloc <= n(n-1)`) is false** (the `RelocHoleSq` form). -/
theorem not_relocOneHoleSharp : ¬ RelocOneHoleSharp := by
  intro h
  obtain ⟨hT, hcard, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT hcard
  have := hrel π hπ
  norm_num at hR
  omega

/-- **`RelocPartialConj` (`|G| <= n-1 -> reloc <= n^2`) is false** (via
`relocPartialConj_iff_oneHole`). -/
theorem not_relocPartialConj : ¬ RelocPartialConj := by
  intro h
  exact not_relocOneHole (relocPartialConj_iff_oneHole.1 h)

/-! ### The one-hole quadratic constant is at least `13/12` -/

/-- The one-hole form of `reloc <= C * n^2` with an explicit constant (what the notes call the
"constant window"). -/
def RelocOneHoleC (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n - 1 → HasReloc T (C * n * n)

/-- A rational constant `q = C/12`-style bound: `RelocOneHoleC C` forces `C >= 13/12`, i.e.
`12 * C >= 13`.  So no constant `<= 1` can work: the window `[0.797, 1]` is empty. -/
theorem relocOneHoleC_const_ge (C : ℕ) (h : RelocOneHoleC C) : 13 ≤ 12 * C := by
  obtain ⟨hT, hcard, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT hcard
  have h39 := hrel π hπ
  have h36 : C * 6 * 6 = 36 * C := by ring
  rw [h36] at hR
  omega

/-- In particular `RelocOneHoleC 1` is false (that is `RelocOneHole`). -/
theorem not_relocOneHoleC_one : ¬ RelocOneHoleC 1 := by
  intro h
  have := relocOneHoleC_const_ge 1 h
  norm_num at this

/-- The same correction for the *length* currency, sharper than the tree's `51 <= 64*C`
(`FormDict.le_of_holeBound`): the `Path6` datum forces `13 <= 12*C` for every `C` with
`HoleBound C`. -/
theorem holeBound_const_ge_13_12 (C : ℕ) (h : HoleBound C) : 13 ≤ 12 * C := by
  -- the hole regime itself, at `(n, T) = (6, Path6.T)`: `39 <= C * 6 * 6`
  have h1 : minLen Path6.T ≤ C * 6 * 6 :=
    h 6 Path6.T Path6.T_solvable (by rw [Path6.T_goal_card])
  rw [Path6.T_minLen] at h1
  have h36 : C * 6 * 6 = 36 * C := by ring
  rw [h36] at h1
  omega

/-- Consequently the surviving relocation bound `n * (|G| + 2)` is exactly the shape not excluded
by the datum: at `(n, |G|) = (6, 5)` it asks for `42 >= 39`.  (Stated as a comparison, so that the
report can point at the number.) -/
theorem relocBoundSharp_survives_path6 : 39 ≤ 6 * (5 + 2) := by norm_num

/-! ### The additive and multiplicative constants are pinned -/

/-- No bound `reloc <= n^2 + c` with `c <= 2` holds: `Path6` needs `39 = 6^2 + 3`. -/
theorem not_reloc_quad_add (c : ℕ) (hc : c ≤ 2) :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n * n + c)) := by
  intro h
  obtain ⟨hT, -, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT
  have := hrel π hπ
  omega

/-- No bound `reloc <= n * (|G| + c)` with `c <= 1` holds: at `(n, |G|) = (6, 5)` it asks for `36`,
the instance needs `39`.  So the additive constant `+2` of `Witness.RelocBoundSharp`
(`reloc <= n * (|G| + 2)`, which asks for `42` here) is optimal in this one-parameter family. -/
theorem not_reloc_goal_add (c : ℕ) (hc : c ≤ 1) :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n * (T.goal.card + c))) := by
  intro h
  obtain ⟨hT, hcard, hrel, -⟩ := path6_datum
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T hT
  rw [hcard] at hR
  have := hrel π hπ
  omega

/-- At `(n, |G|) = (6, 5)` the sharp bound asks for `42` and the instance needs `39`: the gap left
open by the certified data at the smallest `n` where the conjecture family is non-trivial. -/
theorem relocBoundSharp_gap_path6 : 39 ≤ 6 * (5 + 2) ∧ ¬ (39 ≤ 6 * (5 + 1)) := by
  constructor <;> norm_num

/-! ### The one-hole chain of `RelocCore` is vacuous (audit item A3 of `STATUS.md`) -/

/-- The hypothesis of `RelocCore.polyReloc_of_oneHole`, `inNP_of_oneHole`,
`holeBound_two_of_oneHole`, `relocQuadConj_of_oneHole`, `polyReloc_of_oneHole` and
`inNP_of_oneHoleSharp` is unsatisfiable, so those theorems -- true as they are -- are *vacuous*
in exactly the sense in which `STATUS.md` quarantines `Witness.GR`. -/
theorem oneHole_hypothesis_unsatisfiable (h : RelocOneHole) : False := not_relocOneHole h

/-- Likewise `polyReloc_of_relocConj` and `inNP_of_relocConj`. -/
theorem relocConj_hypothesis_unsatisfiable (h : RelocConj) : False := not_relocConj h

/-- Likewise `inNP_of_oneHoleSharp`. -/
theorem oneHoleSharp_hypothesis_unsatisfiable (h : RelocOneHoleSharp) : False :=
  not_relocOneHoleSharp h

/-- What is left of the tree's "constant window" after `Path6`: the one-hole constant in
`HoleBound C` (length currency) and in `reloc <= C n^2` (relocation currency) is at least
`13/12`, so the window `[0.797, 1]` has no element. -/
theorem window_is_empty (C : ℕ) (h : HoleBound C) : 1 < C ∨ 13 ≤ 12 * C := by
  left
  by_contra hc
  push_neg at hc
  have := holeBound_const_ge_13_12 C h
  omega

/-! ### The named surviving target (for the swarm's board) -/

/-- The relocation bound that no certified datum refutes: `reloc <= n * (|G| + 2)`.  The notes call
it `RelocBoundSharp` (`RelocRefute.lean`), a module that does not exist in the current tree; the
definition is repeated here so that the surviving target has a name. -/
def RelocGoalSharp : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n * (T.goal.card + 2))

/-- `Path6` is consistent with it: `39 <= 6 * (5 + 2) = 42`, a slack of `3` at the smallest `n`
where the family is not already refuted. -/
theorem relocGoalSharp_allows_path6 : 39 ≤ 6 * (5 + 2) := by norm_num

end M8
end Strips11

#print axioms Strips11.M8.not_relocConj
#print axioms Strips11.M8.not_relocQuadConj
#print axioms Strips11.M8.not_relocOneHole
#print axioms Strips11.M8.not_relocOneHoleSharp
#print axioms Strips11.M8.not_relocPartialConj
#print axioms Strips11.M8.relocOneHoleC_const_ge
#print axioms Strips11.M8.holeBound_const_ge_13_12
#print axioms Strips11.M8.not_reloc_quad_add
#print axioms Strips11.M8.not_reloc_goal_add
#print axioms Strips11.M8.relocBoundSharp_gap_path6
#print axioms Strips11.M8.oneHole_hypothesis_unsatisfiable
#print axioms Strips11.M8.relocConj_hypothesis_unsatisfiable
#print axioms Strips11.M8.oneHoleSharp_hypothesis_unsatisfiable
#print axioms Strips11.M8.window_is_empty
