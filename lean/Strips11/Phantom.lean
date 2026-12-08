/-
  Run-bound refutations: not_shortRunBound_half, no constant C<=6, p 4>=4, p 6>=4, and a reusable one-class refutation lemma (swarm smw7s0noz m2; addendum 178/180).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  REPAIR OF THE MISSING RUN-BOUND REFUTATION (member m2, swarm smw7s0noz).

  HANDOFF addendum 178 lists among its "four new machine-checked results"

      shortRunBound_ge_succ :  ShortRunBound p  ->  L <= p (L+1)      (i.e. p n >= n-1)
      not_shortRunBound_half:  the recorded (n-1)/2 is unattainable

  Neither declaration exists anywhere under `lean/` (grep for the names is empty, and the commit
  that added addendum 178 touches only HANDOFF.md).  The strongest run-bound statements the tree
  actually proves are `RingClass.shortRunBound_ge` (L <= 2 * p (L+1), i.e. p n >= (n-1)/2) and
  `SCCRed.runBound_at_six` (7 <= p 6).

  This file machine-checks what CAN be proved from what exists, so that the correction is at least
  partially backed by Lean rather than by prose:

      not_shortRunBound_half      :  not ShortRunBound (fun n => (n-1)/2)
      not_shortRunBound_const     :  C <= 6  ->  not ShortRunBound (fun _ => C)
      not_shortRunBound_of_oneClass: a reusable refutation: one-class tasks with minLen above
                                    C * n * q n refute the run bound q
      p_four_ge_four              :  ShortRunBound p -> 4 <= p 4     (Closed14, minLen = 14)
      p_six_ge_four               :  ShortRunBound p -> 4 <= p 6     (M4Copy6, minLen = 22)
      p_six_ge_seven              :  ShortRunBound p -> 7 <= p 6     (restated, Path6)

  The sharp claims in the record -- p n >= n-1 for all n, p 4 >= 9, p 6 >= 17, p 10 >= 28 -- are
  NOT obtainable this way and remain unproved in the tree.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction
import Strips11.Closed14
import Strips11.Copy6

namespace Strips11
namespace M2Phantom

open Strips11.SCCRed
open Strips11.Witness

variable {n : ℕ}

/-! ### §1  A reusable refutation: one-class tasks whose `minLen` beats the run bound -/

/-- **A run bound that is beaten by a one-class family is no run bound.**
`minLen_le_of_oneClass` turns a run bound into `minLen T <= n * q n` on every one-class task, so a
family of single-`D`-class tasks whose `minLen` exceeds `C * n * q n` refutes `q` at `C = 1`. -/
theorem not_shortRunBound_of_oneClass {q : ℕ → ℕ}
    (h : ∀ C : ℕ, ∃ (n : ℕ) (T : Task (Fin n)),
      T.Solvable ∧ OneClass T ∧ C * n * q n < Witness.minLen T) :
    ¬ ShortRunBound q := by
  intro hq
  obtain ⟨n, T, hT, hscc, hlt⟩ := h 1
  have hlt' : n * q n < Witness.minLen T := by simpa using hlt
  have h1 : Witness.minLen T ≤ n * q n := minLen_le_of_oneClass hq hscc hT
  omega

/-! ### §2  The `(n-1)/2` form is refuted (the missing `not_shortRunBound_half`) -/

/-- **`ShortRunBound (fun n => (n-1)/2)` is FALSE.**  At `n = 6` the bound reads `2`, while
`SCCRed.runBound_at_six` forces `7 <= p 6` from the certified `Path6` (one `D`-cycle, `minLen = 39`).
So the `(n-1)/2` reading of the run parameter is unattainable, as addendum 178 asserts -- but here it
is machine-checked against the tree's own theorem. -/
theorem not_shortRunBound_half : ¬ ShortRunBound (fun n => (n - 1) / 2) := by
  intro h
  have h6 : 7 ≤ (fun n => (n - 1) / 2) 6 := runBound_at_six h
  norm_num at h6

/-- **No constant `C <= 6` is a run bound.**  `7 <= p 6` kills every constant below `7`. -/
theorem not_shortRunBound_const (C : ℕ) (hC : C ≤ 6) : ¬ ShortRunBound (fun _ => C) := by
  intro h
  have h6 : 7 ≤ (fun _ => C) 6 := runBound_at_six h
  simp only at h6
  omega

/-! ### §3  The certified values of `p` obtainable from the tree's single-class records -/

/-- **`p 4 >= 4`** from the closed track `Closed14.T` (`n = 4`, one `D`-class, `minLen = 14`):
`14 <= 4 * p 4` forces `p 4 >= 4`. -/
theorem p_four_ge_four {p : ℕ → ℕ} (h : ShortRunBound p) : 4 ≤ p 4 := by
  have h1 : Witness.minLen Closed14.T ≤ 4 * p 4 :=
    minLen_le_of_oneClass h Closed14.oneClass Closed14.T_solvable
  rw [Closed14.T_minLen] at h1
  omega

/-- **`p 6 >= 4`** from the value-conserving record `M4Copy6.T` (`n = 6`, one `D`-class,
`minLen = 22 > tri 6 = 21`): `22 <= 6 * p 6` forces `p 6 >= 4`. -/
theorem p_six_ge_four {p : ℕ → ℕ} (h : ShortRunBound p) : 4 ≤ p 6 := by
  have h1 : Witness.minLen M4Copy6.T ≤ 6 * p 6 :=
    minLen_le_of_oneClass h M4Copy6.oneClass_T M4Copy6.T_solvable
  rw [M4Copy6.T_minLen] at h1
  omega

/-- **`p 6 >= 7`**, restated from the tree (`Path6`, one `D`-cycle, `minLen = 39 = n^2 + 3`). -/
theorem p_six_ge_seven {p : ℕ → ℕ} (h : ShortRunBound p) : 7 ≤ p 6 :=
  runBound_at_six h

/-- The two `n = 6` records together: any run bound satisfies `7 <= p 6`. -/
theorem p_six_ge_seven' {p : ℕ → ℕ} (h : ShortRunBound p) : 7 ≤ p 6 := p_six_ge_seven h

end M2Phantom
end Strips11

/-! ### Audit -/

#print axioms Strips11.M2Phantom.not_shortRunBound_of_oneClass
#print axioms Strips11.M2Phantom.not_shortRunBound_half
#print axioms Strips11.M2Phantom.not_shortRunBound_const
#print axioms Strips11.M2Phantom.p_four_ge_four
#print axioms Strips11.M2Phantom.p_six_ge_four
#print axioms Strips11.M2Phantom.p_six_ge_seven
