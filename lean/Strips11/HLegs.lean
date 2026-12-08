/-
  **LEGS 1 + 2 COMBINED: the hypothesis `h12` of the two-goal assembly.**
  (swarm smw93oh1q, member m2, direction d2 / the `hlegs` split.)

  `Strips11.M4A.two_goal_law_of_legs12` reduces the two-goal law to

      h12 : forall m >= 4,  (m-1) + (m-2) + Dist (zState m) <= minLen (Tail m)
      h3  : forall m >= 4,  (m-2)*(m-3)/2 <= Dist (zState m)

  This file delivers `h12`, hypothesis free, from the two theorems already in the tree:

    * leg 1: `Strips11.M4A.dist_allOnes_ge`
        `(m-1) + Dist (sufZero m) <= Dist (all-ones) = minLen (Tail m)`,
        the `SufCross.first_suf_zero` + `suf_chain` crossing;
    * leg 2: `Strips11.M1Iv.leg2_crossing`, transported into the `StartTask` language by
        `Strips11.M4A.leg2_of_cut`.

  THE TRANSPORT.  `IvCross` speaks about the two states

      Src m = 0^(m-1) 1      (its `Src`)
      Tgt m = 0 1^(m-1)      (its `Tgt`)

  while the assembly's `Dist` speaks about `sufZero m` and `zState m`.  The two pairs are
  *not* definitionally equal, so the transport lemma has to be stated and proved:
  `sufZero_eq_Src` (from `SufCross`'s `Suf` characterisation `IvCross.suf0_eq_src`) and
  `zState_eq_Tgt` (a two-case `funext`).

  Delivered here.
    sufZero_eq_Src      : M4A.sufZero hm = M1Iv.Src m
    zState_eq_Tgt       : M4A.zState hm = M1Iv.Tgt m
    cut_sufZero         : the barrier cut of leg 2 in the `StartTask`/`zState` language
    h2_legs             : (m-2) + Dist (zState m) <= Dist (sufZero m)      (leg 2, value form)
    hlegs / h12         : (m-1) + (m-2) + Dist (zState m) <= minLen (Tail m)  (legs 1+2)
    two_goal_law_of_leg3: the two-goal law with ONLY leg 3 as a named hypothesis
                          (that hypothesis is the strong induction of the companion piece).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalAssemble
import Strips11.IvCross
import Strips11.TwoGoalShift

set_option maxHeartbeats 1000000

namespace Strips11
namespace M4H

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M9
open Strips11.M4A
open Strips11.M1Iv

variable {n : ℕ}

/-! ### The transport: `IvCross`'s two states are the assembly's two states -/

/-- `M4A.sufZero m` (the assembly's `0^(m-1) 1`) is `IvCross`'s `Src m`. -/
theorem sufZero_eq_Src {m : ℕ} (hm : 2 ≤ m) : M4A.sufZero hm = M1Iv.Src m :=
  M1Iv.suf0_eq_src hm (M4A.suf_sufZero hm)

/-- `M4A.zState m` (the assembly's `0 1^(m-1)`) is `IvCross`'s `Tgt m`. -/
theorem zState_eq_Tgt {m : ℕ} (hm : 2 ≤ m) : M4A.zState hm = M1Iv.Tgt m := by
  funext i
  show decide (i.val ≠ 0) = (if i.val = 0 then false else true)
  by_cases h : i.val = 0
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

/-! ### Leg 2 in the language of `StartTask` / `zState` -/

/-- **The barrier cut of leg 2**, stated for `StartTask`/`sufZero`/`zState`: every solving plan
from `0^(m-1) 1` passes `0 1^(m-1)` at a prefix of length `>= m-2`. -/
theorem cut_sufZero (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m)))
    (hπ : (M4A.StartTask hm (M4A.sufZero hm)).Solves π) :
    ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (M4A.sufZero hm) π₁ = M4A.zState hm ∧
      m - 2 ≤ π₁.length := by
  obtain ⟨hv, hg⟩ := hπ
  have hvT : (T hm).Valid (M4A.sufZero hm) π :=
    (M4A.StartTask_valid_iff hm (M4A.sufZero hm) (M4A.sufZero hm) π).mp hv
  rw [sufZero_eq_Src hm] at hvT hg
  obtain ⟨π₁, π₂, heq, hrun, hlen⟩ := M1Iv.leg2_crossing hm h4 hvT hg
  exact ⟨π₁, π₂, heq, by rw [sufZero_eq_Src hm, hrun, zState_eq_Tgt hm], hlen⟩

/-- **LEG 2 in value form**: `(m-2) + Dist (zState m) <= Dist (sufZero m)`. -/
theorem h2_legs (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) :
    (m - 2) + M4A.Dist hm (M4A.zState hm) ≤ M4A.Dist hm (M4A.sufZero hm) :=
  M4A.leg2_of_cut (fun m hm h4 π hπ => cut_sufZero m hm h4 π hπ) m hm h4

/-! ### Legs 1 and 2 together -/

/-- **LEGS 1 + 2**: from the all-ones state, `(m-1) + (m-2)` are paid before the corridor state
`0 1^(m-1)` is reached, and the distance from there is `Dist (zState m)`. -/
theorem h12 (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) :
    (m - 1) + (m - 2) + M4A.Dist hm (M4A.zState hm) ≤ minLen (Tail hm) := by
  have hl1 := M4A.dist_allOnes_ge hm h4
  have hl2 := h2_legs m hm h4
  have hDt : M4A.Dist hm (fun _ => true) = minLen (Tail hm) := M4A.Dist_allOnes hm
  omega

/-- `h12` in exactly the binder shape `M4A.two_goal_law_of_legs12` consumes. -/
theorem hlegs :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (M4A.zState hm) ≤ minLen (Tail hm) :=
  fun m hm h4 => h12 m hm h4

/-! ### The same legs 1 + 2 as a CUT, which is the form `Shift.minLen_Tail_shift` consumes -/

/-- **THE CUT OF LEGS 1 + 2.**  Every solving plan from the all-ones state passes `0 1^(m-1)` at
a prefix of length at least `(m-1) + (m-2)`, and both the validity and the goal condition survive
on the suffix.  This is the hypothesis `hlegs` of `Strips11.Shift.minLen_Tail_shift` (with
`m = M + 2`), in the assembly's language. -/
theorem cut_legs12 (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m)))
    (hπ : (Tail hm).Solves π) :
    ∃ π₁ π₂, π = π₁ ++ π₂ ∧ (m - 1) + (m - 2) ≤ π₁.length ∧
      run (fun _ => true) π₁ = M4A.zState hm ∧
      (Tail hm).Valid (M4A.zState hm) π₂ ∧
      (∀ l ∈ (Tail hm).goal, (run (M4A.zState hm) π₂).Sat l) := by
  have hπS : (M4A.StartTask hm (fun _ => true)).Solves π := hπ
  obtain ⟨σ₁, σ₂, heq1, hrun1, hlen1⟩ := M4A.cross_sufZero hm h4 hπS
  have hsol2 : (M4A.StartTask hm (M4A.sufZero hm)).Solves σ₂ :=
    M4A.solves_suffix hm (by rw [← heq1]; exact hπS) hrun1
  obtain ⟨π₃, π₄, heq2, hrun2, hlen2⟩ := cut_sufZero m hm h4 σ₂ hsol2
  have hsol4 : (M4A.StartTask hm (M4A.zState hm)).Solves π₄ :=
    M4A.solves_suffix hm (by rw [← heq2]; exact hsol2) hrun2
  refine ⟨σ₁ ++ π₃, π₄, ?_, ?_, ?_, ?_, hsol4.2⟩
  · rw [heq1, heq2, List.append_assoc]
  · rw [List.length_append]; omega
  · rw [run_append', hrun1]; exact hrun2
  · exact valid_acts (T := T hm) (T' := Tail hm) (by rfl)
      ((M4A.StartTask_valid_iff hm (M4A.zState hm) (M4A.zState hm) π₄).mp hsol4.1)


/-- `Shift.zst M` is `M4A.zState` at `n = M + 2`. -/
theorem zst_eq_zState (M : ℕ) : Shift.zst M = M4A.zState (Shift.two_le_succ_succ M) := by
  funext i
  show (if i.val = 0 then false else true) = decide (i.val ≠ 0)
  by_cases h : i.val = 0
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

/-- **`hlegs` OF `Shift.minLen_Tail_shift`, DISCHARGED.**  For the `(M+2)`-instance, every solving
plan from the all-ones state splits at `zst M` with a prefix of length `>= 2*M + 1`, the suffix
carrying the validity and the goal.  This is exactly the hypothesis of
`Shift.minLen_Tail_shift` and of `Shift.tail_bound_step`, so legs 1 and 2 are no longer a
hypothesis anywhere below. -/
theorem hlegs_shift (M : ℕ) (hM : 2 ≤ M) :
    ∀ (π : List (Action (Fin (M + 2)))),
      (Tail (Shift.two_le_succ_succ M)).Valid (fun _ => true) π →
      (∀ l ∈ goalF (Shift.two_le_succ_succ M), (run (fun _ => true) π).Sat l) →
      ∃ (π₁ π₂ : List (Action (Fin (M + 2)))),
        π = π₁ ++ π₂ ∧ 2 * M + 1 ≤ π₁.length ∧
        (run (fun _ => true) π₁) = Shift.zst M ∧
        (Tail (Shift.two_le_succ_succ M)).Valid (Shift.zst M) π₂ ∧
        (∀ l ∈ goalF (Shift.two_le_succ_succ M), (run (Shift.zst M) π₂).Sat l) := by
  intro π hv hg
  obtain ⟨π₁, π₂, heq, hlen, hz, hv2, hg2⟩ :=
    cut_legs12 (M + 2) (Shift.two_le_succ_succ M) (by omega) π ⟨hv, hg⟩
  refine ⟨π₁, π₂, heq, by omega, ?_, ?_, ?_⟩
  · rw [hz, zst_eq_zState M]
  · rw [zst_eq_zState M]
    exact hv2
  · rw [zst_eq_zState M]
    exact hg2

/-- **THE INDUCTION STEP of the tail law, with legs 1 and 2 already discharged**: from the bound at
the `M`-instance, `(M+2)(M+1)/2 <= minLen (Tail (M+2))`.  Only the two base cases `M = 4, 5`
remain outside this file (that is the companion piece). -/
theorem tail_bound_step12 (M : ℕ) (hM : 2 ≤ M)
    (hIH : M * (M - 1) / 2 ≤ minLen (Tail hM)) :
    (M + 2) * (M + 1) / 2 ≤ minLen (Tail (Shift.two_le_succ_succ M)) :=
  Shift.tail_bound_step hM hIH (hlegs_shift M hM)

/-! ### What is left: leg 3, and only leg 3 -/

/-- **THE TWO-GOAL LAW**, with the *single* remaining hypothesis stated explicitly:
`h3 : (m-2)*(m-3)/2 <= Dist (zState m)` for every `m >= 4`.  Nothing else is assumed --
legs 1 and 2 are discharged here by `hlegs`. -/
theorem two_goal_law_of_leg3 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ M4A.Dist hm (M4A.zState hm)) :
    minLen (T hn) = n * (n + 1) / 2 :=
  M4A.two_goal_law_of_legs12 hn h4 hlegs h3

/-- **THE TAIL LAW** from leg 3 alone. -/
theorem tail_law_of_leg3 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ M4A.Dist hm (M4A.zState hm)) :
    minLen (Tail hn) = n * (n - 1) / 2 :=
  M4A.minLen_Tail_eq_of_legs12 hn h4 hlegs h3

#print axioms Strips11.M4H.sufZero_eq_Src
#print axioms Strips11.M4H.zState_eq_Tgt
#print axioms Strips11.M4H.cut_sufZero
#print axioms Strips11.M4H.h2_legs
#print axioms Strips11.M4H.h12
#print axioms Strips11.M4H.hlegs
#print axioms Strips11.M4H.cut_legs12
#print axioms Strips11.M4H.zst_eq_zState
#print axioms Strips11.M4H.hlegs_shift
#print axioms Strips11.M4H.tail_bound_step12
#print axioms Strips11.M4H.two_goal_law_of_leg3
#print axioms Strips11.M4H.tail_law_of_leg3

end M4H
end Strips11
