/-
  **THE PARITY FLOOR OF `Strips11.ParityFloor` IS ATTAINED INSIDE THE GATING CLASS.**

  `Strips11.M3Floor.length_ge_four_n_sub` says: a no-op-free plan that writes every position at least
  three times has length at least `4n - displaced`.  This file shows the bound is EXACTLY ATTAINED by a
  legal plan of a `M8Ring.ClosedTrack` whose every edge carries the two flips (`u, b) -> (u+1, !b)`,
  which is the all-bijective / gating shape of addendum 255 -- the shape the open case of `c2` lives in.

  The witness: `n = 4`, the full flip ring, `init = (0,0,0,0)`, total goal `(0,1,1,1)` (`displaced = 3`).
  The plan `planL` (13 steps) writes the positions `0,3,0,2,1,3,0,2,1,3,0,2,1`, i.e. counts
  `[4,3,3,3]`, so every position is written at least three times, and `13 = 4*4 - 3`.

  CONSEQUENCE (the point of the file).  Any hypothetical sharper floor of the same shape
      NoOpFree s pi -> (forall v, 3 <= wcnt pi v) ->  4n - displaced s pi + c <= pi.length
  has `c = 0`: the parity floor has no slack, so it cannot be improved by any argument that uses only
  no-op-freeness and the write counts.  Enlarging the region `minLen < 4n - |delta|` of addendum 258
  therefore needs an input about SHORTEST plans (i.e. the chip conjecture), not better counting --
  in this very task the shortest plan has length 3 and writes position 0 zero times, while the sharp
  plan above has length 13, so the two phenomena are genuinely different.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ParityFloor

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Strips11

namespace M2Sharp

open M8Ring
open Witness

/-! ### The task: the full flip ring on `Fin 4` -/

/-- The eight actions: on every edge `u -> u+1` the two flips `(u,b) -> (u+1,!b)`. -/
def actL : List (Action (Fin 4)) :=
[
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, false⟩⟩]


/-- The initial state `(0,0,0,0)`. -/
def initS : State (Fin 4) := fun v =>
  match (v : ℕ) with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | _ => false

/-- The total goal `(0,1,1,1)`. -/
def goalL : List (Lit (Fin 4)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]

/-- **The witness task**: the full flip ring at `n = 4`. -/
def T : Task (Fin 4) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

theorem closedTrack : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [T, actL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h <;> subst h <;> decide
  · intro u
    fin_cases u
    · exact ⟨(⟨⟨0, false⟩, ⟨1, true⟩⟩ : Action (Fin 4)), by simp [T, actL], rfl⟩
    · exact ⟨(⟨⟨1, false⟩, ⟨2, true⟩⟩ : Action (Fin 4)), by simp [T, actL], rfl⟩
    · exact ⟨(⟨⟨2, false⟩, ⟨3, true⟩⟩ : Action (Fin 4)), by simp [T, actL], rfl⟩
    · exact ⟨(⟨⟨3, false⟩, ⟨0, true⟩⟩ : Action (Fin 4)), by simp [T, actL], rfl⟩

/-! ### The sharp plan: every position written at least three times -/

/-- The 13-step plan, writing the positions `0,3,0,2,1,3,0,2,1,3,0,2,1`. -/
def planL : List (Action (Fin 4)) :=
[
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩]


/-- The shortest plan of the task, 3 steps. -/
def shortL : List (Action (Fin 4)) :=
[
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩]

theorem plan_valid : T.Valid T.init planL :=
  (validB_eq_true_iff T.init planL).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init planL).Sat l := by decide

theorem plan_solves : T.Solves planL := ⟨plan_valid, plan_goal⟩

theorem plan_len : planL.length = 13 := by decide

theorem plan_wcnt : ∀ v : Fin 4, 3 ≤ M7Profile.wcnt planL v := by decide

theorem plan_displaced : M3Floor.displaced T.init planL = 3 := by decide

/-- `NoOpFree` is a `Bool` test here, so that `decide` can check it. -/
def nfB : State (Fin 4) → List (Action (Fin 4)) → Bool
  | _, [] => true
  | s, a :: t => (s.Sat a.eff == false) && nfB (step s a) t

theorem nfB_spec {s : State (Fin 4)} {pi : List (Action (Fin 4))} (h : nfB s pi = true) :
    NoOpFree s pi := by
  induction pi generalizing s with
  | nil =>
      intro p1 p2 a hdec
      simp at hdec
  | cons a t ih =>
      simp only [nfB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have h1' : ¬ s.Sat a.eff := by simpa using h1
      intro p1 p2 b hdec
      match p1 with
      | [] => cases hdec; exact h1'
      | c :: l => cases hdec; exact ih h2 l p2 b rfl

theorem plan_noopfree : NoOpFree T.init planL := nfB_spec (by decide)

/-! ### The obstruction -/

/-- **THE FLOOR IS ATTAINED.**  A closed track of the gating shape carries a legal, no-op-free plan
that writes every position at least three times and has length exactly `4n - displaced`. -/
theorem floor_sharp :
    ∃ (T : Task (Fin 4)) (pi : List (Action (Fin 4))),
      ClosedTrack T ∧ T.Solves pi ∧ NoOpFree T.init pi ∧
        (∀ v : Fin 4, 3 ≤ M7Profile.wcnt pi v) ∧
        pi.length = 4 * 4 - M3Floor.displaced T.init pi :=
  ⟨T, planL, closedTrack, plan_solves, plan_noopfree, plan_wcnt, by
    rw [plan_len, plan_displaced]⟩

/-- **NO SLACK.**  No floor of the same shape with a positive additive constant `c` is valid, even
restricted to legal plans of closed tracks. -/
theorem no_uniform_slack (c : ℕ)
    (h : ∀ (T : Task (Fin 4)) (pi : List (Action (Fin 4))), ClosedTrack T → T.Solves pi →
      NoOpFree T.init pi → (∀ v : Fin 4, 3 ≤ M7Profile.wcnt pi v) →
      4 * 4 - M3Floor.displaced T.init pi + c ≤ pi.length) : c = 0 := by
  have hT := h T planL closedTrack plan_solves plan_noopfree plan_wcnt
  rw [plan_len, plan_displaced] at hT
  omega

theorem short_valid : T.Valid T.init shortL :=
  (validB_eq_true_iff T.init shortL).1 (by decide)

theorem short_goal : ∀ l ∈ T.goal, (run T.init shortL).Sat l := by decide

theorem short_solves : T.Solves shortL := ⟨short_valid, short_goal⟩

theorem short_len : shortL.length = 3 := by decide

/-- The same task's shortest plan is far shorter and leaves position `0` untouched: the sharp plan
above is not shortest, so the obstruction is about counting, not about optimality. -/
theorem minLen_le_three : minLen T ≤ 3 :=
  Witness.minLen_le short_solves

theorem short_wcnt_zero : M7Profile.wcnt shortL (0 : Fin 4) = 0 := by decide


/-- The exact write counts of the sharp plan: `[4,3,3,3]`. -/
theorem plan_wcnt_explicit :
    M7Profile.wcnt planL (0 : Fin 4) = 4 ∧ M7Profile.wcnt planL (1 : Fin 4) = 3 ∧
      M7Profile.wcnt planL (2 : Fin 4) = 3 ∧ M7Profile.wcnt planL (3 : Fin 4) = 3 := by decide

/-- The sharp plan is not a shortest plan: the task's shortest plan has length three. -/
theorem sharp_not_shortest : minLen T < planL.length := by
  have h : minLen T ≤ 3 := Witness.minLen_le short_solves
  rw [plan_len]; omega

end M2Sharp

end Strips11

#print axioms Strips11.M2Sharp.closedTrack
#print axioms Strips11.M2Sharp.floor_sharp
#print axioms Strips11.M2Sharp.no_uniform_slack
#print axioms Strips11.M2Sharp.minLen_le_three
#print axioms Strips11.M2Sharp.plan_wcnt_explicit
#print axioms Strips11.M2Sharp.sharp_not_shortest
