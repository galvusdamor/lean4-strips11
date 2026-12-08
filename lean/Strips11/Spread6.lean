/-
  **`minLen` IS NOT A FUNCTION OF `(D, goal, init)`** — licence multiplicities move it by a linear
  factor at fixed `D` (swarm smw55kcow, member m6; addendum 169).

      minLen_not_function_of_D :  there is NO f with  minLen T = f (D T) T.goal T.init
      licence_spread           :  the witness pair
      ringT5_minLen            :  the closed ring shape at n = 6 has minLen = 15   (M7Ring.ringT_minLen)
      satT_minLen_le           :  the SATURATED-licence task on the same shape has minLen <= 6

  Same `D`-edge set, same alternating total goal, same `init = 0^6`; the difference is how many actions
  realise each edge (2 vs 4).  So `minLen` is not determined by `D`-structure, and the spread is
  `Theta(n)` in the ratio on the general ring shape.

  WHAT THIS DOES AND DOES NOT KILL.  It kills any SHARP LOWER BOUND or EXACT CHARACTERISATION whose only
  task input is `D`-structure (variable rank, defect edge set, condensation class sizes, chain counts).
  It does NOT touch upper bounds: `ACap.minLen_le_tri_of_acyclic` has a rank hypothesis from `D` and
  concludes an upper bound valid for every task with that `D` — upper bounds aggregate over licences.
  Nor does it weaken `SCCReduction.polyPlans_iff_shortRunBound`, which quantifies over shortest plans of
  the TASK, not over `D`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE RING'S D-SHAPE DOES NOT DETERMINE `minLen`: LICENCE STRUCTURE DOES.
  (swarm smw55kcow, member m6, direction "invariant determinacy")

  On the *closed copy ring* shape (the shape of `M7Ring.ringT`, where the sharp constant `1/2` is
  attained) two tasks on the same `n = 6` variables have

    * the same D-edge set      (read variable -> written variable),
    * the same goal            (the alternating total goal of `ringT 5`),
    * the same initial state   (`0^6`),

  and yet `minLen = 15` for one and `minLen <= 6` for the other.  The second task is the *saturated*
  licence set: every pair of values on the same D-edge is licensed.  Hence

    minLen is NOT a function of (D-edges, goal, init):  no bound read off the D-digraph (a variable
    rank, a condensation class, a class size, a chain count) can be sharp -- the sharp object is the
    D-shape *maximum*, i.e. the licence multiplicities matter, by a factor `Theta(n)` already here.

  Both numbers are machine-checked: `15` from the tree's all-`n` ring law
  (`M7Ring.ringT_minLen`), and `6` from an explicit 6-step plan checked by the tree's executable
  plan checker (`ACSplit.solvesB`).  The plan writes the variables in the order `0,1,...,5`, each
  guard being the value written one step earlier (`j = 0` reads `var 5 = false`, true initially and
  not yet written); the saturated licences are exactly what make each step available.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.RingT
import Strips11.ACSplit

namespace Strips11
namespace Spread6

open Strips11.Witness

/-- The D-digraph of a task, as a finite set of pairs `(read variable, written variable)`. -/
def DEdges {m : ℕ} (T : Task (Fin m)) : Finset (Fin m × Fin m) :=
  T.acts.image (fun a => (a.pre.var, a.eff.var))

/-! ### The saturated ring task -/

/-- The alternating total goal of `ringT 5`. -/
def satGoal : Finset (Lit (Fin 6)) :=
  {(⟨0, true⟩ : Lit (Fin 6)), ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, false⟩}

/-- Every licence on the ring shape: `(pred j = b) -> (j := c)` for all `b, c`. -/
def satActs : Finset (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩
].toFinset

/-- The saturated ring task: same variables, same initial state, same goal as `ringT 5`. -/
def satT : Task (Fin 6) where
  init := fun _ => false
  goal := satGoal
  acts := satActs

/-- The solving plan: set the variables in the order `0,1,2,3,4,5`, each guard read off the value
written one step earlier (for `j = 0` the guard `var 5 = false` is TRUE initially and unwritten). -/
def satPlan : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩
]

theorem satT_goal_eq : satT.goal = (M7Ring.ringT 5).goal := by decide

theorem satT_D_eq : DEdges satT = DEdges (M7Ring.ringT 5) := by decide

theorem satT_init_eq : satT.init = (M7Ring.ringT 5).init := rfl

/-- The plan solves the saturated task; `ACSplit.solvesB` is the tree's executable plan checker. -/
theorem satT_solves : satT.Solves satPlan := by
  rw [← ACSplit.solvesB_iff]
  decide

/-- **The saturated ring is solvable in 6 steps.** -/
theorem satT_minLen_le : minLen satT ≤ 6 := by
  have h := minLen_le satT_solves
  simpa [satPlan] using h

/-- The tree's all-`n` ring law at `L = 5`: `2 * minLen = 5 * 6`. -/
theorem ringT5_minLen : minLen (M7Ring.ringT 5) = 15 := by
  have h := M7Ring.ringT_minLen 5
  omega

/-- **THE SPREAD.** Two tasks with the same D-edge set, the same goal and the same initial state,
whose shortest plans differ by a factor `2.5`. -/
theorem licence_spread :
    ∃ T₁ T₂ : Task (Fin 6), DEdges T₁ = DEdges T₂ ∧ T₁.goal = T₂.goal ∧
      T₁.init = T₂.init ∧ minLen T₁ = 15 ∧ minLen T₂ ≤ 6 :=
  ⟨M7Ring.ringT 5, satT, satT_D_eq.symm, satT_goal_eq.symm, satT_init_eq.symm,
    ringT5_minLen, satT_minLen_le⟩

/-- **NO-GO.** `minLen` is not a function of the D-digraph, the goal and the initial state.  So every
bound whose only task-dependent input is D-structure -- a variable rank, the condensation and its
class sizes, a chain count -- is necessarily a bound on the D-shape *maximum*, never on `minLen`. -/
theorem minLen_not_function_of_D :
    ¬ ∃ f : Finset (Fin 6 × Fin 6) → Finset (Lit (Fin 6)) → State (Fin 6) → ℕ,
        ∀ T : Task (Fin 6), minLen T = f (DEdges T) T.goal T.init := by
  rintro ⟨f, hf⟩
  have h1 : minLen (M7Ring.ringT 5) =
      f (DEdges (M7Ring.ringT 5)) (M7Ring.ringT 5).goal (M7Ring.ringT 5).init := hf _
  have h2 : minLen satT = f (DEdges (M7Ring.ringT 5)) (M7Ring.ringT 5).goal
      (M7Ring.ringT 5).init := by
    rw [hf satT, satT_D_eq, satT_goal_eq, satT_init_eq]
  have h3 : minLen satT = minLen (M7Ring.ringT 5) := h2.trans h1.symm
  have h4 := satT_minLen_le
  rw [h3, ringT5_minLen] at h4
  omega

#print axioms licence_spread
#print axioms minLen_not_function_of_D
#print axioms satT_minLen_le
#print axioms ringT5_minLen

end Spread6
end Strips11
