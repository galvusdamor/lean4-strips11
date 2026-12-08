/-
  COMMUTATION toolkit for the core cut-down (swarm smw3zfbu4, member m13).

  Two actions are INDEPENDENT when their precondition and effect variables are cross-disjoint
  (`Indep`).  Then: `set_comm` (setting two different variables commutes), `step_comm`,
  `sat_step_other` (a step leaves literals on other variables alone), `run_swap`, `valid_swap`,
  `solves_swap` -- adjacent independent steps may be swapped while preserving validity and the
  solution.

  This is the machinery behind the theorem of addendum 114: between two "boundary" steps (a
  precondition and effect in different SCCs of the literal digraph) every step has both literals in
  one SCC, so steps of different equivalence classes touch disjoint variables and are pairwise
  independent; regrouping a window by class turns each block into a walk in a 2^c* state space.
  The commutation lemmas here are machine-checked; the counting and the regrouping of addendum 114
  are prose plus a re-simulating verifier, and the window bound is the step still to formalise.
-/
import Strips11.Basic

namespace Strips11
namespace M13Core

variable {V : Type u} [DecidableEq V]

/-! ### Two writes to different variables commute -/

/-- Setting two distinct variables commutes. -/
theorem set_comm (s : State V) (l l' : Lit V) (h : l.var ≠ l'.var) :
    (s.set l).set l' = (s.set l').set l := by
  funext v
  simp only [State.set]
  by_cases h1 : v = l.var <;> by_cases h2 : v = l'.var
  · subst h1; exact absurd h2 h
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- Two steps whose effect variables differ commute. -/
theorem step_comm (s : State V) (a b : Action V) (h : a.eff.var ≠ b.eff.var) :
    step (step s a) b = step (step s b) a :=
  set_comm s a.eff b.eff h

/-- A step leaves the truth value of every literal on another variable alone. -/
theorem sat_step_other (s : State V) (a : Action V) (l : Lit V) (h : a.eff.var ≠ l.var) :
    (step s a).Sat l ↔ s.Sat l := by
  simp only [State.Sat, step, State.set]
  rw [if_neg (Ne.symm h)]

/-! ### Swapping two adjacent independent steps of a plan -/

/-- The step `a` is *independent* of `b`: neither reads nor writes the other's variables. -/
def Indep (a b : Action V) : Prop :=
  a.pre.var ≠ b.pre.var ∧ a.pre.var ≠ b.eff.var ∧
    a.eff.var ≠ b.pre.var ∧ a.eff.var ≠ b.eff.var

theorem indep_symm {a b : Action V} (h : Indep a b) : Indep b a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩

/-- Swapping two adjacent independent steps preserves the final state. -/
theorem run_swap (s : State V) (a b : Action V) (h : Indep a b) (t : List (Action V)) :
    run s (a :: b :: t) = run s (b :: a :: t) := by
  obtain ⟨-, -, -, h4⟩ := h
  simp only [run]
  rw [step_comm s a b h4]

/-- Swapping two adjacent independent steps preserves applicability: if the sequence `a ;; b`
is applicable then so is `b ;; a`. -/
theorem valid_swap (T : Task V) (s : State V) (a b : Action V) (h : Indep a b)
    (t : List (Action V)) :
    T.Valid s (a :: b :: t) → T.Valid s (b :: a :: t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro hv
  obtain ⟨ha, hpa, hb, hpb, hrest⟩ := hv
  have hb' : s.Sat b.pre := (sat_step_other s a b.pre h3).1 hpb
  have hpa' : (step s b).Sat a.pre := (sat_step_other s b a.pre h2.symm).2 hpa
  refine ⟨hb, hb', ha, hpa', ?_⟩
  rw [← step_comm s a b h4]
  exact hrest

/-- The same, for the goal: swapping preserves the reached state, so a solving plan stays solving. -/
theorem solves_swap (T : Task V) (a b : Action V) (h : Indep a b) (t : List (Action V))
    (hs : T.Solves (a :: b :: t)) : T.Solves (b :: a :: t) := by
  obtain ⟨hv, hg⟩ := hs
  refine ⟨valid_swap T T.init a b h t hv, ?_⟩
  intro l hl
  rw [← run_swap T.init a b h t]
  exact hg l hl

#print axioms set_comm
#print axioms step_comm
#print axioms run_swap
#print axioms valid_swap
#print axioms solves_swap

end M13Core
end Strips11
