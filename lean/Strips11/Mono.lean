/-
  Value conservation preserves a monochromatic state, so chain/cascade certificates are VACUOUS on the value-conserving class (swarm smw5haei1 m10; addendum 178).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  VALUE CONSERVATION CANNOT CREATE A COLOUR (swarm smw5haei1, member m10, direction d6).

  The value-conserving class is `{T : every action has a.eff.val = a.pre.val}` -- the class of
  `Copy6`, the class that kills the cascade cap `ChainCount.chain_bound_cap`.

  THE THEOREM.  A monochromatic state (all variables equal) is invariant under a value-conserving
  task.  Hence such a task is either unsolvable or already solved: `minLen T = 0`.

  WHY IT MATTERS for the invariant hunt.  Every copy chain / cascade certificate (`ChainCount`) needs
  an initial state that AGREES along the chain and a goal that SEPARATES it; a value-conserving task
  with a monochromatic initial state can never carry one, so the whole chain mechanism is vacuous on
  that half of the class.  Equivalently: a value-conserving instance that does ANY work must start
  with both colours present, and all of its cost is the ROUTING of the colours it starts with.  That
  is the structural reason the extremal value-conserving instances (`VCP7.lean`, `VCP8.lean`) are
  outside the reach of every pair/chain bound while still having minLen 30 and 39.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.SCCReduction

namespace Strips11
namespace M10Mono

open Witness

variable {n : ℕ}

/-- A monochromatic state: every variable carries the same value. -/
def Mono (s : State (Fin n)) : Prop := ∃ b : Bool, ∀ v, s v = b

/-- **Value preservation keeps a monochromatic state monochromatic.** -/
theorem mono_step {T : Task (Fin n)} (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val)
    {s : State (Fin n)} {b : Bool} (hs : ∀ v, s v = b) {a : Action (Fin n)}
    (ha : a ∈ T.acts) (hp : s.Sat a.pre) : ∀ v, step s a v = b := by
  intro v
  by_cases hv : v = a.eff.var
  · subst hv
    have h1 : step s a a.eff.var = a.eff.val := State.set_same s a.eff
    have h2 : a.eff.val = a.pre.val := hV a ha
    have h3 : s a.pre.var = b := hs a.pre.var
    have h4 : s a.pre.var = a.pre.val := hp
    rw [h1, h2, ← h4]
    exact h3
  · have h1 : step s a v = s v := State.set_other s a.eff hv
    rw [h1]
    exact hs v

/-- The same value survives every valid plan. -/
theorem mono_run {T : Task (Fin n)} (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val) :
    ∀ (s : State (Fin n)) (b : Bool), (∀ v, s v = b) → ∀ π : List (Action (Fin n)),
      T.Valid s π → ∀ v, run s π v = b
  | _, b, hs, [], _ => fun v => hs v
  | s, b, hs, a :: t, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hs' : ∀ v, step s a v = b := mono_step hV hs ha hp
      exact mono_run hV (step s a) b hs' t ht

/-- **A value-conserving task with a monochromatic initial state is either unsolvable or already
solved**: no colour can be created, so the reachable states are all equal to the initial one. -/
theorem minLen_eq_zero_of_mono {T : Task (Fin n)} (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val)
    {b : Bool} (hs : ∀ v, T.init v = b) (hsol : T.Solvable) : minLen T = 0 := by
  obtain ⟨π, hπ, _⟩ := minLen_spec hsol
  have hrun : ∀ v, run T.init π v = b := mono_run hV T.init b hs π hπ.1
  have hgoals : ∀ l ∈ T.goal, T.init.Sat l := by
    intro l hl
    have h1 : run T.init π l.var = l.val := hπ.2 l hl
    have h2 : run T.init π l.var = b := hrun l.var
    have h3 : T.init l.var = b := hs l.var
    show T.init l.var = l.val
    rw [h3, ← h2, h1]
  have hle : minLen T ≤ 0 := by
    have h := minLen_le (T := T) (Task.zero_plan_of_goal hgoals)
    simpa using h
  omega

/-- Contrapositive form: a value-conserving task that needs at least one step must start with both
colours present. -/
theorem two_colours_of {T : Task (Fin n)} (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val)
    (hsol : T.Solvable) (hpos : 0 < minLen T) :
    (∃ v, T.init v = true) ∧ (∃ v, T.init v = false) := by
  constructor
  · by_contra h
    have hnone : ∀ v : Fin n, T.init v = false := by
      intro v
      cases hb : T.init v with
      | false => rfl
      | true => exact absurd ⟨v, hb⟩ h
    have := minLen_eq_zero_of_mono hV (b := false) hnone hsol
    omega
  · by_contra h
    have hnone : ∀ v : Fin n, T.init v = true := by
      intro v
      cases hb : T.init v with
      | true => rfl
      | false => exact absurd ⟨v, hb⟩ h
    have := minLen_eq_zero_of_mono hV (b := true) hnone hsol
    omega

#print axioms Strips11.M10Mono.minLen_eq_zero_of_mono
#print axioms Strips11.M10Mono.two_colours_of

end M10Mono
end Strips11
