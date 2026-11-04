/-
STRIPS-1-1: syntax and semantics.

A task has `n` Boolean variables.  A *literal* is a variable together with the value it
forces.  An *action* has exactly one precondition literal and exactly one effect literal;
both may be positive or negative.  Applying an action whose precondition holds sets the
effect literal's variable to the effect literal's value and leaves all other variables
alone.

This file is the base layer of the witness development: it fixes the objects whose
properties (short plans, small certificates) the rest of the development studies.
-/
import Mathlib

namespace Strips11

universe u

/-- A literal over the variable type `V`. -/
structure Lit (V : Type u) where
  /-- The variable the literal speaks about. -/
  var : V
  /-- The value the literal forces. -/
  val : Bool
  deriving DecidableEq, Repr, Fintype

namespace Lit

variable {V : Type u}

/-- The complementary literal. -/
def twin (l : Lit V) : Lit V := ⟨l.var, !l.val⟩

@[simp] theorem twin_var (l : Lit V) : (twin l).var = l.var := rfl

@[simp] theorem twin_val (l : Lit V) : (twin l).val = !l.val := rfl

@[simp] theorem twin_twin (l : Lit V) : twin (twin l) = l := by
  cases l with
  | mk v b => simp [twin]

theorem twin_inj {l₁ l₂ : Lit V} (h : twin l₁ = twin l₂) : l₁ = l₂ := by
  have := congrArg twin h
  simpa using this

theorem twin_ne (l : Lit V) : twin l ≠ l := by
  intro h
  have := congrArg Lit.val h
  simp [twin] at this

theorem ne_twin (l : Lit V) : l ≠ twin l := (twin_ne l).symm

end Lit

/-- A total state: a value for every variable. -/
abbrev State (V : Type u) := V → Bool

namespace State

variable {V : Type u} [DecidableEq V]

/-- The state `s` satisfies the literal `l`. -/
abbrev Sat (s : State V) (l : Lit V) : Prop := s l.var = l.val

/-- The state obtained by setting the literal's variable to the literal's value. -/
def set (s : State V) (l : Lit V) : State V := fun v => if v = l.var then l.val else s v

@[simp] theorem set_same (s : State V) (l : Lit V) : s.set l l.var = l.val := by
  simp [set]

theorem set_other (s : State V) (l : Lit V) {v : V} (h : v ≠ l.var) : s.set l v = s v := by
  simp [set, h]

theorem sat_set (s : State V) (l : Lit V) : (s.set l).Sat l := by
  simp [Sat]

theorem set_eq_self {s : State V} {l : Lit V} (h : s.Sat l) : s.set l = s := by
  funext v
  by_cases hv : v = l.var
  · subst hv
    simpa [set] using h.symm
  · simp [set, hv]

end State

/-- An action: one precondition literal, one effect literal. -/
structure Action (V : Type u) where
  /-- The precondition literal. -/
  pre : Lit V
  /-- The effect literal. -/
  eff : Lit V
  deriving DecidableEq, Repr

/-- One step: set the effect literal's variable. -/
def step {V : Type u} [DecidableEq V] (s : State V) (a : Action V) : State V :=
  s.set a.eff

/-- The state reached by running the action sequence from `s`.

Only used together with `Task.Valid`, which guarantees that every prefix is applicable. -/
def run {V : Type u} [DecidableEq V] : State V → List (Action V) → State V
  | s, [] => s
  | s, a :: t => run (step s a) t

/-- A STRIPS-1-1 task. -/
structure Task (V : Type u) where
  /-- The initial state (total). -/
  init : State V
  /-- The goal literals (a consistent, possibly partial, set). -/
  goal : Finset (Lit V)
  /-- The actions. -/
  acts : Finset (Action V)

namespace Task

variable {V : Type u} [DecidableEq V]

/-- The action sequence is applicable from `s` and uses only actions of the task. -/
def Valid (T : Task V) : State V → List (Action V) → Prop
  | _, [] => True
  | s, a :: t => a ∈ T.acts ∧ s.Sat a.pre ∧ Valid T (step s a) t

/-- The action sequence is a plan that solves the task. -/
def Solves (T : Task V) (π : List (Action V)) : Prop :=
  T.Valid T.init π ∧ ∀ l ∈ T.goal, (run T.init π).Sat l

/-- The task has a solution. -/
def Solvable (T : Task V) : Prop := ∃ π : List (Action V), T.Solves π

/-- A goal that holds in some state is consistent: it fixes at most one value per variable. -/
theorem goal_consistent {T : Task V} {s : State V}
    (hs : ∀ l ∈ T.goal, s.Sat l) :
    ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b' := by
  intro v b b' hb hb'
  have h1 : s.Sat ⟨v, b⟩ := hs _ hb
  have h2 : s.Sat ⟨v, b'⟩ := hs _ hb'
  simp only [State.Sat] at h1 h2
  rw [← h1, ← h2]

/-- A goal already true in the initial state needs no action. -/
theorem zero_plan_of_goal {T : Task V} (h : ∀ l ∈ T.goal, T.init.Sat l) :
    T.Solves [] := by
  refine ⟨trivial, ?_⟩
  simpa [run] using h

end Task

end Strips11
