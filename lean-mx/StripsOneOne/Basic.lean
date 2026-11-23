import Strips.PlanningTask
import Mathlib.Data.Finset.Basic

/-!
# STRIPS-1-1: one literal precondition, one literal effect

A *literal* is a variable together with a polarity.  A STRIPS-1-1 action has exactly one literal
as precondition and exactly one literal as effect; both may be negative.  We give the semantics
directly on states (`STRIPS.State n = Set (Fin n)`, the set of true variables) and show that it
agrees with the general STRIPS semantics with negative preconditions (`Act.toAction`).
-/

namespace STRIPS.OneOne

/-- A literal: a variable and a polarity (`true` = the variable is true). -/
abbrev Lit (n : ℕ) := Fin n × Bool

namespace Lit

variable {n : ℕ}

/-- The variable of a literal. -/
abbrev var (l : Lit n) : Fin n := l.1

/-- The complementary literal (the *twin*). -/
def neg (l : Lit n) : Lit n := (l.1, !l.2)

@[simp] lemma neg_neg (l : Lit n) : l.neg.neg = l := by
  simp [neg]

@[simp] lemma neg_var (l : Lit n) : l.neg.var = l.var := rfl

lemma neg_ne (l : Lit n) : l.neg ≠ l := by
  rcases l with ⟨v, b⟩; cases b <;> simp [neg]

/-- Two literals with the same variable are equal or complementary. -/
lemma eq_or_eq_neg_of_var_eq {l l' : Lit n} (h : l.var = l'.var) : l' = l ∨ l' = l.neg := by
  rcases l with ⟨v, b⟩; rcases l' with ⟨v', b'⟩
  simp only [var] at h; subst h
  cases b <;> cases b' <;> simp [neg]

/-- A literal holds in a state. -/
def Holds (s : State n) (l : Lit n) : Prop := l.1 ∈ s ↔ l.2 = true

lemma holds_neg_iff {s : State n} {l : Lit n} : l.neg.Holds s ↔ ¬ l.Holds s := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Holds, neg]

end Lit

/-- The literals that hold in a state. -/
def lits {n : ℕ} (s : State n) : Set (Lit n) := { l | l.Holds s }

/-- A STRIPS-1-1 action `pre → eff`. -/
structure Act (n : ℕ) where
  /-- The precondition literal. -/
  pre : Lit n
  /-- The effect literal. -/
  eff : Lit n
  deriving DecidableEq

namespace Act

variable {n : ℕ}

/-- Applying an action: make the effect literal true. -/
def apply (a : Act n) (s : State n) : State n :=
  if a.eff.2 then insert a.eff.1 s else s \ {a.eff.1}

lemma eff_holds_apply (a : Act n) (s : State n) : a.eff.Holds (a.apply s) := by
  rcases a with ⟨p, ⟨v, b⟩⟩; cases b <;> simp [apply, Lit.Holds]

lemma holds_apply_of_var_ne {a : Act n} {s : State n} {l : Lit n} (h : l.var ≠ a.eff.var) :
    l.Holds (a.apply s) ↔ l.Holds s := by
  rcases a with ⟨p, ⟨v, b⟩⟩; rcases l with ⟨w, c⟩
  simp only [Lit.var] at h
  cases b <;> simp [apply, Lit.Holds, h]

/-- The corresponding general STRIPS action (with negative preconditions). -/
def toAction (a : Act n) : Action n where
  name := ""
  pre := if a.pre.2 then VarSet.ofList [a.pre.1] else ∅
  preNeg := if a.pre.2 then ∅ else VarSet.ofList [a.pre.1]
  add := if a.eff.2 then VarSet.ofList [a.eff.1] else ∅
  del := if a.eff.2 then ∅ else VarSet.ofList [a.eff.1]
  cost := 1

/-- The STRIPS-1-1 semantics agrees with the general STRIPS semantics. -/
theorem successor_toAction_iff (a : Act n) (s s' : State n) :
    Successor a.toAction s s' ↔ a.pre.Holds s ∧ s' = a.apply s := by
  rcases a with ⟨⟨v, b⟩, ⟨w, c⟩⟩
  cases b <;> cases c <;>
    simp [Successor, Applicable, toAction, apply, Lit.Holds, Set.subset_def,
      Set.ext_iff, SetLike.mem_coe] <;> grind

end Act

/-- A STRIPS-1-1 planning task.  The goal is a consistent set of literals (a partial state). -/
structure Task (n : ℕ) where
  /-- The actions. -/
  acts : Set (Act n)
  /-- The (total) initial state. -/
  init : State n
  /-- The goal literals. -/
  goal : Finset (Lit n)
  /-- The goal does not contain a literal together with its twin. -/
  goal_consistent : ∀ l ∈ goal, l.neg ∉ goal

namespace Task

variable {n : ℕ}

/-- `T.Exec s π s'`: the action sequence `π` is applicable in `s` and leads to `s'`. -/
inductive Exec (T : Task n) : State n → List (Act n) → State n → Prop
  | nil (s) : Exec T s [] s
  | cons {a s as s'} : a ∈ T.acts → a.pre.Holds s → Exec T (a.apply s) as s' → Exec T s (a :: as) s'

/-- A plan: a sequence of actions leading from the initial state to a state satisfying the goal. -/
def IsPlan (T : Task n) (π : List (Act n)) : Prop :=
  ∃ s, T.Exec T.init π s ∧ ∀ l ∈ T.goal, l.Holds s

end Task

end STRIPS.OneOne
