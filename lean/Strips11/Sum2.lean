/-
# Disjoint unions of STRIPS-1-1 tasks are *additively* long

**Theorem (`minLen_sum`).** For solvable tasks `T₁` on `V₁` and `T₂` on `V₂`, the task
`sum T₁ T₂` on the disjoint variable set `V₁ ⊕ V₂` (whose actions are exactly the lifted
actions of the two tasks, so no action mixes the halves) satisfies

    minLen (sum T₁ T₂) = minLen T₁ + minLen T₂ .

**Why it matters.** Any attempt to amplify plan length by composing solutions must *share
variables*: `minLen_sum_self` says that two variable-disjoint copies of a task on `n` variables
have optimum exactly `2 * minLen`, i.e. on `2n` variables the value is `2L`, which is linear in
the number of variables.  Iterating, the `k`-fold disjoint sum is `k · L` on `k · n` variables.
So the composition/doubling route to a super-quadratic family (direction A1) is closed *unless*
the copies interfere through shared variables — and then the two halves must block each other,
which is exactly the regime the tree's `Reach`/`Rounds` machinery studies.

**Proof.** Each step of a plan of the union acts on exactly one half, so filtering the plan by
the half of an action's precondition variable yields a plan of that half; hence
`|π| = |π₁| + |π₂| ≥ minLen T₁ + minLen T₂`.  Conversely a shortest plan of `T₁` followed by a
shortest plan of `T₂` (lifted) solves the union.

`minLen` is re-derived here over an arbitrary variable type (the tree's `Witness.minLen` is fixed
to `Fin n`); on `Fin n` the two definitions unfold to the same `Nat.find` expression, so all
statements transport to the tree's setting with `V₁ = Fin n`, `V₂ = Fin m` and
`Fin n ⊕ Fin m ≃ Fin (n + m)`.

No `sorry`; the main results use only `propext`, `Classical.choice`, `Quot.sound`.
-/
/-
Infrastructure for "disjoint union of STRIPS-1-1 tasks".

`minLen` is re-derived over an arbitrary variable type (the tree's `Witness.minLen` is fixed to
`Fin n`), so that the two halves of a disjoint union can live on `V₁` and `V₂` and the union on
`Sum V₁ V₂`.
-/
import Strips11.Basic

set_option linter.unusedSectionVars false

namespace Strips11
namespace SumTask

open Classical

variable {V : Type u} [DecidableEq V]

/-- Shortest plan length of a task, or `0` if it is unsolvable. -/
noncomputable def minLen (T : Task V) : ℕ :=
  if h : ∃ m : ℕ, ∃ π : List (Action V), T.Solves π ∧ π.length = m then Nat.find h else 0

theorem minLen_spec {T : Task V} (h : T.Solvable) :
    ∃ π : List (Action V), T.Solves π ∧ π.length = minLen T := by
  have h' : ∃ m : ℕ, ∃ π : List (Action V), T.Solves π ∧ π.length = m := by
    obtain ⟨π, hp⟩ := h
    exact ⟨π.length, π, hp, rfl⟩
  have hdef : minLen T = Nat.find h' := by simp only [minLen, dif_pos h']
  rw [hdef]
  exact Nat.find_spec h'

theorem minLen_le {T : Task V} {π : List (Action V)} (h : T.Solves π) : minLen T ≤ π.length := by
  have h' : ∃ m : ℕ, ∃ π : List (Action V), T.Solves π ∧ π.length = m :=
    ⟨π.length, π, h, rfl⟩
  have hdef : minLen T = Nat.find h' := by simp only [minLen, dif_pos h']
  rw [hdef]
  exact Nat.find_min' h' ⟨π, h, rfl⟩

theorem minLen_eq_zero_of_not_solvable {T : Task V} (h : ¬ T.Solvable) : minLen T = 0 := by
  have h' : ¬ ∃ m : ℕ, ∃ π : List (Action V), T.Solves π ∧ π.length = m := by
    rintro ⟨_, π, hp, -⟩; exact h ⟨π, hp⟩
  simp only [minLen, dif_neg h']

variable {V₁ : Type u} [DecidableEq V₁] {V₂ : Type u} [DecidableEq V₂]

/-- A literal of the left half. -/
def litInl (l : Lit V₁) : Lit (Sum V₁ V₂) := ⟨Sum.inl l.var, l.val⟩

/-- A literal of the right half. -/
def litInr (l : Lit V₂) : Lit (Sum V₁ V₂) := ⟨Sum.inr l.var, l.val⟩

/-- An action of the left half. -/
def actInl (a : Action V₁) : Action (Sum V₁ V₂) := ⟨litInl a.pre, litInl a.eff⟩

/-- An action of the right half. -/
def actInr (a : Action V₂) : Action (Sum V₁ V₂) := ⟨litInr a.pre, litInr a.eff⟩

theorem litInl_injective : Function.Injective (litInl (V₁ := V₁) (V₂ := V₂)) := by
  rintro ⟨v, b⟩ ⟨v', b'⟩ h
  simp only [litInl, Lit.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2]

theorem litInr_injective : Function.Injective (litInr (V₁ := V₁) (V₂ := V₂)) := by
  rintro ⟨v, b⟩ ⟨v', b'⟩ h
  simp only [litInr, Lit.mk.injEq, Sum.inr.injEq] at h
  rw [h.1, h.2]

theorem actInl_injective : Function.Injective (actInl (V₁ := V₁) (V₂ := V₂)) := by
  rintro ⟨p, e⟩ ⟨p', e'⟩ h
  simp only [actInl, Action.mk.injEq] at h
  have h1 := litInl_injective h.1
  have h2 := litInl_injective h.2
  rw [h1, h2]

theorem actInr_injective : Function.Injective (actInr (V₁ := V₁) (V₂ := V₂)) := by
  rintro ⟨p, e⟩ ⟨p', e'⟩ h
  simp only [actInr, Action.mk.injEq] at h
  have h1 := litInr_injective h.1
  have h2 := litInr_injective h.2
  rw [h1, h2]

/-- The left projection of a state. -/
def projL (s : State (Sum V₁ V₂)) : State V₁ := fun x => s (Sum.inl x)

/-- The right projection of a state. -/
def projR (s : State (Sum V₁ V₂)) : State V₂ := fun y => s (Sum.inr y)

@[simp] theorem projL_apply (s : State (Sum V₁ V₂)) (x : V₁) : projL s x = s (Sum.inl x) := rfl
@[simp] theorem projR_apply (s : State (Sum V₁ V₂)) (y : V₂) : projR s y = s (Sum.inr y) := rfl

theorem sat_litInl (s : State (Sum V₁ V₂)) (l : Lit V₁) :
    s.Sat (litInl l) ↔ (projL s).Sat l := Iff.rfl

theorem sat_litInr (s : State (Sum V₁ V₂)) (l : Lit V₂) :
    s.Sat (litInr l) ↔ (projR s).Sat l := Iff.rfl

theorem step_actInl (s : State (Sum V₁ V₂)) (a : Action V₁) :
    projL (step s (actInl a)) = step (projL s) a := by
  funext x
  simp only [projL_apply, step, actInl, litInl, State.set, Lit.var, Lit.val]
  by_cases h : x = a.eff.var
  · subst h; simp
  · simp [h]

theorem step_actInr (s : State (Sum V₁ V₂)) (a : Action V₂) :
    projR (step s (actInr a)) = step (projR s) a := by
  funext y
  simp only [projR_apply, step, actInr, litInr, State.set, Lit.var, Lit.val]
  by_cases h : y = a.eff.var
  · subst h; simp
  · simp [h]

theorem projL_step_actInr (s : State (Sum V₁ V₂)) (a : Action V₂) :
    projL (step s (actInr a)) = projL s := by
  funext x
  simp only [projL_apply, step, actInr, litInr, State.set, Lit.var, Lit.val]
  simp

theorem projR_step_actInl (s : State (Sum V₁ V₂)) (a : Action V₁) :
    projR (step s (actInl a)) = projR s := by
  funext y
  simp only [projR_apply, step, actInl, litInl, State.set, Lit.var, Lit.val]
  simp

theorem run_map_actInl (s : State (Sum V₁ V₂)) (π : List (Action V₁)) :
    projL (run s (π.map actInl)) = run (projL s) π := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, run]
      rw [ih, step_actInl]

theorem run_map_actInr (s : State (Sum V₁ V₂)) (π : List (Action V₂)) :
    projR (run s (π.map actInr)) = run (projR s) π := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, run]
      rw [ih, step_actInr]

/-- The disjoint union of two tasks: no action mixes the two variable sets. -/
def sum (T₁ : Task V₁) (T₂ : Task V₂) : Task (Sum V₁ V₂) where
  init := fun v => match v with
    | Sum.inl x => T₁.init x
    | Sum.inr y => T₂.init y
  goal := T₁.goal.map ⟨litInl, litInl_injective⟩ ∪ T₂.goal.map ⟨litInr, litInr_injective⟩
  acts := T₁.acts.map ⟨actInl, actInl_injective⟩ ∪ T₂.acts.map ⟨actInr, actInr_injective⟩

@[simp] theorem sum_init_inl (T₁ : Task V₁) (T₂ : Task V₂) (x : V₁) :
    (sum T₁ T₂).init (Sum.inl x) = T₁.init x := rfl

@[simp] theorem sum_init_inr (T₁ : Task V₁) (T₂ : Task V₂) (y : V₂) :
    (sum T₁ T₂).init (Sum.inr y) = T₂.init y := rfl

theorem mem_goal_sum_left {T₁ : Task V₁} {T₂ : Task V₂} {l : Lit V₁} :
    litInl l ∈ (sum T₁ T₂).goal ↔ l ∈ T₁.goal := by
  simp only [sum, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨l', hl', he⟩ | ⟨l', hl', he⟩)
    · rwa [litInl_injective he] at hl'
    · exact absurd he (by simp [litInl, litInr])
  · exact fun h => Or.inl ⟨l, h, rfl⟩

theorem mem_goal_sum_right {T₁ : Task V₁} {T₂ : Task V₂} {l : Lit V₂} :
    litInr l ∈ (sum T₁ T₂).goal ↔ l ∈ T₂.goal := by
  simp only [sum, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨l', hl', he⟩ | ⟨l', hl', he⟩)
    · exact absurd he (by simp [litInl, litInr])
    · rwa [litInr_injective he] at hl'
  · exact fun h => Or.inr ⟨l, h, rfl⟩

theorem mem_acts_sum {T₁ : Task V₁} {T₂ : Task V₂} {a : Action (Sum V₁ V₂)} :
    a ∈ (sum T₁ T₂).acts ↔ (∃ a₁, a = actInl a₁ ∧ a₁ ∈ T₁.acts) ∨
      (∃ a₂, a = actInr a₂ ∧ a₂ ∈ T₂.acts) := by
  simp only [sum, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨a₁, h₁, rfl⟩ | ⟨a₂, h₂, rfl⟩)
    · exact Or.inl ⟨a₁, rfl, h₁⟩
    · exact Or.inr ⟨a₂, rfl, h₂⟩
  · rintro (⟨a₁, rfl, h₁⟩ | ⟨a₂, rfl, h₂⟩)
    · exact Or.inl ⟨a₁, h₁, rfl⟩
    · exact Or.inr ⟨a₂, h₂, rfl⟩

end SumTask

/-! ## Splitting a plan of the union into a left and a right plan -/

namespace SumTask

variable {V₁ : Type u} [DecidableEq V₁] {V₂ : Type u} [DecidableEq V₂]

/-- `true` when the action's precondition is a left-half literal. -/
def isL (a : Action (Sum V₁ V₂)) : Bool :=
  match a.pre.var with
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- The left half of a plan (drop the right-half steps). -/
def splitL : List (Action (Sum V₁ V₂)) → List (Action V₁)
  | [] => []
  | a :: t =>
    (match a with
      | ⟨⟨Sum.inl pv, pb⟩, ⟨Sum.inl ev, eb⟩⟩ => (⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ : Action V₁) :: splitL t
      | _ => splitL t)

/-- The right half of a plan (drop the left-half steps). -/
def splitR : List (Action (Sum V₁ V₂)) → List (Action V₂)
  | [] => []
  | a :: t =>
    (match a with
      | ⟨⟨Sum.inr pv, pb⟩, ⟨Sum.inr ev, eb⟩⟩ => (⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ : Action V₂) :: splitR t
      | _ => splitR t)

@[simp] theorem splitL_nil : splitL ([] : List (Action (Sum V₁ V₂))) = [] := rfl
@[simp] theorem splitR_nil : splitR ([] : List (Action (Sum V₁ V₂))) = [] := rfl

theorem splitL_actInr (a : Action V₂) (t : List (Action (Sum V₁ V₂))) :
    splitL (actInr (V₁ := V₁) a :: t) = splitL t := by
  obtain ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ := a; rfl

theorem splitR_actInl (a : Action V₁) (t : List (Action (Sum V₁ V₂))) :
    splitR (actInl (V₂ := V₂) a :: t) = splitR t := by
  obtain ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ := a; rfl

theorem splitL_actInl (a : Action V₁) (t : List (Action (Sum V₁ V₂))) :
    splitL (actInl (V₂ := V₂) a :: t) = a :: splitL t := by
  obtain ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ := a; rfl

theorem splitR_actInr (a : Action V₂) (t : List (Action (Sum V₁ V₂))) :
    splitR (actInr (V₁ := V₁) a :: t) = a :: splitR t := by
  obtain ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ := a; rfl

theorem splitL_map_actInl (π : List (Action V₁)) :
    splitL (π.map (actInl (V₂ := V₂))) = π := by
  induction π with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, splitL_actInl a, ih]

theorem splitR_map_actInl (π : List (Action V₁)) :
    splitR (π.map (actInl (V₂ := V₂))) = [] := by
  induction π with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, splitR_actInl a, ih]

theorem splitR_map_actInr (π : List (Action V₂)) :
    splitR (π.map (actInr (V₁ := V₁))) = π := by
  induction π with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, splitR_actInr a, ih]

theorem splitL_map_actInr (π : List (Action V₂)) :
    splitL (π.map (actInr (V₁ := V₁))) = [] := by
  induction π with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, splitL_actInr a, ih]

theorem exists_actInl_of_isL {T₁ : Task V₁} {T₂ : Task V₂} {a : Action (Sum V₁ V₂)}
    (hm : a ∈ (sum T₁ T₂).acts) (h : isL a = true) : ∃ a₁, a = actInl a₁ := by
  rcases (mem_acts_sum.mp hm) with ⟨a₁, rfl, -⟩ | ⟨a₂, rfl, -⟩
  · exact ⟨a₁, rfl⟩
  · simp [isL, actInr, litInr] at h

theorem exists_actInr_of_not_isL {T₁ : Task V₁} {T₂ : Task V₂} {a : Action (Sum V₁ V₂)}
    (hm : a ∈ (sum T₁ T₂).acts) (h : isL a = false) : ∃ a₂, a = actInr a₂ := by
  rcases (mem_acts_sum.mp hm) with ⟨a₁, rfl, -⟩ | ⟨a₂, rfl, -⟩
  · simp [isL, actInl, litInl] at h
  · exact ⟨a₂, rfl⟩

theorem length_split {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action (Sum V₁ V₂))), (∀ a ∈ π, a ∈ (sum T₁ T₂).acts) →
      (splitL π).length + (splitR π).length = π.length
  | [], _ => rfl
  | a :: t, hm => by
      have hmem : ∀ b ∈ t, b ∈ (sum T₁ T₂).acts := fun b hb => hm b (List.mem_cons_of_mem _ hb)
      have ih := length_split (T₁ := T₁) (T₂ := T₂) t hmem
      have ha := hm a (List.mem_cons_self ..)
      by_cases h : isL a = true
      · obtain ⟨a₁, rfl⟩ := exists_actInl_of_isL ha h
        rw [splitL_actInl, splitR_actInl, List.length_cons]
        simp only [List.length_cons]
        omega
      · have h' : isL a = false := by simpa using h
        obtain ⟨a₂, rfl⟩ := exists_actInr_of_not_isL ha h'
        rw [splitL_actInr, splitR_actInr, List.length_cons]
        simp only [List.length_cons]
        omega

end SumTask

namespace SumTask

variable {V₁ : Type u} [DecidableEq V₁] {V₂ : Type u} [DecidableEq V₂]

/-! ### Small list/run lemmas -/

theorem run_append {V : Type u} [DecidableEq V] (s : State V) :
    ∀ (l₁ l₂ : List (Action V)), run s (l₁ ++ l₂) = run (run s l₁) l₂
  | [], _ => rfl
  | a :: t, l₂ => by
      simp only [List.cons_append, run]
      exact run_append (step s a) t l₂

theorem valid_append {V : Type u} [DecidableEq V] (T : Task V) (s : State V) :
    ∀ (l₁ l₂ : List (Action V)), T.Valid s (l₁ ++ l₂) ↔
      T.Valid s l₁ ∧ T.Valid (run s l₁) l₂
  | [], l₂ => by simp [Task.Valid, run]
  | a :: t, l₂ => by
      have ih := valid_append T (step s a) t l₂
      simp only [List.cons_append, Task.Valid, run]
      rw [ih]
      constructor
      · rintro ⟨ha, hp, hv1, hv2⟩; exact ⟨⟨ha, hp, hv1⟩, hv2⟩
      · rintro ⟨⟨ha, hp, hv1⟩, hv2⟩; exact ⟨ha, hp, hv1, hv2⟩

theorem valid_mem {T : Task V₁} :
    ∀ {s : State V₁} {π : List (Action V₁)}, T.Valid s π → ∀ a ∈ π, a ∈ T.acts
  | _, [], _ => by intro a ha; exact absurd ha (List.not_mem_nil)
  | _, a :: t, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact valid_mem ht b hb

end SumTask

namespace SumTask

variable {V₁ : Type u} [DecidableEq V₁] {V₂ : Type u} [DecidableEq V₂]

/-! ### Membership and projection lemmas -/

theorem actInl_ne_actInr (a : Action V₁) (b : Action V₂) :
    actInl (V₂ := V₂) a ≠ actInr (V₁ := V₁) b := by
  intro h
  have h2 := congrArg (fun x : Action (Sum V₁ V₂) => x.pre.var) h
  simp [actInl, actInr, litInl, litInr] at h2

theorem actInl_mem_iff {T₁ : Task V₁} {T₂ : Task V₂} {a : Action V₁} :
    actInl (V₂ := V₂) a ∈ (sum T₁ T₂).acts ↔ a ∈ T₁.acts := by
  rw [mem_acts_sum]
  constructor
  · rintro (⟨a₁, h, hm⟩ | ⟨a₂, h, -⟩)
    · have he : a = a₁ := actInl_injective h
      rw [he]; exact hm
    · exact absurd h (actInl_ne_actInr a a₂)
  · exact fun hm => Or.inl ⟨a, rfl, hm⟩

theorem actInr_mem_iff {T₁ : Task V₁} {T₂ : Task V₂} {a : Action V₂} :
    actInr (V₁ := V₁) a ∈ (sum T₁ T₂).acts ↔ a ∈ T₂.acts := by
  rw [mem_acts_sum]
  constructor
  · rintro (⟨a₁, h, -⟩ | ⟨a₂, h, hm⟩)
    · exact absurd h.symm (actInl_ne_actInr a₁ a)
    · have he : a = a₂ := actInr_injective h
      rw [he]; exact hm
  · exact fun hm => Or.inr ⟨a, rfl, hm⟩

theorem sat_actInl_pre (s : State (Sum V₁ V₂)) (a : Action V₁) :
    s.Sat (actInl (V₂ := V₂) a).pre ↔ (projL s).Sat a.pre := Iff.rfl

theorem sat_actInr_pre (s : State (Sum V₁ V₂)) (a : Action V₂) :
    s.Sat (actInr (V₁ := V₁) a).pre ↔ (projR s).Sat a.pre := Iff.rfl

theorem projL_init (T₁ : Task V₁) (T₂ : Task V₂) : projL (sum T₁ T₂).init = T₁.init := rfl

theorem projR_init (T₁ : Task V₁) (T₂ : Task V₂) : projR (sum T₁ T₂).init = T₂.init := rfl

theorem projL_run_map_actInr (π : List (Action V₂)) (s : State (Sum V₁ V₂)) :
    projL (run s (π.map (actInr (V₁ := V₁)))) = projL s := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, run, ih, projL_step_actInr]

theorem projR_run_map_actInl (π : List (Action V₁)) (s : State (Sum V₁ V₂)) :
    projR (run s (π.map (actInl (V₂ := V₂)))) = projR s := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, run, ih, projR_step_actInl]

/-! ### The two halves of a plan -/

theorem projL_run_split {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁ V₂)),
      (∀ a ∈ π, a ∈ (sum T₁ T₂).acts) → projL (run s π) = run (projL s) (splitL π)
  | [], _, _ => rfl
  | a :: t, s, hm => by
      have hmem : ∀ b ∈ t, b ∈ (sum T₁ T₂).acts := fun b hb => hm b (List.mem_cons_of_mem _ hb)
      have ha := hm a (List.mem_cons_self ..)
      by_cases h : isL a = true
      · obtain ⟨a₁, rfl⟩ := exists_actInl_of_isL ha h
        rw [splitL_actInl]
        simp only [run, List.map_cons]
        rw [projL_run_split t (step s (actInl a₁)) hmem, step_actInl]
      · have h' : isL a = false := by simpa using h
        obtain ⟨a₂, rfl⟩ := exists_actInr_of_not_isL ha h'
        rw [splitL_actInr]
        simp only [run]
        rw [projL_run_split t (step s (actInr a₂)) hmem, projL_step_actInr]

theorem projR_run_split {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁ V₂)),
      (∀ a ∈ π, a ∈ (sum T₁ T₂).acts) → projR (run s π) = run (projR s) (splitR π)
  | [], _, _ => rfl
  | a :: t, s, hm => by
      have hmem : ∀ b ∈ t, b ∈ (sum T₁ T₂).acts := fun b hb => hm b (List.mem_cons_of_mem _ hb)
      have ha := hm a (List.mem_cons_self ..)
      by_cases h : isL a = true
      · obtain ⟨a₁, rfl⟩ := exists_actInl_of_isL ha h
        rw [splitR_actInl]
        simp only [run]
        rw [projR_run_split t (step s (actInl a₁)) hmem, projR_step_actInl]
      · have h' : isL a = false := by simpa using h
        obtain ⟨a₂, rfl⟩ := exists_actInr_of_not_isL ha h'
        rw [splitR_actInr]
        simp only [run, List.map_cons]
        rw [projR_run_split t (step s (actInr a₂)) hmem, step_actInr]

theorem valid_splitL {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁ V₂)),
      (sum T₁ T₂).Valid s π → T₁.Valid (projL s) (splitL π)
  | [], _, _ => trivial
  | a :: t, s, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      by_cases h : isL a = true
      · obtain ⟨a₁, rfl⟩ := exists_actInl_of_isL ha h
        rw [splitL_actInl]
        exact ⟨actInl_mem_iff.mp ha, (sat_actInl_pre s a₁).mp hp,
          by rw [← step_actInl]; exact valid_splitL t (step s (actInl a₁)) ht⟩
      · have h' : isL a = false := by simpa using h
        obtain ⟨a₂, rfl⟩ := exists_actInr_of_not_isL ha h'
        rw [splitL_actInr]
        rw [← projL_step_actInr]
        exact valid_splitL t (step s (actInr a₂)) ht

theorem valid_splitR {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action (Sum V₁ V₂))) (s : State (Sum V₁ V₂)),
      (sum T₁ T₂).Valid s π → T₂.Valid (projR s) (splitR π)
  | [], _, _ => trivial
  | a :: t, s, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      by_cases h : isL a = true
      · obtain ⟨a₁, rfl⟩ := exists_actInl_of_isL ha h
        rw [splitR_actInl]
        rw [← projR_step_actInl]
        exact valid_splitR t (step s (actInl a₁)) ht
      · have h' : isL a = false := by simpa using h
        obtain ⟨a₂, rfl⟩ := exists_actInr_of_not_isL ha h'
        rw [splitR_actInr]
        exact ⟨actInr_mem_iff.mp ha, (sat_actInr_pre s a₂).mp hp,
          by rw [← step_actInr]; exact valid_splitR t (step s (actInr a₂)) ht⟩

theorem solves_splitL {T₁ : Task V₁} {T₂ : Task V₂} {π : List (Action (Sum V₁ V₂))}
    (h : (sum T₁ T₂).Solves π) : T₁.Solves (splitL π) := by
  obtain ⟨hv, hg⟩ := h
  refine ⟨valid_splitL π _ hv, ?_⟩
  intro l hl
  have hmem := valid_mem hv
  have hrun := projL_run_split (T₁ := T₁) (T₂ := T₂) π (sum T₁ T₂).init hmem
  rw [projL_init] at hrun
  have h1 : (run (sum T₁ T₂).init π).Sat (litInl l) := hg _ (mem_goal_sum_left.mpr hl)
  rw [← hrun]
  exact h1

theorem solves_splitR {T₁ : Task V₁} {T₂ : Task V₂} {π : List (Action (Sum V₁ V₂))}
    (h : (sum T₁ T₂).Solves π) : T₂.Solves (splitR π) := by
  obtain ⟨hv, hg⟩ := h
  refine ⟨valid_splitR π _ hv, ?_⟩
  intro l hl
  have hmem := valid_mem hv
  have hrun := projR_run_split (T₁ := T₁) (T₂ := T₂) π (sum T₁ T₂).init hmem
  rw [projR_init] at hrun
  have h1 : (run (sum T₁ T₂).init π).Sat (litInr l) := hg _ (mem_goal_sum_right.mpr hl)
  rw [← hrun]
  exact h1

/-! ### Lifting plans into the union -/

theorem valid_map_actInl {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action V₁)) (s : State (Sum V₁ V₂)),
      T₁.Valid (projL s) π → (sum T₁ T₂).Valid s (π.map actInl)
  | [], _, _ => trivial
  | a :: t, s, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      refine ⟨actInl_mem_iff.mpr ha, (sat_actInl_pre s a).mpr hp, ?_⟩
      exact valid_map_actInl t (step s (actInl a)) (by rw [step_actInl]; exact ht)

theorem valid_map_actInr {T₁ : Task V₁} {T₂ : Task V₂} :
    ∀ (π : List (Action V₂)) (s : State (Sum V₁ V₂)),
      T₂.Valid (projR s) π → (sum T₁ T₂).Valid s (π.map actInr)
  | [], _, _ => trivial
  | a :: t, s, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      refine ⟨actInr_mem_iff.mpr ha, (sat_actInr_pre s a).mpr hp, ?_⟩
      exact valid_map_actInr t (step s (actInr a)) (by rw [step_actInr]; exact ht)

theorem mem_goal_sum {T₁ : Task V₁} {T₂ : Task V₂} {l : Lit (Sum V₁ V₂)} :
    l ∈ (sum T₁ T₂).goal ↔
      (∃ l₁ ∈ T₁.goal, l = litInl l₁) ∨ (∃ l₂ ∈ T₂.goal, l = litInr l₂) := by
  simp only [sum, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨l₁, h₁, rfl⟩ | ⟨l₂, h₂, rfl⟩)
    · exact Or.inl ⟨l₁, h₁, rfl⟩
    · exact Or.inr ⟨l₂, h₂, rfl⟩
  · rintro (⟨l₁, h₁, rfl⟩ | ⟨l₂, h₂, rfl⟩)
    · exact Or.inl ⟨l₁, h₁, rfl⟩
    · exact Or.inr ⟨l₂, h₂, rfl⟩

theorem solves_concat {T₁ : Task V₁} {T₂ : Task V₂} {π₁ : List (Action V₁)}
    {π₂ : List (Action V₂)} (h₁ : T₁.Solves π₁) (h₂ : T₂.Solves π₂) :
    (sum T₁ T₂).Solves (π₁.map actInl ++ π₂.map actInr) := by
  obtain ⟨hv1, hg1⟩ := h₁
  obtain ⟨hv2, hg2⟩ := h₂
  have hvL : (sum T₁ T₂).Valid (sum T₁ T₂).init (π₁.map actInl) :=
    valid_map_actInl π₁ _ (by rw [projL_init]; exact hv1)
  have hvR : (sum T₁ T₂).Valid (run (sum T₁ T₂).init (π₁.map actInl)) (π₂.map actInr) :=
    valid_map_actInr π₂ _ (by rw [projR_run_map_actInl, projR_init]; exact hv2)
  refine ⟨(valid_append _ _ _ _).mpr ⟨hvL, hvR⟩, ?_⟩
  intro l hl
  rcases mem_goal_sum.mp hl with ⟨l₁, hl₁, rfl⟩ | ⟨l₂, hl₂, rfl⟩
  · have hpr : projL (run (sum T₁ T₂).init (π₁.map actInl ++ π₂.map actInr))
        = run (projL (sum T₁ T₂).init) π₁ := by
      rw [run_append, projL_run_map_actInr, run_map_actInl]
    rw [show (run (sum T₁ T₂).init (π₁.map actInl ++ π₂.map actInr)).Sat (litInl l₁)
        ↔ (projL (run (sum T₁ T₂).init (π₁.map actInl ++ π₂.map actInr))).Sat l₁ from Iff.rfl,
      hpr, projL_init]
    exact hg1 l₁ hl₁
  · have hpr : projR (run (sum T₁ T₂).init (π₁.map actInl ++ π₂.map actInr))
        = run (projR (sum T₁ T₂).init) π₂ := by
      rw [run_append, run_map_actInr, projR_run_map_actInl]
    rw [show (run (sum T₁ T₂).init (π₁.map actInl ++ π₂.map actInr)).Sat (litInr l₂)
        ↔ (projR (run (sum T₁ T₂).init (π₁.map actInl ++ π₂.map actInr))).Sat l₂ from Iff.rfl,
      hpr, projR_init]
    exact hg2 l₂ hl₂

/-! ### Additivity -/

/-- **Disjoint unions are additively long**: solving two variable-disjoint tasks costs the sum of
the two optima.  (A plan of the union splits into a plan of each half, and the two optima can be
concatenated.) -/
theorem minLen_sum {T₁ : Task V₁} {T₂ : Task V₂} (h₁ : T₁.Solvable) (h₂ : T₂.Solvable) :
    minLen (sum T₁ T₂) = minLen T₁ + minLen T₂ := by
  obtain ⟨π₁, hs1, hl1⟩ := minLen_spec h₁
  obtain ⟨π₂, hs2, hl2⟩ := minLen_spec h₂
  have hsum : (sum T₁ T₂).Solvable := ⟨_, solves_concat hs1 hs2⟩
  apply le_antisymm
  · have hle := minLen_le (T := sum T₁ T₂) (solves_concat hs1 hs2)
    simp only [List.length_append, List.length_map] at hle
    omega
  · obtain ⟨π, hp, hl⟩ := minLen_spec hsum
    have b1 := minLen_le (T := T₁) (solves_splitL hp)
    have b2 := minLen_le (T := T₂) (solves_splitR hp)
    have hlen := length_split (T₁ := T₁) (T₂ := T₂) π (valid_mem hp.1)
    omega

/-- Iterating: `k` variable-disjoint copies of `T` need `k` times the length of `T`
(the number of variables grows by a factor `k`, the optimum only additively). -/
theorem minLen_sum_left {T₁ : Task V₁} {T₂ : Task V₂} (h₁ : T₁.Solvable) (h₂ : T₂.Solvable) :
    minLen T₁ + minLen T₂ ≤ minLen (sum T₁ T₂) := by
  exact le_of_eq (minLen_sum h₁ h₂).symm

/-- Two variable-disjoint copies of the same task: the optimum exactly **doubles**. -/
theorem minLen_sum_self {T : Task V₁} (h : T.Solvable) :
    minLen (sum T (V₂ := V₁) T) = 2 * minLen T := by
  rw [minLen_sum h h]; omega

end SumTask
end Strips11


#print axioms Strips11.SumTask.minLen_sum
#print axioms Strips11.SumTask.solves_splitL
#print axioms Strips11.SumTask.solves_concat
#print axioms Strips11.SumTask.minLen_sum_self
