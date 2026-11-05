/-
Normalising the initial state to `0^n`, and the canonical form of the residual.

Complementing a set of variables is an automorphism of a STRIPS-1-1 task: replace every literal
`(v,b)` by `(v, b ⊕ base v)` and every state `s` by `s ⊕ base`.  With `base = T.init` this turns
the initial state into the all-false state and preserves validity, solvability and every plan
length (`compTask_minLen`).

Consequence (`polyPlans_iff_canonicalForm`): the small-solution hypothesis is exactly the statement
that in a unary STRIPS action set every state reachable from `0^n` is reachable within a polynomial
number of steps:

  PolyPlans ↔ ∃ p poly, ∀ n (A : Finset (Action (Fin n))) (t : State (Fin n)),
      (zeroTask A t).Solvable → minLen (zeroTask A t) ≤ p n,

where `zeroTask A t` is the task with start `0^n`, actions `A` and the total goal `t`.  Both the
initial state and the goal have disappeared from the statement.
-/
import Strips11.TotalGoal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### Boolean complement -/

theorem xor_xor_self (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem xor_right_inj {a b c : Bool} (h : Bool.xor a c = Bool.xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem xor_self (a : Bool) : Bool.xor a a = false := by
  cases a <;> rfl

/-! ### Complementing literals, states and actions -/

/-- Complement the sign of a literal where the base state is `true`. -/
def compLit (base : State (Fin n)) (l : Lit (Fin n)) : Lit (Fin n) :=
  ⟨l.var, Bool.xor l.val (base l.var)⟩

/-- Complement a state against `base`. -/
def compState (base : State (Fin n)) (s : State (Fin n)) : State (Fin n) :=
  fun v => Bool.xor (s v) (base v)

/-- Complement an action. -/
def compAct (base : State (Fin n)) (a : Action (Fin n)) : Action (Fin n) :=
  ⟨compLit base a.pre, compLit base a.eff⟩

theorem compLit_compLit (base : State (Fin n)) (l : Lit (Fin n)) :
    compLit base (compLit base l) = l := by
  obtain ⟨v, b⟩ := l
  show (⟨v, Bool.xor (Bool.xor b (base v)) (base v)⟩ : Lit (Fin n)) = ⟨v, b⟩
  rw [xor_xor_self]

theorem compLit_inj (base : State (Fin n)) : Function.Injective (compLit base) := by
  intro l l' h
  calc l = compLit base (compLit base l) := (compLit_compLit base l).symm
    _ = compLit base (compLit base l') := by rw [h]
    _ = l' := compLit_compLit base l'

theorem compState_compState (base s : State (Fin n)) :
    compState base (compState base s) = s := by
  funext v
  exact xor_xor_self (s v) (base v)

theorem compState_sat (base s : State (Fin n)) (l : Lit (Fin n)) :
    (compState base s).Sat (compLit base l) ↔ s.Sat l := by
  show Bool.xor (s l.var) (base l.var) = Bool.xor l.val (base l.var) ↔ s l.var = l.val
  constructor
  · exact xor_right_inj
  · intro h; rw [h]

theorem compState_sat_compAct_pre (base s : State (Fin n)) (a : Action (Fin n)) :
    (compState base s).Sat (compAct base a).pre ↔ s.Sat a.pre :=
  compState_sat base s (a.pre)

theorem compState_step (base s : State (Fin n)) (a : Action (Fin n)) :
    compState base (step s a) = step (compState base s) (compAct base a) := by
  funext v
  by_cases hv : v = a.eff.var
  · subst hv
    simp [compState, step, State.set, compAct, compLit]
  · simp [compState, step, State.set, compAct, compLit, hv]

theorem compState_run (base s : State (Fin n)) (π : List (Action (Fin n))) :
    compState base (run s π) = run (compState base s) (π.map (compAct base)) := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      rw [show run s (a :: t) = run (step s a) t from rfl, ih (step s a), compState_step]
      rfl

/-! ### Complemented tasks -/

/-- The task obtained by complementing everything against `base`. -/
def compTask (base : State (Fin n)) (T : Task (Fin n)) : Task (Fin n) :=
  { init := compState base T.init
    goal := T.goal.image (compLit base)
    acts := T.acts.image (compAct base) }

theorem compAct_inj (base : State (Fin n)) : Function.Injective (compAct base) := by
  intro a a' h
  have h1 : compLit base a.pre = compLit base a'.pre := congrArg Action.pre h
  have h2 : compLit base a.eff = compLit base a'.eff := congrArg Action.eff h
  have e1 : a.pre = a'.pre := compLit_inj base h1
  have e2 : a.eff = a'.eff := compLit_inj base h2
  cases a with
  | mk p e =>
    cases a' with
    | mk p' e' =>
      simp only at e1 e2
      rw [e1, e2]

theorem compTask_compTask (base : State (Fin n)) (T : Task (Fin n)) :
    compTask base (compTask base T) = T := by
  have hgl : (compLit base ∘ compLit base) = id := funext (compLit_compLit base)
  have hal : (compAct base ∘ compAct base) = id := by
    funext a
    obtain ⟨p, e⟩ := a
    simp only [Function.comp_apply, compAct, compLit_compLit]
    rfl
  have hg : (T.goal.image (compLit base)).image (compLit base) = T.goal := by
    rw [Finset.image_image, hgl, Finset.image_id]
  have ha : (T.acts.image (compAct base)).image (compAct base) = T.acts := by
    rw [Finset.image_image, hal, Finset.image_id]
  cases T with
  | mk init goal acts =>
    simp only [compTask, hg, ha, compState_compState]

theorem compTask_valid (base : State (Fin n)) (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))),
      T.Valid s π ↔ (compTask base T).Valid (compState base s) (π.map (compAct base)) := by
  intro s π
  induction π generalizing s with
  | nil => simp [Task.Valid]
  | cons a t ih =>
      have h1 : T.Valid s (a :: t) ↔
          a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t := Iff.rfl
      have h2 : (compTask base T).Valid (compState base s) ((a :: t).map (compAct base)) ↔
          compAct base a ∈ (compTask base T).acts ∧
            (compState base s).Sat (compAct base a).pre ∧
            (compTask base T).Valid (step (compState base s) (compAct base a))
              (t.map (compAct base)) := Iff.rfl
      rw [h1, h2, ← compState_step base s a, ih (step s a)]
      constructor
      · rintro ⟨hm, hp, hr⟩
        exact ⟨Finset.mem_image.2 ⟨a, hm, rfl⟩, (compState_sat_compAct_pre base s a).2 hp, hr⟩
      · rintro ⟨hm, hp, hr⟩
        obtain ⟨a', ha', haeq⟩ := Finset.mem_image.1 hm
        have haa : a' = a := compAct_inj base haeq
        rw [haa] at ha'
        exact ⟨ha', (compState_sat_compAct_pre base s a).1 hp, hr⟩

theorem compTask_solves (base : State (Fin n)) (T : Task (Fin n))
    (π : List (Action (Fin n))) :
    T.Solves π ↔ (compTask base T).Solves (π.map (compAct base)) := by
  have hgoal : (compTask base T).goal = T.goal.image (compLit base) := rfl
  have hinit : (compTask base T).init = compState base T.init := rfl
  constructor
  · rintro ⟨hv, hg⟩
    refine ⟨(compTask_valid base T T.init π).1 hv, ?_⟩
    intro l hl
    rw [hgoal] at hl
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
    rw [hinit, ← compState_run]
    exact (compState_sat base _ l').2 (hg l' hl')
  · rintro ⟨hv, hg⟩
    refine ⟨(compTask_valid base T T.init π).2 ?_, ?_⟩
    · exact hv
    · intro l hl
      have h1 := hg (compLit base l) (by rw [hgoal]; exact Finset.mem_image.2 ⟨l, hl, rfl⟩)
      rw [hinit, ← compState_run] at h1
      exact (compState_sat base _ l).1 h1

theorem compTask_goal_card (base : State (Fin n)) (T : Task (Fin n)) :
    (compTask base T).goal.card = T.goal.card :=
  Finset.card_image_of_injOn (fun x _ y _ h => compLit_inj base h)

theorem compTask_solvable (base : State (Fin n)) (T : Task (Fin n)) :
    T.Solvable ↔ (compTask base T).Solvable := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨_, (compTask_solves base T π).1 hπ⟩
  · rintro ⟨π, hπ⟩
    have h3 : (compTask base (compTask base T)).Solves (π.map (compAct base)) :=
      (compTask_solves base (compTask base T) π).1 hπ
    rw [compTask_compTask] at h3
    exact ⟨_, h3⟩

theorem compTask_minLen (base : State (Fin n)) (T : Task (Fin n)) :
    minLen (compTask base T) = minLen T := by
  by_cases h : T.Solvable
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec h
    have hsol' : (compTask base T).Solvable := (compTask_solvable base T).1 h
    have h1 : minLen (compTask base T) ≤ minLen T := by
      have hπ' : (compTask base T).Solves (π.map (compAct base)) := (compTask_solves base T π).1 hπ
      have h2 : minLen (compTask base T) ≤ (π.map (compAct base)).length := minLen_le hπ'
      rw [← hlen]
      simpa using h2
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsol'
    have h3 : (compTask base (compTask base T)).Solves (σ.map (compAct base)) :=
      (compTask_solves base (compTask base T) σ).1 hσ
    rw [compTask_compTask] at h3
    have h4 : minLen T ≤ (σ.map (compAct base)).length := minLen_le h3
    have h5 : (σ.map (compAct base)).length = σ.length := List.length_map ..
    rw [h5] at h4
    omega
  · have h' : ¬ (compTask base T).Solvable := fun hs => h ((compTask_solvable base T).2 hs)
    rw [minLen_eq_zero_of_not_solvable h', minLen_eq_zero_of_not_solvable h]

/-! ### The canonical form -/

/-- The all-false state. -/
def allFalse (n : ℕ) : State (Fin n) := fun _ => false

theorem compTask_self_init (T : Task (Fin n)) : (compTask T.init T).init = allFalse n := by
  funext v
  exact xor_self (T.init v)

/-- **Every solvable task has a sibling with initial state `0^n` and the same shortest plan.** -/
theorem exists_allFalse_minLen_eq (T : Task (Fin n)) :
    (compTask T.init T).init = allFalse n ∧ minLen (compTask T.init T) = minLen T :=
  ⟨compTask_self_init T, compTask_minLen _ _⟩

/-- The residual restricted to tasks that start in `0^n` and have a total goal. -/
def ZeroTotalBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n → T.goal.card = n →
    minLen T ≤ p n

theorem valid_congr_acts {T T' : Task (Fin n)} (h : T'.acts = T.acts) (s : State (Fin n))
    (π : List (Action (Fin n))) : T'.Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => simp [Task.Valid]
  | cons a t ih =>
      have h1 : T'.Valid s (a :: t) ↔ a ∈ T'.acts ∧ s.Sat a.pre ∧ T'.Valid (step s a) t :=
        Iff.rfl
      have h2 : T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t :=
        Iff.rfl
      rw [h1, h2, h, ih (step s a)]

/-- **The residual may be restricted to `0^n` with a total goal.** -/
theorem polyPlans_of_zeroTotalBound {p : ℕ → ℕ} (hp : IsPoly p) (h : ZeroTotalBound p) :
    PolyPlans := by
  refine polyPlans_of_totalGoalBound hp (fun n T hT hcard => ?_)
  set T₁ := compTask T.init T with hT₁
  have hinit : T₁.init = allFalse n := compTask_self_init T
  have hsol : T₁.Solvable := (compTask_solvable T.init T).1 hT
  have hcard₁ : T₁.goal.card = n := by rw [compTask_goal_card]; exact hcard
  have hb := h n T₁ hsol hinit hcard₁
  rw [compTask_minLen] at hb
  exact hb

theorem zeroTotalBound_of_polyPlans (h : PolyPlans) :
    ∃ p : ℕ → ℕ, IsPoly p ∧ ZeroTotalBound p := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun n T hT _ _ => by
    obtain ⟨π, hπ, hlen⟩ := hb n T hT
    exact le_trans (minLen_le hπ) hlen⟩

/-- **The residual may be restricted to `0^n` with a total goal (equivalence).** -/
theorem polyPlans_iff_zeroTotalBound :
    PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ ZeroTotalBound p :=
  ⟨zeroTotalBound_of_polyPlans, fun ⟨_, hp, h⟩ => polyPlans_of_zeroTotalBound hp h⟩

/-- The task with start `0^n`, actions `A` and the total goal at `t`. -/
def zeroTask (A : Finset (Action (Fin n))) (t : State (Fin n)) : Task (Fin n) :=
  { init := allFalse n, goal := Sens.fullGoal t, acts := A }

/-- **The reachability form of the residual.**  Some polynomial bounds the number of steps needed
to reach any state that a fixed set of unary actions can reach from `0^n`. -/
def ReachBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Action (Fin n))) (t : State (Fin n)),
    (∃ π : List (Action (Fin n)),
        (zeroTask A t).Valid (allFalse n) π ∧ run (allFalse n) π = t) →
    ∃ σ : List (Action (Fin n)),
      (zeroTask A t).Valid (allFalse n) σ ∧ run (allFalse n) σ = t ∧ σ.length ≤ p n

theorem card_fullGoal (t : State (Fin n)) : (Sens.fullGoal t).card = n := by
  have h := card_padTask (T := { init := t, goal := ∅, acts := ∅ }) t
  simpa [padTask, Sens.goalSet] using h

/-- **A reachability bound gives small solutions.** -/
theorem polyPlans_of_reachBound {p : ℕ → ℕ} (hp : IsPoly p) (h : ReachBound p) : PolyPlans := by
  refine polyPlans_of_zeroTotalBound hp (fun n T hT hinit hcard => ?_)
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  obtain ⟨hv, hg⟩ := hπ
  set t := run T.init π with ht
  have hsub : T.goal ⊆ Sens.fullGoal t := by
    intro l hl
    rw [Sens.mem_fullGoal, ht]
    exact hg l hl
  have hgoaleq : T.goal = Sens.fullGoal t := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_fullGoal, hcard]
  have hv0 : (zeroTask T.acts t).Valid (allFalse n) π := by
    have h1 : T.Valid (allFalse n) π := by rw [← hinit]; exact hv
    exact (valid_congr_acts (T := T) (T' := zeroTask T.acts t) (by rfl) (allFalse n) π).2 h1
  have ht0 : run (allFalse n) π = t := by
    rw [← hinit]
  obtain ⟨σ, hσv, hσt, hσlen⟩ := h n T.acts t ⟨π, hv0, ht0⟩
  have hσT : T.Solves σ := by
    have hvT : T.Valid (allFalse n) σ :=
      (valid_congr_acts (T := T) (T' := zeroTask T.acts t) (by rfl) (allFalse n) σ).1 hσv
    refine ⟨?_, fun l hl => ?_⟩
    · rw [hinit]; exact hvT
    · rw [hgoaleq] at hl
      have h2 : t.Sat l := Sens.mem_fullGoal.1 hl
      rw [hinit, hσt]
      exact h2
  have hfin : minLen T ≤ σ.length := minLen_le hσT
  omega

/-- **A small-solution hypothesis gives a reachability bound.** -/
theorem reachBound_of_polyPlans (h : PolyPlans) : ∃ p : ℕ → ℕ, IsPoly p ∧ ReachBound p := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨p, hp, fun n A t hex => ?_⟩
  obtain ⟨π, hπv, hπt⟩ := hex
  have hsol : (zeroTask A t).Solvable := by
    refine ⟨π, hπv, fun l hl => ?_⟩
    show (run (allFalse n) π).Sat l
    rw [hπt]
    exact Sens.mem_fullGoal.1 hl
  obtain ⟨σ, hσ, hσlen⟩ := hb n (zeroTask A t) hsol
  have hσt : run (allFalse n) σ = t := by
    have hsat := hσ.2
    funext v
    exact hsat ⟨v, t v⟩ (Sens.mem_fullGoal.2 rfl)
  exact ⟨σ, hσ.1, hσt, hσlen⟩

/-- **The residual in canonical form.**  The small-solution hypothesis is exactly: from `0^n`,
every state reachable by a fixed set of unary STRIPS actions is reachable within a polynomial
number of steps.  Both the initial state and the goal have disappeared. -/
theorem polyPlans_iff_reachBound :
    PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ ReachBound p :=
  ⟨reachBound_of_polyPlans, fun ⟨_, hp, h⟩ => polyPlans_of_reachBound hp h⟩

end Witness

end Strips11
