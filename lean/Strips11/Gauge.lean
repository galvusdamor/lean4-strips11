/-
Normal forms for STRIPS-1-1, machine-checked.

* **Gauge invariance.**  Flipping any set of variables (given by `σ : Fin n → Bool`) in the
  initial state, in both literals of every action and in the goal is a bijection of the state
  space that carries plans to plans of the same length.  Hence `minLen` is invariant, and for
  every task there is a task with `init = fun _ => false`, the same `minLen` and the same
  solvability.  So **without loss of generality `s0` is the all-false state**: proofs and
  experiments need only consider that case.

* **Action monotonicity.**  A task with fewer actions has longer plans: `minLen T ≤ minLen T'`
  when `T'.acts ⊆ T.acts`.  So a shortest plan may be assumed to use every action of the task
  (delete the unused ones), and any upper bound proved for a sub-task is inherited by the
  super-task.
-/
import Strips11.Bounds

namespace Strips11

open Witness

variable {n : ℕ}

/-! ### Flipping states, literals, actions -/

/-- The state obtained from `s` by flipping every variable `v` with `σ v = true`. -/
def flipState (σ : Fin n → Bool) (s : State (Fin n)) : State (Fin n) :=
  fun v => if σ v then !(s v) else s v

@[simp] theorem flipState_apply (σ : Fin n → Bool) (s : State (Fin n)) (v : Fin n) :
    flipState σ s v = if σ v then !(s v) else s v := rfl

theorem flipState_involutive (σ : Fin n → Bool) (s : State (Fin n)) :
    flipState σ (flipState σ s) = s := by
  funext v
  cases h : σ v <;> cases sv : s v <;> simp [flipState, h, sv]

/-- The literal with the same variable and, on flipped variables, the opposite value. -/
def flipLit (σ : Fin n → Bool) (l : Lit (Fin n)) : Lit (Fin n) :=
  ⟨l.var, if σ l.var then !l.val else l.val⟩

@[simp] theorem flipLit_var (σ : Fin n → Bool) (l : Lit (Fin n)) :
    (flipLit σ l).var = l.var := rfl

@[simp] theorem flipLit_val (σ : Fin n → Bool) (l : Lit (Fin n)) :
    (flipLit σ l).val = if σ l.var then !l.val else l.val := rfl

theorem flipLit_involutive (σ : Fin n → Bool) (l : Lit (Fin n)) :
    flipLit σ (flipLit σ l) = l := by
  obtain ⟨v, b⟩ := l
  cases h : σ v <;> cases b <;> simp [flipLit, h]

theorem flipLit_injective (σ : Fin n → Bool) : Function.Injective (flipLit σ) := by
  intro l₁ l₂ h
  calc l₁ = flipLit σ (flipLit σ l₁) := (flipLit_involutive σ l₁).symm
    _ = flipLit σ (flipLit σ l₂) := by rw [h]
    _ = l₂ := flipLit_involutive σ l₂

theorem flipLit_twin (σ : Fin n → Bool) (l : Lit (Fin n)) :
    flipLit σ (Lit.twin l) = Lit.twin (flipLit σ l) := by
  obtain ⟨v, b⟩ := l
  cases h : σ v <;> cases b <;> simp [flipLit, Lit.twin, h]

/-- Satisfaction is carried along by the flip. -/
theorem flipState_sat (σ : Fin n → Bool) (s : State (Fin n)) (l : Lit (Fin n)) :
    (flipState σ s).Sat (flipLit σ l) ↔ s.Sat l := by
  obtain ⟨v, b⟩ := l
  cases h : σ v <;> cases sv : s v <;> cases b <;>
    simp [flipState, flipLit, State.Sat, h, sv]

/-- One step commutes with the flip. -/
theorem flipState_set (σ : Fin n → Bool) (s : State (Fin n)) (l : Lit (Fin n)) :
    flipState σ (s.set l) = (flipState σ s).set (flipLit σ l) := by
  funext v
  by_cases hv : v = l.var
  · subst hv
    cases h : σ l.var <;> simp [flipState, State.set, flipLit, h]
  · have h1 : v ≠ (flipLit σ l).var := by rw [flipLit_var]; exact hv
    cases h : σ v <;> simp [flipState, State.set, flipLit, hv, h]

/-- The action with both literals flipped. -/
def flipAction (σ : Fin n → Bool) (a : Action (Fin n)) : Action (Fin n) :=
  ⟨flipLit σ a.pre, flipLit σ a.eff⟩

@[simp] theorem flipAction_pre (σ : Fin n → Bool) (a : Action (Fin n)) :
    (flipAction σ a).pre = flipLit σ a.pre := rfl

@[simp] theorem flipAction_eff (σ : Fin n → Bool) (a : Action (Fin n)) :
    (flipAction σ a).eff = flipLit σ a.eff := rfl

theorem flipAction_involutive (σ : Fin n → Bool) (a : Action (Fin n)) :
    flipAction σ (flipAction σ a) = a := by
  obtain ⟨p, e⟩ := a
  simp only [flipAction, flipLit_involutive]

theorem flipAction_injective (σ : Fin n → Bool) : Function.Injective (flipAction σ) := by
  intro a b h
  have h1 : (flipAction σ a).pre = (flipAction σ b).pre := by rw [h]
  have h2 : (flipAction σ a).eff = (flipAction σ b).eff := by rw [h]
  simp only [flipAction_pre, flipAction_eff] at h1 h2
  have hp := flipLit_injective σ h1
  have he := flipLit_injective σ h2
  cases a; cases b
  simp_all

theorem flipState_step (σ : Fin n → Bool) (s : State (Fin n)) (a : Action (Fin n)) :
    flipState σ (step s a) = step (flipState σ s) (flipAction σ a) :=
  flipState_set σ s a.eff

theorem flipState_run (σ : Fin n → Bool) (s : State (Fin n))
    (π : List (Action (Fin n))) :
    flipState σ (run s π) = run (flipState σ s) (π.map (flipAction σ)) := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
    show flipState σ (run (step s a) t) = run (flipState σ s) (flipAction σ a :: t.map (flipAction σ))
    rw [ih, flipState_step]
    rfl

/-! ### The gauged task -/

/-- The task with every state coordinate flipped according to `σ`. -/
def gauge (σ : Fin n → Bool) (T : Task (Fin n)) : Task (Fin n) :=
  ⟨flipState σ T.init, T.goal.image (flipLit σ), T.acts.image (flipAction σ)⟩

@[simp] theorem gauge_init (σ : Fin n → Bool) (T : Task (Fin n)) :
    (gauge σ T).init = flipState σ T.init := rfl

@[simp] theorem gauge_goal (σ : Fin n → Bool) (T : Task (Fin n)) :
    (gauge σ T).goal = T.goal.image (flipLit σ) := rfl

@[simp] theorem gauge_acts (σ : Fin n → Bool) (T : Task (Fin n)) :
    (gauge σ T).acts = T.acts.image (flipAction σ) := rfl

theorem mem_gauge_acts (σ : Fin n → Bool) (T : Task (Fin n)) (a : Action (Fin n)) :
    a ∈ (gauge σ T).acts ↔ flipAction σ a ∈ T.acts := by
  rw [gauge_acts, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hba⟩
    rw [← hba, flipAction_involutive]
    exact hb
  · intro h
    exact ⟨flipAction σ a, h, flipAction_involutive σ a⟩

theorem gauge_acts_rev (σ : Fin n → Bool) (T : Task (Fin n)) (a : Action (Fin n)) :
    flipAction σ a ∈ (gauge σ T).acts ↔ a ∈ T.acts := by
  rw [mem_gauge_acts, flipAction_involutive]

/-- Validity is preserved by the flip, for the mapped plan. -/
theorem valid_map (σ : Fin n → Bool) (T : Task (Fin n)) (s : State (Fin n))
    (π : List (Action (Fin n))) :
    (gauge σ T).Valid (flipState σ s) (π.map (flipAction σ)) ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => exact Iff.rfl
  | cons a t ih =>
    rw [List.map_cons]
    have lhs : (gauge σ T).Valid (flipState σ s) (flipAction σ a :: t.map (flipAction σ)) ↔
        flipAction σ a ∈ (gauge σ T).acts ∧ (flipState σ s).Sat (flipAction σ a).pre ∧
          (gauge σ T).Valid (step (flipState σ s) (flipAction σ a))
            (t.map (flipAction σ)) := Iff.rfl
    rw [lhs]
    have rhs : T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t := Iff.rfl
    rw [rhs]
    rw [gauge_acts_rev, flipAction_pre, flipState_sat, ← flipState_step, ih]

/-- Solving is preserved by the flip, for the mapped plan. -/
theorem solves_map (σ : Fin n → Bool) (T : Task (Fin n)) (π : List (Action (Fin n)))
    (h : T.Solves π) : (gauge σ T).Solves (π.map (flipAction σ)) := by
  obtain ⟨hv, hg⟩ := h
  refine ⟨(valid_map σ T T.init π).mpr hv, ?_⟩
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
  rw [gauge_init, ← flipState_run]
  exact (flipState_sat σ (run T.init π) l₀).mpr (hg l₀ hl₀)

theorem gauge_involutive (σ : Fin n → Bool) (T : Task (Fin n)) :
    gauge σ (gauge σ T) = T := by
  obtain ⟨init, goal, acts⟩ := T
  have h1 : flipState σ (flipState σ init) = init := flipState_involutive σ init
  have h2 : (goal.image (flipLit σ)).image (flipLit σ) = goal := by
    rw [Finset.image_image]
    have h : (flipLit σ ∘ flipLit σ) = id := by funext l; exact flipLit_involutive σ l
    rw [h, Finset.image_id]
  have h3 : (acts.image (flipAction σ)).image (flipAction σ) = acts := by
    rw [Finset.image_image]
    have h : (flipAction σ ∘ flipAction σ) = id := by funext a; exact flipAction_involutive σ a
    rw [h, Finset.image_id]
  simp only [gauge, h1, h2, h3]

theorem solvable_iff (σ : Fin n → Bool) (T : Task (Fin n)) :
    (gauge σ T).Solvable ↔ T.Solvable := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π.map (flipAction σ), ?_⟩
    have h2 := solves_map σ (gauge σ T) π hπ
    rwa [gauge_involutive] at h2
  · rintro ⟨π, hπ⟩
    exact ⟨π.map (flipAction σ), solves_map σ T π hπ⟩

/-- **Gauge invariance of the shortest plan length.** -/
theorem minLen_gauge (σ : Fin n → Bool) (T : Task (Fin n)) :
    minLen (gauge σ T) = minLen T := by
  by_cases hT : T.Solvable
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    have h1 : minLen (gauge σ T) ≤ minLen T := by
      have h := minLen_le (T := gauge σ T) (solves_map σ T π hπ)
      rw [List.length_map, hlen] at h
      exact h
    obtain ⟨ρ, hρ, hρlen⟩ := minLen_spec ((solvable_iff σ T).mpr hT)
    have h2 : minLen T ≤ minLen (gauge σ T) := by
      have hρ' : T.Solves (ρ.map (flipAction σ)) := by
        have h3 := solves_map σ (gauge σ T) ρ hρ
        rwa [gauge_involutive] at h3
      have h := minLen_le (T := T) hρ'
      rw [List.length_map, hρlen] at h
      exact h
    omega
  · have hS : ¬ (gauge σ T).Solvable := fun h => hT ((solvable_iff σ T).mp h)
    rw [minLen_eq_zero_of_not_solvable hS, minLen_eq_zero_of_not_solvable hT]

/-- **Normal form.**  Every task is gauge-equivalent to one whose initial state is all-false. -/
theorem exists_gauge_init_false (T : Task (Fin n)) :
    ∃ T' : Task (Fin n), T'.init = (fun _ => false) ∧ minLen T' = minLen T ∧
      (T'.Solvable ↔ T.Solvable) := by
  refine ⟨gauge T.init T, ?_, minLen_gauge T.init T, solvable_iff T.init T⟩
  funext v
  simp only [gauge_init, flipState_apply]
  cases h : T.init v <;> simp [h]

/-- The gauge preserves the number of goal literals (so `|G|`-based bounds transfer). -/
theorem gauge_goal_card (σ : Fin n → Bool) (T : Task (Fin n)) :
    (gauge σ T).goal.card = T.goal.card := by
  rw [gauge_goal]
  exact Finset.card_image_of_injective _ (flipLit_injective σ)

/-- The gauge preserves the number of actions. -/
theorem gauge_acts_card (σ : Fin n → Bool) (T : Task (Fin n)) :
    (gauge σ T).acts.card = T.acts.card := by
  rw [gauge_acts]
  exact Finset.card_image_of_injective _ (flipAction_injective σ)

/-- **Transfer principle.**  A bound proved for tasks whose initial state is all-false holds for
every task: gauge the task into normal form, apply the bound, gauge back. -/
theorem minLen_le_of_init_false {f : ℕ → ℕ → ℕ}
    (h : ∀ (T : Task (Fin n)), T.init = (fun _ => false) → minLen T ≤ f n T.goal.card)
    (T : Task (Fin n)) : minLen T ≤ f n T.goal.card := by
  have hinit : (gauge T.init T).init = (fun _ => false) := by
    funext v
    simp only [gauge_init, flipState_apply]
    cases hv : T.init v <;> simp [hv]
  have h1 := h (gauge T.init T) hinit
  rwa [minLen_gauge, gauge_goal_card] at h1

/-- **Packaging for the small-solution hypothesis.**  To prove that every solvable `n`-variable
task has a plan of length `≤ p n` it suffices to prove it for tasks whose initial state is
all-false. -/
theorem polyPlans_of_init_false {p : ℕ → ℕ}
    (h : ∀ (T : Task (Fin n)), T.init = (fun _ => false) → T.Solvable → minLen T ≤ p n) :
    ∀ (T : Task (Fin n)), T.Solvable → minLen T ≤ p n := by
  intro T hT
  have hinit : (gauge T.init T).init = (fun _ => false) := by
    funext v
    simp only [gauge_init, flipState_apply]
    cases hv : T.init v <;> simp [hv]
  have h1 := h (gauge T.init T) hinit ((solvable_iff T.init T).mpr hT)
  rwa [minLen_gauge] at h1

/-! ### Deleting unused actions does not change the shortest plan worth considering -/

/-- Deleting actions cannot create plans: a solving plan of the smaller task solves the larger. -/
theorem solves_of_acts_subset {T T' : Task (Fin n)} (hinit : T'.init = T.init)
    (hgoal : T'.goal = T.goal) (hacts : T'.acts ⊆ T.acts) :
    T'.Solvable → T.Solvable := by
  have hvalid : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T'.Valid s π → T.Valid s π := by
    intro s π h
    induction π generalizing s with
    | nil => exact trivial
    | cons a t ih =>
      have h1 : a ∈ T'.acts ∧ s.Sat a.pre ∧ T'.Valid (step s a) t := h
      exact ⟨hacts h1.1, h1.2.1, ih (step s a) h1.2.2⟩
  rintro ⟨π, hπ⟩
  refine ⟨π, hvalid T.init π ?_, ?_⟩
  · rw [← hinit]; exact hπ.1
  · intro l hl
    rw [← hgoal] at hl
    rw [← hinit]
    exact hπ.2 l hl

/-- **Monotonicity in the action set**: fewer actions means longer (or equal) shortest plans. -/
theorem minLen_acts_mono {T T' : Task (Fin n)} (hinit : T'.init = T.init)
    (hgoal : T'.goal = T.goal) (hacts : T'.acts ⊆ T.acts) (hS : T'.Solvable) :
    minLen T ≤ minLen T' := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hS
  have hval : ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T'.Valid s π → T.Valid s π := by
    intro s π h
    induction π generalizing s with
    | nil => exact trivial
    | cons a t ih =>
      have h1 : a ∈ T'.acts ∧ s.Sat a.pre ∧ T'.Valid (step s a) t := h
      exact ⟨hacts h1.1, h1.2.1, ih (step s a) h1.2.2⟩
  have hsol : T.Solves π := by
    refine ⟨hval T.init π ?_, ?_⟩
    · rw [← hinit]; exact hπ.1
    · intro l hl
      rw [← hgoal] at hl
      rw [← hinit]
      exact hπ.2 l hl
  rw [← hlen]
  exact minLen_le hsol

end Strips11
