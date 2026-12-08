import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 1000000000

/-!
### The `codim ≤ 1` ("one action per effect literal") ladder, machine-checked

Each `A7CertN.T` has exactly one action per effect literal (`2n` actions): every blocked set
is a half-cube, i.e. a subcube of codimension at most one inside `{S : S v = 1 - c}`.
The class maximum of that class is computed *exhaustively* for `n ≤ 5` by the companion
computation (values `3, 6, 14, 24`); these values are therefore class-optimal at `n ≤ 5`
and witnesses (lower bounds) at `n = 6, 7`.
-/


namespace Strips11
namespace A7Cert2

open Witness

/-! ### A class-A extremal task on `2` variables (`minLen = 3`)

Every effect literal of `actL` occurs in exactly ONE action (4 actions total),
i.e. every blocked set is a half-cube: this is a member of the
`codim <= 1` blocker class whose class maximum is computed exhaustively
in the companion computation (`A7Cert2` realises the value `3`). -/

local instance : Fintype (Action (Fin 2)) :=
  Fintype.ofEquiv (Lit (Fin 2) × Lit (Fin 2))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

def goalL : List (Lit (Fin 2)) := [⟨0, false⟩, ⟨1, true⟩]

def actL : List (Action (Fin 2)) := [
  ⟨⟨0, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩
  ]

def T : Task (Fin 2) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 2)) : ℕ := ∑ v : Fin 2, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 2)) : encv s < 4 := by
  have h : ∀ t : State (Fin 2), encv t < 4 := by decide
  exact h s

def enc (s : State (Fin 2)) : Fin 4 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state (`4` when unreachable),
as a balanced binary decision tree so that one evaluation costs `log2` steps. -/
def rhoN_2 (_ : ℕ) : ℕ := 3
def rhoN_3 (_ : ℕ) : ℕ := 2
def rhoN_1 (i : ℕ) : ℕ := if i < 1 then rhoN_2 i else rhoN_3 i
def rhoN_5 (_ : ℕ) : ℕ := 0
def rhoN_6 (_ : ℕ) : ℕ := 1
def rhoN_4 (i : ℕ) : ℕ := if i < 3 then rhoN_5 i else rhoN_6 i
def rhoN_0 (i : ℕ) : ℕ := if i < 2 then rhoN_1 i else rhoN_4 i

def rho (i : Fin 4) : ℕ := rhoN_0 (i : ℕ)

theorem rho_init : rho (enc T.init) = 3 := by decide

theorem rho_goal : ∀ s : State (Fin 2), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 2)) (a : Action (Fin 2)),
    a ∈ T.acts → s.Sat a.pre → rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 2)) (π : List (Action (Fin 2))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `3`-step plan. -/
def plan : List (Action (Fin 2)) := [
  ⟨⟨0, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨0, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 3 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 3 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 3 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 3` on `2` variables, with `4` actions.** -/
theorem T_minLen : minLen T = 3 := le_antisymm T_minLen_le T_minLen_ge

theorem T_acts_card : T.acts.card = 4 := by decide
theorem T_goal_card : T.goal.card = 2 := by decide

/-- One action per effect literal: the class-A property, checked on the list. -/
theorem actOnePerEff : ∀ l : Lit (Fin 2), (actL.filter (fun a => a.eff = l)).length ≤ 1 := by decide

theorem goal_state_is_2 : ∀ s : State (Fin 2), (∀ l ∈ T.goal, s.Sat l) → encv s = 2 := by decide


end A7Cert2

namespace A7Cert3

open Witness

/-! ### A class-A extremal task on `3` variables (`minLen = 6`)

Every effect literal of `actL` occurs in exactly ONE action (6 actions total),
i.e. every blocked set is a half-cube: this is a member of the
`codim <= 1` blocker class whose class maximum is computed exhaustively
in the companion computation (`A7Cert3` realises the value `6`). -/

local instance : Fintype (Action (Fin 3)) :=
  Fintype.ofEquiv (Lit (Fin 3) × Lit (Fin 3))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

def goalL : List (Lit (Fin 3)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩]

def actL : List (Action (Fin 3)) := [
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩
  ]

def T : Task (Fin 3) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 3)) : ℕ := ∑ v : Fin 3, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 3)) : encv s < 8 := by
  have h : ∀ t : State (Fin 3), encv t < 8 := by decide
  exact h s

def enc (s : State (Fin 3)) : Fin 8 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state (`7` when unreachable),
as a balanced binary decision tree so that one evaluation costs `log2` steps. -/
def rhoN_3 (_ : ℕ) : ℕ := 6
def rhoN_4 (_ : ℕ) : ℕ := 3
def rhoN_2 (i : ℕ) : ℕ := if i < 1 then rhoN_3 i else rhoN_4 i
def rhoN_6 (_ : ℕ) : ℕ := 5
def rhoN_7 (_ : ℕ) : ℕ := 4
def rhoN_5 (i : ℕ) : ℕ := if i < 3 then rhoN_6 i else rhoN_7 i
def rhoN_1 (i : ℕ) : ℕ := if i < 2 then rhoN_2 i else rhoN_5 i
def rhoN_10 (_ : ℕ) : ℕ := 1
def rhoN_11 (_ : ℕ) : ℕ := 2
def rhoN_9 (i : ℕ) : ℕ := if i < 5 then rhoN_10 i else rhoN_11 i
def rhoN_13 (_ : ℕ) : ℕ := 0
def rhoN_14 (_ : ℕ) : ℕ := 5
def rhoN_12 (i : ℕ) : ℕ := if i < 7 then rhoN_13 i else rhoN_14 i
def rhoN_8 (i : ℕ) : ℕ := if i < 6 then rhoN_9 i else rhoN_12 i
def rhoN_0 (i : ℕ) : ℕ := if i < 4 then rhoN_1 i else rhoN_8 i

def rho (i : Fin 8) : ℕ := rhoN_0 (i : ℕ)

theorem rho_init : rho (enc T.init) = 6 := by decide

theorem rho_goal : ∀ s : State (Fin 3), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 3)) (a : Action (Fin 3)),
    a ∈ T.acts → s.Sat a.pre → rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 3)) (π : List (Action (Fin 3))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `6`-step plan. -/
def plan : List (Action (Fin 3)) := [
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 6 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 6 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 6 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 6` on `3` variables, with `6` actions.** -/
theorem T_minLen : minLen T = 6 := le_antisymm T_minLen_le T_minLen_ge

theorem T_acts_card : T.acts.card = 6 := by decide
theorem T_goal_card : T.goal.card = 3 := by decide

/-- One action per effect literal: the class-A property, checked on the list. -/
theorem actOnePerEff : ∀ l : Lit (Fin 3), (actL.filter (fun a => a.eff = l)).length ≤ 1 := by decide

theorem goal_state_is_6 : ∀ s : State (Fin 3), (∀ l ∈ T.goal, s.Sat l) → encv s = 6 := by decide


end A7Cert3

namespace A7Cert4

open Witness

/-! ### A class-A extremal task on `4` variables (`minLen = 14`)

Every effect literal of `actL` occurs in exactly ONE action (8 actions total),
i.e. every blocked set is a half-cube: this is a member of the
`codim <= 1` blocker class whose class maximum is computed exhaustively
in the companion computation (`A7Cert4` realises the value `14`). -/

local instance : Fintype (Action (Fin 4)) :=
  Fintype.ofEquiv (Lit (Fin 4) × Lit (Fin 4))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

def goalL : List (Lit (Fin 4)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩]

def actL : List (Action (Fin 4)) := [
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨3, true⟩⟩
  ]

def T : Task (Fin 4) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 4)) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 4)) : encv s < 16 := by
  have h : ∀ t : State (Fin 4), encv t < 16 := by decide
  exact h s

def enc (s : State (Fin 4)) : Fin 16 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state (`15` when unreachable),
as a balanced binary decision tree so that one evaluation costs `log2` steps. -/
def rhoN_4 (_ : ℕ) : ℕ := 14
def rhoN_5 (_ : ℕ) : ℕ := 3
def rhoN_3 (i : ℕ) : ℕ := if i < 1 then rhoN_4 i else rhoN_5 i
def rhoN_7 (_ : ℕ) : ℕ := 1
def rhoN_8 (_ : ℕ) : ℕ := 2
def rhoN_6 (i : ℕ) : ℕ := if i < 3 then rhoN_7 i else rhoN_8 i
def rhoN_2 (i : ℕ) : ℕ := if i < 2 then rhoN_3 i else rhoN_6 i
def rhoN_11 (_ : ℕ) : ℕ := 7
def rhoN_12 (_ : ℕ) : ℕ := 4
def rhoN_10 (i : ℕ) : ℕ := if i < 5 then rhoN_11 i else rhoN_12 i
def rhoN_14 (_ : ℕ) : ℕ := 8
def rhoN_15 (_ : ℕ) : ℕ := 9
def rhoN_13 (i : ℕ) : ℕ := if i < 7 then rhoN_14 i else rhoN_15 i
def rhoN_9 (i : ℕ) : ℕ := if i < 6 then rhoN_10 i else rhoN_13 i
def rhoN_1 (i : ℕ) : ℕ := if i < 4 then rhoN_2 i else rhoN_9 i
def rhoN_19 (_ : ℕ) : ℕ := 13
def rhoN_20 (_ : ℕ) : ℕ := 12
def rhoN_18 (i : ℕ) : ℕ := if i < 9 then rhoN_19 i else rhoN_20 i
def rhoN_22 (_ : ℕ) : ℕ := 0
def rhoN_23 (_ : ℕ) : ℕ := 11
def rhoN_21 (i : ℕ) : ℕ := if i < 11 then rhoN_22 i else rhoN_23 i
def rhoN_17 (i : ℕ) : ℕ := if i < 10 then rhoN_18 i else rhoN_21 i
def rhoN_26 (_ : ℕ) : ℕ := 6
def rhoN_27 (_ : ℕ) : ℕ := 5
def rhoN_25 (i : ℕ) : ℕ := if i < 13 then rhoN_26 i else rhoN_27 i
def rhoN_29 (_ : ℕ) : ℕ := 7
def rhoN_30 (_ : ℕ) : ℕ := 10
def rhoN_28 (i : ℕ) : ℕ := if i < 15 then rhoN_29 i else rhoN_30 i
def rhoN_24 (i : ℕ) : ℕ := if i < 14 then rhoN_25 i else rhoN_28 i
def rhoN_16 (i : ℕ) : ℕ := if i < 12 then rhoN_17 i else rhoN_24 i
def rhoN_0 (i : ℕ) : ℕ := if i < 8 then rhoN_1 i else rhoN_16 i

def rho (i : Fin 16) : ℕ := rhoN_0 (i : ℕ)

theorem rho_init : rho (enc T.init) = 14 := by decide

theorem rho_goal : ∀ s : State (Fin 4), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 4)) (a : Action (Fin 4)),
    a ∈ T.acts → s.Sat a.pre → rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 4)) (π : List (Action (Fin 4))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `14`-step plan. -/
def plan : List (Action (Fin 4)) := [
  ⟨⟨3, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨3, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 14 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 14 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 14 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 14` on `4` variables, with `8` actions.** -/
theorem T_minLen : minLen T = 14 := le_antisymm T_minLen_le T_minLen_ge

theorem T_acts_card : T.acts.card = 8 := by decide
theorem T_goal_card : T.goal.card = 4 := by decide

/-- One action per effect literal: the class-A property, checked on the list. -/
theorem actOnePerEff : ∀ l : Lit (Fin 4), (actL.filter (fun a => a.eff = l)).length ≤ 1 := by decide

theorem goal_state_is_10 : ∀ s : State (Fin 4), (∀ l ∈ T.goal, s.Sat l) → encv s = 10 := by decide


end A7Cert4

namespace A7Cert5

open Witness

/-! ### A class-A extremal task on `5` variables (`minLen = 24`)

Every effect literal of `actL` occurs in exactly ONE action (10 actions total),
i.e. every blocked set is a half-cube: this is a member of the
`codim <= 1` blocker class whose class maximum is computed exhaustively
in the companion computation (`A7Cert5` realises the value `24`). -/

local instance : Fintype (Action (Fin 5)) :=
  Fintype.ofEquiv (Lit (Fin 5) × Lit (Fin 5))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

def goalL : List (Lit (Fin 5)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, true⟩]

def actL : List (Action (Fin 5)) := [
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩
  ]

def T : Task (Fin 5) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 5)) : ℕ := ∑ v : Fin 5, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 5)) : encv s < 32 := by
  have h : ∀ t : State (Fin 5), encv t < 32 := by decide
  exact h s

def enc (s : State (Fin 5)) : Fin 32 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state (`25` when unreachable),
as a balanced binary decision tree so that one evaluation costs `log2` steps. -/
def rhoN_5 (_ : ℕ) : ℕ := 24
def rhoN_6 (_ : ℕ) : ℕ := 3
def rhoN_4 (i : ℕ) : ℕ := if i < 1 then rhoN_5 i else rhoN_6 i
def rhoN_8 (_ : ℕ) : ℕ := 1
def rhoN_9 (_ : ℕ) : ℕ := 2
def rhoN_7 (i : ℕ) : ℕ := if i < 3 then rhoN_8 i else rhoN_9 i
def rhoN_3 (i : ℕ) : ℕ := if i < 2 then rhoN_4 i else rhoN_7 i
def rhoN_12 (_ : ℕ) : ℕ := 15
def rhoN_13 (_ : ℕ) : ℕ := 12
def rhoN_11 (i : ℕ) : ℕ := if i < 5 then rhoN_12 i else rhoN_13 i
def rhoN_15 (_ : ℕ) : ℕ := 10
def rhoN_16 (_ : ℕ) : ℕ := 11
def rhoN_14 (i : ℕ) : ℕ := if i < 7 then rhoN_15 i else rhoN_16 i
def rhoN_10 (i : ℕ) : ℕ := if i < 6 then rhoN_11 i else rhoN_14 i
def rhoN_2 (i : ℕ) : ℕ := if i < 4 then rhoN_3 i else rhoN_10 i
def rhoN_20 (_ : ℕ) : ℕ := 17
def rhoN_21 (_ : ℕ) : ℕ := 4
def rhoN_19 (i : ℕ) : ℕ := if i < 9 then rhoN_20 i else rhoN_21 i
def rhoN_23 (_ : ℕ) : ℕ := 18
def rhoN_24 (_ : ℕ) : ℕ := 19
def rhoN_22 (i : ℕ) : ℕ := if i < 11 then rhoN_23 i else rhoN_24 i
def rhoN_18 (i : ℕ) : ℕ := if i < 10 then rhoN_19 i else rhoN_22 i
def rhoN_27 (_ : ℕ) : ℕ := 16
def rhoN_28 (_ : ℕ) : ℕ := 5
def rhoN_26 (i : ℕ) : ℕ := if i < 13 then rhoN_27 i else rhoN_28 i
def rhoN_30 (_ : ℕ) : ℕ := 17
def rhoN_31 (_ : ℕ) : ℕ := 18
def rhoN_29 (i : ℕ) : ℕ := if i < 15 then rhoN_30 i else rhoN_31 i
def rhoN_25 (i : ℕ) : ℕ := if i < 14 then rhoN_26 i else rhoN_29 i
def rhoN_17 (i : ℕ) : ℕ := if i < 12 then rhoN_18 i else rhoN_25 i
def rhoN_1 (i : ℕ) : ℕ := if i < 8 then rhoN_2 i else rhoN_17 i
def rhoN_36 (_ : ℕ) : ℕ := 23
def rhoN_37 (_ : ℕ) : ℕ := 22
def rhoN_35 (i : ℕ) : ℕ := if i < 17 then rhoN_36 i else rhoN_37 i
def rhoN_39 (_ : ℕ) : ℕ := 0
def rhoN_40 (_ : ℕ) : ℕ := 21
def rhoN_38 (i : ℕ) : ℕ := if i < 19 then rhoN_39 i else rhoN_40 i
def rhoN_34 (i : ℕ) : ℕ := if i < 18 then rhoN_35 i else rhoN_38 i
def rhoN_43 (_ : ℕ) : ℕ := 14
def rhoN_44 (_ : ℕ) : ℕ := 13
def rhoN_42 (i : ℕ) : ℕ := if i < 21 then rhoN_43 i else rhoN_44 i
def rhoN_46 (_ : ℕ) : ℕ := 9
def rhoN_47 (_ : ℕ) : ℕ := 12
def rhoN_45 (i : ℕ) : ℕ := if i < 23 then rhoN_46 i else rhoN_47 i
def rhoN_41 (i : ℕ) : ℕ := if i < 22 then rhoN_42 i else rhoN_45 i
def rhoN_33 (i : ℕ) : ℕ := if i < 20 then rhoN_34 i else rhoN_41 i
def rhoN_51 (_ : ℕ) : ℕ := 8
def rhoN_52 (_ : ℕ) : ℕ := 7
def rhoN_50 (i : ℕ) : ℕ := if i < 25 then rhoN_51 i else rhoN_52 i
def rhoN_54 (_ : ℕ) : ℕ := 9
def rhoN_55 (_ : ℕ) : ℕ := 20
def rhoN_53 (i : ℕ) : ℕ := if i < 27 then rhoN_54 i else rhoN_55 i
def rhoN_49 (i : ℕ) : ℕ := if i < 26 then rhoN_50 i else rhoN_53 i
def rhoN_58 (_ : ℕ) : ℕ := 7
def rhoN_59 (_ : ℕ) : ℕ := 6
def rhoN_57 (i : ℕ) : ℕ := if i < 29 then rhoN_58 i else rhoN_59 i
def rhoN_61 (_ : ℕ) : ℕ := 8
def rhoN_62 (_ : ℕ) : ℕ := 19
def rhoN_60 (i : ℕ) : ℕ := if i < 31 then rhoN_61 i else rhoN_62 i
def rhoN_56 (i : ℕ) : ℕ := if i < 30 then rhoN_57 i else rhoN_60 i
def rhoN_48 (i : ℕ) : ℕ := if i < 28 then rhoN_49 i else rhoN_56 i
def rhoN_32 (i : ℕ) : ℕ := if i < 24 then rhoN_33 i else rhoN_48 i
def rhoN_0 (i : ℕ) : ℕ := if i < 16 then rhoN_1 i else rhoN_32 i

def rho (i : Fin 32) : ℕ := rhoN_0 (i : ℕ)

theorem rho_init : rho (enc T.init) = 24 := by decide

theorem rho_goal : ∀ s : State (Fin 5), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 5)) (a : Action (Fin 5)),
    a ∈ T.acts → s.Sat a.pre → rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 5)) (π : List (Action (Fin 5))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `24`-step plan. -/
def plan : List (Action (Fin 5)) := [
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 24 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 24 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 24 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 24` on `5` variables, with `10` actions.** -/
theorem T_minLen : minLen T = 24 := le_antisymm T_minLen_le T_minLen_ge

theorem T_acts_card : T.acts.card = 10 := by decide
theorem T_goal_card : T.goal.card = 5 := by decide

/-- One action per effect literal: the class-A property, checked on the list. -/
theorem actOnePerEff : ∀ l : Lit (Fin 5), (actL.filter (fun a => a.eff = l)).length ≤ 1 := by decide

theorem goal_state_is_18 : ∀ s : State (Fin 5), (∀ l ∈ T.goal, s.Sat l) → encv s = 18 := by decide


end A7Cert5

namespace A7Cert6

open Witness

/-! ### A class-A extremal task on `6` variables (`minLen = 31`)

Every effect literal of `actL` occurs in exactly ONE action (12 actions total),
i.e. every blocked set is a half-cube: this is a member of the
`codim <= 1` blocker class whose class maximum is computed exhaustively
in the companion computation (`A7Cert6` realises the value `31`). -/

local instance : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

def goalL : List (Lit (Fin 6)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, false⟩]

def actL : List (Action (Fin 6)) := [
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, true⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, false⟩, ⟨5, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩
  ]

def T : Task (Fin 6) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state (`32` when unreachable),
as a balanced binary decision tree so that one evaluation costs `log2` steps. -/
def rhoN_6 (_ : ℕ) : ℕ := 31
def rhoN_7 (_ : ℕ) : ℕ := 2
def rhoN_5 (i : ℕ) : ℕ := if i < 1 then rhoN_6 i else rhoN_7 i
def rhoN_9 (_ : ℕ) : ℕ := 4
def rhoN_10 (_ : ℕ) : ℕ := 3
def rhoN_8 (i : ℕ) : ℕ := if i < 3 then rhoN_9 i else rhoN_10 i
def rhoN_4 (i : ℕ) : ℕ := if i < 2 then rhoN_5 i else rhoN_8 i
def rhoN_13 (_ : ℕ) : ℕ := 30
def rhoN_14 (_ : ℕ) : ℕ := 1
def rhoN_12 (i : ℕ) : ℕ := if i < 5 then rhoN_13 i else rhoN_14 i
def rhoN_16 (_ : ℕ) : ℕ := 3
def rhoN_17 (_ : ℕ) : ℕ := 2
def rhoN_15 (i : ℕ) : ℕ := if i < 7 then rhoN_16 i else rhoN_17 i
def rhoN_11 (i : ℕ) : ℕ := if i < 6 then rhoN_12 i else rhoN_15 i
def rhoN_3 (i : ℕ) : ℕ := if i < 4 then rhoN_4 i else rhoN_11 i
def rhoN_21 (_ : ℕ) : ℕ := 6
def rhoN_22 (_ : ℕ) : ℕ := 1
def rhoN_20 (i : ℕ) : ℕ := if i < 9 then rhoN_21 i else rhoN_22 i
def rhoN_24 (_ : ℕ) : ℕ := 5
def rhoN_25 (_ : ℕ) : ℕ := 4
def rhoN_23 (i : ℕ) : ℕ := if i < 11 then rhoN_24 i else rhoN_25 i
def rhoN_19 (i : ℕ) : ℕ := if i < 10 then rhoN_20 i else rhoN_23 i
def rhoN_28 (_ : ℕ) : ℕ := 29
def rhoN_29 (_ : ℕ) : ℕ := 0
def rhoN_27 (i : ℕ) : ℕ := if i < 13 then rhoN_28 i else rhoN_29 i
def rhoN_31 (_ : ℕ) : ℕ := 28
def rhoN_32 (_ : ℕ) : ℕ := 27
def rhoN_30 (i : ℕ) : ℕ := if i < 15 then rhoN_31 i else rhoN_32 i
def rhoN_26 (i : ℕ) : ℕ := if i < 14 then rhoN_27 i else rhoN_30 i
def rhoN_18 (i : ℕ) : ℕ := if i < 12 then rhoN_19 i else rhoN_26 i
def rhoN_2 (i : ℕ) : ℕ := if i < 8 then rhoN_3 i else rhoN_18 i
def rhoN_37 (_ : ℕ) : ℕ := 20
def rhoN_38 (_ : ℕ) : ℕ := 13
def rhoN_36 (i : ℕ) : ℕ := if i < 17 then rhoN_37 i else rhoN_38 i
def rhoN_40 (_ : ℕ) : ℕ := 15
def rhoN_41 (_ : ℕ) : ℕ := 14
def rhoN_39 (i : ℕ) : ℕ := if i < 19 then rhoN_40 i else rhoN_41 i
def rhoN_35 (i : ℕ) : ℕ := if i < 18 then rhoN_36 i else rhoN_39 i
def rhoN_44 (_ : ℕ) : ℕ := 19
def rhoN_45 (_ : ℕ) : ℕ := 12
def rhoN_43 (i : ℕ) : ℕ := if i < 21 then rhoN_44 i else rhoN_45 i
def rhoN_47 (_ : ℕ) : ℕ := 14
def rhoN_48 (_ : ℕ) : ℕ := 13
def rhoN_46 (i : ℕ) : ℕ := if i < 23 then rhoN_47 i else rhoN_48 i
def rhoN_42 (i : ℕ) : ℕ := if i < 22 then rhoN_43 i else rhoN_46 i
def rhoN_34 (i : ℕ) : ℕ := if i < 20 then rhoN_35 i else rhoN_42 i
def rhoN_52 (_ : ℕ) : ℕ := 17
def rhoN_53 (_ : ℕ) : ℕ := 10
def rhoN_51 (i : ℕ) : ℕ := if i < 25 then rhoN_52 i else rhoN_53 i
def rhoN_55 (_ : ℕ) : ℕ := 16
def rhoN_56 (_ : ℕ) : ℕ := 15
def rhoN_54 (i : ℕ) : ℕ := if i < 27 then rhoN_55 i else rhoN_56 i
def rhoN_50 (i : ℕ) : ℕ := if i < 26 then rhoN_51 i else rhoN_54 i
def rhoN_59 (_ : ℕ) : ℕ := 18
def rhoN_60 (_ : ℕ) : ℕ := 11
def rhoN_58 (i : ℕ) : ℕ := if i < 29 then rhoN_59 i else rhoN_60 i
def rhoN_62 (_ : ℕ) : ℕ := 17
def rhoN_63 (_ : ℕ) : ℕ := 16
def rhoN_61 (i : ℕ) : ℕ := if i < 31 then rhoN_62 i else rhoN_63 i
def rhoN_57 (i : ℕ) : ℕ := if i < 30 then rhoN_58 i else rhoN_61 i
def rhoN_49 (i : ℕ) : ℕ := if i < 28 then rhoN_50 i else rhoN_57 i
def rhoN_33 (i : ℕ) : ℕ := if i < 24 then rhoN_34 i else rhoN_49 i
def rhoN_1 (i : ℕ) : ℕ := if i < 16 then rhoN_2 i else rhoN_33 i
def rhoN_69 (_ : ℕ) : ℕ := 22
def rhoN_70 (_ : ℕ) : ℕ := 23
def rhoN_68 (i : ℕ) : ℕ := if i < 33 then rhoN_69 i else rhoN_70 i
def rhoN_72 (_ : ℕ) : ℕ := 5
def rhoN_73 (_ : ℕ) : ℕ := 24
def rhoN_71 (i : ℕ) : ℕ := if i < 35 then rhoN_72 i else rhoN_73 i
def rhoN_67 (i : ℕ) : ℕ := if i < 34 then rhoN_68 i else rhoN_71 i
def rhoN_76 (_ : ℕ) : ℕ := 11
def rhoN_77 (_ : ℕ) : ℕ := 12
def rhoN_75 (i : ℕ) : ℕ := if i < 37 then rhoN_76 i else rhoN_77 i
def rhoN_79 (_ : ℕ) : ℕ := 4
def rhoN_80 (_ : ℕ) : ℕ := 13
def rhoN_78 (i : ℕ) : ℕ := if i < 39 then rhoN_79 i else rhoN_80 i
def rhoN_74 (i : ℕ) : ℕ := if i < 38 then rhoN_75 i else rhoN_78 i
def rhoN_66 (i : ℕ) : ℕ := if i < 36 then rhoN_67 i else rhoN_74 i
def rhoN_84 (_ : ℕ) : ℕ := 7
def rhoN_85 (_ : ℕ) : ℕ := 8
def rhoN_83 (i : ℕ) : ℕ := if i < 41 then rhoN_84 i else rhoN_85 i
def rhoN_87 (_ : ℕ) : ℕ := 6
def rhoN_88 (_ : ℕ) : ℕ := 25
def rhoN_86 (i : ℕ) : ℕ := if i < 43 then rhoN_87 i else rhoN_88 i
def rhoN_82 (i : ℕ) : ℕ := if i < 42 then rhoN_83 i else rhoN_86 i
def rhoN_91 (_ : ℕ) : ℕ := 10
def rhoN_92 (_ : ℕ) : ℕ := 11
def rhoN_90 (i : ℕ) : ℕ := if i < 45 then rhoN_91 i else rhoN_92 i
def rhoN_94 (_ : ℕ) : ℕ := 9
def rhoN_95 (_ : ℕ) : ℕ := 26
def rhoN_93 (i : ℕ) : ℕ := if i < 47 then rhoN_94 i else rhoN_95 i
def rhoN_89 (i : ℕ) : ℕ := if i < 46 then rhoN_90 i else rhoN_93 i
def rhoN_81 (i : ℕ) : ℕ := if i < 44 then rhoN_82 i else rhoN_89 i
def rhoN_65 (i : ℕ) : ℕ := if i < 40 then rhoN_66 i else rhoN_81 i
def rhoN_100 (_ : ℕ) : ℕ := 21
def rhoN_101 (_ : ℕ) : ℕ := 22
def rhoN_99 (i : ℕ) : ℕ := if i < 49 then rhoN_100 i else rhoN_101 i
def rhoN_103 (_ : ℕ) : ℕ := 6
def rhoN_104 (_ : ℕ) : ℕ := 23
def rhoN_102 (i : ℕ) : ℕ := if i < 51 then rhoN_103 i else rhoN_104 i
def rhoN_98 (i : ℕ) : ℕ := if i < 50 then rhoN_99 i else rhoN_102 i
def rhoN_107 (_ : ℕ) : ℕ := 10
def rhoN_108 (_ : ℕ) : ℕ := 11
def rhoN_106 (i : ℕ) : ℕ := if i < 53 then rhoN_107 i else rhoN_108 i
def rhoN_110 (_ : ℕ) : ℕ := 5
def rhoN_111 (_ : ℕ) : ℕ := 12
def rhoN_109 (i : ℕ) : ℕ := if i < 55 then rhoN_110 i else rhoN_111 i
def rhoN_105 (i : ℕ) : ℕ := if i < 54 then rhoN_106 i else rhoN_109 i
def rhoN_97 (i : ℕ) : ℕ := if i < 52 then rhoN_98 i else rhoN_105 i
def rhoN_115 (_ : ℕ) : ℕ := 8
def rhoN_116 (_ : ℕ) : ℕ := 9
def rhoN_114 (i : ℕ) : ℕ := if i < 57 then rhoN_115 i else rhoN_116 i
def rhoN_118 (_ : ℕ) : ℕ := 7
def rhoN_119 (_ : ℕ) : ℕ := 24
def rhoN_117 (i : ℕ) : ℕ := if i < 59 then rhoN_118 i else rhoN_119 i
def rhoN_113 (i : ℕ) : ℕ := if i < 58 then rhoN_114 i else rhoN_117 i
def rhoN_122 (_ : ℕ) : ℕ := 9
def rhoN_123 (_ : ℕ) : ℕ := 10
def rhoN_121 (i : ℕ) : ℕ := if i < 61 then rhoN_122 i else rhoN_123 i
def rhoN_125 (_ : ℕ) : ℕ := 8
def rhoN_126 (_ : ℕ) : ℕ := 25
def rhoN_124 (i : ℕ) : ℕ := if i < 63 then rhoN_125 i else rhoN_126 i
def rhoN_120 (i : ℕ) : ℕ := if i < 62 then rhoN_121 i else rhoN_124 i
def rhoN_112 (i : ℕ) : ℕ := if i < 60 then rhoN_113 i else rhoN_120 i
def rhoN_96 (i : ℕ) : ℕ := if i < 56 then rhoN_97 i else rhoN_112 i
def rhoN_64 (i : ℕ) : ℕ := if i < 48 then rhoN_65 i else rhoN_96 i
def rhoN_0 (i : ℕ) : ℕ := if i < 32 then rhoN_1 i else rhoN_64 i

def rho (i : Fin 64) : ℕ := rhoN_0 (i : ℕ)

theorem rho_init : rho (enc T.init) = 31 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)),
    a ∈ T.acts → s.Sat a.pre → rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `31`-step plan. -/
def plan : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 31 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 31 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 31 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 31` on `6` variables, with `12` actions.** -/
theorem T_minLen : minLen T = 31 := le_antisymm T_minLen_le T_minLen_ge

theorem T_acts_card : T.acts.card = 12 := by decide
theorem T_goal_card : T.goal.card = 6 := by decide

/-- One action per effect literal: the class-A property, checked on the list. -/
theorem actOnePerEff : ∀ l : Lit (Fin 6), (actL.filter (fun a => a.eff = l)).length ≤ 1 := by decide

theorem goal_state_is_13 : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → encv s = 13 := by decide


end A7Cert6

namespace A7Cert7

open Witness

/-! ### A class-A extremal task on `7` variables (`minLen = 41`)

Every effect literal of `actL` occurs in exactly ONE action (14 actions total),
i.e. every blocked set is a half-cube: this is a member of the
`codim <= 1` blocker class whose class maximum is computed exhaustively
in the companion computation (`A7Cert7` realises the value `41`). -/

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

def goalL : List (Lit (Fin 7)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, false⟩]

def actL : List (Action (Fin 7)) := [
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, true⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨6, true⟩⟩
  ]

def T : Task (Fin 7) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state (`42` when unreachable),
as a balanced binary decision tree so that one evaluation costs `log2` steps. -/
def rhoN_7 (_ : ℕ) : ℕ := 41
def rhoN_8 (_ : ℕ) : ℕ := 34
def rhoN_6 (i : ℕ) : ℕ := if i < 1 then rhoN_7 i else rhoN_8 i
def rhoN_10 (_ : ℕ) : ℕ := 30
def rhoN_11 (_ : ℕ) : ℕ := 23
def rhoN_9 (i : ℕ) : ℕ := if i < 3 then rhoN_10 i else rhoN_11 i
def rhoN_5 (i : ℕ) : ℕ := if i < 2 then rhoN_6 i else rhoN_9 i
def rhoN_14 (_ : ℕ) : ℕ := 38
def rhoN_15 (_ : ℕ) : ℕ := 5
def rhoN_13 (i : ℕ) : ℕ := if i < 5 then rhoN_14 i else rhoN_15 i
def rhoN_17 (_ : ℕ) : ℕ := 27
def rhoN_18 (_ : ℕ) : ℕ := 6
def rhoN_16 (i : ℕ) : ℕ := if i < 7 then rhoN_17 i else rhoN_18 i
def rhoN_12 (i : ℕ) : ℕ := if i < 6 then rhoN_13 i else rhoN_16 i
def rhoN_4 (i : ℕ) : ℕ := if i < 4 then rhoN_5 i else rhoN_12 i
def rhoN_22 (_ : ℕ) : ℕ := 32
def rhoN_23 (_ : ℕ) : ℕ := 33
def rhoN_21 (i : ℕ) : ℕ := if i < 9 then rhoN_22 i else rhoN_23 i
def rhoN_25 (_ : ℕ) : ℕ := 31
def rhoN_26 (_ : ℕ) : ℕ := 32
def rhoN_24 (i : ℕ) : ℕ := if i < 11 then rhoN_25 i else rhoN_26 i
def rhoN_20 (i : ℕ) : ℕ := if i < 10 then rhoN_21 i else rhoN_24 i
def rhoN_29 (_ : ℕ) : ℕ := 3
def rhoN_30 (_ : ℕ) : ℕ := 4
def rhoN_28 (i : ℕ) : ℕ := if i < 13 then rhoN_29 i else rhoN_30 i
def rhoN_32 (_ : ℕ) : ℕ := 28
def rhoN_33 (_ : ℕ) : ℕ := 29
def rhoN_31 (i : ℕ) : ℕ := if i < 15 then rhoN_32 i else rhoN_33 i
def rhoN_27 (i : ℕ) : ℕ := if i < 14 then rhoN_28 i else rhoN_31 i
def rhoN_19 (i : ℕ) : ℕ := if i < 12 then rhoN_20 i else rhoN_27 i
def rhoN_3 (i : ℕ) : ℕ := if i < 8 then rhoN_4 i else rhoN_19 i
def rhoN_38 (_ : ℕ) : ℕ := 40
def rhoN_39 (_ : ℕ) : ℕ := 33
def rhoN_37 (i : ℕ) : ℕ := if i < 17 then rhoN_38 i else rhoN_39 i
def rhoN_41 (_ : ℕ) : ℕ := 29
def rhoN_42 (_ : ℕ) : ℕ := 10
def rhoN_40 (i : ℕ) : ℕ := if i < 19 then rhoN_41 i else rhoN_42 i
def rhoN_36 (i : ℕ) : ℕ := if i < 18 then rhoN_37 i else rhoN_40 i
def rhoN_45 (_ : ℕ) : ℕ := 39
def rhoN_46 (_ : ℕ) : ℕ := 32
def rhoN_44 (i : ℕ) : ℕ := if i < 21 then rhoN_45 i else rhoN_46 i
def rhoN_48 (_ : ℕ) : ℕ := 28
def rhoN_49 (_ : ℕ) : ℕ := 9
def rhoN_47 (i : ℕ) : ℕ := if i < 23 then rhoN_48 i else rhoN_49 i
def rhoN_43 (i : ℕ) : ℕ := if i < 22 then rhoN_44 i else rhoN_47 i
def rhoN_35 (i : ℕ) : ℕ := if i < 20 then rhoN_36 i else rhoN_43 i
def rhoN_53 (_ : ℕ) : ℕ := 31
def rhoN_54 (_ : ℕ) : ℕ := 32
def rhoN_52 (i : ℕ) : ℕ := if i < 25 then rhoN_53 i else rhoN_54 i
def rhoN_56 (_ : ℕ) : ℕ := 30
def rhoN_57 (_ : ℕ) : ℕ := 31
def rhoN_55 (i : ℕ) : ℕ := if i < 27 then rhoN_56 i else rhoN_57 i
def rhoN_51 (i : ℕ) : ℕ := if i < 26 then rhoN_52 i else rhoN_55 i
def rhoN_60 (_ : ℕ) : ℕ := 30
def rhoN_61 (_ : ℕ) : ℕ := 31
def rhoN_59 (i : ℕ) : ℕ := if i < 29 then rhoN_60 i else rhoN_61 i
def rhoN_63 (_ : ℕ) : ℕ := 29
def rhoN_64 (_ : ℕ) : ℕ := 30
def rhoN_62 (i : ℕ) : ℕ := if i < 31 then rhoN_63 i else rhoN_64 i
def rhoN_58 (i : ℕ) : ℕ := if i < 30 then rhoN_59 i else rhoN_62 i
def rhoN_50 (i : ℕ) : ℕ := if i < 28 then rhoN_51 i else rhoN_58 i
def rhoN_34 (i : ℕ) : ℕ := if i < 24 then rhoN_35 i else rhoN_50 i
def rhoN_2 (i : ℕ) : ℕ := if i < 16 then rhoN_3 i else rhoN_34 i
def rhoN_70 (_ : ℕ) : ℕ := 36
def rhoN_71 (_ : ℕ) : ℕ := 35
def rhoN_69 (i : ℕ) : ℕ := if i < 33 then rhoN_70 i else rhoN_71 i
def rhoN_73 (_ : ℕ) : ℕ := 25
def rhoN_74 (_ : ℕ) : ℕ := 24
def rhoN_72 (i : ℕ) : ℕ := if i < 35 then rhoN_73 i else rhoN_74 i
def rhoN_68 (i : ℕ) : ℕ := if i < 34 then rhoN_69 i else rhoN_72 i
def rhoN_77 (_ : ℕ) : ℕ := 37
def rhoN_78 (_ : ℕ) : ℕ := 36
def rhoN_76 (i : ℕ) : ℕ := if i < 37 then rhoN_77 i else rhoN_78 i
def rhoN_80 (_ : ℕ) : ℕ := 26
def rhoN_81 (_ : ℕ) : ℕ := 25
def rhoN_79 (i : ℕ) : ℕ := if i < 39 then rhoN_80 i else rhoN_81 i
def rhoN_75 (i : ℕ) : ℕ := if i < 38 then rhoN_76 i else rhoN_79 i
def rhoN_67 (i : ℕ) : ℕ := if i < 36 then rhoN_68 i else rhoN_75 i
def rhoN_85 (_ : ℕ) : ℕ := 1
def rhoN_86 (_ : ℕ) : ℕ := 34
def rhoN_84 (i : ℕ) : ℕ := if i < 41 then rhoN_85 i else rhoN_86 i
def rhoN_88 (_ : ℕ) : ℕ := 26
def rhoN_89 (_ : ℕ) : ℕ := 33
def rhoN_87 (i : ℕ) : ℕ := if i < 43 then rhoN_88 i else rhoN_89 i
def rhoN_83 (i : ℕ) : ℕ := if i < 42 then rhoN_84 i else rhoN_87 i
def rhoN_92 (_ : ℕ) : ℕ := 2
def rhoN_93 (_ : ℕ) : ℕ := 35
def rhoN_91 (i : ℕ) : ℕ := if i < 45 then rhoN_92 i else rhoN_93 i
def rhoN_95 (_ : ℕ) : ℕ := 27
def rhoN_96 (_ : ℕ) : ℕ := 34
def rhoN_94 (i : ℕ) : ℕ := if i < 47 then rhoN_95 i else rhoN_96 i
def rhoN_90 (i : ℕ) : ℕ := if i < 46 then rhoN_91 i else rhoN_94 i
def rhoN_82 (i : ℕ) : ℕ := if i < 44 then rhoN_83 i else rhoN_90 i
def rhoN_66 (i : ℕ) : ℕ := if i < 40 then rhoN_67 i else rhoN_82 i
def rhoN_101 (_ : ℕ) : ℕ := 35
def rhoN_102 (_ : ℕ) : ℕ := 34
def rhoN_100 (i : ℕ) : ℕ := if i < 49 then rhoN_101 i else rhoN_102 i
def rhoN_104 (_ : ℕ) : ℕ := 12
def rhoN_105 (_ : ℕ) : ℕ := 11
def rhoN_103 (i : ℕ) : ℕ := if i < 51 then rhoN_104 i else rhoN_105 i
def rhoN_99 (i : ℕ) : ℕ := if i < 50 then rhoN_100 i else rhoN_103 i
def rhoN_108 (_ : ℕ) : ℕ := 38
def rhoN_109 (_ : ℕ) : ℕ := 37
def rhoN_107 (i : ℕ) : ℕ := if i < 53 then rhoN_108 i else rhoN_109 i
def rhoN_111 (_ : ℕ) : ℕ := 27
def rhoN_112 (_ : ℕ) : ℕ := 26
def rhoN_110 (i : ℕ) : ℕ := if i < 55 then rhoN_111 i else rhoN_112 i
def rhoN_106 (i : ℕ) : ℕ := if i < 54 then rhoN_107 i else rhoN_110 i
def rhoN_98 (i : ℕ) : ℕ := if i < 52 then rhoN_99 i else rhoN_106 i
def rhoN_116 (_ : ℕ) : ℕ := 0
def rhoN_117 (_ : ℕ) : ℕ := 33
def rhoN_115 (i : ℕ) : ℕ := if i < 57 then rhoN_116 i else rhoN_117 i
def rhoN_119 (_ : ℕ) : ℕ := 13
def rhoN_120 (_ : ℕ) : ℕ := 32
def rhoN_118 (i : ℕ) : ℕ := if i < 59 then rhoN_119 i else rhoN_120 i
def rhoN_114 (i : ℕ) : ℕ := if i < 58 then rhoN_115 i else rhoN_118 i
def rhoN_123 (_ : ℕ) : ℕ := 29
def rhoN_124 (_ : ℕ) : ℕ := 36
def rhoN_122 (i : ℕ) : ℕ := if i < 61 then rhoN_123 i else rhoN_124 i
def rhoN_126 (_ : ℕ) : ℕ := 28
def rhoN_127 (_ : ℕ) : ℕ := 35
def rhoN_125 (i : ℕ) : ℕ := if i < 63 then rhoN_126 i else rhoN_127 i
def rhoN_121 (i : ℕ) : ℕ := if i < 62 then rhoN_122 i else rhoN_125 i
def rhoN_113 (i : ℕ) : ℕ := if i < 60 then rhoN_114 i else rhoN_121 i
def rhoN_97 (i : ℕ) : ℕ := if i < 56 then rhoN_98 i else rhoN_113 i
def rhoN_65 (i : ℕ) : ℕ := if i < 48 then rhoN_66 i else rhoN_97 i
def rhoN_1 (i : ℕ) : ℕ := if i < 32 then rhoN_2 i else rhoN_65 i
def rhoN_134 (_ : ℕ) : ℕ := 28
def rhoN_135 (_ : ℕ) : ℕ := 21
def rhoN_133 (i : ℕ) : ℕ := if i < 65 then rhoN_134 i else rhoN_135 i
def rhoN_137 (_ : ℕ) : ℕ := 29
def rhoN_138 (_ : ℕ) : ℕ := 22
def rhoN_136 (i : ℕ) : ℕ := if i < 67 then rhoN_137 i else rhoN_138 i
def rhoN_132 (i : ℕ) : ℕ := if i < 66 then rhoN_133 i else rhoN_136 i
def rhoN_141 (_ : ℕ) : ℕ := 25
def rhoN_142 (_ : ℕ) : ℕ := 18
def rhoN_140 (i : ℕ) : ℕ := if i < 69 then rhoN_141 i else rhoN_142 i
def rhoN_144 (_ : ℕ) : ℕ := 26
def rhoN_145 (_ : ℕ) : ℕ := 7
def rhoN_143 (i : ℕ) : ℕ := if i < 71 then rhoN_144 i else rhoN_145 i
def rhoN_139 (i : ℕ) : ℕ := if i < 70 then rhoN_140 i else rhoN_143 i
def rhoN_131 (i : ℕ) : ℕ := if i < 68 then rhoN_132 i else rhoN_139 i
def rhoN_149 (_ : ℕ) : ℕ := 19
def rhoN_150 (_ : ℕ) : ℕ := 20
def rhoN_148 (i : ℕ) : ℕ := if i < 73 then rhoN_149 i else rhoN_150 i
def rhoN_152 (_ : ℕ) : ℕ := 30
def rhoN_153 (_ : ℕ) : ℕ := 31
def rhoN_151 (i : ℕ) : ℕ := if i < 75 then rhoN_152 i else rhoN_153 i
def rhoN_147 (i : ℕ) : ℕ := if i < 74 then rhoN_148 i else rhoN_151 i
def rhoN_156 (_ : ℕ) : ℕ := 16
def rhoN_157 (_ : ℕ) : ℕ := 17
def rhoN_155 (i : ℕ) : ℕ := if i < 77 then rhoN_156 i else rhoN_157 i
def rhoN_159 (_ : ℕ) : ℕ := 27
def rhoN_160 (_ : ℕ) : ℕ := 28
def rhoN_158 (i : ℕ) : ℕ := if i < 79 then rhoN_159 i else rhoN_160 i
def rhoN_154 (i : ℕ) : ℕ := if i < 78 then rhoN_155 i else rhoN_158 i
def rhoN_146 (i : ℕ) : ℕ := if i < 76 then rhoN_147 i else rhoN_154 i
def rhoN_130 (i : ℕ) : ℕ := if i < 72 then rhoN_131 i else rhoN_146 i
def rhoN_165 (_ : ℕ) : ℕ := 27
def rhoN_166 (_ : ℕ) : ℕ := 20
def rhoN_164 (i : ℕ) : ℕ := if i < 81 then rhoN_165 i else rhoN_166 i
def rhoN_168 (_ : ℕ) : ℕ := 28
def rhoN_169 (_ : ℕ) : ℕ := 9
def rhoN_167 (i : ℕ) : ℕ := if i < 83 then rhoN_168 i else rhoN_169 i
def rhoN_163 (i : ℕ) : ℕ := if i < 82 then rhoN_164 i else rhoN_167 i
def rhoN_172 (_ : ℕ) : ℕ := 26
def rhoN_173 (_ : ℕ) : ℕ := 19
def rhoN_171 (i : ℕ) : ℕ := if i < 85 then rhoN_172 i else rhoN_173 i
def rhoN_175 (_ : ℕ) : ℕ := 27
def rhoN_176 (_ : ℕ) : ℕ := 8
def rhoN_174 (i : ℕ) : ℕ := if i < 87 then rhoN_175 i else rhoN_176 i
def rhoN_170 (i : ℕ) : ℕ := if i < 86 then rhoN_171 i else rhoN_174 i
def rhoN_162 (i : ℕ) : ℕ := if i < 84 then rhoN_163 i else rhoN_170 i
def rhoN_180 (_ : ℕ) : ℕ := 18
def rhoN_181 (_ : ℕ) : ℕ := 19
def rhoN_179 (i : ℕ) : ℕ := if i < 89 then rhoN_180 i else rhoN_181 i
def rhoN_183 (_ : ℕ) : ℕ := 29
def rhoN_184 (_ : ℕ) : ℕ := 30
def rhoN_182 (i : ℕ) : ℕ := if i < 91 then rhoN_183 i else rhoN_184 i
def rhoN_178 (i : ℕ) : ℕ := if i < 90 then rhoN_179 i else rhoN_182 i
def rhoN_187 (_ : ℕ) : ℕ := 17
def rhoN_188 (_ : ℕ) : ℕ := 18
def rhoN_186 (i : ℕ) : ℕ := if i < 93 then rhoN_187 i else rhoN_188 i
def rhoN_190 (_ : ℕ) : ℕ := 28
def rhoN_191 (_ : ℕ) : ℕ := 29
def rhoN_189 (i : ℕ) : ℕ := if i < 95 then rhoN_190 i else rhoN_191 i
def rhoN_185 (i : ℕ) : ℕ := if i < 94 then rhoN_186 i else rhoN_189 i
def rhoN_177 (i : ℕ) : ℕ := if i < 92 then rhoN_178 i else rhoN_185 i
def rhoN_161 (i : ℕ) : ℕ := if i < 88 then rhoN_162 i else rhoN_177 i
def rhoN_129 (i : ℕ) : ℕ := if i < 80 then rhoN_130 i else rhoN_161 i
def rhoN_197 (_ : ℕ) : ℕ := 23
def rhoN_198 (_ : ℕ) : ℕ := 22
def rhoN_196 (i : ℕ) : ℕ := if i < 97 then rhoN_197 i else rhoN_198 i
def rhoN_200 (_ : ℕ) : ℕ := 24
def rhoN_201 (_ : ℕ) : ℕ := 23
def rhoN_199 (i : ℕ) : ℕ := if i < 99 then rhoN_200 i else rhoN_201 i
def rhoN_195 (i : ℕ) : ℕ := if i < 98 then rhoN_196 i else rhoN_199 i
def rhoN_204 (_ : ℕ) : ℕ := 24
def rhoN_205 (_ : ℕ) : ℕ := 23
def rhoN_203 (i : ℕ) : ℕ := if i < 101 then rhoN_204 i else rhoN_205 i
def rhoN_207 (_ : ℕ) : ℕ := 25
def rhoN_208 (_ : ℕ) : ℕ := 24
def rhoN_206 (i : ℕ) : ℕ := if i < 103 then rhoN_207 i else rhoN_208 i
def rhoN_202 (i : ℕ) : ℕ := if i < 102 then rhoN_203 i else rhoN_206 i
def rhoN_194 (i : ℕ) : ℕ := if i < 100 then rhoN_195 i else rhoN_202 i
def rhoN_212 (_ : ℕ) : ℕ := 14
def rhoN_213 (_ : ℕ) : ℕ := 21
def rhoN_211 (i : ℕ) : ℕ := if i < 105 then rhoN_212 i else rhoN_213 i
def rhoN_215 (_ : ℕ) : ℕ := 25
def rhoN_216 (_ : ℕ) : ℕ := 32
def rhoN_214 (i : ℕ) : ℕ := if i < 107 then rhoN_215 i else rhoN_216 i
def rhoN_210 (i : ℕ) : ℕ := if i < 106 then rhoN_211 i else rhoN_214 i
def rhoN_219 (_ : ℕ) : ℕ := 15
def rhoN_220 (_ : ℕ) : ℕ := 22
def rhoN_218 (i : ℕ) : ℕ := if i < 109 then rhoN_219 i else rhoN_220 i
def rhoN_222 (_ : ℕ) : ℕ := 26
def rhoN_223 (_ : ℕ) : ℕ := 33
def rhoN_221 (i : ℕ) : ℕ := if i < 111 then rhoN_222 i else rhoN_223 i
def rhoN_217 (i : ℕ) : ℕ := if i < 110 then rhoN_218 i else rhoN_221 i
def rhoN_209 (i : ℕ) : ℕ := if i < 108 then rhoN_210 i else rhoN_217 i
def rhoN_193 (i : ℕ) : ℕ := if i < 104 then rhoN_194 i else rhoN_209 i
def rhoN_228 (_ : ℕ) : ℕ := 22
def rhoN_229 (_ : ℕ) : ℕ := 21
def rhoN_227 (i : ℕ) : ℕ := if i < 113 then rhoN_228 i else rhoN_229 i
def rhoN_231 (_ : ℕ) : ℕ := 11
def rhoN_232 (_ : ℕ) : ℕ := 10
def rhoN_230 (i : ℕ) : ℕ := if i < 115 then rhoN_231 i else rhoN_232 i
def rhoN_226 (i : ℕ) : ℕ := if i < 114 then rhoN_227 i else rhoN_230 i
def rhoN_235 (_ : ℕ) : ℕ := 25
def rhoN_236 (_ : ℕ) : ℕ := 24
def rhoN_234 (i : ℕ) : ℕ := if i < 117 then rhoN_235 i else rhoN_236 i
def rhoN_238 (_ : ℕ) : ℕ := 26
def rhoN_239 (_ : ℕ) : ℕ := 25
def rhoN_237 (i : ℕ) : ℕ := if i < 119 then rhoN_238 i else rhoN_239 i
def rhoN_233 (i : ℕ) : ℕ := if i < 118 then rhoN_234 i else rhoN_237 i
def rhoN_225 (i : ℕ) : ℕ := if i < 116 then rhoN_226 i else rhoN_233 i
def rhoN_243 (_ : ℕ) : ℕ := 13
def rhoN_244 (_ : ℕ) : ℕ := 20
def rhoN_242 (i : ℕ) : ℕ := if i < 121 then rhoN_243 i else rhoN_244 i
def rhoN_246 (_ : ℕ) : ℕ := 12
def rhoN_247 (_ : ℕ) : ℕ := 31
def rhoN_245 (i : ℕ) : ℕ := if i < 123 then rhoN_246 i else rhoN_247 i
def rhoN_241 (i : ℕ) : ℕ := if i < 122 then rhoN_242 i else rhoN_245 i
def rhoN_250 (_ : ℕ) : ℕ := 16
def rhoN_251 (_ : ℕ) : ℕ := 23
def rhoN_249 (i : ℕ) : ℕ := if i < 125 then rhoN_250 i else rhoN_251 i
def rhoN_253 (_ : ℕ) : ℕ := 27
def rhoN_254 (_ : ℕ) : ℕ := 34
def rhoN_252 (i : ℕ) : ℕ := if i < 127 then rhoN_253 i else rhoN_254 i
def rhoN_248 (i : ℕ) : ℕ := if i < 126 then rhoN_249 i else rhoN_252 i
def rhoN_240 (i : ℕ) : ℕ := if i < 124 then rhoN_241 i else rhoN_248 i
def rhoN_224 (i : ℕ) : ℕ := if i < 120 then rhoN_225 i else rhoN_240 i
def rhoN_192 (i : ℕ) : ℕ := if i < 112 then rhoN_193 i else rhoN_224 i
def rhoN_128 (i : ℕ) : ℕ := if i < 96 then rhoN_129 i else rhoN_192 i
def rhoN_0 (i : ℕ) : ℕ := if i < 64 then rhoN_1 i else rhoN_128 i

def rho (i : Fin 128) : ℕ := rhoN_0 (i : ℕ)

theorem rho_init : rho (enc T.init) = 41 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)),
    a ∈ T.acts → s.Sat a.pre → rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `41`-step plan. -/
def plan : List (Action (Fin 7)) := [
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨6, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 41 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 41 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 41 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 41` on `7` variables, with `14` actions.** -/
theorem T_minLen : minLen T = 41 := le_antisymm T_minLen_le T_minLen_ge

theorem T_acts_card : T.acts.card = 14 := by decide
theorem T_goal_card : T.goal.card = 7 := by decide

/-- One action per effect literal: the class-A property, checked on the list. -/
theorem actOnePerEff : ∀ l : Lit (Fin 7), (actL.filter (fun a => a.eff = l)).length ≤ 1 := by decide

theorem goal_state_is_56 : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → encv s = 56 := by decide


end A7Cert7

namespace A7Ladder

open Witness

/-- The machine-checked ladder of the six `codim ≤ 1` witnesses. -/
theorem ladder :
    A7Cert2.T.acts.card = 4  ∧ minLen A7Cert2.T = 3  ∧
    A7Cert3.T.acts.card = 6  ∧ minLen A7Cert3.T = 6  ∧
    A7Cert4.T.acts.card = 8  ∧ minLen A7Cert4.T = 14 ∧
    A7Cert5.T.acts.card = 10 ∧ minLen A7Cert5.T = 24 ∧
    A7Cert6.T.acts.card = 12 ∧ minLen A7Cert6.T = 31 ∧
    A7Cert7.T.acts.card = 14 ∧ minLen A7Cert7.T = 41 :=
  ⟨A7Cert2.T_acts_card, A7Cert2.T_minLen,
   A7Cert3.T_acts_card, A7Cert3.T_minLen,
   A7Cert4.T_acts_card, A7Cert4.T_minLen,
   A7Cert5.T_acts_card, A7Cert5.T_minLen,
   A7Cert6.T_acts_card, A7Cert6.T_minLen,
   A7Cert7.T_acts_card, A7Cert7.T_minLen⟩

/-- Every effect literal occurs at most once in every witness. -/
theorem onePerEff :
    (∀ l : Lit (Fin 2), (A7Cert2.actL.filter (fun a => a.eff = l)).length ≤ 1) ∧
    (∀ l : Lit (Fin 3), (A7Cert3.actL.filter (fun a => a.eff = l)).length ≤ 1) ∧
    (∀ l : Lit (Fin 4), (A7Cert4.actL.filter (fun a => a.eff = l)).length ≤ 1) ∧
    (∀ l : Lit (Fin 5), (A7Cert5.actL.filter (fun a => a.eff = l)).length ≤ 1) ∧
    (∀ l : Lit (Fin 6), (A7Cert6.actL.filter (fun a => a.eff = l)).length ≤ 1) ∧
    (∀ l : Lit (Fin 7), (A7Cert7.actL.filter (fun a => a.eff = l)).length ≤ 1) :=
  ⟨A7Cert2.actOnePerEff, A7Cert3.actOnePerEff, A7Cert4.actOnePerEff,
   A7Cert5.actOnePerEff, A7Cert6.actOnePerEff, A7Cert7.actOnePerEff⟩

end A7Ladder
end Strips11

#print axioms Strips11.A7Ladder.ladder
#print axioms Strips11.A7Ladder.onePerEff
