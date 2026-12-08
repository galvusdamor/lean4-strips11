import Strips11.Bellman
import Strips11.SCCReduction

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace M5Cert

open Witness

local instance : Fintype (Action (Fin 5)) :=
  Fintype.ofEquiv (Lit (Fin 5) × Lit (Fin 5))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The total goal: one literal per variable. -/
def goalL : List (Lit (Fin 5)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, false⟩]

/-- The 21 actions. -/
def actL : List (Action (Fin 5)) := [
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, true⟩, ⟨4, true⟩⟩
  ]

/-- The task: all-false start, total goal, 21 actions. -/
def T : Task (Fin 5) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 5)) : ℕ := ∑ v : Fin 5, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 5)) : encv s < 32 := by
  have h : ∀ t : State (Fin 5), encv t < 32 := by decide
  exact h s

def enc (s : State (Fin 5)) : Fin 32 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`1000` if there is none).

`rho` is a balanced binary decision tree over the `32` codes, so one evaluation costs `log2`
steps, not `32` (a flat `match` at this size makes the kernel evaluations OOM). -/
def rhoN_32 (_ : ℕ) : ℕ := 29
def rhoN_33 (_ : ℕ) : ℕ := 10
def rhoN_16 (i : ℕ) : ℕ := if i < 1 then rhoN_32 i else rhoN_33 i
def rhoN_34 (_ : ℕ) : ℕ := 20
def rhoN_35 (_ : ℕ) : ℕ := 15
def rhoN_17 (i : ℕ) : ℕ := if i < 3 then rhoN_34 i else rhoN_35 i
def rhoN_8 (i : ℕ) : ℕ := if i < 2 then rhoN_16 i else rhoN_17 i
def rhoN_36 (_ : ℕ) : ℕ := 0
def rhoN_37 (_ : ℕ) : ℕ := 9
def rhoN_18 (i : ℕ) : ℕ := if i < 5 then rhoN_36 i else rhoN_37 i
def rhoN_38 (_ : ℕ) : ℕ := 19
def rhoN_39 (_ : ℕ) : ℕ := 14
def rhoN_19 (i : ℕ) : ℕ := if i < 7 then rhoN_38 i else rhoN_39 i
def rhoN_9 (i : ℕ) : ℕ := if i < 6 then rhoN_18 i else rhoN_19 i
def rhoN_4 (i : ℕ) : ℕ := if i < 4 then rhoN_8 i else rhoN_9 i
def rhoN_40 (_ : ℕ) : ℕ := 2
def rhoN_41 (_ : ℕ) : ℕ := 7
def rhoN_20 (i : ℕ) : ℕ := if i < 9 then rhoN_40 i else rhoN_41 i
def rhoN_42 (_ : ℕ) : ℕ := 17
def rhoN_43 (_ : ℕ) : ℕ := 16
def rhoN_21 (i : ℕ) : ℕ := if i < 11 then rhoN_42 i else rhoN_43 i
def rhoN_10 (i : ℕ) : ℕ := if i < 10 then rhoN_20 i else rhoN_21 i
def rhoN_44 (_ : ℕ) : ℕ := 1
def rhoN_45 (_ : ℕ) : ℕ := 8
def rhoN_22 (i : ℕ) : ℕ := if i < 13 then rhoN_44 i else rhoN_45 i
def rhoN_46 (_ : ℕ) : ℕ := 18
def rhoN_47 (_ : ℕ) : ℕ := 17
def rhoN_23 (i : ℕ) : ℕ := if i < 15 then rhoN_46 i else rhoN_47 i
def rhoN_11 (i : ℕ) : ℕ := if i < 14 then rhoN_22 i else rhoN_23 i
def rhoN_5 (i : ℕ) : ℕ := if i < 12 then rhoN_10 i else rhoN_11 i
def rhoN_2 (i : ℕ) : ℕ := if i < 8 then rhoN_4 i else rhoN_5 i
def rhoN_48 (_ : ℕ) : ℕ := 28
def rhoN_49 (_ : ℕ) : ℕ := 11
def rhoN_24 (i : ℕ) : ℕ := if i < 17 then rhoN_48 i else rhoN_49 i
def rhoN_50 (_ : ℕ) : ℕ := 21
def rhoN_51 (_ : ℕ) : ℕ := 12
def rhoN_25 (i : ℕ) : ℕ := if i < 19 then rhoN_50 i else rhoN_51 i
def rhoN_12 (i : ℕ) : ℕ := if i < 18 then rhoN_24 i else rhoN_25 i
def rhoN_52 (_ : ℕ) : ℕ := 27
def rhoN_53 (_ : ℕ) : ℕ := 12
def rhoN_26 (i : ℕ) : ℕ := if i < 21 then rhoN_52 i else rhoN_53 i
def rhoN_54 (_ : ℕ) : ℕ := 22
def rhoN_55 (_ : ℕ) : ℕ := 13
def rhoN_27 (i : ℕ) : ℕ := if i < 23 then rhoN_54 i else rhoN_55 i
def rhoN_13 (i : ℕ) : ℕ := if i < 22 then rhoN_26 i else rhoN_27 i
def rhoN_6 (i : ℕ) : ℕ := if i < 20 then rhoN_12 i else rhoN_13 i
def rhoN_56 (_ : ℕ) : ℕ := 3
def rhoN_57 (_ : ℕ) : ℕ := 6
def rhoN_28 (i : ℕ) : ℕ := if i < 25 then rhoN_56 i else rhoN_57 i
def rhoN_58 (_ : ℕ) : ℕ := 4
def rhoN_59 (_ : ℕ) : ℕ := 5
def rhoN_29 (i : ℕ) : ℕ := if i < 27 then rhoN_58 i else rhoN_59 i
def rhoN_14 (i : ℕ) : ℕ := if i < 26 then rhoN_28 i else rhoN_29 i
def rhoN_60 (_ : ℕ) : ℕ := 26
def rhoN_61 (_ : ℕ) : ℕ := 25
def rhoN_30 (i : ℕ) : ℕ := if i < 29 then rhoN_60 i else rhoN_61 i
def rhoN_62 (_ : ℕ) : ℕ := 23
def rhoN_63 (_ : ℕ) : ℕ := 24
def rhoN_31 (i : ℕ) : ℕ := if i < 31 then rhoN_62 i else rhoN_63 i
def rhoN_15 (i : ℕ) : ℕ := if i < 30 then rhoN_30 i else rhoN_31 i
def rhoN_7 (i : ℕ) : ℕ := if i < 28 then rhoN_14 i else rhoN_15 i
def rhoN_3 (i : ℕ) : ℕ := if i < 24 then rhoN_6 i else rhoN_7 i
def rhoN_1 (i : ℕ) : ℕ := if i < 16 then rhoN_2 i else rhoN_3 i

def rho (i : Fin 32) : ℕ := rhoN_1 (i : ℕ)

theorem rho_init : rho (enc T.init) = 29 := by decide

theorem rho_goal : ∀ s : State (Fin 5), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_0 : ∀ s : State (Fin 5),
    s.Sat (⟨0, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨3, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_1 : ∀ s : State (Fin 5),
    s.Sat (⟨0, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨0, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_2 : ∀ s : State (Fin 5),
    s.Sat (⟨0, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_3 : ∀ s : State (Fin 5),
    s.Sat (⟨0, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_4 : ∀ s : State (Fin 5),
    s.Sat (⟨1, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨4, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_5 : ∀ s : State (Fin 5),
    s.Sat (⟨1, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨0, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_6 : ∀ s : State (Fin 5),
    s.Sat (⟨1, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_7 : ∀ s : State (Fin 5),
    s.Sat (⟨2, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨3, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_8 : ∀ s : State (Fin 5),
    s.Sat (⟨2, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨4, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_9 : ∀ s : State (Fin 5),
    s.Sat (⟨2, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_10 : ∀ s : State (Fin 5),
    s.Sat (⟨2, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨3, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_11 : ∀ s : State (Fin 5),
    s.Sat (⟨2, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨4, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_12 : ∀ s : State (Fin 5),
    s.Sat (⟨3, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨2, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_13 : ∀ s : State (Fin 5),
    s.Sat (⟨3, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨3, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_14 : ∀ s : State (Fin 5),
    s.Sat (⟨3, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨0, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_15 : ∀ s : State (Fin 5),
    s.Sat (⟨3, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_16 : ∀ s : State (Fin 5),
    s.Sat (⟨4, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨2, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_17 : ∀ s : State (Fin 5),
    s.Sat (⟨4, false⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨4, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_18 : ∀ s : State (Fin 5),
    s.Sat (⟨4, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨1, false⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_19 : ∀ s : State (Fin 5),
    s.Sat (⟨4, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)))) := by decide

theorem rho_step_20 : ∀ s : State (Fin 5),
    s.Sat (⟨4, true⟩ : Lit (Fin 5)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨4, true⟩⟩ : Action (Fin 5)))) := by decide

theorem mem_actL : ∀ a : Action (Fin 5), a ∈ actL ↔
    a = (⟨⟨0, false⟩, ⟨3, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨0, true⟩, ⟨0, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨0, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨1, false⟩, ⟨4, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨1, true⟩, ⟨0, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨1, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨2, false⟩, ⟨3, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨2, false⟩, ⟨4, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨2, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨2, true⟩, ⟨3, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨2, true⟩, ⟨4, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨3, false⟩, ⟨2, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨3, false⟩, ⟨3, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨3, true⟩, ⟨0, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨3, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨4, false⟩, ⟨2, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨4, false⟩, ⟨4, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨4, true⟩, ⟨1, false⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨4, true⟩, ⟨2, true⟩⟩ : Action (Fin 5)) ∨
    a = (⟨⟨4, true⟩, ⟨4, true⟩⟩ : Action (Fin 5)) := by
  intro a; simp [actL]

theorem rho_step : ∀ (s : State (Fin 5)) (a : Action (Fin 5)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by
  intro s a ha hp
  rw [mem_actL] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rho_step_0 s hp
  · exact rho_step_1 s hp
  · exact rho_step_2 s hp
  · exact rho_step_3 s hp
  · exact rho_step_4 s hp
  · exact rho_step_5 s hp
  · exact rho_step_6 s hp
  · exact rho_step_7 s hp
  · exact rho_step_8 s hp
  · exact rho_step_9 s hp
  · exact rho_step_10 s hp
  · exact rho_step_11 s hp
  · exact rho_step_12 s hp
  · exact rho_step_13 s hp
  · exact rho_step_14 s hp
  · exact rho_step_15 s hp
  · exact rho_step_16 s hp
  · exact rho_step_17 s hp
  · exact rho_step_18 s hp
  · exact rho_step_19 s hp
  · exact rho_step_20 s hp

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 5)) (π : List (Action (Fin 5))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `29`-step plan. -/
def plan : List (Action (Fin 5)) := [
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 29 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 29 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 29 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 29` on `5` variables.** -/
theorem T_minLen : minLen T = 29 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 5 := by decide

/-! ### `T` is single-`D`-SCC (`SCCRed.OneClass`)

`D` has no Hamiltonian cycle, so we exhibit a DEP-edge path `u -> 0` and `0 -> v` for every
variable `u`, `v`: then `u -> 0 -> v` is a `DepReach`.  The `8` edge lemmas below are the
`D`-edges used; each is one action of `actL` (`by decide`).
-/

theorem edge_0_1 : ACap.Dep T 0 1 := ⟨⟨⟨0, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_0_2 : ACap.Dep T 0 2 := ⟨⟨⟨0, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_0_3 : ACap.Dep T 0 3 := ⟨⟨⟨0, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_0 : ACap.Dep T 1 0 := ⟨⟨⟨1, true⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_4 : ACap.Dep T 1 4 := ⟨⟨⟨1, false⟩, ⟨4, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_2_3 : ACap.Dep T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_3_0 : ACap.Dep T 3 0 := ⟨⟨⟨3, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_1 : ACap.Dep T 4 1 := ⟨⟨⟨4, true⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_to_root : ∀ u : Fin 5, ACap.DepReach T u 0 := by
  intro u
  fin_cases u
  · exact ACap.depReach_refl _ _
  · exact ACap.dep_single (edge_1_0)
  · exact (ACap.dep_single (edge_2_3)).trans (ACap.dep_single (edge_3_0))
  · exact ACap.dep_single (edge_3_0)
  · exact (ACap.dep_single (edge_4_1)).trans (ACap.dep_single (edge_1_0))

theorem reach_from_root : ∀ v : Fin 5, ACap.DepReach T 0 v := by
  intro v
  fin_cases v
  · exact ACap.depReach_refl _ _
  · exact ACap.dep_single (edge_0_1)
  · exact ACap.dep_single (edge_0_2)
  · exact ACap.dep_single (edge_0_3)
  · exact (ACap.dep_single (edge_0_1)).trans (ACap.dep_single (edge_1_4))

/-- **`T` is in the one open case**: `D` is strongly connected on the effect variables. -/
theorem T_oneClass : SCCRed.OneClass T := by
  intro u _ v _
  exact (reach_to_root u).trans (reach_from_root v)

/-! ### What the instance forces of the run-bound parameter `p`

`SCCRed.minLen_le_of_oneClass` says every solvable single-class task has `minLen <= n * p n`, so
`minLen T = 29` on `5` variables forces `p 5 >= 6` — one more than the structural floor
`p n >= n - 1` (`Strips11.RunParamGround.shortRunBound_ge_succ`) whenever `6 > 5 - 1`.
-/

theorem runBound_at {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 6 ≤ p 5 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h T_oneClass T_solvable
  rw [T_minLen] at hb
  omega

end M5Cert
end Strips11

#print axioms Strips11.M5Cert.T_minLen
#print axioms Strips11.M5Cert.T_oneClass
#print axioms Strips11.M5Cert.runBound_at

#check @Strips11.M5Cert.T_minLen
#check @Strips11.M5Cert.T_oneClass
#check @Strips11.M5Cert.runBound_at
