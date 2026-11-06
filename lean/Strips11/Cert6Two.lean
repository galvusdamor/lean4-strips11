/-
  TWO GOAL LITERALS AT n = 6 EXCEED `n^2/2` (swarm smw53onkt, member m10; addendum 163).

      T_goal_card = 2,  T_minLen = 21 = 6*7/2,   so  minLen > n^2/2 = 18  and  minLen > 3n.
      refute_two_goal_linear :  not (forall m T, Solvable -> goal.card = 2 -> minLen <= 3m)
      refute_two_goal_half_square :  not (forall T, ... -> minLen <= n^2/2)

  NOTE: this refutes the constant `1/2` WITHOUT an additive term, not the sharp conjecture
  `n^2/2 + Cn` (21 <= 18 + 6C for `C >= 1/2`).  Say "two goal literals exceed `n^2/2` at n = 6".
  Exact backward-BFS table + `decide`-checked Bellman lower bound + explicit plan.
  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11

namespace Cert6Two

open Witness

/-- The goal literals. -/
def goalL : List (Lit (Fin 6)) := [⟨0, true⟩,
  ⟨3, false⟩]

/-- The action set. -/
def actL : List (Action (Fin 6)) := [
⟨⟨1, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨2, true⟩⟩
  ]

def T : Task (Fin 6) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the nearest goal state (`1000` if there is none). -/
def rho (i : Fin 64) : ℕ :=
match (i : ℕ) with
  | 0 => 21
  | 1 => 0
  | 2 => 9
  | 3 => 0
  | 4 => 20
  | 5 => 0
  | 6 => 19
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 8
  | 11 => 7
  | 12 => 2
  | 13 => 1
  | 14 => 18
  | 15 => 17
  | 16 => 3
  | 17 => 0
  | 18 => 4
  | 19 => 0
  | 20 => 3
  | 21 => 0
  | 22 => 4
  | 23 => 0
  | 24 => 2
  | 25 => 1
  | 26 => 5
  | 27 => 6
  | 28 => 2
  | 29 => 1
  | 30 => 5
  | 31 => 16
  | 32 => 10
  | 33 => 0
  | 34 => 9
  | 35 => 0
  | 36 => 11
  | 37 => 0
  | 38 => 12
  | 39 => 0
  | 40 => 2
  | 41 => 1
  | 42 => 8
  | 43 => 7
  | 44 => 2
  | 45 => 1
  | 46 => 13
  | 47 => 14
  | 48 => 3
  | 49 => 0
  | 50 => 4
  | 51 => 0
  | 52 => 3
  | 53 => 0
  | 54 => 4
  | 55 => 0
  | 56 => 2
  | 57 => 1
  | 58 => 5
  | 59 => 6
  | 60 => 2
  | 61 => 1
  | 62 => 5
  | _ => 15

theorem rho_init : rho (enc T.init) = 21 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- A shortest plan. -/
def plan : List (Action (Fin 6)) := [
⟨⟨2, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 21 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 21 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 21 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen : minLen T = 21 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 2 := by decide

#print axioms T_minLen
#print axioms T_goal_card
theorem T_n : Fintype.card (Fin 6) = 6 := rfl

theorem T_gt_half_square : minLen T > 6 * 6 / 2 := by
  rw [T_minLen]
  norm_num

theorem T_gt_three_n : minLen T > 3 * 6 := by
  rw [T_minLen]
  norm_num

#print axioms T_gt_half_square
#print axioms T_gt_three_n
/-- **Negative result.**  No linear bound of the form `minLen <= 3 n` can hold for tasks with
two goal literals: this 6-variable task needs 21 > 3 * 6 steps. -/
theorem refute_two_goal_linear :
    ¬ (∀ (m : ℕ) (T : Task (Fin m)), T.Solvable → T.goal.card = 2 → minLen T ≤ 3 * m) := by
  intro h
  have h1 : minLen T ≤ 3 * 6 := h 6 T T_solvable T_goal_card
  rw [T_minLen] at h1
  norm_num at h1

#print axioms refute_two_goal_linear

/-- **Negative result.**  The sharp conjecture's leading constant `1/2` is exceeded already with
TWO goal literals: `21 > 6 * 6 / 2`.  So no bound `minLen <= n^2 / 2` holds on the two-goal class. -/
theorem refute_two_goal_half_square :
    ¬ (∀ (T : Task (Fin 6)), T.Solvable → T.goal.card = 2 → 2 * minLen T ≤ 6 * 6) := by
  intro h
  have h1 := h T T_solvable T_goal_card
  rw [T_minLen] at h1
  norm_num at h1

#print axioms refute_two_goal_half_square


end Cert6Two

end Strips11
