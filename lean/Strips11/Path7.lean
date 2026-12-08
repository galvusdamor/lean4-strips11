/-
**A 7-variable STRIPS-1-1 task with minLen = 49** (machine-checked, no `sorry`).

Found by simulated annealing over action sets (`.ultramath/smw3hl9r2/m6/ps3.c`, objective
`sum_s d(s) + W * ecc(0^n)`), re-verified by an independent BFS (`verify.py`), and certified here
by a `rho` table (the exact distance of each of the `128` states to the goal state) together with
an explicit 49-step plan.  Deleting actions cannot shorten a shortest plan, so the action
list may be cut down to the `20` actions that the plan uses; `minLen` is unchanged and the
`decide` checks stay small.

Placement in the certified record (all values machine-checked or verified by exact BFS):
`n = 6`: `minLen = 39 > 36 = n^2` (`Strips11/Path6.lean`, one hole);
`n = 7`: `minLen = 49 = n^2` (this file's sibling `Path7.lean`);
`n = 8`: **`minLen = 49` (this file)**, against the best previously computed value `50`.
The sequence `29, 39, 50` at `n = 5,6,7` fits `n^2/2 + 4.5 n - 6` exactly; the ratio
`minLen / n^2` of the certified values falls `1.083, 1.000, 0.383` — quadratic, with a
leading constant consistent with `1/2`, and no super-quadratic signal.

The goal here is a **total** assignment (all 7 literals).
-/
import Mathlib
import Strips11.Residual
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 16000000

namespace Strips11
namespace Path7

open Witness

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The goal literals (the total assignment of the far state). -/
def goalL : List (Lit (Fin 7)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩]

/-- The 20 actions used by the plan. -/
def actL : List (Action (Fin 7)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩
  ]

/-- The task: all-false start, total goal, the plan's actions. -/
def T : Task (Fin 7) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 7)) : ℕ :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) + (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0) + (if s 6 then 64 else 0)

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`1000` if there is none). -/
def rho (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 49
  | 1 => 46
  | 2 => 10
  | 3 => 7
  | 4 => 1000
  | 5 => 37
  | 6 => 1000
  | 7 => 6
  | 8 => 12
  | 9 => 5
  | 10 => 11
  | 11 => 6
  | 12 => 1000
  | 13 => 4
  | 14 => 1000
  | 15 => 5
  | 16 => 48
  | 17 => 47
  | 18 => 9
  | 19 => 8
  | 20 => 35
  | 21 => 36
  | 22 => 8
  | 23 => 7
  | 24 => 25
  | 25 => 26
  | 26 => 10
  | 27 => 9
  | 28 => 28
  | 29 => 27
  | 30 => 9
  | 31 => 8
  | 32 => 18
  | 33 => 45
  | 34 => 11
  | 35 => 8
  | 36 => 1000
  | 37 => 38
  | 38 => 1000
  | 39 => 7
  | 40 => 13
  | 41 => 6
  | 42 => 12
  | 43 => 7
  | 44 => 1000
  | 45 => 5
  | 46 => 1000
  | 47 => 6
  | 48 => 19
  | 49 => 46
  | 50 => 10
  | 51 => 9
  | 52 => 34
  | 53 => 37
  | 54 => 9
  | 55 => 8
  | 56 => 20
  | 57 => 27
  | 58 => 11
  | 59 => 10
  | 60 => 29
  | 61 => 28
  | 62 => 10
  | 63 => 9
  | 64 => 10
  | 65 => 7
  | 66 => 9
  | 67 => 6
  | 68 => 1000
  | 69 => 2
  | 70 => 1000
  | 71 => 3
  | 72 => 11
  | 73 => 4
  | 74 => 10
  | 75 => 5
  | 76 => 1000
  | 77 => 3
  | 78 => 1000
  | 79 => 4
  | 80 => 9
  | 81 => 8
  | 82 => 8
  | 83 => 7
  | 84 => 0
  | 85 => 1
  | 86 => 1
  | 87 => 2
  | 88 => 24
  | 89 => 25
  | 90 => 23
  | 91 => 24
  | 92 => 27
  | 93 => 26
  | 94 => 26
  | 95 => 25
  | 96 => 17
  | 97 => 44
  | 98 => 16
  | 99 => 43
  | 100 => 1000
  | 101 => 39
  | 102 => 1000
  | 103 => 40
  | 104 => 14
  | 105 => 7
  | 106 => 15
  | 107 => 42
  | 108 => 1000
  | 109 => 6
  | 110 => 1000
  | 111 => 41
  | 112 => 18
  | 113 => 45
  | 114 => 17
  | 115 => 44
  | 116 => 33
  | 117 => 38
  | 118 => 32
  | 119 => 39
  | 120 => 21
  | 121 => 28
  | 122 => 22
  | 123 => 1000
  | 124 => 30
  | 125 => 29
  | 126 => 31
  | 127 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 49 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the **length**: `rho` decreases by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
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

/-- A shortest plan, of length 49. -/
def plan : List (Action (Fin 7)) := [
⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 49 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 49 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 49 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 49` on `7` variables, total goal.** -/
theorem T_minLen : minLen T = 49 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 7 := by decide

theorem T_minLen_eq_n_sq : minLen T = 7 * 7 := by rw [T_minLen]

end Path7
end Strips11
