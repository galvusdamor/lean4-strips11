/-
**`HoleBound 1` is FALSE.**  A solvable task on `6` variables with `|G| = 5` (one hole) whose
shortest plan has length `39 > 36 = 6^2`.

This refutes the constant `C = 1` in the hole-regime hypothesis
`HoleBound C` (HoleBound.lean): `HoleBound C` says every solvable task with at most `n - 1` goal
literals has a plan of length `<= C n^2`, and `inNP_of_holeBound` turns any `C` into NP membership
of plan existence.  The notes recorded the constant as "squeezed into
`[0.797, 1]`", `0.797` from `T8` (`Hole8.lean`, `n = 8`, `L = 51`) and `1` as the conjecture.
This file kills the upper end: the constant is at least `39/36 = 1.083...`, hence **at least 2**
for an integer `C` (`holeBound_const_ge_two`).

The instance is not one of the tree's families (engine, `P_n`, twisted cycles).  It is a
*long-path* instance: from `0^6` the shortest-path tree of the cube is nearly a path, and the
extremal plan visits `40` distinct states.  It was found by a simulated-annealing search over
action sets (`../../pathsearch.c`), and it matches the value proved optimal for `n = 6` by exhaustive
SAT search in Edelkamp--Fink--Gregor--Jonsson--Nebel, *Intermediate Results on the Complexity of
STRIPS^1_1* (arXiv:2602.08708), which also reports `29` (proved optimal) at `n = 5` and `>= 50`
at `n = 7`.  The tree's families give only `16` (engine) and `30` (`P_6`) at `n = 6`, so the
"extremal" families of the notes are not extremal: at small `n` the long-path instances dominate.

Machine-checked here (no `sorry`, standard axioms only):

* `T_minLen : minLen T = 39`,  `T_goal_card : T.goal.card = 5`,
* `not_holeBound_one : ¬ HoleBound 1`,
* `holeBound_const_ge_two : HoleBound C → 2 ≤ C`.

The lower bound is a `rho` table: the exact distance from each of the `64` states to the nearest
goal state (every state can reach a goal, so no entry is the `1000` fallback); `rho_init`,
`rho_goal` and `rho_step` are `decide`-checked, and `length_lower_aux` is the potential induction
for the *length* (not the relocation count, since the instance has self-flips). A second table
`rhoR` gives the minimum number of *relocations* to a goal state and refutes the relocation
conjectures the same way.
-/
import Strips11.HoleBound
import Strips11.Bellman
import Strips11.RelocPot
import Strips11.RelocCore

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace Path6

open Witness

local instance : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The five goal literals `x1 = 1, x2 = 0, x3 = 0, x4 = 1, x5 = 1` (variable `x0` is the hole). -/
def goalL : List (Lit (Fin 6)) := [⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩]

/-- The 24 actions. -/
def actL : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩
  ]

/-- The one-hole task: all-false start, five goal literals, 24 actions. -/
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
  | 0 => 39
  | 1 => 38
  | 2 => 6
  | 3 => 5
  | 4 => 8
  | 5 => 7
  | 6 => 7
  | 7 => 6
  | 8 => 18
  | 9 => 17
  | 10 => 7
  | 11 => 10
  | 12 => 9
  | 13 => 10
  | 14 => 8
  | 15 => 9
  | 16 => 36
  | 17 => 37
  | 18 => 3
  | 19 => 4
  | 20 => 35
  | 21 => 36
  | 22 => 34
  | 23 => 35
  | 24 => 19
  | 25 => 18
  | 26 => 2
  | 27 => 11
  | 28 => 20
  | 29 => 19
  | 30 => 33
  | 31 => 34
  | 32 => 28
  | 33 => 4
  | 34 => 25
  | 35 => 1
  | 36 => 27
  | 37 => 3
  | 38 => 26
  | 39 => 2
  | 40 => 23
  | 41 => 16
  | 42 => 24
  | 43 => 13
  | 44 => 22
  | 45 => 15
  | 46 => 25
  | 47 => 14
  | 48 => 29
  | 49 => 5
  | 50 => 0
  | 51 => 0
  | 52 => 30
  | 53 => 6
  | 54 => 31
  | 55 => 7
  | 56 => 20
  | 57 => 17
  | 58 => 1
  | 59 => 12
  | 60 => 21
  | 61 => 18
  | 62 => 32
  | 63 => 33
  | _ => 1000

theorem rho_init : rho (enc T.init) = 39 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the **length**: `rho` decreases by at most one per step. -/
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

/-- A shortest plan, of length 39. -/
def plan : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 39 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 39 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 39 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 39` on `6` variables with `|G| = 5`.** -/
theorem T_minLen : minLen T = 39 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 5 := by decide

/-- **`HoleBound 1` is false**: `39 > 36 = 1 * 6 * 6`. -/
theorem not_holeBound_one : ¬ HoleBound 1 := by
  intro h
  have h1 := h 6 T T_solvable (by rw [T_goal_card])
  rw [T_minLen] at h1
  norm_num at h1

/-- **Every integer constant of `HoleBound` is at least `2`**: `39 <= 36 C` already forces `C >= 2`.
So the record's "constant in `[0.797, 1]`" is not merely unproved, it is false. -/
theorem holeBound_const_ge_two (C : ℕ) (h : HoleBound C) : 2 ≤ C := by
  have h1 := h 6 T T_solvable (by rw [T_goal_card])
  rw [T_minLen] at h1
  nlinarith


/-! ### The same instance refutes the relocation conjecture

The surviving conjecture of the notes was `reloc <= (|G| + 1) * n - 3`.  At this instance
`n = 6`, `|G| = 5`, that bound is `33`, and the minimum number of relocations over all solving
plans is `39`.  So the conjecture is false, and the correct order is still quadratic but with a
constant above `39/36`.
-/

/-- Minimum number of **relocations** from the state to a goal state. -/
def rhoR (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 39
  | 1 => 38
  | 2 => 6
  | 3 => 5
  | 4 => 8
  | 5 => 7
  | 6 => 7
  | 7 => 6
  | 8 => 18
  | 9 => 17
  | 10 => 7
  | 11 => 10
  | 12 => 9
  | 13 => 10
  | 14 => 8
  | 15 => 9
  | 16 => 36
  | 17 => 37
  | 18 => 3
  | 19 => 4
  | 20 => 35
  | 21 => 36
  | 22 => 34
  | 23 => 35
  | 24 => 19
  | 25 => 18
  | 26 => 2
  | 27 => 11
  | 28 => 20
  | 29 => 19
  | 30 => 33
  | 31 => 34
  | 32 => 28
  | 33 => 4
  | 34 => 25
  | 35 => 1
  | 36 => 27
  | 37 => 3
  | 38 => 26
  | 39 => 2
  | 40 => 23
  | 41 => 16
  | 42 => 24
  | 43 => 13
  | 44 => 22
  | 45 => 15
  | 46 => 25
  | 47 => 14
  | 48 => 29
  | 49 => 5
  | 50 => 0
  | 51 => 0
  | 52 => 30
  | 53 => 6
  | 54 => 31
  | 55 => 7
  | 56 => 20
  | 57 => 17
  | 58 => 1
  | 59 => 12
  | 60 => 21
  | 61 => 18
  | 62 => 32
  | 63 => 33
  | _ => 1000

theorem rhoR_init : rhoR (enc T.init) = 39 := by decide

theorem rhoR_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rhoR (enc s) = 0 := by decide

theorem rhoR_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rhoR (enc s) ≤ (if isRelocB a then 1 else 0) + rhoR (enc (step s a)) := by decide

/-- **Every solving plan has at least 39 relocations.** -/
theorem T_minReloc : ∀ π : List (Action (Fin 6)), T.Solves π → 39 ≤ relocCount π := by
  intro π hπ
  have hstep : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ T.acts → s.Sat a.pre →
      rhoR (enc s) ≤ (if isRelocB a then 1 else 0) + rhoR (enc (step s a)) := by
    intro s a ha hs
    exact rhoR_step s a (by simpa [T] using ha) hs
  have := RelocPot.reloc_lower_bound (T := T) (ρ := fun s => rhoR (enc s)) rhoR_goal hstep hπ
  simpa [rhoR_init] using this

/-- **The repaired relocation conjecture `reloc <= (|G| + 1) n - 3` is false**: here
`(|G| + 1) * n - 3 = 6 * 6 - 3 = 33 < 39`. -/
theorem not_hasReloc_33 : ¬ RelocCore.HasReloc T 33 := by
  rintro ⟨π, hπ, hle⟩
  have h := T_minReloc π hπ
  omega

/-- And `reloc <= n * |G|` (= 30 here) is false as well. -/
theorem not_hasReloc_30 : ¬ RelocCore.HasReloc T 30 := by
  rintro ⟨π, hπ, hle⟩
  have h := T_minReloc π hπ
  omega

end Path6
end Strips11

#print axioms Strips11.Path6.T_minLen
#print axioms Strips11.Path6.not_holeBound_one
#print axioms Strips11.Path6.holeBound_const_ge_two
#print axioms Strips11.Path6.rho_step
#print axioms Strips11.Path6.T_minReloc
#print axioms Strips11.Path6.not_hasReloc_33
