/-
The exact optimum of the twisted-cycle family `P_n` (Edelkamp-Jonsson scaling system, HANDOFF
section 16) at `n = 7`, machine-checked.

Recorded law (HANDOFF section 16 and `pn.py`): P_n has shortest plans `2k^2 + 5k - 3` at `n = 2k`
and `2k^2 + 7k - 4` at `n = 2k+1`, i.e. `n^2/2 + 2.5n - 3` (even n) and `n^2/2 + 2.5n - 7` (odd n).
Addendum 57 records a different law, `(n^2+n)/2` for even n and one less for odd n, and "corrects"
the odd values to 38, 59, 84 at n = 7, 9, 11.  The two cannot both hold; this file settles the
values at n = 7 by a kernel-checked exact optimum.

Actions (`pn.py`): `i-1 -> i` and `~(i-1) -> ~i` for `i = 1..n-1`, the twist `~(n-1) -> 0`,
`n-1 -> ~0`, and the chord `~2 -> 0`.  Every action is a relocation, so `relocCount = length`.

`P7_minLen : minLen P7 = 35`  (goal = the state furthest from `0^n`; `rho` is the exact
distance-to-goal table over the `128` states, checked by `decide`, plus an explicit `35`-step plan).

No `sorry`; standard axioms only.
-/
import Strips11.RelocPot
import Strips11.Bellman

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace Pn7

open Witness

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The goal: the state furthest from `0^7` in the chorded twisted cycle. -/
def goalL : List (Lit (Fin 7)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩]

/-- The 15 actions of `P_7`. -/
def actL : List (Action (Fin 7)) := [
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩
  ]

def P7 : Task (Fin 7) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the goal state (`1000` if unreachable). -/
def rho (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 35
  | 1 => 34
  | 2 => 32
  | 3 => 33
  | 4 => 30
  | 5 => 29
  | 6 => 31
  | 7 => 32
  | 8 => 28
  | 9 => 27
  | 10 => 11
  | 11 => 26
  | 12 => 29
  | 13 => 28
  | 14 => 30
  | 15 => 31
  | 16 => 26
  | 17 => 25
  | 18 => 9
  | 19 => 24
  | 20 => 7
  | 21 => 6
  | 22 => 8
  | 23 => 23
  | 24 => 27
  | 25 => 26
  | 26 => 10
  | 27 => 25
  | 28 => 28
  | 29 => 27
  | 30 => 29
  | 31 => 30
  | 32 => 24
  | 33 => 23
  | 34 => 7
  | 35 => 22
  | 36 => 5
  | 37 => 4
  | 38 => 6
  | 39 => 21
  | 40 => 17
  | 41 => 16
  | 42 => 6
  | 43 => 15
  | 44 => 4
  | 45 => 3
  | 46 => 5
  | 47 => 20
  | 48 => 25
  | 49 => 24
  | 50 => 8
  | 51 => 23
  | 52 => 6
  | 53 => 5
  | 54 => 7
  | 55 => 22
  | 56 => 26
  | 57 => 25
  | 58 => 9
  | 59 => 24
  | 60 => 27
  | 61 => 26
  | 62 => 28
  | 63 => 29
  | 64 => 22
  | 65 => 21
  | 66 => 19
  | 67 => 20
  | 68 => 17
  | 69 => 2
  | 70 => 18
  | 71 => 19
  | 72 => 15
  | 73 => 14
  | 74 => 12
  | 75 => 13
  | 76 => 16
  | 77 => 1
  | 78 => 17
  | 79 => 18
  | 80 => 13
  | 81 => 12
  | 82 => 10
  | 83 => 11
  | 84 => 8
  | 85 => 1
  | 86 => 9
  | 87 => 10
  | 88 => 14
  | 89 => 13
  | 90 => 11
  | 91 => 12
  | 92 => 15
  | 93 => 0
  | 94 => 16
  | 95 => 17
  | 96 => 23
  | 97 => 22
  | 98 => 20
  | 99 => 21
  | 100 => 18
  | 101 => 3
  | 102 => 19
  | 103 => 20
  | 104 => 16
  | 105 => 15
  | 106 => 13
  | 107 => 14
  | 108 => 17
  | 109 => 2
  | 110 => 18
  | 111 => 19
  | 112 => 24
  | 113 => 23
  | 114 => 21
  | 115 => 22
  | 116 => 19
  | 117 => 4
  | 118 => 20
  | 119 => 21
  | 120 => 25
  | 121 => 24
  | 122 => 22
  | 123 => 23
  | 124 => 26
  | 125 => 25
  | 126 => 27
  | 127 => 28
  | _ => 1000

theorem rho_init : rho (enc P7.init) = 35 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ P7.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by decide

theorem P7_reloc_lower : ∀ π : List (Action (Fin 7)), P7.Solves π → 35 ≤ relocCount π := by
  intro π hπ
  have hgoal : ∀ s : State (Fin 7), (∀ l ∈ P7.goal, s.Sat l) → rho (enc s) = 0 := rho_goal
  have hstep : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ P7.acts → s.Sat a.pre →
      rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
    intro s a ha hs
    exact rho_step s a (by simpa [P7] using ha) hs
  have := RelocPot.reloc_lower_bound (T := P7) (ρ := fun s => rho (enc s)) hgoal hstep hπ
  simpa [rho_init] using this

/-- An explicit 35-step plan. -/
def plan : List (Action (Fin 7)) := [
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : P7.Solves plan := by decide
theorem plan_len : plan.length = 35 := by decide

theorem P7_solvable : P7.Solvable := ⟨plan, plan_solves⟩

theorem P7_minLen_le : minLen P7 ≤ 35 := by
  have h := minLen_le (T := P7) plan_solves
  rwa [plan_len] at h

theorem P7_minLen_ge : 35 ≤ minLen P7 := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := P7) P7_solvable
  have h1 : 35 ≤ relocCount π := P7_reloc_lower π hsol
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  omega

/-- **The exact optimum `minLen P7 = 35`.** -/
theorem P7_minLen : minLen P7 = 35 := le_antisymm P7_minLen_le P7_minLen_ge

theorem P7_goal_card : P7.goal.card = 7 := by decide

/-- `35` against the two recorded laws `(n^2+n)/2 = 28` (addendum 57) and
`n^2/2 + 2.5n - 7 = 34` (section 16) at `n = 7`. -/
theorem P7_sharper_than_add57 : 28 < 35 := by decide

end Pn7
end Strips11

#print axioms Strips11.Pn7.P7_minLen
#print axioms Strips11.Pn7.rho_step
#print axioms Strips11.Pn7.P7_reloc_lower
