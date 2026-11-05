/-
A **buildable** machine-checked refutation of the conjecture  `relocCount π ≤ n · |G|`.

The claim was the surviving conjecture of HANDOFF §48 addendum 58 and is refuted by the task
`T6` below: the 19 actions of the extremal 8-variable task `Hole8.T8` with the goal cut to six
literals.  `T6` is solvable in 51 steps, every solving plan uses at least 51 *relocations*, and
`n · |G| = 8 · 6 = 48 < 51`.

`Hole6.lean` in the same tree states the same facts, but its `decide` checks are performed
through `Hole8.enc`, whose second component is a proof of `encv s < 256` obtained by `decide`
over all 256 states; carrying that proof through the 256 × 19 case check makes the elaboration
run out of memory in this VM (killed at ~12 GB).  This file is the same argument with a *cheap*
encoding bound (`encv_le`, a `Finset.sum_le_sum`), and it elaborates in a few seconds.  It is
self-contained apart from `Hole8.actL`, `Hole8.plan51` and `RelocPot.reloc_lower_bound`.

Independent confirmation of the table (exact 0-1 BFS, all 256 states, both directions):
`work/verify_Hole6.py` — `rho6` equals the exact relocation distance on every state, 0 violations
of either potential condition, `minLen T6 = minReloc T6 = 51`, and the max of `minReloc` over all
consistent goals by goal size is 4, 7, 20, 32, 43, 51, 51, 51 for `|G| = 1,…,8`.

No `sorry`; standard axioms only.
-/
import Strips11.RelocPot
import Strips11.Hole8
import Strips11.FormDict

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace RefuteGoal

open Witness

/-! ### A cheap encoding of the 256 states -/

/-- Bit `v` of the encoding is the value of variable `v`. -/
def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_le (s : State (Fin 8)) : encv s ≤ 255 := by
  have h1 : ∀ v : Fin 8, (if s v then 2 ^ (v : ℕ) else 0) ≤ 2 ^ (v : ℕ) := by
    intro v
    split <;> simp
  have h2 : (∑ v : Fin 8, 2 ^ (v : ℕ)) = 255 := by decide
  calc encv s ≤ ∑ v : Fin 8, 2 ^ (v : ℕ) := Finset.sum_le_sum (fun v _ => h1 v)
    _ = 255 := h2

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have := encv_le s
  omega

/-- The encoding of a state as an element of `Fin 256`. -/
def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-! ### The task: `T8` with a six-literal goal -/

/-- `T8`'s goal with `x₁ = 1` deleted. -/
def goal6 : Finset (Lit (Fin 8)) :=
  {⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, false⟩, ⟨7, true⟩}

/-- `T8`'s actions and initial state, with the six-literal goal. -/
def T6 : Task (Fin 8) :=
  { init := fun _ => false, goal := goal6, acts := Hole8.actL.toFinset }

theorem goal6_card : T6.goal.card = 6 := by decide

/-- The certified relocation potential: the exact number of relocations from state `i` to a
`T6`-goal state (`1000` on states from which no `T6`-goal state is reachable).  Independently
recomputed by `work/verify_Hole6.py`. -/
def rho (i : Fin 256) : ℕ :=
  match (i : ℕ) with

  | 0 => 51
  | 1 => 1000
  | 2 => 48
  | 3 => 8
  | 4 => 1000
  | 5 => 1000
  | 6 => 47
  | 7 => 7
  | 8 => 42
  | 9 => 41
  | 10 => 43
  | 11 => 38
  | 12 => 1000
  | 13 => 1000
  | 14 => 46
  | 15 => 37
  | 16 => 50
  | 17 => 1000
  | 18 => 49
  | 19 => 1000
  | 20 => 7
  | 21 => 6
  | 22 => 46
  | 23 => 6
  | 24 => 41
  | 25 => 40
  | 26 => 44
  | 27 => 39
  | 28 => 8
  | 29 => 7
  | 30 => 45
  | 31 => 36
  | 32 => 30
  | 33 => 1000
  | 34 => 27
  | 35 => 7
  | 36 => 1000
  | 37 => 1000
  | 38 => 26
  | 39 => 6
  | 40 => 31
  | 41 => 40
  | 42 => 32
  | 43 => 37
  | 44 => 1000
  | 45 => 1000
  | 46 => 35
  | 47 => 36
  | 48 => 29
  | 49 => 1000
  | 50 => 28
  | 51 => 1000
  | 52 => 6
  | 53 => 5
  | 54 => 25
  | 55 => 5
  | 56 => 30
  | 57 => 39
  | 58 => 33
  | 59 => 38
  | 60 => 7
  | 61 => 6
  | 62 => 34
  | 63 => 35
  | 64 => 28
  | 65 => 1000
  | 66 => 25
  | 67 => 5
  | 68 => 1000
  | 69 => 1000
  | 70 => 24
  | 71 => 4
  | 72 => 19
  | 73 => 18
  | 74 => 20
  | 75 => 15
  | 76 => 1000
  | 77 => 1000
  | 78 => 23
  | 79 => 14
  | 80 => 27
  | 81 => 1000
  | 82 => 26
  | 83 => 1000
  | 84 => 4
  | 85 => 3
  | 86 => 23
  | 87 => 3
  | 88 => 18
  | 89 => 17
  | 90 => 21
  | 91 => 16
  | 92 => 5
  | 93 => 4
  | 94 => 22
  | 95 => 13
  | 96 => 29
  | 97 => 1000
  | 98 => 26
  | 99 => 6
  | 100 => 1000
  | 101 => 1000
  | 102 => 25
  | 103 => 5
  | 104 => 30
  | 105 => 39
  | 106 => 31
  | 107 => 36
  | 108 => 1000
  | 109 => 1000
  | 110 => 34
  | 111 => 35
  | 112 => 28
  | 113 => 1000
  | 114 => 27
  | 115 => 1000
  | 116 => 5
  | 117 => 4
  | 118 => 24
  | 119 => 4
  | 120 => 29
  | 121 => 38
  | 122 => 32
  | 123 => 37
  | 124 => 6
  | 125 => 5
  | 126 => 33
  | 127 => 34
  | 128 => 26
  | 129 => 1000
  | 130 => 23
  | 131 => 3
  | 132 => 1000
  | 133 => 1000
  | 134 => 22
  | 135 => 2
  | 136 => 17
  | 137 => 16
  | 138 => 18
  | 139 => 13
  | 140 => 1000
  | 141 => 1000
  | 142 => 21
  | 143 => 12
  | 144 => 25
  | 145 => 1000
  | 146 => 24
  | 147 => 1000
  | 148 => 2
  | 149 => 1
  | 150 => 21
  | 151 => 1
  | 152 => 16
  | 153 => 15
  | 154 => 19
  | 155 => 14
  | 156 => 3
  | 157 => 2
  | 158 => 20
  | 159 => 11
  | 160 => 5
  | 161 => 1000
  | 162 => 2
  | 163 => 2
  | 164 => 1000
  | 165 => 1000
  | 166 => 1
  | 167 => 1
  | 168 => 6
  | 169 => 15
  | 170 => 7
  | 171 => 12
  | 172 => 1000
  | 173 => 1000
  | 174 => 10
  | 175 => 11
  | 176 => 4
  | 177 => 1000
  | 178 => 3
  | 179 => 1000
  | 180 => 0
  | 181 => 0
  | 182 => 0
  | 183 => 0
  | 184 => 5
  | 185 => 14
  | 186 => 8
  | 187 => 13
  | 188 => 1
  | 189 => 1
  | 190 => 9
  | 191 => 10
  | 192 => 27
  | 193 => 1000
  | 194 => 24
  | 195 => 4
  | 196 => 1000
  | 197 => 1000
  | 198 => 23
  | 199 => 3
  | 200 => 18
  | 201 => 17
  | 202 => 19
  | 203 => 14
  | 204 => 1000
  | 205 => 1000
  | 206 => 22
  | 207 => 13
  | 208 => 26
  | 209 => 1000
  | 210 => 25
  | 211 => 1000
  | 212 => 3
  | 213 => 2
  | 214 => 22
  | 215 => 2
  | 216 => 17
  | 217 => 16
  | 218 => 20
  | 219 => 15
  | 220 => 4
  | 221 => 3
  | 222 => 21
  | 223 => 12
  | 224 => 28
  | 225 => 1000
  | 226 => 25
  | 227 => 5
  | 228 => 1000
  | 229 => 1000
  | 230 => 24
  | 231 => 4
  | 232 => 29
  | 233 => 38
  | 234 => 30
  | 235 => 35
  | 236 => 1000
  | 237 => 1000
  | 238 => 33
  | 239 => 34
  | 240 => 27
  | 241 => 1000
  | 242 => 26
  | 243 => 1000
  | 244 => 4
  | 245 => 3
  | 246 => 23
  | 247 => 3
  | 248 => 28
  | 249 => 37
  | 250 => 31
  | 251 => 36
  | 252 => 5
  | 253 => 4
  | 254 => 32
  | 255 => 33
  | _ => 1000
theorem rho_init : rho (enc T6.init) = 51 := by decide

/-- The potential vanishes on the four goal states. -/
theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T6.goal, s.Sat l) → rho (enc s) = 0 := by
  decide

/-- The potential never drops by more than one per relocation, and never along a self-flip. -/
theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ Hole8.actL → s.Sat a.pre →
    rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
  decide

/-- **Every plan solving `T6` has at least 51 relocations.** -/
theorem T6_reloc_lower : ∀ π : List (Action (Fin 8)), T6.Solves π → 51 ≤ relocCount π := by
  intro π hπ
  have hstep : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ T6.acts → s.Sat a.pre →
      rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
    intro s a ha hs
    exact rho_step s a (by simpa [T6] using ha) hs
  have := RelocPot.reloc_lower_bound (T := T6) (ρ := fun s => rho (enc s)) rho_goal hstep hπ
  simpa [rho_init] using this

/-- `T8`'s 51-step plan also solves the six-literal goal. -/
theorem T6_solvable : T6.Solvable := by
  have h1 : T6.Solves Hole8.plan51 := by decide
  exact ⟨_, h1⟩

/-- **The refutation.**  `51 ≤ reloc` but `n · |G| = 8 · 6 = 48`. -/
theorem not_reloc_le_n_mul_goalCard :
    ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card := by
  intro h
  obtain ⟨π, hπ, hle⟩ := h 8 T6 T6_solvable
  have hlow : 51 ≤ relocCount π := T6_reloc_lower π hπ
  rw [goal6_card] at hle
  omega

/-- The same statement for the `Witness`-level conjecture of `FormDict.lean`. -/
theorem not_relocGoalBound : ¬ RelocGoalBound :=
  not_reloc_le_n_mul_goalCard

/-- The `|G|`-proportional form fails for plan *length* as well: `T6` needs 51 steps, while
`n · |G| = 48`. -/
theorem not_len_le_n_mul_goalCard :
    ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ n * T.goal.card := by
  intro h
  obtain ⟨π, hπ, hle⟩ := h 8 T6 T6_solvable
  have hlow : 51 ≤ relocCount π := T6_reloc_lower π hπ
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  rw [goal6_card] at hle
  omega

end RefuteGoal
end Strips11
