/-
**A shortest run of an 8-variable STRIPS-1-1 task has excess `L - sum_v D_v = 35 > 4n`.**

Task `T`: 8 variables, start `0^8`, 23 actions, goal the four literals `x2 = 1, x4 = 0,
x6 = 0, x7 = 1`.

Machine-checked below:
* `T_minLen : minLen T = 56` — a 256-entry exact-distance `rho` table (lower bound) plus an
  explicit 56-step plan (upper bound);
* `run_ok` — the explicit token-game run of that plan is valid: 4 tokens, `cfg`/`tok` given
  literally, every step checked by `decide`;
* `pair_card` — the run visits exactly 21 distinct (token, variable) pairs, i.e. `sum_v D_v = 21`,
  so the excess of this shortest run is `56 - 21 = 35 = 4.375 n > 4 n`.

No `sorry`.
-/
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 400000000

namespace Strips11
namespace Excess8

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun p => by obtain ⟨x, y⟩ := p; rfl }

/-- The four goal literals `x2 = 1, x4 = 0, x6 = 0, x7 = 1` (`|G| = 4`). -/
def goalL : List (Lit (Fin 8)) := [⟨2, true⟩, ⟨4, false⟩, ⟨6, false⟩, ⟨7, true⟩]

/-- The 23 actions (the action set of `Strips11.Cert8b`). -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨6, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨7, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩
  ]

def T : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the nearest goal state (`1000` = the goal cannot be reached). -/
def rho (i : Fin 256) : ℕ :=
  match (i : ℕ) with
  | 0 => 56
  | 1 => 1000
  | 2 => 4
  | 3 => 1000
  | 4 => 11
  | 5 => 1000
  | 6 => 5
  | 7 => 1000
  | 8 => 19
  | 9 => 1000
  | 10 => 4
  | 11 => 1000
  | 12 => 12
  | 13 => 1000
  | 14 => 5
  | 15 => 1000
  | 16 => 9
  | 17 => 1000
  | 18 => 5
  | 19 => 1000
  | 20 => 10
  | 21 => 1000
  | 22 => 6
  | 23 => 1000
  | 24 => 18
  | 25 => 1000
  | 26 => 5
  | 27 => 1000
  | 28 => 13
  | 29 => 1000
  | 30 => 6
  | 31 => 1000
  | 32 => 5
  | 33 => 1000
  | 34 => 4
  | 35 => 1000
  | 36 => 6
  | 37 => 1000
  | 38 => 5
  | 39 => 1000
  | 40 => 5
  | 41 => 1000
  | 42 => 4
  | 43 => 1000
  | 44 => 6
  | 45 => 1000
  | 46 => 5
  | 47 => 1000
  | 48 => 8
  | 49 => 1000
  | 50 => 7
  | 51 => 1000
  | 52 => 9
  | 53 => 1000
  | 54 => 8
  | 55 => 1000
  | 56 => 17
  | 57 => 1000
  | 58 => 16
  | 59 => 1000
  | 60 => 14
  | 61 => 1000
  | 62 => 15
  | 63 => 1000
  | 64 => 55
  | 65 => 40
  | 66 => 3
  | 67 => 3
  | 68 => 28
  | 69 => 31
  | 70 => 4
  | 71 => 4
  | 72 => 20
  | 73 => 39
  | 74 => 3
  | 75 => 3
  | 76 => 21
  | 77 => 32
  | 78 => 4
  | 79 => 4
  | 80 => 8
  | 81 => 8
  | 82 => 4
  | 83 => 4
  | 84 => 27
  | 85 => 30
  | 86 => 5
  | 87 => 5
  | 88 => 19
  | 89 => 38
  | 90 => 4
  | 91 => 4
  | 92 => 22
  | 93 => 33
  | 94 => 5
  | 95 => 5
  | 96 => 4
  | 97 => 4
  | 98 => 3
  | 99 => 3
  | 100 => 5
  | 101 => 5
  | 102 => 4
  | 103 => 4
  | 104 => 4
  | 105 => 4
  | 106 => 3
  | 107 => 3
  | 108 => 5
  | 109 => 5
  | 110 => 4
  | 111 => 4
  | 112 => 7
  | 113 => 7
  | 114 => 6
  | 115 => 6
  | 116 => 26
  | 117 => 29
  | 118 => 25
  | 119 => 28
  | 120 => 18
  | 121 => 37
  | 122 => 17
  | 123 => 36
  | 124 => 23
  | 125 => 34
  | 126 => 24
  | 127 => 35
  | 128 => 53
  | 129 => 42
  | 130 => 1
  | 131 => 1
  | 132 => 0
  | 133 => 0
  | 134 => 0
  | 135 => 0
  | 136 => 52
  | 137 => 43
  | 138 => 1
  | 139 => 1
  | 140 => 0
  | 141 => 0
  | 142 => 0
  | 143 => 0
  | 144 => 6
  | 145 => 6
  | 146 => 2
  | 147 => 2
  | 148 => 1
  | 149 => 1
  | 150 => 1
  | 151 => 1
  | 152 => 51
  | 153 => 44
  | 154 => 2
  | 155 => 2
  | 156 => 1
  | 157 => 1
  | 158 => 1
  | 159 => 1
  | 160 => 2
  | 161 => 2
  | 162 => 1
  | 163 => 1
  | 164 => 0
  | 165 => 0
  | 166 => 0
  | 167 => 0
  | 168 => 2
  | 169 => 2
  | 170 => 1
  | 171 => 1
  | 172 => 0
  | 173 => 0
  | 174 => 0
  | 175 => 0
  | 176 => 5
  | 177 => 5
  | 178 => 4
  | 179 => 4
  | 180 => 2
  | 181 => 2
  | 182 => 3
  | 183 => 3
  | 184 => 50
  | 185 => 45
  | 186 => 49
  | 187 => 46
  | 188 => 2
  | 189 => 2
  | 190 => 48
  | 191 => 47
  | 192 => 54
  | 193 => 41
  | 194 => 2
  | 195 => 2
  | 196 => 29
  | 197 => 30
  | 198 => 3
  | 199 => 3
  | 200 => 53
  | 201 => 42
  | 202 => 2
  | 203 => 2
  | 204 => 30
  | 205 => 31
  | 206 => 3
  | 207 => 3
  | 208 => 7
  | 209 => 7
  | 210 => 3
  | 211 => 3
  | 212 => 28
  | 213 => 29
  | 214 => 4
  | 215 => 4
  | 216 => 52
  | 217 => 43
  | 218 => 3
  | 219 => 3
  | 220 => 31
  | 221 => 32
  | 222 => 4
  | 223 => 4
  | 224 => 3
  | 225 => 3
  | 226 => 2
  | 227 => 2
  | 228 => 4
  | 229 => 4
  | 230 => 3
  | 231 => 3
  | 232 => 3
  | 233 => 3
  | 234 => 2
  | 235 => 2
  | 236 => 4
  | 237 => 4
  | 238 => 3
  | 239 => 3
  | 240 => 6
  | 241 => 6
  | 242 => 5
  | 243 => 5
  | 244 => 27
  | 245 => 28
  | 246 => 26
  | 247 => 27
  | 248 => 51
  | 249 => 44
  | 250 => 50
  | 251 => 45
  | 252 => 32
  | 253 => 33
  | 254 => 1000
  | 255 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 56 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the **length**. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π →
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

/-- A shortest plan, of length 56. -/
def plan : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨7, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 56 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 56 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 56 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum of the task: `minLen T = 56`.** -/
theorem T_minLen : minLen T = 56 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 4 := by decide

/-! ### The token-game run of that plan -/

/-- Configurations at the 57 times of the run. -/
def cfg : List (Fin 8 → Option Bool) := [
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => some false | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some false | 3 => none | 4 => none | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some false | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some true | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some true | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some true | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => some false | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => some false | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some false | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => none | 3 => none | 4 => some false | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some true | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some true | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some true | 4 => none | 5 => none | 6 => some true | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some true | 5 => none | 6 => some true | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some true | 6 => some true | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some true | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => none | 4 => none | 5 => none | 6 => some true | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some false | 2 => some true | 3 => none | 4 => none | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => none | 4 => none | 5 => some false | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => none | 4 => some false | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => some false | 4 => none | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some false | 4 => some true | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some false | 4 => none | 5 => some true | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some true | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => none | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some true | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => some true | 4 => none | 5 => none | 6 => none | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some false | 2 => none | 3 => some true | 4 => none | 5 => none | 6 => none | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => some true | 4 => none | 5 => some false | 6 => none | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => some true | 4 => some false | 5 => none | 6 => none | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => some false | 3 => some true | 4 => none | 5 => none | 6 => none | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => some true | 4 => none | 5 => none | 6 => some false | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => none | 4 => some true | 5 => none | 6 => some false | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some true | 6 => some false | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some true | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => some true | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some false | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some false | 2 => some true | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => some true | 3 => none | 4 => none | 5 => some false | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => some true | 3 => none | 4 => some false | 5 => none | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => some true | 3 => some false | 4 => none | 5 => none | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => some false | 4 => some true | 5 => none | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => none | 2 => none | 3 => some false | 4 => none | 5 => some true | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some true | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => some false | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some false | 1 => some true | 2 => some false | 3 => some false | 4 => none | 5 => none | 6 => none | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => some false | 3 => some false | 4 => none | 5 => none | 6 => some true | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => some false | 3 => some false | 4 => none | 5 => none | 6 => none | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some true | 2 => none | 3 => some false | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => some false | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some false | 2 => some true | 3 => none | 4 => none | 5 => none | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => none | 4 => none | 5 => some false | 6 => some false | 7 => some true | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some true | 3 => none | 4 => some false | 5 => none | 6 => some false | 7 => some true | _ => none
  ]

/-- Token labels at the 57 times of the run (4 tokens). -/
def tok : List (Fin 8 → Option (Fin 4)) := [
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => some 1 | 3 => none | 4 => none | 5 => none | 6 => none | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 1 | 3 => none | 4 => none | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 1 | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some 2 | 4 => none | 5 => none | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 2 | 5 => none | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 2 | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => none | 4 => none | 5 => none | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 1 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => some 1 | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => some 1 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 1 | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => none | 3 => none | 4 => some 1 | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 2 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 0 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some 2 | 4 => none | 5 => none | 6 => some 0 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 2 | 5 => none | 6 => some 0 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 2 | 6 => some 0 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 0 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => none | 4 => none | 5 => none | 6 => some 0 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 1 | 2 => some 2 | 3 => none | 4 => none | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => none | 4 => none | 5 => some 1 | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => none | 4 => some 1 | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => some 1 | 4 => none | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => some 2 | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => some 2 | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 2 | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 2 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => none | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => some 2 | 4 => none | 5 => none | 6 => none | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 3 | 2 => none | 3 => some 2 | 4 => none | 5 => none | 6 => none | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => some 2 | 4 => none | 5 => some 3 | 6 => none | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => some 2 | 4 => some 3 | 5 => none | 6 => none | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => some 3 | 3 => some 2 | 4 => none | 5 => none | 6 => none | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => some 2 | 4 => none | 5 => none | 6 => some 3 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => some 2 | 5 => none | 6 => some 3 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => none | 4 => none | 5 => some 2 | 6 => some 3 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 2 | 2 => none | 3 => none | 4 => none | 5 => none | 6 => some 3 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => some 2 | 3 => none | 4 => none | 5 => none | 6 => some 3 | 7 => some 1 | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => none | 4 => none | 5 => none | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => some 2 | 3 => none | 4 => none | 5 => some 1 | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => some 2 | 3 => none | 4 => some 1 | 5 => none | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => some 2 | 3 => some 1 | 4 => none | 5 => none | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => some 1 | 4 => some 2 | 5 => none | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => none | 2 => none | 3 => some 1 | 4 => none | 5 => some 2 | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 2 | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => some 3 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => some 0 | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => none | 5 => none | 6 => some 0 | 7 => none | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => none | 5 => none | 6 => none | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 2 | 2 => none | 3 => some 1 | 4 => none | 5 => none | 6 => some 3 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => some 1 | 4 => none | 5 => none | 6 => some 3 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => some 1 | 2 => some 2 | 3 => none | 4 => none | 5 => none | 6 => some 3 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => none | 4 => none | 5 => some 1 | 6 => some 3 | 7 => some 0 | _ => none,
  fun v => match (v : Fin 8) with | 0 => none | 1 => none | 2 => some 2 | 3 => none | 4 => some 1 | 5 => none | 6 => some 3 | 7 => some 0 | _ => none
  ]

/-- Per step: `0` = move, `1` = split, `2` = flip in place. -/
def kind : List ℕ := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Overwrite the token label at variable `v`. -/
def tset (t : Fin 8 → Option (Fin 4)) (v : Fin 8) (x : Fin 4) : Fin 8 → Option (Fin 4) :=
  fun w => if w = v then some x else t w

/-- Move the token on `p` to the free variable `e`. -/
def tmove (t : Fin 8 → Option (Fin 4)) (p e : Fin 8) : Fin 8 → Option (Fin 4) :=
  fun w => if w = e then t p else if w = p then none else t w

/-- Two configurations related by one token-game step with action `a`.
`k = 0` move (the token on `pre` goes to the free variable `eff`), `k = 1` split (a fresh token
appears on the free variable `eff`, the precondition's token stays), `k = 2` in-place flip. -/
def stepOK (a : Action (Fin 8)) (k : ℕ) (c c' : Fin 8 → Option Bool)
    (t t' : Fin 8 → Option (Fin 4)) : Bool :=
  decide (c a.pre.var = some a.pre.val) &&
  (match k with
   | 0 => decide (a.pre.var ≠ a.eff.var) && decide (c a.eff.var = none) &&
          decide (c' = Cfg.set (Cfg.clear c a.pre.var) a.eff) &&
          decide (t a.pre.var ≠ none) && decide (t' = tmove t a.pre.var a.eff.var)
   | 1 => decide (a.pre.var ≠ a.eff.var) && decide (c a.eff.var = none) &&
          decide (c' = Cfg.set c a.eff) && decide (t' a.eff.var ≠ none) &&
          decide (∀ v, v ≠ a.eff.var → t' v = t v) &&
          decide (∀ v, t v ≠ t' a.eff.var)
   | _ => decide (a.pre.var = a.eff.var) && decide (c' = Cfg.set c a.eff) && decide (t' = t))

/-- Every step of the run is a legal token-game step of `plan`, the initial configuration agrees
with `0^8`, and the final configuration is exactly the goal configuration. -/
def RunOK : Prop :=
  cfg.length = 57 ∧ tok.length = 57 ∧ plan.length + 1 = cfg.length ∧
  (∀ i : Fin 56, stepOK (plan.getD (i : ℕ) ⟨⟨0, false⟩, ⟨0, false⟩⟩) (kind.getD (i : ℕ) 3)
    (cfg.getD (i : ℕ) (fun _ => none)) (cfg.getD ((i : ℕ) + 1) (fun _ => none))
    (tok.getD (i : ℕ) (fun _ => none)) (tok.getD ((i : ℕ) + 1) (fun _ => none)) = true) ∧
  (∀ v, cfg.getD 0 (fun _ => none) v = none ∨ cfg.getD 0 (fun _ => none) v = some false) ∧
  (∀ i : Fin 57, ∀ v w : Fin 8,
    cfg.getD (i : ℕ) (fun _ => none) v ≠ none → cfg.getD (i : ℕ) (fun _ => none) w ≠ none →
    tok.getD (i : ℕ) (fun _ => none) v = tok.getD (i : ℕ) (fun _ => none) w → v = w) ∧
  (∀ v, cfg.getD 56 (fun _ => none) v = (if v = (2 : Fin 8) ∨ v = (7 : Fin 8) then some true
      else if v = (4 : Fin 8) ∨ v = (6 : Fin 8) then some false else none))

/-- **The run is valid.** -/
theorem run_ok : RunOK := by unfold RunOK; decide

/-- Every (token, variable) pair the run ever occupies, with multiplicity. -/
def pairList : List (Fin 4 × Fin 8) :=
  (cfg.zip tok).flatMap (fun pt => (List.finRange 8).filterMap
    (fun v => (pt.2 v).map (fun k => (k, v))))

theorem pair_nodup : pairList.dedup.Nodup := by decide

/-- **`sum_v D_v = 21`**: the run visits exactly 21 distinct (token, variable) pairs. -/
theorem pair_len : pairList.dedup.length = 21 := by decide

/-- The excess of the run, and the constant: `56 - 21 = 35 > 32 = 4 * 8`. -/
theorem excess_arith : 56 - 21 = 35 ∧ 4 * 8 < 35 := by decide

/-- **Summary.**  `T` has shortest plans of length 56, and that shortest plan admits a valid
token-game run of 56 steps visiting only 21 distinct (token, variable) pairs.  Hence
`L - sum_v D_v = 56 - 21 > 4 * 8` on a shortest plan of an 8-variable task: the constant in
`(L') L - sum_v D_v <= C n` is at least 35/8 = 4.375. -/
theorem excess_summary :
    minLen T = 56 ∧ RunOK ∧ pairList.dedup.Nodup ∧ pairList.dedup.length = 21 ∧
      T.goal.card = 4 ∧ 4 * 8 < 35 :=
  ⟨T_minLen, run_ok, pair_nodup, pair_len, T_goal_card, by decide⟩

end Excess8
end Strips11

/-! ### Audit -/
#print axioms Strips11.Excess8.excess_summary
#print axioms Strips11.Excess8.T_minLen
#print axioms Strips11.Excess8.run_ok
#print axioms Strips11.Excess8.pair_len
