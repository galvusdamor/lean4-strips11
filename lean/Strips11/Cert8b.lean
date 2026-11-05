/-
**A machine-checked STRIPS-1-1 plan of length 59 on 8 variables** (total goal, 23 actions).

The task: start `0^8`, goal = the 8 literals of the state `01010001` (so `|G| = 8`), action set
`actL` below (23 actions).  Proved here: `T_minLen : minLen T = 59`.  The lower bound is a `rho`
table of the exact distances to the goal state (`59` at `0^8`); `rho_init`, `rho_goal`,
`rho_step` are `decide`-checked and `length_lower_aux` is the potential induction.  The upper bound
is the explicit plan `plan` of length 59.  Found by annealing over action sets (`fast2.c`);
re-verified independently by `an.py`.

No `sorry`; standard axioms only.
-/
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 40000000

namespace Strips11
namespace Cert8b

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The 8 goal literals (a total goal: the state `01010001`). -/
def goalL : List (Lit (Fin 8)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, false⟩]

/-- The action set. -/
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

/-- The task: all-false start, total goal, 23 actions. -/
def T : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`0` when the goal cannot be reached). -/
def rho (i : Fin 256) : ℕ :=
  match (i : ℕ) with
  | 0 => 59
  | 1 => 1000
  | 2 => 10
  | 3 => 1000
  | 4 => 14
  | 5 => 1000
  | 6 => 11
  | 7 => 1000
  | 8 => 22
  | 9 => 1000
  | 10 => 11
  | 11 => 1000
  | 12 => 15
  | 13 => 1000
  | 14 => 12
  | 15 => 1000
  | 16 => 12
  | 17 => 1000
  | 18 => 9
  | 19 => 1000
  | 20 => 13
  | 21 => 1000
  | 22 => 10
  | 23 => 1000
  | 24 => 21
  | 25 => 1000
  | 26 => 12
  | 27 => 1000
  | 28 => 16
  | 29 => 1000
  | 30 => 13
  | 31 => 1000
  | 32 => 12
  | 33 => 1000
  | 34 => 11
  | 35 => 1000
  | 36 => 13
  | 37 => 1000
  | 38 => 12
  | 39 => 1000
  | 40 => 13
  | 41 => 1000
  | 42 => 12
  | 43 => 1000
  | 44 => 14
  | 45 => 1000
  | 46 => 13
  | 47 => 1000
  | 48 => 11
  | 49 => 1000
  | 50 => 10
  | 51 => 1000
  | 52 => 12
  | 53 => 1000
  | 54 => 11
  | 55 => 1000
  | 56 => 20
  | 57 => 1000
  | 58 => 19
  | 59 => 1000
  | 60 => 17
  | 61 => 1000
  | 62 => 18
  | 63 => 1000
  | 64 => 58
  | 65 => 43
  | 66 => 9
  | 67 => 8
  | 68 => 31
  | 69 => 34
  | 70 => 10
  | 71 => 9
  | 72 => 23
  | 73 => 42
  | 74 => 10
  | 75 => 9
  | 76 => 24
  | 77 => 35
  | 78 => 11
  | 79 => 10
  | 80 => 11
  | 81 => 0
  | 82 => 8
  | 83 => 1
  | 84 => 30
  | 85 => 33
  | 86 => 11
  | 87 => 10
  | 88 => 22
  | 89 => 41
  | 90 => 11
  | 91 => 10
  | 92 => 25
  | 93 => 36
  | 94 => 12
  | 95 => 11
  | 96 => 11
  | 97 => 10
  | 98 => 10
  | 99 => 9
  | 100 => 12
  | 101 => 11
  | 102 => 11
  | 103 => 10
  | 104 => 12
  | 105 => 11
  | 106 => 11
  | 107 => 10
  | 108 => 13
  | 109 => 12
  | 110 => 12
  | 111 => 11
  | 112 => 10
  | 113 => 1
  | 114 => 9
  | 115 => 2
  | 116 => 29
  | 117 => 32
  | 118 => 28
  | 119 => 31
  | 120 => 21
  | 121 => 40
  | 122 => 20
  | 123 => 39
  | 124 => 26
  | 125 => 37
  | 126 => 27
  | 127 => 38
  | 128 => 56
  | 129 => 45
  | 130 => 7
  | 131 => 6
  | 132 => 5
  | 133 => 4
  | 134 => 6
  | 135 => 5
  | 136 => 55
  | 137 => 46
  | 138 => 8
  | 139 => 7
  | 140 => 6
  | 141 => 5
  | 142 => 7
  | 143 => 6
  | 144 => 9
  | 145 => 2
  | 146 => 6
  | 147 => 3
  | 148 => 4
  | 149 => 3
  | 150 => 5
  | 151 => 4
  | 152 => 54
  | 153 => 47
  | 154 => 9
  | 155 => 8
  | 156 => 7
  | 157 => 6
  | 158 => 8
  | 159 => 7
  | 160 => 9
  | 161 => 8
  | 162 => 8
  | 163 => 7
  | 164 => 6
  | 165 => 5
  | 166 => 7
  | 167 => 6
  | 168 => 10
  | 169 => 9
  | 170 => 9
  | 171 => 8
  | 172 => 7
  | 173 => 6
  | 174 => 8
  | 175 => 7
  | 176 => 8
  | 177 => 3
  | 178 => 7
  | 179 => 4
  | 180 => 5
  | 181 => 4
  | 182 => 6
  | 183 => 5
  | 184 => 53
  | 185 => 48
  | 186 => 52
  | 187 => 49
  | 188 => 8
  | 189 => 7
  | 190 => 51
  | 191 => 50
  | 192 => 57
  | 193 => 44
  | 194 => 8
  | 195 => 7
  | 196 => 32
  | 197 => 33
  | 198 => 9
  | 199 => 8
  | 200 => 56
  | 201 => 45
  | 202 => 9
  | 203 => 8
  | 204 => 33
  | 205 => 34
  | 206 => 10
  | 207 => 9
  | 208 => 10
  | 209 => 1
  | 210 => 7
  | 211 => 2
  | 212 => 31
  | 213 => 32
  | 214 => 10
  | 215 => 9
  | 216 => 55
  | 217 => 46
  | 218 => 10
  | 219 => 9
  | 220 => 34
  | 221 => 35
  | 222 => 11
  | 223 => 10
  | 224 => 10
  | 225 => 9
  | 226 => 9
  | 227 => 8
  | 228 => 11
  | 229 => 10
  | 230 => 10
  | 231 => 9
  | 232 => 11
  | 233 => 10
  | 234 => 10
  | 235 => 9
  | 236 => 12
  | 237 => 11
  | 238 => 11
  | 239 => 10
  | 240 => 9
  | 241 => 2
  | 242 => 8
  | 243 => 3
  | 244 => 30
  | 245 => 31
  | 246 => 29
  | 247 => 30
  | 248 => 54
  | 249 => 47
  | 250 => 53
  | 251 => 48
  | 252 => 35
  | 253 => 36
  | 254 => 1000
  | 255 => 1000
  | _ => 0

theorem rho_init : rho (enc T.init) = 59 := by decide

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

/-- A shortest plan, of length 59. -/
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
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 59 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 59 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 59 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 59` on `8` variables.** -/
theorem T_minLen : minLen T = 59 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 8 := by decide

end Cert8b
end Strips11

#print axioms Strips11.Cert8b.T_minLen
