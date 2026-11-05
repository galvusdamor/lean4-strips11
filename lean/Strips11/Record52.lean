/-
**A new record at n = 8: a one-hole task with `minLen = 52 > 51` (T8 of `Hole8.lean`).**

The instance (found by rewire-annealing from the 51-instance of `Strips11/Hole8.lean`; the raw
data is `rw8.txt` and the generator `gen.py`/`mklean.py` in `.scratch/` of this directory) has
8 variables, `|G| = 7` (one hole, variable 1), 21 actions, all of them non-flip copies, 200 of the
256 states reachable, and eccentricity `52`.  The table `rho` is the exact distance to the nearest
goal state, so `T_minLen : minLen T = 52` is exact.  Since `|G| = n - 1` this is in the HoleBound
regime: `HoleBound C -> 52 <= C * 8 * 8`, so the certified one-hole constant is now at least
`52/64 = 0.8125`, improving `51/64 = 0.796875` (`Hole8.lean`).

Nothing is `sorry`: the two tables are `decide`-checked and the lower bound is the potential
induction of `Strips11/Path6.lean`.
-/
import Strips11.Path6

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace Record52

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The seven goal literals: `¬x0 x2 ¬x3 x4 ¬x5 ¬x6 x7` (variable 1 is the hole). -/
def goalL : List (Lit (Fin 8)) := [⟨0, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, false⟩, ⟨7, true⟩]

/-- The 21 actions. -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, true⟩, ⟨6, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨5, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨7, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩
  ]

/-- The task: initial state all-false, the seven goal literals above, the 21 actions. -/
def T : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h1 : ∀ v : Fin 8, (if s v then 2 ^ (v : ℕ) else 0) ≤ 2 ^ (v : ℕ) := by
    intro v; split <;> simp
  have h2 : (∑ v : Fin 8, 2 ^ (v : ℕ)) = 255 := by decide
  have h3 : encv s ≤ 255 :=
    calc encv s ≤ ∑ v : Fin 8, 2 ^ (v : ℕ) := Finset.sum_le_sum (fun v _ => h1 v)
      _ = 255 := h2
  omega

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the nearest goal state (`1000` if there is none). -/
def rho (i : Fin 256) : ℕ :=
  match (i : ℕ) with
  | 0 => 52
  | 1 => 1000
  | 2 => 49
  | 3 => 10
  | 4 => 1000
  | 5 => 1000
  | 6 => 48
  | 7 => 9
  | 8 => 43
  | 9 => 42
  | 10 => 44
  | 11 => 39
  | 12 => 1000
  | 13 => 1000
  | 14 => 47
  | 15 => 38
  | 16 => 51
  | 17 => 1000
  | 18 => 50
  | 19 => 1000
  | 20 => 9
  | 21 => 8
  | 22 => 47
  | 23 => 8
  | 24 => 42
  | 25 => 41
  | 26 => 45
  | 27 => 40
  | 28 => 10
  | 29 => 9
  | 30 => 46
  | 31 => 37
  | 32 => 31
  | 33 => 1000
  | 34 => 28
  | 35 => 9
  | 36 => 1000
  | 37 => 1000
  | 38 => 27
  | 39 => 8
  | 40 => 32
  | 41 => 41
  | 42 => 33
  | 43 => 38
  | 44 => 1000
  | 45 => 1000
  | 46 => 36
  | 47 => 37
  | 48 => 30
  | 49 => 1000
  | 50 => 29
  | 51 => 1000
  | 52 => 8
  | 53 => 7
  | 54 => 26
  | 55 => 7
  | 56 => 31
  | 57 => 40
  | 58 => 34
  | 59 => 39
  | 60 => 9
  | 61 => 8
  | 62 => 35
  | 63 => 36
  | 64 => 27
  | 65 => 1000
  | 66 => 24
  | 67 => 5
  | 68 => 1000
  | 69 => 1000
  | 70 => 23
  | 71 => 4
  | 72 => 18
  | 73 => 17
  | 74 => 19
  | 75 => 14
  | 76 => 1000
  | 77 => 1000
  | 78 => 22
  | 79 => 13
  | 80 => 26
  | 81 => 1000
  | 82 => 25
  | 83 => 1000
  | 84 => 4
  | 85 => 3
  | 86 => 22
  | 87 => 3
  | 88 => 17
  | 89 => 16
  | 90 => 20
  | 91 => 15
  | 92 => 5
  | 93 => 4
  | 94 => 21
  | 95 => 12
  | 96 => 28
  | 97 => 1000
  | 98 => 25
  | 99 => 6
  | 100 => 1000
  | 101 => 1000
  | 102 => 24
  | 103 => 5
  | 104 => 19
  | 105 => 18
  | 106 => 20
  | 107 => 15
  | 108 => 1000
  | 109 => 1000
  | 110 => 23
  | 111 => 14
  | 112 => 27
  | 113 => 1000
  | 114 => 26
  | 115 => 1000
  | 116 => 5
  | 117 => 4
  | 118 => 23
  | 119 => 4
  | 120 => 18
  | 121 => 17
  | 122 => 21
  | 123 => 16
  | 124 => 6
  | 125 => 5
  | 126 => 22
  | 127 => 13
  | 128 => 5
  | 129 => 1000
  | 130 => 2
  | 131 => 3
  | 132 => 1000
  | 133 => 1000
  | 134 => 1
  | 135 => 2
  | 136 => 6
  | 137 => 15
  | 138 => 7
  | 139 => 12
  | 140 => 1000
  | 141 => 1000
  | 142 => 10
  | 143 => 11
  | 144 => 4
  | 145 => 1000
  | 146 => 3
  | 147 => 1000
  | 148 => 0
  | 149 => 1
  | 150 => 0
  | 151 => 1
  | 152 => 5
  | 153 => 14
  | 154 => 8
  | 155 => 13
  | 156 => 1
  | 157 => 2
  | 158 => 9
  | 159 => 10
  | 160 => 30
  | 161 => 1000
  | 162 => 27
  | 163 => 8
  | 164 => 1000
  | 165 => 1000
  | 166 => 26
  | 167 => 7
  | 168 => 31
  | 169 => 40
  | 170 => 32
  | 171 => 37
  | 172 => 1000
  | 173 => 1000
  | 174 => 35
  | 175 => 36
  | 176 => 29
  | 177 => 1000
  | 178 => 28
  | 179 => 1000
  | 180 => 7
  | 181 => 6
  | 182 => 25
  | 183 => 6
  | 184 => 30
  | 185 => 39
  | 186 => 33
  | 187 => 38
  | 188 => 8
  | 189 => 7
  | 190 => 34
  | 191 => 35
  | 192 => 26
  | 193 => 1000
  | 194 => 23
  | 195 => 4
  | 196 => 1000
  | 197 => 1000
  | 198 => 22
  | 199 => 3
  | 200 => 17
  | 201 => 16
  | 202 => 18
  | 203 => 13
  | 204 => 1000
  | 205 => 1000
  | 206 => 21
  | 207 => 12
  | 208 => 25
  | 209 => 1000
  | 210 => 24
  | 211 => 1000
  | 212 => 3
  | 213 => 2
  | 214 => 21
  | 215 => 2
  | 216 => 16
  | 217 => 15
  | 218 => 19
  | 219 => 14
  | 220 => 4
  | 221 => 3
  | 222 => 20
  | 223 => 11
  | 224 => 29
  | 225 => 1000
  | 226 => 26
  | 227 => 7
  | 228 => 1000
  | 229 => 1000
  | 230 => 25
  | 231 => 6
  | 232 => 30
  | 233 => 39
  | 234 => 31
  | 235 => 36
  | 236 => 1000
  | 237 => 1000
  | 238 => 34
  | 239 => 35
  | 240 => 28
  | 241 => 1000
  | 242 => 27
  | 243 => 1000
  | 244 => 6
  | 245 => 5
  | 246 => 24
  | 247 => 5
  | 248 => 29
  | 249 => 38
  | 250 => 32
  | 251 => 37
  | 252 => 7
  | 253 => 6
  | 254 => 33
  | 255 => 34
  | _ => 1000

theorem rho_init : rho (enc T.init) = 52 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the **length**: `rho` decreases by at most one per step. -/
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

/-- A shortest plan, of length 52. -/
def plan : List (Action (Fin 8)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨0, true⟩, ⟨6, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 52 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 52 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 52 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 52` on `8` variables with `|G| = 7`** (one hole). -/
theorem T_minLen : minLen T = 52 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 7 := by decide

/-- **The record statement**: an 8-variable, one-hole task with shortest plan 52. -/
theorem exists_minLen_52 :
    ∃ (T : Task (Fin 8)), T.Solvable ∧ T.goal.card = 7 ∧ minLen T = 52 :=
  ⟨T, T_solvable, T_goal_card, T_minLen⟩

/-- **The certified one-hole constant at `n = 8` is at least `52/64 = 0.8125`**:
`HoleBound C` forces `52 <= C * 8 * 8`.  (Supersedes the `51/64` of `Hole8.lean`.) -/
theorem holeBound_const_ge_52 (C : ℕ) (h : HoleBound C) : 52 ≤ C * 8 * 8 := by
  have h1 := h 8 T T_solvable (by rw [T_goal_card])
  rw [T_minLen] at h1
  omega

end Record52
end Strips11
