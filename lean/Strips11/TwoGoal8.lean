/-
  |G| DOES NOT CARRY THE DIFFICULTY: an 8-variable task with TWO goal literals and `minLen = 25 > 3n`
  (swarm smw41nhmq, member m7).

  The tree's only bound at `|G| = 2` is `(2n+1)^2` (`Bounds.lean`).  This file machine-checks an
  8-variable task -- `Cert8b`'s action set trimmed to 18 actions, goal `x3 = 0, x4 = 1` -- with a full
  256-entry distance table (`rho_init`, `rho_goal`, `rho_step` by `decide`) and an explicit plan:

      T_minLen     : minLen T = 25          (and 25 > 3 * 8 = 24)
      T_goal_card  : T.goal.card = 2

  So a small goal does NOT make a task short: the difficulty is not indexed by the number of goal
  literals.  This matters for the reading of the two measured constants: `excess <= 6n` and
  `M_good <= 6n` are both PER VARIABLE, and they coincide with a "6 per goal literal" reading only on
  the engine family, where `|G| = n` (addendum 125).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Path6

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11

namespace TwoGoal8

open Witness

/-- The two goal literals. -/
def goalL : List (Lit (Fin 8)) := [⟨3, false⟩,
  ⟨4, true⟩]

/-- The trimmed action set (18 actions). -/
def actL : List (Action (Fin 8)) := [⟨⟨0, false⟩, ⟨6, true⟩⟩,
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
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩]

/-- The task: all-false start, two goal literals. -/
def T : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the nearest goal state (`1000` if there is none). -/
def rho (i : Fin 256) : ℕ :=
match (i : ℕ) with
  | 0 => 25
  | 1 => 10
  | 2 => 2
  | 3 => 2
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 9
  | 9 => 9
  | 10 => 3
  | 11 => 3
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 8
  | 25 => 8
  | 26 => 4
  | 27 => 4
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 4
  | 41 => 4
  | 42 => 3
  | 43 => 3
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 7
  | 57 => 7
  | 58 => 6
  | 59 => 6
  | 60 => 4
  | 61 => 4
  | 62 => 5
  | 63 => 5
  | 64 => 24
  | 65 => 10
  | 66 => 2
  | 67 => 2
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 9
  | 73 => 9
  | 74 => 3
  | 75 => 3
  | 76 => 2
  | 77 => 2
  | 78 => 2
  | 79 => 2
  | 80 => 0
  | 81 => 0
  | 82 => 0
  | 83 => 0
  | 84 => 0
  | 85 => 0
  | 86 => 0
  | 87 => 0
  | 88 => 8
  | 89 => 8
  | 90 => 4
  | 91 => 4
  | 92 => 3
  | 93 => 3
  | 94 => 3
  | 95 => 3
  | 96 => 3
  | 97 => 3
  | 98 => 2
  | 99 => 2
  | 100 => 1
  | 101 => 1
  | 102 => 1
  | 103 => 1
  | 104 => 4
  | 105 => 4
  | 106 => 3
  | 107 => 3
  | 108 => 2
  | 109 => 2
  | 110 => 2
  | 111 => 2
  | 112 => 0
  | 113 => 0
  | 114 => 0
  | 115 => 0
  | 116 => 0
  | 117 => 0
  | 118 => 0
  | 119 => 0
  | 120 => 7
  | 121 => 7
  | 122 => 6
  | 123 => 6
  | 124 => 4
  | 125 => 4
  | 126 => 5
  | 127 => 5
  | 128 => 22
  | 129 => 11
  | 130 => 2
  | 131 => 2
  | 132 => 1
  | 133 => 1
  | 134 => 1
  | 135 => 1
  | 136 => 21
  | 137 => 12
  | 138 => 3
  | 139 => 3
  | 140 => 2
  | 141 => 2
  | 142 => 2
  | 143 => 2
  | 144 => 0
  | 145 => 0
  | 146 => 0
  | 147 => 0
  | 148 => 0
  | 149 => 0
  | 150 => 0
  | 151 => 0
  | 152 => 20
  | 153 => 13
  | 154 => 4
  | 155 => 4
  | 156 => 3
  | 157 => 3
  | 158 => 3
  | 159 => 3
  | 160 => 3
  | 161 => 3
  | 162 => 2
  | 163 => 2
  | 164 => 1
  | 165 => 1
  | 166 => 1
  | 167 => 1
  | 168 => 4
  | 169 => 4
  | 170 => 3
  | 171 => 3
  | 172 => 2
  | 173 => 2
  | 174 => 2
  | 175 => 2
  | 176 => 0
  | 177 => 0
  | 178 => 0
  | 179 => 0
  | 180 => 0
  | 181 => 0
  | 182 => 0
  | 183 => 0
  | 184 => 19
  | 185 => 14
  | 186 => 18
  | 187 => 15
  | 188 => 4
  | 189 => 4
  | 190 => 17
  | 191 => 16
  | 192 => 23
  | 193 => 11
  | 194 => 2
  | 195 => 2
  | 196 => 1
  | 197 => 1
  | 198 => 1
  | 199 => 1
  | 200 => 22
  | 201 => 12
  | 202 => 3
  | 203 => 3
  | 204 => 2
  | 205 => 2
  | 206 => 2
  | 207 => 2
  | 208 => 0
  | 209 => 0
  | 210 => 0
  | 211 => 0
  | 212 => 0
  | 213 => 0
  | 214 => 0
  | 215 => 0
  | 216 => 21
  | 217 => 13
  | 218 => 4
  | 219 => 4
  | 220 => 3
  | 221 => 3
  | 222 => 3
  | 223 => 3
  | 224 => 3
  | 225 => 3
  | 226 => 2
  | 227 => 2
  | 228 => 1
  | 229 => 1
  | 230 => 1
  | 231 => 1
  | 232 => 4
  | 233 => 4
  | 234 => 3
  | 235 => 3
  | 236 => 2
  | 237 => 2
  | 238 => 2
  | 239 => 2
  | 240 => 0
  | 241 => 0
  | 242 => 0
  | 243 => 0
  | 244 => 0
  | 245 => 0
  | 246 => 0
  | 247 => 0
  | 248 => 20
  | 249 => 14
  | 250 => 19
  | 251 => 15
  | 252 => 4
  | 253 => 4
  | 254 => 1000
  | 255 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 25 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction: `rho` decreases by at most one per step. -/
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

/-- A shortest plan, of length 25. -/
def plan : List (Action (Fin 8)) := [⟨⟨0, false⟩, ⟨6, true⟩⟩,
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
  ⟨⟨2, true⟩, ⟨4, true⟩⟩]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 25 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 25 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 25 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **Two goal literals already need 25 > 3 * 8 steps.** -/
theorem T_minLen : minLen T = 25 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 2 := by decide

theorem T_n : Fintype.card (Fin 8) = 8 := rfl

#print axioms T_minLen
#print axioms T_goal_card

end TwoGoal8

end Strips11
