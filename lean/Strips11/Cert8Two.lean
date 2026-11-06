/-
  A SECOND two-goal certificate at `n = 8` (swarm smw53onkt, member m10; addendum 163).

      T_goal_card = 2,  T_minLen = 27,  refute_two_goal_linear.
  Two above the tree's old `TwoGoal8` value 25; `TwoGoal8b` (36 at n = 8, verified independently)
  is stronger.  On present evidence the two-goal extremum is TRIANGULAR at both n = 6 (21 = tri 6)
  and n = 8 (36 = tri 8) -- a sharper CONJECTURE than "not linear"; do not state it as a result.
  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11

namespace Cert8Two

open Witness

/-- The goal literals. -/
def goalL : List (Lit (Fin 8)) := [⟨1, true⟩,
  ⟨3, false⟩]

/-- The action set. -/
def actL : List (Action (Fin 8)) := [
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
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩
  ]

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
  | 0 => 27
  | 1 => 12
  | 2 => 0
  | 3 => 0
  | 4 => 3
  | 5 => 3
  | 6 => 0
  | 7 => 0
  | 8 => 11
  | 9 => 11
  | 10 => 1
  | 11 => 1
  | 12 => 4
  | 13 => 4
  | 14 => 1
  | 15 => 1
  | 16 => 2
  | 17 => 2
  | 18 => 0
  | 19 => 0
  | 20 => 2
  | 21 => 2
  | 22 => 0
  | 23 => 0
  | 24 => 10
  | 25 => 10
  | 26 => 2
  | 27 => 2
  | 28 => 5
  | 29 => 5
  | 30 => 2
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 0
  | 35 => 0
  | 36 => 1
  | 37 => 1
  | 38 => 0
  | 39 => 0
  | 40 => 2
  | 41 => 2
  | 42 => 1
  | 43 => 1
  | 44 => 2
  | 45 => 2
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 0
  | 51 => 0
  | 52 => 1
  | 53 => 1
  | 54 => 0
  | 55 => 0
  | 56 => 9
  | 57 => 9
  | 58 => 8
  | 59 => 8
  | 60 => 6
  | 61 => 6
  | 62 => 7
  | 63 => 7
  | 64 => 26
  | 65 => 12
  | 66 => 0
  | 67 => 0
  | 68 => 3
  | 69 => 3
  | 70 => 0
  | 71 => 0
  | 72 => 11
  | 73 => 11
  | 74 => 1
  | 75 => 1
  | 76 => 4
  | 77 => 4
  | 78 => 1
  | 79 => 1
  | 80 => 2
  | 81 => 2
  | 82 => 0
  | 83 => 0
  | 84 => 2
  | 85 => 2
  | 86 => 0
  | 87 => 0
  | 88 => 10
  | 89 => 10
  | 90 => 2
  | 91 => 2
  | 92 => 5
  | 93 => 5
  | 94 => 2
  | 95 => 2
  | 96 => 1
  | 97 => 1
  | 98 => 0
  | 99 => 0
  | 100 => 1
  | 101 => 1
  | 102 => 0
  | 103 => 0
  | 104 => 2
  | 105 => 2
  | 106 => 1
  | 107 => 1
  | 108 => 2
  | 109 => 2
  | 110 => 1
  | 111 => 1
  | 112 => 1
  | 113 => 1
  | 114 => 0
  | 115 => 0
  | 116 => 1
  | 117 => 1
  | 118 => 0
  | 119 => 0
  | 120 => 9
  | 121 => 9
  | 122 => 8
  | 123 => 8
  | 124 => 6
  | 125 => 6
  | 126 => 7
  | 127 => 7
  | 128 => 24
  | 129 => 13
  | 130 => 0
  | 131 => 0
  | 132 => 3
  | 133 => 3
  | 134 => 0
  | 135 => 0
  | 136 => 23
  | 137 => 14
  | 138 => 1
  | 139 => 1
  | 140 => 4
  | 141 => 4
  | 142 => 1
  | 143 => 1
  | 144 => 2
  | 145 => 2
  | 146 => 0
  | 147 => 0
  | 148 => 2
  | 149 => 2
  | 150 => 0
  | 151 => 0
  | 152 => 22
  | 153 => 15
  | 154 => 2
  | 155 => 2
  | 156 => 5
  | 157 => 5
  | 158 => 2
  | 159 => 2
  | 160 => 1
  | 161 => 1
  | 162 => 0
  | 163 => 0
  | 164 => 1
  | 165 => 1
  | 166 => 0
  | 167 => 0
  | 168 => 2
  | 169 => 2
  | 170 => 1
  | 171 => 1
  | 172 => 2
  | 173 => 2
  | 174 => 1
  | 175 => 1
  | 176 => 1
  | 177 => 1
  | 178 => 0
  | 179 => 0
  | 180 => 1
  | 181 => 1
  | 182 => 0
  | 183 => 0
  | 184 => 21
  | 185 => 16
  | 186 => 20
  | 187 => 17
  | 188 => 6
  | 189 => 6
  | 190 => 19
  | 191 => 18
  | 192 => 25
  | 193 => 13
  | 194 => 0
  | 195 => 0
  | 196 => 3
  | 197 => 3
  | 198 => 0
  | 199 => 0
  | 200 => 24
  | 201 => 14
  | 202 => 1
  | 203 => 1
  | 204 => 4
  | 205 => 4
  | 206 => 1
  | 207 => 1
  | 208 => 2
  | 209 => 2
  | 210 => 0
  | 211 => 0
  | 212 => 2
  | 213 => 2
  | 214 => 0
  | 215 => 0
  | 216 => 23
  | 217 => 15
  | 218 => 2
  | 219 => 2
  | 220 => 5
  | 221 => 5
  | 222 => 2
  | 223 => 2
  | 224 => 1
  | 225 => 1
  | 226 => 0
  | 227 => 0
  | 228 => 1
  | 229 => 1
  | 230 => 0
  | 231 => 0
  | 232 => 2
  | 233 => 2
  | 234 => 1
  | 235 => 1
  | 236 => 2
  | 237 => 2
  | 238 => 1
  | 239 => 1
  | 240 => 1
  | 241 => 1
  | 242 => 0
  | 243 => 0
  | 244 => 1
  | 245 => 1
  | 246 => 0
  | 247 => 0
  | 248 => 22
  | 249 => 16
  | 250 => 21
  | 251 => 17
  | 252 => 6
  | 253 => 6
  | 254 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 27 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction. -/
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

/-- A shortest plan. -/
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
  ⟨⟨5, true⟩, ⟨1, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 27 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 27 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 27 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen : minLen T = 27 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 2 := by decide

#print axioms T_minLen
#print axioms T_goal_card
theorem T_n : Fintype.card (Fin 8) = 8 := rfl

theorem T_gt_three_n : minLen T > 3 * 8 := by
  rw [T_minLen]
  norm_num

#print axioms T_gt_three_n
/-- **Negative result.**  No linear bound of the form `minLen <= 3 n` can hold for tasks with
two goal literals: this 8-variable task needs 27 > 3 * 8 steps. -/
theorem refute_two_goal_linear :
    ¬ (∀ (m : ℕ) (T : Task (Fin m)), T.Solvable → T.goal.card = 2 → minLen T ≤ 3 * m) := by
  intro h
  have h1 : minLen T ≤ 3 * 8 := h 8 T T_solvable T_goal_card
  rw [T_minLen] at h1
  norm_num at h1

#print axioms refute_two_goal_linear


end Cert8Two

end Strips11
