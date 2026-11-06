/-
  TWO GOAL LITERALS ATTAIN THE TRIANGULAR BOUND (swarm smw52u8uw, member m7; addendum 156).

      T_minLen     :  minLen T = 36        on n = 8 variables, 26 distinct actions, init = 0^8
      T_goal_card  :  T.goal.card = 2      (goal literals x3 = 1, x5 = 0)

  `36 = 8*9/2 = n(n+1)/2`.  So **the quadratic difficulty is not indexed by the goal size**: two
  goal literals already reach the sharp triangular value at n = 8.  This kills any "cost per goal
  literal with a bounded constant" currency: the measured `minLen/(|G| n)` on the extremal
  2-literal instances is 1.75, 2.0, 2.25 at n = 6, 7, 8, i.e. `(n+1)/4`, growing.

  Independently checked by the assistant from the instance file: exact minLen = 36, a 36-step
  shortest plan, write profile `(x0..x7) = 3,5,4,7,2,8,1,6`, and a read->write digraph that is
  ONE SCC containing all 8 variables (`n_A = 0`).  So this is also a *goal-poor* witness of the
  "the whole length is cyclic" phenomenon, which previously only the records (|G| = 5..8) showed.
  On this instance (AC) holds with room (`n_C * laps = 96 >= 36`), which is why the records never
  revealed that (AC) is false -- that took the closed ring, whose `laps` stays at 4.

  The goal-size profile of the found extremal instances (`gprof.c`, exact over all 2^k goals):
  k=1 gives exactly `n` (the single-goal law), k=2 jumps to `T(n)`, each further literal costs
  exactly 1, for n = 6, 7, 8.  **Certified equality only at n = 6, 7, 8**; at n = 9 the search
  reaches 37 against T(9) = 45, so nothing beyond n = 8 is claimed.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Path6

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Strips11

namespace TwoGoal8b

open Witness

/-- The two goal literals. -/
def goalL : List (Lit (Fin 8)) := [⟨3, true⟩,
  ⟨5, false⟩]

/-- The action set (28 actions). -/
def actL : List (Action (Fin 8)) := [⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨2, true⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨6, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩]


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
  | 0 => 36
  | 1 => 10
  | 2 => 3
  | 3 => 3
  | 4 => 20
  | 5 => 11
  | 6 => 3
  | 7 => 3
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 35
  | 17 => 10
  | 18 => 3
  | 19 => 3
  | 20 => 34
  | 21 => 11
  | 22 => 3
  | 23 => 3
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 21
  | 65 => 10
  | 66 => 3
  | 67 => 3
  | 68 => 20
  | 69 => 11
  | 70 => 3
  | 71 => 3
  | 72 => 0
  | 73 => 0
  | 74 => 0
  | 75 => 0
  | 76 => 0
  | 77 => 0
  | 78 => 0
  | 79 => 0
  | 80 => 22
  | 81 => 10
  | 82 => 3
  | 83 => 3
  | 84 => 23
  | 85 => 11
  | 86 => 3
  | 87 => 3
  | 88 => 0
  | 89 => 0
  | 90 => 0
  | 91 => 0
  | 92 => 0
  | 93 => 0
  | 94 => 0
  | 95 => 0
  | 96 => 2
  | 97 => 2
  | 98 => 2
  | 99 => 2
  | 100 => 2
  | 101 => 2
  | 102 => 2
  | 103 => 2
  | 104 => 1
  | 105 => 1
  | 106 => 1
  | 107 => 1
  | 108 => 1
  | 109 => 1
  | 110 => 1
  | 111 => 1
  | 112 => 2
  | 113 => 2
  | 114 => 2
  | 115 => 2
  | 116 => 2
  | 117 => 2
  | 118 => 2
  | 119 => 2
  | 120 => 1
  | 121 => 1
  | 122 => 1
  | 123 => 1
  | 124 => 1
  | 125 => 1
  | 126 => 1
  | 127 => 1
  | 128 => 9
  | 129 => 9
  | 130 => 4
  | 131 => 4
  | 132 => 19
  | 133 => 12
  | 134 => 4
  | 135 => 4
  | 136 => 0
  | 137 => 0
  | 138 => 0
  | 139 => 0
  | 140 => 0
  | 141 => 0
  | 142 => 0
  | 143 => 0
  | 144 => 9
  | 145 => 9
  | 146 => 4
  | 147 => 4
  | 148 => 33
  | 149 => 12
  | 150 => 4
  | 151 => 4
  | 152 => 0
  | 153 => 0
  | 154 => 0
  | 155 => 0
  | 156 => 0
  | 157 => 0
  | 158 => 0
  | 159 => 0
  | 160 => 8
  | 161 => 8
  | 162 => 5
  | 163 => 5
  | 164 => 18
  | 165 => 13
  | 166 => 5
  | 167 => 5
  | 168 => 7
  | 169 => 7
  | 170 => 6
  | 171 => 6
  | 172 => 17
  | 173 => 14
  | 174 => 16
  | 175 => 15
  | 176 => 8
  | 177 => 8
  | 178 => 5
  | 179 => 5
  | 180 => 32
  | 181 => 13
  | 182 => 5
  | 183 => 5
  | 184 => 7
  | 185 => 7
  | 186 => 6
  | 187 => 6
  | 188 => 31
  | 189 => 14
  | 190 => 30
  | 191 => 29
  | 192 => 9
  | 193 => 9
  | 194 => 4
  | 195 => 4
  | 196 => 19
  | 197 => 12
  | 198 => 4
  | 199 => 4
  | 200 => 0
  | 201 => 0
  | 202 => 0
  | 203 => 0
  | 204 => 0
  | 205 => 0
  | 206 => 0
  | 207 => 0
  | 208 => 9
  | 209 => 9
  | 210 => 4
  | 211 => 4
  | 212 => 24
  | 213 => 12
  | 214 => 4
  | 215 => 4
  | 216 => 0
  | 217 => 0
  | 218 => 0
  | 219 => 0
  | 220 => 0
  | 221 => 0
  | 222 => 0
  | 223 => 0
  | 224 => 8
  | 225 => 8
  | 226 => 5
  | 227 => 5
  | 228 => 18
  | 229 => 13
  | 230 => 5
  | 231 => 5
  | 232 => 7
  | 233 => 7
  | 234 => 6
  | 235 => 6
  | 236 => 17
  | 237 => 14
  | 238 => 16
  | 239 => 15
  | 240 => 8
  | 241 => 8
  | 242 => 5
  | 243 => 5
  | 244 => 25
  | 245 => 13
  | 246 => 5
  | 247 => 5
  | 248 => 7
  | 249 => 7
  | 250 => 6
  | 251 => 6
  | 252 => 26
  | 253 => 14
  | 254 => 27
  | 255 => 28
  | _ => 1000

theorem rho_init : rho (enc T.init) = 36 := by decide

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

/-- A shortest plan, of length 36. -/
def plan : List (Action (Fin 8)) := [⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨6, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨7, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩]


theorem plan_solves : T.Solves plan := by decide

theorem plan_len : plan.length = 36 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 36 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 36 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **Two goal literals already need 36 = 8*9/2 steps at n = 8.** -/
theorem T_minLen : minLen T = 36 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 2 := by decide

theorem T_n : Fintype.card (Fin 8) = 8 := rfl

#print axioms T_minLen
#print axioms T_goal_card

end TwoGoal8b

end Strips11
