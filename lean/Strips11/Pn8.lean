/-
  **`P_n` AT n = 8: `minLen = 49`, and it EXCEEDS the acyclic class bound by 75%**
  (swarm smw55kcow, member m4; addendum 171).

      Pn8.P8_minLen             :  minLen P8 = 49          (= 32 + 20 - 3, i.e. n^2/2 + 2.5n - 3, even n)
      Pn8.P8_exceeds_acyclic_cap:  8*7/2 = 28 < minLen P8   -- the acyclic cap is exceeded by a factor 1.75
      Pn8.P8_not_acyclic        :  not ACap.AcyclicD P8     -- D is strongly connected on all 8 variables
      Pn8.P8_not_ranked         :  not exists rho, ACap.Ranked P8 rho

  So the published quadratic family's extremal instance is PROVABLY outside every `Ranked`/acyclic
  theorem in the tree, and no rank certificate exists at all -- the acyclic theorem is INAPPLICABLE
  here, not merely loose.  That is the concrete form of what `SCCReduction` says abstractly.

  With `PnCert10` (72 at n = 10) the tree now certifies `P_n` at n = 8 and n = 10; `Pn9` (56) was
  OOM-killed at build time and is NOT integrated, so the table is n = 8, 10.

  Method: `rho` = exact reverse-BFS distance to the goal over all 2^n states, `rho_init`/`rho_goal`/
  `rho_step` by `decide`, `RelocPot.reloc_lower_bound`, plus an explicit 49-step plan.  The value 49 is
  independently confirmed by the assistant's own BFS (the family gives 30, 35, 49, 56, 72, 81, 99 at
  n = 6..12).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.RelocPot
import Strips11.ACap
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace Pn8

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The goal: the state furthest from `0^8` in the chorded twisted cycle. -/
def goalL : List (Lit (Fin 8)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, true⟩, ⟨6, false⟩, ⟨7, true⟩]

/-- The 17 actions of `P_8`. -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩
  ]

def P8 : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the goal state (`1000` if unreachable). -/
def rho (i : Fin 256) : ℕ :=
  match (i : ℕ) with
  | 0 => 49
  | 1 => 48
  | 2 => 46
  | 3 => 47
  | 4 => 44
  | 5 => 43
  | 6 => 45
  | 7 => 46
  | 8 => 42
  | 9 => 41
  | 10 => 39
  | 11 => 40
  | 12 => 43
  | 13 => 42
  | 14 => 44
  | 15 => 45
  | 16 => 40
  | 17 => 39
  | 18 => 37
  | 19 => 38
  | 20 => 35
  | 21 => 34
  | 22 => 36
  | 23 => 37
  | 24 => 41
  | 25 => 40
  | 26 => 38
  | 27 => 39
  | 28 => 42
  | 29 => 41
  | 30 => 43
  | 31 => 44
  | 32 => 38
  | 33 => 37
  | 34 => 35
  | 35 => 36
  | 36 => 33
  | 37 => 32
  | 38 => 34
  | 39 => 35
  | 40 => 31
  | 41 => 30
  | 42 => 12
  | 43 => 29
  | 44 => 32
  | 45 => 31
  | 46 => 33
  | 47 => 34
  | 48 => 39
  | 49 => 38
  | 50 => 36
  | 51 => 37
  | 52 => 34
  | 53 => 33
  | 54 => 35
  | 55 => 36
  | 56 => 40
  | 57 => 39
  | 58 => 37
  | 59 => 38
  | 60 => 41
  | 61 => 40
  | 62 => 42
  | 63 => 43
  | 64 => 36
  | 65 => 35
  | 66 => 33
  | 67 => 34
  | 68 => 31
  | 69 => 30
  | 70 => 32
  | 71 => 33
  | 72 => 29
  | 73 => 28
  | 74 => 10
  | 75 => 27
  | 76 => 30
  | 77 => 29
  | 78 => 31
  | 79 => 32
  | 80 => 27
  | 81 => 26
  | 82 => 8
  | 83 => 25
  | 84 => 6
  | 85 => 5
  | 86 => 7
  | 87 => 24
  | 88 => 28
  | 89 => 27
  | 90 => 9
  | 91 => 26
  | 92 => 29
  | 93 => 28
  | 94 => 30
  | 95 => 31
  | 96 => 37
  | 97 => 36
  | 98 => 34
  | 99 => 35
  | 100 => 32
  | 101 => 31
  | 102 => 33
  | 103 => 34
  | 104 => 30
  | 105 => 29
  | 106 => 11
  | 107 => 28
  | 108 => 31
  | 109 => 30
  | 110 => 32
  | 111 => 33
  | 112 => 38
  | 113 => 37
  | 114 => 35
  | 115 => 36
  | 116 => 33
  | 117 => 32
  | 118 => 34
  | 119 => 35
  | 120 => 39
  | 121 => 38
  | 122 => 36
  | 123 => 37
  | 124 => 40
  | 125 => 39
  | 126 => 41
  | 127 => 42
  | 128 => 34
  | 129 => 33
  | 130 => 31
  | 131 => 32
  | 132 => 29
  | 133 => 28
  | 134 => 30
  | 135 => 31
  | 136 => 27
  | 137 => 26
  | 138 => 24
  | 139 => 25
  | 140 => 28
  | 141 => 27
  | 142 => 29
  | 143 => 30
  | 144 => 25
  | 145 => 24
  | 146 => 22
  | 147 => 23
  | 148 => 20
  | 149 => 3
  | 150 => 21
  | 151 => 22
  | 152 => 26
  | 153 => 25
  | 154 => 23
  | 155 => 24
  | 156 => 27
  | 157 => 26
  | 158 => 28
  | 159 => 29
  | 160 => 23
  | 161 => 22
  | 162 => 20
  | 163 => 21
  | 164 => 18
  | 165 => 1
  | 166 => 19
  | 167 => 20
  | 168 => 16
  | 169 => 15
  | 170 => 13
  | 171 => 14
  | 172 => 17
  | 173 => 0
  | 174 => 18
  | 175 => 19
  | 176 => 24
  | 177 => 23
  | 178 => 21
  | 179 => 22
  | 180 => 19
  | 181 => 2
  | 182 => 20
  | 183 => 21
  | 184 => 25
  | 185 => 24
  | 186 => 22
  | 187 => 23
  | 188 => 26
  | 189 => 25
  | 190 => 27
  | 191 => 28
  | 192 => 35
  | 193 => 34
  | 194 => 32
  | 195 => 33
  | 196 => 30
  | 197 => 29
  | 198 => 31
  | 199 => 32
  | 200 => 28
  | 201 => 27
  | 202 => 25
  | 203 => 26
  | 204 => 29
  | 205 => 28
  | 206 => 30
  | 207 => 31
  | 208 => 26
  | 209 => 25
  | 210 => 23
  | 211 => 24
  | 212 => 21
  | 213 => 4
  | 214 => 22
  | 215 => 23
  | 216 => 27
  | 217 => 26
  | 218 => 24
  | 219 => 25
  | 220 => 28
  | 221 => 27
  | 222 => 29
  | 223 => 30
  | 224 => 36
  | 225 => 35
  | 226 => 33
  | 227 => 34
  | 228 => 31
  | 229 => 30
  | 230 => 32
  | 231 => 33
  | 232 => 29
  | 233 => 28
  | 234 => 26
  | 235 => 27
  | 236 => 30
  | 237 => 29
  | 238 => 31
  | 239 => 32
  | 240 => 37
  | 241 => 36
  | 242 => 34
  | 243 => 35
  | 244 => 32
  | 245 => 31
  | 246 => 33
  | 247 => 34
  | 248 => 38
  | 249 => 37
  | 250 => 35
  | 251 => 36
  | 252 => 39
  | 253 => 38
  | 254 => 40
  | 255 => 41
  | _ => 1000

theorem rho_init : rho (enc P8.init) = 49 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ P8.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_list : ∀ (s : State (Fin 8)) (j : Fin actL.length),
    s.Sat (actL.get j).pre →
    rho (enc s) ≤ (if isRelocB (actL.get j) then 1 else 0) + rho (enc (step s (actL.get j))) :=
  by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
  intro s a ha hs
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
  have h1 := rho_step_list s j (by rw [hj]; exact hs)
  rwa [hj] at h1

theorem P8_reloc_lower : ∀ π : List (Action (Fin 8)), P8.Solves π → 49 ≤ relocCount π := by
  intro π hπ
  have hgoal : ∀ s : State (Fin 8), (∀ l ∈ P8.goal, s.Sat l) → rho (enc s) = 0 := rho_goal
  have hstep : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ P8.acts → s.Sat a.pre →
      rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
    intro s a ha hs
    exact rho_step s a (by simpa [P8] using ha) hs
  have := RelocPot.reloc_lower_bound (T := P8) (ρ := fun s => rho (enc s)) hgoal hstep hπ
  simpa [rho_init] using this

/-- An explicit 49-step plan. -/
def plan : List (Action (Fin 8)) := [
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩
  ]

theorem plan_solves : P8.Solves plan := by decide
theorem plan_len : plan.length = 49 := by decide

theorem P8_solvable : P8.Solvable := ⟨plan, plan_solves⟩

theorem P8_minLen_le : minLen P8 ≤ 49 := by
  have h := minLen_le (T := P8) plan_solves
  rwa [plan_len] at h

theorem P8_minLen_ge : 49 ≤ minLen P8 := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := P8) P8_solvable
  have h1 : 49 ≤ relocCount π := P8_reloc_lower π hsol
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  omega

/-- **The exact optimum `minLen P8 = 49`.** -/
theorem P8_minLen : minLen P8 = 49 := le_antisymm P8_minLen_le P8_minLen_ge

theorem P8_goal_card : P8.goal.card = 8 := by decide

/-- `49` strictly exceeds the acyclic cap `n(n-1)/2`. -/
theorem P8_exceeds_acyclic_cap : 8 * (8 - 1) / 2 < minLen P8 := by
  rw [P8_minLen]
  decide

/-- **The extremal single-SCC instance is NOT acyclic**: it lies in the case that remains open. -/
theorem P8_not_acyclic : ¬ ACap.AcyclicD P8 := by
  intro hac
  have h := ACap.minLen_le_pred_mul_of_acyclic P8 P8_solvable hac (by decide : 0 < 8)
  rw [P8_minLen] at h
  omega

/-- **No rank certificate exists for the extremal instance**: it lies outside every
result derivable from `ACap.Ranked`, not only outside the acyclic cap. -/
theorem P8_not_ranked : ¬ ∃ rho : Fin 8 → ℕ, ACap.Ranked P8 rho := by
  intro h
  obtain ⟨rho, hrho⟩ := h
  exact P8_not_acyclic (ACap.acyclicD_of_ranked hrho)

end Pn8
end Strips11

#print axioms Strips11.Pn8.P8_minLen
