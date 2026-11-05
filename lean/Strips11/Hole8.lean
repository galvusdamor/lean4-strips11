/-
A certified extremal datum in the HoleBound regime, by the relocation potential method.

The task `T8` below has 8 variables, 19 actions and a goal of size 7 = n − 1, and

* `T8_minLen : minLen T8 = 51`,  and
* `T8_reloc_lower : every plan solving T8 has at least 51 relocation steps`.

Since `51 = 0.796875 · 8²`, this pins the constant of `HoleBound C` (every solvable task with
`|G| ≤ n − 1` has a plan of length `≤ C n²`) from below at `C ≥ 51/64 > 0.79` on this instance,
and it shows the *relocation* count itself reaches `0.79 n²` in the hole regime: the
`HoleBound 1` corner of the theory has at most 26% slack at n = 8.

Everything is proved from `RelocPot.reloc_lower_bound` (the relocation potential method) plus
a kernel-checked potential table.  No `sorry`; standard axioms only.
-/
import Strips11.RelocPot
import Strips11.Bellman

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace Hole8

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The goal literals: `x₁ x₂ ¬x₃ x₄ x₅ ¬x₆ x₇`. -/
def goalL : List (Lit (Fin 8)) :=
  [⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, false⟩, ⟨7, true⟩]

/-- The 19 actions. -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨2, true⟩, ⟨0, false⟩⟩, ⟨⟨6, false⟩, ⟨7, false⟩⟩, ⟨⟨6, true⟩, ⟨7, true⟩⟩, ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨1, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨5, false⟩, ⟨6, false⟩⟩, ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩, ⟨⟨3, false⟩, ⟨5, false⟩⟩, ⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩, ⟨⟨4, false⟩, ⟨7, false⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩
  ]

/-- The task: initial state all-false, the seven goal literals above, the 19 actions. -/
def T8 : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-- Encode a state as a number in `[0, 256)`. -/
def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h1 : ∀ v : Fin 8, (if s v then 2 ^ (v : ℕ) else 0) ≤ 2 ^ (v : ℕ) := by
    intro v
    split <;> simp
  have h2 : (∑ v : Fin 8, 2 ^ (v : ℕ)) = 255 := by decide
  have h3 : encv s ≤ 255 := by
    calc encv s ≤ ∑ v : Fin 8, 2 ^ (v : ℕ) := Finset.sum_le_sum (fun v _ => h1 v)
      _ = 255 := h2
  omega

/-- The encoding of a state as an element of `Fin 256`. -/
def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- The exact relocation potential: the minimal number of relocations from the state to a goal
state (`1000` on states from which no goal state is reachable). -/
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
  | 20 => 8
  | 21 => 7
  | 22 => 46
  | 23 => 6
  | 24 => 41
  | 25 => 40
  | 26 => 44
  | 27 => 39
  | 28 => 9
  | 29 => 8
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
  | 52 => 7
  | 53 => 6
  | 54 => 25
  | 55 => 5
  | 56 => 30
  | 57 => 39
  | 58 => 33
  | 59 => 38
  | 60 => 8
  | 61 => 7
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
  | 84 => 5
  | 85 => 4
  | 86 => 23
  | 87 => 3
  | 88 => 18
  | 89 => 17
  | 90 => 21
  | 91 => 16
  | 92 => 6
  | 93 => 5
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
  | 116 => 6
  | 117 => 5
  | 118 => 24
  | 119 => 4
  | 120 => 29
  | 121 => 38
  | 122 => 32
  | 123 => 37
  | 124 => 7
  | 125 => 6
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
  | 148 => 3
  | 149 => 2
  | 150 => 21
  | 151 => 1
  | 152 => 16
  | 153 => 15
  | 154 => 19
  | 155 => 14
  | 156 => 4
  | 157 => 3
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
  | 180 => 1
  | 181 => 1
  | 182 => 0
  | 183 => 0
  | 184 => 5
  | 185 => 14
  | 186 => 8
  | 187 => 13
  | 188 => 2
  | 189 => 2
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
  | 212 => 4
  | 213 => 3
  | 214 => 22
  | 215 => 2
  | 216 => 17
  | 217 => 16
  | 218 => 20
  | 219 => 15
  | 220 => 5
  | 221 => 4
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
  | 244 => 5
  | 245 => 4
  | 246 => 23
  | 247 => 3
  | 248 => 28
  | 249 => 37
  | 250 => 31
  | 251 => 36
  | 252 => 6
  | 253 => 5
  | 254 => 32
  | 255 => 33
  | _ => 1000

theorem rho_init : rho (enc T8.init) = 51 := by decide

/-- The potential vanishes on goal states. -/
theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T8.goal, s.Sat l) → rho (enc s) = 0 := by decide

/-- The potential never drops by more than one per relocation, and never along a self-flip. -/
theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by decide

/-- **Every plan solving `T8` has at least 51 relocations.** -/
theorem T8_reloc_lower : ∀ π : List (Action (Fin 8)), T8.Solves π → 51 ≤ relocCount π := by
  intro π hπ
  have hgoal : ∀ s : State (Fin 8), (∀ l ∈ T8.goal, s.Sat l) → rho (enc s) = 0 := rho_goal
  have hstep : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ T8.acts → s.Sat a.pre →
      rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
    intro s a ha hs
    exact rho_step s a (by simpa [T8] using ha) hs
  have := RelocPot.reloc_lower_bound (T := T8) (ρ := fun s => rho (enc s)) hgoal hstep hπ
  simpa [rho_init] using this

/-- A 51-step plan. -/
def plan51 : List (Action (Fin 8)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨2, false⟩⟩, ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨0, true⟩, ⟨5, true⟩⟩, ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩, ⟨⟨6, true⟩, ⟨7, true⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨1, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨5, false⟩, ⟨6, false⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨1, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩, ⟨⟨3, true⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨2, false⟩⟩, ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩, ⟨⟨1, false⟩, ⟨3, false⟩⟩, ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨2, true⟩⟩, ⟨⟨1, true⟩, ⟨4, true⟩⟩
  ]

theorem plan51_solves : T8.Solves plan51 := by decide

theorem plan51_len : plan51.length = 51 := by decide

theorem T8_solvable : T8.Solvable := ⟨plan51, plan51_solves⟩

theorem T8_minLen_le : minLen T8 ≤ 51 := by
  have h := minLen_le (T := T8) plan51_solves
  rwa [plan51_len] at h

theorem T8_minLen_ge : 51 ≤ minLen T8 := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T8) T8_solvable
  have h1 : 51 ≤ relocCount π := T8_reloc_lower π hsol
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  omega

/-- **The exact optimum: `minLen T8 = 51`.** -/
theorem T8_minLen : minLen T8 = 51 := le_antisymm T8_minLen_le T8_minLen_ge

/-- The goal has 7 = n − 1 literals, so `T8` lies in the `HoleBound` regime. -/
theorem T8_goal_card : T8.goal.card = 7 := by decide

/-- **Sharpness for `HoleBound`:** a solvable task with `|G| = n − 1` whose shortest plan has
length `51 > 0.79 · n²`. -/
theorem T8_sharp : T8.goal.card ≤ 8 - 1 ∧ 79 * 8 ^ 2 ≤ 100 * minLen T8 := by
  refine ⟨by decide, ?_⟩
  rw [T8_minLen]
  norm_num

/-- The same instance shows the relocation count itself is `0.79 n²` at `n = 8`. -/
theorem T8_reloc_sharp : ∀ π : List (Action (Fin 8)), T8.Solves π → 79 * 8 ^ 2 ≤ 100 * relocCount π := by
  intro π hπ
  have h := T8_reloc_lower π hπ
  omega

end Hole8
end Strips11
