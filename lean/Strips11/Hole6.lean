/-
**The surviving conjecture `reloc ≤ n·|G|` is FALSE, machine-checked.**

HANDOFF §48 addendum 58 states the conjecture that fits all the extremal data gathered so far:

    every solvable task has a solving plan with at most  n · |G|  relocations

(`q(n) = n² + n`).  It is fitted to measurements of `reloc / n²` at goals of size `n` and `n−1`,
where it holds with about 20 % slack.  At **intermediate goal sizes it is false**: the bound
shrinks with `|G|` while the extremal *relocation* count does not shrink nearly as fast.

The witness is `T6` below: the 19 actions of the certified extremal instance `T8`
(`Hole8.lean`, `T8_reloc_lower`, `T8_minLen = 51`, `n = 8`) with the goal cut from 7 literals to

    x₂ = 1,  x₃ = 0,  x₄ = 1,  x₅ = 1,  x₆ = 0,  x₇ = 1                    (|G| = 6)

by deleting the goal literal `x₁ = 1`.  Machine-checked here:

* `T6_solvable`, `T6_goal_card : |G| = 6`, and `plan51_solves : T6.Solves plan51` — the same
  51-step plan still solves the smaller goal;
* `T6_reloc_lower : every solving plan of T6 has at least 51 relocations`, by the relocation
  potential method (`RelocPot.reloc_lower_bound`) with a kernel-checked table `rho6` (the exact
  number of relocations from each of the 256 states to a `T6`-goal state; four goal states, and
  `rho6 (0⁸) = 51`);
* `T6_minReloc : the exact minimum is 51`, and `51 > 48 = 8 · |G|`;
* `not_reloc_le_n_mul_goalCard`: **the conjecture, as a universally quantified statement, is
  false.**

Exact profile of the same action set over *all* consistent goals (independent 0-1 BFS and
zeta transform; `verify.py`, `allgoals.py` in the reporting member's directory) — maximum over
goals of the exact minimum relocation count:

    |G| :            1   2   3   4   5   6   7   8
    minReloc    :    4   7  20  32  43  51  51  51
    n·|G|       :    8  16  24  32  40  48  56  64
    ratio       : 0.50 0.44 0.83 1.00 1.08 1.06 0.91 0.80

so the |G|-proportional form fails at `|G| = 5` (43 > 40) and `|G| = 6` (51 > 48) and holds at
`|G| = 4, 7, 8`.  The `n |G|` normalisation is an artefact of measuring only the two extreme goal
sizes; the quantity that stays bounded across the profile is `reloc / n²` (here ≤ 51/64 = 0.797).

No `sorry`; standard axioms only.
-/
import Strips11.Hole8
import Strips11.RelocCycle

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace HoleSix

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

open Hole8 in
/-- The six goal literals: `T8`'s goal with `x₁ = 1` deleted. -/
def goal6 : Finset (Lit (Fin 8)) :=
  {⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, false⟩, ⟨7, true⟩}

/-- `T8`'s actions and initial state, with the six-literal goal. -/
def T6 : Task (Fin 8) :=
  { init := fun _ => false, goal := goal6, acts := Hole8.actL.toFinset }

open Hole8 in
/-- The certified relocation potential: the exact number of relocations from state `i` to a
`T6`-goal state (`1000` on states from which no `T6`-goal state is reachable). -/
def rho6 (i : Fin 256) : ℕ :=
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

theorem rho6_init : rho6 (Hole8.enc T6.init) = 51 := by decide

/-- The potential vanishes on the four goal states. -/
theorem rho6_goal : ∀ s : State (Fin 8), (∀ l ∈ T6.goal, s.Sat l) → rho6 (Hole8.enc s) = 0 := by
  decide

/-- The potential drops by at most one per relocation, and never along a self-flip. -/
theorem rho6_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ Hole8.actL → s.Sat a.pre →
    rho6 (Hole8.enc s) ≤ (if isRelocB a then 1 else 0) + rho6 (Hole8.enc (step s a)) := by
  decide

/-- **Every plan solving `T6` has at least 51 relocations.** -/
theorem T6_reloc_lower : ∀ π : List (Action (Fin 8)), T6.Solves π → 51 ≤ relocCount π := by
  intro π hπ
  have hstep : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ T6.acts → s.Sat a.pre →
      rho6 (Hole8.enc s) ≤ (if isRelocB a then 1 else 0) + rho6 (Hole8.enc (step s a)) := by
    intro s a ha hs
    exact rho6_step s a (by simpa [T6] using ha) hs
  have := RelocPot.reloc_lower_bound (T := T6) (ρ := fun s => rho6 (Hole8.enc s))
    rho6_goal hstep hπ
  simpa [rho6_init] using this

/-- `T8`'s 51-step plan also solves the six-literal goal, so `T6` is solvable. -/
theorem plan51_solves6 : T6.Solves Hole8.plan51 := by decide

theorem T6_solvable : T6.Solvable := ⟨Hole8.plan51, plan51_solves6⟩

theorem T6_goal_card : T6.goal.card = 6 := by decide

/-- **The violation:** 51 relocations are needed, but `n · |G| = 8 · 6 = 48`. -/
theorem T6_violates : 8 * T6.goal.card < 51 := by
  rw [T6_goal_card]
  norm_num

/-- **The surviving conjecture `reloc ≤ n·|G|` is false.**  There is no function of the goal
cardinality alone, linear with slope `n`, that bounds the number of relocations of a solving
plan: on 8 variables, with 6 goal literals, 51 relocations are necessary, while `8 · 6 = 48`. -/
theorem not_reloc_le_n_mul_goalCard :
    ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card := by
  intro h
  obtain ⟨π, hπ, hle⟩ := h 8 T6 T6_solvable
  have hlow : 51 ≤ relocCount π := T6_reloc_lower π hπ
  rw [T6_goal_card] at hle
  omega


/-- **The goal profile is flat:** deleting the goal literal `x₁ = 1` from `T8` costs *nothing* —
the minimum plan length stays 51.  This is the mechanism behind the failure of the
`|G|`-proportional forms: the difficulty is set by the action set and the target *state*, not
by how many of its literals are demanded. -/
theorem T6_minLen : minLen T6 = 51 := by
  have hle : minLen T6 ≤ 51 := by
    have h := minLen_le (T := T6) plan51_solves6
    rw [Hole8.plan51_len] at h
    exact h
  have hge : 51 ≤ minLen T6 := by
    obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T6) T6_solvable
    have h1 : 51 ≤ relocCount π := T6_reloc_lower π hsol
    have h2 : relocCount π ≤ π.length := relocCount_le_length π
    omega
  exact le_antisymm hle hge

theorem flat_profile : minLen T6 = minLen Hole8.T8 := by
  rw [T6_minLen, Hole8.T8_minLen]

/-- **The `|G|`-proportional form fails for plan length as well:** `T6` needs 51 steps, while
`n · |G| = 8 · 6 = 48`. -/
theorem no_len_le_n_mul_goalCard :
    ¬ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ n * T.goal.card := by
  intro h
  obtain ⟨π, hπ, hle⟩ := h 8 T6 T6_solvable
  have h1 : 51 ≤ relocCount π := T6_reloc_lower π hπ
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  rw [T6_goal_card] at hle
  omega


/-! ### The extremal instance lies outside the copy-rank class -/

open RelocCycle in
/-- `T6`'s relocation digraph contains the directed cycle
`x₂=1 → x₀=0 → x₄=0 → x₂=1` (three of `T8`'s actions, all relocations). -/
theorem T6_hasRelCycle : RelocCycle.HasRelCycle T6 := by
  refine ⟨⟨2, true⟩, ⟨0, false⟩, ⟨⟨⟨2, true⟩, ⟨0, false⟩⟩, ?_, rfl, rfl, by decide⟩, ?_⟩
  · simp [T6, Hole8.actL]
  refine Relation.ReflTransGen.head (b := (⟨4, false⟩ : Lit (Fin 8)))
    ⟨⟨⟨0, false⟩, ⟨4, false⟩⟩, ?_, rfl, rfl, by decide⟩ ?_
  · simp [T6, Hole8.actL]
  · exact Relation.ReflTransGen.single
      ⟨⟨⟨4, false⟩, ⟨2, true⟩⟩, by simp [T6, Hole8.actL], rfl, rfl, by decide⟩

/-- **The class boundary is sharp at the extremum.**  `T6` admits *no* rank that decreases
along every relocation, so it is outside the copy-rank class of `FlipRank.lean`, and no
rank/potential certificate of that shape can bound it — although it is the certified record
instance for the relocation constant.  Hence any proof of the bound has to handle a genuine
relocation cycle; extending the rank method past its class cannot work. -/
theorem T6_not_rankable :
    ¬ ∃ rk : Lit (Fin 8) → ℕ,
        ∀ a ∈ T6.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre := by
  rintro ⟨rk, hrk⟩
  exact RelocCycle.hasRelCycle_of_rank (T := T6) hrk T6_hasRelCycle

/-- The `n²` normalisation is **not** refuted here: this instance lies inside `reloc ≤ n²`
(`51 ≤ 64 = 8²`), so the refutation concerns the `|G|`-proportional form only. -/
theorem T6_reloc_le_sq : ∃ π : List (Action (Fin 8)), T6.Solves π ∧ relocCount π ≤ 8 * 8 := by
  refine ⟨Hole8.plan51, plan51_solves6, ?_⟩
  have h : relocCount Hole8.plan51 = 51 := by decide
  omega

end HoleSix
end Strips11
