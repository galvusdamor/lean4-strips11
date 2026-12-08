/-
  `QuadWrites 2` IS FALSE -- THE CONSTANT IS AT LEAST 3 (swarm smw41nhmq, member m5).

  `Rounds.QuadWrites C` says every solvable n-variable task has a solving plan writing EACH variable at
  most `C n` times; any single `C` gives `PolyPlans` (`Rounds.lengthBound_of_quadWrites`,
  `Rounds.polyPlans_of_quadWrites`), so the constant was the whole content and `STATUS.md` listed
  `QuadWrites 2` as a live target.

      not_quadWrites_two            :  ¬ Rounds.QuadWrites 2
      not_quadWrites_of_le          :  C <= 2 -> ¬ Rounds.QuadWrites C
      quadWrites_const_ge_three     :  Rounds.QuadWrites C -> 3 <= C
      totalGoal_refutes_quadWrites_two :  the refutation survives in the total-goal regime (WLOG)

  The witness number is the useful part: some variable of the engine family is written 15 times at
  n = 7 against 2n = 14, and the per-variable maximum measures about 4n - 13.  That is consistent with
  m2's `hub_forced` (the 5-variable core is written >= 55 = 6.1n times at n = 9, i.e. 11 per core
  variable) and it is a further reminder that the sharpened conjecture `minLen <= n^2/2 + C n` is about
  the TOTAL, not about every variable.

  This prunes the target list; it does not touch the missing lemma (and the route now needs C >= 3,
  plausibly C >= 4).
-/
import Strips11.Rounds
import Strips11.Record52
import Strips11.EngCert9

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace M5Quad

open Strips11.Record52

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- Minimum number of writes of variable `4` needed to solve `T` from the state with code `i`
(`1000` when no solving plan exists, i.e. on exactly the `56` dead states). -/
def rhoW (i : Fin 256) : ℕ :=
  match (i : ℕ) with
  | 0 => 19
  | 1 => 1000
  | 2 => 17
  | 3 => 1
  | 4 => 1000
  | 5 => 1000
  | 6 => 17
  | 7 => 1
  | 8 => 15
  | 9 => 15
  | 10 => 15
  | 11 => 13
  | 12 => 1000
  | 13 => 1000
  | 14 => 17
  | 15 => 13
  | 16 => 18
  | 17 => 1000
  | 18 => 18
  | 19 => 1000
  | 20 => 0
  | 21 => 0
  | 22 => 16
  | 23 => 0
  | 24 => 14
  | 25 => 14
  | 26 => 16
  | 27 => 14
  | 28 => 0
  | 29 => 0
  | 30 => 16
  | 31 => 12
  | 32 => 11
  | 33 => 1000
  | 34 => 9
  | 35 => 1
  | 36 => 1000
  | 37 => 1000
  | 38 => 9
  | 39 => 1
  | 40 => 11
  | 41 => 15
  | 42 => 11
  | 43 => 13
  | 44 => 1000
  | 45 => 1000
  | 46 => 13
  | 47 => 13
  | 48 => 10
  | 49 => 1000
  | 50 => 10
  | 51 => 1000
  | 52 => 0
  | 53 => 0
  | 54 => 8
  | 55 => 0
  | 56 => 10
  | 57 => 14
  | 58 => 12
  | 59 => 14
  | 60 => 0
  | 61 => 0
  | 62 => 12
  | 63 => 12
  | 64 => 11
  | 65 => 1000
  | 66 => 9
  | 67 => 1
  | 68 => 1000
  | 69 => 1000
  | 70 => 9
  | 71 => 1
  | 72 => 7
  | 73 => 7
  | 74 => 7
  | 75 => 5
  | 76 => 1000
  | 77 => 1000
  | 78 => 9
  | 79 => 5
  | 80 => 10
  | 81 => 1000
  | 82 => 10
  | 83 => 1000
  | 84 => 0
  | 85 => 0
  | 86 => 8
  | 87 => 0
  | 88 => 6
  | 89 => 6
  | 90 => 8
  | 91 => 6
  | 92 => 0
  | 93 => 0
  | 94 => 8
  | 95 => 4
  | 96 => 11
  | 97 => 1000
  | 98 => 9
  | 99 => 1
  | 100 => 1000
  | 101 => 1000
  | 102 => 9
  | 103 => 1
  | 104 => 7
  | 105 => 7
  | 106 => 7
  | 107 => 5
  | 108 => 1000
  | 109 => 1000
  | 110 => 9
  | 111 => 5
  | 112 => 10
  | 113 => 1000
  | 114 => 10
  | 115 => 1000
  | 116 => 0
  | 117 => 0
  | 118 => 8
  | 119 => 0
  | 120 => 6
  | 121 => 6
  | 122 => 8
  | 123 => 6
  | 124 => 0
  | 125 => 0
  | 126 => 8
  | 127 => 4
  | 128 => 3
  | 129 => 1000
  | 130 => 1
  | 131 => 1
  | 132 => 1000
  | 133 => 1000
  | 134 => 1
  | 135 => 1
  | 136 => 3
  | 137 => 7
  | 138 => 3
  | 139 => 5
  | 140 => 1000
  | 141 => 1000
  | 142 => 5
  | 143 => 5
  | 144 => 2
  | 145 => 1000
  | 146 => 2
  | 147 => 1000
  | 148 => 0
  | 149 => 0
  | 150 => 0
  | 151 => 0
  | 152 => 2
  | 153 => 6
  | 154 => 4
  | 155 => 6
  | 156 => 0
  | 157 => 0
  | 158 => 4
  | 159 => 4
  | 160 => 11
  | 161 => 1000
  | 162 => 9
  | 163 => 1
  | 164 => 1000
  | 165 => 1000
  | 166 => 9
  | 167 => 1
  | 168 => 11
  | 169 => 15
  | 170 => 11
  | 171 => 13
  | 172 => 1000
  | 173 => 1000
  | 174 => 13
  | 175 => 13
  | 176 => 10
  | 177 => 1000
  | 178 => 10
  | 179 => 1000
  | 180 => 0
  | 181 => 0
  | 182 => 8
  | 183 => 0
  | 184 => 10
  | 185 => 14
  | 186 => 12
  | 187 => 14
  | 188 => 0
  | 189 => 0
  | 190 => 12
  | 191 => 12
  | 192 => 11
  | 193 => 1000
  | 194 => 9
  | 195 => 1
  | 196 => 1000
  | 197 => 1000
  | 198 => 9
  | 199 => 1
  | 200 => 7
  | 201 => 7
  | 202 => 7
  | 203 => 5
  | 204 => 1000
  | 205 => 1000
  | 206 => 9
  | 207 => 5
  | 208 => 10
  | 209 => 1000
  | 210 => 10
  | 211 => 1000
  | 212 => 0
  | 213 => 0
  | 214 => 8
  | 215 => 0
  | 216 => 6
  | 217 => 6
  | 218 => 8
  | 219 => 6
  | 220 => 0
  | 221 => 0
  | 222 => 8
  | 223 => 4
  | 224 => 11
  | 225 => 1000
  | 226 => 9
  | 227 => 1
  | 228 => 1000
  | 229 => 1000
  | 230 => 9
  | 231 => 1
  | 232 => 11
  | 233 => 15
  | 234 => 11
  | 235 => 13
  | 236 => 1000
  | 237 => 1000
  | 238 => 13
  | 239 => 13
  | 240 => 10
  | 241 => 1000
  | 242 => 10
  | 243 => 1000
  | 244 => 0
  | 245 => 0
  | 246 => 8
  | 247 => 0
  | 248 => 10
  | 249 => 14
  | 250 => 12
  | 251 => 14
  | 252 => 0
  | 253 => 0
  | 254 => 12
  | 255 => 12
  | _ => 1000

/-- The initial state needs `19` writes of variable `4`. -/
theorem rhoW_init : rhoW (enc T.init) = 19 := by decide

/-- A goal state needs no further write. -/
theorem rhoW_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rhoW (enc s) = 0 := by
  decide

/-- The Bellman step: one step can change the charge by at most one. -/
theorem rhoW_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rhoW (enc s) ≤ (if a.eff.var = 4 then 1 else 0) + rhoW (enc (step s a)) := by
  decide

/-- A step adds the same amount to the charge as to the write count. -/
theorem writesOf_cons (a : Action (Fin 8)) (t : List (Action (Fin 8))) :
    Rounds.writesOf 4 (a :: t) = (if a.eff.var = 4 then 1 else 0) + Rounds.writesOf 4 t := by
  by_cases h : a.eff.var = 4
  · simp [Rounds.writesOf, h]; omega
  · simp [Rounds.writesOf, h]

/-- **The potential induction**: `rhoW` is a lower bound on the number of writes of variable `4`
in any solving plan. -/
theorem writes_lower_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rhoW (enc s) ≤ Rounds.writesOf 4 π
  | s, [], hv, hg => by
      have h0 : rhoW (enc s) = 0 := rhoW_goal s hg
      simp [h0, Rounds.writesOf]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rhoW (enc s) ≤ (if a.eff.var = 4 then 1 else 0) + rhoW (enc (step s a)) :=
        rhoW_step s a (by simpa [T] using ha) hp
      have h2 : rhoW (enc (step s a)) ≤ Rounds.writesOf 4 t := writes_lower_aux (step s a) t ht hg
      rw [writesOf_cons]
      omega

/-- **Every solving plan of `Record52.T` writes variable `4` at least `19` times.** -/
theorem T_writes_four_ge {π : List (Action (Fin 8))} (hπ : T.Solves π) :
    19 ≤ Rounds.writesOf 4 π := by
  obtain ⟨hv, hg⟩ := hπ
  have h := writes_lower_aux T.init π hv hg
  rwa [rhoW_init] at h

/-- The bound is attained by the certified shortest plan. -/
theorem plan_writes_four : Rounds.writesOf 4 Record52.plan = 19 := by decide

/-- **`QuadWrites 2` is false**: `Record52.T` is a solvable `8`-variable task on which every
solving plan writes variable `4` at least `19 > 2 * 8` times. -/
theorem not_quadWrites_two : ¬ Rounds.QuadWrites 2 := by
  intro h
  obtain ⟨π, hπ, hw⟩ := h 8 T T_solvable
  have h19 := T_writes_four_ge hπ
  have h16 : Rounds.writesOf 4 π ≤ 2 * 8 := hw 4
  omega

/-- Every solving plan writes *some* variable at least `19` times. -/
theorem T_forced_nineteen {π : List (Action (Fin 8))} (hπ : T.Solves π) :
    ∃ v : Fin 8, 19 ≤ Rounds.writesOf v π :=
  ⟨4, T_writes_four_ge hπ⟩

/-- The certified shortest plan writes every variable at most `19` times. -/
theorem plan_writes_le_nineteen : ∀ v : Fin 8, Rounds.writesOf v Record52.plan ≤ 19 := by decide

/-- **The exact min-max write count of `Record52.T` is `19`**: some variable must be written
`19` times in every solving plan, and the certified shortest plan writes no variable more
than `19` times.  (`19 = W` in the notation of `Strips11/Rounds.lean`, where the law `W = 4n-13`
is recorded for the champions; here `n = 8` gives `4 * 8 - 13 = 19`.) -/
theorem T_minmax_writes :
    (∀ π : List (Action (Fin 8)), T.Solves π → ∃ v : Fin 8, 19 ≤ Rounds.writesOf v π) ∧
      (∃ π : List (Action (Fin 8)), T.Solves π ∧ ∀ v : Fin 8, Rounds.writesOf v π ≤ 19) :=
  ⟨fun _ h => T_forced_nineteen h, Record52.plan, Record52.plan_solves, plan_writes_le_nineteen⟩

/-- `QuadWrites C` is monotone in `C`, so the refutation covers every `C ≤ 2`. -/
theorem not_quadWrites_of_le (C : ℕ) (h : C ≤ 2) : ¬ Rounds.QuadWrites C := by
  intro hq
  refine not_quadWrites_two (fun n T hT => ?_)
  obtain ⟨π, hπ, hw⟩ := hq n T hT
  exact ⟨π, hπ, fun v => le_trans (hw v) (Nat.mul_le_mul_right n h)⟩

/-- **The constant in `QuadWrites C` is at least `3`.**  (The analogue of
`Strips11.Path6.holeBound_const_ge_two`.)  `Record52.T` is solvable on `8` variables and every
solving plan writes variable `4` at least `19 > 2 * 8` times, so no `C <= 2` can work. -/
theorem quadWrites_const_ge_three (C : ℕ) (h : Rounds.QuadWrites C) : 3 ≤ C := by
  obtain ⟨π, hπ, hw⟩ := h 8 T T_solvable
  have h19 : 19 ≤ Rounds.writesOf 4 π := T_writes_four_ge hπ
  have h16 : Rounds.writesOf 4 π ≤ C * 8 := hw 4
  omega

#print axioms quadWrites_const_ge_three
#print axioms T_forced_nineteen
#print axioms plan_writes_le_nineteen
#print axioms T_minmax_writes
#print axioms not_quadWrites_of_le
#print axioms rhoW_init
#print axioms rhoW_goal
#print axioms rhoW_step
#print axioms writes_lower_aux
#print axioms T_writes_four_ge
#print axioms plan_writes_four
#print axioms not_quadWrites_two

/-! ## The same refutation with a **total** goal (no hole) -/

/-- `Record52.T` with the hole filled by the goal literal `x1 = true`.  A solving plan exists
(`planTot`), so the task is solvable with one goal literal per variable. -/
def Ttot : Task (Fin 8) :=
  { init := T.init, goal := T.goal ∪ {⟨1, true⟩}, acts := T.acts }

/-- A solving plan of `Ttot`: `52` steps, writing variable `4` exactly `19` times. -/
def planTot : List (Action (Fin 8)) := [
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

theorem planTot_solves : Ttot.Solves planTot := by decide

theorem Ttot_goal_card : Ttot.goal.card = 8 := by decide

theorem Ttot_solvable : Ttot.Solvable := ⟨planTot, planTot_solves⟩

/-- The potential induction for `Ttot` (same table, same charge; only the goal is larger). -/
theorem writes_lower_tot_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), Ttot.Valid s π →
      (∀ l ∈ Ttot.goal, (run s π).Sat l) → rhoW (enc s) ≤ Rounds.writesOf 4 π
  | s, [], hv, hg => by
      have h0 : rhoW (enc s) = 0 :=
        rhoW_goal s (fun l hl => hg l (Finset.mem_union_left _ hl))
      simp [h0, Rounds.writesOf]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rhoW (enc s) ≤ (if a.eff.var = 4 then 1 else 0) + rhoW (enc (step s a)) :=
        rhoW_step s a (by simpa [Ttot, T] using ha) hp
      have h2 : rhoW (enc (step s a)) ≤ Rounds.writesOf 4 t :=
        writes_lower_tot_aux (step s a) t ht hg
      rw [writesOf_cons]
      omega

theorem rhoW_tot_init : rhoW (enc Ttot.init) = 19 := rhoW_init

/-- Every solving plan of the total-goal task still writes variable `4` at least `19` times
(adding a goal literal only removes solving plans). -/
theorem Ttot_writes_four_ge {π : List (Action (Fin 8))} (hπ : Ttot.Solves π) :
    19 ≤ Rounds.writesOf 4 π := by
  have h := writes_lower_tot_aux Ttot.init π hπ.1 hπ.2
  rwa [rhoW_tot_init] at h

/-- **The refutation survives the total-goal restriction**: there is a solvable task with one
goal literal per variable, on which every solving plan writes some variable more than `2 n`
times.  So the failure of `QuadWrites 2` is not an artefact of the hole regime. -/
theorem totalGoal_refutes_quadWrites_two :
    ∃ (n : ℕ) (T : Task (Fin n)), T.Solvable ∧ T.goal.card = n ∧
      ∀ π : List (Action (Fin n)), T.Solves π → ∃ v : Fin n, 2 * n < Rounds.writesOf v π := by
  refine ⟨8, Ttot, Ttot_solvable, Ttot_goal_card, fun π hπ => ⟨4, ?_⟩⟩
  have h := Ttot_writes_four_ge hπ
  omega

#print axioms writes_lower_tot_aux
#print axioms Ttot_writes_four_ge
#print axioms planTot_solves
#print axioms Ttot_goal_card
#print axioms Ttot_writes_four_ge
#print axioms totalGoal_refutes_quadWrites_two

end M5Quad
end Strips11
