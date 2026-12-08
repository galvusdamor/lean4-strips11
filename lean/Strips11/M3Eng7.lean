/-
  **`P2n` FAILS AT `n = 7`** — the engine task at `L = 2`, machine-checked (swarm smw9u7ohw, m3, d6).

  `T` below is `M10Engine.engTask 2` re-indexed on `Fin 7` (hub = `0..4`, track = `5,6`; the same
  16 actions, `init = 0^7`, total goal `1011111`).  The identification with the engine's action set and goal is machine-checked in §6.

      T_minLen           :  minLen T = 38        (an explicit 38-step plan and a `rho` potential
                                                  table over all 2^7 = 128 states, both `decide`)
      T_writes_four_ge   :  15 <= wcnt pi 4  for EVERY solving plan pi   (`rhoW` table)
      plan_writes_15     :  the certified shortest plan writes variable 4 exactly 15 times

  and `15 > 14 = 2 * 7`.  So the round's conjecture `P2n` ("every variable is written at most `2n`
  times in every shortest plan") fails at `n = 7`, and it fails in the STRONGEST form: at this task
  not only shortest plans but every solving plan writes variable `4` at least 15 times.  The
  companion file `M3P2nFalse.lean` records the `n = 8` refutation from `Record52` (19 > 16), which
  was already in the tree; this file gives the smaller `n`, and the first machine-checked OPTIMALITY
  statement for the engine family (`Engine7.lean` had only the attainment of 38: "an upper bound is
  not a lower bound").

  The whole profile of the certified plan is `(3, 7, 7, 3, 15, 2, 1)`, which is exactly the profile
  of `M10Engine.plan` at `L = 2` (`#eval`), and `38 = engine_len_even 1`; the two tables are exact
  distances computed by an independent BFS (`gen_all.py`), which also reproduces the record's engine
  lengths `16, 38, 41, 65, 70, 96, 103, 131, 140` at `n = 6..14`.

  Both tables use the sentinel `1000` on the 28 states that cannot reach the goal.

  Axioms: `propext, Classical.choice, Quot.sound`; no `sorry`.
-/
import Strips11.M2Delta
import Strips11.Bellman
import Strips11.EngineFamily

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace M3Eng7

open Witness

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-! ### §1  The task, the goal, the plan -/

def goalL : List (Lit (Fin 7)) :=
  [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩]

def initS : State (Fin 7) := fun _ => false

def actL : List (Action (Fin 7)) := [
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ]

def T : Task (Fin 7) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

def plan : List (Action (Fin 7)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ]

theorem plan_solves : T.Solves plan := by decide

theorem plan_len : plan.length = 38 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

/-! ### §2  The `rho` table: exact distance to the goal set over the 128 states -/

def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

def rho : Fin 128 → ℕ := fun i =>
  match (i : ℕ) with
  | 0 => 38
  | 1 => 1000
  | 2 => 35
  | 3 => 6
  | 4 => 1000
  | 5 => 1000
  | 6 => 34
  | 7 => 5
  | 8 => 29
  | 9 => 28
  | 10 => 30
  | 11 => 25
  | 12 => 1000
  | 13 => 1000
  | 14 => 33
  | 15 => 24
  | 16 => 37
  | 17 => 1000
  | 18 => 36
  | 19 => 1000
  | 20 => 6
  | 21 => 5
  | 22 => 33
  | 23 => 4
  | 24 => 28
  | 25 => 27
  | 26 => 31
  | 27 => 26
  | 28 => 7
  | 29 => 6
  | 30 => 32
  | 31 => 23
  | 32 => 17
  | 33 => 1000
  | 34 => 14
  | 35 => 5
  | 36 => 1000
  | 37 => 1000
  | 38 => 13
  | 39 => 4
  | 40 => 18
  | 41 => 27
  | 42 => 19
  | 43 => 24
  | 44 => 1000
  | 45 => 1000
  | 46 => 22
  | 47 => 23
  | 48 => 16
  | 49 => 1000
  | 50 => 15
  | 51 => 1000
  | 52 => 5
  | 53 => 4
  | 54 => 12
  | 55 => 3
  | 56 => 17
  | 57 => 26
  | 58 => 20
  | 59 => 25
  | 60 => 6
  | 61 => 5
  | 62 => 21
  | 63 => 22
  | 64 => 15
  | 65 => 1000
  | 66 => 12
  | 67 => 3
  | 68 => 1000
  | 69 => 1000
  | 70 => 11
  | 71 => 2
  | 72 => 6
  | 73 => 5
  | 74 => 7
  | 75 => 2
  | 76 => 1000
  | 77 => 1000
  | 78 => 10
  | 79 => 1
  | 80 => 14
  | 81 => 1000
  | 82 => 13
  | 83 => 1000
  | 84 => 3
  | 85 => 2
  | 86 => 10
  | 87 => 1
  | 88 => 5
  | 89 => 4
  | 90 => 8
  | 91 => 3
  | 92 => 2
  | 93 => 1
  | 94 => 9
  | 95 => 0
  | 96 => 16
  | 97 => 1000
  | 98 => 13
  | 99 => 4
  | 100 => 1000
  | 101 => 1000
  | 102 => 12
  | 103 => 3
  | 104 => 17
  | 105 => 26
  | 106 => 18
  | 107 => 23
  | 108 => 1000
  | 109 => 1000
  | 110 => 21
  | 111 => 22
  | 112 => 15
  | 113 => 1000
  | 114 => 14
  | 115 => 1000
  | 116 => 4
  | 117 => 3
  | 118 => 11
  | 119 => 2
  | 120 => 16
  | 121 => 25
  | 122 => 19
  | 123 => 24
  | 124 => 5
  | 125 => 4
  | 126 => 20
  | 127 => 21
  | _ => 1000

theorem rho_init : rho (enc T.init) = 38 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ T.acts → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- **The potential induction**: `rho` bounds the length of every solving plan from below. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))),
      T.Valid s π → (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem T_minLen_ge : 38 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen_le : minLen T ≤ 38 := by
  have h := minLen_le (T := T) plan_solves
  rw [plan_len] at h
  exact h

/-- **The exact optimum: the engine at `n = 7` needs exactly `38` steps.** -/
theorem T_minLen : minLen T = 38 := le_antisymm T_minLen_le T_minLen_ge

/-! ### §3  The profile of the certified shortest plan -/

theorem plan_writes_15 : M2Delta.wcnt plan (4 : Fin 7) = 15 := by decide

theorem plan_writes_all : ∀ v : Fin 7, M2Delta.wcnt plan v ≤ 15 := by decide

/-- **`P2n` fails at `n = 7`, in the `every shortest plan` form the brief states.** -/
theorem P2n_fails_at_seven :
    ∃ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
      T.Solves π ∧ π.length = minLen T ∧ 2 * n < M2Delta.wcnt π v := by
  refine ⟨7, T, plan, 4, plan_solves, ?_, ?_⟩
  · rw [plan_len, T_minLen]
  · rw [plan_writes_15]; norm_num

/-! ### §4  The stronger form: EVERY solving plan writes variable 4 at least 15 times -/

def rhoW : Fin 128 → ℕ := fun i =>
  match (i : ℕ) with
  | 0 => 15
  | 1 => 1000
  | 2 => 13
  | 3 => 1
  | 4 => 1000
  | 5 => 1000
  | 6 => 13
  | 7 => 1
  | 8 => 11
  | 9 => 11
  | 10 => 11
  | 11 => 9
  | 12 => 1000
  | 13 => 1000
  | 14 => 13
  | 15 => 9
  | 16 => 14
  | 17 => 1000
  | 18 => 14
  | 19 => 1000
  | 20 => 0
  | 21 => 0
  | 22 => 12
  | 23 => 0
  | 24 => 10
  | 25 => 10
  | 26 => 12
  | 27 => 10
  | 28 => 0
  | 29 => 0
  | 30 => 12
  | 31 => 8
  | 32 => 7
  | 33 => 1000
  | 34 => 5
  | 35 => 1
  | 36 => 1000
  | 37 => 1000
  | 38 => 5
  | 39 => 1
  | 40 => 7
  | 41 => 11
  | 42 => 7
  | 43 => 9
  | 44 => 1000
  | 45 => 1000
  | 46 => 9
  | 47 => 9
  | 48 => 6
  | 49 => 1000
  | 50 => 6
  | 51 => 1000
  | 52 => 0
  | 53 => 0
  | 54 => 4
  | 55 => 0
  | 56 => 6
  | 57 => 10
  | 58 => 8
  | 59 => 10
  | 60 => 0
  | 61 => 0
  | 62 => 8
  | 63 => 8
  | 64 => 7
  | 65 => 1000
  | 66 => 5
  | 67 => 1
  | 68 => 1000
  | 69 => 1000
  | 70 => 5
  | 71 => 1
  | 72 => 3
  | 73 => 3
  | 74 => 3
  | 75 => 1
  | 76 => 1000
  | 77 => 1000
  | 78 => 5
  | 79 => 1
  | 80 => 6
  | 81 => 1000
  | 82 => 6
  | 83 => 1000
  | 84 => 0
  | 85 => 0
  | 86 => 4
  | 87 => 0
  | 88 => 2
  | 89 => 2
  | 90 => 4
  | 91 => 2
  | 92 => 0
  | 93 => 0
  | 94 => 4
  | 95 => 0
  | 96 => 7
  | 97 => 1000
  | 98 => 5
  | 99 => 1
  | 100 => 1000
  | 101 => 1000
  | 102 => 5
  | 103 => 1
  | 104 => 7
  | 105 => 11
  | 106 => 7
  | 107 => 9
  | 108 => 1000
  | 109 => 1000
  | 110 => 9
  | 111 => 9
  | 112 => 6
  | 113 => 1000
  | 114 => 6
  | 115 => 1000
  | 116 => 0
  | 117 => 0
  | 118 => 4
  | 119 => 0
  | 120 => 6
  | 121 => 10
  | 122 => 8
  | 123 => 10
  | 124 => 0
  | 125 => 0
  | 126 => 8
  | 127 => 8
  | _ => 1000

theorem rhoW_init : rhoW (enc T.init) = 15 := by decide

theorem rhoW_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rhoW (enc s) = 0 := by decide

theorem rhoW_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ T.acts → s.Sat a.pre →
    rhoW (enc s) ≤ (if a.eff.var = (4 : Fin 7) then 1 else 0) + rhoW (enc (step s a)) := by
  decide

/-- **The write-count potential induction**: `rhoW` bounds the writes of variable `4` in every
solving plan from below. -/
theorem writes_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))),
      T.Valid s π → (∀ l ∈ T.goal, (run s π).Sat l) →
        rhoW (enc s) ≤ M2Delta.wcnt π (4 : Fin 7)
  | s, [], hv, hg => by
      have h0 : rhoW (enc s) = 0 := rhoW_goal s hg
      simp [h0, M2Delta.wcnt]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rhoW (enc s) ≤ (if a.eff.var = (4 : Fin 7) then 1 else 0)
          + rhoW (enc (step s a)) := rhoW_step s a ha hp
      have h2 : rhoW (enc (step s a)) ≤ M2Delta.wcnt t (4 : Fin 7) :=
        writes_lower_aux (step s a) t ht hg
      rw [M2Delta.wcnt_cons' a t (4 : Fin 7)]
      omega

/-- **Every solving plan of `T` writes variable `4` at least `15` times.** -/
theorem T_writes_four_ge {π : List (Action (Fin 7))} (hπ : T.Solves π) :
    15 ≤ M2Delta.wcnt π (4 : Fin 7) := by
  obtain ⟨hv, hg⟩ := hπ
  have h := writes_lower_aux T.init π hv hg
  rwa [rhoW_init] at h

/-- **The refutation in the `forall`-plan (strongest) form**, at `n = 7`. -/
theorem P2n_fails_every_plan_at_seven :
    ∃ (n : ℕ) (T : Task (Fin n)) (v : Fin n),
      T.Solvable ∧ ∀ π : List (Action (Fin n)), T.Solves π → 2 * n < M2Delta.wcnt π v := by
  refine ⟨7, T, 4, T_solvable, ?_⟩
  intro π hπ
  have h := T_writes_four_ge hπ
  omega

/-- **No solving plan keeps every variable below `2n`** at this `n = 7` task: the weaker
`Rounds.QuadWrites` shape fails here too (its `C = 2` case, at `n = 7` rather than `n = 8`). -/
theorem no_plan_below_two_n {π : List (Action (Fin 7))} (hπ : T.Solves π) :
    ¬ (∀ v : Fin 7, M2Delta.wcnt π v ≤ 2 * 7) := by
  intro h
  have h4 := h 4
  have h15 := T_writes_four_ge hπ
  omega

/-! ### §6  The identification: `T` IS `M10Engine.engTask 2` up to re-indexing -/

def rel : M10Engine.V 2 → Fin 7
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr j => ⟨5 + j.val, by omega⟩

def relL (l : Lit (M10Engine.V 2)) : Lit (Fin 7) := ⟨rel l.var, l.val⟩

def relA (a : Action (M10Engine.V 2)) : Action (Fin 7) :=
  ⟨⟨rel a.pre.var, a.pre.val⟩, ⟨rel a.eff.var, a.eff.val⟩⟩

/-- The action set of the engine at `L = 2` is exactly `T`'s, under `v (inl i) = i`,
`v (inr j) = 5 + j`. -/
theorem acts_engine :
    (M10Engine.engTask 2 (by norm_num)).acts.image relA = T.acts := by decide

/-- The goals agree too. -/
theorem goal_engine :
    (((M10Engine.engTask 2 (by norm_num)).goal).image relL) = T.goal := by decide

/-- The initial state of `T` is the all-false one. -/
theorem init_T : T.init = (fun _ : Fin 7 => false) := rfl

/-- The initial state of the engine at `L = 2` is the all-false one. -/
theorem init_eng : (M10Engine.engTask 2 (by norm_num)).init = (fun _ => false) := rfl

#check @acts_engine
#check @goal_engine
#print axioms acts_engine
#print axioms goal_engine
#print axioms init_T
#print axioms init_eng

/-! ### §5  Audit -/

#check @T_minLen
#check @plan_writes_15
#check @P2n_fails_at_seven
#check @T_writes_four_ge
#check @P2n_fails_every_plan_at_seven
#check @no_plan_below_two_n
#print axioms plan_solves
#print axioms plan_len
#print axioms encv_lt
#print axioms rho_init
#print axioms rho_goal
#print axioms rho_step
#print axioms length_lower_aux
#print axioms T_minLen_ge
#print axioms T_minLen_le
#print axioms T_minLen
#print axioms plan_writes_15
#print axioms plan_writes_all
#print axioms P2n_fails_at_seven
#print axioms rhoW_init
#print axioms rhoW_goal
#print axioms rhoW_step
#print axioms writes_lower_aux
#print axioms T_writes_four_ge
#print axioms P2n_fails_every_plan_at_seven
#print axioms no_plan_below_two_n

end M3Eng7
end Strips11
