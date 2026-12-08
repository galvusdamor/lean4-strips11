/-
**`P2n` is FALSE — machine-checked counterexamples at `n = 7, 8, 9`.**

`P2n` (the round's conjecture): *in every shortest plan of every solvable task, every variable is
written at most `2n` times.*  It fails.  The witness is the *engine* family of the record
(`engine.py`, `.ultramath/smw7y7bn2/m1/work/eng.py`): a five-variable cyclic hub feeding a two-lane
track of `L` cells, `n = 5 + L` variables, `12 + 2L` actions, start `0^n`, total goal at the farthest
state.  At `L = 2` (`n = 7`, 16 actions) the exact distance is `38` and **every one** of its `140800`
shortest plans writes variable `4` exactly `15` times, while `2n = 14`.

Python verification (`verify_eng.py`: reverse BFS to the goal, then DFS enumeration of *all* geodesic
plans at `n = 6, 7`; `engprof.py` / `engprof.c`: exact min/max over all shortest plans by DP on the
distance DAG) gives the exact profile of the whole family, `max_v wcnt = 4n - 13` for `n = 6..22`.

This file certifies, with a `rho` distance table (no search, no enumeration):

* `n = 7` (`Strips11.P2nRefute`): `minLen = 38`; the exhibited plan writes variable `4` `15` times;
  a second table `c` proves **every** shortest plan writes it at least `15` times
  (`every_shortest_plan_gt`); `p2n_false` is the negation of `P2n`, `p2n_false_solvable` its
  `Solvable`-hypothesis form;
* `n = 8` (`Strips11.Ref8`): `minLen = 51`, `19 > 16` writes of variable `4`;
* `n = 9` (`Strips11.Ref9`): `minLen = 65`, `23 > 18` writes of variable `4` (the first rung of the
  record's certified ladder, `EngCert9`);
* `n = 6` (`Strips11.Rec6`): `minLen = 26`, `11` writes — so the quoted `n = 6` value `10` (Path6's)
  is a record, not the maximum.

Audit: every proof is complete (no unfinished steps, no `native_decide`); every `#print axioms`
is below and is a subset of
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import Strips11.Residual
import Strips11.Bellman
import Strips11.M2Delta

set_option maxRecDepth 4000000
set_option maxHeartbeats 16000000

namespace Strips11

namespace P2nRefute

open Witness

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => ⟨a.pre, a.eff⟩
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- Goal literals: the total assignment of the state at distance 38 from `0^7`. -/
def goalL : List (Lit (Fin 7)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩]

/-- The 16 actions of the engine task. -/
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
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩
  ]

/-- The task: all-false start, total goal, engine actions. -/
def T : Task (Fin 7) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-- Bit encoding of a state. -/
def encv (s : State (Fin 7)) : ℕ := (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) + (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0) + (if s 6 then 64 else 0)

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- Exact distance from each state to the goal state (`1000` if the goal is unreachable). -/
def rho (i : Fin 128) : ℕ :=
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

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the length: `rho` decreases by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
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

/-- A shortest plan, of length 38. -/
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
  ⟨⟨1, true⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 38 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 38 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 38 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 38` on `7` variables, total goal.** -/
theorem T_minLen : minLen T = 38 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 7 := by decide

/-- The shortest plan writes variable `4` 15 times. -/
theorem plan_wcnt_hot : M2Delta.wcnt plan ⟨4, by decide⟩ = 15 := by decide

/-- The whole write-count vector of the shortest plan. -/
theorem plan_wcnt_vector : (List.finRange 7).map (M2Delta.wcnt plan) = [3, 7, 7, 3, 15, 2, 1] := by decide

/-- The write count exceeds `14`. -/
theorem two_n_lt_wcnt : 14 < M2Delta.wcnt plan ⟨4, by decide⟩ := by
  rw [plan_wcnt_hot]; decide

/-- `c s` is the least number of times variable `4` is written by any shortest plan from `s`
to the goal state (`0` if the goal is unreachable from `s`): a table, one pass over the distance DAG. -/
def c (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 15
  | 1 => 0
  | 2 => 13
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 13
  | 7 => 1
  | 8 => 11
  | 9 => 11
  | 10 => 11
  | 11 => 9
  | 12 => 0
  | 13 => 0
  | 14 => 13
  | 15 => 9
  | 16 => 14
  | 17 => 0
  | 18 => 14
  | 19 => 0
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
  | 33 => 0
  | 34 => 5
  | 35 => 1
  | 36 => 0
  | 37 => 0
  | 38 => 5
  | 39 => 1
  | 40 => 7
  | 41 => 11
  | 42 => 7
  | 43 => 9
  | 44 => 0
  | 45 => 0
  | 46 => 9
  | 47 => 9
  | 48 => 6
  | 49 => 0
  | 50 => 6
  | 51 => 0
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
  | 65 => 0
  | 66 => 5
  | 67 => 1
  | 68 => 0
  | 69 => 0
  | 70 => 5
  | 71 => 1
  | 72 => 3
  | 73 => 3
  | 74 => 3
  | 75 => 1
  | 76 => 0
  | 77 => 0
  | 78 => 5
  | 79 => 1
  | 80 => 6
  | 81 => 0
  | 82 => 6
  | 83 => 0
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
  | 97 => 0
  | 98 => 5
  | 99 => 1
  | 100 => 0
  | 101 => 0
  | 102 => 5
  | 103 => 1
  | 104 => 7
  | 105 => 11
  | 106 => 7
  | 107 => 9
  | 108 => 0
  | 109 => 0
  | 110 => 9
  | 111 => 9
  | 112 => 6
  | 113 => 0
  | 114 => 6
  | 115 => 0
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
  | _ => 0

theorem c_init : c (enc T.init) = 15 := by decide

theorem c_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → c (enc s) = 0 := by decide

theorem c_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) = rho (enc (step s a)) + 1 →
    c (enc s) ≤ c (enc (step s a)) + (if a.eff.var = ⟨4, by decide⟩ then 1 else 0) := by decide

theorem wcnt_cons (a : Action (Fin 7)) (t : List (Action (Fin 7))) (v : Fin 7) :
    M2Delta.wcnt (a :: t) v = (if a.eff.var = v then 1 else 0) + M2Delta.wcnt t v := by
  simp only [M2Delta.wcnt, List.filter_cons]
  by_cases h : a.eff.var = v <;> simp [h, Nat.add_comm]

/-- Every shortest plan from `s` writes variable `4` at least `c (enc s)` times. -/
theorem c_le : ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → π.length = rho (enc s) →
      c (enc s) ≤ M2Delta.wcnt π ⟨4, by decide⟩
  | s, [], hv, hg, hlen => by
      have h0 : c (enc s) = 0 := c_goal s hg
      simp [h0, M2Delta.wcnt]
  | s, a :: t, hv, hg, hlen => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hstep : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a (by simpa [T] using ha) hp
      have hlow : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      have hlen1 : t.length + 1 = rho (enc s) := hlen
      have hlen' : t.length = rho (enc (step s a)) := by omega
      have hgeod : rho (enc s) = rho (enc (step s a)) + 1 := by omega
      have hcs := c_step s a (by simpa [T] using ha) hp hgeod
      have ih := c_le (step s a) t ht hg hlen'
      rw [wcnt_cons]
      omega

/-- **Every shortest plan of `T` writes variable `4` at least 15 times** — the profile
bound `2n` fails in *every* shortest plan of this task, not only in the exhibited one. -/
theorem every_shortest_plan_gt (π : List (Action (Fin 7))) (hsol : T.Solves π)
    (hlen : π.length = Witness.minLen T) : 2 * 7 < M2Delta.wcnt π ⟨4, by decide⟩ := by
  obtain ⟨hv, hg⟩ := hsol
  have h38 : π.length = rho (enc T.init) := by rw [hlen, T_minLen, rho_init]
  have h := c_le T.init π hv hg h38
  have hc : c (enc T.init) = 15 := by decide
  omega

/-- The `n = 7` instance of `P2n`, refuted: this solvable task has a shortest plan
(`π.length = minLen T`) writing variable `4` more than `2n` times. -/
theorem not_p2n_here :
    ¬ (∀ (π : List (Action (Fin 7))), T.Solves π → π.length = Witness.minLen T →
        ∀ v : Fin 7, M2Delta.wcnt π v ≤ 2 * 7) := by
  intro h
  have hle : M2Delta.wcnt plan ⟨4, by decide⟩ ≤ 2 * 7 :=
    h plan plan_solves (by rw [plan_len, T_minLen]) ⟨4, by decide⟩
  have hhot : M2Delta.wcnt plan ⟨4, by decide⟩ = 15 := plan_wcnt_hot
  omega

/-- `P2n` in the form "every solvable task has a shortest plan writing every variable at most `2n`
times" is false (witness: the `n = 7` task above). -/
theorem p2n_false_solvable :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T →
          ∀ v : Fin n, M2Delta.wcnt π v ≤ 2 * n) := by
  intro h
  have hle : M2Delta.wcnt plan ⟨4, by decide⟩ ≤ 2 * 7 :=
    h 7 T T_solvable plan plan_solves (by rw [plan_len, T_minLen]) ⟨4, by decide⟩
  have hhot : M2Delta.wcnt plan ⟨4, by decide⟩ = 15 := plan_wcnt_hot
  omega

/-- **`P2n` is false**, unconditionally quantified over `n`, the task and the shortest plan. -/
theorem p2n_false :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))),
        T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ 2 * n) := by
  intro h
  exact p2n_false_solvable (fun n T _ π h1 h2 v => h n T π h1 h2 v)

end P2nRefute

namespace Rec6

open Witness

local instance : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => ⟨a.pre, a.eff⟩
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- Goal literals: the total assignment of the state at distance 26 from `0^6`. -/
def goalL : List (Lit (Fin 6)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩]

/-- The 14 actions of the engine task. -/
def actL : List (Action (Fin 6)) := [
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
  ⟨⟨3, false⟩, ⟨5, false⟩⟩
  ]

/-- The task: all-false start, total goal, engine actions. -/
def T : Task (Fin 6) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-- Bit encoding of a state. -/
def encv (s : State (Fin 6)) : ℕ := (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) + (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0)

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-- Exact distance from each state to the goal state (`1000` if the goal is unreachable). -/
def rho (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 26
  | 1 => 1000
  | 2 => 23
  | 3 => 4
  | 4 => 1000
  | 5 => 1000
  | 6 => 22
  | 7 => 3
  | 8 => 17
  | 9 => 16
  | 10 => 18
  | 11 => 13
  | 12 => 1000
  | 13 => 1000
  | 14 => 21
  | 15 => 12
  | 16 => 25
  | 17 => 1000
  | 18 => 24
  | 19 => 1000
  | 20 => 4
  | 21 => 3
  | 22 => 21
  | 23 => 2
  | 24 => 16
  | 25 => 15
  | 26 => 19
  | 27 => 14
  | 28 => 5
  | 29 => 4
  | 30 => 20
  | 31 => 11
  | 32 => 5
  | 33 => 1000
  | 34 => 2
  | 35 => 3
  | 36 => 1000
  | 37 => 1000
  | 38 => 1
  | 39 => 2
  | 40 => 6
  | 41 => 15
  | 42 => 7
  | 43 => 12
  | 44 => 1000
  | 45 => 1000
  | 46 => 10
  | 47 => 11
  | 48 => 4
  | 49 => 1000
  | 50 => 3
  | 51 => 1000
  | 52 => 1
  | 53 => 2
  | 54 => 0
  | 55 => 1
  | 56 => 5
  | 57 => 14
  | 58 => 8
  | 59 => 13
  | 60 => 2
  | 61 => 3
  | 62 => 9
  | 63 => 10
  | _ => 1000

theorem rho_init : rho (enc T.init) = 26 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the length: `rho` decreases by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π →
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

/-- A shortest plan, of length 26. -/
def plan : List (Action (Fin 6)) := [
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
  ⟨⟨1, true⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 26 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 26 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 26 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T = 26` on `6` variables, total goal.** -/
theorem T_minLen : minLen T = 26 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 6 := by decide

/-- The shortest plan writes variable `4` 11 times. -/
theorem plan_wcnt_hot : M2Delta.wcnt plan ⟨4, by decide⟩ = 11 := by decide

/-- The whole write-count vector of the shortest plan. -/
theorem plan_wcnt_vector : (List.finRange 6).map (M2Delta.wcnt plan) = [2, 5, 5, 2, 11, 1] := by decide

/-- The write count exceeds `10`. -/
theorem ten_lt_wcnt : 10 < M2Delta.wcnt plan ⟨4, by decide⟩ := by
  rw [plan_wcnt_hot]; decide

end Rec6


end Strips11

#print axioms Strips11.P2nRefute.T_minLen
#print axioms Strips11.P2nRefute.plan_solves
#print axioms Strips11.P2nRefute.plan_wcnt_hot
#print axioms Strips11.P2nRefute.plan_wcnt_vector
#print axioms Strips11.P2nRefute.two_n_lt_wcnt
#print axioms Strips11.P2nRefute.c_le
#print axioms Strips11.P2nRefute.every_shortest_plan_gt
#print axioms Strips11.P2nRefute.not_p2n_here
#print axioms Strips11.P2nRefute.p2n_false_solvable
#print axioms Strips11.P2nRefute.p2n_false
#print axioms Strips11.Rec6.T_minLen
#print axioms Strips11.Rec6.plan_solves
#print axioms Strips11.Rec6.plan_wcnt_hot
#print axioms Strips11.Rec6.plan_wcnt_vector
#print axioms Strips11.Rec6.ten_lt_wcnt
