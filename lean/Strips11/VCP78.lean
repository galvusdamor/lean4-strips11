/-
  THE VALUE-CONSERVING EXTREMALS, EXACT (swarm smw7y7bn2 m4; addendum 191).

  V7.T_minLen : minLen = 30 at n = 7 (tri = 28);  V8.T_minLen : minLen = 39 at n = 8 (tri = 36).
  Both copy-only (every action value-preserving), ONE D-class, NO rank certificate, total goal; each
  optimum = explicit plan (upper) + decide-checked distance table with potential induction (lower).
  These were quoted in RESULTS.md and addendum 178 as the class extremals with NO module behind them --
  an instance of the audit's failure mode, now fixed at the source.

  CLASS LAW: run_value_of_init -- value conservation CREATES no value (every reachable value is an init
  value), so a goal literal whose value is absent from init makes the task UNSOLVABLE.  Hence these
  tasks must start with both colours; this is Mono's companion statement.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-!
  **THE VALUE-CONSERVING CLASS ABOVE `tri(n)`: 30 at `n = 7` and 39 at `n = 8`, CERTIFIED.**

  The record (addenda 175/178/186) cites the value-conserving extremals 30 at n = 7 and 39 at
  n = 8; those two numbers were COMPUTATION, with the Lean proofs living only in a member
  directory.  This file puts both in the tree, re-derived here: each instance is value-preserving
  (no_negation), has D strongly connected on all n variables (oneClass_T) and no action rank
  (not_ranked), and its optimum is proved EXACTLY by an explicit plan (upper bound) and a
  decide-checked distance table with a potential induction (lower bound).

      V7.T_minLen : minLen V7.T = 30,  30 > tri(7) = 28
      V8.T_minLen : minLen V8.T = 39,  39 > tri(8) = 36

  Class.not_solvable_of_absent is the structural law: value conservation creates no value, so a
  goal literal whose value is absent from init makes the task unsolvable.
-/

namespace Strips11
namespace M4VCP

open Witness
open Strips11.ACap

namespace V7

/-- The task: 24 value-conserving actions on `Fin 7`. -/
def actL : List (Action (Fin 7)) := [
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨6, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨4, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩]

def goalL : List (Lit (Fin 7)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, false⟩]

def initS : State (Fin 7) := fun v => v = 1

def T : Task (Fin 7) where
  init := initS
  goal := goalL.toFinset
  acts := actL.toFinset

def encv (s : State (Fin 7)) : ℕ :=
  ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 1000
  | 1 => 16
  | 2 => 30
  | 3 => 17
  | 4 => 18
  | 5 => 9
  | 6 => 19
  | 7 => 10
  | 8 => 16
  | 9 => 15
  | 10 => 29
  | 11 => 28
  | 12 => 7
  | 13 => 8
  | 14 => 20
  | 15 => 21
  | 16 => 16
  | 17 => 15
  | 18 => 17
  | 19 => 16
  | 20 => 11
  | 21 => 10
  | 22 => 12
  | 23 => 11
  | 24 => 5
  | 25 => 14
  | 26 => 18
  | 27 => 27
  | 28 => 0
  | 29 => 9
  | 30 => 13
  | 31 => 22
  | 32 => 20
  | 33 => 11
  | 34 => 21
  | 35 => 12
  | 36 => 19
  | 37 => 10
  | 38 => 20
  | 39 => 11
  | 40 => 9
  | 41 => 10
  | 42 => 22
  | 43 => 23
  | 44 => 8
  | 45 => 9
  | 46 => 21
  | 47 => 22
  | 48 => 13
  | 49 => 12
  | 50 => 14
  | 51 => 13
  | 52 => 12
  | 53 => 11
  | 54 => 13
  | 55 => 12
  | 56 => 2
  | 57 => 11
  | 58 => 15
  | 59 => 24
  | 60 => 1
  | 61 => 10
  | 62 => 14
  | 63 => 23
  | 64 => 16
  | 65 => 7
  | 66 => 17
  | 67 => 8
  | 68 => 17
  | 69 => 8
  | 70 => 18
  | 71 => 9
  | 72 => 5
  | 73 => 6
  | 74 => 18
  | 75 => 19
  | 76 => 6
  | 77 => 7
  | 78 => 19
  | 79 => 20
  | 80 => 15
  | 81 => 14
  | 82 => 16
  | 83 => 15
  | 84 => 16
  | 85 => 15
  | 86 => 17
  | 87 => 16
  | 88 => 4
  | 89 => 13
  | 90 => 17
  | 91 => 26
  | 92 => 5
  | 93 => 14
  | 94 => 18
  | 95 => 27
  | 96 => 15
  | 97 => 6
  | 98 => 16
  | 99 => 7
  | 100 => 20
  | 101 => 11
  | 102 => 21
  | 103 => 12
  | 104 => 4
  | 105 => 5
  | 106 => 17
  | 107 => 18
  | 108 => 9
  | 109 => 10
  | 110 => 22
  | 111 => 23
  | 112 => 14
  | 113 => 13
  | 114 => 15
  | 115 => 14
  | 116 => 21
  | 117 => 22
  | 118 => 22
  | 119 => 23
  | 120 => 3
  | 121 => 12
  | 122 => 16
  | 123 => 25
  | 124 => 10
  | 125 => 23
  | 126 => 23
  | 127 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 30 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 7)) := [
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨6, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨6, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 30 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 30 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 30 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen : minLen T = 30 := le_antisymm T_minLen_le T_minLen_ge

theorem no_negation : ∀ a ∈ actL, a.eff.val = a.pre.val := by decide

theorem d0_3 : Dep T 0 3 := ⟨⟨⟨0, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem d0_4 : Dep T 0 4 := ⟨⟨⟨0, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d1_3 : Dep T 1 3 := ⟨⟨⟨1, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem d2_5 : Dep T 2 5 := ⟨⟨⟨2, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem d2_6 : Dep T 2 6 := ⟨⟨⟨2, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem d3_0 : Dep T 3 0 := ⟨⟨⟨3, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem d3_1 : Dep T 3 1 := ⟨⟨⟨3, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem d4_0 : Dep T 4 0 := ⟨⟨⟨4, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem d4_6 : Dep T 4 6 := ⟨⟨⟨4, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem d5_2 : Dep T 5 2 := ⟨⟨⟨5, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem d6_4 : Dep T 6 4 := ⟨⟨⟨6, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d6_5 : Dep T 6 5 := ⟨⟨⟨6, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_from_zero_1 : DepReach T 0 1 := (dep_single d0_3).trans (dep_single d3_1)
theorem reach_from_zero_2 : DepReach T 0 2 := (((dep_single d0_4).trans (dep_single d4_6)).trans (dep_single d6_5)).trans (dep_single d5_2)
theorem reach_from_zero_3 : DepReach T 0 3 := dep_single d0_3
theorem reach_from_zero_4 : DepReach T 0 4 := dep_single d0_4
theorem reach_from_zero_5 : DepReach T 0 5 := ((dep_single d0_4).trans (dep_single d4_6)).trans (dep_single d6_5)
theorem reach_from_zero_6 : DepReach T 0 6 := (dep_single d0_4).trans (dep_single d4_6)

theorem reach_from_zero : ∀ v : Fin 7, DepReach T 0 v := by
  intro v
  fin_cases v
  · exact depReach_refl T 0
  · exact reach_from_zero_1
  · exact reach_from_zero_2
  · exact reach_from_zero_3
  · exact reach_from_zero_4
  · exact reach_from_zero_5
  · exact reach_from_zero_6

theorem reach_to_zero_1 : DepReach T 1 0 := (dep_single d1_3).trans (dep_single d3_0)
theorem reach_to_zero_2 : DepReach T 2 0 := ((dep_single d2_6).trans (dep_single d6_4)).trans (dep_single d4_0)
theorem reach_to_zero_3 : DepReach T 3 0 := dep_single d3_0
theorem reach_to_zero_4 : DepReach T 4 0 := dep_single d4_0
theorem reach_to_zero_5 : DepReach T 5 0 := (((dep_single d5_2).trans (dep_single d2_6)).trans (dep_single d6_4)).trans (dep_single d4_0)
theorem reach_to_zero_6 : DepReach T 6 0 := (dep_single d6_4).trans (dep_single d4_0)

theorem reach_to_zero : ∀ u : Fin 7, DepReach T u 0 := by
  intro u
  fin_cases u
  · exact depReach_refl T 0
  · exact reach_to_zero_1
  · exact reach_to_zero_2
  · exact reach_to_zero_3
  · exact reach_to_zero_4
  · exact reach_to_zero_5
  · exact reach_to_zero_6

theorem one_class : ∀ u v : Fin 7, DepReach T u v :=
  fun u v => (reach_to_zero u).trans (reach_from_zero v)

theorem oneClass_T : SCCRed.OneClass T := fun u _ v _ => one_class u v

theorem not_ranked : ¬ ∃ r : Fin 7 → ℕ, ACap.Ranked T r := by
  rintro ⟨r, h⟩
  have e0 : r 0 < r 3 := h ⟨⟨0, false⟩, ⟨3, false⟩⟩ (by decide)
  have e1 : r 3 < r 0 := h ⟨⟨3, false⟩, ⟨0, false⟩⟩ (by decide)
  omega

theorem main :
    (∀ a ∈ T.acts, a.eff.val = a.pre.val) ∧ SCCRed.OneClass T ∧
      (¬ ∃ r : Fin 7 → ℕ, ACap.Ranked T r) ∧ minLen T = 30 :=
  ⟨fun a ha => no_negation a (by simpa [T] using ha), oneClass_T, not_ranked, T_minLen⟩

theorem gt_tri : minLen T > 28 := by rw [T_minLen]; decide

#print axioms Strips11.M4VCP.V7.T_minLen
#print axioms Strips11.M4VCP.V7.main

end V7

namespace V8

/-- The task: 28 value-conserving actions on `Fin 8`. -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨6, false⟩⟩,
  ⟨⟨0, true⟩, ⟨6, true⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨1, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨6, true⟩, ⟨0, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩]

def goalL : List (Lit (Fin 8)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, true⟩]

def initS : State (Fin 8) := fun v => v = 2

def T : Task (Fin 8) where
  init := initS
  goal := goalL.toFinset
  acts := actL.toFinset

def encv (s : State (Fin 8)) : ℕ :=
  ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 256) : ℕ :=
  match (i : ℕ) with
  | 0 => 1000
  | 1 => 27
  | 2 => 33
  | 3 => 18
  | 4 => 39
  | 5 => 26
  | 6 => 30
  | 7 => 17
  | 8 => 37
  | 9 => 22
  | 10 => 28
  | 11 => 13
  | 12 => 38
  | 13 => 25
  | 14 => 29
  | 15 => 16
  | 16 => 35
  | 17 => 20
  | 18 => 34
  | 19 => 19
  | 20 => 32
  | 21 => 19
  | 22 => 31
  | 23 => 18
  | 24 => 36
  | 25 => 21
  | 26 => 35
  | 27 => 20
  | 28 => 37
  | 29 => 24
  | 30 => 36
  | 31 => 23
  | 32 => 31
  | 33 => 16
  | 34 => 32
  | 35 => 17
  | 36 => 28
  | 37 => 15
  | 38 => 29
  | 39 => 16
  | 40 => 26
  | 41 => 11
  | 42 => 27
  | 43 => 12
  | 44 => 27
  | 45 => 14
  | 46 => 28
  | 47 => 15
  | 48 => 24
  | 49 => 9
  | 50 => 33
  | 51 => 18
  | 52 => 21
  | 53 => 8
  | 54 => 30
  | 55 => 17
  | 56 => 25
  | 57 => 10
  | 58 => 34
  | 59 => 19
  | 60 => 26
  | 61 => 13
  | 62 => 35
  | 63 => 22
  | 64 => 29
  | 65 => 28
  | 66 => 20
  | 67 => 19
  | 68 => 26
  | 69 => 27
  | 70 => 17
  | 71 => 18
  | 72 => 24
  | 73 => 23
  | 74 => 15
  | 75 => 14
  | 76 => 25
  | 77 => 26
  | 78 => 16
  | 79 => 17
  | 80 => 22
  | 81 => 21
  | 82 => 21
  | 83 => 20
  | 84 => 19
  | 85 => 20
  | 86 => 18
  | 87 => 19
  | 88 => 23
  | 89 => 22
  | 90 => 22
  | 91 => 21
  | 92 => 24
  | 93 => 25
  | 94 => 23
  | 95 => 24
  | 96 => 30
  | 97 => 29
  | 98 => 31
  | 99 => 30
  | 100 => 27
  | 101 => 28
  | 102 => 28
  | 103 => 29
  | 104 => 25
  | 105 => 24
  | 106 => 26
  | 107 => 25
  | 108 => 26
  | 109 => 27
  | 110 => 27
  | 111 => 28
  | 112 => 23
  | 113 => 22
  | 114 => 32
  | 115 => 31
  | 116 => 20
  | 117 => 21
  | 118 => 29
  | 119 => 30
  | 120 => 24
  | 121 => 23
  | 122 => 33
  | 123 => 32
  | 124 => 25
  | 125 => 26
  | 126 => 34
  | 127 => 35
  | 128 => 27
  | 129 => 26
  | 130 => 18
  | 131 => 17
  | 132 => 24
  | 133 => 25
  | 134 => 15
  | 135 => 16
  | 136 => 22
  | 137 => 21
  | 138 => 13
  | 139 => 12
  | 140 => 23
  | 141 => 24
  | 142 => 14
  | 143 => 15
  | 144 => 20
  | 145 => 19
  | 146 => 19
  | 147 => 18
  | 148 => 17
  | 149 => 18
  | 150 => 16
  | 151 => 17
  | 152 => 21
  | 153 => 20
  | 154 => 20
  | 155 => 19
  | 156 => 22
  | 157 => 23
  | 158 => 21
  | 159 => 22
  | 160 => 16
  | 161 => 15
  | 162 => 17
  | 163 => 16
  | 164 => 13
  | 165 => 14
  | 166 => 14
  | 167 => 15
  | 168 => 11
  | 169 => 10
  | 170 => 12
  | 171 => 11
  | 172 => 12
  | 173 => 13
  | 174 => 13
  | 175 => 14
  | 176 => 9
  | 177 => 8
  | 178 => 18
  | 179 => 17
  | 180 => 6
  | 181 => 7
  | 182 => 15
  | 183 => 16
  | 184 => 10
  | 185 => 9
  | 186 => 19
  | 187 => 18
  | 188 => 11
  | 189 => 12
  | 190 => 20
  | 191 => 21
  | 192 => 28
  | 193 => 27
  | 194 => 19
  | 195 => 18
  | 196 => 25
  | 197 => 26
  | 198 => 2
  | 199 => 17
  | 200 => 23
  | 201 => 22
  | 202 => 0
  | 203 => 13
  | 204 => 24
  | 205 => 25
  | 206 => 1
  | 207 => 16
  | 208 => 21
  | 209 => 20
  | 210 => 20
  | 211 => 19
  | 212 => 4
  | 213 => 19
  | 214 => 3
  | 215 => 18
  | 216 => 22
  | 217 => 21
  | 218 => 21
  | 219 => 20
  | 220 => 23
  | 221 => 24
  | 222 => 22
  | 223 => 23
  | 224 => 17
  | 225 => 28
  | 226 => 18
  | 227 => 29
  | 228 => 14
  | 229 => 27
  | 230 => 15
  | 231 => 28
  | 232 => 12
  | 233 => 23
  | 234 => 13
  | 235 => 24
  | 236 => 13
  | 237 => 26
  | 238 => 14
  | 239 => 27
  | 240 => 10
  | 241 => 21
  | 242 => 19
  | 243 => 30
  | 244 => 5
  | 245 => 20
  | 246 => 16
  | 247 => 29
  | 248 => 11
  | 249 => 22
  | 250 => 20
  | 251 => 31
  | 252 => 12
  | 253 => 25
  | 254 => 21
  | 255 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 39 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 8)) := [
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 39 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 39 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 39 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen : minLen T = 39 := le_antisymm T_minLen_le T_minLen_ge

theorem no_negation : ∀ a ∈ actL, a.eff.val = a.pre.val := by decide

theorem d0_2 : Dep T 0 2 := ⟨⟨⟨0, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem d0_6 : Dep T 0 6 := ⟨⟨⟨0, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem d0_7 : Dep T 0 7 := ⟨⟨⟨0, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem d1_4 : Dep T 1 4 := ⟨⟨⟨1, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d1_5 : Dep T 1 5 := ⟨⟨⟨1, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem d2_3 : Dep T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem d3_2 : Dep T 3 2 := ⟨⟨⟨3, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem d3_4 : Dep T 3 4 := ⟨⟨⟨3, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d4_1 : Dep T 4 1 := ⟨⟨⟨4, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem d4_3 : Dep T 4 3 := ⟨⟨⟨4, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem d5_1 : Dep T 5 1 := ⟨⟨⟨5, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem d5_6 : Dep T 5 6 := ⟨⟨⟨5, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem d6_0 : Dep T 6 0 := ⟨⟨⟨6, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem d7_0 : Dep T 7 0 := ⟨⟨⟨7, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_from_zero_1 : DepReach T 0 1 := (((dep_single d0_2).trans (dep_single d2_3)).trans (dep_single d3_4)).trans (dep_single d4_1)
theorem reach_from_zero_2 : DepReach T 0 2 := dep_single d0_2
theorem reach_from_zero_3 : DepReach T 0 3 := (dep_single d0_2).trans (dep_single d2_3)
theorem reach_from_zero_4 : DepReach T 0 4 := ((dep_single d0_2).trans (dep_single d2_3)).trans (dep_single d3_4)
theorem reach_from_zero_5 : DepReach T 0 5 := ((((dep_single d0_2).trans (dep_single d2_3)).trans (dep_single d3_4)).trans (dep_single d4_1)).trans (dep_single d1_5)
theorem reach_from_zero_6 : DepReach T 0 6 := dep_single d0_6
theorem reach_from_zero_7 : DepReach T 0 7 := dep_single d0_7

theorem reach_from_zero : ∀ v : Fin 8, DepReach T 0 v := by
  intro v
  fin_cases v
  · exact depReach_refl T 0
  · exact reach_from_zero_1
  · exact reach_from_zero_2
  · exact reach_from_zero_3
  · exact reach_from_zero_4
  · exact reach_from_zero_5
  · exact reach_from_zero_6
  · exact reach_from_zero_7

theorem reach_to_zero_1 : DepReach T 1 0 := ((dep_single d1_5).trans (dep_single d5_6)).trans (dep_single d6_0)
theorem reach_to_zero_2 : DepReach T 2 0 := (((((dep_single d2_3).trans (dep_single d3_4)).trans (dep_single d4_1)).trans (dep_single d1_5)).trans (dep_single d5_6)).trans (dep_single d6_0)
theorem reach_to_zero_3 : DepReach T 3 0 := ((((dep_single d3_4).trans (dep_single d4_1)).trans (dep_single d1_5)).trans (dep_single d5_6)).trans (dep_single d6_0)
theorem reach_to_zero_4 : DepReach T 4 0 := (((dep_single d4_1).trans (dep_single d1_5)).trans (dep_single d5_6)).trans (dep_single d6_0)
theorem reach_to_zero_5 : DepReach T 5 0 := (dep_single d5_6).trans (dep_single d6_0)
theorem reach_to_zero_6 : DepReach T 6 0 := dep_single d6_0
theorem reach_to_zero_7 : DepReach T 7 0 := dep_single d7_0

theorem reach_to_zero : ∀ u : Fin 8, DepReach T u 0 := by
  intro u
  fin_cases u
  · exact depReach_refl T 0
  · exact reach_to_zero_1
  · exact reach_to_zero_2
  · exact reach_to_zero_3
  · exact reach_to_zero_4
  · exact reach_to_zero_5
  · exact reach_to_zero_6
  · exact reach_to_zero_7

theorem one_class : ∀ u v : Fin 8, DepReach T u v :=
  fun u v => (reach_to_zero u).trans (reach_from_zero v)

theorem oneClass_T : SCCRed.OneClass T := fun u _ v _ => one_class u v

theorem not_ranked : ¬ ∃ r : Fin 8 → ℕ, ACap.Ranked T r := by
  rintro ⟨r, h⟩
  have e0 : r 2 < r 3 := h ⟨⟨2, false⟩, ⟨3, false⟩⟩ (by decide)
  have e1 : r 3 < r 2 := h ⟨⟨3, false⟩, ⟨2, false⟩⟩ (by decide)
  omega

theorem main :
    (∀ a ∈ T.acts, a.eff.val = a.pre.val) ∧ SCCRed.OneClass T ∧
      (¬ ∃ r : Fin 8 → ℕ, ACap.Ranked T r) ∧ minLen T = 39 :=
  ⟨fun a ha => no_negation a (by simpa [T] using ha), oneClass_T, not_ranked, T_minLen⟩

theorem gt_tri : minLen T > 36 := by rw [T_minLen]; decide

#print axioms Strips11.M4VCP.V8.T_minLen
#print axioms Strips11.M4VCP.V8.main

end V8

namespace Class

/-! ### The colour-conservation law of the value-conserving class -/

variable {n : ℕ}

/-- **No value is ever created.**  If every action copies (`a.eff.val = a.pre.val`) then every
value a reachable state carries is a value the initial state already carried. -/
theorem run_value_of_init {T : Task (Fin n)}
    (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      ∀ v : Fin n, ∃ u : Fin n, run s π v = s u
  | s, [], _ => fun v => ⟨v, rfl⟩
  | s, a :: t, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hstep : ∀ v : Fin n, ∃ u : Fin n, step s a v = s u := by
        intro v
        by_cases h : v = a.eff.var
        · subst h
          refine ⟨a.pre.var, ?_⟩
          show s.set a.eff a.eff.var = s a.pre.var
          rw [State.set_same, hV a ha]
          exact hp.symm
        · exact ⟨v, State.set_other s a.eff h⟩
      intro v
      obtain ⟨u, hu⟩ := run_value_of_init hV (step s a) t ht v
      obtain ⟨w, hw⟩ := hstep u
      exact ⟨w, by show run (step s a) t v = s w; rw [hu, hw]⟩

/-- The initial-state form. -/
theorem run_value_of_init' {T : Task (Fin n)}
    (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val) (π : List (Action (Fin n)))
    (hπ : T.Valid T.init π) (v : Fin n) :
    ∃ u : Fin n, run T.init π v = T.init u :=
  run_value_of_init hV T.init π hπ v

/-- **A value absent from the initial state cannot be a goal**: such a task is unsolvable. -/
theorem not_solvable_of_absent {T : Task (Fin n)}
    (hV : ∀ a ∈ T.acts, a.eff.val = a.pre.val) {b : Bool}
    (habsent : ∀ u : Fin n, T.init u ≠ b) {v : Fin n} (hv : (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) :
    ¬ T.Solvable := by
  rintro ⟨π, hπ, hg⟩
  obtain ⟨u, hu⟩ := run_value_of_init' hV π hπ v
  have h1 : run T.init π v = b := hg ⟨v, b⟩ hv
  have h2 : T.init u = b := by rw [← hu, h1]
  exact habsent u h2

end Class



#print axioms Strips11.M4VCP.Class.not_solvable_of_absent
#print axioms Strips11.M4VCP.Class.run_value_of_init

end M4VCP
end Strips11
