/-
  **THE VALUE-CONSERVING CLASS EXCEEDS `tri(n)`: `minLen = 22 > tri(6) = 21`**
  (swarm smw59yv3o, member m4; addendum 175).

      n = 6, 14 actions, `init` = ONLY x2 true, goal = the alternating total state
      every action VALUE-PRESERVING (`eff.val = pre.val`, no negation)
      minLen = 22  (explicit solving plan + a `decide`-checked distance table rho plus a potential
                    induction), so 22 > tri(6) = 21, ratio 0.611 n^2
      read->write digraph ONE SCC on all 6 variables (`oneClass_T`); NO action rank (`not_ranked`)

  So this is outside `ACap` on all three counts -- cyclic, rankless, and yet above the acyclic cap.  The
  sibling instances give `n = 5`: 15 = tri(5), the exact class maximum over all `2^20` licences
  (computation), and `n = 7`: 29 > tri(7) = 28.

  `Conserve.lean` explains why: a value-preserving step cannot CREATE a value, so the class only routes
  `init`'s values (`exists_init_value`, `not_solvable_of_value_absent`) -- which is also why `init` is NOT
  `0^n`; assuming that makes the task unsolvable and the optimum undefined.  The assistant verified 22 by
  its own BFS from these definitions.

  ROUTE CLOSED: "delete the negations" / "weaken copy-rank" cannot give `ShortRunBound` -- here 100% of
  every justification chain is copies, so a copy-vs-change split gives the change half nothing.  Together
  with `ChainCount.chain_bound_cap` the whole cascade/copy-chain family is bounded away from the families
  that matter.

  Do NOT extrapolate 0.611: at n = 7 the ratio is 0.592 and falling, so this class is consistent with
  `n^2/2 + Cn` (like the closed track, whose ratios fall 0.75 -> 0.69) and is NOT evidence for a
  super-quadratic family or for a constant above 1/2.  The `n = 5` class maximum is COMPUTATION, not Lean.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE VALUE-CONSERVING CLASS EXCEEDS `tri(n)`: a no-negation, single-class task on SIX
  variables with `minLen = 22 > 21 = tri(6) > n^2/2`.

  Companion of `Copy5.lean` (same licence class: every action satisfies `e.val = p.val`,
  so values can only move and be duplicated).  Here

  * `actL` has 14 actions, all value-preserving (`no_negation`, `no_flip`);
  * `D` is strongly connected on all six variables (`oneClass_T`), through the 5-cycle
    `0 -> 2 -> 3 -> 4 -> 5 -> 0` plus the 2-cycle `0 <-> 1`;
  * no action rank exists (`not_ranked`), so `ACap` is inapplicable;
  * the goal is TOTAL and `T_minLen : minLen T = 22`.

  So in the negation-free class `minLen` already EXCEEDS the triangular value `tri(n)` at
  `n = 6` (and `0.611 n^2`), which is the pattern the two-goal law was conjectured to cap.
  Upper bound: the explicit 22-step plan.  Lower bound: the exact distance table `rho`
  checked by `decide` plus the potential induction.  No search output enters a proof; the
  instance itself was found by local search, which proves nothing.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11
namespace M4Copy6

open Witness
open Strips11.ACap

/-! ## The task: six variables, 14 value-preserving actions -/

def actL : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩]

/-- The total goal `x0 = 0, x1 = 1, x2 = 0, x3 = 1, x4 = 0, x5 = 1`. -/
def goalL : List (Lit (Fin 6)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, true⟩]

/-- The initial state: only `x2` is true. -/
def initS : State (Fin 6) := fun v => decide (v = 2)

def T : Task (Fin 6) where
  init := initS
  goal := goalL.toFinset
  acts := actL.toFinset

/-! ## States as `Fin 64` -/

def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the (unique) goal state. -/
def rho (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 1000
  | 1 => 14
  | 2 => 14
  | 3 => 13
  | 4 => 22
  | 5 => 13
  | 6 => 11
  | 7 => 12
  | 8 => 20
  | 9 => 9
  | 10 => 9
  | 11 => 8
  | 12 => 21
  | 13 => 12
  | 14 => 10
  | 15 => 11
  | 16 => 18
  | 17 => 7
  | 18 => 7
  | 19 => 6
  | 20 => 15
  | 21 => 6
  | 22 => 4
  | 23 => 5
  | 24 => 19
  | 25 => 8
  | 26 => 8
  | 27 => 7
  | 28 => 20
  | 29 => 11
  | 30 => 9
  | 31 => 10
  | 32 => 16
  | 33 => 15
  | 34 => 15
  | 35 => 14
  | 36 => 13
  | 37 => 14
  | 38 => 2
  | 39 => 13
  | 40 => 11
  | 41 => 10
  | 42 => 0
  | 43 => 9
  | 44 => 12
  | 45 => 13
  | 46 => 1
  | 47 => 12
  | 48 => 17
  | 49 => 16
  | 50 => 16
  | 51 => 15
  | 52 => 14
  | 53 => 15
  | 54 => 3
  | 55 => 14
  | 56 => 18
  | 57 => 17
  | 58 => 17
  | 59 => 16
  | 60 => 19
  | 61 => 20
  | 62 => 18
  | _ => 1000

theorem rho_init : rho (enc T.init) = 22 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction: `rho` drops by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π →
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

/-! ## A shortest plan -/

def plan : List (Action (Fin 6)) := [
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 22 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 22 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 22 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum**: `22 > tri(6) = 21 > 6^2/2`. -/
theorem T_minLen : minLen T = 22 := le_antisymm T_minLen_le T_minLen_ge

/-! ## The licence and the class -/

theorem no_negation : ∀ a ∈ actL, a.eff.val = a.pre.val := by decide

theorem no_flip : ∀ a ∈ actL, a.pre.var ≠ a.eff.var := by decide

theorem d01 : Dep T 0 1 := ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem d02 : Dep T 0 2 := ⟨⟨⟨0, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem d10 : Dep T 1 0 := ⟨⟨⟨1, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem d23 : Dep T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem d34 : Dep T 3 4 := ⟨⟨⟨3, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d45 : Dep T 4 5 := ⟨⟨⟨4, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem d50 : Dep T 5 0 := ⟨⟨⟨5, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩

/-- Every variable reaches `0`. -/
theorem reach_to_zero : ∀ u : Fin 6, DepReach T u 0 := by
  intro u
  fin_cases u
  · exact depReach_refl T 0
  · exact dep_single d10
  · exact (dep_single d23).trans ((dep_single d34).trans ((dep_single d45).trans (dep_single d50)))
  · exact (dep_single d34).trans ((dep_single d45).trans (dep_single d50))
  · exact (dep_single d45).trans (dep_single d50)
  · exact dep_single d50

/-- `0` reaches every variable. -/
theorem reach_from_zero : ∀ v : Fin 6, DepReach T 0 v := by
  intro v
  fin_cases v
  · exact depReach_refl T 0
  · exact dep_single d01
  · exact dep_single d02
  · exact (dep_single d02).trans (dep_single d23)
  · exact ((dep_single d02).trans (dep_single d23)).trans (dep_single d34)
  · exact (((dep_single d02).trans (dep_single d23)).trans (dep_single d34)).trans (dep_single d45)

theorem one_class : ∀ u v : Fin 6, DepReach T u v :=
  fun u v => (reach_to_zero u).trans (reach_from_zero v)

theorem oneClass_T : SCCRed.OneClass T := fun u _ v _ => one_class u v

/-- **No action rank exists**: `0 -> 2 -> 3 -> 4 -> 5 -> 0` is a cycle. -/
theorem not_ranked : ¬ ∃ rho : Fin 6 → ℕ, ACap.Ranked T rho := by
  rintro ⟨r, h⟩
  have e0 : r 0 < r 2 := h ⟨⟨0, false⟩, ⟨2, false⟩⟩ (by decide)
  have e1 : r 2 < r 3 := h ⟨⟨2, false⟩, ⟨3, false⟩⟩ (by decide)
  have e2 : r 3 < r 4 := h ⟨⟨3, false⟩, ⟨4, false⟩⟩ (by decide)
  have e3 : r 4 < r 5 := h ⟨⟨4, false⟩, ⟨5, false⟩⟩ (by decide)
  have e4 : r 5 < r 0 := h ⟨⟨5, false⟩, ⟨0, false⟩⟩ (by decide)
  omega

/-- The conclusion in one line. -/
theorem main :
    (∀ a ∈ T.acts, a.eff.val = a.pre.val) ∧ SCCRed.OneClass T ∧
      (¬ ∃ rho : Fin 6 → ℕ, ACap.Ranked T rho) ∧ minLen T = 22 :=
  ⟨fun a ha => no_negation a (by simpa [T] using ha), oneClass_T, not_ranked, T_minLen⟩

#print axioms Strips11.M4Copy6.T_minLen
#print axioms Strips11.M4Copy6.oneClass_T
#print axioms Strips11.M4Copy6.not_ranked
#print axioms Strips11.M4Copy6.main

end M4Copy6
end Strips11
