/-
  **ONE LITERAL AWAY DOES NOT IMPLY SHORT** (swarm smw7y7bn2 m4; addendum 191).

  V6Mono.T_minLen : init {x1, x3}, total goal {x1, x3, x5} -- the goal adds EXACTLY ONE true literal
  (|goal| = 6) -- has minLen = 13.
  So "the goal differs from init by one literal, therefore the plan is short" is FALSE, and minLen is
  NOT controlled by the number of literals differing from init.  The record carries a scar here (the
  one-literal-away regime was a systematic blind spot that manufactured false claims); this is the
  cleanest machine-checked instance of it.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-!
  **A VALUE-CONSERVING TASK WHERE THE GOAL ADDS EXACTLY ONE TRUE LITERAL COSTS 13 MOVES.**

  `init` = {x1, x3} and the goal is the total state {x1, x3, x5}: the goal differs from `init` in
  the single variable x5 (false -> true), so `|G \ init| = 1` and `|G| = 6`.  Yet
  `minLen T = 13 > 2*6`.  So the natural "supply / monotone goal" intuition — making one more
  literal true is cheap, or `minLen` is controlled by the number of goal literals that differ from
  `init` — is FALSE in the value-conserving class, at `n = 6`, with a machine-checked witness.
  (Computation found it; the proof is the explicit plan plus the `decide`-checked distance table.)
-/

namespace Strips11
namespace M4VCPMono

open Witness

namespace V6Mono

def actL : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨5, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩]

def goalL : List (Lit (Fin 6)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, true⟩]

def initS : State (Fin 6) := fun v => v = 1 ∨ v = 3

def T : Task (Fin 6) where
  init := initS
  goal := goalL.toFinset
  acts := actL.toFinset

def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 1000
  | 1 => 10
  | 2 => 12
  | 3 => 11
  | 4 => 6
  | 5 => 5
  | 6 => 7
  | 7 => 6
  | 8 => 4
  | 9 => 3
  | 10 => 13
  | 11 => 12
  | 12 => 5
  | 13 => 4
  | 14 => 14
  | 15 => 13
  | 16 => 1000
  | 17 => 11
  | 18 => 13
  | 19 => 12
  | 20 => 7
  | 21 => 6
  | 22 => 8
  | 23 => 7
  | 24 => 5
  | 25 => 4
  | 26 => 14
  | 27 => 13
  | 28 => 6
  | 29 => 5
  | 30 => 15
  | 31 => 14
  | 32 => 8
  | 33 => 9
  | 34 => 9
  | 35 => 10
  | 36 => 7
  | 37 => 8
  | 38 => 8
  | 39 => 9
  | 40 => 1
  | 41 => 2
  | 42 => 0
  | 43 => 11
  | 44 => 6
  | 45 => 7
  | 46 => 15
  | 47 => 1000
  | 48 => 9
  | 49 => 10
  | 50 => 10
  | 51 => 11
  | 52 => 8
  | 53 => 9
  | 54 => 9
  | 55 => 10
  | 56 => 6
  | 57 => 7
  | 58 => 11
  | 59 => 12
  | 60 => 7
  | 61 => 8
  | 62 => 16
  | 63 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 13 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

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

def plan : List (Action (Fin 6)) := [
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 13 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 13 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 13 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen : minLen T = 13 := le_antisymm T_minLen_le T_minLen_ge

/-- Every action copies its precondition's value. -/
theorem value_conserving : ∀ a ∈ actL, a.eff.val = a.pre.val := by decide

/-- The goal is total. -/
theorem goal_total : ∀ v : Fin 6, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin 6)) ∈ T.goal := by decide

/-- At `x5` the goal asks for `true` while `init` has `false`. -/
theorem goal_at_five : (⟨5, true⟩ : Lit (Fin 6)) ∈ T.goal ∧ T.init 5 = false := by decide

/-- Off `x5` the goal already agrees with `init`. -/
theorem goal_agrees_off_five : ∀ v : Fin 6, v ≠ 5 → (⟨v, T.init v⟩ : Lit (Fin 6)) ∈ T.goal := by
  decide

#print axioms Strips11.M4VCPMono.V6Mono.T_minLen

end V6Mono

end M4VCPMono
end Strips11
