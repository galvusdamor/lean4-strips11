/-
  THE SINGLE-SCC CASE IS NOT EASIER (swarm smw41nhmq, member m1).

  `Path6`'s literal digraph has two SCCs; merging them (adding the minimal arc set `~x1 -> x4`, start
  `x0 = 1`) gives a task whose literal digraph is ONE SCC on ALL 12 literals, and its exact optimum is

      T_minLen  :  minLen T = 36 = n^2        (against the proved all-tasks maximum 39 at n = 6)
      T_litSC   :  every literal reaches every other  (by decide)
      single_scc_gap :  36 + 3 = 39, i.e. the single-SCC restriction loses only 3
      not_singleSCC_35 :  no uniform minLen <= 35 in the class

  So a proof of `PolyPlans` that assumes one SCC still faces instances within 8% of the record, and
  m13's `(2n^2+n+1)(K 2^c*+1)` at `c* = n` cannot be repaired by `K = 1`.  The obstruction is a forced
  chain in the `2^n` STATE CUBE (at n=7: 44 states, rho dropping one per step, 12 states with more than
  one optimal successor), not literal-digraph cycles.  Axioms: the standard three.
-/
import Strips11.Path6

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace SingleSCC6

open Witness

local instance : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-! ### The task -/

/-- The goal literals. -/
def goalL : List (Lit (Fin 6)) := [⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩]

/-- The 25 actions. -/
def actL : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩
  ]

/-- The start state. -/
def initv : Fin 6 → Bool := ![true, false, false, false, false, false]

/-- The task. -/
def T : Task (Fin 6) :=
  { init := initv, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

/-- The bit encoding of a state, a `Fin 64`. -/
def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-! ### The exact distance-to-goal table -/

/-- Exact distance from each of the `64` states to the nearest goal state. -/
def rho (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 35
  | 1 => 36
  | 2 => 6
  | 3 => 5
  | 4 => 8
  | 5 => 7
  | 6 => 7
  | 7 => 6
  | 8 => 18
  | 9 => 17
  | 10 => 7
  | 11 => 10
  | 12 => 9
  | 13 => 10
  | 14 => 8
  | 15 => 9
  | 16 => 34
  | 17 => 35
  | 18 => 3
  | 19 => 4
  | 20 => 33
  | 21 => 34
  | 22 => 32
  | 23 => 33
  | 24 => 19
  | 25 => 18
  | 26 => 2
  | 27 => 11
  | 28 => 20
  | 29 => 19
  | 30 => 31
  | 31 => 32
  | 32 => 26
  | 33 => 4
  | 34 => 23
  | 35 => 1
  | 36 => 25
  | 37 => 3
  | 38 => 24
  | 39 => 2
  | 40 => 21
  | 41 => 16
  | 42 => 22
  | 43 => 13
  | 44 => 22
  | 45 => 15
  | 46 => 23
  | 47 => 14
  | 48 => 27
  | 49 => 5
  | 50 => 0
  | 51 => 0
  | 52 => 28
  | 53 => 6
  | 54 => 29
  | 55 => 7
  | 56 => 20
  | 57 => 17
  | 58 => 1
  | 59 => 12
  | 60 => 21
  | 61 => 18
  | 62 => 30
  | 63 => 31
  | _ => 1000

theorem rho_init : rho (enc T.init) = 36 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction: `rho` drops by at most one per step. -/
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

/-! ### A shortest plan -/

/-- A shortest plan, of length 36. -/
def plan : List (Action (Fin 6)) := [
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩
  ]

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

/-- **The exact optimum: `minLen T = 36`.** -/
theorem T_minLen : minLen T = 36 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 5 := by decide

/-! ### The literal digraph is a single SCC -/

/-- One round of reachability: keep `S` and add every effect whose precondition is in `S`. -/
def reachStep (A : Finset (Action (Fin 6))) (S : Finset (Lit (Fin 6))) : Finset (Lit (Fin 6)) :=
  S ∪ (A.filter (fun a => a.pre ∈ S)).image (fun a => a.eff)

/-- `k` rounds of `reachStep`. -/
def reachN (A : Finset (Action (Fin 6))) : ℕ → Finset (Lit (Fin 6)) → Finset (Lit (Fin 6))
  | 0, S => S
  | k + 1, S => reachN A k (reachStep A S)

/-- **The literal digraph of `A` is one SCC**: every literal reaches all `2n` literals within
`2n` rounds.  (The literal digraph has `2n` literals, so this is exactly strong
connectivity.) -/
abbrev LitSC (A : Finset (Action (Fin 6))) : Prop :=
  ∀ l : Lit (Fin 6), (reachN A 12 {l}).card = 12

theorem T_litSC : LitSC T.acts := by decide

/-! ### The negative -/

/-- **No bound `minLen <= 35` holds in the single-SCC class**: `T` is strongly connected,
solvable, on `6` variables, and has `minLen = 36`. -/
theorem not_singleSCC_35 :
    ¬ (∀ (T : Task (Fin 6)), LitSC T.acts → T.Solvable → minLen T ≤ 35) := by
  intro h
  have h1 := h T T_litSC T_solvable
  rw [T_minLen] at h1
  omega

/-- **The gap**: the best strongly connected `6`-variable task found is within `3` of
the best `6`-variable task of the tree (`Path6.T_minLen`). -/
theorem single_scc_gap : minLen T + 3 = minLen Path6.T := by
  rw [T_minLen, Path6.T_minLen]

end SingleSCC6
end Strips11

#print axioms Strips11.SingleSCC6.T_minLen
#print axioms Strips11.SingleSCC6.T_litSC
#print axioms Strips11.SingleSCC6.single_scc_gap
#print axioms Strips11.SingleSCC6.not_singleSCC_35
