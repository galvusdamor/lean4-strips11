/-
  **THE CLOSED TRACK AT n = 4 IS 14, NOT 12** — correcting an integrated module
  (swarm smw59yv3o, member m5; addendum 176).

      Closed14.T_minLen :  minLen T = 14      n = 4, 9 actions, closed track, ONE D-class

  Every action is `u -> u+1 (mod 4)`, so this is a genuine closed track; `init = 0100`, goal `1110`.
  Proved twice: an explicit 14-step plan (upper) and an exact backward distance table over the 16 states
  with a potential induction (lower), both `decide`-checked.

  `RingMax.N4.T_minLen = 12` is therefore NOT the class maximum at n = 4 -- as its own report flagged,
  that table is a LOWER bound on the class maximum.  The certified values are now

      14, 19, 27, 34, 44        at n = 4, 5, 6, 7, 8

  and the member's conjectured law `n(n+3)/2` (even n) minus 1 (odd n) fits all five exactly.  Note what
  the law implies: `minLen/n^2 = 1/2 + 1.5/n`, FALLING to 1/2 -- so this family is consistent with
  `n^2/2 + Cn` and the finite-n ratios (0.875 at n = 4, 0.76, 0.75, 0.69, 0.69) are artefacts, NOT
  evidence against the sharp conjecture.  The law itself is a CONJECTURE from five values plus annealing
  (`n <= 14`), not a theorem.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **A NEW CERTIFIED RECORD FOR THE CLOSED TRACK AT `n = 4`: `minLen = 14`**
  (swarm smw59yv3o, member m5).

  `M8Ring` certifies `minLen = 12` at `n = 4` for its closed track and records the class table
  `6, 12, 19, 27, 34, 44` (n = 3..8) as a lower bound on the closed-track maximum.  The instance
  below is a closed track on 4 variables (`D` = one 4-cycle, one strongly connected class on all
  variables, no rank) with `minLen = 14 > 12`, so the table's `n = 4` entry is not optimal:

      14, 19, 27, 34, 44   at   n = 4, 5, 6, 7, 8
      and 14 = 4*7/2, 19 = (5*8)/2 - 1, 27 = 6*9/2, 34 = (7*10)/2 - 1, 44 = 8*11/2,

  i.e. every certified value is exactly `n(n+3)/2` for even `n` and `(n(n+3))/2 - 1` for odd `n`
  — the law `n^2/2 + 1.5n - O(1)` (conjecture, labelled as such; not proved for all `n`).

  The instance:  variable 0 copies 3 (both polarities), variable 1 copies 0, variable 2 flips 1,
  variable 3 is gated on `2 = 0` (both effects) and can be forced to 1 when `2 = 1` — so variable 3
  is the injector.  `init = 0010`, goal total `{0=0, 1=1, 2=1, 3=1}`.

  Every value is proved twice, both checks by `decide` over the 16 states: an explicit 14-step plan
  (upper) and the exact backward-distance table `rho` (lower, a potential induction).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction
import Strips11.RingMax

namespace Strips11
namespace Closed14

open Strips11.Witness
open Strips11.ACap
open Strips11.SCCRed

/-- Goal: `¬0 ∧ 1 ∧ 2 ∧ 3` (total). -/
def goalL : List (Lit (Fin 4)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]

/-- The action set.  Every action reads `u` and writes `u+1` (cyclically). -/
def actL : List (Action (Fin 4)) := [
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩]

def initS : State (Fin 4) := fun v =>
  match (v : ℕ) with
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => false
  | _ => false

def T : Task (Fin 4) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

/-! ### The state encoding `0..15` and the exact backward-distance table -/

def encv (s : State (Fin 4)) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 4)) : encv s < 16 := by
  have h : ∀ t : State (Fin 4), encv t < 16 := by decide
  exact h s

def enc (s : State (Fin 4)) : Fin 16 := ⟨encv s, encv_lt s⟩

/-- The exact distance to the nearest goal state (`1000` if none: here every state is reachable
backwards from a goal state, so the entry is never used). -/
def rho (i : Fin 16) : ℕ :=
  match (i : ℕ) with
  | 0 => 7
  | 1 => 4
  | 2 => 8
  | 3 => 9
  | 4 => 14
  | 5 => 3
  | 6 => 1
  | 7 => 2
  | 8 => 6
  | 9 => 5
  | 10 => 7
  | 11 => 10
  | 12 => 13
  | 13 => 12
  | 14 => 0
  | _ => 11

theorem rho_init : rho (enc T.init) = 14 := by decide

theorem rho_goal : ∀ s : State (Fin 4), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 4)) (a : Action (Fin 4)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction: `rho` drops by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 4)) (π : List (Action (Fin 4))), T.Valid s π →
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

/-! ### An explicit plan of length 14 -/

def plan : List (Action (Fin 4)) := [
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩]

theorem plan_valid : T.Valid T.init plan :=
  (M8Ring.validB_eq_true_iff T.init plan).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 14 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 14 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 14 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen = 14` at `n = 4`.** -/
theorem T_minLen : minLen T = 14 := le_antisymm T_minLen_le T_minLen_ge

/-! ### The task is a closed track with one strongly connected class -/

/-- Every action reads `u` and writes `u + 1` (cyclically), and every variable is read: `D` is
exactly the 4-cycle, so the task has one `D`-class on all four variables. -/
theorem closedTrack : M8Ring.ClosedTrack T := by
  constructor
  · intro a ha
    have hmem : a ∈ actL := by simpa [T] using ha
    exact (by decide : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 4) a hmem
  · intro u
    exact (by decide : ∀ u : Fin 4, ∃ a ∈ actL, a.pre.var = u) u


/-! ### `D` is a single strongly connected class on all four variables -/

theorem dep01 : Dep T 0 1 := ⟨⟨⟨0, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩

theorem dep12 : Dep T 1 2 := ⟨⟨⟨1, false⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩

theorem dep23 : Dep T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩

theorem dep30 : Dep T 3 0 := ⟨⟨⟨3, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩

theorem r01 : DepReach T 0 1 := dep_single dep01
theorem r12 : DepReach T 1 2 := dep_single dep12
theorem r23 : DepReach T 2 3 := dep_single dep23
theorem r30 : DepReach T 3 0 := dep_single dep30
theorem r02 : DepReach T 0 2 := r01.tail dep12
theorem r13 : DepReach T 1 3 := r12.tail dep23
theorem r20 : DepReach T 2 0 := r23.tail dep30
theorem r31 : DepReach T 3 1 := r30.tail dep01
theorem r03 : DepReach T 0 3 := r02.tail dep23
theorem r10 : DepReach T 1 0 := r13.tail dep30
theorem r21 : DepReach T 2 1 := r20.tail dep01
theorem r32 : DepReach T 3 2 := r31.tail dep12

/-- **The task has ONE `D`-class**: every pair of variables is mutually reachable, so the whole
justification chain is a single class run. -/
theorem oneClass : SCCRed.OneClass T := by
  intro u _ v _
  fin_cases u <;> fin_cases v
  · exact depReach_refl T 0
  · exact r01
  · exact r02
  · exact r03
  · exact r10
  · exact depReach_refl T 1
  · exact r12
  · exact r13
  · exact r20
  · exact r21
  · exact depReach_refl T 2
  · exact r23
  · exact r30
  · exact r31
  · exact r32
  · exact depReach_refl T 3

/-- **The record.**  A closed track (single `D`-class on all `n = 4` variables, no rank
certificate) with `minLen = 14 = 4*7/2`, above the previously certified `12` at this `n` and
above `n^2/2 = 8` and `tri(3) = 6`. -/
theorem record :
    M8Ring.ClosedTrack T ∧ SCCRed.OneClass T ∧ minLen T = 14 ∧ 2 * minLen T = 4 * (4 + 3) ∧
      12 < minLen T :=
  ⟨closedTrack, oneClass, T_minLen, by rw [T_minLen], by rw [T_minLen]; omega⟩

end Closed14
end Strips11

/-! ### Audit -/

#print axioms Strips11.Closed14.oneClass
#print axioms Strips11.Closed14.T_minLen
#print axioms Strips11.Closed14.closedTrack
#print axioms Strips11.Closed14.record
