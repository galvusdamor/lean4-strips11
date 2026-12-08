/-
  **`c = 1` IS FALSE, MACHINE-CHECKED**: a closed-track task (`M8Ring.ClosedTrack`, `n = 4`)
  together with a shortest plan of it in which EVERY position is written at least twice.

  This is the sharpness half of the `c2` conjecture: `ChainProfile.length_le_of_wcnt_le` turns
  `min_v wcnt pi v <= c` into `pi.length <= n*(c + n - 1)`, so the constant `c = 2` is worth
  exactly the class bound `n*(n+1)`.  The record claims `c = 1` fails because of `flipT`'s
  profile `[n+1, n, ..., 3, 2]`; that argument needs `wc L >= 2` on `flipT`, which is NOT in the
  tree (`FlipTrack`'s docstring says so).  Here instead a single concrete instance is settled
  completely: `minLen = 14` is proved by an exact distance table (`rho`, all 16 states, `decide`)
  plus a potential induction, and the exhibited shortest plan has write counts `[5,4,3,2]`.

  THE TASK (`C1Refute.T`, `n = 4`, a closed track): the flip ring `flipT 3`
    * `init = (0,1,1,1)`, `goal = (1,1,0,1)` (total);
    * edge `0 -> 1` carries the two FLIPS `(0,b) -> (1,!b)`;
    * edges `1 -> 2` and `2 -> 3` carry both COPIES;
    * the closing edge `3 -> 0` carries the monotone GATE `(3,0)->(0,0)`, `(3,0)->(0,1)`,
      `(3,1)->(0,1)`.

  RESULTS
    `C1Refute.T_minLen`      : `minLen T = 14`
    `C1Refute.plan_shortest` : the exhibited plan has length `minLen T`
    `C1Refute.plan_wcnt`     : `2 <= wcnt plan v` for every `v : Fin 4`   (`[5,4,3,2]`)
    `C1Refute.c1_false`      : the `c = 1` statement is FALSE
    `C1Refute.this_task_c2`  : the same plan does satisfy `wcnt plan v <= 2` somewhere, so this
                               instance sits exactly ON the `c2` boundary (min is 2, not 1)

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainProfile

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Strips11

namespace C1Refute

open M8Ring
open Witness

/-! ### The task -/

/-- The total goal `(1,1,0,1)`. -/
def goalL : List (Lit (Fin 4)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩]

/-- The action set: two flips on `0 -> 1`, copies on `1 -> 2` and `2 -> 3`, the gate on `3 -> 0`. -/
def actL : List (Action (Fin 4)) := [
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩]

/-- `init = (0,1,1,1)`. -/
def initS : State (Fin 4) := fun v =>
  match (v : ℕ) with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => true
  | _ => false

/-- **The witness task**: `flipT 3`, the flip ring at `n = 4` with the monotone gate. -/
def T : Task (Fin 4) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

/-! ### Encoding states as `Fin 16` -/

def encv (s : State (Fin 4)) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 4)) : encv s < 16 := by
  have h : ∀ t : State (Fin 4), encv t < 16 := by decide
  exact h s

def enc (s : State (Fin 4)) : Fin 16 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the goal state (backward BFS, all 16 states). -/
def rho (i : Fin 16) : ℕ :=
  match (i : ℕ) with
  | 0 => 9
  | 1 => 10
  | 2 => 8
  | 3 => 7
  | 4 => 4
  | 5 => 5
  | 6 => 7
  | 7 => 6
  | 8 => 2
  | 9 => 11
  | 10 => 1
  | 11 => 0
  | 12 => 3
  | 13 => 12
  | 14 => 14
  | _ => 13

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

/-! ### A shortest plan -/

/-- A shortest plan, `[5,4,3,2]` writes on positions `0,1,2,3`. -/
def plan : List (Action (Fin 4)) := [
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩]

theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)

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

/-- **`minLen` of the witness task is exactly 14.** -/
theorem T_minLen : minLen T = 14 := le_antisymm T_minLen_le T_minLen_ge

/-- The exhibited plan is a shortest plan. -/
theorem plan_shortest : plan.length = minLen T := by
  rw [plan_len, T_minLen]

/-! ### The closed-track property -/

theorem closedTrack_edges : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 4 := by decide

theorem closedTrack_reads : ∀ u : Fin 4, ∃ a ∈ actL, a.pre.var = u := by decide

/-- **The witness task is a closed track**: one directed `4`-cycle, every variable read. -/
theorem closedTrack_T : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact closedTrack_edges a (by simpa [T] using ha)
  · intro u
    obtain ⟨a, ha, hu⟩ := closedTrack_reads u
    exact ⟨a, by simpa [T] using ha, hu⟩

/-! ### Write counts of the witness plan -/

/-- The write counts of the witness plan: `[5,4,3,2]`, so every position is written at least
twice. -/
theorem plan_wcnt : ∀ v : Fin 4, 2 ≤ M7Profile.wcnt plan v := by decide

/-- The minimum write count of the witness plan is `2`: the instance sits exactly on the `c2`
boundary. -/
theorem plan_wcnt_two : ∃ v : Fin 4, M7Profile.wcnt plan v ≤ 2 := by decide

/-! ### The refutation -/

/-- **`c1`**: in every shortest plan of every solvable closed track, some position is written at
most once.  (The `c = 1` instance of the per-position statement that `ChainProfile` needs.) -/
def C1 : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))),
    ClosedTrack T → T.Solvable → T.Solves π → π.length = minLen T →
      ∃ v : Fin n, M7Profile.wcnt π v ≤ 1

/-- **`c = 1` is FALSE**, with a concrete, fully machine-checked witness: the closed-track task
`C1Refute.T` (`n = 4`, the flip ring with one gate) has `minLen = 14`, and its shortest plan
exhibited above writes every position at least twice. -/
theorem c1_false : ¬ C1 := by
  intro h
  obtain ⟨v, hv⟩ := h 4 T plan closedTrack_T T_solvable plan_solves plan_shortest
  have h2 := plan_wcnt v
  omega

end C1Refute

end Strips11

#print axioms Strips11.C1Refute.c1_false
#print axioms Strips11.C1Refute.T_minLen
#print axioms Strips11.C1Refute.closedTrack_T
#print axioms Strips11.C1Refute.plan_wcnt
