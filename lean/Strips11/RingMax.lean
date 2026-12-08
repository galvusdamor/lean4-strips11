/-
  **THE CLOSED TRACK: a single directed cycle on all `n` variables with `minLen > n^2/2` AND
  `> tri(n)` at every `n = 4..8`** (swarm smw55kcow, member m8; addendum 169).

      ClosedTrack T  :=  every action is `u -> u+1` (cyclically) AND every variable is read
                         -- so the read->write digraph is exactly ONE directed n-cycle
      M8Ring.N4..N8.T_minLen :   minLen = 12, 19, 27, 34, 44   (n = 4, 5, 6, 7, 8)
      M8Ring.N4.not_ranked   :   no `rho` with `rho pre < rho eff` exists, so ACap is INAPPLICABLE
                                 (not merely weak) on a closed track
      closedTrack_not_tri, _not_halfSquare, _not_three_n, _not_four_n, _not_five_n

  Every optimum is proved TWICE: an explicit plan (upper) and an exact backward-BFS distance table
  (`rho_init`, `rho_goal`, `rho_step` by `decide`) plus a potential induction (lower) -- no search
  output enters a proof.

  The assistant reproduced 12, 19, 27, 34, 44 by its own BFS from these definitions.  **NOTE: `initS` is
  a CUSTOM state (e.g. 1011 at n = 4), not `0^n`** -- assuming `0^n` gives minLen = 1 at n = 4, which is
  why the initial state is what makes the family hard.

  CONSEQUENCES.  `12 > 10, 19 > 15, 27 > 21, 34 > 28, 44 > 36`: the family exceeds BOTH `n^2/2` and
  `tri(n)` at every `n = 4..8`.  So in a condensation reduction the per-class bounds `tri(|C|)` and
  `|C|^2/2` are FALSE; a bound for one strongly connected class must be at least `0.69 n^2`.

  A CLAIM REFUTED: the family is NOT "consistent with ~0.7 n^2".  Its ratios `minLen/n^2` are
  0.750, 0.760, 0.750, 0.694, 0.688 at n = 4..8 -- FALLING -- so the data supports `n^2/2 + Cn` with
  `C <= 1.5`, and a constant `0.7 n^2` law would in fact refute the sharp conjecture.  (The engine at
  n = 8 is still higher at 51, so this family does not displace it as the worst known.)  The `6, 12, 19,
  27, 34, 44` table is a LOWER bound on the class maximum, the instances being chosen hardest.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE CLOSED TRACK IS NOT GOVERNED BY THE ACYCLIC SHARP BOUND
  (swarm smw55kcow, member m8; direction d11).

  `ClosedTrack T` says: every action reads `u` and writes `u + 1` (cyclically) and every variable
  is read, so the read->write digraph of `T` is exactly the single directed cycle on all `n`
  variables -- the shape of the tree's `M7Ring.ringT` family (`n_A = 0`, strongly connected `D`,
  one SCC on all variables).  `M7Ring.ringT` has `minLen = n(n-1)/2 = tri(n-1)`, the acyclic sharp
  value of `ACap`.  THIS FILE SHOWS `ringT` IS FAR FROM THE CLASS MAXIMUM:

      minLen = 12, 19, 27, 34, 44   at   n = 4, 5, 6, 7, 8

  all exceeding `n^2/2` (so `tri(n-1)` and `n^2/2` both fail on the closed track), all with no
  strict action rank (`not_ranked`: `D` cyclic), no self-flip action, and a total goal at
  n = 4, 6, 7, 8.  Every value is proved twice over: an explicit plan (upper bound) and an exact
  backward-BFS distance table `rho` checked by `decide` (lower bound) -- the tables are the
  certificate, no search result is assumed.

  The witnesses were found by local search (`.scratch/rh.c`, `.scratch/hill.py` in the member's
  directory); the search itself proves nothing and is not used in any proof.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ACap

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11

namespace M8Ring

open Witness

/-- **The closed track**: every action reads `u` and writes `u + 1` (cyclically), and every
variable is read by some action.  Hence the read->write digraph is the single directed cycle
`0 -> 1 -> ... -> n-1 -> 0` on all `n` variables. -/
def ClosedTrack {n : ℕ} (T : Task (Fin n)) : Prop :=
  (∀ a ∈ T.acts, a.eff.var.val = (a.pre.var.val + 1) % n) ∧ (∀ u : Fin n, ∃ a ∈ T.acts, a.pre.var = u)

/-! ### A computable validity check

`Task.Valid` is a recursive `Prop`, which `decide` will not synthesise a `Decidable` instance for in
this file; `validB` is its `Bool` twin and `validB_eq_true_iff` is the bridge, proved once. -/

/-- The `Bool`-valued twin of `Task.Valid`. -/
def validB {n : ℕ} (T : Task (Fin n)) : State (Fin n) → List (Action (Fin n)) → Bool
  | _, [] => true
  | s, a :: t =>
      (decide (a ∈ T.acts) && decide (s.Sat a.pre)) && validB T (step s a) t

theorem validB_eq_true_iff {n : ℕ} {T : Task (Fin n)} (s : State (Fin n)) (π : List (Action (Fin n))) :
    validB T s π = true ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => exact iff_of_true rfl trivial
  | cons a t ih =>
      have hstep : validB T s (a :: t) =
          ((decide (a ∈ T.acts) && decide (s.Sat a.pre)) && validB T (step s a) t) := rfl
      rw [hstep, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        ih (step s a)]
      constructor
      · rintro ⟨⟨ha, hp⟩, ht⟩
        exact ⟨ha, hp, ht⟩
      · rintro ⟨ha, hp, ht⟩
        exact ⟨⟨ha, hp⟩, ht⟩


namespace N4

/-- **`n = 4`: the closed track reaches `12 > n^2/2 = 8 > tri(3) = 6`** (goal total). -/

def goalL : List (Lit (Fin 4)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩]


def actL : List (Action (Fin 4)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, false⟩⟩]


def initS : State (Fin 4) := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => true
  | _ => false


def T : Task (Fin 4) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }


def encv (s : State (Fin 4)) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0


theorem encv_lt (s : State (Fin 4)) : encv s < 16 := by
  have h : ∀ t : State (Fin 4), encv t < 16 := by decide
  exact h s


def enc (s : State (Fin 4)) : Fin 16 := ⟨encv s, encv_lt s⟩


/-- Exact distance from the state to the nearest goal state (`1000` if none). -/
def rho (i : Fin 16) : ℕ :=
match (i : ℕ) with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 1000
  | 4 => 8
  | 5 => 7
  | 6 => 3
  | 7 => 6
  | 8 => 10
  | 9 => 7
  | 10 => 11
  | 11 => 12
  | 12 => 9
  | 13 => 6
  | 14 => 4
  | _ => 5


theorem rho_init : rho (enc T.init) = 12 := by decide


theorem rho_goal : ∀ s : State (Fin 4), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide


theorem rho_step : ∀ (s : State (Fin 4)) (a : Action (Fin 4)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide


/-- The potential induction: `rho` drops by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 4)) (π : List (Action (Fin 4))), T.Valid s π →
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


/-- A shortest plan. -/
def plan : List (Action (Fin 4)) := [
  ⟨⟨3, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩]


theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)


theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide


theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩


theorem plan_len : plan.length = 12 := by decide


theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩


theorem T_minLen_le : minLen T ≤ 12 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h


theorem T_minLen_ge : 12 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega


theorem T_minLen : minLen T = 12 := le_antisymm T_minLen_le T_minLen_ge


/-- Every action reads `u` and writes `u + 1` (cyclically): `D` lies in the closed track. -/
theorem closedTrack_edges : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 4 := by decide


/-- Every variable is read, so `D` is the closed track on all 4 variables. -/
theorem closedTrack_reads : ∀ u : Fin 4, ∃ a ∈ actL, a.pre.var = u := by decide


/-- No action reads the variable it writes (no self-flip action). -/
theorem noSelfFlip : ∀ a ∈ actL, a.pre.var ≠ a.eff.var := by decide


theorem closedTrack_T : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact closedTrack_edges a (by simpa [T] using ha)
  · intro u
    obtain ⟨a, ha, hu⟩ := closedTrack_reads u
    exact ⟨a, by simpa [T] using ha, hu⟩


/-- **No strict action rank exists**: the closed-track actions give
    `rho 0 < rho 1 < ... < rho (n-1) < rho 0`, so `ACap.Ranked` fails for every `rho`. -/
theorem not_ranked : ¬ ∃ rho : Fin 4 → ℕ, ACap.Ranked T rho := by
  rintro ⟨rho, h⟩
  have e0 : rho 0 < rho 1 := h ⟨⟨0, false⟩, ⟨1, false⟩⟩ (by decide)
  have e1 : rho 1 < rho 2 := h ⟨⟨1, false⟩, ⟨2, true⟩⟩ (by decide)
  have e2 : rho 2 < rho 3 := h ⟨⟨2, true⟩, ⟨3, false⟩⟩ (by decide)
  have e3 : rho 3 < rho 0 := h ⟨⟨3, false⟩, ⟨0, true⟩⟩ (by decide)
  omega


end N4


namespace N5

/-- **`n = 5`: the closed track reaches `19 > n^2/2`.** -/

def goalL : List (Lit (Fin 5)) := [⟨0, false⟩, ⟨1, false⟩, ⟨3, false⟩, ⟨4, true⟩]


def actL : List (Action (Fin 5)) := [
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩]


def initS : State (Fin 5) := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => true
  | 4 => true
  | _ => false


def T : Task (Fin 5) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }


def encv (s : State (Fin 5)) : ℕ := ∑ v : Fin 5, if s v then 2 ^ (v : ℕ) else 0


theorem encv_lt (s : State (Fin 5)) : encv s < 32 := by
  have h : ∀ t : State (Fin 5), encv t < 32 := by decide
  exact h s


def enc (s : State (Fin 5)) : Fin 32 := ⟨encv s, encv_lt s⟩


/-- Exact distance from the state to the nearest goal state (`1000` if none). -/
def rho (i : Fin 32) : ℕ :=
match (i : ℕ) with
  | 0 => 4
  | 1 => 5
  | 2 => 13
  | 3 => 6
  | 4 => 15
  | 5 => 16
  | 6 => 14
  | 7 => 7
  | 8 => 3
  | 9 => 4
  | 10 => 12
  | 11 => 5
  | 12 => 2
  | 13 => 3
  | 14 => 11
  | 15 => 4
  | 16 => 0
  | 17 => 6
  | 18 => 8
  | 19 => 7
  | 20 => 0
  | 21 => 17
  | 22 => 9
  | 23 => 8
  | 24 => 2
  | 25 => 19
  | 26 => 11
  | 27 => 10
  | 28 => 1
  | 29 => 18
  | 30 => 10
  | _ => 9


theorem rho_init : rho (enc T.init) = 19 := by decide


theorem rho_goal : ∀ s : State (Fin 5), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide


theorem rho_step : ∀ (s : State (Fin 5)) (a : Action (Fin 5)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide


/-- The potential induction: `rho` drops by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 5)) (π : List (Action (Fin 5))), T.Valid s π →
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


/-- A shortest plan. -/
def plan : List (Action (Fin 5)) := [
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩]


theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)


theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide


theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩


theorem plan_len : plan.length = 19 := by decide


theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩


theorem T_minLen_le : minLen T ≤ 19 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h


theorem T_minLen_ge : 19 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega


theorem T_minLen : minLen T = 19 := le_antisymm T_minLen_le T_minLen_ge


/-- Every action reads `u` and writes `u + 1` (cyclically): `D` lies in the closed track. -/
theorem closedTrack_edges : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 5 := by decide


/-- Every variable is read, so `D` is the closed track on all 5 variables. -/
theorem closedTrack_reads : ∀ u : Fin 5, ∃ a ∈ actL, a.pre.var = u := by decide


/-- No action reads the variable it writes (no self-flip action). -/
theorem noSelfFlip : ∀ a ∈ actL, a.pre.var ≠ a.eff.var := by decide


theorem closedTrack_T : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact closedTrack_edges a (by simpa [T] using ha)
  · intro u
    obtain ⟨a, ha, hu⟩ := closedTrack_reads u
    exact ⟨a, by simpa [T] using ha, hu⟩


/-- **No strict action rank exists**: the closed-track actions give
    `rho 0 < rho 1 < ... < rho (n-1) < rho 0`, so `ACap.Ranked` fails for every `rho`. -/
theorem not_ranked : ¬ ∃ rho : Fin 5 → ℕ, ACap.Ranked T rho := by
  rintro ⟨rho, h⟩
  have e0 : rho 0 < rho 1 := h ⟨⟨0, false⟩, ⟨1, true⟩⟩ (by decide)
  have e1 : rho 1 < rho 2 := h ⟨⟨1, true⟩, ⟨2, false⟩⟩ (by decide)
  have e2 : rho 2 < rho 3 := h ⟨⟨2, false⟩, ⟨3, true⟩⟩ (by decide)
  have e3 : rho 3 < rho 4 := h ⟨⟨3, false⟩, ⟨4, false⟩⟩ (by decide)
  have e4 : rho 4 < rho 0 := h ⟨⟨4, true⟩, ⟨0, true⟩⟩ (by decide)
  omega


end N5


namespace N6

/-- **`n = 6`: the closed track reaches `27 > n^2/2 = 18`** (goal total). -/

def goalL : List (Lit (Fin 6)) := [⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, false⟩]


def actL : List (Action (Fin 6)) := [
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩]


def initS : State (Fin 6) := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => false
  | _ => false


def T : Task (Fin 6) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }


def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0


theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s


def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩


/-- Exact distance from the state to the nearest goal state (`1000` if none). -/
def rho (i : Fin 64) : ℕ :=
match (i : ℕ) with
  | 0 => 22
  | 1 => 21
  | 2 => 19
  | 3 => 20
  | 4 => 17
  | 5 => 4
  | 6 => 18
  | 7 => 19
  | 8 => 15
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 16
  | 13 => 3
  | 14 => 17
  | 15 => 18
  | 16 => 23
  | 17 => 22
  | 18 => 20
  | 19 => 21
  | 20 => 18
  | 21 => 5
  | 22 => 19
  | 23 => 20
  | 24 => 24
  | 25 => 23
  | 26 => 21
  | 27 => 22
  | 28 => 25
  | 29 => 24
  | 30 => 26
  | 31 => 27
  | 32 => 21
  | 33 => 20
  | 34 => 18
  | 35 => 19
  | 36 => 16
  | 37 => 15
  | 38 => 17
  | 39 => 18
  | 40 => 14
  | 41 => 13
  | 42 => 11
  | 43 => 12
  | 44 => 15
  | 45 => 14
  | 46 => 16
  | 47 => 17
  | 48 => 12
  | 49 => 11
  | 50 => 9
  | 51 => 10
  | 52 => 7
  | 53 => 6
  | 54 => 8
  | 55 => 9
  | 56 => 13
  | 57 => 12
  | 58 => 10
  | 59 => 11
  | 60 => 14
  | 61 => 13
  | 62 => 15
  | _ => 16


theorem rho_init : rho (enc T.init) = 27 := by decide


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


/-- A shortest plan. -/
def plan : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩]


theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)


theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide


theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩


theorem plan_len : plan.length = 27 := by decide


theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩


theorem T_minLen_le : minLen T ≤ 27 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h


theorem T_minLen_ge : 27 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega


theorem T_minLen : minLen T = 27 := le_antisymm T_minLen_le T_minLen_ge


/-- Every action reads `u` and writes `u + 1` (cyclically): `D` lies in the closed track. -/
theorem closedTrack_edges : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 6 := by decide


/-- Every variable is read, so `D` is the closed track on all 6 variables. -/
theorem closedTrack_reads : ∀ u : Fin 6, ∃ a ∈ actL, a.pre.var = u := by decide


/-- No action reads the variable it writes (no self-flip action). -/
theorem noSelfFlip : ∀ a ∈ actL, a.pre.var ≠ a.eff.var := by decide


theorem closedTrack_T : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact closedTrack_edges a (by simpa [T] using ha)
  · intro u
    obtain ⟨a, ha, hu⟩ := closedTrack_reads u
    exact ⟨a, by simpa [T] using ha, hu⟩


/-- **No strict action rank exists**: the closed-track actions give
    `rho 0 < rho 1 < ... < rho (n-1) < rho 0`, so `ACap.Ranked` fails for every `rho`. -/
theorem not_ranked : ¬ ∃ rho : Fin 6 → ℕ, ACap.Ranked T rho := by
  rintro ⟨rho, h⟩
  have e0 : rho 0 < rho 1 := h ⟨⟨0, true⟩, ⟨1, true⟩⟩ (by decide)
  have e1 : rho 1 < rho 2 := h ⟨⟨1, true⟩, ⟨2, true⟩⟩ (by decide)
  have e2 : rho 2 < rho 3 := h ⟨⟨2, false⟩, ⟨3, false⟩⟩ (by decide)
  have e3 : rho 3 < rho 4 := h ⟨⟨3, true⟩, ⟨4, true⟩⟩ (by decide)
  have e4 : rho 4 < rho 5 := h ⟨⟨4, true⟩, ⟨5, false⟩⟩ (by decide)
  have e5 : rho 5 < rho 0 := h ⟨⟨5, true⟩, ⟨0, false⟩⟩ (by decide)
  omega


end N6


namespace N7

/-- **`n = 7`: the closed track reaches `34 > n^2/2`** (goal total). -/

def goalL : List (Lit (Fin 7)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩]


def actL : List (Action (Fin 7)) := [
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩]


def initS : State (Fin 7) := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => true
  | 4 => true
  | 5 => true
  | 6 => false
  | _ => false


def T : Task (Fin 7) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }


def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0


theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s


def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩


/-- Exact distance from the state to the nearest goal state (`1000` if none). -/
def rho (i : Fin 128) : ℕ :=
match (i : ℕ) with
  | 0 => 18
  | 1 => 23
  | 2 => 17
  | 3 => 16
  | 4 => 19
  | 5 => 24
  | 6 => 26
  | 7 => 25
  | 8 => 17
  | 9 => 22
  | 10 => 16
  | 11 => 15
  | 12 => 8
  | 13 => 13
  | 14 => 15
  | 15 => 14
  | 16 => 19
  | 17 => 24
  | 18 => 18
  | 19 => 17
  | 20 => 20
  | 21 => 25
  | 22 => 27
  | 23 => 26
  | 24 => 30
  | 25 => 1000
  | 26 => 29
  | 27 => 28
  | 28 => 21
  | 29 => 26
  | 30 => 28
  | 31 => 27
  | 32 => 17
  | 33 => 22
  | 34 => 16
  | 35 => 15
  | 36 => 18
  | 37 => 23
  | 38 => 25
  | 39 => 24
  | 40 => 16
  | 41 => 21
  | 42 => 15
  | 43 => 14
  | 44 => 7
  | 45 => 12
  | 46 => 14
  | 47 => 13
  | 48 => 4
  | 49 => 23
  | 50 => 3
  | 51 => 2
  | 52 => 5
  | 53 => 24
  | 54 => 26
  | 55 => 25
  | 56 => 29
  | 57 => 34
  | 58 => 28
  | 59 => 27
  | 60 => 6
  | 61 => 25
  | 62 => 27
  | 63 => 26
  | 64 => 19
  | 65 => 20
  | 66 => 18
  | 67 => 13
  | 68 => 20
  | 69 => 21
  | 70 => 27
  | 71 => 22
  | 72 => 18
  | 73 => 19
  | 74 => 17
  | 75 => 12
  | 76 => 9
  | 77 => 10
  | 78 => 16
  | 79 => 11
  | 80 => 20
  | 81 => 21
  | 82 => 19
  | 83 => 0
  | 84 => 21
  | 85 => 22
  | 86 => 28
  | 87 => 23
  | 88 => 31
  | 89 => 32
  | 90 => 30
  | 91 => 25
  | 92 => 22
  | 93 => 23
  | 94 => 29
  | 95 => 24
  | 96 => 20
  | 97 => 21
  | 98 => 19
  | 99 => 14
  | 100 => 21
  | 101 => 22
  | 102 => 28
  | 103 => 23
  | 104 => 19
  | 105 => 20
  | 106 => 18
  | 107 => 13
  | 108 => 10
  | 109 => 11
  | 110 => 17
  | 111 => 12
  | 112 => 21
  | 113 => 22
  | 114 => 20
  | 115 => 1
  | 116 => 22
  | 117 => 23
  | 118 => 29
  | 119 => 24
  | 120 => 32
  | 121 => 33
  | 122 => 31
  | 123 => 26
  | 124 => 23
  | 125 => 24
  | 126 => 30
  | _ => 25


theorem rho_init : rho (enc T.init) = 34 := by decide


theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide


theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide


/-- The potential induction: `rho` drops by at most one per step. -/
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


/-- A shortest plan. -/
def plan : List (Action (Fin 7)) := [
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨0, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩]


theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)


theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide


theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩


theorem plan_len : plan.length = 34 := by decide


theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩


theorem T_minLen_le : minLen T ≤ 34 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h


theorem T_minLen_ge : 34 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega


theorem T_minLen : minLen T = 34 := le_antisymm T_minLen_le T_minLen_ge


/-- Every action reads `u` and writes `u + 1` (cyclically): `D` lies in the closed track. -/
theorem closedTrack_edges : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 7 := by decide


/-- Every variable is read, so `D` is the closed track on all 7 variables. -/
theorem closedTrack_reads : ∀ u : Fin 7, ∃ a ∈ actL, a.pre.var = u := by decide


/-- No action reads the variable it writes (no self-flip action). -/
theorem noSelfFlip : ∀ a ∈ actL, a.pre.var ≠ a.eff.var := by decide


theorem closedTrack_T : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact closedTrack_edges a (by simpa [T] using ha)
  · intro u
    obtain ⟨a, ha, hu⟩ := closedTrack_reads u
    exact ⟨a, by simpa [T] using ha, hu⟩


/-- **No strict action rank exists**: the closed-track actions give
    `rho 0 < rho 1 < ... < rho (n-1) < rho 0`, so `ACap.Ranked` fails for every `rho`. -/
theorem not_ranked : ¬ ∃ rho : Fin 7 → ℕ, ACap.Ranked T rho := by
  rintro ⟨rho, h⟩
  have e0 : rho 0 < rho 1 := h ⟨⟨0, true⟩, ⟨1, false⟩⟩ (by decide)
  have e1 : rho 1 < rho 2 := h ⟨⟨1, false⟩, ⟨2, false⟩⟩ (by decide)
  have e2 : rho 2 < rho 3 := h ⟨⟨2, true⟩, ⟨3, false⟩⟩ (by decide)
  have e3 : rho 3 < rho 4 := h ⟨⟨3, false⟩, ⟨4, false⟩⟩ (by decide)
  have e4 : rho 4 < rho 5 := h ⟨⟨4, false⟩, ⟨5, false⟩⟩ (by decide)
  have e5 : rho 5 < rho 6 := h ⟨⟨5, true⟩, ⟨6, true⟩⟩ (by decide)
  have e6 : rho 6 < rho 0 := h ⟨⟨6, false⟩, ⟨0, true⟩⟩ (by decide)
  omega


end N7


namespace N8

/-- **`n = 8`: the closed track reaches `44 > n^2/2 = 32 > 5n = 40`** (goal total). -/

def goalL : List (Lit (Fin 8)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, false⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩]


def actL : List (Action (Fin 8)) := [
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, false⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩]


def initS : State (Fin 8) := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => false
  | 5 => false
  | 6 => true
  | 7 => false
  | _ => false


def T : Task (Fin 8) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }


def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0


theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s


def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩


/-- Exact distance from the state to the nearest goal state (`1000` if none). -/
def rho (i : Fin 256) : ℕ :=
match (i : ℕ) with
  | 0 => 18
  | 1 => 21
  | 2 => 23
  | 3 => 22
  | 4 => 17
  | 5 => 20
  | 6 => 16
  | 7 => 15
  | 8 => 19
  | 9 => 22
  | 10 => 24
  | 11 => 23
  | 12 => 26
  | 13 => 29
  | 14 => 25
  | 15 => 24
  | 16 => 17
  | 17 => 20
  | 18 => 22
  | 19 => 21
  | 20 => 16
  | 21 => 19
  | 22 => 15
  | 23 => 14
  | 24 => 8
  | 25 => 11
  | 26 => 13
  | 27 => 12
  | 28 => 15
  | 29 => 18
  | 30 => 14
  | 31 => 13
  | 32 => 19
  | 33 => 22
  | 34 => 24
  | 35 => 23
  | 36 => 18
  | 37 => 21
  | 38 => 17
  | 39 => 16
  | 40 => 20
  | 41 => 23
  | 42 => 25
  | 43 => 24
  | 44 => 27
  | 45 => 30
  | 46 => 26
  | 47 => 25
  | 48 => 30
  | 49 => 33
  | 50 => 35
  | 51 => 34
  | 52 => 29
  | 53 => 32
  | 54 => 28
  | 55 => 27
  | 56 => 21
  | 57 => 24
  | 58 => 26
  | 59 => 25
  | 60 => 28
  | 61 => 31
  | 62 => 27
  | 63 => 26
  | 64 => 33
  | 65 => 36
  | 66 => 38
  | 67 => 37
  | 68 => 32
  | 69 => 35
  | 70 => 31
  | 71 => 30
  | 72 => 34
  | 73 => 37
  | 74 => 39
  | 75 => 38
  | 76 => 41
  | 77 => 44
  | 78 => 40
  | 79 => 39
  | 80 => 32
  | 81 => 35
  | 82 => 37
  | 83 => 36
  | 84 => 31
  | 85 => 34
  | 86 => 30
  | 87 => 29
  | 88 => 7
  | 89 => 26
  | 90 => 28
  | 91 => 27
  | 92 => 30
  | 93 => 33
  | 94 => 29
  | 95 => 28
  | 96 => 4
  | 97 => 23
  | 98 => 25
  | 99 => 24
  | 100 => 3
  | 101 => 22
  | 102 => 2
  | 103 => 1
  | 104 => 5
  | 105 => 24
  | 106 => 26
  | 107 => 25
  | 108 => 28
  | 109 => 31
  | 110 => 27
  | 111 => 26
  | 112 => 31
  | 113 => 34
  | 114 => 36
  | 115 => 35
  | 116 => 30
  | 117 => 33
  | 118 => 29
  | 119 => 28
  | 120 => 6
  | 121 => 25
  | 122 => 27
  | 123 => 26
  | 124 => 29
  | 125 => 32
  | 126 => 28
  | 127 => 27
  | 128 => 19
  | 129 => 20
  | 130 => 24
  | 131 => 21
  | 132 => 18
  | 133 => 19
  | 134 => 17
  | 135 => 14
  | 136 => 20
  | 137 => 21
  | 138 => 25
  | 139 => 22
  | 140 => 27
  | 141 => 28
  | 142 => 26
  | 143 => 23
  | 144 => 18
  | 145 => 19
  | 146 => 23
  | 147 => 20
  | 148 => 17
  | 149 => 18
  | 150 => 16
  | 151 => 13
  | 152 => 9
  | 153 => 10
  | 154 => 14
  | 155 => 11
  | 156 => 16
  | 157 => 17
  | 158 => 15
  | 159 => 12
  | 160 => 20
  | 161 => 21
  | 162 => 25
  | 163 => 22
  | 164 => 19
  | 165 => 20
  | 166 => 18
  | 167 => 15
  | 168 => 21
  | 169 => 22
  | 170 => 26
  | 171 => 23
  | 172 => 28
  | 173 => 29
  | 174 => 27
  | 175 => 24
  | 176 => 31
  | 177 => 32
  | 178 => 36
  | 179 => 33
  | 180 => 30
  | 181 => 31
  | 182 => 29
  | 183 => 26
  | 184 => 22
  | 185 => 23
  | 186 => 27
  | 187 => 24
  | 188 => 29
  | 189 => 30
  | 190 => 28
  | 191 => 25
  | 192 => 34
  | 193 => 35
  | 194 => 39
  | 195 => 36
  | 196 => 33
  | 197 => 34
  | 198 => 32
  | 199 => 29
  | 200 => 35
  | 201 => 36
  | 202 => 40
  | 203 => 37
  | 204 => 42
  | 205 => 43
  | 206 => 41
  | 207 => 38
  | 208 => 33
  | 209 => 34
  | 210 => 38
  | 211 => 35
  | 212 => 32
  | 213 => 33
  | 214 => 31
  | 215 => 28
  | 216 => 24
  | 217 => 25
  | 218 => 29
  | 219 => 26
  | 220 => 31
  | 221 => 32
  | 222 => 30
  | 223 => 27
  | 224 => 21
  | 225 => 22
  | 226 => 26
  | 227 => 23
  | 228 => 20
  | 229 => 21
  | 230 => 19
  | 231 => 0
  | 232 => 22
  | 233 => 23
  | 234 => 27
  | 235 => 24
  | 236 => 29
  | 237 => 30
  | 238 => 28
  | 239 => 25
  | 240 => 32
  | 241 => 33
  | 242 => 37
  | 243 => 34
  | 244 => 31
  | 245 => 32
  | 246 => 30
  | 247 => 27
  | 248 => 23
  | 249 => 24
  | 250 => 28
  | 251 => 25
  | 252 => 30
  | 253 => 31
  | 254 => 29
  | _ => 26


theorem rho_init : rho (enc T.init) = 44 := by decide


theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide


theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide


/-- The potential induction: `rho` drops by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π →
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


/-- A shortest plan. -/
def plan : List (Action (Fin 8)) := [
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩]


theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)


theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide


theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩


theorem plan_len : plan.length = 44 := by decide


theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩


theorem T_minLen_le : minLen T ≤ 44 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h


theorem T_minLen_ge : 44 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega


theorem T_minLen : minLen T = 44 := le_antisymm T_minLen_le T_minLen_ge


/-- Every action reads `u` and writes `u + 1` (cyclically): `D` lies in the closed track. -/
theorem closedTrack_edges : ∀ a ∈ actL, a.eff.var.val = (a.pre.var.val + 1) % 8 := by decide


/-- Every variable is read, so `D` is the closed track on all 8 variables. -/
theorem closedTrack_reads : ∀ u : Fin 8, ∃ a ∈ actL, a.pre.var = u := by decide


/-- No action reads the variable it writes (no self-flip action). -/
theorem noSelfFlip : ∀ a ∈ actL, a.pre.var ≠ a.eff.var := by decide


theorem closedTrack_T : ClosedTrack T := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact closedTrack_edges a (by simpa [T] using ha)
  · intro u
    obtain ⟨a, ha, hu⟩ := closedTrack_reads u
    exact ⟨a, by simpa [T] using ha, hu⟩


/-- **No strict action rank exists**: the closed-track actions give
    `rho 0 < rho 1 < ... < rho (n-1) < rho 0`, so `ACap.Ranked` fails for every `rho`. -/
theorem not_ranked : ¬ ∃ rho : Fin 8 → ℕ, ACap.Ranked T rho := by
  rintro ⟨rho, h⟩
  have e0 : rho 0 < rho 1 := h ⟨⟨0, true⟩, ⟨1, false⟩⟩ (by decide)
  have e1 : rho 1 < rho 2 := h ⟨⟨1, true⟩, ⟨2, false⟩⟩ (by decide)
  have e2 : rho 2 < rho 3 := h ⟨⟨2, false⟩, ⟨3, false⟩⟩ (by decide)
  have e3 : rho 3 < rho 4 := h ⟨⟨3, false⟩, ⟨4, true⟩⟩ (by decide)
  have e4 : rho 4 < rho 5 := h ⟨⟨4, false⟩, ⟨5, false⟩⟩ (by decide)
  have e5 : rho 5 < rho 6 := h ⟨⟨5, false⟩, ⟨6, true⟩⟩ (by decide)
  have e6 : rho 6 < rho 7 := h ⟨⟨6, false⟩, ⟨7, false⟩⟩ (by decide)
  have e7 : rho 7 < rho 0 := h ⟨⟨7, false⟩, ⟨0, true⟩⟩ (by decide)
  omega


end N8


/-! ### The refutations -/

/-- No `tri(n-1)` bound holds on the closed track (the acyclic sharp value of `ACap`). -/
theorem closedTrack_not_tri :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), ClosedTrack T → T.Solvable → minLen T ≤ n * (n - 1) / 2) := by
  intro h
  have h4 := h 4 N4.T N4.closedTrack_T N4.T_solvable
  rw [N4.T_minLen] at h4
  omega

/-- No `n^2/2` bound holds on the closed track. -/
theorem closedTrack_not_halfSquare :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), ClosedTrack T → T.Solvable → minLen T ≤ n ^ 2 / 2) := by
  intro h
  have h4 := h 4 N4.T N4.closedTrack_T N4.T_solvable
  rw [N4.T_minLen] at h4
  omega

/-- No `3n` bound holds on the closed track. -/
theorem closedTrack_not_three_n :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), ClosedTrack T → T.Solvable → minLen T ≤ 3 * n) := by
  intro h
  have h5 := h 5 N5.T N5.closedTrack_T N5.T_solvable
  rw [N5.T_minLen] at h5
  omega

/-- No `4n` bound holds on the closed track. -/
theorem closedTrack_not_four_n :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), ClosedTrack T → T.Solvable → minLen T ≤ 4 * n) := by
  intro h
  have h7 := h 7 N7.T N7.closedTrack_T N7.T_solvable
  rw [N7.T_minLen] at h7
  omega

/-- No `5n` bound holds on the closed track. -/
theorem closedTrack_not_five_n :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), ClosedTrack T → T.Solvable → minLen T ≤ 5 * n) := by
  intro h
  have h8 := h 8 N8.T N8.closedTrack_T N8.T_solvable
  rw [N8.T_minLen] at h8
  omega

/-- **The certified table.**  Exact closed-track optima, all `> n^2/2`, all with cyclic `D`
(no strict action rank) and no self-flip action. -/
theorem closedTrack_table :
    (∃ (T : Task (Fin 4)), ClosedTrack T ∧ T.Solvable ∧ minLen T = 12 ∧ (∀ rho, ¬ ACap.Ranked T rho)) ∧
    (∃ (T : Task (Fin 5)), ClosedTrack T ∧ T.Solvable ∧ minLen T = 19) ∧
    (∃ (T : Task (Fin 6)), ClosedTrack T ∧ T.Solvable ∧ minLen T = 27) ∧
    (∃ (T : Task (Fin 7)), ClosedTrack T ∧ T.Solvable ∧ minLen T = 34) ∧
    (∃ (T : Task (Fin 8)), ClosedTrack T ∧ T.Solvable ∧ minLen T = 44) :=
  ⟨⟨N4.T, N4.closedTrack_T, N4.T_solvable, N4.T_minLen, fun rho h => N4.not_ranked ⟨rho, h⟩⟩,
   ⟨N5.T, N5.closedTrack_T, N5.T_solvable, N5.T_minLen⟩,
   ⟨N6.T, N6.closedTrack_T, N6.T_solvable, N6.T_minLen⟩,
   ⟨N7.T, N7.closedTrack_T, N7.T_solvable, N7.T_minLen⟩,
   ⟨N8.T, N8.closedTrack_T, N8.T_solvable, N8.T_minLen⟩⟩

end M8Ring

end Strips11

#print axioms Strips11.M8Ring.N4.T_minLen
#print axioms Strips11.M8Ring.N5.T_minLen
#print axioms Strips11.M8Ring.N6.T_minLen
#print axioms Strips11.M8Ring.N7.T_minLen
#print axioms Strips11.M8Ring.N4.not_ranked
#print axioms Strips11.M8Ring.closedTrack_not_tri
#print axioms Strips11.M8Ring.closedTrack_not_halfSquare
#print axioms Strips11.M8Ring.closedTrack_not_three_n
#print axioms Strips11.M8Ring.closedTrack_not_four_n
#print axioms Strips11.M8Ring.closedTrack_not_five_n
#print axioms Strips11.M8Ring.N8.T_minLen
#print axioms Strips11.M8Ring.closedTrack_table
