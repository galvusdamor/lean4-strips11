/-
  THE PER-VARIABLE WRITE PROFILE IS NOT CONSTANTLY BOUNDED ON THE GENERAL
  SINGLE-`D`-SCC CLASS: `Path6` forces at least FIVE writes of EVERY variable.

  WHY THIS MATTERS.  The frontier object of `ShortRunBound` (HANDOFF addendum 244/245, the
  reduction `SCCReduction.polyPlans_iff_shortRunBound`) is the per-position write profile
  `wcnt π v`.  Direction 5 of the standing brief asks for a class `C` and a constant `C₀` with

      ∀ T ∈ C, ∃ shortest π, min_v wcnt π v ≤ C₀ ,

  In the closed-track case that converts to a length bound through the one-sided Lipschitz law
  `ChainProfile` plus `SharpChain.length_le_sharp_at`; in general a profile bound alone is *not*
  enough (the profile is a partition of the length, `sum_wcnt` below), so the conversion needs the
  two-sided control of direction 9 as well.  This file proves the statement itself is FALSE on the
  general single-`D`-SCC class, already at `n = 6`: on the
  certified long-path instance `Path6.T` (`minLen = 39`, `Path6.T_minLen`), EVERY plan that solves
  the task writes EVERY ONE of its six variables at least 5 times.  So no `C₀ ≤ 4` works, and in
  particular no `C₀` survives without a class restriction.

  HOW IT IS PROVED.  Not by search.  For each variable `v` a table `mw v : Fin 64 → ℕ` is the
  exact minimum number of writes of `v` over all plans from that state to a goal state (computed
  outside Lean by a backwards `0-1` shortest-path pass, and checked HERE by two `decide` tests:
  `mw_goal` on the 64 goal states, and the Bellman inequality `mw_step` on all 64 · 144 pairs).
  The general schema `wcnt_ge_of_pot` then turns any such table into a lower bound valid on EVERY
  plan: `f s ≤ f (run s π) + wcnt π v`.  At `Path6.T.init`, `mw v` is `6, 5, 10, 6, 7, 5` for
  `v = 0..5` (`mw_init`), hence the bound.

  SCOPE, STATED SO IT CANNOT BE OVERREAD.
  * This is a NEGATIVE.  It refutes a proposed *shape* of class bound (constant profile), not
    `PolyPlans`; it says nothing for or against `PolyPlans`.
  * The write profile of a shortest plan can therefore be `Θ(n)` on a family (`Path6` at `n = 6`
    has `39 = minLen` and the forced profile is `5`; the continuation `Path7`/`Path8` is
    computation only, recorded in the member's report, not here).
  * It does not touch `ClosedTrack`: every closed-track licence at `n ≤ 7` has a position written
    at most twice (`c2`, computation, HANDOFF addendum 251), so the constant-profile statement is
    a *class-specific* fact, not a general one.  This file is the separation.
  * `Path6.T` is machine-checked single-`D`-SCC here (`ProfBound.singleDSCC_Path6`), and the `D`
    used is the record's own (`dedge_iff_depReach`/`singleDSCC_iff` against `ACap.DepReach`), so the
    negative lands inside the class the reduction actually asks about.

  Axioms: exactly `[propext, Classical.choice, Quot.sound]`, checked at the end of the file.
-/
import Strips11.Path6
import Strips11.Path7
import Strips11.ChainProfile
import Strips11.ACap

set_option maxRecDepth 4000000
set_option maxHeartbeats 16000000

namespace Strips11
namespace ProfBound

open Strips11.Witness

/-- The action type at `Fin 6` is finite (same local instance as `Strips11.Path6`). -/
local instance instF6 : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The action type at `Fin 7` is finite. -/
local instance instF7 : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-! ### §1  The general schema: a Bellman table bounds the writes of one variable -/

/-- `M7Profile.wcnt` on the empty plan. -/
theorem wcnt_nil {n : ℕ} (v : Fin n) : M7Profile.wcnt ([] : List (Action (Fin n))) v = 0 := rfl

/-- `M7Profile.wcnt` on a cons, in the form the induction wants. -/
theorem wcnt_cons {n : ℕ} (a : Action (Fin n)) (t : List (Action (Fin n))) (v : Fin n) :
    M7Profile.wcnt (a :: t) v
      = (if a.eff.var = v then 1 else 0) + M7Profile.wcnt t v := by
  by_cases h : a.eff.var = v
  · have hb : writesB v a = true := by simp [writesB, h]
    simp [M7Profile.wcnt, hb, h]
    omega
  · have hb : writesB v a = false := by
      simp only [writesB, beq_eq_false_iff_ne, ne_eq]
      exact h
    simp [M7Profile.wcnt, hb, h]
    try omega

/-- **The schema.**  Let `f` vanish on goals and satisfy the one-step Bellman inequality
`f s ≤ f (step s a) + [a writes v]` at every applicable action.  Then `f` at the start bounds
the number of writes of `v` in every plan from there to a goal. -/
theorem wcnt_ge_of_pot {n : ℕ} {T : Task (Fin n)} {v : Fin n} {f : State (Fin n) → ℕ}
    (hstep : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → s.Sat a.pre →
      f s ≤ f (step s a) + (if a.eff.var = v then 1 else 0)) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), T.Valid s π →
      f s ≤ f (run s π) + M7Profile.wcnt π v := by
  intro π
  induction π with
  | nil =>
      intro s _
      have hrun : run s ([] : List (Action (Fin n))) = s := rfl
      rw [hrun, wcnt_nil, Nat.add_zero]
  | cons a t ih =>
      intro s hv
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : f s ≤ f (step s a) + (if a.eff.var = v then 1 else 0) := hstep s a ha hp
      have h2 : f (step s a) ≤ f (run (step s a) t) + M7Profile.wcnt t v := ih (step s a) ht
      have h3 : M7Profile.wcnt (a :: t) v
          = (if a.eff.var = v then 1 else 0) + M7Profile.wcnt t v := wcnt_cons a t v
      have h4 : run s (a :: t) = run (step s a) t := rfl
      rw [h3, h4]
      omega

/-! ### §2  The six tables (exact minimum number of writes of `v` to a goal state) -/

def mw (v : Fin 6) (i : Fin 64) : ℕ :=
  match (v : ℕ), (i : ℕ) with
  | 0, 0 => 6
  | 0, 1 => 5
  | 0, 2 => 2
  | 0, 3 => 1
  | 0, 4 => 2
  | 0, 5 => 1
  | 0, 6 => 2
  | 0, 7 => 1
  | 0, 8 => 4
  | 0, 9 => 3
  | 0, 10 => 2
  | 0, 11 => 3
  | 0, 12 => 2
  | 0, 13 => 3
  | 0, 14 => 2
  | 0, 15 => 3
  | 0, 16 => 4
  | 0, 17 => 5
  | 0, 18 => 0
  | 0, 19 => 1
  | 0, 20 => 4
  | 0, 21 => 5
  | 0, 22 => 4
  | 0, 23 => 5
  | 0, 24 => 4
  | 0, 25 => 3
  | 0, 26 => 0
  | 0, 27 => 3
  | 0, 28 => 4
  | 0, 29 => 3
  | 0, 30 => 4
  | 0, 31 => 5
  | 0, 32 => 4
  | 0, 33 => 0
  | 0, 34 => 4
  | 0, 35 => 0
  | 0, 36 => 4
  | 0, 37 => 0
  | 0, 38 => 4
  | 0, 39 => 0
  | 0, 40 => 4
  | 0, 41 => 3
  | 0, 42 => 4
  | 0, 43 => 3
  | 0, 44 => 4
  | 0, 45 => 3
  | 0, 46 => 4
  | 0, 47 => 3
  | 0, 48 => 4
  | 0, 49 => 0
  | 0, 50 => 0
  | 0, 51 => 0
  | 0, 52 => 4
  | 0, 53 => 0
  | 0, 54 => 4
  | 0, 55 => 0
  | 0, 56 => 4
  | 0, 57 => 3
  | 0, 58 => 0
  | 0, 59 => 3
  | 0, 60 => 4
  | 0, 61 => 3
  | 0, 62 => 4
  | 0, 63 => 5
  | 1, 0 => 5
  | 1, 1 => 5
  | 1, 2 => 0
  | 1, 3 => 0
  | 1, 4 => 1
  | 1, 5 => 1
  | 1, 6 => 0
  | 1, 7 => 0
  | 1, 8 => 1
  | 1, 9 => 1
  | 1, 10 => 0
  | 1, 11 => 0
  | 1, 12 => 1
  | 1, 13 => 1
  | 1, 14 => 0
  | 1, 15 => 0
  | 1, 16 => 5
  | 1, 17 => 5
  | 1, 18 => 0
  | 1, 19 => 0
  | 1, 20 => 5
  | 1, 21 => 5
  | 1, 22 => 4
  | 1, 23 => 4
  | 1, 24 => 1
  | 1, 25 => 1
  | 1, 26 => 0
  | 1, 27 => 0
  | 1, 28 => 1
  | 1, 29 => 1
  | 1, 30 => 4
  | 1, 31 => 4
  | 1, 32 => 3
  | 1, 33 => 1
  | 1, 34 => 2
  | 1, 35 => 0
  | 1, 36 => 3
  | 1, 37 => 1
  | 1, 38 => 2
  | 1, 39 => 0
  | 1, 40 => 1
  | 1, 41 => 1
  | 1, 42 => 2
  | 1, 43 => 0
  | 1, 44 => 1
  | 1, 45 => 1
  | 1, 46 => 2
  | 1, 47 => 0
  | 1, 48 => 3
  | 1, 49 => 1
  | 1, 50 => 0
  | 1, 51 => 0
  | 1, 52 => 3
  | 1, 53 => 1
  | 1, 54 => 4
  | 1, 55 => 2
  | 1, 56 => 1
  | 1, 57 => 1
  | 1, 58 => 0
  | 1, 59 => 0
  | 1, 60 => 1
  | 1, 61 => 1
  | 1, 62 => 4
  | 1, 63 => 4
  | 2, 0 => 10
  | 2, 1 => 10
  | 2, 2 => 0
  | 2, 3 => 0
  | 2, 4 => 1
  | 2, 5 => 1
  | 2, 6 => 1
  | 2, 7 => 1
  | 2, 8 => 4
  | 2, 9 => 4
  | 2, 10 => 0
  | 2, 11 => 2
  | 2, 12 => 1
  | 2, 13 => 1
  | 2, 14 => 1
  | 2, 15 => 1
  | 2, 16 => 10
  | 2, 17 => 10
  | 2, 18 => 0
  | 2, 19 => 0
  | 2, 20 => 9
  | 2, 21 => 9
  | 2, 22 => 9
  | 2, 23 => 9
  | 2, 24 => 4
  | 2, 25 => 4
  | 2, 26 => 0
  | 2, 27 => 2
  | 2, 28 => 5
  | 2, 29 => 5
  | 2, 30 => 9
  | 2, 31 => 9
  | 2, 32 => 8
  | 2, 33 => 2
  | 2, 34 => 6
  | 2, 35 => 0
  | 2, 36 => 7
  | 2, 37 => 1
  | 2, 38 => 7
  | 2, 39 => 1
  | 2, 40 => 6
  | 2, 41 => 4
  | 2, 42 => 6
  | 2, 43 => 2
  | 2, 44 => 5
  | 2, 45 => 3
  | 2, 46 => 7
  | 2, 47 => 3
  | 2, 48 => 8
  | 2, 49 => 2
  | 2, 50 => 0
  | 2, 51 => 0
  | 2, 52 => 9
  | 2, 53 => 3
  | 2, 54 => 9
  | 2, 55 => 3
  | 2, 56 => 4
  | 2, 57 => 4
  | 2, 58 => 0
  | 2, 59 => 2
  | 2, 60 => 5
  | 2, 61 => 5
  | 2, 62 => 9
  | 2, 63 => 9
  | 3, 0 => 6
  | 3, 1 => 6
  | 3, 2 => 2
  | 3, 3 => 2
  | 3, 4 => 2
  | 3, 5 => 2
  | 3, 6 => 2
  | 3, 7 => 2
  | 3, 8 => 3
  | 3, 9 => 3
  | 3, 10 => 3
  | 3, 11 => 3
  | 3, 12 => 3
  | 3, 13 => 3
  | 3, 14 => 3
  | 3, 15 => 3
  | 3, 16 => 6
  | 3, 17 => 6
  | 3, 18 => 2
  | 3, 19 => 2
  | 3, 20 => 6
  | 3, 21 => 6
  | 3, 22 => 6
  | 3, 23 => 6
  | 3, 24 => 3
  | 3, 25 => 3
  | 3, 26 => 1
  | 3, 27 => 3
  | 3, 28 => 3
  | 3, 29 => 3
  | 3, 30 => 5
  | 3, 31 => 5
  | 3, 32 => 4
  | 3, 33 => 0
  | 3, 34 => 4
  | 3, 35 => 0
  | 3, 36 => 4
  | 3, 37 => 0
  | 3, 38 => 4
  | 3, 39 => 0
  | 3, 40 => 3
  | 3, 41 => 3
  | 3, 42 => 3
  | 3, 43 => 3
  | 3, 44 => 3
  | 3, 45 => 3
  | 3, 46 => 3
  | 3, 47 => 3
  | 3, 48 => 4
  | 3, 49 => 0
  | 3, 50 => 0
  | 3, 51 => 0
  | 3, 52 => 4
  | 3, 53 => 0
  | 3, 54 => 4
  | 3, 55 => 0
  | 3, 56 => 3
  | 3, 57 => 3
  | 3, 58 => 1
  | 3, 59 => 3
  | 3, 60 => 3
  | 3, 61 => 3
  | 3, 62 => 5
  | 3, 63 => 5
  | 4, 0 => 7
  | 4, 1 => 7
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 1
  | 4, 5 => 1
  | 4, 6 => 1
  | 4, 7 => 1
  | 4, 8 => 3
  | 4, 9 => 3
  | 4, 10 => 1
  | 4, 11 => 1
  | 4, 12 => 1
  | 4, 13 => 1
  | 4, 14 => 1
  | 4, 15 => 1
  | 4, 16 => 6
  | 4, 17 => 6
  | 4, 18 => 0
  | 4, 19 => 0
  | 4, 20 => 6
  | 4, 21 => 6
  | 4, 22 => 6
  | 4, 23 => 6
  | 4, 24 => 4
  | 4, 25 => 4
  | 4, 26 => 0
  | 4, 27 => 2
  | 4, 28 => 4
  | 4, 29 => 4
  | 4, 30 => 6
  | 4, 31 => 6
  | 4, 32 => 5
  | 4, 33 => 1
  | 4, 34 => 5
  | 4, 35 => 1
  | 4, 36 => 5
  | 4, 37 => 1
  | 4, 38 => 5
  | 4, 39 => 1
  | 4, 40 => 5
  | 4, 41 => 3
  | 4, 42 => 5
  | 4, 43 => 3
  | 4, 44 => 5
  | 4, 45 => 3
  | 4, 46 => 5
  | 4, 47 => 3
  | 4, 48 => 6
  | 4, 49 => 2
  | 4, 50 => 0
  | 4, 51 => 0
  | 4, 52 => 6
  | 4, 53 => 2
  | 4, 54 => 6
  | 4, 55 => 2
  | 4, 56 => 4
  | 4, 57 => 4
  | 4, 58 => 0
  | 4, 59 => 2
  | 4, 60 => 4
  | 4, 61 => 4
  | 4, 62 => 6
  | 4, 63 => 6
  | 5, 0 => 5
  | 5, 1 => 5
  | 5, 2 => 1
  | 5, 3 => 1
  | 5, 4 => 1
  | 5, 5 => 1
  | 5, 6 => 1
  | 5, 7 => 1
  | 5, 8 => 3
  | 5, 9 => 3
  | 5, 10 => 1
  | 5, 11 => 1
  | 5, 12 => 1
  | 5, 13 => 1
  | 5, 14 => 1
  | 5, 15 => 1
  | 5, 16 => 5
  | 5, 17 => 5
  | 5, 18 => 1
  | 5, 19 => 1
  | 5, 20 => 5
  | 5, 21 => 5
  | 5, 22 => 5
  | 5, 23 => 5
  | 5, 24 => 3
  | 5, 25 => 3
  | 5, 26 => 1
  | 5, 27 => 1
  | 5, 28 => 3
  | 5, 29 => 3
  | 5, 30 => 5
  | 5, 31 => 5
  | 5, 32 => 4
  | 5, 33 => 0
  | 5, 34 => 4
  | 5, 35 => 0
  | 5, 36 => 4
  | 5, 37 => 0
  | 5, 38 => 4
  | 5, 39 => 0
  | 5, 40 => 4
  | 5, 41 => 2
  | 5, 42 => 4
  | 5, 43 => 2
  | 5, 44 => 4
  | 5, 45 => 2
  | 5, 46 => 4
  | 5, 47 => 2
  | 5, 48 => 4
  | 5, 49 => 0
  | 5, 50 => 0
  | 5, 51 => 0
  | 5, 52 => 4
  | 5, 53 => 0
  | 5, 54 => 4
  | 5, 55 => 0
  | 5, 56 => 4
  | 5, 57 => 2
  | 5, 58 => 0
  | 5, 59 => 2
  | 5, 60 => 4
  | 5, 61 => 2
  | 5, 62 => 4
  | 5, 63 => 4
  | _, _ => 999

/-! ### §3  The two `decide` checks that make the tables certificates -/

/-- `mw v` is `0` on every goal state: nothing more needs to be written. -/
theorem mw_goal :
    ∀ (v : Fin 6) (s : State (Fin 6)), (∀ l ∈ Path6.T.goal, s.Sat l) → mw v (Path6.enc s) = 0 := by
  decide

/-- The Bellman inequality, on **all** states and **all** actions of `Path6`. -/
theorem mw_step :
    ∀ (v : Fin 6) (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ Path6.actL → s.Sat a.pre →
      mw v (Path6.enc s) ≤ mw v (Path6.enc (step s a)) + (if a.eff.var = v then 1 else 0) := by
  decide

/-- At the initial state the tables read `6, 5, 10, 6, 7, 5`. -/
theorem mw_init : ∀ v : Fin 6, 5 ≤ mw v (Path6.enc Path6.T.init) := by
  decide

/-- The exact initial values, for the record. -/
theorem mw_init_eq :
    (mw 0 (Path6.enc Path6.T.init), mw 1 (Path6.enc Path6.T.init), mw 2 (Path6.enc Path6.T.init),
      mw 3 (Path6.enc Path6.T.init), mw 4 (Path6.enc Path6.T.init), mw 5 (Path6.enc Path6.T.init))
      = (6, 5, 10, 6, 7, 5) := by
  decide

/-! ### §4  The negative -/

/-- **Every plan that solves `Path6` writes every variable at least five times.** -/
theorem wcnt_ge_five (π : List (Action (Fin 6))) (h : Path6.T.Solves π) (v : Fin 6) :
    5 ≤ M7Profile.wcnt π v := by
  have hmain := wcnt_ge_of_pot (T := Path6.T) (v := v) (f := fun s => mw v (Path6.enc s))
    (fun s a ha hp => mw_step v s a (by simpa [Path6.T] using ha) hp) π Path6.T.init h.1
  have h0 : mw v (Path6.enc (run Path6.T.init π)) = 0 := mw_goal v _ h.2
  have h5 : 5 ≤ mw v (Path6.enc Path6.T.init) := mw_init v
  omega

/-- The profiles of *all* solving plans are dominated by `5` coordinatewise. -/
theorem profile_lower_bound :
    ∀ (π : List (Action (Fin 6))), Path6.T.Solves π → ∀ v : Fin 6, 5 ≤ M7Profile.wcnt π v :=
  wcnt_ge_five

/-- **The constant-profile statement is false on the general class, at `n = 6`.**  There is no
constant `C ≤ 4` such that every solvable `6`-variable task has a *solving* plan with a variable
written at most `C` times — let alone a shortest one. -/
theorem no_constant_profile (C : ℕ) (hC : C ≤ 4) :
    ¬ ∃ π : List (Action (Fin 6)), Path6.T.Solves π ∧ ∃ v : Fin 6, M7Profile.wcnt π v ≤ C := by
  rintro ⟨π, hπ, v, hv⟩
  have := wcnt_ge_five π hπ v
  omega

/-- The same statement in the "shortest plan" form used by direction 5. -/
theorem no_shortest_plan_cheap (C : ℕ) (hC : C ≤ 4) :
    ¬ ∃ π : List (Action (Fin 6)),
        Path6.T.Solves π ∧ π.length = minLen Path6.T ∧ ∃ v : Fin 6, M7Profile.wcnt π v ≤ C := by
  rintro ⟨π, hπ, -, v, hv⟩
  have := wcnt_ge_five π hπ v
  omega

/-! ### §5  `Path6` is a single-`D`-SCC task -/

/-- One edge of the effect graph `D`: some action reads `u` and writes `w`. -/
def DEdge {n : ℕ} (T : Task (Fin n)) (u w : Fin n) : Prop :=
  ∃ a ∈ T.acts, a.pre.var = u ∧ a.eff.var = w

/-- Reachability in the effect graph. -/
def DReach {n : ℕ} (T : Task (Fin n)) (u w : Fin n) : Prop :=
  Relation.ReflTransGen (DEdge T) u w

/-- `D` is one strongly connected component on all variables. -/
def SingleDSCC {n : ℕ} (T : Task (Fin n)) : Prop := ∀ u w : Fin n, DReach T u w

/-- `DReach` is the record's own `ACap.DepReach`: `DEdge` and `ACap.Dep` are the same relation
(`∃ a ∈ T.acts, a.pre.var = u ∧ a.eff.var = v`), so the `D` used here is the tree's `D`. -/
theorem dreach_iff_depReach {n : ℕ} {T : Task (Fin n)} {u w : Fin n} :
    DReach T u w ↔ ACap.DepReach T u w := Iff.rfl

/-- `SingleDSCC` says exactly that the tree's `D` is one strongly connected component. -/
theorem singleDSCC_iff {n : ℕ} {T : Task (Fin n)} :
    SingleDSCC T ↔ ∀ u w : Fin n, ACap.DepReach T u w := Iff.rfl

/-- Build a `D`-edge from an explicit action of `Path6`. -/
theorem dedge_intro (pre eff : Lit (Fin 6)) (ha : (⟨pre, eff⟩ : Action (Fin 6)) ∈ Path6.actL) :
    DEdge Path6.T pre.var eff.var :=
  ⟨⟨pre, eff⟩, by simpa [Path6.T] using ha, rfl, rfl⟩

/-- The `D`-edges used in the reachability certificate. -/
theorem edge_1_0 : DEdge Path6.T 1 0 :=
  dedge_intro ⟨⟨1, by decide⟩, false⟩ ⟨⟨0, by decide⟩, false⟩ (by decide)
theorem edge_2_0 : DEdge Path6.T 2 0 :=
  dedge_intro ⟨⟨2, by decide⟩, true⟩ ⟨⟨0, by decide⟩, false⟩ (by decide)
theorem edge_3_0 : DEdge Path6.T 3 0 :=
  dedge_intro ⟨⟨3, by decide⟩, false⟩ ⟨⟨0, by decide⟩, false⟩ (by decide)
theorem edge_4_2 : DEdge Path6.T 4 2 :=
  dedge_intro ⟨⟨4, by decide⟩, false⟩ ⟨⟨2, by decide⟩, false⟩ (by decide)
theorem edge_5_0 : DEdge Path6.T 5 0 :=
  dedge_intro ⟨⟨5, by decide⟩, false⟩ ⟨⟨0, by decide⟩, true⟩ (by decide)
theorem edge_0_3 : DEdge Path6.T 0 3 :=
  dedge_intro ⟨⟨0, by decide⟩, false⟩ ⟨⟨3, by decide⟩, false⟩ (by decide)
theorem edge_3_1 : DEdge Path6.T 3 1 :=
  dedge_intro ⟨⟨3, by decide⟩, false⟩ ⟨⟨1, by decide⟩, false⟩ (by decide)
theorem edge_0_4 : DEdge Path6.T 0 4 :=
  dedge_intro ⟨⟨0, by decide⟩, true⟩ ⟨⟨4, by decide⟩, true⟩ (by decide)
theorem edge_3_5 : DEdge Path6.T 3 5 :=
  dedge_intro ⟨⟨3, by decide⟩, true⟩ ⟨⟨5, by decide⟩, true⟩ (by decide)

theorem dreach_of_edge {n : ℕ} {T : Task (Fin n)} {u w : Fin n} (h : DEdge T u w) :
    DReach T u w := Relation.ReflTransGen.single h

theorem dreach_trans {n : ℕ} {T : Task (Fin n)} {u v w : Fin n}
    (h1 : DReach T u v) (h2 : DReach T v w) : DReach T u w := h1.trans h2

/-- Every variable reaches `0`. -/
theorem reach_to_zero : ∀ u : Fin 6, DReach Path6.T u 0
  | 0 => Relation.ReflTransGen.refl
  | 1 => dreach_of_edge edge_1_0
  | 2 => dreach_of_edge edge_2_0
  | 3 => dreach_of_edge edge_3_0
  | 4 => dreach_trans (dreach_of_edge edge_4_2) (dreach_of_edge edge_2_0)
  | 5 => dreach_of_edge edge_5_0

/-- `0` reaches every variable. -/
theorem reach_from_zero : ∀ w : Fin 6, DReach Path6.T 0 w
  | 0 => Relation.ReflTransGen.refl
  | 1 => dreach_trans (dreach_of_edge edge_0_3) (dreach_of_edge edge_3_1)
  | 2 => dreach_trans (dreach_of_edge edge_0_4) (dreach_of_edge edge_4_2)
  | 3 => dreach_of_edge edge_0_3
  | 4 => dreach_of_edge edge_0_4
  | 5 => dreach_trans (dreach_of_edge edge_0_3) (dreach_of_edge edge_3_5)

/-- **`Path6.T` is single-`D`-SCC.** -/
theorem singleDSCC_Path6 : SingleDSCC Path6.T :=
  fun u w => dreach_trans (reach_to_zero u) (reach_from_zero w)

/-- **The headline, in the form a class bound would have to refute.**  There is no constant
`C₀ ≤ 4` for which every solvable single-`D`-SCC task on six variables has a shortest plan with
some variable written at most `C₀` times. -/
theorem no_uniform_profile_constant (C : ℕ) (hC : C ≤ 4) :
    ¬ ∀ (T : Task (Fin 6)), SingleDSCC T → T.Solvable →
        ∃ π : List (Action (Fin 6)),
          T.Solves π ∧ π.length = minLen T ∧ ∃ v : Fin 6, M7Profile.wcnt π v ≤ C := by
  intro h
  have hT := h Path6.T singleDSCC_Path6 Path6.T_solvable
  exact no_shortest_plan_cheap C hC hT

/-! ### §6  Two general bookkeeping facts about the profile -/

/-- **The profile is a partition of the plan length**: the write counts of a plan over all
variables sum to the plan's length.  Note what this does and does not give: the profile of a plan is
a splitting of `|π|` into `n` parts, so `|π|` is bounded by `n` times the profile's *maximum*, and a
bound on the *minimum* alone bounds nothing — that is why the profile route needs the Lipschitz law
(two-sided control) and not just `min_v wcnt π v ≤ C`. -/
theorem sum_wcnt {n : ℕ} (π : List (Action (Fin n))) :
    (∑ v : Fin n, M7Profile.wcnt π v) = π.length := by
  induction π with
  | nil => simp [M7Profile.wcnt]
  | cons a t ih =>
      have h2 : ∀ v : Fin n, M7Profile.wcnt (a :: t) v
          = (if a.eff.var = v then (1 : ℕ) else 0) + M7Profile.wcnt t v :=
        fun v => wcnt_cons a t v
      have h1 : (∑ v : Fin n, (if a.eff.var = v then (1 : ℕ) else 0)) = 1 := by simp
      have hsum : (∑ v : Fin n, M7Profile.wcnt (a :: t) v)
          = (∑ v : Fin n,
              ((if a.eff.var = v then (1 : ℕ) else 0) + M7Profile.wcnt t v)) :=
        Finset.sum_congr rfl (fun v _ => h2 v)
      rw [hsum, Finset.sum_add_distrib, ih, List.length_cons, h1]
      omega

/-- The non-vacuous form of the negative: `Path6.T` is solvable and yet no solving plan has a
variable written at most `C` times, for any `C ≤ 4`. -/
theorem Path6_witness (C : ℕ) (hC : C ≤ 4) :
    Path6.T.Solvable ∧
      ¬ ∃ π : List (Action (Fin 6)), Path6.T.Solves π ∧ ∃ v : Fin 6, M7Profile.wcnt π v ≤ C :=
  ⟨Path6.T_solvable, no_constant_profile C hC⟩



/-! ### Axiom audit -/

#print axioms Strips11.ProfBound.wcnt_ge_of_pot
#print axioms Strips11.ProfBound.wcnt_cons
#print axioms Strips11.ProfBound.mw_goal
#print axioms Strips11.ProfBound.mw_step
#print axioms Strips11.ProfBound.mw_init
#print axioms Strips11.ProfBound.mw_init_eq
#print axioms Strips11.ProfBound.wcnt_ge_five
#print axioms Strips11.ProfBound.no_constant_profile
#print axioms Strips11.ProfBound.no_shortest_plan_cheap
#print axioms Strips11.ProfBound.singleDSCC_Path6
#print axioms Strips11.ProfBound.no_uniform_profile_constant
#print axioms Strips11.ProfBound.sum_wcnt
#print axioms Strips11.ProfBound.Path6_witness


/-! ### §7  The same negative inside the canonical regime: `Path7` (`n = 7`) -/

/-- **`Path7` is in the canonical regime.** -/
theorem noSelf_Path7 : ∀ a ∈ Path7.actL, a.pre.var ≠ a.eff.var := by decide

theorem totalGoal_Path7 : Path7.T.goal.card = 7 := by decide

theorem init_Path7 : Path7.T.init = fun _ => false := rfl

def mw7 (v : Fin 7) (i : Fin 128) : ℕ :=
  match (v : ℕ), (i : ℕ) with
  | 0, 0 => 6
  | 0, 1 => 5
  | 0, 2 => 2
  | 0, 3 => 1
  | 0, 4 => 999
  | 0, 5 => 5
  | 0, 6 => 999
  | 0, 7 => 1
  | 0, 8 => 2
  | 0, 9 => 1
  | 0, 10 => 2
  | 0, 11 => 1
  | 0, 12 => 999
  | 0, 13 => 1
  | 0, 14 => 999
  | 0, 15 => 1
  | 0, 16 => 6
  | 0, 17 => 5
  | 0, 18 => 2
  | 0, 19 => 1
  | 0, 20 => 4
  | 0, 21 => 5
  | 0, 22 => 2
  | 0, 23 => 1
  | 0, 24 => 2
  | 0, 25 => 3
  | 0, 26 => 2
  | 0, 27 => 1
  | 0, 28 => 4
  | 0, 29 => 3
  | 0, 30 => 2
  | 0, 31 => 1
  | 0, 32 => 2
  | 0, 33 => 5
  | 0, 34 => 2
  | 0, 35 => 1
  | 0, 36 => 999
  | 0, 37 => 5
  | 0, 38 => 999
  | 0, 39 => 1
  | 0, 40 => 2
  | 0, 41 => 1
  | 0, 42 => 2
  | 0, 43 => 1
  | 0, 44 => 999
  | 0, 45 => 1
  | 0, 46 => 999
  | 0, 47 => 1
  | 0, 48 => 2
  | 0, 49 => 5
  | 0, 50 => 2
  | 0, 51 => 1
  | 0, 52 => 4
  | 0, 53 => 5
  | 0, 54 => 2
  | 0, 55 => 1
  | 0, 56 => 2
  | 0, 57 => 3
  | 0, 58 => 2
  | 0, 59 => 1
  | 0, 60 => 4
  | 0, 61 => 3
  | 0, 62 => 2
  | 0, 63 => 1
  | 0, 64 => 2
  | 0, 65 => 1
  | 0, 66 => 2
  | 0, 67 => 1
  | 0, 68 => 999
  | 0, 69 => 1
  | 0, 70 => 999
  | 0, 71 => 1
  | 0, 72 => 2
  | 0, 73 => 1
  | 0, 74 => 2
  | 0, 75 => 1
  | 0, 76 => 999
  | 0, 77 => 1
  | 0, 78 => 999
  | 0, 79 => 1
  | 0, 80 => 2
  | 0, 81 => 1
  | 0, 82 => 2
  | 0, 83 => 1
  | 0, 84 => 0
  | 0, 85 => 1
  | 0, 86 => 0
  | 0, 87 => 1
  | 0, 88 => 2
  | 0, 89 => 3
  | 0, 90 => 2
  | 0, 91 => 3
  | 0, 92 => 4
  | 0, 93 => 3
  | 0, 94 => 4
  | 0, 95 => 3
  | 0, 96 => 2
  | 0, 97 => 5
  | 0, 98 => 2
  | 0, 99 => 5
  | 0, 100 => 999
  | 0, 101 => 5
  | 0, 102 => 999
  | 0, 103 => 5
  | 0, 104 => 2
  | 0, 105 => 1
  | 0, 106 => 2
  | 0, 107 => 5
  | 0, 108 => 999
  | 0, 109 => 1
  | 0, 110 => 999
  | 0, 111 => 5
  | 0, 112 => 2
  | 0, 113 => 5
  | 0, 114 => 2
  | 0, 115 => 5
  | 0, 116 => 4
  | 0, 117 => 5
  | 0, 118 => 4
  | 0, 119 => 5
  | 0, 120 => 2
  | 0, 121 => 3
  | 0, 122 => 2
  | 0, 123 => 999
  | 0, 124 => 4
  | 0, 125 => 3
  | 0, 126 => 4
  | 0, 127 => 999
  | 1, 0 => 10
  | 1, 1 => 10
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 999
  | 1, 5 => 8
  | 1, 6 => 999
  | 1, 7 => 1
  | 1, 8 => 2
  | 1, 9 => 0
  | 1, 10 => 1
  | 1, 11 => 1
  | 1, 12 => 999
  | 1, 13 => 0
  | 1, 14 => 999
  | 1, 15 => 1
  | 1, 16 => 10
  | 1, 17 => 10
  | 1, 18 => 1
  | 1, 19 => 1
  | 1, 20 => 8
  | 1, 21 => 8
  | 1, 22 => 1
  | 1, 23 => 1
  | 1, 24 => 6
  | 1, 25 => 6
  | 1, 26 => 1
  | 1, 27 => 1
  | 1, 28 => 6
  | 1, 29 => 6
  | 1, 30 => 1
  | 1, 31 => 1
  | 1, 32 => 4
  | 1, 33 => 10
  | 1, 34 => 1
  | 1, 35 => 1
  | 1, 36 => 999
  | 1, 37 => 8
  | 1, 38 => 999
  | 1, 39 => 1
  | 1, 40 => 2
  | 1, 41 => 0
  | 1, 42 => 1
  | 1, 43 => 1
  | 1, 44 => 999
  | 1, 45 => 0
  | 1, 46 => 999
  | 1, 47 => 1
  | 1, 48 => 4
  | 1, 49 => 10
  | 1, 50 => 1
  | 1, 51 => 1
  | 1, 52 => 8
  | 1, 53 => 8
  | 1, 54 => 1
  | 1, 55 => 1
  | 1, 56 => 4
  | 1, 57 => 6
  | 1, 58 => 1
  | 1, 59 => 1
  | 1, 60 => 6
  | 1, 61 => 6
  | 1, 62 => 1
  | 1, 63 => 1
  | 1, 64 => 2
  | 1, 65 => 2
  | 1, 66 => 1
  | 1, 67 => 1
  | 1, 68 => 999
  | 1, 69 => 0
  | 1, 70 => 999
  | 1, 71 => 1
  | 1, 72 => 2
  | 1, 73 => 0
  | 1, 74 => 1
  | 1, 75 => 1
  | 1, 76 => 999
  | 1, 77 => 0
  | 1, 78 => 999
  | 1, 79 => 1
  | 1, 80 => 2
  | 1, 81 => 2
  | 1, 82 => 1
  | 1, 83 => 1
  | 1, 84 => 0
  | 1, 85 => 0
  | 1, 86 => 1
  | 1, 87 => 1
  | 1, 88 => 6
  | 1, 89 => 6
  | 1, 90 => 5
  | 1, 91 => 5
  | 1, 92 => 6
  | 1, 93 => 6
  | 1, 94 => 5
  | 1, 95 => 5
  | 1, 96 => 4
  | 1, 97 => 10
  | 1, 98 => 3
  | 1, 99 => 9
  | 1, 100 => 999
  | 1, 101 => 8
  | 1, 102 => 999
  | 1, 103 => 9
  | 1, 104 => 2
  | 1, 105 => 0
  | 1, 106 => 3
  | 1, 107 => 9
  | 1, 108 => 999
  | 1, 109 => 0
  | 1, 110 => 999
  | 1, 111 => 9
  | 1, 112 => 4
  | 1, 113 => 10
  | 1, 114 => 3
  | 1, 115 => 9
  | 1, 116 => 8
  | 1, 117 => 8
  | 1, 118 => 7
  | 1, 119 => 9
  | 1, 120 => 4
  | 1, 121 => 6
  | 1, 122 => 5
  | 1, 123 => 999
  | 1, 124 => 6
  | 1, 125 => 6
  | 1, 126 => 7
  | 1, 127 => 999
  | 2, 0 => 3
  | 2, 1 => 3
  | 2, 2 => 1
  | 2, 3 => 1
  | 2, 4 => 999
  | 2, 5 => 2
  | 2, 6 => 999
  | 2, 7 => 0
  | 2, 8 => 1
  | 2, 9 => 1
  | 2, 10 => 1
  | 2, 11 => 1
  | 2, 12 => 999
  | 2, 13 => 0
  | 2, 14 => 999
  | 2, 15 => 0
  | 2, 16 => 3
  | 2, 17 => 3
  | 2, 18 => 1
  | 2, 19 => 1
  | 2, 20 => 2
  | 2, 21 => 2
  | 2, 22 => 0
  | 2, 23 => 0
  | 2, 24 => 1
  | 2, 25 => 1
  | 2, 26 => 1
  | 2, 27 => 1
  | 2, 28 => 2
  | 2, 29 => 2
  | 2, 30 => 0
  | 2, 31 => 0
  | 2, 32 => 1
  | 2, 33 => 3
  | 2, 34 => 1
  | 2, 35 => 1
  | 2, 36 => 999
  | 2, 37 => 2
  | 2, 38 => 999
  | 2, 39 => 0
  | 2, 40 => 1
  | 2, 41 => 1
  | 2, 42 => 1
  | 2, 43 => 1
  | 2, 44 => 999
  | 2, 45 => 0
  | 2, 46 => 999
  | 2, 47 => 0
  | 2, 48 => 1
  | 2, 49 => 3
  | 2, 50 => 1
  | 2, 51 => 1
  | 2, 52 => 2
  | 2, 53 => 2
  | 2, 54 => 0
  | 2, 55 => 0
  | 2, 56 => 1
  | 2, 57 => 1
  | 2, 58 => 1
  | 2, 59 => 1
  | 2, 60 => 2
  | 2, 61 => 2
  | 2, 62 => 0
  | 2, 63 => 0
  | 2, 64 => 1
  | 2, 65 => 1
  | 2, 66 => 1
  | 2, 67 => 1
  | 2, 68 => 999
  | 2, 69 => 0
  | 2, 70 => 999
  | 2, 71 => 0
  | 2, 72 => 1
  | 2, 73 => 1
  | 2, 74 => 1
  | 2, 75 => 1
  | 2, 76 => 999
  | 2, 77 => 0
  | 2, 78 => 999
  | 2, 79 => 0
  | 2, 80 => 1
  | 2, 81 => 1
  | 2, 82 => 1
  | 2, 83 => 1
  | 2, 84 => 0
  | 2, 85 => 0
  | 2, 86 => 0
  | 2, 87 => 0
  | 2, 88 => 1
  | 2, 89 => 1
  | 2, 90 => 1
  | 2, 91 => 1
  | 2, 92 => 2
  | 2, 93 => 2
  | 2, 94 => 2
  | 2, 95 => 2
  | 2, 96 => 1
  | 2, 97 => 3
  | 2, 98 => 1
  | 2, 99 => 3
  | 2, 100 => 999
  | 2, 101 => 2
  | 2, 102 => 999
  | 2, 103 => 2
  | 2, 104 => 1
  | 2, 105 => 1
  | 2, 106 => 1
  | 2, 107 => 3
  | 2, 108 => 999
  | 2, 109 => 0
  | 2, 110 => 999
  | 2, 111 => 2
  | 2, 112 => 1
  | 2, 113 => 3
  | 2, 114 => 1
  | 2, 115 => 3
  | 2, 116 => 2
  | 2, 117 => 2
  | 2, 118 => 2
  | 2, 119 => 2
  | 2, 120 => 1
  | 2, 121 => 1
  | 2, 122 => 1
  | 2, 123 => 999
  | 2, 124 => 2
  | 2, 125 => 2
  | 2, 126 => 2
  | 2, 127 => 999
  | 3, 0 => 8
  | 3, 1 => 8
  | 3, 2 => 2
  | 3, 3 => 2
  | 3, 4 => 999
  | 3, 5 => 6
  | 3, 6 => 999
  | 3, 7 => 2
  | 3, 8 => 3
  | 3, 9 => 1
  | 3, 10 => 3
  | 3, 11 => 1
  | 3, 12 => 999
  | 3, 13 => 1
  | 3, 14 => 999
  | 3, 15 => 1
  | 3, 16 => 8
  | 3, 17 => 8
  | 3, 18 => 2
  | 3, 19 => 2
  | 3, 20 => 6
  | 3, 21 => 6
  | 3, 22 => 2
  | 3, 23 => 2
  | 3, 24 => 5
  | 3, 25 => 5
  | 3, 26 => 3
  | 3, 27 => 3
  | 3, 28 => 5
  | 3, 29 => 5
  | 3, 30 => 3
  | 3, 31 => 3
  | 3, 32 => 4
  | 3, 33 => 8
  | 3, 34 => 2
  | 3, 35 => 2
  | 3, 36 => 999
  | 3, 37 => 6
  | 3, 38 => 999
  | 3, 39 => 2
  | 3, 40 => 3
  | 3, 41 => 1
  | 3, 42 => 3
  | 3, 43 => 1
  | 3, 44 => 999
  | 3, 45 => 1
  | 3, 46 => 999
  | 3, 47 => 1
  | 3, 48 => 4
  | 3, 49 => 8
  | 3, 50 => 2
  | 3, 51 => 2
  | 3, 52 => 6
  | 3, 53 => 6
  | 3, 54 => 2
  | 3, 55 => 2
  | 3, 56 => 5
  | 3, 57 => 5
  | 3, 58 => 3
  | 3, 59 => 3
  | 3, 60 => 5
  | 3, 61 => 5
  | 3, 62 => 3
  | 3, 63 => 3
  | 3, 64 => 2
  | 3, 65 => 2
  | 3, 66 => 2
  | 3, 67 => 2
  | 3, 68 => 999
  | 3, 69 => 0
  | 3, 70 => 999
  | 3, 71 => 0
  | 3, 72 => 3
  | 3, 73 => 1
  | 3, 74 => 3
  | 3, 75 => 1
  | 3, 76 => 999
  | 3, 77 => 1
  | 3, 78 => 999
  | 3, 79 => 1
  | 3, 80 => 2
  | 3, 81 => 2
  | 3, 82 => 2
  | 3, 83 => 2
  | 3, 84 => 0
  | 3, 85 => 0
  | 3, 86 => 0
  | 3, 87 => 0
  | 3, 88 => 5
  | 3, 89 => 5
  | 3, 90 => 5
  | 3, 91 => 5
  | 3, 92 => 5
  | 3, 93 => 5
  | 3, 94 => 5
  | 3, 95 => 5
  | 3, 96 => 4
  | 3, 97 => 8
  | 3, 98 => 4
  | 3, 99 => 8
  | 3, 100 => 999
  | 3, 101 => 6
  | 3, 102 => 999
  | 3, 103 => 6
  | 3, 104 => 3
  | 3, 105 => 1
  | 3, 106 => 3
  | 3, 107 => 7
  | 3, 108 => 999
  | 3, 109 => 1
  | 3, 110 => 999
  | 3, 111 => 7
  | 3, 112 => 4
  | 3, 113 => 8
  | 3, 114 => 4
  | 3, 115 => 8
  | 3, 116 => 6
  | 3, 117 => 6
  | 3, 118 => 6
  | 3, 119 => 6
  | 3, 120 => 5
  | 3, 121 => 5
  | 3, 122 => 5
  | 3, 123 => 999
  | 3, 124 => 5
  | 3, 125 => 5
  | 3, 126 => 5
  | 3, 127 => 999
  | 4, 0 => 7
  | 4, 1 => 5
  | 4, 2 => 3
  | 4, 3 => 1
  | 4, 4 => 999
  | 4, 5 => 5
  | 4, 6 => 999
  | 4, 7 => 1
  | 4, 8 => 3
  | 4, 9 => 1
  | 4, 10 => 3
  | 4, 11 => 1
  | 4, 12 => 999
  | 4, 13 => 1
  | 4, 14 => 999
  | 4, 15 => 1
  | 4, 16 => 6
  | 4, 17 => 6
  | 4, 18 => 2
  | 4, 19 => 2
  | 4, 20 => 4
  | 4, 21 => 4
  | 4, 22 => 2
  | 4, 23 => 2
  | 4, 24 => 4
  | 4, 25 => 4
  | 4, 26 => 2
  | 4, 27 => 2
  | 4, 28 => 4
  | 4, 29 => 4
  | 4, 30 => 2
  | 4, 31 => 2
  | 4, 32 => 3
  | 4, 33 => 5
  | 4, 34 => 3
  | 4, 35 => 1
  | 4, 36 => 999
  | 4, 37 => 5
  | 4, 38 => 999
  | 4, 39 => 1
  | 4, 40 => 3
  | 4, 41 => 1
  | 4, 42 => 3
  | 4, 43 => 1
  | 4, 44 => 999
  | 4, 45 => 1
  | 4, 46 => 999
  | 4, 47 => 1
  | 4, 48 => 4
  | 4, 49 => 6
  | 4, 50 => 2
  | 4, 51 => 2
  | 4, 52 => 4
  | 4, 53 => 4
  | 4, 54 => 2
  | 4, 55 => 2
  | 4, 56 => 4
  | 4, 57 => 4
  | 4, 58 => 2
  | 4, 59 => 2
  | 4, 60 => 4
  | 4, 61 => 4
  | 4, 62 => 2
  | 4, 63 => 2
  | 4, 64 => 3
  | 4, 65 => 1
  | 4, 66 => 3
  | 4, 67 => 1
  | 4, 68 => 999
  | 4, 69 => 1
  | 4, 70 => 999
  | 4, 71 => 1
  | 4, 72 => 3
  | 4, 73 => 1
  | 4, 74 => 3
  | 4, 75 => 1
  | 4, 76 => 999
  | 4, 77 => 1
  | 4, 78 => 999
  | 4, 79 => 1
  | 4, 80 => 2
  | 4, 81 => 2
  | 4, 82 => 2
  | 4, 83 => 2
  | 4, 84 => 0
  | 4, 85 => 0
  | 4, 86 => 0
  | 4, 87 => 0
  | 4, 88 => 4
  | 4, 89 => 4
  | 4, 90 => 4
  | 4, 91 => 4
  | 4, 92 => 4
  | 4, 93 => 4
  | 4, 94 => 4
  | 4, 95 => 4
  | 4, 96 => 3
  | 4, 97 => 5
  | 4, 98 => 3
  | 4, 99 => 5
  | 4, 100 => 999
  | 4, 101 => 5
  | 4, 102 => 999
  | 4, 103 => 5
  | 4, 104 => 3
  | 4, 105 => 1
  | 4, 106 => 3
  | 4, 107 => 5
  | 4, 108 => 999
  | 4, 109 => 1
  | 4, 110 => 999
  | 4, 111 => 5
  | 4, 112 => 4
  | 4, 113 => 6
  | 4, 114 => 4
  | 4, 115 => 6
  | 4, 116 => 4
  | 4, 117 => 4
  | 4, 118 => 4
  | 4, 119 => 4
  | 4, 120 => 4
  | 4, 121 => 4
  | 4, 122 => 4
  | 4, 123 => 999
  | 4, 124 => 4
  | 4, 125 => 4
  | 4, 126 => 4
  | 4, 127 => 999
  | 5, 0 => 6
  | 5, 1 => 6
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 999
  | 5, 5 => 4
  | 5, 6 => 999
  | 5, 7 => 0
  | 5, 8 => 0
  | 5, 9 => 0
  | 5, 10 => 0
  | 5, 11 => 0
  | 5, 12 => 999
  | 5, 13 => 0
  | 5, 14 => 999
  | 5, 15 => 0
  | 5, 16 => 6
  | 5, 17 => 6
  | 5, 18 => 0
  | 5, 19 => 0
  | 5, 20 => 4
  | 5, 21 => 4
  | 5, 22 => 0
  | 5, 23 => 0
  | 5, 24 => 2
  | 5, 25 => 2
  | 5, 26 => 0
  | 5, 27 => 0
  | 5, 28 => 2
  | 5, 29 => 2
  | 5, 30 => 0
  | 5, 31 => 0
  | 5, 32 => 1
  | 5, 33 => 5
  | 5, 34 => 1
  | 5, 35 => 1
  | 5, 36 => 999
  | 5, 37 => 5
  | 5, 38 => 999
  | 5, 39 => 1
  | 5, 40 => 1
  | 5, 41 => 1
  | 5, 42 => 1
  | 5, 43 => 1
  | 5, 44 => 999
  | 5, 45 => 1
  | 5, 46 => 999
  | 5, 47 => 1
  | 5, 48 => 1
  | 5, 49 => 5
  | 5, 50 => 1
  | 5, 51 => 1
  | 5, 52 => 3
  | 5, 53 => 5
  | 5, 54 => 1
  | 5, 55 => 1
  | 5, 56 => 1
  | 5, 57 => 3
  | 5, 58 => 1
  | 5, 59 => 1
  | 5, 60 => 3
  | 5, 61 => 3
  | 5, 62 => 1
  | 5, 63 => 1
  | 5, 64 => 0
  | 5, 65 => 0
  | 5, 66 => 0
  | 5, 67 => 0
  | 5, 68 => 999
  | 5, 69 => 0
  | 5, 70 => 999
  | 5, 71 => 0
  | 5, 72 => 0
  | 5, 73 => 0
  | 5, 74 => 0
  | 5, 75 => 0
  | 5, 76 => 999
  | 5, 77 => 0
  | 5, 78 => 999
  | 5, 79 => 0
  | 5, 80 => 0
  | 5, 81 => 0
  | 5, 82 => 0
  | 5, 83 => 0
  | 5, 84 => 0
  | 5, 85 => 0
  | 5, 86 => 0
  | 5, 87 => 0
  | 5, 88 => 2
  | 5, 89 => 2
  | 5, 90 => 2
  | 5, 91 => 2
  | 5, 92 => 2
  | 5, 93 => 2
  | 5, 94 => 2
  | 5, 95 => 2
  | 5, 96 => 1
  | 5, 97 => 5
  | 5, 98 => 1
  | 5, 99 => 5
  | 5, 100 => 999
  | 5, 101 => 5
  | 5, 102 => 999
  | 5, 103 => 5
  | 5, 104 => 1
  | 5, 105 => 1
  | 5, 106 => 1
  | 5, 107 => 5
  | 5, 108 => 999
  | 5, 109 => 1
  | 5, 110 => 999
  | 5, 111 => 5
  | 5, 112 => 1
  | 5, 113 => 5
  | 5, 114 => 1
  | 5, 115 => 5
  | 5, 116 => 3
  | 5, 117 => 5
  | 5, 118 => 3
  | 5, 119 => 5
  | 5, 120 => 1
  | 5, 121 => 3
  | 5, 122 => 1
  | 5, 123 => 999
  | 5, 124 => 3
  | 5, 125 => 3
  | 5, 126 => 3
  | 5, 127 => 999
  | 6, 0 => 9
  | 6, 1 => 9
  | 6, 2 => 1
  | 6, 3 => 1
  | 6, 4 => 999
  | 6, 5 => 7
  | 6, 6 => 999
  | 6, 7 => 1
  | 6, 8 => 1
  | 6, 9 => 1
  | 6, 10 => 1
  | 6, 11 => 1
  | 6, 12 => 999
  | 6, 13 => 1
  | 6, 14 => 999
  | 6, 15 => 1
  | 6, 16 => 9
  | 6, 17 => 9
  | 6, 18 => 1
  | 6, 19 => 1
  | 6, 20 => 7
  | 6, 21 => 7
  | 6, 22 => 1
  | 6, 23 => 1
  | 6, 24 => 5
  | 6, 25 => 5
  | 6, 26 => 1
  | 6, 27 => 1
  | 6, 28 => 5
  | 6, 29 => 5
  | 6, 30 => 1
  | 6, 31 => 1
  | 6, 32 => 3
  | 6, 33 => 9
  | 6, 34 => 1
  | 6, 35 => 1
  | 6, 36 => 999
  | 6, 37 => 7
  | 6, 38 => 999
  | 6, 39 => 1
  | 6, 40 => 1
  | 6, 41 => 1
  | 6, 42 => 1
  | 6, 43 => 1
  | 6, 44 => 999
  | 6, 45 => 1
  | 6, 46 => 999
  | 6, 47 => 1
  | 6, 48 => 3
  | 6, 49 => 9
  | 6, 50 => 1
  | 6, 51 => 1
  | 6, 52 => 7
  | 6, 53 => 7
  | 6, 54 => 1
  | 6, 55 => 1
  | 6, 56 => 3
  | 6, 57 => 5
  | 6, 58 => 1
  | 6, 59 => 1
  | 6, 60 => 5
  | 6, 61 => 5
  | 6, 62 => 1
  | 6, 63 => 1
  | 6, 64 => 0
  | 6, 65 => 0
  | 6, 66 => 0
  | 6, 67 => 0
  | 6, 68 => 999
  | 6, 69 => 0
  | 6, 70 => 999
  | 6, 71 => 0
  | 6, 72 => 0
  | 6, 73 => 0
  | 6, 74 => 0
  | 6, 75 => 0
  | 6, 76 => 999
  | 6, 77 => 0
  | 6, 78 => 999
  | 6, 79 => 0
  | 6, 80 => 0
  | 6, 81 => 0
  | 6, 82 => 0
  | 6, 83 => 0
  | 6, 84 => 0
  | 6, 85 => 0
  | 6, 86 => 0
  | 6, 87 => 0
  | 6, 88 => 4
  | 6, 89 => 4
  | 6, 90 => 4
  | 6, 91 => 4
  | 6, 92 => 4
  | 6, 93 => 4
  | 6, 94 => 4
  | 6, 95 => 4
  | 6, 96 => 2
  | 6, 97 => 8
  | 6, 98 => 2
  | 6, 99 => 8
  | 6, 100 => 999
  | 6, 101 => 8
  | 6, 102 => 999
  | 6, 103 => 8
  | 6, 104 => 2
  | 6, 105 => 2
  | 6, 106 => 2
  | 6, 107 => 8
  | 6, 108 => 999
  | 6, 109 => 2
  | 6, 110 => 999
  | 6, 111 => 8
  | 6, 112 => 2
  | 6, 113 => 8
  | 6, 114 => 2
  | 6, 115 => 8
  | 6, 116 => 6
  | 6, 117 => 8
  | 6, 118 => 6
  | 6, 119 => 8
  | 6, 120 => 4
  | 6, 121 => 6
  | 6, 122 => 4
  | 6, 123 => 999
  | 6, 124 => 6
  | 6, 125 => 6
  | 6, 126 => 6
  | 6, 127 => 999
  | _, _ => 999


/-- `mw7 v` vanishes on the goal state. -/
theorem mw7_goal :
    ∀ (v : Fin 7) (s : State (Fin 7)), (∀ l ∈ Path7.T.goal, s.Sat l) → mw7 v (Path7.enc s) = 0 := by
  decide

/-- The Bellman inequality for `Path7`, one variable at a time (the kernel checks are big, so they
are split; the statement is the same). -/
theorem mw7_step0 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 0 (Path7.enc s) ≤ mw7 0 (Path7.enc (step s a)) + (if a.eff.var = (0 : Fin 7) then 1 else 0) := by
  decide
theorem mw7_step1 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 1 (Path7.enc s) ≤ mw7 1 (Path7.enc (step s a)) + (if a.eff.var = (1 : Fin 7) then 1 else 0) := by
  decide
theorem mw7_step2 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 2 (Path7.enc s) ≤ mw7 2 (Path7.enc (step s a)) + (if a.eff.var = (2 : Fin 7) then 1 else 0) := by
  decide
theorem mw7_step3 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 3 (Path7.enc s) ≤ mw7 3 (Path7.enc (step s a)) + (if a.eff.var = (3 : Fin 7) then 1 else 0) := by
  decide
theorem mw7_step4 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 4 (Path7.enc s) ≤ mw7 4 (Path7.enc (step s a)) + (if a.eff.var = (4 : Fin 7) then 1 else 0) := by
  decide
theorem mw7_step5 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 5 (Path7.enc s) ≤ mw7 5 (Path7.enc (step s a)) + (if a.eff.var = (5 : Fin 7) then 1 else 0) := by
  decide
theorem mw7_step6 : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL → s.Sat a.pre →
      mw7 6 (Path7.enc s) ≤ mw7 6 (Path7.enc (step s a)) + (if a.eff.var = (6 : Fin 7) then 1 else 0) := by
  decide

/-- The Bellman inequality for `Path7`, assembled. -/
theorem mw7_step : ∀ (v : Fin 7) (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ Path7.actL →
      s.Sat a.pre →
      mw7 v (Path7.enc s) ≤ mw7 v (Path7.enc (step s a)) + (if a.eff.var = v then 1 else 0) := by
  intro v
  fin_cases v
  · exact mw7_step0
  · exact mw7_step1
  · exact mw7_step2
  · exact mw7_step3
  · exact mw7_step4
  · exact mw7_step5
  · exact mw7_step6

/-- At the initial state the `Path7` tables read `6, 10, 3, 8, 7, 6, 9`. -/
theorem mw7_init : ∀ v : Fin 7, 3 ≤ mw7 v (Path7.enc Path7.T.init) := by
  decide

/-- **Every plan that solves `Path7` writes every variable at least three times** — in a task with
no self-reading action, a total goal, and the all-false start. -/
theorem wcnt_ge_three_Path7 (π : List (Action (Fin 7))) (h : Path7.T.Solves π) (v : Fin 7) :
    3 ≤ M7Profile.wcnt π v := by
  have hmain := wcnt_ge_of_pot (T := Path7.T) (v := v) (f := fun s => mw7 v (Path7.enc s))
    (fun s a ha hp => mw7_step v s a (by simpa [Path7.T] using ha) hp) π Path7.T.init h.1
  have h0 : mw7 v (Path7.enc (run Path7.T.init π)) = 0 := mw7_goal v _ h.2
  have h3 : 3 ≤ mw7 v (Path7.enc Path7.T.init) := mw7_init v
  omega

/-- **The constant profile `C₀ = 2` fails in the canonical regime.**  A canonical `7`-variable
task, solvable, all of whose solving plans write every variable at least three times. -/
theorem no_constant_two_canonical :
    ¬ ∃ π : List (Action (Fin 7)), Path7.T.Solves π ∧ ∃ v : Fin 7, M7Profile.wcnt π v ≤ 2 := by
  rintro ⟨π, hπ, v, hv⟩
  have := wcnt_ge_three_Path7 π hπ v
  omega

/-- The full statement: no constant `C₀ ≤ 2` works for the canonical regime at `n = 7`. -/
theorem no_uniform_profile_two_canonical :
    Path7.T.Solvable ∧
      ¬ ∃ π : List (Action (Fin 7)),
          Path7.T.Solves π ∧ π.length = minLen Path7.T ∧ ∃ v : Fin 7, M7Profile.wcnt π v ≤ 2 := by
  refine ⟨Path7.T_solvable, ?_⟩
  rintro ⟨π, hπ, -, v, hv⟩
  have := wcnt_ge_three_Path7 π hπ v
  omega

/-- Build a `D`-edge of `Path7` from an explicit action. -/
theorem p7edge_intro (pre eff : Lit (Fin 7))
    (ha : (⟨pre, eff⟩ : Action (Fin 7)) ∈ Path7.actL) : DEdge Path7.T pre.var eff.var :=
  ⟨⟨pre, eff⟩, by simpa [Path7.T] using ha, rfl, rfl⟩

/-- The `D`-edges of `Path7` used in its reachability certificate. -/
theorem p7edge_0_1 : DEdge Path7.T 0 1 :=
  p7edge_intro ⟨⟨0, by decide⟩, false⟩ ⟨⟨1, by decide⟩, false⟩ (by decide)

theorem p7edge_0_2 : DEdge Path7.T 0 2 :=
  p7edge_intro ⟨⟨0, by decide⟩, true⟩ ⟨⟨2, by decide⟩, false⟩ (by decide)

theorem p7edge_1_3 : DEdge Path7.T 1 3 :=
  p7edge_intro ⟨⟨1, by decide⟩, true⟩ ⟨⟨3, by decide⟩, true⟩ (by decide)

theorem p7edge_0_4 : DEdge Path7.T 0 4 :=
  p7edge_intro ⟨⟨0, by decide⟩, true⟩ ⟨⟨4, by decide⟩, true⟩ (by decide)

theorem p7edge_0_5 : DEdge Path7.T 0 5 :=
  p7edge_intro ⟨⟨0, by decide⟩, true⟩ ⟨⟨5, by decide⟩, true⟩ (by decide)

theorem p7edge_1_6 : DEdge Path7.T 1 6 :=
  p7edge_intro ⟨⟨1, by decide⟩, false⟩ ⟨⟨6, by decide⟩, false⟩ (by decide)

theorem p7edge_1_5 : DEdge Path7.T 1 5 :=
  p7edge_intro ⟨⟨1, by decide⟩, true⟩ ⟨⟨5, by decide⟩, true⟩ (by decide)

theorem p7edge_5_0 : DEdge Path7.T 5 0 :=
  p7edge_intro ⟨⟨5, by decide⟩, false⟩ ⟨⟨0, by decide⟩, false⟩ (by decide)

theorem p7edge_2_4 : DEdge Path7.T 2 4 :=
  p7edge_intro ⟨⟨2, by decide⟩, false⟩ ⟨⟨4, by decide⟩, true⟩ (by decide)

theorem p7edge_4_0 : DEdge Path7.T 4 0 :=
  p7edge_intro ⟨⟨4, by decide⟩, true⟩ ⟨⟨0, by decide⟩, true⟩ (by decide)

theorem p7edge_3_4 : DEdge Path7.T 3 4 :=
  p7edge_intro ⟨⟨3, by decide⟩, false⟩ ⟨⟨4, by decide⟩, false⟩ (by decide)

theorem p7edge_6_5 : DEdge Path7.T 6 5 :=
  p7edge_intro ⟨⟨6, by decide⟩, false⟩ ⟨⟨5, by decide⟩, false⟩ (by decide)

theorem p7_to_zero : ∀ u : Fin 7, DReach Path7.T u 0
  | 0 => Relation.ReflTransGen.refl
  | 1 => dreach_trans (dreach_of_edge p7edge_1_5) (dreach_of_edge p7edge_5_0)
  | 2 => dreach_trans (dreach_of_edge p7edge_2_4) (dreach_of_edge p7edge_4_0)
  | 3 => dreach_trans (dreach_of_edge p7edge_3_4) (dreach_of_edge p7edge_4_0)
  | 4 => dreach_of_edge p7edge_4_0
  | 5 => dreach_of_edge p7edge_5_0
  | 6 => dreach_trans (dreach_of_edge p7edge_6_5) (dreach_of_edge p7edge_5_0)

theorem p7_from_zero : ∀ w : Fin 7, DReach Path7.T 0 w
  | 0 => Relation.ReflTransGen.refl
  | 1 => dreach_of_edge p7edge_0_1
  | 2 => dreach_of_edge p7edge_0_2
  | 3 => dreach_trans (dreach_of_edge p7edge_0_1) (dreach_of_edge p7edge_1_3)
  | 4 => dreach_of_edge p7edge_0_4
  | 5 => dreach_of_edge p7edge_0_5
  | 6 => dreach_trans (dreach_of_edge p7edge_0_1) (dreach_of_edge p7edge_1_6)

/-- **`Path7.T` is single-`D`-SCC as well.** -/
theorem singleDSCC_Path7 : SingleDSCC Path7.T :=
  fun u w => dreach_trans (p7_to_zero u) (p7_from_zero w)

/-- **The canonical-regime class statement.**  There is no constant `C₀ ≤ 2` for which every
solvable single-`D`-SCC task on seven variables with no self-reading action, a total goal and the
all-false start has a shortest plan with a variable written at most `C₀` times. -/
theorem no_uniform_profile_two_canonical_class :
    ¬ ∀ (T : Task (Fin 7)), SingleDSCC T → (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) →
        T.goal.card = 7 → T.init = (fun _ => false) → T.Solvable →
        ∃ π : List (Action (Fin 7)),
          T.Solves π ∧ π.length = minLen T ∧ ∃ v : Fin 7, M7Profile.wcnt π v ≤ 2 := by
  intro h
  have hP : ∀ a ∈ Path7.T.acts, a.pre.var ≠ a.eff.var := by
    intro a ha
    exact noSelf_Path7 a (by simpa [Path7.T] using ha)
  have hT := h Path7.T singleDSCC_Path7 hP totalGoal_Path7 init_Path7 Path7.T_solvable
  exact no_uniform_profile_two_canonical.2 hT





/-! ### Axiom audit -/



#print axioms Strips11.ProfBound.noSelf_Path7
#print axioms Strips11.ProfBound.totalGoal_Path7
#print axioms Strips11.ProfBound.init_Path7
#print axioms Strips11.ProfBound.mw7_goal
#print axioms Strips11.ProfBound.mw7_step0
#print axioms Strips11.ProfBound.mw7_step1
#print axioms Strips11.ProfBound.mw7_step2
#print axioms Strips11.ProfBound.mw7_step3
#print axioms Strips11.ProfBound.mw7_step4
#print axioms Strips11.ProfBound.mw7_step5
#print axioms Strips11.ProfBound.mw7_step6
#print axioms Strips11.ProfBound.mw7_init
#print axioms Strips11.ProfBound.wcnt_ge_three_Path7
#print axioms Strips11.ProfBound.no_constant_two_canonical
#print axioms Strips11.ProfBound.no_uniform_profile_two_canonical
#print axioms Strips11.ProfBound.singleDSCC_Path7
#print axioms Strips11.ProfBound.no_uniform_profile_two_canonical_class
#print axioms Strips11.ProfBound.dreach_iff_depReach
#print axioms Strips11.ProfBound.singleDSCC_iff
#print axioms Strips11.ProfBound.mw7_step

end ProfBound
end Strips11
