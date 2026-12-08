/-
  **THE ASSEMBLY OF THE TWO-GOAL LAW** (swarm smw86uwnd, member m4, direction 6).

  Target, in tail form: `n * (n - 1) / 2 <= minLen (Tail n)` for `n >= 4`, and then
  `minLen (T n) = n * (n + 1) / 2`.

  Everything is organised around the distance from an ARBITRARY start state:

      StartTask hn s  = same goal and same actions as `T n`, initial state `s`
      Dist hn s       = minLen (StartTask hn s)

  so that `minLen (Tail hn) = Dist hn (fun _ => true)`, `Dist hn (sufZero hn)` is the distance
  from `Suf 0 = 0^(n-1) 1` and `Dist hn (zState hn)` is the distance from `z = 0 1^(n-1)`.

  THE FOUR LEGS.  `tri n = n + (n-1) + (n-2) + tri(n-3)`; in the tail formulation

    leg 1  `(n - 1) + Dist (sufZero n) <= Dist (all-ones)`   -- PROVED HERE from `SufCross`
                                                                (`first_suf_zero`, `suf_chain`),
    leg 2  `(n - 2) + Dist (zState n) <= Dist (sufZero n)`    -- the barrier cut of leg 2, supplied
                                                                as the HYPOTHESIS `h2` (the content
                                                                of `wip/leg2_barrier.md`),
    leg 3  `tri (n - 3) <= Dist (zState n)`                   -- the index shift, supplied as the
                                                                HYPOTHESIS `h3`,
    plus the arithmetic `tri (n-1) = (n-1) + (n-2) + tri (n-3)` (`tri3_split`, PROVED HERE).

  DELIVERED (hypotheses named, everything else proved in this file):

      cross_sufZero     : from the all-ones state every solving plan reaches `0^(n-1) 1` at a
                          prefix of length `>= n - 1` (LEG 1, from `SufCross`),
      dist_allOnes_ge   : `(n - 1) + Dist hn (sufZero hn) <= Dist hn (fun _ => true)`,
      solvable_sufZero  : the task started at `0^(n-1) 1` is solvable (`n >= 4`),
      tri3_split        : `n*(n-1)/2 = (n-1) + (n-2) + (n-2)*(n-3)/2`,
      leg2_of_cut       : the cut form of leg 2 (every solving plan from `0^(n-1) 1` passes `z` at
                          a prefix of length `>= n - 2`) implies the distance form `h2`; variants
                          `leg2_of_cut_T` (stated with `T`-validity) and `leg2_of_cut_state`
                          (stated for an arbitrary `Suf 0` state, exit characterised by
                          "false at 0, true elsewhere" via `eq_zState_of`),
      dist_chain        : legs 1 + 2 + 3 add up,
      tail_ge           : `n*(n-1)/2 <= minLen (Tail hn)` from `h2` and `h3`,
      two_goal_law      : `minLen (T hn) = n*(n+1)/2` from `h2` and `h3`,
      minLen_T_ge_three : `3*n - 3 + Dist (zState n) <= minLen (T hn)` from `h2` alone, and
      minLen_T_ge_three_mul : `3*n - 3 <= minLen (T hn)` from `h2` alone (the tree's unconditional
                          bound is `2*n - 1`, `SufCross.minLen_two_ge`),
      minLen_Tail_eq, minLen_Tail_eq_of_legs12 : the tail law as an EQUALITY
                          (`minLen (Tail hn) = n*(n-1)/2`, upper bound `minLen_Tail_le`),
      tail_ge_of_legs12, two_goal_law_of_legs12 : the same two theorems when legs 1 and 2 are
                          supplied COMBINED as `(n-1) + (n-2) + Dist (zState n) <= minLen (Tail n)`,
      tail_ge_of_shift  : the tail law by STRONG INDUCTION on `n` when leg 3 is supplied in the
                          self-similar form `minLen (Tail (n-2)) <= Dist (zState n)` (the shape a
                          projection argument produces, see `shift_of_projection`), with the two
                          finite base cases `n = 4, 5` as hypotheses,
      shift_of_projection : a projection of plans from `z` to the `(n-2)`-instance implies that
                          self-similar form,
      one_le_Dist_of_not_goal : a solvable state that fails a goal literal has distance `>= 1`.

  Integration: copy this file to `lean/Strips11/TwoGoalAssemble.lean`; all names live in
  `Strips11.M4A`, so nothing clashes with the rest of the tree.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalTail
import Strips11.SufCross

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Strips11
namespace M4A

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M9
open Strips11.M10S
open Strips11.M4B

variable {n : ℕ}

/-! ### The task started at an arbitrary state -/

/-- The two-goal task with the same goal and the same actions as `T n`, but started at `s`. -/
def StartTask (hn : 2 ≤ n) (s : State (Fin n)) : Task (Fin n) :=
  { init := s, goal := goalF hn, acts := (T hn).acts }

/-- The distance from `s` to the goal under the family's actions. -/
noncomputable def Dist (hn : 2 ≤ n) (s : State (Fin n)) : ℕ := minLen (StartTask hn s)

/-- `0^(n-1) 1`, i.e. the state `Suf 0` of `SufCross`. -/
def sufZero (hn : 2 ≤ n) : State (Fin n) := fun i => decide (i.val = n - 1)

/-- `z = 0 1^(n-1)`: `false` at `0`, `true` everywhere else. -/
def zState (hn : 2 ≤ n) : State (Fin n) := fun i => decide (i.val ≠ 0)

@[simp] theorem StartTask_init (hn : 2 ≤ n) (s : State (Fin n)) : (StartTask hn s).init = s := rfl
@[simp] theorem StartTask_goal (hn : 2 ≤ n) (s : State (Fin n)) : (StartTask hn s).goal = goalF hn := rfl
@[simp] theorem StartTask_acts (hn : 2 ≤ n) (s : State (Fin n)) : (StartTask hn s).acts = (T hn).acts := rfl

/-- Validity of `StartTask` does not see the initial state: it is `T`-validity. -/
theorem StartTask_valid_iff (hn : 2 ≤ n) (s t : State (Fin n)) (π : List (Action (Fin n))) :
    (StartTask hn s).Valid t π ↔ (T hn).Valid t π :=
  ⟨valid_acts (T := StartTask hn s) (T' := T hn) (by rfl),
   valid_acts (T := T hn) (T' := StartTask hn s) (by rfl)⟩

/-- The distance from the all-ones state is `minLen (Tail n)`. -/
theorem Dist_allOnes (hn : 2 ≤ n) : Dist hn (fun _ => true) = minLen (Tail hn) := rfl

theorem solvable_allOnes (hn : 2 ≤ n) : (StartTask hn (fun _ => true)).Solvable :=
  tail_solvable hn

/-! ### Two reference states -/

theorem sufZero_apply (hn : 2 ≤ n) (i : Fin n) : sufZero hn i = false ↔ i.val < n - 1 := by
  show decide (i.val = n - 1) = false ↔ i.val < n - 1
  rw [decide_eq_false_iff_not]
  omega

theorem zState_apply (hn : 2 ≤ n) (i : Fin n) : zState hn i = false ↔ i.val = 0 := by
  show decide (i.val ≠ 0) = false ↔ i.val = 0
  rw [decide_eq_false_iff_not]
  simp

/-- `sufZero` is `Suf 0`: `false` exactly on `0, ..., n-2`. -/
theorem suf_sufZero (hn : 2 ≤ n) : Suf 0 (sufZero hn) := by
  intro i
  rw [sufZero_apply hn i]
  omega

/-- A state that is `Suf 0` is `sufZero`. -/
theorem eq_sufZero_of_suf (hn : 2 ≤ n) {s : State (Fin n)} (hs : Suf 0 s) :
    s = sufZero hn := by
  funext i
  by_cases h : i.val < n - 1
  · have h1 : s i = false := (hs i).mpr ⟨Nat.zero_le _, h⟩
    have h2 : sufZero hn i = false := (sufZero_apply hn i).mpr h
    rw [h1, h2]
  · have h1 : s i = true := by
      cases hh : s i
      · exact absurd ((hs i).mp hh).2 h
      · rfl
    have h2 : sufZero hn i = true := by
      cases hh : sufZero hn i
      · exact absurd ((sufZero_apply hn i).mp hh) h
      · rfl
    rw [h1, h2]

/-! ### Generic distance lemmas -/

/-- A solving plan from `s` of length `L` bounds `Dist s` by `L`. -/
theorem Dist_le_length (hn : 2 ≤ n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : (StartTask hn s).Solves π) : Dist hn s ≤ π.length := minLen_le h

/-- Splitting a solving plan: the suffix solves the task started where the prefix ends. -/
theorem solves_suffix (hn : 2 ≤ n) {s s' : State (Fin n)} {π₁ π₂ : List (Action (Fin n))}
    (h : (StartTask hn s).Solves (π₁ ++ π₂)) (hrun : run s π₁ = s') :
    (StartTask hn s').Solves π₂ := by
  obtain ⟨hv, hg⟩ := h
  have hv2 : (StartTask hn s).Valid (run s π₁) π₂ :=
    (task_valid_append (T := StartTask hn s) (s := s) (π₁ := π₁) (π₂ := π₂) hv).2
  have hg2 : ∀ l ∈ (StartTask hn s).goal, (run (run s π₁) π₂).Sat l := by
    intro l hl
    have h1 := hg l hl
    rwa [run_append'] at h1
  rw [hrun] at hv2 hg2
  exact ⟨valid_acts (T := StartTask hn s) (T' := StartTask hn s') (by rfl) hv2, hg2⟩

/-- The suffix of a solving plan bounds the distance from the state where the prefix ends. -/
theorem Dist_le_suffix (hn : 2 ≤ n) {s : State (Fin n)} {π₁ π₂ : List (Action (Fin n))}
    (h : (StartTask hn s).Solves (π₁ ++ π₂)) : Dist hn (run s π₁) ≤ π₂.length := by
  have hsolves : (StartTask hn (run s π₁)).Solves π₂ := solves_suffix hn h rfl
  exact minLen_le hsolves

/-- If every solving plan from `s` reaches `s'` at a prefix of length at least `L`, then
`L + Dist s' <= Dist s`. -/
theorem Dist_ge_of_cross (hn : 2 ≤ n) {s s' : State (Fin n)} {L : ℕ}
    (hsol : (StartTask hn s).Solvable)
    (hcross : ∀ π, (StartTask hn s).Solves π →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run s π₁ = s' ∧ L ≤ π₁.length) :
    L + Dist hn s' ≤ Dist hn s := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  obtain ⟨π₁, π₂, heq, hrun, hL⟩ := hcross π hπ
  have hsuf : Dist hn s' ≤ π₂.length := by
    rw [← hrun]
    exact Dist_le_suffix hn (by rw [← heq]; exact hπ)
  have hlen' : π.length = π₁.length + π₂.length := by rw [heq, List.length_append]
  have hDs : Dist hn s = π.length := hlen.symm
  omega

/-! ### LEG 1, proved: from the all-ones state every solving plan reaches `0^(n-1) 1` at cost
`>= n - 1` (`SufCross.first_suf_zero` + `SufCross.suf_chain`). -/

theorem cross_sufZero (hn : 2 ≤ n) (h4 : 4 ≤ n) {π : List (Action (Fin n))}
    (hπ : (StartTask hn (fun _ => true)).Solves π) :
    ∃ σ₁ σ₂, π = σ₁ ++ σ₂ ∧ run (fun _ => true) σ₁ = sufZero hn ∧ n - 1 ≤ σ₁.length := by
  have hvalT : (T hn).Valid (fun _ => true) π :=
    valid_acts (T := StartTask hn (fun _ => true)) (T' := T hn) (by rfl) hπ.1
  have hgoalT : ∀ l ∈ (T hn).goal, (run (fun _ => true) π).Sat l := hπ.2
  have hne : ∀ k', ¬ Suf k' (run (fun _ => true) π) := fun k' => goal_not_suf hn h4 hgoalT k'
  obtain ⟨σ₁, σ₂, heq, hsuf⟩ :=
    first_suf_zero hn π (fun _ => true) (n - 1) (by omega) (by omega) suf_all_ones hvalT hne
  have hval1 : (T hn).Valid (fun _ => true) σ₁ := by
    have h2 : (T hn).Valid (fun _ => true) (σ₁ ++ σ₂) := by rw [← heq]; exact hvalT
    exact valid_append_left hn h2
  have hchain := suf_chain hn σ₁ (fun _ => true) (n - 1) (by omega) (by omega)
    suf_all_ones hval1 0 hsuf (by omega)
  exact ⟨σ₁, σ₂, heq, eq_sufZero_of_suf hn hsuf, by omega⟩

/-- **LEG 1** in distance form. -/
theorem dist_allOnes_ge (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    (n - 1) + Dist hn (sufZero hn) ≤ Dist hn (fun _ => true) :=
  Dist_ge_of_cross hn (solvable_allOnes hn) (fun _ hπ => cross_sufZero hn h4 hπ)

/-- The task started at `0^(n-1) 1` is solvable: the suffix of the crossing solves it. -/
theorem solvable_sufZero (hn : 2 ≤ n) (h4 : 4 ≤ n) : (StartTask hn (sufZero hn)).Solvable := by
  obtain ⟨π, hπ, _⟩ := minLen_spec (solvable_allOnes hn)
  obtain ⟨σ₁, σ₂, heq, hrun, _⟩ := cross_sufZero hn h4 hπ
  exact ⟨σ₂, solves_suffix hn (by rw [← heq]; exact hπ) hrun⟩

/-! ### The arithmetic of the four legs -/

/-- `(n-2) * (n-3)` is even. -/
theorem even_mul_pred (h3 : 3 ≤ n) : ∃ k, (n - 2) * (n - 3) = 2 * k := by
  have h1 : n - 2 = (n - 3) + 1 := by omega
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (n - 3)
  refine ⟨k, ?_⟩
  rw [h1, mul_comm]
  omega

/-- `tri (n-1)` split over the three legs, cleared of the division. -/
theorem tri_three_legs (h4 : 4 ≤ n) :
    n * (n - 1) = 2 * ((n - 1) + (n - 2)) + (n - 2) * (n - 3) := by
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have hcast : ((n * (n - 1) : ℕ) : ℤ)
      = ((2 * ((n - 1) + (n - 2)) + (n - 2) * (n - 3) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
    ring
  exact_mod_cast hcast

/-- **THE SPLIT**: `tri (n-1) = (n-1) + (n-2) + tri (n-3)`. -/
theorem tri3_split (h4 : 4 ≤ n) :
    n * (n - 1) / 2 = (n - 1) + (n - 2) + (n - 2) * (n - 3) / 2 := by
  obtain ⟨k, hk⟩ := even_mul_pred (by omega : 3 ≤ n)
  have hkey := tri_three_legs (n := n) h4
  have hdiv : (n - 2) * (n - 3) / 2 = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  omega

/-! ### LEG 2 in distance form, from the cut form -/

/-- The barrier `wip/leg2_barrier.md` gives a *cut*: every solving plan from `0^(n-1) 1` passes
`z = 0 1^(n-1)` at a prefix of length at least `n - 2`.  That implies the distance form `h2` of
leg 2 used below. -/
theorem leg2_of_cut
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (StartTask hm (sufZero hm)).Solves π →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (sufZero hm) π₁ = zState hm ∧ m - 2 ≤ π₁.length) :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm) :=
  fun m hm h4 => Dist_ge_of_cross hm (solvable_sufZero hm h4) (hcut m hm h4)

/-! ### The assembly -/

/-- **THE CHAIN**: legs 1, 2 and 3 add up. -/
theorem dist_chain (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : (n - 2) + Dist hn (zState hn) ≤ Dist hn (sufZero hn))
    (h3 : (n - 2) * (n - 3) / 2 ≤ Dist hn (zState hn)) :
    (n - 1) + (n - 2) + (n - 2) * (n - 3) / 2 ≤ Dist hn (fun _ => true) := by
  have h1 := dist_allOnes_ge hn h4
  omega

/-- **THE TAIL LAW**, modulo leg 2 and leg 3. -/
theorem tail_ge (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm))
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm)) :
    n * (n - 1) / 2 ≤ minLen (Tail hn) := by
  have hl1 := dist_allOnes_ge hn h4
  have hl2 := h2 n hn h4
  have hl3 := h3 n hn h4
  have htri := tri3_split (n := n) h4
  have hDt : Dist hn (fun _ => true) = minLen (Tail hn) := rfl
  omega

/-- **THE TWO-GOAL LAW**, modulo leg 2 and leg 3: `minLen (T n) = n (n+1) / 2`. -/
theorem two_goal_law (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm))
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm)) :
    minLen (T hn) = n * (n + 1) / 2 := by
  have hlow := tail_ge hn h4 h2 h3
  have hup := minLen_le_tri hn
  have hT := minLen_T_eq hn
  have hsplit := tri_split (n := n) (by omega : 1 ≤ n)
  omega

/-- **LEG 3 AS SELF-SIMILARITY** is all the induction needs: if a plan from `z = 0 1^(n-1)` can be
projected to a plan from the all-ones state of the `(n-2)`-instance, then `Dist (zState n)` is at
least `minLen (Tail (n-2))`.  With that form of leg 3 the tail law follows by strong induction,
with only the two finite base cases `n = 4, 5` as further hypotheses. -/
theorem tail_ge_of_shift
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm))
    (hshift : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m),
      minLen (Tail (n := m - 2) (by omega)) ≤ Dist hm (zState hm))
    (hbase4 : 4 * 3 / 2 ≤ minLen (Tail (n := 4) (by omega)))
    (hbase5 : 5 * 4 / 2 ≤ minLen (Tail (n := 5) (by omega))) :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m → m * (m - 1) / 2 ≤ minLen (Tail hm) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h4
    rcases Nat.lt_or_ge m 6 with hlt | hge
    · interval_cases m
      · exact hbase4
      · exact hbase5
    · have hm2 : 2 ≤ m - 2 := by omega
      have h42 : 4 ≤ m - 2 := by omega
      have hIH := ih (m - 2) (by omega) hm2 h42
      have hl1 := dist_allOnes_ge hm h4
      have hl2 := h2 m hm h4
      have hl3 := hshift m hm h4
      have htri := tri3_split (n := m) h4
      have hDt : Dist hm (fun _ => true) = minLen (Tail hm) := rfl
      have hsub : m - 2 - 1 = m - 3 := by omega
      rw [hsub] at hIH
      have hstep : (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm) := le_trans hIH hl3
      omega

/-- Characterisation of `zState`: `false` at `0`, `true` elsewhere. -/
theorem eq_zState_of (hn : 2 ≤ n) {s : State (Fin n)}
    (h0 : s ⟨0, by omega⟩ = false) (hrest : ∀ i : Fin n, i.val ≠ 0 → s i = true) :
    s = zState hn := by
  funext i
  by_cases hi : i.val = 0
  · have hie : i = ⟨0, by omega⟩ := Fin.ext (by simp [hi])
    rw [hie, h0]
    have hz : zState hn ⟨0, by omega⟩ = false := (zState_apply hn _).mpr rfl
    rw [hz]
  · have h1 : s i = true := hrest i hi
    have h2 : zState hn i = true := by
      cases hh : zState hn i
      · exact absurd ((zState_apply hn i).mp hh) hi
      · rfl
    rw [h1, h2]

/-- A state that fails a goal literal is at distance at least `1` (provided the task is solvable):
a plan of length `0` is empty and leaves the state unchanged. -/
theorem one_le_Dist_of_not_goal (hn : 2 ≤ n) (s : State (Fin n))
    (hsol : (StartTask hn s).Solvable)
    (h : ¬ ∀ l ∈ (StartTask hn s).goal, s.Sat l) : 1 ≤ Dist hn s := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hne : π ≠ [] := by
    intro hnil
    apply h
    intro l hl
    rw [hnil] at hπ
    exact hπ.2 l hl
  have hpos : 0 < π.length := List.length_pos_iff.mpr hne
  have hD : Dist hn s = π.length := hlen.symm
  omega

/-- **LEG 2 from the cut form stated for `T`-validity**: if every `T`-valid plan from `0^(n-1) 1`
that reaches the goal passes `z = 0 1^(n-1)` at a prefix of length at least `n - 2`, then the
distance form `h2` of leg 2 holds. -/
theorem leg2_of_cut_T
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (T hm).Valid (sufZero hm) π →
      (∀ l ∈ (T hm).goal, (run (sufZero hm) π).Sat l) →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (sufZero hm) π₁ = zState hm ∧ m - 2 ≤ π₁.length) :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm) := by
  refine leg2_of_cut ?_
  intro m hm h4 π hπ
  exact hcut m hm h4 π
    (valid_acts (T := StartTask hm (sufZero hm)) (T' := T hm) (by rfl) hπ.1) hπ.2

/-- **LEG 2 from the cut form stated for an ARBITRARY `Suf 0` state**: the exit position is
characterised only by "`false` at `0`, `true` elsewhere", which every formalisation of the barrier
exit `z` satisfies (use `eq_zState_of`). -/
theorem leg2_of_cut_state
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (s : State (Fin m)) (π : List (Action (Fin m))),
      Suf 0 s → (StartTask hm s).Solves π →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run s π₁ ⟨0, by omega⟩ = false ∧
        (∀ i : Fin m, i.val ≠ 0 → run s π₁ i = true) ∧ m - 2 ≤ π₁.length) :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm) := by
  refine leg2_of_cut ?_
  intro m hm h4 π hπ
  obtain ⟨π₁, π₂, heq, h0, hrest, hlen⟩ := hcut m hm h4 (sufZero hm) π (suf_sufZero hm) hπ
  exact ⟨π₁, π₂, heq, eq_zState_of hm h0 hrest, hlen⟩


/-- **LEG 3 from a PROJECTION of plans**: if every solving plan from `z = 0 1^(n-1)` can be
projected to a solving plan of the `(n-2)`-instance that is no longer, then the self-similar form
`hshift` of leg 3 holds.  This is the shape in which a projection argument (drop every action that
touches the frozen ends `x 0`, `x (n-1)`) is delivered. -/
theorem shift_of_projection
    (hne : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m), (StartTask hm (zState hm)).Solvable)
    (hproj : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (StartTask hm (zState hm)).Solves π →
      ∃ σ : List (Action (Fin (m - 2))),
        (Tail (n := m - 2) (by omega)).Solves σ ∧ σ.length ≤ π.length) :
    ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m),
      minLen (Tail (n := m - 2) (by omega)) ≤ Dist hm (zState hm) := by
  intro m hm h4
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (hne m hm h4)
  obtain ⟨σ, hσ, hlen2⟩ := hproj m hm h4 π hπ
  have h1 : minLen (Tail (n := m - 2) (by omega)) ≤ σ.length := minLen_le hσ
  have hD : Dist hm (zState hm) = π.length := hlen.symm
  omega


/-- **LEG 1 + LEG 2 in one statement**: with leg 2, the distance from the all-ones state to the goal
is at least `3n - 3` plus the distance from `z` -- the all-zero start of `T n` therefore pays
`4n - 3` before `z`, and `3n - 3` even if `z` were the goal. -/
theorem minLen_T_ge_three (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm)) :
    3 * n - 3 + Dist hn (zState hn) ≤ minLen (T hn) := by
  have hl1 := dist_allOnes_ge hn h4
  have hl2 := h2 n hn h4
  have hT := minLen_T_eq hn
  have hDt : Dist hn (fun _ => true) = minLen (Tail hn) := rfl
  omega

/-- **With leg 2 the lower bound on `minLen (T n)` jumps from `2n - 1` (`SufCross.minLen_two_ge`)
to `3n - 3`.** -/
theorem minLen_T_ge_three_mul (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm)) :
    3 * n - 3 ≤ minLen (T hn) := by
  have h := minLen_T_ge_three hn h4 h2
  omega


/-- **The same law when legs 1 and 2 are supplied COMBINED** (that is
`(n-1) + (n-2) + Dist (zState n) <= minLen (Tail n)`, the shape
`SufCross.minLen_two_ge` + the barrier cut produce together). -/
theorem tail_ge_of_legs12 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + Dist hm (zState hm) ≤ minLen (Tail hm))
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm)) :
    n * (n - 1) / 2 ≤ minLen (Tail hn) := by
  have hl12 := h12 n hn h4
  have hl3 := h3 n hn h4
  have htri := tri3_split (n := n) h4
  omega

/-- **THE TWO-GOAL LAW** from legs 1+2 combined and leg 3 in value form. -/
theorem two_goal_law_of_legs12 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + Dist hm (zState hm) ≤ minLen (Tail hm))
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm)) :
    minLen (T hn) = n * (n + 1) / 2 := by
  have hlow := tail_ge_of_legs12 hn h4 h12 h3
  have hup := minLen_le_tri hn
  have hT := minLen_T_eq hn
  have hsplit := tri_split (n := n) (by omega : 1 ≤ n)
  omega

/-- **THE TAIL LAW AS AN EQUALITY** (lower bound here, upper bound `minLen_Tail_le`): with legs 2
and 3, `minLen (Tail hn) = n (n-1) / 2` exactly. -/
theorem minLen_Tail_eq (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + Dist hm (zState hm) ≤ Dist hm (sufZero hm))
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm)) :
    minLen (Tail hn) = n * (n - 1) / 2 :=
  le_antisymm (minLen_Tail_le hn) (tail_ge hn h4 h2 h3)

/-- The same equality from legs 1+2 combined. -/
theorem minLen_Tail_eq_of_legs12 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + Dist hm (zState hm) ≤ minLen (Tail hm))
    (h3 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) * (m - 3) / 2 ≤ Dist hm (zState hm)) :
    minLen (Tail hn) = n * (n - 1) / 2 :=
  le_antisymm (minLen_Tail_le hn) (tail_ge_of_legs12 hn h4 h12 h3)

#print axioms Strips11.M4A.minLen_Tail_eq
#print axioms Strips11.M4A.minLen_Tail_eq_of_legs12
#print axioms Strips11.M4A.tail_ge_of_legs12
#print axioms Strips11.M4A.two_goal_law_of_legs12
#print axioms Strips11.M4A.minLen_T_ge_three
#print axioms Strips11.M4A.minLen_T_ge_three_mul
#print axioms Strips11.M4A.shift_of_projection
#print axioms Strips11.M4A.leg2_of_cut_T
#print axioms Strips11.M4A.leg2_of_cut_state
#print axioms Strips11.M4A.eq_zState_of
#print axioms Strips11.M4A.one_le_Dist_of_not_goal

#print axioms Strips11.M4A.cross_sufZero
#print axioms Strips11.M4A.dist_allOnes_ge
#print axioms Strips11.M4A.solvable_sufZero
#print axioms Strips11.M4A.tri3_split
#print axioms Strips11.M4A.leg2_of_cut
#print axioms Strips11.M4A.tail_ge
#print axioms Strips11.M4A.two_goal_law
#print axioms Strips11.M4A.tail_ge_of_shift

end M4A
end Strips11
