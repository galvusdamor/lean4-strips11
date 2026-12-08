/-
  **THE TWO-GOAL LAW, CLOSED: BASES + STRONG INDUCTION** (swarm smw93oh1q, member m1, direction 2).

  `Strips11.M4H` (`lean/Strips11/HLegs.lean`, member m2) supplies legs 1 + 2 combined and
  hypothesis free, as `M4H.hlegs` and as the plan-split form `M4H.hlegs_shift`.  This file supplies
  the rest; the last section states the two TARGET declarations with nothing assumed:

      two_goal_law : 4 <= n -> minLen (T n)    = n * (n + 1) / 2
      tail_law     : 4 <= n -> minLen (Tail n) = n * (n - 1) / 2

  Everything before that last section keeps `h12` as a named hypothesis, so the file still has a
  clean interface if the leg-1+2 module is ever replaced.

  WHAT IS NEW IN THIS FILE.

  1. `solvable_zState` : the task started at `z = 0 1^(n-1)` is SOLVABLE.  This is needed and is
     easy to miss: `minLen` (hence `Dist`) is `0` on an unsolvable task, so any LOWER bound on
     `Dist (zState n)` presupposes solvability.  Witness `seedUp :: tailPlan`: `seedUp` is guarded
     `x 0 = false`, which `z` satisfies, and sets `x 0 := true`, i.e. it reaches the all-ones state.

  2. `shift_self` : `minLen (Tail hM) <= Dist (two_le_succ_succ M) (zState (two_le_succ_succ M))`
     -- leg 3 in the `Dist` form, UNCONDITIONAL, from `Shift.tail_self_similarity` plus
     `zState (M+2) = zst M` (`zState_eq_zst`).  Consequently the plan-split hypothesis `hlegs` of
     `Shift.minLen_Tail_shift` is not needed: `h12` alone yields the induction step, because `h12`
     already pays `(n-1) + (n-2) = 2M+1` before `z`.

  3. the two bases `minLen (Tail 4) = 6` and `minLen (Tail 5) = 10`, taken verbatim from
     `TwoGoalFinite.N4/N5` (`base4`, `base5`, and the numeral forms `base4_six`, `base5_ten`).

  4. `tail_bound_of_step` : the generic two-step strong induction over the index `n` itself
     (`n -> n + 2`), with the step `tri_shift`-shaped arithmetic discharged by `omega`; then
     `tail_bound_of_h12` / `tail_bound_of_hlegs` instantiate it.  Bases `n = 4, 5`, step `n -> n+2`.

  5. `tail_law_of_h12` and `two_goal_law_of_h12` : the two TARGET theorems, with `h12` named, and
     the same from the plan-split (cut) form (`tail_law_of_cut`, `two_goal_law_of_cut`), from
     leg 2 alone (`tail_law_of_h2`, `two_goal_law_of_h2`) and from `hlegs`
     (`tail_bound_of_hlegs`), so the file composes with whichever shape direction 1 delivers.

  NOT DONE HERE, BY DESIGN: `h12` itself (legs 1+2 combined) is direction 1's piece.

  Axioms: propext, Classical.choice, Quot.sound.  Every proof is closed.
-/
import Strips11.HLegs
import Strips11.TwoGoalFinite

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Strips11
namespace M2B

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M9
open Strips11.M4A
open Strips11.Shift

variable {n : ℕ}

theorem zState_eq_zst (M : ℕ) :
    zState (n := M + 2) (two_le_succ_succ M) = zst M := by
  funext i
  simp only [zState, zst]
  by_cases h : i.val = 0
  · simp [h]
  · simp [h]

theorem seedUp_mem_acts (hn : 2 ≤ n) :
    seedUp (by omega : 0 < n) ∈ (T hn).acts := by
  simp only [T_acts]
  refine List.mem_toFinset.mpr ?_
  simp only [plan, roundA0]
  simp

theorem step_seedUp_zState (hn : 2 ≤ n) :
    step (zState hn) (seedUp (by omega : 0 < n)) = (fun _ => true) := by
  funext i
  show step (zState hn) (seedUp (by omega : 0 < n)) i = true
  by_cases h : i.val = 0
  · have hie : i = (seedUp (by omega : 0 < n)).eff.var := by
      apply Fin.ext
      show i.val = 0
      exact h
    rw [step_of_eq _ _ hie]
    rfl
  · have hne : i ≠ (seedUp (by omega : 0 < n)).eff.var := by
      intro hh
      apply h
      have h2 : ((seedUp (by omega : 0 < n)).eff.var : Fin n).val = 0 := rfl
      rw [← hh] at h2
      exact h2
    rw [step_of_ne _ _ hne]
    show zState hn i = true
    simp only [zState]
    rw [decide_eq_true_iff]
    exact h

theorem tail_valid_from_z (hn : 2 ≤ n) :
    (Tail hn).Valid (zState hn) (seedUp (by omega : 0 < n) :: tailPlan hn) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Tail_acts]
    exact seedUp_mem_acts hn
  · show zState hn ⟨0, by omega⟩ = false
    exact (zState_apply hn _).mpr rfl
  · rw [step_seedUp_zState hn]
    exact (tail_solves hn).1

theorem run_seedUp_tailPlan (hn : 2 ≤ n) :
    run (zState hn) (seedUp (by omega : 0 < n) :: tailPlan hn)
      = run (fun _ => true) (tailPlan hn) := by
  simp only [run, step_seedUp_zState hn]

theorem solvable_zState (hn : 2 ≤ n) : (StartTask hn (zState hn)).Solvable := by
  refine ⟨seedUp (by omega : 0 < n) :: tailPlan hn, ?_⟩
  have hv := tail_valid_from_z hn
  have hg : ∀ l ∈ (Tail hn).goal,
      (run (zState hn) (seedUp (by omega : 0 < n) :: tailPlan hn)).Sat l := by
    intro l hl
    have h2 := (tail_solves hn).2 l hl
    rwa [run_seedUp_tailPlan hn]
  exact solves_congr (T := Tail hn) (T' := StartTask hn (zState hn)) (by rfl) (by rfl) (by rfl) hv hg

theorem shift_self (M : ℕ) (hM : 2 ≤ M) :
    minLen (Tail hM) ≤ M4A.Dist (two_le_succ_succ M) (zState (two_le_succ_succ M)) := by
  have hm : (2:ℕ) ≤ M + 2 := two_le_succ_succ M
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (solvable_zState hm)
  have hz : zState (n := M + 2) hm = zst M := zState_eq_zst M
  have hv : (Tail hm).Valid (zst M) π := by
    rw [← hz]
    exact valid_acts (T := StartTask hm (zState hm)) (T' := Tail hm) (by rfl) hπ.1
  have hg : ∀ l ∈ goalF hm, (run (zst M) π).Sat l := by
    intro l hl
    rw [← hz]
    exact hπ.2 l hl
  have h := tail_self_similarity hM hv hg
  simp only [M4A.Dist]
  omega

/-! ### Definitional transport between `M4A`'s vocabulary and `IvCross`'s

  These are definitions read the same way twice, not new mathematics; they exist so that a
  leg-2 statement phrased in `IvCross`'s `Src`/`Tgt`/`SrcTask` becomes a statement about
  `Dist`/`zState`/`sufZero`/`StartTask`. -/

theorem zState_eq_Tgt (hn : 2 ≤ n) : zState hn = M1Iv.Tgt n := by
  funext i
  simp only [zState, M1Iv.Tgt]
  by_cases h : i.val = 0
  · simp [h]
  · simp [h]

theorem sufZero_eq_Src (hn : 2 ≤ n) : sufZero hn = M1Iv.Src n := by
  funext i
  simp only [sufZero, M1Iv.Src]
  by_cases h : i.val = n - 1
  · simp [h]
  · simp [h]

theorem SrcTask_acts_eq (hn : 2 ≤ n) : (M1Iv.SrcTask hn).acts = (StartTask hn (sufZero hn)).acts :=
  rfl

theorem SrcTask_goal_eq (hn : 2 ≤ n) : (M1Iv.SrcTask hn).goal = (StartTask hn (sufZero hn)).goal :=
  rfl

theorem srcTask_eq_startTask (hn : 2 ≤ n) : M1Iv.SrcTask hn = StartTask hn (sufZero hn) := by
  have hS : M1Iv.Src n = sufZero hn := (sufZero_eq_Src hn).symm
  have hg : (T hn).goal = goalF hn := rfl
  have hinit : (M1Iv.SrcTask hn).init = (StartTask hn (sufZero hn)).init := by
    show M1Iv.Src n = sufZero hn
    exact hS
  have hgoal : (M1Iv.SrcTask hn).goal = (StartTask hn (sufZero hn)).goal := by
    show (T hn).goal = goalF hn
    exact hg
  have hacts : (M1Iv.SrcTask hn).acts = (StartTask hn (sufZero hn)).acts := rfl
  cases hinit
  cases hgoal
  cases hacts
  rfl

theorem solvable_srcTask_iff (hn : 2 ≤ n) :
    (M1Iv.SrcTask hn).Solvable ↔ (StartTask hn (sufZero hn)).Solvable := by
  rw [srcTask_eq_startTask hn]

/-! ### The two finite bases, from `TwoGoalFinite` -/

theorem base4 : 4 * (4 - 1) / 2 ≤ minLen (Tail (n := 4) (by omega)) :=
  TwoGoalFinite.N4.tail_law

theorem base5 : 5 * (5 - 1) / 2 ≤ minLen (Tail (n := 5) (by omega)) :=
  TwoGoalFinite.N5.tail_law

theorem base4_six : 6 ≤ minLen (Tail (n := 4) (by omega)) := by
  have h : (6:ℕ) = 4 * (4 - 1) / 2 := by norm_num
  rw [h]
  exact base4

theorem base5_ten : 10 ≤ minLen (Tail (n := 5) (by omega)) := by
  have h : (10:ℕ) = 5 * (5 - 1) / 2 := by norm_num
  rw [h]
  exact base5

theorem base4_eq : minLen (Tail (n := 4) (by omega)) = 6 :=
  TwoGoalFinite.N4.minLen_Tail

theorem base5_eq : minLen (Tail (n := 5) (by omega)) = 10 :=
  TwoGoalFinite.N5.minLen_Tail

/-! ### A generic two-step strong induction -/

theorem tail_bound_of_step
    (hstep : ∀ (M : ℕ) (hM : 2 ≤ M), M * (M - 1) / 2 ≤ minLen (Tail hM) →
      (M + 2) * (M + 1) / 2 ≤ minLen (Tail (two_le_succ_succ M))) :
    ∀ (M : ℕ) (hM : 2 ≤ M), 4 ≤ M → M * (M - 1) / 2 ≤ minLen (Tail hM) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM h4
    rcases Nat.lt_or_ge M 6 with hlt | hge
    · interval_cases M
      · exact base4
      · exact base5
    · obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
      have hk : 2 ≤ k := by omega
      have hk4 : 4 ≤ k := by omega
      exact hstep k hk (ih k (by omega) hk hk4)

/-! ### The induction step from leg 3 alone plus the combined legs 1+2 -/

theorem step_of_h12
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (zState hm) ≤ minLen (Tail hm)) :
    ∀ (M : ℕ) (hM : 2 ≤ M), M * (M - 1) / 2 ≤ minLen (Tail hM) →
      (M + 2) * (M + 1) / 2 ≤ minLen (Tail (two_le_succ_succ M)) := by
  intro M hM hIH
  have h12M := h12 (M + 2) (two_le_succ_succ M) (by omega)
  have hsh := shift_self M hM
  have harith := tri_shift M
  omega

/-! ### The induction step from legs 1+2 in the plan-split form of `minLen_Tail_shift` -/

theorem step_of_hlegs
    (hlegs : ∀ (M : ℕ) (hM : 2 ≤ M) (π : List (Action (Fin (M + 2)))),
      (Tail (two_le_succ_succ M)).Valid (fun _ => true) π →
      (∀ l ∈ goalF (two_le_succ_succ M), (run (fun _ => true) π).Sat l) →
      ∃ (π₁ π₂ : List (Action (Fin (M + 2)))),
        π = π₁ ++ π₂ ∧ 2 * M + 1 ≤ π₁.length ∧ run (fun _ => true) π₁ = zst M ∧
        (Tail (two_le_succ_succ M)).Valid (zst M) π₂ ∧
        (∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π₂).Sat l)) :
    ∀ (M : ℕ) (hM : 2 ≤ M), M * (M - 1) / 2 ≤ minLen (Tail hM) →
      (M + 2) * (M + 1) / 2 ≤ minLen (Tail (two_le_succ_succ M)) :=
  fun M hM hIH => tail_bound_step hM hIH (hlegs M hM)

/-! ### The cut form of legs 1+2 implies the distance form `h12` -/

theorem h12_of_cut
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (StartTask hm (fun _ => true)).Solves π →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (fun _ => true) π₁ = zState hm ∧
        (m - 1) + (m - 2) ≤ π₁.length) :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (zState hm) ≤ minLen (Tail hm) :=
  fun m hm h4 => Dist_ge_of_cross hm (solvable_allOnes hm) (hcut m hm h4)

/-- The cut form of legs 1+2 also gives the plan-split hypothesis of `minLen_Tail_shift`. -/
theorem hlegs_of_cut
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (Tail hm).Valid (fun _ => true) π →
      (∀ l ∈ goalF hm, (run (fun _ => true) π).Sat l) →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (fun _ => true) π₁ = zState hm ∧
        (m - 1) + (m - 2) ≤ π₁.length) :
    ∀ (M : ℕ) (hM : 2 ≤ M) (π : List (Action (Fin (M + 2)))),
      (Tail (two_le_succ_succ M)).Valid (fun _ => true) π →
      (∀ l ∈ goalF (two_le_succ_succ M), (run (fun _ => true) π).Sat l) →
      ∃ (π₁ π₂ : List (Action (Fin (M + 2)))),
        π = π₁ ++ π₂ ∧ 2 * M + 1 ≤ π₁.length ∧ run (fun _ => true) π₁ = zst M ∧
        (Tail (two_le_succ_succ M)).Valid (zst M) π₂ ∧
        (∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π₂).Sat l) := by
  intro M hM π hv hg
  have hm : (2:ℕ) ≤ M + 2 := two_le_succ_succ M
  obtain ⟨π₁, π₂, hsplit, hz, hlen⟩ := hcut (M + 2) hm (by omega) π hv hg
  have hz' : run (fun _ => true) π₁ = zst M := by
    rw [hz, zState_eq_zst M]
  have hv' : (Tail hm).Valid (fun _ => true) (π₁ ++ π₂) := by rw [← hsplit]; exact hv
  have hv2 : (Tail hm).Valid (run (fun _ => true) π₁) π₂ := (task_valid_append hv').2
  have hg2 : ∀ l ∈ goalF hm, (run (run (fun _ => true) π₁) π₂).Sat l := by
    intro l hl
    have h2 := hg l hl
    rw [hsplit, run_append'] at h2
    exact h2
  refine ⟨π₁, π₂, hsplit, by omega, hz', ?_, ?_⟩
  · simpa only [hz'] using hv2
  · simpa only [hz'] using hg2

/-! ### The tail law and the two-goal law, from `h12` -/

theorem tail_bound_of_h12
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (zState hm) ≤ minLen (Tail hm)) :
    ∀ (M : ℕ) (hM : 2 ≤ M), 4 ≤ M → M * (M - 1) / 2 ≤ minLen (Tail hM) :=
  tail_bound_of_step (step_of_h12 h12)

theorem tail_bound_of_hlegs
    (hlegs : ∀ (M : ℕ) (hM : 2 ≤ M) (π : List (Action (Fin (M + 2)))),
      (Tail (two_le_succ_succ M)).Valid (fun _ => true) π →
      (∀ l ∈ goalF (two_le_succ_succ M), (run (fun _ => true) π).Sat l) →
      ∃ (π₁ π₂ : List (Action (Fin (M + 2)))),
        π = π₁ ++ π₂ ∧ 2 * M + 1 ≤ π₁.length ∧ run (fun _ => true) π₁ = zst M ∧
        (Tail (two_le_succ_succ M)).Valid (zst M) π₂ ∧
        (∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π₂).Sat l)) :
    ∀ (M : ℕ) (hM : 2 ≤ M), 4 ≤ M → M * (M - 1) / 2 ≤ minLen (Tail hM) :=
  tail_bound_of_step (step_of_hlegs hlegs)

/-- `tail_law`: the tail lower bound is the tail law, modulo `h12`. -/
theorem tail_law_of_h12 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (zState hm) ≤ minLen (Tail hm)) :
    minLen (Tail hn) = n * (n - 1) / 2 :=
  le_antisymm (minLen_Tail_le hn) (tail_bound_of_h12 h12 n hn h4)

/-- `two_goal_law`: the two-goal law, modulo `h12`. -/
theorem two_goal_law_of_h12 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h12 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (zState hm) ≤ minLen (Tail hm)) :
    minLen (T hn) = n * (n + 1) / 2 := by
  have hlow := tail_bound_of_h12 h12 n hn h4
  have hup := minLen_le_tri hn
  have hT := minLen_T_eq hn
  have hsplit := tri_split (n := n) (by omega : 1 ≤ n)
  omega

/-- The same two laws when legs 1+2 are supplied in the plan-split (cut) form. -/
theorem tail_law_of_cut (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (StartTask hm (fun _ => true)).Solves π →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (fun _ => true) π₁ = zState hm ∧
        (m - 1) + (m - 2) ≤ π₁.length) :
    minLen (Tail hn) = n * (n - 1) / 2 :=
  tail_law_of_h12 hn h4 (h12_of_cut hcut)

theorem two_goal_law_of_cut (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (hcut : ∀ (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ≤ m) (π : List (Action (Fin m))),
      (StartTask hm (fun _ => true)).Solves π →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (fun _ => true) π₁ = zState hm ∧
        (m - 1) + (m - 2) ≤ π₁.length) :
    minLen (T hn) = n * (n + 1) / 2 :=
  two_goal_law_of_h12 hn h4 (h12_of_cut hcut)

/-! ### The same from leg 2 alone (leg 1 is already a theorem) -/

theorem h12_of_h2
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + M4A.Dist hm (zState hm) ≤ M4A.Dist hm (sufZero hm)) :
    ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 1) + (m - 2) + M4A.Dist hm (zState hm) ≤ minLen (Tail hm) := by
  intro m hm h4
  have hl1 := dist_allOnes_ge hm h4
  have hl2 := h2 m hm h4
  have hDt : M4A.Dist hm (fun _ => true) = minLen (Tail hm) := rfl
  omega

theorem tail_law_of_h2 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + M4A.Dist hm (zState hm) ≤ M4A.Dist hm (sufZero hm)) :
    minLen (Tail hn) = n * (n - 1) / 2 :=
  tail_law_of_h12 hn h4 (h12_of_h2 h2)

theorem two_goal_law_of_h2 (hn : 2 ≤ n) (h4 : 4 ≤ n)
    (h2 : ∀ (m : ℕ) (hm : 2 ≤ m), 4 ≤ m →
      (m - 2) + M4A.Dist hm (zState hm) ≤ M4A.Dist hm (sufZero hm)) :
    minLen (T hn) = n * (n + 1) / 2 :=
  two_goal_law_of_h12 hn h4 (h12_of_h2 h2)



/-! ### THE TWO-GOAL LAW, CLOSED

  `M4H.hlegs` is legs 1 + 2, hypothesis free.  Everything else is above. -/

/-- **THE TAIL LAW**: `minLen (Tail n) = n (n-1) / 2` for every `n >= 4`, no hypotheses. -/
theorem tail_law (hn : 2 ≤ n) (h4 : 4 ≤ n) : minLen (Tail hn) = n * (n - 1) / 2 :=
  tail_law_of_h12 hn h4 M4H.hlegs

/-- **THE TWO-GOAL LAW**: `minLen (T n) = n (n+1) / 2` for every `n >= 4`, no hypotheses. -/
theorem two_goal_law (hn : 2 ≤ n) (h4 : 4 ≤ n) : minLen (T hn) = n * (n + 1) / 2 :=
  two_goal_law_of_h12 hn h4 M4H.hlegs

/-- The tail lower bound on its own. -/
theorem tail_bound (hn : 2 ≤ n) (h4 : 4 ≤ n) : n * (n - 1) / 2 ≤ minLen (Tail hn) :=
  tail_bound_of_h12 M4H.hlegs n hn h4

/-- The same induction run through `Shift.tail_bound_step` with `M4H.hlegs_shift` (the plan-split
form), i.e. the route named in the brief; it agrees with the one above. -/
theorem tail_bound_via_shift_hlegs (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    n * (n - 1) / 2 ≤ minLen (Tail hn) :=
  tail_bound_of_hlegs M4H.hlegs_shift n hn h4

/-! ### Consistency with the independent finite certificates

  Each pair below is the same `Prop`, so `TwoGoalFinite`'s kernel-computed value and the all-`n` law
  are cross-checked against each other at `n = 4` and `n = 9`. -/

example : minLen (T (n := 4) (by omega)) = 10 := two_goal_law (by omega) (by omega)
example : minLen (T (n := 4) (by omega)) = 10 := TwoGoalFinite.N4.minLen_T
example : minLen (T (n := 9) (by omega)) = 45 := two_goal_law (by omega) (by omega)
example : minLen (T (n := 9) (by omega)) = 45 := TwoGoalFinite.N9.minLen_T
example : minLen (Tail (n := 4) (by omega)) = 6 := tail_law (by omega) (by omega)
example : minLen (Tail (n := 4) (by omega)) = 6 := TwoGoalFinite.N4.minLen_Tail
example : minLen (Tail (n := 9) (by omega)) = 36 := tail_law (by omega) (by omega)
example : minLen (Tail (n := 9) (by omega)) = 36 := TwoGoalFinite.N9.minLen_Tail

#print axioms Strips11.M2B.zState_eq_zst
#print axioms Strips11.M2B.seedUp_mem_acts
#print axioms Strips11.M2B.step_seedUp_zState
#print axioms Strips11.M2B.tail_valid_from_z
#print axioms Strips11.M2B.run_seedUp_tailPlan
#print axioms Strips11.M2B.solvable_zState
#print axioms Strips11.M2B.shift_self
#print axioms Strips11.M2B.zState_eq_Tgt
#print axioms Strips11.M2B.sufZero_eq_Src
#print axioms Strips11.M2B.SrcTask_acts_eq
#print axioms Strips11.M2B.SrcTask_goal_eq
#print axioms Strips11.M2B.srcTask_eq_startTask
#print axioms Strips11.M2B.solvable_srcTask_iff
#print axioms Strips11.M2B.base4
#print axioms Strips11.M2B.base5
#print axioms Strips11.M2B.base4_six
#print axioms Strips11.M2B.base5_ten
#print axioms Strips11.M2B.base4_eq
#print axioms Strips11.M2B.base5_eq
#print axioms Strips11.M2B.tail_bound_of_step
#print axioms Strips11.M2B.step_of_h12
#print axioms Strips11.M2B.step_of_hlegs
#print axioms Strips11.M2B.h12_of_cut
#print axioms Strips11.M2B.hlegs_of_cut
#print axioms Strips11.M2B.tail_bound_of_h12
#print axioms Strips11.M2B.tail_bound_of_hlegs
#print axioms Strips11.M2B.tail_law_of_h12
#print axioms Strips11.M2B.two_goal_law_of_h12
#print axioms Strips11.M2B.tail_law_of_cut
#print axioms Strips11.M2B.two_goal_law_of_cut
#print axioms Strips11.M2B.h12_of_h2
#print axioms Strips11.M2B.tail_law_of_h2
#print axioms Strips11.M2B.two_goal_law_of_h2
#print axioms Strips11.M2B.tail_law
#print axioms Strips11.M2B.two_goal_law
#print axioms Strips11.M2B.tail_bound
#print axioms Strips11.M2B.tail_bound_via_shift_hlegs

end M2B
end Strips11
