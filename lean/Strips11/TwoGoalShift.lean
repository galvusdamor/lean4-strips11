/-
  LEG 3 OF THE TWO-GOAL LAW, CLOSED: THE INDEX SHIFT (a `T n`-plan from `z` contains an `(n-2)`-plan).

  Setting.  `z = 0 1^(n-1)` (position `0` false, everything else true); the middle block is
  `x 1 .. x (n-2)`, identified with `Fin M` for `M = n-2` by `emb k = k+1`.

  MAIN RESULT.

      tail_self_similarity (hM : 2 <= M) :
        (Tail (M+2)).Valid (zst M) pi  ->  goal reached by `pi`
        ->  minLen (Tail M) <= pi.length

  i.e. any plan of the `(M+2)`-instance that starts at `z` and reaches a goal state is at least as long
  as a whole shortest plan of the `M`-instance.  In the `n`-instance (`M = n-2`) this is exactly
  `d(z, goal) >= minLen (Tail (n-2)) = tri (n-3)`; by the verified BFS table it is TIGHT.

      minLen_Tail_shift : with legs 1 and 2 as a named hypothesis (every solving plan from the
        all-ones state splits at `z` with prefix length `>= 2*M+1`, i.e. `(n-1) + (n-2)`),
        `minLen (Tail M) + (2*M+1) <= minLen (Tail (M+2))` -- the strong-induction step.

  HOW IT IS PROVED.  Three layers.

  1. `step_case`: every family action, read on the middle block, is either a no-op or a step of the
     `(M)`-instance.  This is a case bash over the six `Shaped2` shapes and is where all the index
     arithmetic is; the mixed cases (guard at position `0` or `n-1`, effect inside the middle) are
     handled adaptively -- `seedUp`-or-skip, `seedDn`-or-skip -- because the effect value is already
     known from the current state.

  2. `shift_aux` / `shift_solves` / `leg3_from_z`: the same for a whole plan, with `length` only
     shrinking.  One structural point is load-bearing here: the shift is NOT closed on
     `(Tail n).acts`, because `seedDn` writes `x (n-2)` -- the LAST middle variable -- and no action
     of the `(n-2)`-instance writes its last variable.  So the target of the projection is the
     shift-closed task `ETask m = (Tail m).acts u {zeroLast}` with
     `zeroLast : x (m-1) := false` guarded by `x (m-1) = true` (this is exactly the image of `seedDn`).

  3. `erase_zeroLast` / `minLen_Tail_le_ETask`: `zeroLast` is useless, so the relaxation is removed
     and leg 3 lands in `Tail` itself.  In a `Tail` run the last variable is `true` throughout
     (`last_no_zero`), no family action is guarded negatively there (`pre_last_true`, from the
     `GoodGuard` analysis of the four action lists), and the goal does not ask for the last variable
     to be `false`, so deleting every `zeroLast` from a valid `ETask` plan keeps it valid.

  Integration: single module, one fully qualified import, everything in `Strips11.Shift`; copy to
  `lean/Strips11/TwoGoalShift.lean` as is.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalTail

set_option maxHeartbeats 2000000

namespace Strips11
namespace Shift

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M9
open Strips11.M4B

/-! ### The shift-closed action set -/

/-- The extra action of the shift-closed family: `x (n-1) := false` guarded by `x (n-1) = true`. -/
def zeroLast (hn : 2 ≤ n) : Action (Fin n) :=
  ⟨⟨⟨n - 1, by omega⟩, true⟩, ⟨⟨n - 1, by omega⟩, false⟩⟩

/-- The shift-closed action set: the family actions of `Tail n` plus `zeroLast`. -/
noncomputable def Eacts (hn : 2 ≤ n) : Finset (Action (Fin n)) :=
  (Tail hn).acts ∪ {zeroLast hn}

theorem mem_Eacts_of_acts {hn : 2 ≤ n} {a : Action (Fin n)} (h : a ∈ (Tail hn).acts) :
    a ∈ Eacts hn := Finset.mem_union_left _ h

theorem mem_Eacts_zeroLast {hn : 2 ≤ n} : zeroLast hn ∈ Eacts hn :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Every `Tail` action is in the shift-closed set. -/
theorem acts_subset_Eacts {hn : 2 ≤ n} {a : Action (Fin n)} (h : a ∈ (Tail hn).acts) :
    a ∈ Eacts hn := mem_Eacts_of_acts h

/-- **The key alternative for the simulation**: an action of `Eacts` is either one of the six family
shapes or the extra action `zeroLast`. -/
theorem shaped_or_eq_of_mem_Eacts {hn : 2 ≤ n} {a : Action (Fin n)} (h : a ∈ Eacts hn) :
    Shaped2 a ∨ a = zeroLast hn := by
  rcases Finset.mem_union.mp h with h | h
  · exact Or.inl (shaped2_of_mem_acts hn (by rwa [Tail_acts] at h))
  · exact Or.inr (by simpa using h)

/-- The shift-closed task: all ones, the two goal literals, the shift-closed action set. -/
noncomputable def ETask (hn : 2 ≤ n) : Task (Fin n) :=
  { init := fun _ => true, goal := goalF hn, acts := Eacts hn }

@[simp] theorem ETask_init (hn : 2 ≤ n) : (ETask hn).init = fun _ => true := rfl
@[simp] theorem ETask_goal (hn : 2 ≤ n) : (ETask hn).goal = goalF hn := rfl
@[simp] theorem ETask_acts (hn : 2 ≤ n) : (ETask hn).acts = Eacts hn := rfl

/-- Validity is monotone in the action set. -/
theorem valid_mono {T T' : Task (Fin n)} (h : ∀ a, a ∈ T.acts → a ∈ T'.acts) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → T'.Valid s π
  | _, [], hv => hv
  | s, a :: t, hv => by
      obtain ⟨ha, hsat, hrec⟩ := hv
      exact ⟨h a ha, hsat, valid_mono h hrec⟩

/-- **`ETask` is a relaxation of `Tail`**: its action set is larger, so a lower bound for `ETask`
implies the same bound for `Tail`. -/
theorem minLen_ETask_le_minLen_Tail (hn : 2 ≤ n) : minLen (ETask hn) ≤ minLen (Tail hn) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (tail_solvable hn)
  have hv : (ETask hn).Valid (ETask hn).init π := by
    rw [ETask_init]
    exact valid_mono (fun a ha => mem_Eacts_of_acts ha) hπ.1
  have hg : ∀ l ∈ (ETask hn).goal, (run (ETask hn).init π).Sat l := by
    rw [ETask_init, ETask_goal]
    exact hπ.2
  have := minLen_le (T := ETask hn) ⟨hv, hg⟩
  omega

/-- **The `ETask` bound implies the target bound** for `Tail`. -/
theorem tail_bound_of_etask_bound (hn : 2 ≤ n) (h : n * (n - 1) / 2 ≤ minLen (ETask hn)) :
    n * (n - 1) / 2 ≤ minLen (Tail hn) :=
  le_trans h (minLen_ETask_le_minLen_Tail hn)

/-! ### Membership of the projected actions in the small action set -/

/-- Every element of `upChain a M` is `up (a+k)` for some `k < M`. -/
theorem mem_upChain {m : ℕ} : ∀ (M a : ℕ) (h : a + M < m) {i k : ℕ} (hi : i + 1 < m),
    i = a + k → k < M → up (n := m) i hi ∈ upChain (n := m) a M h
  | 0, a, h, i, k, hi, h1, h2 => by omega
  | M + 1, a, h, i, k, hi, h1, h2 => by
      rw [upChain, List.mem_append]
      by_cases hk : k = M
      · right
        rw [List.mem_singleton]
        have hie : i = a + M := by omega
        subst hie
        rfl
      · left
        exact mem_upChain M a (by omega) hi (by omega) (by omega)

/-- Every element of `dnChain t M` is `dn (t+1-k)` for some `k < M`. -/
theorem mem_dnChain {m : ℕ} : ∀ (M t : ℕ) (h : t + 1 < m) (hm : M ≤ t + 1) {i k : ℕ}
    (hi : i < m), i + k = t + 1 → k < M → dn (n := m) i hi ∈ dnChain (n := m) t M h hm
  | 0, t, h, hm, i, k, hi, h1, h2 => by omega
  | M + 1, t, h, hm, i, k, hi, h1, h2 => by
      rw [dnChain, List.mem_append]
      by_cases hk : k = M
      · right
        rw [List.mem_singleton]
        have hie : i = t - M + 1 := by omega
        subst hie
        rfl
      · left
        exact mem_dnChain M t (by omega) (by omega) hi (by omega) (by omega)

theorem mem_acts_up {m : ℕ} (hm : 2 ≤ m) {i : ℕ} (hi : i + 1 < m) :
    up (n := m) i hi ∈ (Tail hm).acts := by
  rw [Tail_acts]
  refine mem_roundA0_acts hm (a := up (n := m) i hi) ?_
  rw [roundA0]
  refine List.mem_cons_of_mem _ (mem_upChain (m := m) (M := m - 1) (a := 0) (k := i) (by omega) hi ?_ ?_)
  · show i = 0 + i
    omega
  · omega

theorem mem_acts_dn {m : ℕ} (hm : 2 ≤ m) (h4 : 3 ≤ m) {i : ℕ} (hi : i < m) (h1 : 1 ≤ i)
    (h2 : i ≤ m - 2) : dn (n := m) i hi ∈ (Tail hm).acts := by
  rw [Tail_acts]
  refine mem_tailPlan_acts hm (a := dn (n := m) i hi) ?_
  rw [tailPlan]
  refine List.mem_append_left _ ?_
  rw [roundB0, dif_pos (by omega : 3 ≤ m)]
  refine List.mem_cons_of_mem _ (mem_dnChain (m := m) (M := m - 2) (t := m - 3) (k := m - 2 - i)
    (by omega) (by omega) hi ?_ (by omega))
  omega

theorem stages_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : k + 1 ≤ (m - 1) / 2) :
    stages (n := m) hm (k + 1) hk
      = stages (n := m) hm k (by omega)
        ++ roundAj (n := m) (k + 1) (by omega) (by omega)
        ++ roundBj' (n := m) (k + 1) (by omega) := rfl

/-- One more round only adds actions. -/
theorem stages_le_succ {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k + 1 ≤ (m - 1) / 2) :
    ∀ a ∈ stages (n := m) hm k (by omega), a ∈ stages (n := m) hm (k + 1) hk := by
  intro a ha
  rw [stages_succ (hm := hm) k hk]
  exact List.mem_append_left _ (List.mem_append_left _ ha)

/-- `stages` is monotone in the number of rounds. -/
theorem stages_mono {m : ℕ} (hm : 2 ≤ m) :
    ∀ (J k : ℕ) (hJ : J ≤ (m - 1) / 2) (hk : k ≤ (m - 1) / 2), k ≤ J →
      ∀ a ∈ stages (n := m) hm k hk, a ∈ stages (n := m) hm J hJ
  | 0, k, hJ, hk, hle, a, ha => by
      have hk0 : k = 0 := by omega
      subst hk0
      rw [stages] at ha
      exact absurd ha (by simp)
  | J + 1, k, hJ, hk, hle, a, ha => by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        rw [stages] at ha
        exact absurd ha (by simp)
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        by_cases heq : k' + 1 = J + 1
        · have hkJ : k' = J := by omega
          subst hkJ
          exact ha
        · have hle' : k' + 1 ≤ J := by omega
          rw [stages_succ (hm := hm) J hJ]
          exact List.mem_append_left _ (List.mem_append_left _
            (stages_mono hm J (k' + 1) (by omega) hk hle' a ha))

theorem mem_acts_jumpUp_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (h2 : 2 * (k + 1) ≤ m - 1) :
    jumpUp (n := m) (k + 1) (by omega) h2 ∈ (Tail hm).acts := by
  rw [Tail_acts]
  refine mem_tailPlan_acts hm (a := jumpUp (n := m) (k + 1) (by omega) h2) ?_
  rw [tailPlan]
  refine List.mem_append_right _ ?_
  refine stages_mono hm ((m - 1) / 2) (k + 1) (by omega) (by omega) (by omega) _ ?_
  rw [stages_succ (hm := hm) k (by omega)]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))

theorem mem_acts_jumpDn_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (h2 : 2 * (k + 1) ≤ m - 2) :
    jumpDn (n := m) (k + 1) (by omega) h2 ∈ (Tail hm).acts := by
  rw [Tail_acts]
  refine mem_tailPlan_acts hm (a := jumpDn (n := m) (k + 1) (by omega) h2) ?_
  rw [tailPlan]
  refine List.mem_append_right _ ?_
  refine stages_mono hm ((m - 1) / 2) (k + 1) (by omega) (by omega) (by omega) _ ?_
  rw [stages_succ (hm := hm) k (by omega)]
  refine List.mem_append_right _ ?_
  rw [roundBj', dif_pos (by omega : 2 * (k + 1) ≤ m - 2)]
  exact List.mem_cons_self ..

theorem mem_acts_jumpUp {m : ℕ} (hm : 2 ≤ m) {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ m - 1) :
    jumpUp (n := m) j h1 h2 ∈ (Tail hm).acts := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact mem_acts_jumpUp_succ hm k (by omega)

theorem mem_acts_jumpDn {m : ℕ} (hm : 2 ≤ m) {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ m - 2) :
    jumpDn (n := m) j h1 h2 ∈ (Tail hm).acts := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact mem_acts_jumpDn_succ hm k (by omega)

theorem mem_acts_seedUp {m : ℕ} (hm : 2 ≤ m) : seedUp (n := m) (by omega) ∈ (Tail hm).acts := by
  rw [Tail_acts]
  refine mem_roundA0_acts hm (a := seedUp (n := m) (by omega)) ?_
  rw [roundA0]
  exact List.mem_cons_self ..

theorem mem_acts_seedDn {m : ℕ} (hm : 2 ≤ m) : seedDn (n := m) (by omega) ∈ (Tail hm).acts := by
  rw [Tail_acts]
  refine mem_tailPlan_acts hm (a := seedDn (n := m) (by omega)) ?_
  rw [tailPlan]
  refine List.mem_append_left _ ?_
  rw [roundB0]
  by_cases h3 : 3 ≤ m
  · rw [dif_pos h3]
    exact List.mem_cons_self ..
  · rw [dif_neg h3]
    exact List.mem_cons_self ..

/-! ### The middle embedding -/

/-- The middle block of the `(M+2)`-instance: position `k` of the `M`-instance is position
`k+1` of the `(M+2)`-instance. -/
def emb (M : ℕ) (k : Fin M) : Fin (M + 2) := ⟨k.val + 1, by omega⟩

@[simp] theorem emb_val {M : ℕ} (k : Fin M) : (emb M k).val = k.val + 1 := rfl

theorem emb_inj {M : ℕ} {k k' : Fin M} (h : emb M k = emb M k') : k = k' := by
  have h' := congrArg Fin.val h
  simp only [emb_val] at h'
  exact Fin.ext (by omega)

/-- The `k`-th middle position is never position `0`. -/
theorem emb_ne_zero {M : ℕ} (k : Fin M) : emb M k ≠ (⟨0, by omega⟩ : Fin (M + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [emb_val] at h'
  omega

/-- The `k`-th middle position is never the last position. -/
theorem emb_ne_last {M : ℕ} (k : Fin M) : emb M k ≠ (⟨M + 1, by omega⟩ : Fin (M + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [emb_val] at h'
  have := k.isLt
  omega

/-- The identification of a middle position with its small index. -/
theorem emb_eq_iff {M : ℕ} {k : Fin M} {v : ℕ} (hv : v < M + 2) (hv1 : 1 ≤ v) (hv2 : v ≤ M) :
    emb M k = (⟨v, hv⟩ : Fin (M + 2)) ↔ k = (⟨v - 1, by omega⟩ : Fin M) := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    simp only [emb_val] at h'
    exact Fin.ext (by show k.val = v - 1; omega)
  · intro h
    subst h
    exact Fin.ext (by simp only [emb_val]; omega)

/-! ### Steps on the middle block -/

theorem step_apply {V : Type} [DecidableEq V] (s : State V) (a : Action V) (k : V) :
    step s a k = if k = a.eff.var then a.eff.val else s k := rfl

/-- A step whose effect is the middle position `b.eff.var` simulates on the middle block. -/
theorem sim_some {M : ℕ} (s : State (Fin (M + 2))) (s' : State (Fin M))
    (a : Action (Fin (M + 2))) (b : Action (Fin M)) (hcorr : ∀ k, s' k = s (emb M k))
    (hvar : a.eff.var = emb M b.eff.var) (hval : a.eff.val = b.eff.val) :
    ∀ k, step s a (emb M k) = step s' b k := by
  intro k
  rw [step_apply, step_apply, hvar, hval]
  by_cases h : emb M k = emb M b.eff.var
  · rw [if_pos h, if_pos (emb_inj h)]
  · rw [if_neg h, if_neg (fun hh => h (by rw [hh])), hcorr k]

/-- A step whose effect is outside the middle block leaves the middle alone. -/
theorem sim_none {M : ℕ} (s : State (Fin (M + 2))) (s' : State (Fin M))
    (a : Action (Fin (M + 2))) (hcorr : ∀ k, s' k = s (emb M k))
    (heff : ∀ k, emb M k ≠ a.eff.var) : ∀ k, step s a (emb M k) = s' k := by
  intro k
  rw [step_apply, if_neg (heff k), hcorr k]


/-- The middle is untouched when the effect is position `0`. -/
theorem skip_out_zero {M : ℕ} {s : State (Fin (M + 2))} {s' : State (Fin M)}
    {a : Action (Fin (M + 2))} (hcorr : ∀ k, s' k = s (emb M k))
    (h0 : a.eff.var = (⟨0, by omega⟩ : Fin (M + 2))) : ∀ k, step s a (emb M k) = s' k := by
  intro k
  rw [step_apply]
  have hne : emb M k ≠ a.eff.var := by rw [h0]; exact emb_ne_zero k
  rw [if_neg hne, hcorr k]

/-- The middle is untouched when the effect is the last position. -/
theorem skip_out_last {M : ℕ} {s : State (Fin (M + 2))} {s' : State (Fin M)}
    {a : Action (Fin (M + 2))} (hcorr : ∀ k, s' k = s (emb M k))
    (hl : a.eff.var = (⟨M + 1, by omega⟩ : Fin (M + 2))) : ∀ k, step s a (emb M k) = s' k := by
  intro k
  rw [step_apply]
  have hne : emb M k ≠ a.eff.var := by rw [hl]; exact emb_ne_last k
  rw [if_neg hne, hcorr k]

/-- The step is a no-op read on the middle when the small state already carries the effect value. -/
theorem skip_fix {M : ℕ} {s : State (Fin (M + 2))} {s' : State (Fin M)}
    {a : Action (Fin (M + 2))} (hcorr : ∀ k, s' k = s (emb M k)) {j : Fin M}
    (hv : a.eff.var = emb M j) (hfix : s' j = a.eff.val) :
    ∀ k, step s a (emb M k) = s' k := by
  intro k
  rw [step_apply]
  by_cases h : emb M k = a.eff.var
  · have hk : k = j := emb_inj (by rw [h, hv])
    rw [if_pos h, hk, hfix]
  · rw [if_neg h, hcorr k]

/-- **THE PER-ACTION SIMULATION LEMMA.**  Every family action, read on the middle block, is either a
no-op or a step of the shift-closed `M`-instance. -/
theorem step_case {M : ℕ} (hM : 2 ≤ M) (a : Action (Fin (M + 2))) (s : State (Fin (M + 2)))
    (s' : State (Fin M)) (hcorr : ∀ k, s' k = s (emb M k)) (hsat : s.Sat a.pre)
    (hsh : Shaped2 a) :
    (∀ k, step s a (emb M k) = s' k) ∨
      ∃ b : Action (Fin M), b ∈ Eacts hM ∧ s'.Sat b.pre ∧
        ∀ k, step s a (emb M k) = step s' b k := by
  rcases hsh with ⟨hv1, hp1, he1, hz1⟩ | ⟨hv2, hp2, he2, hz2⟩ | ⟨hp3, he3, hu3⟩
    | ⟨hp4, he4, hd4⟩ | ⟨hp5, he5, hj5, hs5⟩ | ⟨hp6, he6, hj6, hs6⟩
  · -- seedUp: writes position 0, the middle is untouched
    exact Or.inl (skip_out_zero hcorr (Fin.ext hz1))
  · -- seedDn: writes position `M` (the last middle variable) to `false`
    refine Or.inr ⟨zeroLast hM, mem_Eacts_zeroLast, ?_, ?_⟩
    · show s' (⟨M - 1, by omega⟩ : Fin M) = true
      rw [hcorr]
      have hfin : emb M (⟨M - 1, by omega⟩ : Fin M) = a.eff.var := by
        apply Fin.ext
        simp only [emb_val]
        omega
      rw [hfin, ← hv2, hsat, hp2]
    · refine sim_some s s' a (zeroLast hM) hcorr ?_ ?_
      · apply Fin.ext
        simp only [emb_val]
        dsimp only [zeroLast]
        omega
      · dsimp only [zeroLast]
        exact he2
  · -- up: `x (p+1) := true` guarded by `x p = true`
    by_cases hlast : a.eff.var.val = M + 1
    · exact Or.inl (skip_out_last hcorr (Fin.ext hlast))
    · have heffle : a.eff.var.val ≤ M := by have := a.eff.var.isLt; omega
      by_cases hpre0 : a.pre.var.val = 0
      · -- writes middle position 0 to `true`
        by_cases hs0 : s' (⟨0, by omega⟩ : Fin M) = true
        · exact Or.inl (skip_fix hcorr (j := ⟨0, by omega⟩) (by
            apply Fin.ext
            simp only [emb_val]
            omega) (by rw [he3]; exact hs0))
        · refine Or.inr ⟨seedUp (n := M) (by omega), mem_Eacts_of_acts (mem_acts_seedUp hM), ?_, ?_⟩
          · show s' (⟨0, by omega⟩ : Fin M) = false
            cases hbb : s' (⟨0, by omega⟩ : Fin M)
            · rfl
            · exact absurd hbb hs0
          · refine sim_some s s' a (seedUp (n := M) (by omega)) hcorr ?_ ?_
            · apply Fin.ext
              simp only [emb_val]
              dsimp only [seedUp]
              omega
            · dsimp only [seedUp]
              exact he3
      · -- `p >= 1`: the effect is at middle index `p`
        have hp1 : 1 ≤ a.pre.var.val := by omega
        have hpM : a.pre.var.val < M := by omega
        refine Or.inr ⟨up (n := M) (a.pre.var.val - 1) (by omega),
          mem_Eacts_of_acts (mem_acts_up hM (by omega)), ?_, ?_⟩
        · show s' (⟨a.pre.var.val - 1, by omega⟩ : Fin M) = true
          rw [hcorr]
          have hfin : emb M (⟨a.pre.var.val - 1, by omega⟩ : Fin M) = a.pre.var := by
            apply Fin.ext
            simp only [emb_val]
            omega
          rw [hfin, hsat, hp3]
        · refine sim_some s s' a (up (n := M) (a.pre.var.val - 1) (by omega)) hcorr ?_ ?_
          · apply Fin.ext
            simp only [emb_val]
            dsimp only [up]
            omega
          · dsimp only [up]
            exact he3
  · -- dn: `x (v-1) := false` guarded by `x v = false`
    by_cases hv0 : a.eff.var.val = 0
    · exact Or.inl (skip_out_zero hcorr (Fin.ext hv0))
    · have hv1 : 1 ≤ a.eff.var.val := by omega
      by_cases hvM : a.eff.var.val = M
      · -- writes the last middle variable to `false`
        by_cases hs : s' (⟨M - 1, by omega⟩ : Fin M) = true
        · refine Or.inr ⟨zeroLast hM, mem_Eacts_zeroLast, ?_, ?_⟩
          · show s' (⟨M - 1, by omega⟩ : Fin M) = true
            exact hs
          · refine sim_some s s' a (zeroLast hM) hcorr ?_ ?_
            · apply Fin.ext
              simp only [emb_val]
              dsimp only [zeroLast]
              omega
            · dsimp only [zeroLast]
              exact he4
        · refine Or.inl (skip_fix hcorr (j := ⟨M - 1, by omega⟩) ?_ ?_)
          · apply Fin.ext
            simp only [emb_val]
            omega
          · rw [he4]
            cases hbb : s' (⟨M - 1, by omega⟩ : Fin M)
            · rfl
            · exact absurd hbb hs
      · have hvM' : a.eff.var.val ≤ M - 1 := by omega
        by_cases hvM1 : a.eff.var.val = M - 1
        · -- writes middle position `M-2` to `false`
          by_cases hs : s' (⟨M - 2, by omega⟩ : Fin M) = true
          · refine Or.inr ⟨seedDn (n := M) (by omega),
              mem_Eacts_of_acts (mem_acts_seedDn hM), ?_, ?_⟩
            · show s' (⟨M - 2, by omega⟩ : Fin M) = true
              exact hs
            · refine sim_some s s' a (seedDn (n := M) (by omega)) hcorr ?_ ?_
              · apply Fin.ext
                simp only [emb_val]
                dsimp only [seedDn]
                omega
              · dsimp only [seedDn]
                exact he4
          · refine Or.inl (skip_fix hcorr (j := ⟨M - 2, by omega⟩) ?_ ?_)
            · apply Fin.ext
              simp only [emb_val]
              omega
            · rw [he4]
              cases hbb : s' (⟨M - 2, by omega⟩ : Fin M)
              · rfl
              · exact absurd hbb hs
        · -- both the guard and the effect are in the middle
          have hvle : a.eff.var.val ≤ M - 2 := by omega
          have hvMlt : a.eff.var.val < M := by omega
          refine Or.inr ⟨dn (n := M) a.eff.var.val hvMlt,
            mem_Eacts_of_acts (mem_acts_dn hM (by omega) hvMlt hv1 hvle), ?_, ?_⟩
          · show s' (⟨a.eff.var.val, _⟩ : Fin M) = false
            rw [hcorr]
            have hfin : emb M (⟨a.eff.var.val, hvMlt⟩ : Fin M) = a.pre.var := by
              apply Fin.ext
              simp only [emb_val]
              omega
            rw [hfin, hsat, hp4]
          · refine sim_some s s' a (dn (n := M) a.eff.var.val hvMlt) hcorr ?_ ?_
            · apply Fin.ext
              simp only [emb_val]
              dsimp only [dn]
              omega
            · dsimp only [dn]
              exact he4
  · -- jumpUp: `x j := true` guarded by `x (M+2-j) = true`
    have hj1 : 1 ≤ a.eff.var.val := by have := a.pre.var.isLt; omega
    have hjub : a.eff.var.val ≤ M := by omega
    by_cases hj1' : a.eff.var.val = 1
    · by_cases hs0 : s' (⟨0, by omega⟩ : Fin M) = true
      · exact Or.inl (skip_fix hcorr (j := ⟨0, by omega⟩) (by
          apply Fin.ext
          simp only [emb_val]
          omega) (by rw [he5]; exact hs0))
      · refine Or.inr ⟨seedUp (n := M) (by omega), mem_Eacts_of_acts (mem_acts_seedUp hM), ?_, ?_⟩
        · show s' (⟨0, by omega⟩ : Fin M) = false
          cases hbb : s' (⟨0, by omega⟩ : Fin M)
          · rfl
          · exact absurd hbb hs0
        · refine sim_some s s' a (seedUp (n := M) (by omega)) hcorr ?_ ?_
          · apply Fin.ext
            simp only [emb_val]
            dsimp only [seedUp]
            omega
          · dsimp only [seedUp]
            exact he5
    · have hj2 : 2 ≤ a.eff.var.val := by omega
      have hjlt : a.eff.var.val - 1 < M := by omega
      refine Or.inr ⟨jumpUp (n := M) (a.eff.var.val - 1) (by omega) (by omega),
        mem_Eacts_of_acts (mem_acts_jumpUp hM (by omega) (by omega)), ?_, ?_⟩
      · show s' (⟨M - (a.eff.var.val - 1), by omega⟩ : Fin M) = true
        rw [hcorr]
        have hfin : emb M (⟨M - (a.eff.var.val - 1), by omega⟩ : Fin M) = a.pre.var := by
          apply Fin.ext
          simp only [emb_val]
          omega
        rw [hfin, hsat, hp5]
      · refine sim_some s s' a (jumpUp (n := M) (a.eff.var.val - 1) (by omega) (by omega))
          hcorr ?_ ?_
        · apply Fin.ext
          simp only [emb_val]
          dsimp only [jumpUp]
          omega
        · dsimp only [jumpUp]
          exact he5
  · -- jumpDn: `x (M-1-p) := false` guarded by `x p = false`
    have hwle : a.eff.var.val ≤ M - 1 := by omega
    by_cases hp0 : a.pre.var.val = 0
    · -- the guard is position 0: writes middle position `M-2`
      by_cases hs : s' (⟨M - 2, by omega⟩ : Fin M) = true
      · refine Or.inr ⟨seedDn (n := M) (by omega),
          mem_Eacts_of_acts (mem_acts_seedDn hM), ?_, ?_⟩
        · show s' (⟨M - 2, by omega⟩ : Fin M) = true
          exact hs
        · refine sim_some s s' a (seedDn (n := M) (by omega)) hcorr ?_ ?_
          · apply Fin.ext
            simp only [emb_val]
            dsimp only [seedDn]
            omega
          · dsimp only [seedDn]
            exact he6
      · refine Or.inl (skip_fix hcorr (j := ⟨M - 2, by omega⟩) ?_ ?_)
        · apply Fin.ext
          simp only [emb_val]
          omega
        · rw [he6]
          cases hbb : s' (⟨M - 2, by omega⟩ : Fin M)
          · rfl
          · exact absurd hbb hs
    · -- both in the middle
      have hp1 : 1 ≤ a.pre.var.val := by omega
      have hplt : a.pre.var.val < M := by omega
      have hcond : 2 * a.pre.var.val ≤ M - 2 := by omega
      refine Or.inr ⟨jumpDn (n := M) a.pre.var.val hp1 hcond,
        mem_Eacts_of_acts (mem_acts_jumpDn hM hp1 hcond), ?_, ?_⟩
      · show s' (⟨a.pre.var.val - 1, by omega⟩ : Fin M) = false
        rw [hcorr]
        have hfin : emb M (⟨a.pre.var.val - 1, by omega⟩ : Fin M) = a.pre.var := by
          apply Fin.ext
          simp only [emb_val]
          omega
        rw [hfin, hsat, hp6]
      · refine sim_some s s' a (jumpDn (n := M) a.pre.var.val hp1 hcond) hcorr ?_ ?_
        · apply Fin.ext
          simp only [emb_val]
          dsimp only [jumpDn]
          omega
        · dsimp only [jumpDn]
          exact he6


/-! ### The plan-level simulation -/

theorem two_le_succ_succ (M : ℕ) : 2 ≤ M + 2 := by omega

/-- **THE PROJECTION OF A WHOLE PLAN.**  A valid plan of the `(M+2)`-instance, read on the middle
block, projects to a valid plan of the shift-closed `M`-instance, of length at most the original
length, and the middle of every intermediate state is the projected state's. -/
theorem shift_aux {M : ℕ} (hM : 2 ≤ M) :
    ∀ (π : List (Action (Fin (M + 2)))) (s : State (Fin (M + 2))) (s' : State (Fin M)),
      (ETask (two_le_succ_succ M)).Valid s π → (∀ k, s' k = s (emb M k)) →
      ∃ τ : List (Action (Fin M)), τ.length ≤ π.length ∧ (ETask hM).Valid s' τ ∧
        ∀ k, run s' τ k = run s π (emb M k)
  | [], s, s', _, hcorr => by
      exact ⟨[], le_refl 0, trivial, fun k => hcorr k⟩
  | a :: t, s, s', hv, hcorr => by
      obtain ⟨ha, hsat, hv'⟩ := hv
      rcases shaped_or_eq_of_mem_Eacts ha with hsh | hz
      · rcases step_case hM a s s' hcorr hsat hsh with hskip | ⟨b, hb, hbpre, hstep⟩
        · obtain ⟨τ, hlen, hvalid, hrun⟩ :=
            shift_aux hM t (step s a) s' hv' (fun k => (hskip k).symm)
          exact ⟨τ, le_trans hlen (Nat.le_succ _), hvalid, hrun⟩
        · obtain ⟨τ, hlen, hvalid, hrun⟩ :=
            shift_aux hM t (step s a) (step s' b) hv' (fun k => (hstep k).symm)
          refine ⟨b :: τ, ?_, ⟨hb, hbpre, hvalid⟩, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro k
            exact hrun k
      · -- the extra action `zeroLast` writes the last position, outside the middle
        have hl : a.eff.var = (⟨M + 1, by omega⟩ : Fin (M + 2)) := by
          rw [hz]
          rfl
        have hskip := skip_out_last (M := M) hcorr hl
        obtain ⟨τ, hlen, hvalid, hrun⟩ :=
          shift_aux hM t (step s a) s' hv' (fun k => (hskip k).symm)
        exact ⟨τ, le_trans hlen (Nat.le_succ _), hvalid, hrun⟩

/-- **A SOLVING PLAN FROM A STATE WITH THE MIDDLE ALL `true` PROJECTS TO A SOLVING PLAN.** -/
theorem shift_solves {M : ℕ} (hM : 2 ≤ M) {s : State (Fin (M + 2))}
    {π : List (Action (Fin (M + 2)))} (hs : ∀ k : Fin M, s (emb M k) = true)
    (hv : (ETask (two_le_succ_succ M)).Valid s π)
    (hg : ∀ l ∈ goalF (two_le_succ_succ M), (run s π).Sat l) :
    ∃ τ : List (Action (Fin M)), (ETask hM).Solves τ ∧ τ.length ≤ π.length := by
  set s' : State (Fin M) := fun k => s (emb M k) with hs'
  obtain ⟨τ, hlen, hvalid, hrun⟩ := shift_aux (M := M) hM π s s' hv (fun k => rfl)
  have hinit : (ETask hM).init = s' := by
    funext k
    show true = s (emb M k)
    exact (hs k).symm
  have hbig1 : (run s π) (⟨M / 2, by omega⟩ : Fin (M + 2)) = false := by
    have h := hg (⟨⟨(M + 2) / 2 - 1, by omega⟩, false⟩ : Lit (Fin (M + 2))) (by simp [goalF])
    rw [show (⟨(M + 2) / 2 - 1, by omega⟩ : Fin (M + 2)) = ⟨M / 2, by omega⟩ from
      Fin.ext (by show (M + 2) / 2 - 1 = M / 2; omega)] at h
    exact h
  have hbig2 : (run s π) (⟨M / 2 + 1, by omega⟩ : Fin (M + 2)) = true := by
    have h := hg (⟨⟨(M + 2) / 2, by omega⟩, true⟩ : Lit (Fin (M + 2))) (by simp [goalF])
    rw [show (⟨(M + 2) / 2, by omega⟩ : Fin (M + 2)) = ⟨M / 2 + 1, by omega⟩ from
      Fin.ext (by show (M + 2) / 2 = M / 2 + 1; omega)] at h
    exact h
  refine ⟨τ, ⟨?_, ?_⟩, hlen⟩
  · rw [hinit]
    exact hvalid
  · intro l hl
    have hlit : l = (⟨⟨M / 2 - 1, by omega⟩, false⟩ : Lit (Fin M)) ∨
        l = ⟨⟨M / 2, by omega⟩, true⟩ := by
      have := hl
      simp only [ETask_goal, goalF, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rw [hinit]
    rcases hlit with rfl | rfl
    · show (run s' τ) (⟨M / 2 - 1, by omega⟩ : Fin M) = false
      rw [hrun]
      rw [show emb M (⟨M / 2 - 1, by omega⟩ : Fin M) = (⟨M / 2, by omega⟩ : Fin (M + 2)) from
        Fin.ext (by show M / 2 - 1 + 1 = M / 2; omega)]
      exact hbig1
    · show (run s' τ) (⟨M / 2, by omega⟩ : Fin M) = true
      rw [hrun]
      rw [show emb M (⟨M / 2, by omega⟩ : Fin M) = (⟨M / 2 + 1, by omega⟩ : Fin (M + 2)) from
        Fin.ext rfl]
      exact hbig2

/-! ### The state `z = 0 1^(n-1)` -/

/-- `z`: position `0` is `false`, everything else `true`. -/
def zst (M : ℕ) : State (Fin (M + 2)) := fun i => if i.val = 0 then false else true

theorem zst_middle (M : ℕ) (k : Fin M) : zst M (emb M k) = true := by
  show (if (emb M k).val = 0 then false else true) = true
  rw [if_neg (by simp [emb_val])]

/-- **LEG 3, FROM `z`**: any plan valid in the `(M+2)`-instance that starts at `z` and reaches a goal
state has length at least `minLen (ETask M)` -- the remaining cost after `z` is a whole `M`-instance. -/
theorem leg3_from_z {M : ℕ} (hM : 2 ≤ M) {π : List (Action (Fin (M + 2)))}
    (hv : (Tail (two_le_succ_succ M)).Valid (zst M) π)
    (hg : ∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π).Sat l) :
    minLen (ETask hM) ≤ π.length := by
  have hv' : (ETask (two_le_succ_succ M)).Valid (zst M) π :=
    valid_mono (T := Tail (two_le_succ_succ M)) (T' := ETask (two_le_succ_succ M))
      (fun a ha => acts_subset_Eacts (by rwa [Tail_acts] at ha)) hv
  obtain ⟨τ, hsol, hlen⟩ := shift_solves (M := M) hM (fun k => zst_middle M k) hv' hg
  exact le_trans (minLen_le hsol) hlen

/-- The relaxed form of leg 3: the same statement with the shift-closed task (weaker, and used
internally; `leg3` below removes it). -/
theorem leg3_relaxed {M : ℕ} (hM : 2 ≤ M) {π : List (Action (Fin (M + 2)))}
    (hv : (Tail (two_le_succ_succ M)).Valid (zst M) π)
    (hg : ∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π).Sat l) :
    minLen (ETask hM) ≤ π.length :=
  leg3_from_z hM hv hg

/-- The same statement for a plan that starts in any state whose middle is all `true`. -/
theorem leg3_from_middle {M : ℕ} (hM : 2 ≤ M) {s : State (Fin (M + 2))}
    {π : List (Action (Fin (M + 2)))} (hs : ∀ k : Fin M, s (emb M k) = true)
    (hv : (Tail (two_le_succ_succ M)).Valid s π)
    (hg : ∀ l ∈ goalF (two_le_succ_succ M), (run s π).Sat l) :
    minLen (ETask hM) ≤ π.length := by
  have hv' : (ETask (two_le_succ_succ M)).Valid s π :=
    valid_mono (T := Tail (two_le_succ_succ M)) (T' := ETask (two_le_succ_succ M))
      (fun a ha => acts_subset_Eacts (by rwa [Tail_acts] at ha)) hv
  obtain ⟨τ, hsol, hlen⟩ := shift_solves (M := M) hM hs hv' hg
  exact le_trans (minLen_le hsol) hlen

/-! ### The extra action `zeroLast` is useless, so leg 3 lands in `Tail` itself -/

/-- A guard is "towards the front": either positive, or at a position that is not the last one. -/
def GoodGuard (m : ℕ) (a : Action (Fin m)) : Prop := a.pre.val = true ∨ a.pre.var.val ≤ m - 2

theorem good_upChain {m : ℕ} : ∀ (M a : ℕ) (h : a + M < m) {b : Action (Fin m)},
    b ∈ upChain (n := m) a M h → GoodGuard m b
  | 0, a, h, b, hb => by simp [upChain] at hb
  | M + 1, a, h, b, hb => by
      rw [upChain, List.mem_append] at hb
      rcases hb with hb | hb
      · exact good_upChain M a (by omega) hb
      · rw [List.mem_singleton] at hb
        subst hb
        exact Or.inl rfl

theorem dnChain_guard {m : ℕ} : ∀ (M t : ℕ) (h : t + 1 < m) (hm : M ≤ t + 1) {b : Action (Fin m)},
    b ∈ dnChain (n := m) t M h hm → b.pre.val = false ∧ b.pre.var.val ≤ t + 1
  | 0, t, h, hm, b, hb => by simp [dnChain] at hb
  | M + 1, t, h, hm, b, hb => by
      rw [dnChain, List.mem_append] at hb
      rcases hb with hb | hb
      · exact dnChain_guard M t (by omega) (by omega) hb
      · rw [List.mem_singleton] at hb
        subst hb
        exact ⟨rfl, by simp only [dn]; omega⟩

theorem good_dnChain {m : ℕ} {M t : ℕ} (h : t + 1 < m) (hm : M ≤ t + 1) (ht : t + 1 ≤ m - 2)
    {b : Action (Fin m)} (hb : b ∈ dnChain (n := m) t M h hm) : GoodGuard m b := by
  obtain ⟨h1, h2⟩ := dnChain_guard M t h hm hb
  exact Or.inr (by omega)

theorem good_roundA0 {m : ℕ} (hm : 2 ≤ m) : ∀ a ∈ roundA0 (n := m) hm, GoodGuard m a := by
  intro a ha
  rw [roundA0] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Or.inr (by simp only [seedUp]; omega)
  · exact good_upChain (m - 1) 0 (by omega) ha

theorem good_roundB0 {m : ℕ} (hm : 2 ≤ m) : ∀ a ∈ roundB0 (n := m) hm, GoodGuard m a := by
  intro a ha
  rw [roundB0] at ha
  by_cases h3 : 3 ≤ m
  · rw [dif_pos h3] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl rfl
    · exact good_dnChain (by omega) (by omega) (by omega) ha
  · rw [dif_neg h3] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl rfl
    · simp at ha

theorem good_roundAj {m j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ m - 1) :
    ∀ a ∈ roundAj (n := m) j h1 h2, GoodGuard m a := by
  intro a ha
  rw [roundAj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Or.inl rfl
  · exact good_upChain (m - 1 - 2 * j) j (by omega) ha

theorem good_roundBj {m j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ m - 2) :
    ∀ a ∈ roundBj (n := m) j h1 h2, GoodGuard m a := by
  intro a ha
  rw [roundBj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · refine Or.inr ?_
    simp only [jumpDn]
    omega
  · exact good_dnChain (by omega) (by omega) (by omega) ha

theorem good_roundBj' {m j : ℕ} (h1 : 1 ≤ j) : ∀ a ∈ roundBj' (n := m) j h1, GoodGuard m a := by
  intro a ha
  rw [roundBj'] at ha
  by_cases h2 : 2 * j ≤ m - 2
  · rw [dif_pos h2] at ha
    exact good_roundBj h1 h2 a ha
  · rw [dif_neg h2] at ha
    simp at ha

theorem good_stages {m : ℕ} (hm : 2 ≤ m) :
    ∀ (J : ℕ) (hJ : J ≤ (m - 1) / 2), ∀ a ∈ stages (n := m) hm J hJ, GoodGuard m a
  | 0, hJ, a, ha => by
      rw [stages] at ha
      simp at ha
  | J + 1, hJ, a, ha => by
      rw [stages_succ (hm := hm) J hJ] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact good_stages hm J (by omega) a ha
        · exact good_roundAj (by omega) (by omega) a ha
      · exact good_roundBj' (by omega) a ha

theorem good_plan {m : ℕ} (hm : 2 ≤ m) : ∀ a ∈ plan (n := m) hm, GoodGuard m a := by
  intro a ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact good_roundA0 hm a ha
    · exact good_roundB0 hm a ha
  · exact good_stages hm _ _ a ha

theorem good_of_mem_acts {m : ℕ} (hm : 2 ≤ m) {a : Action (Fin m)} (ha : a ∈ (Tail hm).acts) :
    GoodGuard m a := by
  rw [Tail_acts, show (T hm).acts = (plan hm).toFinset from rfl, List.mem_toFinset] at ha
  exact good_plan hm a ha

/-- **No action of the family is guarded negatively at the last variable.** -/
theorem pre_last_true {m : ℕ} (hm : 2 ≤ m) {a : Action (Fin m)} (ha : a ∈ (Tail hm).acts)
    (hlast : a.pre.var.val = m - 1) : a.pre.val = true := by
  rcases good_of_mem_acts hm ha with h | h
  · exact h
  · omega

theorem goal_last_true {m : ℕ} (hm : 2 ≤ m) {l : Lit (Fin m)} (hl : l ∈ goalF hm)
    (hlast : l.var.val = m - 1) : l.val = true := by
  have h := hl
  simp only [goalF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exfalso
    simp only at hlast
    omega
  · rfl

/-- **`zeroLast` ELIMINATION.**  A valid plan of the shift-closed task, read off the last variable,
is a valid plan of `Tail`.  The last variable is `true` all along in the `Tail` run, and no family
step is guarded negatively there, so the difference at that one variable never blocks a step. -/
theorem erase_zeroLast {m : ℕ} (hm : 2 ≤ m) :
    ∀ (τ : List (Action (Fin m))) (s s' : State (Fin m)),
      (ETask hm).Valid s τ → (∀ i : Fin m, i.val ≠ m - 1 → s' i = s i) →
      s' (⟨m - 1, by omega⟩ : Fin m) = true →
      ∃ τ' : List (Action (Fin m)), τ'.length ≤ τ.length ∧ (Tail hm).Valid s' τ' ∧
        (∀ i : Fin m, i.val ≠ m - 1 → run s' τ' i = run s τ i) ∧
        run s' τ' (⟨m - 1, by omega⟩ : Fin m) = true
  | [], s, s', _, hinv, hlast => ⟨[], le_refl 0, trivial, fun i hi => hinv i hi, hlast⟩
  | b :: t, s, s', hv, hinv, hlast => by
      obtain ⟨hb, hbpre, hv'⟩ := hv
      have hb' : b ∈ (Tail hm).acts ∨ b = zeroLast hm := by
        rcases Finset.mem_union.mp hb with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using h)
      rcases hb' with hbT | hbZ
      · -- a family action: play it in both runs
        have hpre' : s'.Sat b.pre := by
          show s' b.pre.var = b.pre.val
          by_cases hp : b.pre.var.val = m - 1
          · have h1 : b.pre.val = true := pre_last_true hm hbT hp
            have h2 : b.pre.var = (⟨m - 1, by omega⟩ : Fin m) := Fin.ext hp
            rw [h2, hlast, h1]
          · rw [hinv b.pre.var hp, hbpre]
        have hstep_last : step s' b (⟨m - 1, by omega⟩ : Fin m) = true := by
          rw [step_apply]
          by_cases hlastv : (⟨m - 1, by omega⟩ : Fin m) = b.eff.var
          · rw [if_pos hlastv]
            cases hbval : b.eff.val
            · exfalso
              have hne := last_no_zero hm hbT hbval
              exact hne (by have := congrArg Fin.val hlastv; simp only at this; omega)
            · rfl
          · rw [if_neg hlastv, hlast]
        have hinv' : ∀ i : Fin m, i.val ≠ m - 1 →
            step s' b i = step s b i := by
          intro i hi
          rw [step_apply, step_apply]
          by_cases h1 : i = b.eff.var
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1, hinv i hi]
        obtain ⟨τ', hlen, hvalid, hrun, hrunlast⟩ :=
          erase_zeroLast hm t (step s b) (step s' b) hv' hinv' hstep_last
        exact ⟨b :: τ', by simp only [List.length_cons]; omega,
          ⟨by rwa [Tail_acts], hpre', hvalid⟩, fun i hi => hrun i hi, hrunlast⟩
      · -- the extra action: skip it
        subst hbZ
        have hinv' : ∀ i : Fin m, i.val ≠ m - 1 → s' i = step s (zeroLast hm) i := by
          intro i hi
          rw [step_apply]
          have hne : i ≠ (zeroLast hm).eff.var := by
            intro hh
            have hv2 := congrArg Fin.val hh
            simp only [zeroLast] at hv2
            omega
          rw [if_neg hne]
          exact hinv i hi
        obtain ⟨τ', hlen, hvalid, hrun, hrunlast⟩ :=
          erase_zeroLast hm t (step s (zeroLast hm)) s' hv' hinv' hlast
        exact ⟨τ', le_trans hlen (Nat.le_succ _), hvalid, hrun, hrunlast⟩

/-- **The shift-closed task is not easier than `Tail`.** -/
theorem minLen_Tail_le_ETask {m : ℕ} (hm : 2 ≤ m) : minLen (Tail hm) ≤ minLen (ETask hm) := by
  have hsol : (ETask hm).Solvable := by
    obtain ⟨π, hπ⟩ := tail_solvable hm
    exact ⟨π, ⟨valid_mono (fun a ha => mem_Eacts_of_acts ha) hπ.1, hπ.2⟩⟩
  obtain ⟨τ, hτ, hlen⟩ := minLen_spec hsol
  obtain ⟨τ', hlen', hvalid, hrun, hrunlast⟩ :=
    erase_zeroLast hm τ (fun _ => true) (fun _ => true) hτ.1 (fun i _ => rfl) rfl
  have hgoal : ∀ l ∈ (Tail hm).goal, (run (Tail hm).init τ').Sat l := by
    intro l hl
    show (run (fun _ => true) τ') l.var = l.val
    by_cases hlastv : l.var.val = m - 1
    · have h1 : l.val = true := goal_last_true hm (by rwa [Tail_goal] at hl) hlastv
      have h2 : l.var = (⟨m - 1, by omega⟩ : Fin m) := Fin.ext hlastv
      rw [h2, hrunlast, h1]
    · rw [hrun l.var hlastv]
      exact hτ.2 l (by rwa [Tail_goal] at hl)
  have := minLen_le (T := Tail hm) ⟨hvalid, hgoal⟩
  omega

/-- **LEG 3, UNCONDITIONAL FORM.**  Any plan of the `(M+2)`-instance that starts at `z` and reaches a
goal state costs at least `minLen (Tail M)`: the entire `M`-instance is still ahead after `z`. -/
theorem leg3 {M : ℕ} (hM : 2 ≤ M) {π : List (Action (Fin (M + 2)))}
    (hv : (Tail (two_le_succ_succ M)).Valid (zst M) π)
    (hg : ∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π).Sat l) :
    minLen (Tail hM) ≤ π.length :=
  le_trans (minLen_Tail_le_ETask hM) (leg3_from_z hM hv hg)

/-- **TAIL SELF-SIMILARITY: LEG 3.**  A plan of the `(M+2)`-instance that starts at `z` and reaches a
goal state costs at least the whole shortest plan of the `M`-instance.  In the `n`-instance
(`M = n-2`) this is `d(z, goal) >= minLen (Tail (n-2)) = tri (n-3)`. -/
theorem tail_self_similarity {M : ℕ} (hM : 2 ≤ M) {π : List (Action (Fin (M + 2)))}
    (hv : (Tail (two_le_succ_succ M)).Valid (zst M) π)
    (hg : ∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π).Sat l) :
    minLen (Tail hM) ≤ π.length :=
  leg3 hM hv hg

/-- **THE INDUCTION STEP OF THE TWO-GOAL LAW**, with legs 1 and 2 as a named hypothesis: if every
solving plan from the all-ones state splits at `z` with a prefix of length `>= 2*M+1` (that is
`(n-1) + (n-2)` for `n = M+2`), then

    `minLen (Tail (M+2)) >= minLen (Tail M) + (2*M + 1)`,

which with `tri (M+1) = tri (M-1) + M + (M+1)` is the strong-induction step for
`minLen (Tail n) >= n*(n-1)/2`. -/
theorem minLen_Tail_shift {M : ℕ} (hM : 2 ≤ M)
    (hlegs : ∀ (π : List (Action (Fin (M + 2)))),
      (Tail (two_le_succ_succ M)).Valid (fun _ => true) π →
      (∀ l ∈ goalF (two_le_succ_succ M), (run (fun _ => true) π).Sat l) →
      ∃ (π₁ π₂ : List (Action (Fin (M + 2)))),
        π = π₁ ++ π₂ ∧ 2 * M + 1 ≤ π₁.length ∧
        (run (fun _ => true) π₁) = zst M ∧
        (Tail (two_le_succ_succ M)).Valid (zst M) π₂ ∧
        (∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π₂).Sat l)) :
    minLen (Tail hM) + (2 * M + 1) ≤ minLen (Tail (two_le_succ_succ M)) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (tail_solvable (two_le_succ_succ M))
  obtain ⟨π₁, π₂, hsplit, h1, hz, hv, hg⟩ := hlegs π hπ.1 hπ.2
  have h2 : minLen (Tail hM) ≤ π₂.length := leg3 hM hv hg
  have h3 : π.length = π₁.length + π₂.length := by rw [hsplit, List.length_append]
  omega

/-- The arithmetic of the induction step: `tri (M+2) = tri M + (M+1) + M`. -/
theorem tri_shift (M : ℕ) : (M + 2) * (M + 1) / 2 = M * (M - 1) / 2 + (2 * M + 1) := by
  have h1 : (M + 2) * (M + 1) = M * (M - 1) + (2 * M + 1) * 2 := by
    cases M with
    | zero => rfl
    | succ k =>
        have hk : (k + 1) - 1 = k := by omega
        rw [hk]
        ring
  rw [h1, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

/-- **THE STRONG-INDUCTION STEP OF THE TWO-GOAL LAW.**  Given the bound at `M` (the induction
hypothesis) and legs 1+2 as in `minLen_Tail_shift`, the bound holds at `M+2`. -/
theorem tail_bound_step {M : ℕ} (hM : 2 ≤ M) (hIH : M * (M - 1) / 2 ≤ minLen (Tail hM))
    (hlegs : ∀ (π : List (Action (Fin (M + 2)))),
      (Tail (two_le_succ_succ M)).Valid (fun _ => true) π →
      (∀ l ∈ goalF (two_le_succ_succ M), (run (fun _ => true) π).Sat l) →
      ∃ (π₁ π₂ : List (Action (Fin (M + 2)))),
        π = π₁ ++ π₂ ∧ 2 * M + 1 ≤ π₁.length ∧
        (run (fun _ => true) π₁) = zst M ∧
        (Tail (two_le_succ_succ M)).Valid (zst M) π₂ ∧
        (∀ l ∈ goalF (two_le_succ_succ M), (run (zst M) π₂).Sat l)) :
    (M + 2) * (M + 1) / 2 ≤ minLen (Tail (two_le_succ_succ M)) := by
  have h := minLen_Tail_shift hM hlegs
  have harith := tri_shift M
  omega

#print axioms Strips11.Shift.step_case
#print axioms Strips11.Shift.shift_aux
#print axioms Strips11.Shift.shift_solves
#print axioms Strips11.Shift.leg3_from_z
#print axioms Strips11.Shift.leg3
#print axioms Strips11.Shift.tail_self_similarity
#print axioms Strips11.Shift.minLen_Tail_shift
#print axioms Strips11.Shift.minLen_ETask_le_minLen_Tail
#print axioms Strips11.Shift.minLen_Tail_le_ETask
#print axioms Strips11.Shift.erase_zeroLast
#print axioms Strips11.Shift.pre_last_true
#print axioms Strips11.Shift.goal_last_true
#print axioms Strips11.Shift.tail_bound_of_etask_bound
#print axioms Strips11.Shift.tri_shift
#print axioms Strips11.Shift.tail_bound_step

end Shift
end Strips11
