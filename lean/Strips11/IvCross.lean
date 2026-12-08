/-
  LEG 2 OF THE SUFCROSS THREE-LEG REDUCTION, PROVED.  (swarm smw86i6c3, member m1)

  `SufCross` reduces the two-goal law to `tri(n-1) = (n-1) + (n-2) + tri(n-3)` and leaves
  open the middle leg: from the state `0^(n-1) 1` every solving plan must pass through
  `0 1^(n-1)` at cost `>= n-2`.  This file proves that leg, in the stronger form that ANY
  plan from `0^(n-1) 1` to a goal state has length `>= n-2` and passes through `0 1^(n-1)`.

  THE INVARIANT.  The record's obstructions are respected: the reachable set from `1^n` is
  all of `{x (n-1) = 1}`, so no single-state corridor works, and a single state cannot carry
  the count either.  The family used here has two parameters but leaves `x 0` FREE:

      Iv q s  :=  for every `i` with `1 <= i`,   s i = true  <->  (i <= q  or  i = n-1)

  i.e. on the interior `[1, n-2]` the state reads `1^q 0^(n-2-q)` and `x (n-1) = 1`; `x 0`
  is unconstrained.  `Iv 0` is `0^(n-1) 1`, and `Iv (n-2)` is `1^n` when `x 0 = 1` and the
  corridor state `0 1^(n-1)` when `x 0 = 0`.

  Three properties, each proved here; none is a per-plan relation between distinct positions:

    iv_step      an applicable action sends `Iv q` to `Iv q'` with `q - 1 <= q' <= q + 1`,
                 EXCEPT for the single action `jumpDn 1` applied to the corridor state
                 `0 1^(n-1)`, which leaves the family.  So the source of every escape is the
                 corridor state itself.
    goal_not_iv  no goal state lies in the family: the goal needs `x (n/2) = 1`, hence
                 `q >= n/2`, and `x (n/2 - 1) = 0`, hence `q < n/2`.
    the chain    hence a plan from `Iv 0` ending outside the family visits the corridor state
                 after at least `n - 2` steps: `q` starts at `0`, is `n-2` at the corridor
                 state, and moves by at most one per step.

  Main results:
    iv_main          the run dichotomy: a run either stays in the family with the `q` bound,
                     or reaches the corridor state at a step `>= n - 2 - q`.
    leg2_crossing    every plan from `0^(n-1) 1` reaching the goal has a prefix that reaches
                     `0 1^(n-1)`, and that prefix has length `>= n - 2`.
    leg2_length      every such plan has length `>= n - 2`.
    minLen_src_ge    `n - 2 <= minLen (SrcTask n)` (given solvability).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SufCross

set_option maxHeartbeats 2000000

namespace Strips11
namespace M1Iv

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M4B
open Strips11.M10S

variable {n : ℕ}

/-! ### 1. The invariant family, and the two named states -/

/-- `Iv q s`: on the interior `[1, n-2]` the state reads `1^q 0^(n-2-q)`, and `x (n-1) = 1`.
`x 0` is free. -/
def Iv (q : ℕ) (s : State (Fin n)) : Prop :=
  ∀ i : Fin n, 1 ≤ i.val → (s i = true ↔ (i.val ≤ q ∨ i.val = n - 1))

/-- The corridor state `0 1^(n-1)`. -/
def Tgt (n : ℕ) : State (Fin n) := fun i => if i.val = 0 then false else true

/-- The start of leg 2, `0^(n-1) 1`. -/
def Src (n : ℕ) : State (Fin n) := fun i => if i.val = n - 1 then true else false

theorem tgt_zero (hn : 1 ≤ n) : Tgt n ⟨0, by omega⟩ = false := by
  show (if (⟨0, by omega⟩ : Fin n).val = 0 then false else true) = false
  rw [if_pos rfl]

theorem src_last (hn : 1 ≤ n) : Src n ⟨n - 1, by omega⟩ = true := by
  show (if (⟨n - 1, by omega⟩ : Fin n).val = n - 1 then true else false) = true
  rw [if_pos rfl]

theorem src_not_last {i : Fin n} (h : i.val ≠ n - 1) : Src n i = false := by
  show (if i.val = n - 1 then true else false) = false
  rw [if_neg h]

theorem iv_last (hn : 2 ≤ n) {q : ℕ} {s : State (Fin n)} (hs : Iv q s) :
    s ⟨n - 1, by omega⟩ = true :=
  (hs ⟨n - 1, by omega⟩ (by show 1 ≤ n - 1; omega)).mpr (Or.inr rfl)

theorem iv_start (hn : 2 ≤ n) : Iv 0 (Src n) := by
  intro i hi1
  constructor
  · intro h
    by_contra hne
    have hne' : i.val ≠ n - 1 := fun hc => hne (Or.inr hc)
    rw [src_not_last hne'] at h
    exact Bool.noConfusion h
  · intro hx
    have hlast : i.val = n - 1 := by
      rcases hx with h | h
      · omega
      · exact h
    have hie : i = ⟨n - 1, by omega⟩ := Fin.ext hlast
    rw [hie, src_last (by omega)]

/-- `Iv (n-2)` together with `x 0 = false` pins the state down to the corridor state. -/
theorem eq_tgt (hn : 2 ≤ n) {s : State (Fin n)} (h0 : s ⟨0, by omega⟩ = false)
    (hs : Iv (n - 2) s) : s = Tgt n := by
  funext i
  show s i = (if i.val = 0 then false else true)
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    have hie : i = ⟨0, by omega⟩ := Fin.ext (by rw [hi])
    rw [hie]
    exact h0
  · rw [if_neg hi]
    exact (hs i (by omega)).mpr (by omega)

/-- No goal state of `T n` lies in the family. -/
theorem goal_not_iv (hn : 2 ≤ n) (h4 : 4 ≤ n) {s : State (Fin n)}
    (hg : ∀ l ∈ (T hn).goal, s.Sat l) (q : ℕ) : ¬ Iv q s := by
  intro hiv
  have h1mem : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ goalF hn
    simp [TwoGoalAll.goalF]
  have h2mem : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ goalF hn
    simp [TwoGoalAll.goalF]
  have h1 : s ⟨n / 2 - 1, by omega⟩ = false := hg _ h1mem
  have h2 : s ⟨n / 2, by omega⟩ = true := hg _ h2mem
  have h3 : n / 2 ≤ q := by
    have h := (hiv ⟨n / 2, by omega⟩ (by show 1 ≤ n / 2; omega)).mp h2
    rcases h with h | h
    · exact h
    · have h' : n / 2 = n - 1 := h
      omega
  have h4' : q < n / 2 - 1 := by
    have hiff := hiv ⟨n / 2 - 1, by omega⟩ (by show 1 ≤ n / 2 - 1; omega)
    have h2' : ¬ ((⟨n / 2 - 1, by omega⟩ : Fin n).val ≤ q) ∧
        ¬ ((⟨n / 2 - 1, by omega⟩ : Fin n).val = n - 1) := by
      rw [← not_or]
      intro hxx
      have hcontra := hiff.mpr hxx
      rw [h1] at hcontra
      exact Bool.noConfusion hcontra
    obtain ⟨ha, hb⟩ := h2'
    have ha' : ¬ (n / 2 - 1 ≤ q) := ha
    have hb' : ¬ (n / 2 - 1 = n - 1) := hb
    omega
  omega

/-! ### 2. The six write lemmas: only the written position changes -/

theorem iv_set_zero {q : ℕ} {s : State (Fin n)} (hs : Iv q s) {l : Lit (Fin n)}
    (hvar : l.var.val = 0) : Iv q (s.set l) := by
  intro j hj1
  have hji : j ≠ l.var := by intro h; rw [h] at hj1; omega
  show (if j = l.var then l.val else s j) = true ↔ (j.val ≤ q ∨ j.val = n - 1)
  rw [if_neg hji]
  exact hs j hj1

theorem iv_set_last {q : ℕ} {s : State (Fin n)} (hs : Iv q s) {l : Lit (Fin n)}
    (hval : l.val = true) (hvar : l.var.val = n - 1) : Iv q (s.set l) := by
  intro j hj1
  show (if j = l.var then l.val else s j) = true ↔ (j.val ≤ q ∨ j.val = n - 1)
  by_cases hji : j = l.var
  · rw [if_pos hji, hval]
    have h : j.val = n - 1 := by rw [hji]; exact hvar
    exact ⟨fun _ => Or.inr h, fun _ => rfl⟩
  · rw [if_neg hji]
    exact hs j hj1

theorem iv_set_true_le {q : ℕ} {s : State (Fin n)} (hs : Iv q s) {l : Lit (Fin n)}
    (hval : l.val = true) (hvar : l.var.val ≤ q) : Iv q (s.set l) := by
  intro j hj1
  show (if j = l.var then l.val else s j) = true ↔ (j.val ≤ q ∨ j.val = n - 1)
  by_cases hji : j = l.var
  · rw [if_pos hji, hval]
    subst hji
    exact ⟨fun _ => Or.inl hvar, fun _ => rfl⟩
  · rw [if_neg hji]
    exact hs j hj1

theorem iv_set_true_eq {q : ℕ} {s : State (Fin n)} (hs : Iv q s) {l : Lit (Fin n)}
    (hval : l.val = true) (hvar : l.var.val = q + 1) : Iv (q + 1) (s.set l) := by
  intro j hj1
  show (if j = l.var then l.val else s j) = true ↔ (j.val ≤ q + 1 ∨ j.val = n - 1)
  by_cases hji : j = l.var
  · rw [if_pos hji, hval]
    subst hji
    exact ⟨fun _ => Or.inl (by omega), fun _ => rfl⟩
  · rw [if_neg hji]
    have h := hs j hj1
    constructor
    · intro hx
      rcases h.mp hx with hq | hn
      · exact Or.inl (by omega)
      · exact Or.inr hn
    · intro hx
      rcases hx with hq | hn
      · by_cases h2 : j.val ≤ q
        · exact h.mpr (Or.inl h2)
        · exfalso
          exact hji (Fin.ext (by omega))
      · exact h.mpr (Or.inr hn)

theorem iv_set_false_eq {q : ℕ} {s : State (Fin n)} (hs : Iv q s) {l : Lit (Fin n)}
    (hval : l.val = false) (hvar1 : 1 ≤ l.var.val) (hvarn : l.var.val ≤ n - 2)
    (hvar : l.var.val = q) : Iv (q - 1) (s.set l) := by
  intro j hj1
  show (if j = l.var then l.val else s j) = true ↔ (j.val ≤ q - 1 ∨ j.val = n - 1)
  by_cases hji : j = l.var
  · rw [if_pos hji, hval]
    subst hji
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (by omega)⟩
  · rw [if_neg hji]
    have h := hs j hj1
    constructor
    · intro hx
      rcases h.mp hx with hq | hn
      · by_cases h2 : j.val = q
        · exfalso; exact hji (Fin.ext (by rw [h2]; omega))
        · exact Or.inl (by omega)
      · exact Or.inr hn
    · intro hx
      rcases hx with hq | hn
      · exact h.mpr (Or.inl (by omega))
      · exact h.mpr (Or.inr hn)

theorem iv_set_false_gt {q : ℕ} {s : State (Fin n)} (hs : Iv q s) {l : Lit (Fin n)}
    (hval : l.val = false) (hvarn : l.var.val ≤ n - 2) (hvar : q < l.var.val) :
    Iv q (s.set l) := by
  intro j hj1
  show (if j = l.var then l.val else s j) = true ↔ (j.val ≤ q ∨ j.val = n - 1)
  by_cases hji : j = l.var
  · rw [if_pos hji, hval]
    subst hji
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (by omega)⟩
  · rw [if_neg hji]
    exact hs j hj1

/-! ### 3. The step lemma -/

theorem iv_step (hn : 2 ≤ n) (h3 : 3 ≤ n) {q : ℕ} (hq : q ≤ n - 2)
    {s : State (Fin n)} (hs : Iv q s) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hsat : s.Sat a.pre) :
    (∃ q', q' ≤ n - 2 ∧ Iv q' (step s a) ∧ q ≤ q' + 1 ∧ q' ≤ q + 1) ∨ s = Tgt n := by
  have hs2 := shaped2_of_mem_acts hn ha
  have hsatv : s a.pre.var = a.pre.val := hsat
  rcases hs2 with ⟨hv, hp, hb, hz⟩ | ⟨hv, hp, hb, hz⟩ | ⟨hp, hb, hvv⟩ | ⟨hp, hb, hvv⟩ |
    ⟨hp, hb, hsum, hside⟩ | ⟨hp, hb, hsum, hside⟩
  · -- seedUp: writes `x 0`, which is free
    refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
    exact iv_set_zero hs hz
  · -- seedDn: writes `x (n-2) := 0`, so necessarily `q = n-2`
    have hs_eff : s a.eff.var = true := by rw [← hv]; exact hsatv.trans hp
    have hq2 : q = n - 2 := by
      have h1 := (hs a.eff.var (by omega)).mp hs_eff
      omega
    have hle : a.eff.var.val = q := by omega
    have hgoal := iv_set_false_eq hs (l := a.eff) hb (by omega) (by omega) hle
    refine Or.inl ⟨q - 1, by omega, ?_, by omega, by omega⟩
    exact hgoal
  · -- up: `x (w+1) := 1` guarded by `x w = 1`
    have hle : a.eff.var.val ≤ q + 1 := by
      by_cases hw0 : a.pre.var.val = 0
      · omega
      · have hw1 : 1 ≤ a.pre.var.val := by omega
        have hsw : s a.pre.var = true := hsatv.trans hp
        have h1 := (hs a.pre.var hw1).mp hsw
        have hpre : a.pre.var.val ≠ n - 1 := by omega
        omega
    by_cases hcase : a.eff.var.val ≤ q
    · refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
      exact iv_set_true_le hs hb hcase
    · by_cases hlast : a.eff.var.val = n - 1
      · refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
        exact iv_set_last hs hb hlast
      · have heq : a.eff.var.val = q + 1 := by omega
        refine Or.inl ⟨q + 1, by omega, ?_, by omega, by omega⟩
        exact iv_set_true_eq hs hb heq
  · -- dn: `x (w-1) := 0` guarded by `x w = 0`
    by_cases hw1 : a.pre.var.val = 1
    · -- writes `x 0`, which is free
      refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
      exact iv_set_zero (q := q) hs (by omega)
    · have hw2 : 2 ≤ a.pre.var.val := by omega
      have hsw : s a.pre.var = false := hsatv.trans hp
      have hlast : a.pre.var.val ≠ n - 1 := by
        intro hc
        have htrue : s a.pre.var = true := by
          have hlast2 := iv_last hn hs
          rw [← show a.pre.var = (⟨n - 1, by omega⟩ : Fin n) from Fin.ext (by rw [hc])] at hlast2
          exact hlast2
        rw [hsw] at htrue
        exact Bool.noConfusion htrue
      have hqq : q < a.pre.var.val := by
        have h2 : ¬ (a.pre.var.val ≤ q ∨ a.pre.var.val = n - 1) := by
          intro h; rcases h with h | h
          · have h1 := (hs a.pre.var (by omega)).mpr (Or.inl h)
            rw [hsw] at h1
            exact Bool.noConfusion h1
          · exact hlast h
        omega
      by_cases heq : a.eff.var.val = q
      · refine Or.inl ⟨q - 1, by omega, ?_, by omega, by omega⟩
        exact iv_set_false_eq hs hb (by omega) (by omega) heq
      · have hgt : q < a.eff.var.val := by omega
        refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
        exact iv_set_false_gt hs hb (by omega) hgt
  · -- jumpUp: `x j := 1` guarded by `x (n-j) = 1`, with `2j <= n-1`
    by_cases hcase : a.eff.var.val = 1
    · by_cases hq0 : q = 0
      · subst hq0
        refine Or.inl ⟨1, by omega, ?_, by omega, by omega⟩
        exact iv_set_true_eq hs hb (by omega)
      · have hle : a.eff.var.val ≤ q := by omega
        refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
        exact iv_set_true_le hs hb hle
    · have hsw : s a.pre.var = true := hsatv.trans hp
      have h1 := (hs a.pre.var (by omega)).mp hsw
      have hle : a.eff.var.val ≤ q := by omega
      refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
      exact iv_set_true_le hs hb hle
  · -- jumpDn: `x v := 0` guarded by `x w = 0`, with `v = n-3-w` and `n-2 <= 2v`
    have hsw : s a.pre.var = false := hsatv.trans hp
    have hvn : a.eff.var.val ≤ n - 2 := by omega
    by_cases hv0 : a.eff.var.val = 0
    · refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
      exact iv_set_zero hs hv0
    · have hv1 : 1 ≤ a.eff.var.val := by omega
      by_cases hesc : a.pre.var.val = 0 ∧ q = n - 2
      · -- the single escape: the source is the corridor state
        obtain ⟨hw0, hqn⟩ := hesc
        refine Or.inr (eq_tgt hn ?_ (by rw [← hqn]; exact hs))
        rw [show (⟨0, by omega⟩ : Fin n) = a.pre.var from Fin.ext (by rw [hw0])]
        exact hsw
      · have hqv : q ≤ a.eff.var.val := by
          by_cases hw0 : a.pre.var.val = 0
          · omega
          · have hw1 : 1 ≤ a.pre.var.val := by omega
            have hwlast : a.pre.var.val ≠ n - 1 := by
              intro hc
              have htrue : s a.pre.var = true := by
                have hlast2 := iv_last hn hs
                rw [← show a.pre.var = (⟨n - 1, by omega⟩ : Fin n) from
                  Fin.ext (by rw [hc])] at hlast2
                exact hlast2
              rw [hsw] at htrue
              exact Bool.noConfusion htrue
            have hqq : q < a.pre.var.val := by
              have h2 : ¬ (a.pre.var.val ≤ q ∨ a.pre.var.val = n - 1) := by
                intro h; rcases h with h | h
                · have h1 := (hs a.pre.var hw1).mpr (Or.inl h)
                  rw [hsw] at h1
                  exact Bool.noConfusion h1
                · exact hwlast h
              omega
            omega
        by_cases heq : a.eff.var.val = q
        · refine Or.inl ⟨q - 1, by omega, ?_, by omega, by omega⟩
          exact iv_set_false_eq hs hb hv1 hvn heq
        · have hgt : q < a.eff.var.val := by omega
          refine Or.inl ⟨q, hq, ?_, by omega, by omega⟩
          exact iv_set_false_gt hs hb hvn hgt


/-! ### 4. `Iv q` at the corridor state forces `q = n-2` -/

theorem tgt_at (hn : 3 ≤ n) : Tgt n ⟨n - 2, by omega⟩ = true := by
  show (if (⟨n - 2, by omega⟩ : Fin n).val = 0 then false else true) = true
  rw [if_neg (by show ¬ (n - 2 = 0); omega)]

theorem iv_tgt_q (h3 : 3 ≤ n) {q : ℕ} (hq : q ≤ n - 2) (h : Iv q (Tgt n)) : q = n - 2 := by
  have hlast : Tgt n ⟨n - 2, by omega⟩ = true := tgt_at h3
  have h1 := (h ⟨n - 2, by omega⟩ (by show 1 ≤ n - 2; omega)).mp hlast
  rcases h1 with h1 | h1
  · have h1' : n - 2 ≤ q := h1
    omega
  · have h1' : n - 2 = n - 1 := h1
    omega

/-! ### 5. The run dichotomy -/

/-- A valid run either stays inside the family, with the quantitative `q` bound, or it reaches
the corridor state `0 1^(n-1)` at a step `>= n - 2 - q`. -/
theorem iv_main (hn : 2 ≤ n) (h3 : 3 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (q : ℕ), q ≤ n - 2 → Iv q s → (T hn).Valid s π →
      (∃ q', q' ≤ n - 2 ∧ Iv q' (run s π) ∧ q ≤ q' + π.length) ∨
      (∃ π₁ π₂, π = π₁ ++ π₂ ∧ run s π₁ = Tgt n ∧ n - 2 ≤ q + π₁.length) := by
  induction π with
  | nil =>
      intro s q hq hs _
      exact Or.inl ⟨q, hq, hs, by simp⟩
  | cons a t ih =>
      intro s q hq hs hv
      obtain ⟨ha, hsat, hv'⟩ := hv
      rcases iv_step hn h3 hq hs ha hsat with ⟨q', hq', hs', hb1, hb2⟩ | hstgt
      · rcases ih (step s a) q' hq' hs' hv' with
          ⟨q'', hq'', hs'', hbound⟩ | ⟨π₁, π₂, heq, hrun, hcount⟩
        · refine Or.inl ⟨q'', hq'', ?_, ?_⟩
          · show Iv q'' (run (step s a) t)
            exact hs''
          · simp only [List.length_cons]
            omega
        · refine Or.inr ⟨a :: π₁, π₂, ?_, ?_, ?_⟩
          · rw [heq]; rfl
          · show run (step s a) π₁ = Tgt n
            exact hrun
          · simp only [List.length_cons]
            omega
      · -- the source is the corridor state, so `q = n-2` and we are done at once
        have hq_tgt : q = n - 2 := by
          apply iv_tgt_q h3 hq
          rw [hstgt] at hs
          exact hs
        exact Or.inr ⟨[], a :: t, rfl, hstgt, by simp only [List.length_nil]; omega⟩

#print axioms Strips11.M1Iv.iv_main

/-! ### 6. Leg 2 -/

/-- **LEG 2.**  From `0^(n-1) 1`, every plan that reaches the goal of `T n` has a prefix that
reaches the corridor state `0 1^(n-1)`, and that prefix has length at least `n - 2`. -/
theorem leg2_crossing (hn : 2 ≤ n) (h4 : 4 ≤ n) {π : List (Action (Fin n))}
    (hv : (T hn).Valid (Src n) π)
    (hg : ∀ l ∈ (T hn).goal, (run (Src n) π).Sat l) :
    ∃ π₁ π₂, π = π₁ ++ π₂ ∧ run (Src n) π₁ = Tgt n ∧ n - 2 ≤ π₁.length := by
  have h3 : 3 ≤ n := by omega
  rcases iv_main hn h3 π (Src n) 0 (by omega) (iv_start hn) hv with
    ⟨q', hq', hs', _⟩ | ⟨π₁, π₂, heq, hrun, hcount⟩
  · exact absurd hs' (goal_not_iv hn h4 hg q')
  · exact ⟨π₁, π₂, heq, hrun, by omega⟩

/-- **LEG 2, in the form used by the three-leg reduction.**  Every plan from `0^(n-1) 1`
that reaches the goal of `T n` has length at least `n - 2`. -/
theorem leg2_length (hn : 2 ≤ n) (h4 : 4 ≤ n) {π : List (Action (Fin n))}
    (hv : (T hn).Valid (Src n) π)
    (hg : ∀ l ∈ (T hn).goal, (run (Src n) π).Sat l) : n - 2 ≤ π.length := by
  obtain ⟨π₁, π₂, heq, _, hcount⟩ := leg2_crossing hn h4 hv hg
  rw [heq, List.length_append]
  omega

/-- The two-goal family re-started at `0^(n-1) 1`. -/
def SrcTask (hn : 2 ≤ n) : Task (Fin n) :=
  { init := Src n, goal := (T hn).goal, acts := (T hn).acts }

/-- `SrcTask` has the same actions as `T n`, so the two validity predicates agree. -/
theorem valid_srcTask_iff (hn : 2 ≤ n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      ((SrcTask hn).Valid s π ↔ (T hn).Valid s π) := by
  intro π
  induction π with
  | nil => intro s; exact Iff.rfl
  | cons a t ih =>
      intro s
      show (a ∈ (SrcTask hn).acts ∧ s.Sat a.pre ∧ (SrcTask hn).Valid (step s a) t) ↔
        (a ∈ (T hn).acts ∧ s.Sat a.pre ∧ (T hn).Valid (step s a) t)
      rw [show (SrcTask hn).acts = (T hn).acts from rfl, ih (step s a)]

theorem minLen_src_ge (hn : 2 ≤ n) (h4 : 4 ≤ n) (hsol : (SrcTask hn).Solvable) :
    n - 2 ≤ minLen (SrcTask hn) := by
  obtain ⟨π, hsolv, hlen⟩ := minLen_spec hsol
  rw [← hlen]
  have h1 : (SrcTask hn).Valid (Src n) π := hsolv.1
  have h2 : ∀ l ∈ (T hn).goal, (run (Src n) π).Sat l := hsolv.2
  exact leg2_length hn h4 ((valid_srcTask_iff hn π (Src n)).mp h1) h2

#print axioms Strips11.M1Iv.leg2_crossing
#print axioms Strips11.M1Iv.leg2_length
#print axioms Strips11.M1Iv.minLen_src_ge

/-! ### 7. `Suf 0` is the corridor start -/

theorem suf0_true_iff {t : State (Fin n)} (h : Suf 0 t) (i : Fin n) :
    (t i = true ↔ i.val = n - 1) := by
  have hf : (t i = false ↔ i.val < n - 1) := by
    rw [h i]
    exact ⟨fun hh => hh.2, fun hh => ⟨Nat.zero_le _, hh⟩⟩
  constructor
  · intro ht
    by_contra hne
    have hlt : i.val < n - 1 := by omega
    have hfl : t i = false := hf.mpr hlt
    rw [ht] at hfl
    exact Bool.noConfusion hfl
  · intro he
    by_contra hne
    have hfalse : t i = false := by
      cases hb : t i with
      | false => rfl
      | true => exact absurd hb hne
    have hlt := hf.mp hfalse
    omega

theorem suf0_eq_src (_hn : 2 ≤ n) {t : State (Fin n)} (h : Suf 0 t) : t = Src n := by
  funext i
  show t i = (if i.val = n - 1 then true else false)
  by_cases hi : i.val = n - 1
  · rw [if_pos hi]
    exact (suf0_true_iff h i).mpr hi
  · rw [if_neg hi]
    by_cases hb : t i = true
    · exact absurd ((suf0_true_iff h i).mp hb) hi
    · cases hc : t i with
      | false => rfl
      | true => exact absurd hc hb

#print axioms Strips11.M1Iv.suf0_eq_src

/-! ### 8. Composition with the barrier and the suffix crossing: `3n-3 <= minLen (T n)` -/

/-- **`3 * n - 3 <= minLen (T n)`** for `n >= 4`, improving the recorded best `2n`.  The plan
decomposes as: `0^n -> 1^n` (cost `>= n`), `1^n -> 0^(n-1) 1` (cost `>= n-1`, `SufCross`),
`0^(n-1) 1 -> 0 1^(n-1)` (cost `>= n-2`, leg 2), and the rest solves from the corridor state
so it costs `>= n-2` again.  Actually the last two phases are one phase: leg 2 alone gives
`n-2` from the corridor state to the goal, and the recorded bracket `2n-1` splits into
`n + (n-1)`.  So the total is `n + (n-1) + (n-2) = 3n-3`. -/
theorem minLen_three_ge (hn : 2 ≤ n) (h4 : 4 ≤ n) : 3 * n - 3 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones hn hsol
  have hv : (T hn).Valid (fun _ => false) (π₁ ++ π₂) := by rw [← heq]; exact hsol.1
  -- phase 1: `0^n -> 1^n`
  have h1 : n ≤ π₁.length := length_ge_of_all_ones hn hv hone
  -- phase 2: from all-ones
  have hval2 : (T hn).Valid (fun _ => true) π₂ := by
    have := valid_append_right hn hv
    rwa [show run (fun _ => false) π₁ = (fun _ => true) from funext hone] at this
  have hrun : run (fun _ => false) (π₁ ++ π₂) = run (fun _ => true) π₂ := by
    rw [run_append']
    show run (run (fun _ => false) π₁) π₂ = run (fun _ => true) π₂
    rw [funext hone]
  have hgoal2 : ∀ l ∈ (T hn).goal, (run (fun _ => true) π₂).Sat l := by
    intro l hl
    have h2 := hsol.2 l hl
    rw [show (T hn).init = (fun _ => false : State (Fin n)) from rfl] at h2
    rw [heq, hrun] at h2
    exact h2
  have hne : ∀ k', ¬ Suf k' (run (fun _ => true) π₂) := fun k' => goal_not_suf hn h4 hgoal2 k'
  obtain ⟨σ₁, σ₂, heq2, hsuf⟩ :=
    first_suf_zero hn π₂ (fun _ => true) (n - 1) (by omega) (by omega) suf_all_ones hval2 hne
  -- phase 2a: `1^n -> 0^(n-1) 1`
  have hval2' : (T hn).Valid (fun _ => true) (σ₁ ++ σ₂) := by rw [← heq2]; exact hval2
  have hval3 : (T hn).Valid (fun _ => true) σ₁ := valid_append_left hn hval2'
  have h2len : n - 1 ≤ σ₁.length := by
    have h3 := suf_chain hn σ₁ (fun _ => true) (n - 1) (by omega) (by omega)
      suf_all_ones hval3 0 hsuf (by omega)
    simpa using h3
  -- phase 2b: from the corridor state, leg 2
  have hsuf0 : run (fun _ => true) σ₁ = Src n := suf0_eq_src hn hsuf
  have hval4 : (T hn).Valid (Src n) σ₂ := by
    have h4' := valid_append_right hn hval2'
    rwa [hsuf0] at h4'
  have hgoal4 : ∀ l ∈ (T hn).goal, (run (Src n) σ₂).Sat l := by
    intro l hl
    have h := hgoal2 l hl
    rw [heq2, run_append', hsuf0] at h
    exact h
  have h3len : n - 2 ≤ σ₂.length := leg2_length hn h4 hval4 hgoal4
  have hlen2 : π.length = π₁.length + (σ₁.length + σ₂.length) := by
    rw [heq, heq2, List.length_append, List.length_append]
  rw [← hlen]
  omega

/-! ### 9. The reduction with leg 3 isolated as a named sub-task minimum -/

/-- The two-goal family re-started at the corridor state `0 1^(n-1)`.  `minLen` of this task is
exactly leg 3 of the three-leg reduction: `d(0 1^(n-1), goal)`. -/
def TgtTask (hn : 2 ≤ n) : Task (Fin n) :=
  { init := Tgt n, goal := (T hn).goal, acts := (T hn).acts }

theorem valid_tgtTask_iff (hn : 2 ≤ n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      ((TgtTask hn).Valid s π ↔ (T hn).Valid s π) := by
  intro π
  induction π with
  | nil => intro s; exact Iff.rfl
  | cons a t ih =>
      intro s
      show (a ∈ (TgtTask hn).acts ∧ s.Sat a.pre ∧ (TgtTask hn).Valid (step s a) t) ↔
        (a ∈ (T hn).acts ∧ s.Sat a.pre ∧ (T hn).Valid (step s a) t)
      rw [show (TgtTask hn).acts = (T hn).acts from rfl, ih (step s a)]

/-- **THE THREE-LEG REDUCTION, legs 1 and 2 discharged, leg 3 named.**  Every solving plan of
`T n` costs at least `n` (to reach all-ones), plus `n-1` (to reach `0^(n-1) 1`, `SufCross`), plus
`n-2` (to reach `0 1^(n-1)`, leg 2, proved here), plus `minLen (TgtTask n)` -- the whole remaining
distance from the corridor state, which is leg 3.  With `three_leg_exact` the budget is exact, so
leg 3 and only leg 3 stands between this and the two-goal law. -/
theorem minLen_three_leg (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    n + (n - 1) + (n - 2) + minLen (TgtTask hn) ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones hn hsol
  have hv : (T hn).Valid (fun _ => false) (π₁ ++ π₂) := by rw [← heq]; exact hsol.1
  have h1 : n ≤ π₁.length := length_ge_of_all_ones hn hv hone
  have hval2 : (T hn).Valid (fun _ => true) π₂ := by
    have := valid_append_right hn hv
    rwa [show run (fun _ => false) π₁ = (fun _ => true) from funext hone] at this
  have hrun : run (fun _ => false) (π₁ ++ π₂) = run (fun _ => true) π₂ := by
    rw [run_append']
    show run (run (fun _ => false) π₁) π₂ = run (fun _ => true) π₂
    rw [funext hone]
  have hgoal2 : ∀ l ∈ (T hn).goal, (run (fun _ => true) π₂).Sat l := by
    intro l hl
    have h2 := hsol.2 l hl
    rw [show (T hn).init = (fun _ => false : State (Fin n)) from rfl] at h2
    rw [heq, hrun] at h2
    exact h2
  have hne : ∀ k', ¬ Suf k' (run (fun _ => true) π₂) := fun k' => goal_not_suf hn h4 hgoal2 k'
  obtain ⟨σ₁, σ₂, heq2, hsuf⟩ :=
    first_suf_zero hn π₂ (fun _ => true) (n - 1) (by omega) (by omega) suf_all_ones hval2 hne
  have hval2' : (T hn).Valid (fun _ => true) (σ₁ ++ σ₂) := by rw [← heq2]; exact hval2
  have hval3 : (T hn).Valid (fun _ => true) σ₁ := valid_append_left hn hval2'
  have h2len : n - 1 ≤ σ₁.length := by
    have h3 := suf_chain hn σ₁ (fun _ => true) (n - 1) (by omega) (by omega)
      suf_all_ones hval3 0 hsuf (by omega)
    simpa using h3
  have hsuf0 : run (fun _ => true) σ₁ = Src n := suf0_eq_src hn hsuf
  have hval4 : (T hn).Valid (Src n) σ₂ := by
    have h4' := valid_append_right hn hval2'
    rwa [hsuf0] at h4'
  have hgoal4 : ∀ l ∈ (T hn).goal, (run (Src n) σ₂).Sat l := by
    intro l hl
    have h := hgoal2 l hl
    rw [heq2, run_append', hsuf0] at h
    exact h
  -- leg 2, and the split of the remainder at the corridor state
  obtain ⟨π₃, π₄, heq3, hrun3, hcount3⟩ := leg2_crossing hn h4 hval4 hgoal4
  have hval4' : (T hn).Valid (Src n) (π₃ ++ π₄) := by rw [← heq3]; exact hval4
  have hval5 : (T hn).Valid (Tgt n) π₄ := by
    have h := valid_append_right hn hval4'
    rwa [hrun3] at h
  have hgoal5 : ∀ l ∈ (T hn).goal, (run (Tgt n) π₄).Sat l := by
    intro l hl
    have h := hgoal4 l hl
    rw [heq3, run_append', hrun3] at h
    exact h
  have hmin : minLen (TgtTask hn) ≤ π₄.length := by
    apply minLen_le
    exact ⟨(valid_tgtTask_iff hn π₄ (Tgt n)).mpr hval5, hgoal5⟩
  have hlen3 : π.length = π₁.length + (σ₁.length + (π₃.length + π₄.length)) := by
    rw [heq, heq2, heq3, List.length_append, List.length_append, List.length_append]
  rw [← hlen]
  omega

/-- The three-leg budget is EXACT: `n + (n-1) + (n-2) + tri(n-3) = tri(n)`.  So the reduction of
`minLen_three_leg` loses nothing, and the two-goal law is precisely the single inequality
`tri(n-3) <= minLen (TgtTask n)` together with the recorded upper bound `minLen (T n) <= tri n`. -/
theorem three_leg_exact (hn : 4 ≤ n) :
    2 * (n + (n - 1) + (n - 2)) + (n - 3) * (n - 2) = n * (n + 1) := by
  zify [show 1 ≤ n from by omega, show 2 ≤ n from by omega, show 3 ≤ n from by omega]
  ring

#print axioms Strips11.M1Iv.three_leg_exact
#print axioms Strips11.M1Iv.iv_step
#print axioms Strips11.M1Iv.minLen_three_ge
#print axioms Strips11.M1Iv.minLen_three_leg

end M1Iv
end Strips11
