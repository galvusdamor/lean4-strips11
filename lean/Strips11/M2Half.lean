/-
  **0-write SOURCE CLOSURE** (swarm smw851iw0 m2).  minLen_ge_double : n + (n - n/2) <= minLen (T n); minLen_ge_three_halves : 3n <= 2*minLen (T n); exists_zeros_bound; minLen_two.  In phase 2 the set U of already-0-written positions is closed under sourcing (Barrier.zero_write_guard2), and dd e = n-2-e drops by <= 1 on both edges -- jumpDn's side condition n-2 <= 2e is exactly what makes dd(n-3-e) = e+1 >= dd e - 1.  Hence dd q + 1 <= |U| for q in U, and the goal's zero at n/2-1 forces |U| >= n - n/2.  DOMINATED as a bound by m6's 2n; kept for the mechanism.  THE MISSING PIECE, as the member states it: the closure counts DISTINCT positions, while the quadratic content is the MULTIPLICITY min(p, n-2-p)+1 -- one 0-write per LEVEL whose window [j, n-2-j] contains p, and a level is a TIME interval.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **A NEW LOWER-BOUND TECHNIQUE FOR THE TWO-GOAL FAMILY: 0-WRITE SOURCE CLOSURE.**

  The recorded bound is `n + 1 <= minLen (T n)` (`TwoGoalPrefix.minLen_ge_succ`).  This file
  proves

      minLen_ge_double :  n + (n - n / 2) <= minLen (T n)      (n >= 2)

  i.e. the constant goes from 1 to 3/2.  The method is new to the tree and belongs to none of the
  closed families: it is a **source-closure plus potential-chain** argument on the 0-writes, not a
  state potential, a literal potential, a count pair, or a plan-independent structural bound.

  THE MECHANISM.  In the second phase of a solving plan the state is all-ones.  Let `U` be the set
  of positions already written to `0`.  By `Barrier.zero_write_guard2`:

    * a 0-write of `x e` with `e <= n-3` is guarded by `x (e+1) = 0`  (`dn`), or
      by `x (n-3-e) = 0` together with `n-2 <= 2*e`  (`jumpDn`);

  so every new element `e` of `U` has a *source* `q` already in `U`, one edge away in the graph
  `e -> e+1`, `e -> n-3-e`.  The potential `dd e = n - 2 - e` decreases by at most 1 along every
  edge of that graph (the jump side condition is exactly what is needed), so `dd` is a 1-Lipschitz
  minorant of the distance to the unique source `n-2`, and

    (CARD)  `dd q + 1 <= U.card`  for every `q` that has been 0-written

  is an invariant of the run: base `U = empty`; step, the new element is sourced at an old one.
  The goal needs `x (n/2 - 1) = 0` while the phase starts at all-ones, so position `n/2 - 1` is
  0-written and `U.card >= n - n/2`.  `U` sits inside the support of the 0-write count, hence
  `sum_i zeros pi i >= n - n/2`, and `sum_counts` with `Barrier.sum_ones_ge` gives the length bound.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Barrier
import Strips11.TwoGoalPrefix

set_option maxHeartbeats 4000000

namespace Strips11
namespace M2Half

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count
open Strips11.M4B

variable {n : ℕ}

/-! ### 1. 0-write counts -/

theorem zeros_nil (i : Fin n) : zeros ([] : List (Action (Fin n))) i = 0 := rfl

/-- The 0-write count splits over concatenation. -/
theorem zeros_append (φ ρ : List (Action (Fin n))) (i : Fin n) :
    zeros (φ ++ ρ) i = zeros φ i + zeros ρ i := by
  induction φ with
  | nil => rw [List.nil_append, zeros_nil, Nat.zero_add]
  | cons a t ih => rw [List.cons_append, zeros_cons, zeros_cons, ih]; omega

/-- If the prepended action writes `1`, the 0-write count at that position is unchanged. -/
theorem zeros_cons_of_true {a : Action (Fin n)} {t : List (Action (Fin n))} {q : Fin n}
    (h : a.eff.val = true) : zeros (a :: t) q = zeros t q := by
  rw [zeros_cons]
  have hnn : ¬ (a.eff.var = q ∧ a.eff.val = false) := by
    intro hh; rw [h] at hh; exact Bool.noConfusion hh.2
  rw [if_neg hnn]; omega

/-! ### 2. The potential `dd` and its two Lipschitz estimates -/

/-- `dd p = n - 2 - p.val`, the graph distance from `p` up to the unique source `n-2`. -/
def dd (p : Fin n) : ℕ := n - 2 - p.val

/-- The `dn` edge: the potential drops by at most one. -/
theorem dd_edge {p q : Fin n} (h : q.val = p.val + 1) : dd p ≤ dd q + 1 := by
  simp only [dd]; omega

/-- The `jumpDn` edge: the potential drops by at most one, and here the side condition
`n - 2 <= 2 * p` of `jumpDn` is exactly what is needed. -/
theorem dd_jump {p q : Fin n} (h : q.val = n - 3 - p.val) (h2 : n - 2 ≤ 2 * p.val) :
    dd p ≤ dd q + 1 := by
  simp only [dd]; omega

/-! ### 3. The invariant -/

/-- **Source closure with the cardinality potential.**  `σ` is the remaining plan, `ρ` the prefix
already executed from `s₀`, and `U` a set of positions already 0-written (so `U` sits inside the
support of `zeros ρ`).  If `U` satisfies the cardinality potential and contains every position
that is `false` at the current state `run s₀ ρ`, then some `U'` with the same properties exists for
`ρ ++ σ`. -/
theorem inv_aux (hn : 2 ≤ n) :
    ∀ (σ ρ : List (Action (Fin n))) (s₀ : State (Fin n)) (U : Finset (Fin n)),
      (T hn).Valid s₀ (ρ ++ σ) →
      (∀ q ∈ U, dd q + 1 ≤ U.card) →
      (∀ q : Fin n, run s₀ ρ q = false → q ∈ U) →
      (∀ q ∈ U, 0 < zeros ρ q) →
      ∃ U' : Finset (Fin n), U.card ≤ U'.card ∧ (∀ q ∈ U', dd q + 1 ≤ U'.card) ∧
        (∀ q : Fin n, run s₀ (ρ ++ σ) q = false → q ∈ U') ∧
        (∀ q ∈ U', 0 < zeros (ρ ++ σ) q) := by
  intro σ
  induction σ with
  | nil =>
      intro ρ s₀ U hv hcard hfalse hsupp
      have hz₁ : zeros (ρ ++ ([] : List (Action (Fin n)))) = zeros ρ := by
        funext q; rw [zeros_append, zeros_nil, Nat.add_zero]
      refine ⟨U, le_rfl, hcard, (fun q hq => ?_), (fun q hq => ?_)⟩
      · exact hfalse q (by simpa using hq)
      · rw [hz₁]; exact hsupp q hq
  | cons a t ih =>
      intro ρ s₀ U hv hcard hfalse hsupp
      -- the prefix `ρ' = ρ ++ [a]`, its state, and the action's shape
      have hvalid' : (T hn).Valid s₀ ((ρ ++ [a]) ++ t) := by
        rw [List.append_assoc]; exact hv
      have hrun : run s₀ (ρ ++ [a]) = step (run s₀ ρ) a := by
        rw [run_append']; rfl
      obtain ⟨hv1, hv2⟩ := (valid_append (T hn) s₀ (ρ ++ [a]) t).1 hvalid'
      obtain ⟨-, hva⟩ := (valid_append (T hn) s₀ ρ [a]).1 hv1
      obtain ⟨ha, hsat, -⟩ := hva
      set s : State (Fin n) := run s₀ ρ with hs
      by_cases hz : a.eff.val = false
      · -- a is a 0-write at position `e`
        have hsupp₁ : ∀ q ∈ insert a.eff.var U, 0 < zeros (ρ ++ [a]) q := by
          intro q hq
          rcases Finset.mem_insert.mp hq with hqe | hq
          · rw [hqe, zeros_append]
            have h1 : 0 < zeros [a] a.eff.var := by
              rw [zeros_cons]
              have hif : (if a.eff.var = a.eff.var ∧ a.eff.val = false then 1 else 0) = 1 :=
                if_pos ⟨rfl, hz⟩
              rw [hif]; simp
            omega
          · rw [zeros_append]
            have h1 := hsupp q hq
            have h0 : zeros ([] : List (Action (Fin n))) q = 0 := zeros_nil q
            omega
        have hfalse₁ : ∀ q : Fin n, run s₀ (ρ ++ [a]) q = false → q ∈ insert a.eff.var U := by
          intro q hq
          rw [hrun] at hq
          by_cases hqa : q = a.eff.var
          · rw [hqa]; exact Finset.mem_insert_self _ _
          · have hq' : s q = false := by rw [step_of_ne s a hqa] at hq; exact hq
            exact Finset.mem_insert_of_mem (hfalse q hq')
        have hdde : dd a.eff.var + 1 ≤ U.card + 1 := by
          by_cases hetop : a.eff.var.val = n - 2
          · have h0 : dd a.eff.var = 0 := by unfold dd; rw [hetop, Nat.sub_self]
            rw [h0]
            exact Nat.succ_le_succ (Nat.zero_le U.card)
          · have hne : a.eff.var.val ≠ n - 1 := last_no_zero hn ha hz
            have he3 : a.eff.var.val ≤ n - 3 := by omega
            have hn3 : 3 ≤ n := by omega
            have hsrc := zero_write_guard2 hn hn3 ha hz he3
            have hsat' : s a.pre.var = a.pre.val := hsat
            have hqU : a.pre.var ∈ U := by
              apply hfalse
              rcases hsrc with ⟨hpv, -⟩ | ⟨hpv, -, -⟩
              · rw [hsat', hpv]
              · rw [hsat', hpv]
            have hqcard : dd a.pre.var + 1 ≤ U.card := hcard a.pre.var hqU
            rcases hsrc with ⟨-, hv1'⟩ | ⟨-, hv1', hv2'⟩
            · have hstep := dd_edge (p := a.eff.var) (q := a.pre.var) hv1'
              omega
            · have hstep := dd_jump (p := a.eff.var) (q := a.pre.var) hv1' hv2'
              omega
        have hcard₁ : ∀ q ∈ insert a.eff.var U, dd q + 1 ≤ (insert a.eff.var U).card := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · by_cases hmem : a.eff.var ∈ U
            · rw [Finset.insert_eq_of_mem hmem]; exact hcard _ hmem
            · rw [Finset.card_insert_of_notMem hmem]; exact hdde
          · exact le_trans (hcard q hq) (Finset.card_le_card (Finset.subset_insert _ _))
        obtain ⟨U', hle, hc, hf, hs'⟩ := ih (ρ ++ [a]) s₀ (insert a.eff.var U)
          hvalid' hcard₁ hfalse₁ hsupp₁
        have hA : (ρ ++ [a]) ++ t = ρ ++ a :: t := by simp
        exact ⟨U', le_trans (Finset.card_le_card (Finset.subset_insert _ _)) hle, hc,
          fun q hq => hf q (hA ▸ hq),
          fun q hq => hA ▸ hs' q hq⟩
      · -- a is a 1-write: `U` is unchanged
        have htrue : a.eff.val = true := by cases h : a.eff.val <;> simp_all
        have hsupp₁ : ∀ q ∈ U, 0 < zeros (ρ ++ [a]) q := by
          intro q hq
          rw [zeros_append, zeros_cons_of_true (t := []) htrue]
          have h1 := hsupp q hq
          have h0 : zeros ([] : List (Action (Fin n))) q = 0 := zeros_nil q
          omega
        have hfalse₁ : ∀ q : Fin n, run s₀ (ρ ++ [a]) q = false → q ∈ U := by
          intro q hq
          rw [hrun] at hq
          by_cases hqa : q = a.eff.var
          · exfalso
            rw [hqa, step_eff'] at hq
            exact Bool.noConfusion (hq.symm.trans htrue)
          · exact hfalse q (by rw [step_of_ne s a hqa] at hq; exact hq)
        obtain ⟨U', hle, hc, hf, hs'⟩ := ih (ρ ++ [a]) s₀ U hvalid' hcard hfalse₁ hsupp₁
        have hA : (ρ ++ [a]) ++ t = ρ ++ a :: t := by simp
        exact ⟨U', hle, hc, fun q hq => hf q (hA ▸ hq),
          fun q hq => hA ▸ hs' q hq⟩

/-! ### 4. Consequences -/

/-- In the second phase position `n/2 - 1` is 0-written, and the invariant then forces at least
`n - n/2` distinct 0-written positions, hence at least that many 0-writes. -/
theorem exists_zeros_bound (hn : 2 ≤ n) {π : List (Action (Fin n))} (hsol : (T hn).Solves π) :
    n - n / 2 ≤ ∑ q : Fin n, zeros π q := by
  obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones hn hsol
  have hg : (run (fun _ => false) π) ⟨n / 2 - 1, by omega⟩ = false := by
    have h1 : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [T, goalF]
    have h2 := hsol.2 _ h1
    simpa [State.Sat, T] using h2
  set s₀ : State (Fin n) := run (fun _ => false) π₁ with hs₀
  have hgoal : run s₀ ([] ++ π₂) ⟨n / 2 - 1, by omega⟩ = false := by
    rw [List.nil_append, hs₀]
    rw [show run (run (fun _ => false) π₁) π₂
        = run (fun _ => false) (π₁ ++ π₂) from (run_append' (fun _ => false) π₁ π₂).symm]
    exact heq ▸ hg
  have hv₂ : (T hn).Valid s₀ ([] ++ π₂) := by
    rw [List.nil_append, hs₀]
    have h := hsol.1
    rw [heq] at h
    exact (valid_append (T hn) (fun _ => false) π₁ π₂).1 h |>.2
  have hempty : ∀ q : Fin n, run s₀ [] q = false → q ∈ (∅ : Finset (Fin n)) := by
    intro q hq
    have h1 : s₀ q = false := hq
    rw [hone q] at h1
    exact absurd h1 (by simp)
  obtain ⟨U', -, hcard, hfalse, hsupp⟩ :=
    inv_aux hn π₂ [] s₀ ∅ hv₂ (by simp) hempty (by simp)
  have hkl : (⟨n / 2 - 1, by omega⟩ : Fin n) ∈ U' := hfalse _ hgoal
  have h1 : dd (⟨n / 2 - 1, by omega⟩ : Fin n) + 1 ≤ U'.card := hcard _ hkl
  have h2 : dd (⟨n / 2 - 1, by omega⟩ : Fin n) + 1 = n - n / 2 := by
    have hval : ((⟨n / 2 - 1, by omega⟩ : Fin n)).val = n / 2 - 1 := rfl
    rw [dd, hval]
    omega
  have h3 : U'.card ≤ ∑ q : Fin n, zeros π₂ q := by
    have hsub : U' ⊆ Finset.univ.filter (fun q : Fin n => 0 < zeros π₂ q) := by
      intro q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hq' := hsupp q hq
      rwa [List.nil_append] at hq'
    set S := Finset.univ.filter (fun q : Fin n => 0 < zeros π₂ q) with hS
    calc U'.card ≤ S.card := Finset.card_le_card hsub
      _ = ∑ q ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ S, zeros π₂ q :=
          Finset.sum_le_sum (fun q hq => (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q : Fin n, zeros π₂ q :=
          Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun q _ _ => Nat.zero_le _)
  have h4 : (∑ q : Fin n, zeros π₂ q) ≤ ∑ q : Fin n, zeros π q := by
    rw [heq]
    refine Finset.sum_le_sum (fun q _ => ?_)
    rw [zeros_append]; omega
  omega

/-- **`n + (n - n/2) <= minLen (T n)`** -- the two-goal lower bound improved from constant `1`
to constant `3/2` by the 0-write source-closure argument. -/
theorem minLen_ge_double (hn : 2 ≤ n) : n + (n - n / 2) ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h1 : n ≤ ∑ i : Fin n, ones π i := sum_ones_ge hn hsol
  have h2 : n - n / 2 ≤ ∑ i : Fin n, zeros π i := exists_zeros_bound hn hsol
  have h3 : (∑ i : Fin n, (ones π i + zeros π i)) = π.length := sum_counts π
  have h4 : (∑ i : Fin n, (ones π i + zeros π i))
      = (∑ i : Fin n, ones π i) + (∑ i : Fin n, zeros π i) := Finset.sum_add_distrib
  rw [← hlen]
  omega

/-- The same bound in the shape of a leading constant: `3 n <= 2 minLen (T n)`, i.e. the constant
is `3/2` rather than the recorded `1`. -/
theorem minLen_ge_three_halves (hn : 2 ≤ n) : 3 * n ≤ 2 * minLen (T hn) := by
  have h := minLen_ge_double hn
  have h2 : n / 2 ≤ n - n / 2 := by omega
  omega

/-- The bound is tight at `n = 2`: `minLen (T 2) = 3 = tri 2`. -/
theorem minLen_two : minLen (T (by omega : 2 ≤ 2)) = 3 := by
  have h1 : minLen (T (by omega : 2 ≤ 2)) ≤ 2 * (2 + 1) / 2 :=
    TwoGoalAll.minLen_le_tri (by omega)
  have h2 : 2 + (2 - 2 / 2) ≤ minLen (T (by omega : 2 ≤ 2)) := minLen_ge_double (by omega)
  omega

#print axioms minLen_ge_three_halves
#print axioms minLen_two
#print axioms minLen_ge_double
#print axioms exists_zeros_bound
#print axioms inv_aux

end M2Half
end Strips11
