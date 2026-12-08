/-
  THE ARITHMETIC GLUE OF THE TWO-GOAL COUNT ROUTE, MACHINE-CHECKED
  (swarm smw86i6c3, member m7).

  `TwoGoalCount.minLen_ge_of_counts`: per-`(variable,value)` write-count bounds
  `F i <= ones pi i`, `G i <= zeros pi i` valid for every solving plan give
  `minLen (T n) >= sum F + sum G`.  `TwoGoalCount`'s header records the exact minima as
  `F i = min i (n-1-i) + 1`, `G i = min i (n-2-i) + 1` (`i <= n-2`), `G (n-1) = 0`, and
  records `sum F + sum G = n(n+1)/2` as "checked by hand in both parities and numerically
  at n = 4..12" -- NOT machine-checked.  This file machine-checks it for every `n`:

    stair_closed            : sum_{i=0..m} min i (m-i) = m*m/4
    count_total             : (sum_i F n i) + (sum_i G n i) = n*(n+1)/2      (n >= 2)
    tri_le_minLen_of_counts : those two count families imply n(n+1)/2 <= minLen (T n)
    minLen_eq_tri_of_counts : hence minLen (T n) = n(n+1)/2

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalCount
import Strips11.Barrier

set_option maxHeartbeats 1000000

namespace Strips11
namespace M7Order

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count
open Strips11.M4B

variable {n : ℕ}

/-! ### 1. The staircase sum `sum_{i=0..m} min i (m-i)` -/

theorem min_add_one (a b : ℕ) : min (a+1) (b+1) = min a b + 1 := by omega

/-- `stair m = sum_{i=0}^{m} min i (m-i)`: the cells under the staircase. -/
def stair (m : ℕ) : ℕ := ∑ i ∈ Finset.range (m+1), min i (m-i)

/-- Two more rows of the staircase add one cell per column of the new row. -/
theorem stair_step (m : ℕ) : stair (m+2) = stair m + (m+1) := by
  unfold stair
  rw [Finset.sum_range_succ]
  have h1 : min (m+2) (m+2-(m+2)) = 0 := by simp
  rw [h1, Nat.add_zero]
  rw [Finset.sum_range_succ']
  have h0 : min 0 (m+2-0) = 0 := by simp
  rw [h0, Nat.add_zero]
  have h2 : ∀ i ∈ Finset.range (m+1), min (i+1) (m+2-(i+1)) = (min i (m-i) + 1) := by
    intro i hi
    have hi' : i ≤ m := by simp at hi; omega
    rw [show m+2-(i+1) = (m-i)+1 by omega]
    exact min_add_one i (m-i)
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  simp only [nsmul_one, Nat.cast_id]

theorem stair_even (k : ℕ) :
    (k+k)*(k+k)/4 + (k+k+1) = (k+k+2)*(k+k+2)/4 := by
  have e1 : (k+k)*(k+k) = 4*(k*k) := by ring
  have e2 : (k+k+2)*(k+k+2) = 4*(k*k + (2*k+1)) := by ring
  rw [e1, e2]
  omega

theorem stair_odd (k : ℕ) :
    (2*k+1)*(2*k+1)/4 + (2*k+1+1) = (2*k+1+2)*(2*k+1+2)/4 := by
  have e1 : (2*k+1)*(2*k+1) = 4*(k*k+k) + 1 := by ring
  have e2 : (2*k+1+2)*(2*k+1+2) = 4*(k*k+3*k+2) + 1 := by ring
  rw [e1, e2]
  omega

theorem stair_arith (m : ℕ) : m*m/4 + (m+1) = (m+2)*(m+2)/4 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk; exact stair_even k
  · subst hk; exact stair_odd k

/-- **The staircase sum in closed form.** -/
theorem stair_closed (m : ℕ) : stair m = m*m/4 := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih1 ih2 =>
      rw [stair_step, ih1]
      exact stair_arith m

/-! ### 2. The two target count families and their sums -/

/-- The `1`-side target: `min i (n-1-i) + 1`. -/
def F (n : ℕ) (i : Fin n) : ℕ := min i.val (n-1-i.val) + 1

/-- The `0`-side target: `min i (n-2-i) + 1` for `i <= n-2`, and `0` at `i = n-1`. -/
def G (n : ℕ) (i : Fin n) : ℕ := if i.val ≤ n-2 then min i.val (n-2-i.val) + 1 else 0

theorem stair_shift (m k : ℕ) (h : k = m+1) :
    stair m = ∑ i ∈ Finset.range k, min i (m-i) := by
  subst h; rfl

theorem sum_F (n : ℕ) (h : 1 ≤ n) : (∑ i : Fin n, F n i) = n + stair (n-1) := by
  unfold F
  rw [Fin.sum_univ_eq_sum_range (fun i => min i (n-1-i) + 1) n]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  simp only [nsmul_one, Nat.cast_id]
  have hst : stair (n-1) = ∑ i ∈ Finset.range n, min i (n-1-i) := by
    simp only [stair]
    rw [show n-1+1 = n from by omega]
  rw [hst]
  omega

theorem sum_G (n : ℕ) (h : 2 ≤ n) : (∑ i : Fin n, G n i) = (n-1) + stair (n-2) := by
  unfold G
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ n-2 then min i (n-2-i) + 1 else 0) n]
  have hsplit : (∑ i ∈ Finset.range n, (if i ≤ n-2 then min i (n-2-i)+1 else 0))
      = (∑ i ∈ Finset.range (n-1), (if i ≤ n-2 then min i (n-2-i)+1 else 0))
        + (if n-1 ≤ n-2 then min (n-1) (n-2-(n-1)) + 1 else 0) := by
    rw [show Finset.range n = Finset.range ((n-1)+1) from by rw [show n-1+1 = n from by omega]]
    rw [Finset.sum_range_succ]
  rw [hsplit]
  have hlast : (if n-1 ≤ n-2 then min (n-1) (n-2-(n-1)) + 1 else 0) = 0 := by
    rw [if_neg (by omega)]
  rw [hlast, Nat.add_zero]
  have hcongr : ∀ i ∈ Finset.range (n-1), (if i ≤ n-2 then min i (n-2-i)+1 else 0)
      = min i (n-2-i) + 1 := by
    intro i hi
    have hi' : i < n-1 := by simp at hi; omega
    rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl hcongr]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  simp only [nsmul_one, Nat.cast_id]
  have hst : stair (n-2) = ∑ i ∈ Finset.range (n-1), min i (n-2-i) := by
    simp only [stair]
    rw [show n-2+1 = n-1 from by omega]
  rw [hst]
  omega

/-! ### 3. The arithmetic identity -/

theorem arith_even (k : ℕ) :
    (k+k+1)*(k+k+1)/4 + (k+k)*(k+k)/4 = (k+k)*((k+k)+1)/2 := by
  have e1 : (k+k+1)*(k+k+1) = 4*(k*k+k) + 1 := by ring
  have e2 : (k+k)*(k+k) = 4*(k*k) := by ring
  have e3 : (k+k)*((k+k)+1) = 4*(k*k) + (2*k) := by ring
  rw [e1, e2, e3]; omega

theorem arith_odd (k : ℕ) :
    (2*k+1+1)*(2*k+1+1)/4 + (2*k+1)*(2*k+1)/4 = (2*k+1)*((2*k+1)+1)/2 := by
  have e1 : (2*k+1+1)*(2*k+1+1) = 4*((k+1)*(k+1)) := by ring
  have e2 : (2*k+1)*(2*k+1) = 4*(k*k+k) + 1 := by ring
  have e3 : (2*k+1)*((2*k+1)+1) = 4*(k*k+k) + (2*k+2) := by ring
  have f1 : (k+1)*(k+1) = k*k + 2*k + 1 := by ring
  rw [e1, e2, e3, f1]
  omega

/-- `(n+1)^2/4 + n^2/4 = n(n+1)/2`. -/
theorem arith_key (n : ℕ) : (n+1)*(n+1)/4 + n*n/4 = n*(n+1)/2 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk; exact arith_even k
  · subst hk; exact arith_odd k

/-- **The arithmetic identity that `TwoGoalCount` recorded as hand-checked.** -/
theorem count_total (n : ℕ) (h : 2 ≤ n) :
    (∑ i : Fin n, F n i) + (∑ i : Fin n, G n i) = n*(n+1)/2 := by
  rw [sum_F n (by omega), sum_G n h, stair_closed, stair_closed]
  have e1 : (n-1)*(n-1)/4 + n = (n+1)*(n+1)/4 := by
    have hh := stair_arith (n-1)
    rw [show (n-1)+1 = n from by omega, show (n-1)+2 = n+1 from by omega] at hh
    exact hh
  have e2 : (n-2)*(n-2)/4 + (n-1) = n*n/4 := by
    have hh := stair_arith (n-2)
    rw [show (n-2)+1 = n-1 from by omega, show (n-2)+2 = n from by omega] at hh
    exact hh
  have h4 : n + (n-1)*(n-1)/4 + (n-1 + (n-2)*(n-2)/4)
      = (n+1)*(n+1)/4 + n*n/4 := by omega
  rw [h4]
  exact arith_key n


/-! ### 5. Arithmetic of the milestone cap `3n-2` -/

/-- The forced milestone chain `n + (n-1) + (n-2) + 1` is exactly `3n-2`. -/
theorem chain_arith (n : ℕ) (h : 2 ≤ n) : n + (n-1) + (n-2) + 1 = 3*n - 2 := by omega

/-- `3n-2 < n(n+1)/2`: the milestone cap is strictly below the law, for `n >= 5`. -/
theorem chain_below_tri (n : ℕ) (h : 5 ≤ n) : 3*n - 2 < n*(n+1)/2 := by
  have e : n*(n+1) = n*n + n := by ring
  have hsq : 5*n ≤ n*n := by nlinarith
  have h2 : 2*(3*n-2) + 2 ≤ n*(n+1) := by omega
  omega

/-- `n + (n-1) + (n-2) + 2 <= n(n+1)/2` iff `n >= 5`: even one more forced step than the
milestone cap would need a different method only at `n = 5`. -/
theorem chain_succ_le_tri (n : ℕ) (h : 5 ≤ n) : 3*n - 2 + 1 ≤ n*(n+1)/2 := by
  have := chain_below_tri n h
  omega


/-! ### 6. The guard of a `1`-write at the goal position `n/2` (time-ordering, step 1) -/

/-- Every `1`-write at position `n/2` is guarded by a `1` at `n/2 - 1` (`up`) or at `n - n/2`
(`jumpUp`).  Parity-free. -/
theorem one_write_guard (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hv : a.eff.var.val = n/2) (hb : a.eff.val = true) :
    (a.pre.val = true ∧ a.pre.var.val + 1 = n/2) ∨
      (a.pre.val = true ∧ a.pre.var.val + n/2 = n) := by
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h2,h3,h4⟩ | ⟨h2,h3,h4⟩ |
    ⟨h2,h3,h4,h5⟩ | ⟨h2,h3,h4,h5⟩
  · rw [h4] at hv; omega
  · rw [h3] at hb; exact absurd hb (by simp)
  · exact Or.inl ⟨h2, by omega⟩
  · rw [h3] at hb; exact absurd hb (by simp)
  · exact Or.inr ⟨h2, by omega⟩
  · rw [h3] at hb; exact absurd hb (by simp)

/-- For **even** `n` the guard of every `1`-write at `n/2` is exactly `x (n/2 - 1) = 1`:
`jumpUp (n/2)` is unavailable because it needs `n <= n-1`. -/
theorem one_write_guard_even (hn : 2 ≤ n) (he : n % 2 = 0) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hv : a.eff.var.val = n/2) (hb : a.eff.val = true) :
    a.pre.val = true ∧ a.pre.var.val = n/2 - 1 := by
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h2,h3,h4⟩ | ⟨h2,h3,h4⟩ |
    ⟨h2,h3,h4,h5⟩ | ⟨h2,h3,h4,h5⟩
  · rw [h4] at hv; omega
  · rw [h3] at hb; exact absurd hb (by simp)
  · exact ⟨h2, by omega⟩
  · rw [h3] at hb; exact absurd hb (by simp)
  · exfalso; omega
  · rw [h3] at hb; exact absurd hb (by simp)

/-! ### 4. Wiring: the count bounds imply the law -/

/-- **The two count families give the two-goal lower bound.** -/
theorem tri_le_minLen_of_counts (hn : 2 ≤ n)
    (hF : ∀ π : List (Action (Fin n)), (T hn).Solves π → ∀ i : Fin n, F n i ≤ ones π i)
    (hG : ∀ π : List (Action (Fin n)), (T hn).Solves π → ∀ i : Fin n, G n i ≤ zeros π i) :
    n*(n+1)/2 ≤ minLen (T hn) := by
  have h1 := minLen_ge_of_counts hn (F n) (G n) hF hG
  rwa [count_total n hn] at h1

/-- **Hence the two-goal law, from the two count families.** -/
theorem minLen_eq_tri_of_counts (hn : 2 ≤ n)
    (hF : ∀ π : List (Action (Fin n)), (T hn).Solves π → ∀ i : Fin n, F n i ≤ ones π i)
    (hG : ∀ π : List (Action (Fin n)), (T hn).Solves π → ∀ i : Fin n, G n i ≤ zeros π i) :
    minLen (T hn) = n*(n+1)/2 :=
  le_antisymm (minLen_le_tri hn) (tri_le_minLen_of_counts hn hF hG)

#print axioms Strips11.M7Order.one_write_guard
#print axioms Strips11.M7Order.one_write_guard_even
#print axioms Strips11.M7Order.stair_closed
#print axioms Strips11.M7Order.count_total
#print axioms Strips11.M7Order.arith_key
#print axioms Strips11.M7Order.sum_F
#print axioms Strips11.M7Order.sum_G
#print axioms Strips11.M7Order.tri_le_minLen_of_counts
#print axioms Strips11.M7Order.chain_arith
#print axioms Strips11.M7Order.chain_below_tri
#print axioms Strips11.M7Order.chain_succ_le_tri
#print axioms Strips11.M7Order.minLen_eq_tri_of_counts

end M7Order
end Strips11
