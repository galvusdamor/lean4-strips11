/-
  THE EXACT INTERFACE for the missing two-goal lemma (swarm smw7s0noz m6; addendum 181).

  minLen_ge_of_counts : per-(variable,value) write counts give minLen with NO SLACK (sum_counts).
  So whoever proves the counts closes the two-goal law in one application.  The counts themselves are
  COMPUTATION (Dijkstra over 2^n, minima over all solving plans, n = 4..12), not proof.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE COUNTING INTERFACE FOR THE TWO-GOAL LOWER BOUND** (swarm smw7s0noz, m6).

  Companion of `TwoGoalCap.lean`.  That file shows that no literal potential can certify more than
  `n/2 + 1` steps on `T n`, so the missing all-`n` lower bound `minLen (T n) >= n(n+1)/2` cannot come
  from a potential/level argument at all.  This file states, machine-checked, what CAN carry it: a
  per-`(variable, value)` write count.

  * `ones π i` / `zeros π i`: the number of steps of `π` that write `x i` to `true` / to `false`.
  * `ones_add_zeros`: `ones π i + zeros π i = M7.wc i π` (the tree's write count of `i`).
  * `sum_counts`: `sum_i (ones π i + zeros π i) = |π|` -- the whole length is the sum of the
    per-(variable, value) counts, so per-variable counting bounds add up with no slack.
  * `minLen_ge_of_counts`: **if every solving plan of `T n` writes `x i` to `true` at least `F i`
    times and to `false` at least `G i` times, then `minLen (T n) >= sum F + sum G`.**

  Computation (NOT machine-checked, exhaustive over all solving plans for `n <= 12`): the minima are
  `F i = min (i) (n-1-i) + 1` and `G i = min (i) (n-2-i) + 1` for `i <= n-2`, `G (n-1) = 0`, and
  `sum F + sum G = n(n+1)/2` for every `n` (an arithmetic identity, checked by hand in both
  parities and numerically at `n = 4..12`).  So `minLen_ge_of_counts` together with those two
  families of per-variable counts is exactly the missing lemma.

  Axioms: propext, Classical.choice, Quot.sound (checked below).
-/
import Strips11.TwoGoalAll
import Strips11.RingT

set_option maxHeartbeats 1000000

namespace Strips11
namespace M6Count

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-- Number of steps of `π` that write `x i` to `true`. -/
def ones : List (Action (Fin n)) → Fin n → ℕ
  | [], _ => 0
  | a :: t, i => (if a.eff.var = i ∧ a.eff.val = true then 1 else 0) + ones t i

/-- Number of steps of `π` that write `x i` to `false`. -/
def zeros : List (Action (Fin n)) → Fin n → ℕ
  | [], _ => 0
  | a :: t, i => (if a.eff.var = i ∧ a.eff.val = false then 1 else 0) + zeros t i

@[simp] theorem ones_cons (a : Action (Fin n)) (t : List (Action (Fin n))) (i : Fin n) :
    ones (a :: t) i
      = (if a.eff.var = i ∧ a.eff.val = true then 1 else 0) + ones t i := rfl

@[simp] theorem zeros_cons (a : Action (Fin n)) (t : List (Action (Fin n))) (i : Fin n) :
    zeros (a :: t) i
      = (if a.eff.var = i ∧ a.eff.val = false then 1 else 0) + zeros t i := rfl

theorem ones_add_zeros (i : Fin n) (π : List (Action (Fin n))) :
    ones π i + zeros π i = M7.wc i π := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      have hAB : (if a.eff.var = i ∧ a.eff.val = true then 1 else 0)
          + (if a.eff.var = i ∧ a.eff.val = false then 1 else 0)
          = (if a.eff.var = i then 1 else 0) := by
        by_cases hv : a.eff.var = i
        · cases h : a.eff.val <;> simp [hv, h]
        · simp [hv]
      rw [ones_cons, zeros_cons, M7.wc_cons]
      omega

/-- **The length is the sum of the per-(variable, value) counts.** -/
theorem sum_counts (π : List (Action (Fin n))) :
    (∑ i : Fin n, (ones π i + zeros π i)) = π.length := by
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => ones_add_zeros i π)]
  exact M7Ring.sum_wc π

/-- **The counting interface**: per-`(variable, value)` write counts add up to a lower bound for the
shortest plan length. -/
theorem minLen_ge_of_counts (hn : 2 ≤ n) (F G : Fin n → ℕ)
    (hF : ∀ π : List (Action (Fin n)), (T hn).Solves π → ∀ i : Fin n, F i ≤ ones π i)
    (hG : ∀ π : List (Action (Fin n)), (T hn).Solves π → ∀ i : Fin n, G i ≤ zeros π i) :
    (∑ i : Fin n, F i) + (∑ i : Fin n, G i) ≤ minLen (T hn) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h1 : ∀ i : Fin n, F i + G i ≤ ones π i + zeros π i := by
    intro i
    have h2 := hF π hπ i
    have h3 := hG π hπ i
    omega
  have h2 : (∑ i : Fin n, (F i + G i)) ≤ ∑ i : Fin n, (ones π i + zeros π i) :=
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  rw [sum_counts] at h2
  rw [← hlen]
  calc (∑ i : Fin n, F i) + (∑ i : Fin n, G i) = ∑ i : Fin n, (F i + G i) :=
        (Finset.sum_add_distrib).symm
    _ ≤ π.length := h2

#print axioms Strips11.M6Count.sum_counts
#print axioms Strips11.M6Count.minLen_ge_of_counts
#print axioms Strips11.M6Count.ones_add_zeros

end M6Count
end Strips11
