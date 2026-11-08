/-
  zero_parent, zero_height, minLen_ge_three_halves : n + n/2 <= minLen (T n). The all-ones state contains no zero, so every later zero is created by a chain of 0-writes with H p = n-1-p increasing by <= 1; jumpDn's side condition n-2 <= 2*eff is load-bearing. ALSO: the apex descent is NOT forced (from U k both dn k and up(k-1) are effective) -- kills 'level t state is St t' -- and the blocking lemma for even n (hand proof) (smw851iw0 m3).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **A 0-CHAIN HEIGHT BOUND FOR THE TWO-GOAL FAMILY** (swarm smw851iw0, member m3).

  `T n` is `TwoGoalAll.T n`.  The main results:

      H p                       := n - 1 - p, the height of position p for a 0-chain
      zero_parent               : an action writing `0` at `w` is `seedDn` (H w = 1), or is
                                  guarded by a `0` at `g` with `H w <= H g + 1`
      zero_height               : from the all-ones state, a run ending with `x p = false`
                                  has length >= H p
      minLen_ge_three_halves    : n + n / 2 <= minLen (T n)

  The point: the all-ones state contains no zero at all, so EVERY `0` visible later was
  created by a chain of `0`-writes; the chain that produces `x (n/2 - 1) = 0` (a goal
  literal) has length at least `n - n/2`.  This is disjoint from the `n` `1`-writes that the
  ascent through the all-ones state forces, giving `n + n/2`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Barrier

set_option maxHeartbeats 2000000

namespace Strips11
namespace M3Z

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M4B

variable {n : ℕ}

/-! ### The height of a position -/

/-- Height of a position for the 0-chain: a `0` at position `p` costs at least `n - 1 - p`
steps from the all-ones state. -/
def H (p : Fin n) : ℕ := n - 1 - p.val

theorem jump_key (n e pre : ℕ) (h1 : pre + e + 3 = n) (h2 : n ≤ 2 * e + 2) :
    n - 1 - e ≤ n - 1 - pre + 1 := by
  omega

theorem last_key (n e : ℕ) (hn : 2 ≤ n) (h : e = n - 2) : n - 1 - e ≤ 1 := by
  omega

theorem dn_key (n e pre : ℕ) (h : pre = e + 1) : n - 1 - e ≤ n - 1 - pre + 1 := by
  omega

/-- **The parent inequality.**  An action of the family whose effect is `0` is either
`seedDn` (whose target is `x (n-2)`, of height `1`), or it is guarded by a `0` at a position
of height at least `H w - 1`, where `w` is the written position. -/
theorem zero_parent (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hval : a.eff.val = false) :
    H a.eff.var ≤ 1 ∨ (a.pre.val = false ∧ H a.eff.var ≤ H a.pre.var + 1) := by
  by_cases hlast : a.eff.var.val = n - 2
  · left
    exact last_key n a.eff.var.val hn hlast
  · right
    have ht : a.eff.var.val ≤ n - 3 := by
      have hlt := a.eff.var.isLt
      have hnz : a.eff.var.val ≠ n - 1 := last_no_zero hn ha hval
      omega
    rcases zero_write_guard2 hn (by omega) ha hval ht with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, dn_key n a.eff.var.val a.pre.var.val h2⟩
    · refine ⟨h1, ?_⟩
      have hk := jump_key n a.eff.var.val (n - 3 - a.eff.var.val) (by omega)
        (Nat.sub_le_iff_le_add.mp h3)
      show n - 1 - a.eff.var.val ≤ n - 1 - a.pre.var.val + 1
      rw [h2]
      exact hk

/-! ### The invariant along a run -/

/-- **The 0-chain height invariant.**  If every `0` of `s` has height at most `k`, then every
`0` of `run s π` has height at most `k + |π|`. -/
theorem zero_height_aux (hn : 2 ≤ n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)) (k : ℕ),
      (T hn).Valid s π → (∀ p : Fin n, s p = false → H p ≤ k) →
      ∀ p : Fin n, run s π p = false → H p ≤ k + π.length := by
  intro π
  induction π with
  | nil =>
      intro s k _ hinv p hp
      simpa using hinv p hp
  | cons a t ih =>
      intro s k hv hinv p hp
      obtain ⟨ha, hsat, hv'⟩ := hv
      have hk : ∀ q : Fin n, step s a q = false → H q ≤ k + 1 := by
        intro q hq
        by_cases hvar : q = a.eff.var
        · subst hvar
          have hq' : a.eff.val = false := ((State.set_same s a.eff).symm).trans hq
          rcases zero_parent hn ha hq' with h1 | ⟨h1, h2⟩
          · omega
          · have hgk : H a.pre.var ≤ k := by
              apply hinv
              show s a.pre.var = false
              rw [← h1]; exact hsat
            omega
        · have hq' : step s a q = s q := State.set_other s a.eff hvar
          rw [hq'] at hq
          have := hinv q hq
          omega
      have h2 := ih (step s a) (k + 1) hv' hk p hp
      rw [List.length_cons]
      omega

/-- **From the all-ones state, a run that ends with `x p = false` has length at least `H p`.** -/
theorem zero_height (hn : 2 ≤ n) (π : List (Action (Fin n)))
    (hv : (T hn).Valid (fun _ => true) π) (p : Fin n)
    (hp : run (fun _ => true) π p = false) : H p ≤ π.length := by
  have h := zero_height_aux hn π (fun _ => true) 0 hv
    (by intro q hq; exact absurd hq (by simp)) p hp
  simpa using h

/-! ### Splitting a valid plan at a concatenation -/

theorem valid_append_right (hn : 2 ≤ n) :
    ∀ {π₁ π₂ : List (Action (Fin n))} {s : State (Fin n)},
      (T hn).Valid s (π₁ ++ π₂) → (T hn).Valid (run s π₁) π₂ := by
  intro π₁
  induction π₁ with
  | nil => intro π₂ s h; exact h
  | cons a t ih => intro π₂ s h; rw [List.cons_append] at h; exact ih h.2.2

/-! ### The bound -/

/-- **`n + n/2 <= minLen (T n)`**: the ascent to the all-ones state forces `n` `1`-writes, and
the goal literal `x (n/2 - 1) = 0` forces a `0`-chain of length `n - n/2 >= n/2` after it. -/
theorem minLen_ge_three_halves (hn : 2 ≤ n) : n + n / 2 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have hval : (T hn).Valid (fun _ => false) π := hsol.1
  have hgoal : ∀ l ∈ (T hn).goal, (run (fun _ => false) π).Sat l := hsol.2
  obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones (by omega : 2 ≤ n) hsol
  -- the prefix π₁ reaches the all-ones state
  rw [heq] at hval
  have hv1 : (T hn).Valid (fun _ => false) π₁ :=
    valid_append_left (by omega) hval
  have honeq : run (fun _ => false) π₁ = fun _ => true := by
    funext i; exact hone i
  -- (A) the prefix has length at least `n`
  have hA : n ≤ π₁.length := by
    have h1 : ∀ i : Fin n, 1 ≤ M6Count.ones π₁ i := by
      intro i
      exact ones_pos_of_run_true (by omega) π₁ (fun _ => false) i hv1 rfl (hone i)
    have h2 : n ≤ ∑ i : Fin n, M6Count.ones π₁ i := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, M6Count.ones π₁ i := Finset.sum_le_sum (fun i _ => h1 i)
    have h3 : (∑ i : Fin n, M6Count.ones π₁ i) ≤ π₁.length := by
      calc (∑ i : Fin n, M6Count.ones π₁ i)
          ≤ ∑ i : Fin n, (M6Count.ones π₁ i + M6Count.zeros π₁ i) :=
            Finset.sum_le_sum (fun i _ => Nat.le_add_right _ _)
        _ = π₁.length := M6Count.sum_counts π₁
    omega
  -- (B) the suffix has length at least `n - n/2`
  have hv2 : (T hn).Valid (fun _ => true) π₂ := by
    have h := valid_append_right (by omega : 2 ≤ n) (s := (fun _ => false)) hval
    rw [honeq] at h
    exact h
  have hgoal2 : run (fun _ => true) π₂ ⟨n / 2 - 1, by omega⟩ = false := by
    have hmem : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hgoal _ hmem
    rw [heq, run_append', honeq] at h
    exact h
  have hB : n - n / 2 ≤ π₂.length := by
    have hq := zero_height (by omega : 2 ≤ n) π₂ hv2 ⟨n / 2 - 1, by omega⟩ hgoal2
    have hH : H (⟨n / 2 - 1, by omega⟩ : Fin n) = n - n / 2 := by
      show n - 1 - (n / 2 - 1) = n - n / 2
      omega
    omega
  have hlen2 : π.length = π₁.length + π₂.length := by rw [heq, List.length_append]
  omega

#print axioms Strips11.M3Z.zero_parent
#print axioms Strips11.M3Z.zero_height
#print axioms Strips11.M3Z.minLen_ge_three_halves

end M3Z
end Strips11
