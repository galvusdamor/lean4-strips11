/-
  descent_bound : n + (n - n/2) <= minLen (T n); dist_from_all_ones_ge; and the reusable inv_gen / zeros_ge_of_all_ones (if every false p of s has n-1-p <= c then every false p of run s sigma has n-1-p <= c + sum_i zeros sigma i), inducted against Shaped2. From 1^n a zero is created only at x(n-2) and descends one place at a time, so this counts ONE wave round; tri(n-1) needs n/2 nested rounds (smw851iw0 m5).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  A NEW ALL-`n` LOWER BOUND FOR THE TWO-GOAL FAMILY.

      descent_bound :  n + (n - n / 2) <= minLen (T n)      (all n >= 2)

  This improves the recorded best all-`n` bound `n + 1 <= minLen (T n)`
  (`TwoGoPre.minLen_ge_succ`), strictly for `n >= 3`.

  THE IDEA.  `Barrier.exists_all_ones` says every solving plan factors as
  `pi_1 ++ pi_2` with `run init pi_1` the all-ones state.  From the all-ones
  state the zero wave can only be created at `x (n-2)` and can only move DOWN
  one position at a time (`jumpDn` can only carry a zero from a lower position
  to a higher one, never past the current lowest zero).  Formally:

      inv_gen :  if every false position of `s` is at least `n-1-c`, then every
                 false position of `run s sigma` is at least `n-1-(c + sum_i zeros sigma i)`,

  proved by induction on `sigma` against the six numeric action shapes
  (`M4B.Shaped2`, whose two jump side conditions are exactly what makes the
  `jumpDn` case go through).  Instantiating at `c = 0` and at the goal position
  `n/2-1` gives `n - n/2 <= sum_i zeros pi_2 i`, and `Barrier.sum_ones_ge`
  gives `n <= sum_i ones pi i`.  The length is exactly the sum of all counts
  (`M6Count.sum_counts`), so both halves add.

  What this does NOT do: it is one round of the wave, not `n/2` of them, so it
  is linear, not `tri(n-1)`.  The exact counts are stated in `CountPair.lean`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalPrefix
import Strips11.Barrier

set_option maxHeartbeats 2000000

namespace Strips11
namespace M5Descent

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count

variable {n : ℕ}

/-! ### Sum lemmas for the zero-write counts -/

theorem zeros_append (phi rho : List (Action (Fin n))) (i : Fin n) :
    zeros (phi ++ rho) i = zeros phi i + zeros rho i := by
  induction phi with
  | nil => exact (Nat.zero_add (zeros rho i)).symm
  | cons a t ih => simp only [List.cons_append, zeros_cons, ih]; omega

theorem sum_zeros_cons (a : Action (Fin n)) (t : List (Action (Fin n))) :
    (∑ i : Fin n, zeros (a :: t) i)
      = (if a.eff.val = false then 1 else 0) + ∑ i : Fin n, zeros t i := by
  have h : ∀ i : Fin n, zeros (a :: t) i
      = (if a.eff.var = i ∧ a.eff.val = false then (1 : ℕ) else 0) + zeros t i :=
    fun i => zeros_cons a t i
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h i), Finset.sum_add_distrib]
  have h2 : (∑ i : Fin n, (if a.eff.var = i ∧ a.eff.val = false then (1 : ℕ) else 0))
      = (if a.eff.val = false then 1 else 0) := by
    rw [Finset.sum_eq_single (a.eff.var)]
    · by_cases hv : a.eff.val = false <;> simp [hv]
    · intro b _ hb
      have hne : ¬ (a.eff.var = b) := fun hh => hb hh.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2]

/-! ### The descent invariant -/

/-- The number of zero-write steps so far bounds how far down a false position
can be. -/
theorem inv_gen {hn : 2 ≤ n} :
    ∀ (sigma : List (Action (Fin n))) (s : State (Fin n)) (c : ℕ),
      (∀ p : Fin n, s p = false → n - 1 - p.val ≤ c) → (T hn).Valid s sigma →
      ∀ p : Fin n, (run s sigma) p = false →
        n - 1 - p.val ≤ c + ∑ i : Fin n, zeros sigma i := by
  intro sigma
  induction sigma with
  | nil =>
      intro s c hc _ p hp
      have h := hc p hp
      have h2 : (∑ i : Fin n, zeros ([] : List (Action (Fin n))) i) = 0 :=
        Finset.sum_eq_zero (fun i _ => rfl)
      omega
  | cons a t ih =>
      intro s c hc hv p hp
      obtain ⟨ha, hsat, hv'⟩ := hv
      have hsatv : s a.pre.var = a.pre.val := hsat
      have hshape := M4B.shaped2_of_mem_acts hn ha
      have key : ∀ q : Fin n, (step s a) q = false →
          n - 1 - q.val ≤ c + (if a.eff.val = false then 1 else 0) := by
        intro q hq
        by_cases hval : a.eff.val = false
        · rw [if_pos hval]
          by_cases hqv : q = a.eff.var
          · subst hqv
            rcases hshape with ⟨hv1, hp1, hb1, hz1⟩ | ⟨hv1, hp1, hb1, hz1⟩ |
              ⟨hp1, hb1, hvv⟩ | ⟨hp1, hb1, hvv⟩ | ⟨hp1, hb1, hsum, hside⟩ |
              ⟨hp1, hb1, hsum, hside⟩
            · rw [hb1] at hval; exact absurd hval (by simp)
            · rw [hz1]; omega
            · rw [hb1] at hval; exact absurd hval (by simp)
            · have hguard : s a.pre.var = false := by rw [hsatv, hp1]
              have h1 := hc a.pre.var hguard
              omega
            · rw [hb1] at hval; exact absurd hval (by simp)
            · have hguard : s a.pre.var = false := by rw [hsatv, hp1]
              have h1 := hc a.pre.var hguard
              omega
          · have hqs : s q = false := by
              rw [← hq]
              exact (step_of_ne s a hqv).symm
            have h1 := hc q hqs
            omega
        · rw [if_neg hval]
          have hqs : s q = false := by
            by_cases hqv : q = a.eff.var
            · subst hqv
              rw [step_of_eq s a rfl] at hq
              exact absurd hq hval
            · rwa [step_of_ne s a hqv] at hq
          exact hc q hqs
      have hrec := ih (step s a) (c + (if a.eff.val = false then 1 else 0)) key hv' p hp
      rw [sum_zeros_cons a t]
      omega

/-- From the all-ones state, a false position `p` costs at least `n-1-p` zero writes. -/
theorem zeros_ge_of_all_ones {hn : 2 ≤ n} (sigma : List (Action (Fin n)))
    (hv : (T hn).Valid (fun _ => true) sigma) (p : Fin n)
    (hp : (run (fun _ => true) sigma) p = false) :
    n - 1 - p.val ≤ ∑ i : Fin n, zeros sigma i := by
  have h := inv_gen (hn := hn) sigma (fun _ => true) 0
    (fun q hq => absurd hq (by simp)) hv p hp
  simpa using h


/-- The same bound stated as a DISTANCE lower bound from the all-ones pivot: any plan
valid from `1^n` that ends with `x (n/2-1) = false` has length at least `n - n/2`. -/
theorem dist_from_all_ones_ge {hn : 2 ≤ n} (sigma : List (Action (Fin n)))
    (hv : (T hn).Valid (fun _ => true) sigma)
    (hp : (run (fun _ => true) sigma) ⟨n / 2 - 1, by omega⟩ = false) :
    n - n / 2 ≤ sigma.length := by
  have h := zeros_ge_of_all_ones sigma hv ⟨n / 2 - 1, by omega⟩ hp
  have hval : (⟨n / 2 - 1, by omega⟩ : Fin n).val = n / 2 - 1 := rfl
  rw [hval] at h
  have hle : (∑ i : Fin n, zeros sigma i) ≤ sigma.length := by
    rw [← sum_counts sigma]
    exact Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.le_add_left _ _)
  omega

/-! ### The bound -/

/-- `n + (n - n/2) <= minLen (T n)`, an improvement of the recorded `n + 1`. -/
theorem descent_bound (hn : 2 ≤ n) : n + (n - n / 2) ≤ minLen (T hn) := by
  classical
  obtain ⟨pi, hsol, hlen⟩ := Witness.minLen_spec (plan_solves_all hn)
  obtain ⟨hv, hg⟩ := hsol
  obtain ⟨pi1, pi2, heq, hone⟩ := M4B.exists_all_ones hn ⟨hv, hg⟩
  have hrun1 : run (T hn).init pi1 = (fun _ => true) := by
    funext i; exact hone i
  have hv2 : (T hn).Valid (fun _ => true) pi2 := by
    have hv' : (T hn).Valid (T hn).init (pi1 ++ pi2) := heq ▸ hv
    have h2 := (Bounds.valid_append (T hn) (T hn).init pi1 pi2).mp hv'
    rw [hrun1] at h2
    exact h2.2
  have hmem : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ goalF hn
    simp [goalF]
  have hgoal0 : (run (T hn).init pi) ⟨n / 2 - 1, by omega⟩ = false := hg _ hmem
  rw [heq, Bounds.run_append, hrun1] at hgoal0
  have hdescent :
      n - 1 - (⟨n / 2 - 1, by omega⟩ : Fin n).val ≤ ∑ i : Fin n, zeros pi2 i :=
    zeros_ge_of_all_ones pi2 hv2 _ hgoal0
  have hsum : (∑ i : Fin n, zeros pi2 i) ≤ ∑ i : Fin n, zeros pi i := by
    rw [heq, Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => zeros_append pi1 pi2 i)]
    exact Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.le_add_left _ _)
  have hone_ge : n ≤ ∑ i : Fin n, ones pi i := M4B.sum_ones_ge hn ⟨hv, hg⟩
  have hsplit : pi.length = (∑ i : Fin n, ones pi i) + (∑ i : Fin n, zeros pi i) := by
    rw [← sum_counts pi, Finset.sum_add_distrib]
  have hval : (⟨n / 2 - 1, by omega⟩ : Fin n).val = n / 2 - 1 := rfl
  rw [hval] at hdescent
  omega

#print axioms Strips11.M5Descent.descent_bound
#print axioms Strips11.M5Descent.inv_gen
#print axioms Strips11.M5Descent.zeros_ge_of_all_ones
#print axioms Strips11.M5Descent.dist_from_all_ones_ge

end M5Descent
end Strips11
