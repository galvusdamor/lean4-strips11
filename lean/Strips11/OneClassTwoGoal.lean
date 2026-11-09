/-
  m7 / swarm smw96ztbe, direction d7.

  `SCCRed.OneClass (TwoGoalAll.T n)` FOR EVERY n (n >= 3), machine-checked.

  Why it matters: `OneClass` is the single-`D`-class of
  `SCCRed.polyPlans_iff_shortRunBound`, the class every extremal task of the
  tree lives in.  `TwoGoalAll.T n` is the family whose per-position write
  obligation (`M10Tent.tail_ge_of_tent`) is the surviving target of the round,
  and the tree has `OneClass` for it only pointwise (`Cert6Two`, `TwoGoal8b`,
  `TwoGoal9`, `TwoGoal10`).  With this theorem plus `M2B.two_goal_law` the
  frontier single class has a certified optimum `n(n+1)/2` at EVERY n >= 4.

  Method: `T n`'s action set is the plan's own, and the plan contains
  `up i : (x i = 1) -> x (i+1) := 1` (round 0) for every `i <= n-2`, `dn i`
  for every `1 <= i <= n-2` (round 0's 0-sweep), and `jumpUp 1` (round 1).
  So `Dep` has both arrows on every edge of the position path plus `n-1 -> 1`,
  and chaining gives `DepReach` between all positions.
-/
import Strips11.TwoGoalAll
import Strips11.SCCReduction
import Strips11.TwoGoalLaw

set_option maxHeartbeats 1000000

namespace Strips11
namespace M7OC

open Strips11.TwoGoalAll

variable {n : ℕ}

/-! ### Membership: the chain actions are in the plan -/

theorem up_mem_upChain (a : ℕ) : ∀ (m : ℕ) (h : a + m < n),
    ∀ (k : ℕ) (hk : k < m) (h2 : a + k + 1 < n),
      up (n := n) (a + k) h2 ∈ upChain (n := n) a m h
  | 0, h, k, hk, h2 => absurd hk (by omega)
  | m + 1, h, k, hk, h2 => by
      have he : upChain (n := n) a (m + 1) h
          = upChain (n := n) a m (by omega) ++ [up (n := n) (a + m) (by omega)] := rfl
      rw [he, List.mem_append]
      by_cases hk' : k < m
      · exact Or.inl (up_mem_upChain a m (by omega) k hk' h2)
      · have hkm : k = m := by omega
        subst hkm
        exact Or.inr (by simp)

theorem dn_mem_dnChain (t : ℕ) : ∀ (m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1),
    ∀ (j : ℕ) (hj : j < m) (h2 : t - j + 1 < n),
      dn (n := n) (t - j + 1) h2 ∈ dnChain (n := n) t m h hm
  | 0, h, hm, j, hj, h2 => absurd hj (by omega)
  | m + 1, h, hm, j, hj, h2 => by
      have he : dnChain (n := n) t (m + 1) h hm
          = dnChain (n := n) t m h (by omega) ++ [dn (n := n) (t - m + 1) (by omega)] := rfl
      rw [he, List.mem_append]
      by_cases hj' : j < m
      · exact Or.inl (dn_mem_dnChain t m (by omega) (by omega) j hj' h2)
      · have hjm : j = m := by omega
        subst hjm
        exact Or.inr (by simp)

theorem up_mem_plan (hn : 2 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    up (n := n) i hi ∈ plan hn := by
  have hh : up (n := n) i hi ∈ upChain (n := n) 0 (n - 1) (by omega) := by
    have h := up_mem_upChain (n := n) 0 (n - 1) (by omega) i (by omega) (by omega)
    simpa using h
  have h0 : up (n := n) i hi ∈ roundA0 hn := List.mem_cons_of_mem _ hh
  exact List.mem_append_left _ (List.mem_append_left _ h0)

theorem dn_mem_plan (hn : 3 ≤ n) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n - 2) :
    dn (n := n) i (by omega) ∈ plan (by omega : 2 ≤ n) := by
  have hb : dn (n := n) i (by omega) ∈ roundB0 (n := n) (by omega : 2 ≤ n) := by
    have h3 : 3 ≤ n := hn
    have hh := dn_mem_dnChain (n := n) (n - 3) (n - 2) (by omega) (by omega)
      (n - 2 - i) (by omega) (by omega)
    simp only [roundB0]
    rw [dif_pos h3]
    refine List.mem_cons_of_mem _ ?_
    simpa [show n - 3 - (n - 2 - i) + 1 = i by omega] using hh
  exact List.mem_append_left _ (List.mem_append_right _ hb)

theorem roundAj_one_sub_stages (hn : 2 ≤ n) (hn3 : 3 ≤ n) : ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), 1 ≤ m →
    ∀ a, a ∈ roundAj (n := n) 1 (by omega) (by omega) → a ∈ stages hn m hm
  | 0, hm, h1, a, ha => absurd h1 (by omega)
  | m + 1, hm, h1, a, ha => by
      have he : stages hn (m + 1) hm
          = (stages hn m (by omega) ++ roundAj (n := n) (m + 1) (by omega) (by omega))
            ++ roundBj' (n := n) (m + 1) (by omega) := rfl
      rw [he]
      cases m with
      | zero =>
          exact List.mem_append_left _ (List.mem_append_right _ (by simpa using ha))
      | succ m' =>
          exact List.mem_append_left _ (List.mem_append_left _
            (roundAj_one_sub_stages hn hn3 (m' + 1) (by omega) (by omega) a ha))

theorem jumpUp_one_mem_plan (hn : 3 ≤ n) :
    jumpUp (n := n) 1 (by omega) (by omega) ∈ plan (by omega : 2 ≤ n) := by
  have hm1 : 1 ≤ (n - 1) / 2 := by omega
  have hstage : jumpUp (n := n) 1 (by omega) (by omega)
      ∈ stages (by omega : 2 ≤ n) ((n - 1) / 2) (by omega) :=
    roundAj_one_sub_stages (by omega : 2 ≤ n) (by omega : 3 ≤ n) ((n - 1) / 2) (by omega) hm1
      (jumpUp (n := n) 1 (by omega) (by omega)) (by
        show jumpUp (n := n) 1 (by omega) (by omega)
          ∈ roundAj (n := n) 1 (by omega) (by omega)
        rw [roundAj]
        exact List.mem_cons_self)
  exact List.mem_append_right _ hstage

/-! ### `Dep` edges -/

theorem dep_up (hn : 2 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    ACap.Dep (TwoGoalAll.T hn) ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  have hmem : up (n := n) i hi ∈ (TwoGoalAll.T hn).acts := by
    show up (n := n) i hi ∈ (plan hn).toFinset
    simpa using up_mem_plan hn hi
  exact ⟨up (n := n) i hi, hmem, Fin.ext rfl, rfl⟩

theorem dep_dn (hn : 3 ≤ n) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n - 2) :
    ACap.Dep (TwoGoalAll.T (by omega : 2 ≤ n)) ⟨i, by omega⟩ ⟨i - 1, by omega⟩ := by
  have hmem : dn (n := n) i (by omega) ∈ (TwoGoalAll.T (by omega : 2 ≤ n)).acts := by
    show dn (n := n) i (by omega) ∈ (plan (by omega : 2 ≤ n)).toFinset
    simpa using dn_mem_plan hn h1 hi
  exact ⟨dn (n := n) i (by omega), hmem, Fin.ext rfl, rfl⟩

theorem dep_jump (hn : 3 ≤ n) :
    ACap.Dep (TwoGoalAll.T (by omega : 2 ≤ n)) ⟨n - 1, by omega⟩ ⟨1, by omega⟩ := by
  have hmem : jumpUp (n := n) 1 (by omega) (by omega)
      ∈ (TwoGoalAll.T (by omega : 2 ≤ n)).acts := by
    show jumpUp (n := n) 1 (by omega) (by omega) ∈ (plan (by omega : 2 ≤ n)).toFinset
    simpa using jumpUp_one_mem_plan hn
  exact ⟨jumpUp (n := n) 1 (by omega) (by omega), hmem, Fin.ext rfl, Fin.ext rfl⟩

/-! ### Reachability along the position path -/

theorem depReach_up (hn : 2 ≤ n) (v : ℕ) (hv : v < n) :
    ACap.DepReach (TwoGoalAll.T hn) ⟨0, by omega⟩ ⟨v, hv⟩ := by
  induction v with
  | zero => exact ACap.depReach_refl _ _
  | succ v ih =>
      have ih' : ACap.DepReach (TwoGoalAll.T hn) ⟨0, by omega⟩ ⟨v, by omega⟩ := ih (by omega)
      have hstep : ACap.DepReach (TwoGoalAll.T hn) ⟨v, by omega⟩ ⟨v + 1, hv⟩ :=
        ACap.dep_single (dep_up hn (i := v) (by omega))
      exact ACap.depReach_trans ih' hstep

theorem depReach_down (hn : 3 ≤ n) (u : ℕ) (hu : u < n) (hu2 : u ≤ n - 2) :
    ACap.DepReach (TwoGoalAll.T (by omega : 2 ≤ n)) ⟨u, hu⟩ ⟨0, by omega⟩ := by
  induction u with
  | zero => exact ACap.depReach_refl _ _
  | succ u ih =>
      have ih' : ACap.DepReach (TwoGoalAll.T (by omega : 2 ≤ n)) ⟨u, by omega⟩ ⟨0, by omega⟩ :=
        ih (by omega) (by omega)
      have hstep : ACap.DepReach (TwoGoalAll.T (by omega : 2 ≤ n))
          ⟨u + 1, hu⟩ ⟨u, by omega⟩ :=
        ACap.dep_single (dep_dn hn (i := u + 1) (by omega) (by omega))
      exact ACap.depReach_trans hstep ih'

/-! ### The result -/

theorem T_oneClass (hn : 3 ≤ n) : SCCRed.OneClass (TwoGoalAll.T (by omega : 2 ≤ n)) := by
  intro u _ v _
  by_cases hu : u.val = n - 1
  · have hue : u = (⟨n - 1, by omega⟩ : Fin n) := Fin.ext (by rw [hu])
    rw [hue]
    have hj : ACap.DepReach (TwoGoalAll.T (by omega : 2 ≤ n))
        (⟨n - 1, by omega⟩ : Fin n) ⟨1, by omega⟩ :=
      ACap.dep_single (dep_jump hn)
    have hd : ACap.DepReach (TwoGoalAll.T (by omega : 2 ≤ n))
        (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ :=
      depReach_down (by omega : 3 ≤ n) 1 (by omega) (by omega)
    have hu' : ACap.DepReach (TwoGoalAll.T (by omega : 2 ≤ n))
        (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ := hd
    exact ACap.depReach_trans hj
      (ACap.depReach_trans hu' (depReach_up (by omega : 2 ≤ n) v.val v.isLt))
  · have hu2 : u.val ≤ n - 2 := by omega
    exact ACap.depReach_trans (depReach_down hn u.val u.isLt hu2)
      (depReach_up (by omega : 2 ≤ n) v.val v.isLt)

/-- **A certified optimum in the frontier single class at every `n >= 4`.** -/
theorem T_certified (hn : 4 ≤ n) :
    SCCRed.OneClass (TwoGoalAll.T (by omega : 2 ≤ n)) ∧
      Witness.minLen (TwoGoalAll.T (by omega : 2 ≤ n)) = n * (n + 1) / 2 :=
  ⟨T_oneClass (by omega), M2B.two_goal_law (by omega) hn⟩

theorem T_certified_11 : Witness.minLen (TwoGoalAll.T (by omega : 2 ≤ 11)) = 66 := by
  have h := (T_certified (n := 11) (by norm_num)).2
  norm_num at h
  exact h

#check @T_oneClass
#check @T_certified
#print axioms T_oneClass
#print axioms T_certified
#print axioms T_certified_11
#print axioms up_mem_upChain
#print axioms dn_mem_dnChain
#print axioms up_mem_plan
#print axioms dn_mem_plan
#print axioms roundAj_one_sub_stages
#print axioms jumpUp_one_mem_plan
#print axioms dep_up
#print axioms dep_dn
#print axioms dep_jump
#print axioms depReach_up
#print axioms depReach_down

end M7OC
end Strips11
