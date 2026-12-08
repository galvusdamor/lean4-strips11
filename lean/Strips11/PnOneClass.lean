/-
  **`P_n` IS IN THE FRONTIER CLASS, FOR EVERY `n`**  (namespace `Strips11.PnOC`)

  `SCCRed.OneClass (PnAll.P hn)` for every `n >= 3`: the twisted-cycle family `P_n`, whose exact law
  `minLen = (n^2+5n)/2 - 3 / - 7` is the sharpest certified quadratic coefficient among the tree's
  families, lies in the class that `SCCRed.polyPlans_iff_shortRunBound` reduces `PolyPlans` to.

  Before this file only `M4Gate.gateT` (`gateT_oneClass`) and `TwoGoalAll.T n` (`M7OC.T_oneClass`)
  were certified `OneClass`; `P_n`, `ringT`, `flipT`, `Copy6` were single-class by computation only
  (HANDOFF addendum 227).

  The dependency graph of `P_n` has three edge families on `x 0 .. x (n-1)`: the chain `j -> j+1`
  (from `aOP j b`), the twist `n-1 -> 0` (from `wAct b`), and the chord `2 -> 0` (from `kAct`).
  Every variable reaches every other: climb the chain to `n-1`, take the twist to `0`, climb again.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.PnAll
import Strips11.SCCReduction

set_option maxHeartbeats 1000000

namespace Strips11
namespace PnOC

open Strips11.ACap
open Strips11.PnAll

variable {n : ℕ}

/-! ### The edge forms as actions of `P n` -/

theorem aOP_true_mem (hn : 3 ≤ n) (i : Fin (n - 1)) :
    PnAll.aOP i true ∈ (PnAll.P hn).acts :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))

/-- The chain edge `j -> j+1`. -/
theorem dep_succ (hn : 3 ≤ n) (j : Fin n) (h : j.val + 1 < n) :
    Dep (PnAll.P hn) j ⟨j.val + 1, h⟩ := by
  have hj : j.val < n - 1 := by omega
  refine ⟨PnAll.aOP ⟨j.val, hj⟩ true, aOP_true_mem hn _, ?_, ?_⟩
  · show (⟨j.val, by omega⟩ : Fin n) = j
    exact Fin.ext rfl
  · rfl

/-- The twist edge `n-1 -> 0`. -/
theorem dep_twist (hn : 3 ≤ n) :
    Dep (PnAll.P hn) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  have h0 : 0 < n := by omega
  refine ⟨PnAll.wAct h0 false, ?_, ?_, ?_⟩
  · refine Finset.mem_union.mpr (Or.inr ?_)
    exact Finset.mem_insert.mpr (Or.inl rfl)
  · rfl
  · rfl

/-! ### Climbing the chain, indexed by the distance `d` -/

theorem reach_d (hn : 3 ≤ n) (u : Fin n) :
    ∀ (d : ℕ) (hd : u.val + d < n),
      DepReach (PnAll.P hn) u ⟨u.val + d, hd⟩
  | 0, hd => Relation.ReflTransGen.refl
  | (d + 1), hd => by
      have hprev : u.val + d < n := by omega
      have hval : (⟨u.val + d, hprev⟩ : Fin n).val + 1 < n := hd
      have hstep : Dep (PnAll.P hn) ⟨u.val + d, hprev⟩ ⟨u.val + (d + 1), hd⟩ :=
        dep_succ hn ⟨u.val + d, hprev⟩ hval
      exact depReach_trans (reach_d hn u d hprev) (dep_single hstep)

/-- The chain direction: if `u.val <= v.val` then `u` reaches `v`. -/
theorem reach_up (hn : 3 ≤ n) {u v : Fin n} (h : u.val ≤ v.val) :
    DepReach (PnAll.P hn) u v := by
  have hsum : u.val + (v.val - u.val) = v.val := Nat.add_sub_of_le h
  have hd : u.val + (v.val - u.val) < n := by rw [hsum]; exact v.isLt
  have hfin : (⟨u.val + (v.val - u.val), hd⟩ : Fin n) = v := Fin.ext hsum
  have hrec := reach_d hn u (v.val - u.val) hd
  rwa [hfin] at hrec

/-- **`P_n` is in the frontier class**: every pair of variables is dependency-connected. -/
theorem reach_all (hn : 3 ≤ n) (u v : Fin n) : DepReach (PnAll.P hn) u v := by
  by_cases huv : u.val ≤ v.val
  · exact reach_up hn huv
  · have hu : u.val ≤ n - 1 := by omega
    have htop : DepReach (PnAll.P hn) u ⟨n - 1, by omega⟩ := reach_up hn hu
    have hbot : DepReach (PnAll.P hn) ⟨0, by omega⟩ v :=
      reach_up hn (Nat.zero_le _)
    exact depReach_trans htop
      (depReach_trans (dep_single (dep_twist hn)) hbot)

/-- **`OneClass (P n)`**, the statement that `P_n` lies in the class `PolyPlans` reduces to. -/
theorem oneClass_P (hn : 3 ≤ n) : SCCRed.OneClass (PnAll.P hn) :=
  fun u _ v _ => reach_all hn u v

end PnOC
end Strips11

#print axioms Strips11.PnOC.aOP_true_mem
#print axioms Strips11.PnOC.dep_succ
#print axioms Strips11.PnOC.dep_twist
#print axioms Strips11.PnOC.reach_d
#print axioms Strips11.PnOC.reach_up
#print axioms Strips11.PnOC.reach_all
#print axioms Strips11.PnOC.oneClass_P
