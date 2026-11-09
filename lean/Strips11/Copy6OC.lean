/-
  **`OneClass` for `Copy6`**  (namespace `Strips11.Copy6OC`)

  `Copy6.T` is the value-conserving extremal at `n = 6` with `minLen = 22 > 21 = 6*5/2`: the smallest
  counterexample to the copy/rank picture, and one of the four `delta = 1` families of HANDOFF
  addendum 229.  Its dependency graph is NOT a chain, so `ChainClass.oneClass_of_chain` does not
  apply; it is

      0 -> 1,  0 -> 2 -> 3 -> 4 -> 5 -> 0,   and 1 -> 0

  (each edge in both values; only the `false`-valued actions are needed here).  The argument is a
  TWO-CLIMB one: every variable reaches `0`, and `0` reaches every variable; transitivity gives every
  pair.  This completes the certification of the `delta = 1` class: `gateT`, `ringT`, `flipT` and now
  `Copy6` are all certified frontier instances.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ACap
import Strips11.Copy6
import Strips11.SCCReduction

set_option maxHeartbeats 1000000

namespace Strips11
namespace Copy6OC

open Strips11.ACap
open Strips11.M4Copy6

/-- Membership of an action of `actL` in the task. -/
theorem mem_of_mem_actL {a : Action (Fin 6)} (h : a ∈ M4Copy6.actL) :
    a ∈ M4Copy6.T.acts := by
  show a ∈ M4Copy6.actL.toFinset
  exact List.mem_toFinset.mpr h

/-- The edge `0 -> 1`. -/
theorem dep_01 : Dep M4Copy6.T ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ := by
  refine ⟨⟨⟨⟨0, by norm_num⟩, false⟩, ⟨⟨1, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- The edge `0 -> 2`. -/
theorem dep_02 : Dep M4Copy6.T ⟨0, by norm_num⟩ ⟨2, by norm_num⟩ := by
  refine ⟨⟨⟨⟨0, by norm_num⟩, false⟩, ⟨⟨2, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- The edge `1 -> 0`. -/
theorem dep_10 : Dep M4Copy6.T ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ := by
  refine ⟨⟨⟨⟨1, by norm_num⟩, false⟩, ⟨⟨0, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- The edge `2 -> 3`. -/
theorem dep_23 : Dep M4Copy6.T ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ := by
  refine ⟨⟨⟨⟨2, by norm_num⟩, false⟩, ⟨⟨3, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- The edge `3 -> 4`. -/
theorem dep_34 : Dep M4Copy6.T ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ := by
  refine ⟨⟨⟨⟨3, by norm_num⟩, false⟩, ⟨⟨4, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- The edge `4 -> 5`. -/
theorem dep_45 : Dep M4Copy6.T ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ := by
  refine ⟨⟨⟨⟨4, by norm_num⟩, false⟩, ⟨⟨5, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- The edge `5 -> 0`. -/
theorem dep_50 : Dep M4Copy6.T ⟨5, by norm_num⟩ ⟨0, by norm_num⟩ := by
  refine ⟨⟨⟨⟨5, by norm_num⟩, false⟩, ⟨⟨0, by norm_num⟩, false⟩⟩,
    mem_of_mem_actL (by simp [M4Copy6.actL]), rfl, rfl⟩

/-- **Every variable reaches `0`.** -/
theorem reach_zero (v : Fin 6) : DepReach M4Copy6.T v ⟨0, by norm_num⟩ := by
  have h23 := dep_single dep_23
  have h34 := dep_single dep_34
  have h45 := dep_single dep_45
  have h50 := dep_single dep_50
  have h2 : DepReach M4Copy6.T ⟨2, by norm_num⟩ ⟨0, by norm_num⟩ :=
    depReach_trans h23 (depReach_trans h34 (depReach_trans h45 h50))
  have h3 : DepReach M4Copy6.T ⟨3, by norm_num⟩ ⟨0, by norm_num⟩ :=
    depReach_trans h34 (depReach_trans h45 h50)
  have h4 : DepReach M4Copy6.T ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ := depReach_trans h45 h50
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact dep_single dep_10
  · exact h2
  · exact h3
  · exact h4
  · exact h50

/-- **`0` reaches every variable.** -/
theorem reach_of_zero (v : Fin 6) : DepReach M4Copy6.T ⟨0, by norm_num⟩ v := by
  have h02 := dep_single dep_02
  have h23 := dep_single dep_23
  have h34 := dep_single dep_34
  have h45 := dep_single dep_45
  have h3 : DepReach M4Copy6.T ⟨0, by norm_num⟩ ⟨3, by norm_num⟩ := depReach_trans h02 h23
  have h4 : DepReach M4Copy6.T ⟨0, by norm_num⟩ ⟨4, by norm_num⟩ := depReach_trans h3 h34
  have h5 : DepReach M4Copy6.T ⟨0, by norm_num⟩ ⟨5, by norm_num⟩ := depReach_trans h4 h45
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact dep_single dep_01
  · exact h02
  · exact h3
  · exact h4
  · exact h5

/-- **`Copy6` is `OneClass`.** -/
theorem oneClass_copy6 : SCCRed.OneClass M4Copy6.T := by
  intro u _ v _
  exact depReach_trans (reach_zero u) (reach_of_zero v)

end Copy6OC
end Strips11

#print axioms Strips11.Copy6OC.oneClass_copy6
