/-
  **`Cert8b.T` IS SINGLE-CLASS**: `SCCRed.OneClass Cert8b.T`, so its exact `minLen = 59` at `n = 8`
  counts for the frontier — it beats `M8Cert`'s 52, which was certified first.

  Found by round nineteen m8's audit: `Cert8b.lean` proves `T_minLen = 59` and never mentions
  `OneClass`. Structure of the proof: every variable reaches `0` and `0` reaches every variable, so
  `u ->* 0 ->* v`; the twelve `Dep` edges used are discharged by evaluating the action list.
-/
import Strips11.Cert8b
import Strips11.SCCReduction

set_option maxHeartbeats 1000000

namespace Strips11
namespace Cert8bOC

open Strips11.ACap

abbrev T : Task (Fin 8) := Cert8b.T

theorem dep_0_6 : Dep T ⟨0, by decide⟩ ⟨6, by decide⟩ :=
  ⟨⟨⟨0, false⟩, ⟨6, true⟩⟩, by decide, by decide, by decide⟩
theorem dep_0_3 : Dep T ⟨0, by decide⟩ ⟨3, by decide⟩ :=
  ⟨⟨⟨0, true⟩, ⟨3, true⟩⟩, by decide, by decide, by decide⟩
theorem dep_1_2 : Dep T ⟨1, by decide⟩ ⟨2, by decide⟩ :=
  ⟨⟨⟨1, true⟩, ⟨2, true⟩⟩, by decide, by decide, by decide⟩
theorem dep_2_0 : Dep T ⟨2, by decide⟩ ⟨0, by decide⟩ :=
  ⟨⟨⟨2, true⟩, ⟨0, true⟩⟩, by decide, by decide, by decide⟩
theorem dep_3_1 : Dep T ⟨3, by decide⟩ ⟨1, by decide⟩ :=
  ⟨⟨⟨3, false⟩, ⟨1, false⟩⟩, by decide, by decide, by decide⟩
theorem dep_3_4 : Dep T ⟨3, by decide⟩ ⟨4, by decide⟩ :=
  ⟨⟨⟨3, true⟩, ⟨4, true⟩⟩, by decide, by decide, by decide⟩
theorem dep_3_7 : Dep T ⟨3, by decide⟩ ⟨7, by decide⟩ :=
  ⟨⟨⟨3, false⟩, ⟨7, false⟩⟩, by decide, by decide, by decide⟩
theorem dep_4_2 : Dep T ⟨4, by decide⟩ ⟨2, by decide⟩ :=
  ⟨⟨⟨4, false⟩, ⟨2, false⟩⟩, by decide, by decide, by decide⟩
theorem dep_4_5 : Dep T ⟨4, by decide⟩ ⟨5, by decide⟩ :=
  ⟨⟨⟨4, true⟩, ⟨5, true⟩⟩, by decide, by decide, by decide⟩
theorem dep_5_4 : Dep T ⟨5, by decide⟩ ⟨4, by decide⟩ :=
  ⟨⟨⟨5, false⟩, ⟨4, false⟩⟩, by decide, by decide, by decide⟩
theorem dep_6_2 : Dep T ⟨6, by decide⟩ ⟨2, by decide⟩ :=
  ⟨⟨⟨6, false⟩, ⟨2, false⟩⟩, by decide, by decide, by decide⟩
theorem dep_7_0 : Dep T ⟨7, by decide⟩ ⟨0, by decide⟩ :=
  ⟨⟨⟨7, true⟩, ⟨0, false⟩⟩, by decide, by decide, by decide⟩

theorem to_zero (u : Fin 8) : DepReach T u ⟨0, by decide⟩ := by
  fin_cases u
  · exact Relation.ReflTransGen.refl
  · exact (dep_single dep_1_2).trans (dep_single dep_2_0)
  · exact dep_single dep_2_0
  · exact (dep_single dep_3_7).trans (dep_single dep_7_0)
  · exact (dep_single dep_4_2).trans (dep_single dep_2_0)
  · exact ((dep_single dep_5_4).trans (dep_single dep_4_2)).trans (dep_single dep_2_0)
  · exact (dep_single dep_6_2).trans (dep_single dep_2_0)
  · exact dep_single dep_7_0

theorem from_zero (v : Fin 8) : DepReach T ⟨0, by decide⟩ v := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact (dep_single dep_0_3).trans (dep_single dep_3_1)
  · exact (dep_single dep_0_6).trans (dep_single dep_6_2)
  · exact dep_single dep_0_3
  · exact (dep_single dep_0_3).trans (dep_single dep_3_4)
  · exact ((dep_single dep_0_3).trans (dep_single dep_3_4)).trans (dep_single dep_4_5)
  · exact dep_single dep_0_6
  · exact (dep_single dep_0_3).trans (dep_single dep_3_7)

/-- **`Cert8b.T` is a single-`D`-class task**, so its exact `minLen = 59` at `n = 8` is a frontier
instance — better than the first-certified `M8Cert` (52). -/
theorem T_oneClass : SCCRed.OneClass T := by
  intro u _ v _
  exact (to_zero u).trans (from_zero v)

#print axioms to_zero
#print axioms from_zero
#print axioms T_oneClass

end Cert8bOC
end Strips11
