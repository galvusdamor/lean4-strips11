/-
  OneClass for the certified closed tracks M8Ring.N4..N8 (from the k-cycle), hence p 4>=7 with n4_depth_lower discharged, p 5>=4, p 6>=7, p 7>=5, p 8>=6 (swarm smw7s0noz m2; addendum 178/180).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  `p 4 >= 7` FROM THE TREE'S OWN CERTIFIED CLOSED TRACK (member m2, swarm smw7s0noz).

  `ClosedChain.N4W.n4_depth_lower` proves `7 <= p 4` from the hypothesis "every shortest solving
  plan of `M8Ring.N4.T` has depth `<= p 4`".  What was missing is the discharge of that hypothesis
  from `ShortRunBound`; it needs `OneClass M8Ring.N4.T`, and no file in the tree proved it.  Here it
  is, from the cycle `0 -> 1 -> 2 -> 3 -> 0` of `N4`'s read->write digraph and `M1Ring.oneClass`
  (the general "the class is one `D`-SCC" lemma), so that

      p_four_ge_seven :  ShortRunBound p  ->  7 <= p 4

  is unconditional.  With `RingClass.shortRunBound_ge` (`p n >= (n-1)/2`) and
  `SCCRed.runBound_at_six` (`7 <= p 6`), this is the strongest machine-checked constraint on the run
  parameter the tree supports at `n = 4`; the `p 4 >= 9` quoted in the brief is not in the tree
  (see AUDIT.md).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ClosedChain
import Strips11.RingClass

namespace Strips11
namespace M2RunBound4

open Strips11.SCCRed
open Strips11.Witness

/-- **The closed track at `n = 4` follows the cycle**: for every variable `u` there is an action
reading `u` and writing its successor `nxt 3 u` (`0->1->2->3->0`), i.e. the read->write digraph
contains the whole `4`-cycle. -/
theorem dep_n4 : ∀ u : Fin 4, ACap.Dep M8Ring.N4.T u (M1Ring.nxt 3 u) := by
  intro u
  fin_cases u
  · exact ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨1, false⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨2, true⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨3, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

/-- **`M8Ring.N4.T` is one `D`-strongly-connected class** (every variable is mutually reachable
along the cycle), so every justification chain of it is a single intra-class run. -/
theorem oneClass_n4 : OneClass M8Ring.N4.T := M1Ring.oneClass (L := 3) dep_n4

/-- **`p 4 >= 7` for every run bound.**  `N4`'s shortest plan has a chain of level `7 > n = 4`, so
the run bound at `n = 4` must be at least `7`.  This is the unconditional form of
`ClosedChain.N4W.n4_depth_lower`. -/
theorem p_four_ge_seven {p : ℕ → ℕ} (h : ShortRunBound p) : 7 ≤ p 4 := by
  refine ClosedChain.N4W.n4_depth_lower (fun π hsol hlen => ?_)
  exact depth_le_of_oneClass_runBound oneClass_n4 hsol.1 (h 4 M8Ring.N4.T π hsol hlen)

/-- The single-class transfer in the other direction, for reference: `N4`'s optimum `12` gives
`3 <= p 4` (weaker than `7`). -/
theorem p_four_ge_three {p : ℕ → ℕ} (h : ShortRunBound p) : 3 ≤ p 4 := by
  have h1 : Witness.minLen M8Ring.N4.T ≤ 4 * p 4 :=
    minLen_le_of_oneClass h oneClass_n4 ⟨M8Ring.N4.plan, M8Ring.N4.plan_solves⟩
  rw [M8Ring.N4.T_minLen] at h1
  omega

end M2RunBound4
end Strips11

/-! ### Audit -/

#print axioms Strips11.M2RunBound4.dep_n4
#print axioms Strips11.M2RunBound4.oneClass_n4
#print axioms Strips11.M2RunBound4.p_four_ge_seven
#print axioms Strips11.M2RunBound4.p_four_ge_three

/-! ### §2  The same for the closed tracks at `n = 5, 6, 7, 8`

Each `M8Ring.Nk` is a closed track (`ClosedTrack`), so it has exactly two actions per cycle edge;
the witnesses below are the first action of each edge, in the order `0 -> 1 -> … -> k-1 -> 0`. -/

namespace Strips11
namespace M2RunBound4

open Strips11.SCCRed
open Strips11.Witness

/-- `N5`'s read->write digraph contains the whole `5`-cycle. -/
theorem dep_n5 : ∀ u : Fin 5, ACap.Dep M8Ring.N5.T u (M1Ring.nxt 4 u) := by
  intro u
  fin_cases u
  · exact ⟨⟨⟨0, false⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨1, true⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨2, false⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨3, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨4, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem oneClass_n5 : OneClass M8Ring.N5.T := M1Ring.oneClass (L := 4) dep_n5

/-- `N6`'s read->write digraph contains the whole `6`-cycle. -/
theorem dep_n6 : ∀ u : Fin 6, ACap.Dep M8Ring.N6.T u (M1Ring.nxt 5 u) := by
  intro u
  fin_cases u
  · exact ⟨⟨⟨0, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨1, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨2, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨3, true⟩, ⟨4, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨4, true⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨5, true⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩

theorem oneClass_n6 : OneClass M8Ring.N6.T := M1Ring.oneClass (L := 5) dep_n6

/-- `N7`'s read->write digraph contains the whole `7`-cycle. -/
theorem dep_n7 : ∀ u : Fin 7, ACap.Dep M8Ring.N7.T u (M1Ring.nxt 6 u) := by
  intro u
  fin_cases u
  · exact ⟨⟨⟨0, true⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨2, true⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨3, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨4, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨5, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨6, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem oneClass_n7 : OneClass M8Ring.N7.T := M1Ring.oneClass (L := 6) dep_n7

/-- `N8`'s read->write digraph contains the whole `8`-cycle. -/
theorem dep_n8 : ∀ u : Fin 8, ACap.Dep M8Ring.N8.T u (M1Ring.nxt 7 u) := by
  intro u
  fin_cases u
  · exact ⟨⟨⟨0, true⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨1, true⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨3, false⟩, ⟨4, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨4, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨5, false⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨6, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨7, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem oneClass_n8 : OneClass M8Ring.N8.T := M1Ring.oneClass (L := 7) dep_n8

/-! #### The resulting constraints on the run parameter: `p 5 >= 4`, `p 7 >= 5`, `p 8 >= 6`

These come from `minLen <= n * p n` on one-class tasks (`SCCRed.minLen_le_of_oneClass`) and the
certified exact optima `19, 34, 44`.  At `n = 6` the closed track gives only `5`, and `Path6`'s
`7` dominates, so it is omitted. -/

theorem p_five_ge_four {p : ℕ → ℕ} (h : ShortRunBound p) : 4 ≤ p 5 := by
  have h1 : Witness.minLen M8Ring.N5.T ≤ 5 * p 5 :=
    minLen_le_of_oneClass h oneClass_n5 M8Ring.N5.T_solvable
  rw [M8Ring.N5.T_minLen] at h1
  omega

theorem p_seven_ge_five {p : ℕ → ℕ} (h : ShortRunBound p) : 5 ≤ p 7 := by
  have h1 : Witness.minLen M8Ring.N7.T ≤ 7 * p 7 :=
    minLen_le_of_oneClass h oneClass_n7 M8Ring.N7.T_solvable
  rw [M8Ring.N7.T_minLen] at h1
  omega

theorem p_eight_ge_six {p : ℕ → ℕ} (h : ShortRunBound p) : 6 ≤ p 8 := by
  have h1 : Witness.minLen M8Ring.N8.T ≤ 8 * p 8 :=
    minLen_le_of_oneClass h oneClass_n8 M8Ring.N8.T_solvable
  rw [M8Ring.N8.T_minLen] at h1
  omega

end M2RunBound4

/-! ### Audit -/

#print axioms Strips11.M2RunBound4.oneClass_n5
#print axioms Strips11.M2RunBound4.oneClass_n6
#print axioms Strips11.M2RunBound4.oneClass_n7
#print axioms Strips11.M2RunBound4.oneClass_n8
#print axioms Strips11.M2RunBound4.p_five_ge_four
#print axioms Strips11.M2RunBound4.p_seven_ge_five
#print axioms Strips11.M2RunBound4.p_eight_ge_six
