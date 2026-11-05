/-
The extremal instance of `Path6.lean` is **outside the widest rank-based class** of the
development.

Its relocation digraph has the 2-cycle `x0 = 0 → x3 = 0 → x0 = 0` (`T_hasRelCycle`), so no rank
decreases along every relocation (`T_not_rankable`).  That is exactly the hypothesis of the
copy-rank class theorem (`FlipRank.exists_plan_length_le_of_copyRank`, `n*B + B*n`) and, since the
ranked class is contained in it (`copyRank_of_isRank`), of the ranked class
(`exists_plan_length_le_two_n_sq`).  So neither class theorem applies to the task that decides
`HoleBound 1` at `n = 6`; the remaining unconditional classes of the tree are size bounds that
this instance also beats: `L = 39 > n = 6 > |G| = 5`, so the supply class (`L ≤ |G|`) and the
same-value-effect class (`L ≤ n`) are far below it.

So the refutation is not an artefact of a gap in the class hierarchy: the extremal instance sits
outside the strongest unconditional class the development has.
-/
import Strips11.Path6
import Strips11.RelocCycle

namespace Strips11
namespace Path6

open Witness

theorem T_relEdge03 : RelocCycle.RelEdge T ⟨0, false⟩ ⟨3, false⟩ :=
  ⟨⟨⟨0, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl, by decide⟩

theorem T_relEdge30 : RelocCycle.RelEdge T ⟨3, false⟩ ⟨0, false⟩ :=
  ⟨⟨⟨3, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl, by decide⟩

/-- The relocation digraph of the refuting instance has a 2-cycle. -/
theorem T_hasRelCycle : RelocCycle.HasRelCycle T :=
  ⟨⟨0, false⟩, ⟨3, false⟩, T_relEdge03,
    Relation.ReflTransGen.head T_relEdge30 Relation.ReflTransGen.refl⟩

/-- Hence no rank decreases along every relocation: the instance is outside the copy-rank class
(and, since ranked is contained in copy-rank, outside the ranked class too). -/
theorem T_not_rankable :
    ¬ ∃ rk : Lit (Fin 6) → ℕ, ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre := by
  rintro ⟨rk, hrk⟩
  exact RelocCycle.hasRelCycle_of_rank hrk T_hasRelCycle

end Path6
end Strips11

#print axioms Strips11.Path6.T_hasRelCycle
#print axioms Strips11.Path6.T_not_rankable
