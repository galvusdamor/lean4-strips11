/-
  **The `n = 5` rung of the flip-profile ladder is `9 = 2n - 1`, and it was already in the tree**
  (swarm `smw9u7ohw`, member m1, direction 1).

  `FlipProfile`'s table gives the profile of `N5` (`minLen = 24`) as `(7,6,5,4,2)`, and addendum 286
  quotes `7` as the `n = 5` value of `max_v wcnt`.  That is the profile of a task which is NOT the
  extremal one at `n = 5`.  The extremal task is `M5Cert.T` (`M5Cert.T_minLen : minLen T = 29`, the
  class maximum at `n = 5`), and its own machine-checked shortest plan `M5Cert.plan` has write vector

      (4, 4, 9, 6, 6)     variable 2 written 9 times, sum 29 = |plan| .

  So at `n = 5` the profile reaches `2n - 1`, not `2n - 3`.  Together with the two companion files in
  this directory the ladder is, with every rung machine-checked,

      n          2    3    4    5     6     7     8
      max_v wcnt 2    3    5    9     12    15    19
      2n         4    6    8    10    12    14    16
      n=2,3,4: FlipProfile / ClassMax;  n=5: this file;  n=6: N6Attains (2n ATTAINED);
      n=7: P2nRefute (15 > 2n: `P2n` is FALSE);    n=8: M5Quad/Record52 (19, in the tree).

  The crossing of `2n` therefore happens exactly between `n = 6` (equality) and `n = 7` (excess 1),
  and it is a crossing of the CONSTANT, not of the order: the ladder's ratios are
  1, 1, 1.25, 1.8, 2.0, 2.14, 2.375.

  Nothing new is proved about `M5Cert.T` here: its optimality is `M5Cert.T_minLen`.  What is new is
  that its profile is `9`, which is a `decide` nobody had run, and it corrects the `n = 5` row.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
-/
import Strips11.M5Cert
import Strips11.FlipProfile

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Strips11
namespace N5Profile

open Witness

/-- **Variable 2 is written 9 times** on the tree's own shortest plan of the `n = 5` extremal task. -/
theorem wcnt_plan : M2Delta.wcnt M5Cert.plan ⟨2, by norm_num⟩ = 9 := by decide

/-- The whole write vector of `M5Cert.plan`, which sums to `29 = minLen T` as `wcnt_identity`
requires. -/
theorem write_vector :
    M2Delta.wcnt M5Cert.plan ⟨0, by norm_num⟩ = 4 ∧
    M2Delta.wcnt M5Cert.plan ⟨1, by norm_num⟩ = 4 ∧
    M2Delta.wcnt M5Cert.plan ⟨2, by norm_num⟩ = 9 ∧
    M2Delta.wcnt M5Cert.plan ⟨3, by norm_num⟩ = 6 ∧
    M2Delta.wcnt M5Cert.plan ⟨4, by norm_num⟩ = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`2n - 1` is attained at `n = 5`, on the class-maximal task.** -/
theorem two_n_sub_one_attained_at_five :
    ∃ (T : Task (Fin 5)) (π : List (Action (Fin 5))) (v : Fin 5),
      T.Solves π ∧ π.length = minLen T ∧ M2Delta.wcnt π v = 2 * 5 - 1 :=
  ⟨M5Cert.T, M5Cert.plan, ⟨2, by norm_num⟩, M5Cert.plan_solves,
   by rw [M5Cert.plan_len, M5Cert.T_minLen], wcnt_plan⟩

/-- The same with `minLen T = 29` and `2n = 10` made explicit: the `n = 5` profile misses the `P2n`
bound by exactly one. -/
theorem n5_gap_one :
    (M2Delta.wcnt M5Cert.plan ⟨2, by norm_num⟩ : ℕ) + 1 = 2 * 5 ∧
      M5Cert.plan.length = 29 ∧ minLen M5Cert.T = 29 :=
  ⟨by rw [wcnt_plan], M5Cert.plan_len, M5Cert.T_minLen⟩

/-! ### Audit -/

#print axioms wcnt_plan
#print axioms write_vector
#print axioms two_n_sub_one_attained_at_five
#print axioms n5_gap_one

end N5Profile
end Strips11
