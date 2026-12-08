/-
  **THE SCOPE OF THE `GateFree` MECHANISM**  (namespace `Strips11.GateScope`)

  `GateFree.minLen_le_sq_add_cycle_writes_noGate` gives, from `SrcMap T g`, `NoSelf T`, a solving shortest
  plan `π`, and `B` bounding `wcnt π` at the **`g`-cycle points**:

      minLen T  <=  n² + n·B.

  So the mechanism's content is exactly the **transient** part: positions off the `g`-cycle are written at most
  `(distance to the cycle)` times, and their writes sum to at most `n²`; the cycle points cost `n·B`.

  This file proves the consequence that decides where the mechanism can say anything:

      minLen_le_mul_of_all_cycle :  (∀ v, wcnt π v <= B) -> π.length = minLen T -> minLen T <= n·B

  i.e. **if every position is a `g`-cycle point, then the write-count identity alone gives `n·B`, and the `n²`
  term of the main theorem is pure slack.** So a task whose `g` is a single cycle on all of `Fin n` — `gateT`
  with `g = predV`, `ringT` with `g = predV` — gains **nothing** from the mechanism beyond `n·B`, and instantiating
  it there is dominated by the trivial count.

  Consequence, recorded in HANDOFF addendum 244: the `B`-for-`gateT` question of addendum 241 is answered in the
  negative — no amount of work on `B` makes the mechanism informative at `gateT`, because `gateT`'s dependency
  source map is the single cycle `0 -> n-1 -> ... -> 1 -> 0`, which has no transient positions at all.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.GateFree
import Strips11.Elim

set_option maxHeartbeats 1000000

namespace Strips11
namespace GateScope

open Strips11.Witness
open Strips11.M2Delta

variable {n : ℕ}

/-- **The trivial count.**  If every position is written at most `B` times then a plan of length `minLen` is no
longer than `n·B` — with no hypothesis on the task at all. -/
theorem minLen_le_mul_of_wcnt_le {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hlen : π.length = minLen T) {B : ℕ} (hB : ∀ v : Fin n, wcnt π v ≤ B) :
    minLen T ≤ n * B := by
  have hsum : (∑ v : Fin n, wcnt π v) = π.length := M2Delta.sum_wcnt π
  have hle : (∑ v : Fin n, wcnt π v) ≤ ∑ _v : Fin n, B :=
    Finset.sum_le_sum (fun v _ => hB v)
  have hconst : (∑ _v : Fin n, B) = n * B := by
    simp [Finset.sum_const, Finset.card_univ, Finset.card_fin, smul_eq_mul]
  omega

/-- **All positions on the cycle ⟹ the mechanism says only `n·B`.**  If every `v` is a `g`-cycle point then
`GateFree`'s hypothesis is `∀ v, wcnt π v <= B`, and the conclusion `n² + n·B` is implied by `n·B` alone. -/
theorem all_cycle_mechanism_is_trivial {T : Task (Fin n)} {g : Fin n → Fin n} {π : List (Action (Fin n))}
    (hall : ∀ v : Fin n, IsCyclePoint g v) (hlen : π.length = minLen T) {B : ℕ}
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * B :=
  minLen_le_mul_of_wcnt_le hlen (fun v => hB v (hall v))

/-- The subsumption, stated in `GateFree`'s own shape: when every position is a cycle point, `GateFree`'s
conclusion holds **without any of its task hypotheses**. -/
theorem gateFree_conclusion_of_all_cycle {T : Task (Fin n)} {g : Fin n → Fin n} {π : List (Action (Fin n))}
    (hall : ∀ v : Fin n, IsCyclePoint g v) (hlen : π.length = minLen T) {B : ℕ}
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * n + n * B := by
  have h := all_cycle_mechanism_is_trivial hall hlen hB
  have : n * B ≤ n * n + n * B := Nat.le_add_left _ _
  omega

end GateScope
end Strips11

#print axioms Strips11.GateScope.minLen_le_mul_of_wcnt_le
#print axioms Strips11.GateScope.all_cycle_mechanism_is_trivial
#print axioms Strips11.GateScope.gateFree_conclusion_of_all_cycle
