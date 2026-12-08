/-
  **M1HUNT: the range reduction is SHARP, and a machine-checked boundary instance.**

  (swarm smwd9ibe0, member m1, direction 2: refutation search.)

  `M3Rep.profile_four_n_of_minLen` proves `wcnt π v ≤ 4n` from `minLen T + 1 ≤ 8n`.
  Therefore a counterexample to P4n-∀-NoSelf needs `8n ≤ minLen T`, and any proof
  route that bounds the TOTAL plan length by `8n - 1` (a "total-length route", the
  shape m6's direction d8 proposed) can never reach the target.  This file

  * `counterexample_needs_long_plan` — the contrapositive, machine-checked: a
    `NoSelf`-free statement, it holds for EVERY task: a shortest plan with more
    than `4n` writes of one variable forces `8n ≤ minLen`.

  * `boundary_minLen` / `boundary_wcnt` — the boundary is ATTAINED, machine-checked:
    the certified `n = 10` engine of `Strips11.EngCert10` is a `NoSelf` task with
    `minLen = 80 = 8*10` exactly, and its (machine-checked, in-tree) shortest plan
    writes variable 4 exactly `27 = 4*10 - 13` times.  Since `27 ≤ 40`, this is a
    consistent instance of the target sitting exactly at the edge of the range
    reduction: for this task `minLen + 1 ≤ 8n` is FALSE, so the target at `n = 10`
    is not reachable by the pair bound.

  Independent computation (my own exact engine, `.ultramath/smwd9ibe0/m1/eng.py`)
  reproduces this task's full profile — `(6,13,13,6,27,5,4,3,2,1)` with min = max
  over all shortest plans — and that is computation, not a theorem; only the single
  plan's count is machine-checked below.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.EngCert10
import Strips11.M3Rep

namespace Strips11
namespace M1Hunt

open Strips11.Witness

/-- **A counterexample needs a long plan.**  No `NoSelf` hypothesis is needed: if a
shortest plan writes one variable more than `4n` times, then `8n ≤ minLen`.  This is
the contrapositive of `M3Rep.profile_four_n_of_minLen`, i.e. exactly the statement
that the range reduction of the target is not vacuous in the regime `8n ≤ minLen`. -/
theorem counterexample_needs_long_plan {n : ℕ} (T : Task (Fin n)) (π : List (Action (Fin n)))
    (v : Fin n) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hbad : 4 * n < M2Delta.wcnt π v) : 8 * n ≤ minLen T := by
  by_contra h
  have h' : minLen T + 1 ≤ 8 * n := by omega
  have := M3Rep.profile_four_n_of_minLen (n := n) T hsol hlen h' v
  omega

/-- The certified `n = 10` engine is self-free. -/
theorem boundary_noSelf : M2Delta.NoSelf EngCert10.T := by
  have h : ∀ a ∈ EngCert10.actL, a.pre.var ≠ a.eff.var := by decide
  intro a ha
  exact h a (by simpa [EngCert10.T] using ha)

/-- `minLen` of the certified `n = 10` engine is exactly `80 = 8 * 10`: the range
reduction's hypothesis `minLen + 1 ≤ 8n` FAILS at the certified boundary. -/
theorem boundary_minLen : minLen EngCert10.T = 8 * 10 := by
  rw [EngCert10.T_minLen]

/-- Consequently the pair-bound route to the target is inapplicable there. -/
theorem boundary_hypothesis_false : ¬ (minLen EngCert10.T + 1 ≤ 8 * 10) := by
  rw [boundary_minLen]; omega

/-- In-tree shortest plan of the certified engine: it has length `minLen`. -/
theorem boundary_plan_shortest : EngCert10.plan.length = minLen EngCert10.T := by
  rw [EngCert10.plan_len, EngCert10.T_minLen]

/-- **The boundary value**: that shortest plan writes variable `4` exactly
`27 = 4 * 10 - 13` times — the engine's extremal law `4n - 13`, at `minLen = 8n`. -/
theorem boundary_wcnt : M2Delta.wcnt EngCert10.plan (4 : Fin 10) = 4 * 10 - 13 := by
  decide

/-- The same number, against the target's constant: still below `4n`. -/
theorem boundary_wcnt_le : M2Delta.wcnt EngCert10.plan (4 : Fin 10) ≤ 4 * 10 := by
  rw [boundary_wcnt]; norm_num

#print axioms Strips11.M1Hunt.counterexample_needs_long_plan
#print axioms Strips11.M1Hunt.boundary_noSelf
#print axioms Strips11.M1Hunt.boundary_minLen
#print axioms Strips11.M1Hunt.boundary_hypothesis_false
#print axioms Strips11.M1Hunt.boundary_plan_shortest
#print axioms Strips11.M1Hunt.boundary_wcnt
#print axioms Strips11.M1Hunt.boundary_wcnt_le

end M1Hunt
end Strips11
