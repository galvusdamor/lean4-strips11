/-
  **THE OPEN RANGE OF P4n IS `n >= 6`** (swarm smwca1w0a, member m4).

  `P4n-∀-NoSelf` (`Strips11.P4nRoute.polyPlans_of_noSelf_forall`'s input) asks for
  `wcnt π v ≤ 4n` on every shortest plan of every `NoSelf` task with `n ≥ 2`.

  This file settles it for `n ≤ 5`, **without any `NoSelf` hypothesis** (the bound holds for
  every task), and shows that no counterexample — to the conjecture in either form — can
  live below `n = 6`.  Both go through the tree's zero-hypothesis pointwise bound
  `FlipProfile.wcnt_le_two_pow_sub_one : wcnt π v ≤ 2^(n-1)` (equivalently
  `FlipProfile.two_mul_wcnt_le_two_pow : 2 * wcnt π v ≤ 2^n`), which is all that `n ≤ 5` needs:

      n         1   2   3   4   5    6
      2^(n-1)   1   2   4   8  16   32
      4n        4   8  12  16  20   24     <- `n = 6` is the first failure, by 8.

  So the sharpness question (`4n - 13` vs `4n`, the engine family) starts at `n = 6`, and
  every exhaustive/long-regime search may begin there.  Note this does NOT say anything
  about `n ≥ 6`: it is a range statement, not evidence.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `decide` over tasks.
-/
import Strips11.FlipProfile
import Strips11.M2Delta

namespace Strips11
namespace M4Rung

open Strips11

variable {n : ℕ}

/-- Arithmetic: `2^(n-1) ≤ 4n` on `1 ≤ n ≤ 5` (and fails at `n = 6`). -/
theorem two_pow_pred_le_four_mul (hn1 : 1 ≤ n) (hn5 : n ≤ 5) : 2 ^ (n - 1) ≤ 4 * n := by
  interval_cases n <;> norm_num

/-- Arithmetic: `8n < 2^n` is impossible for `1 ≤ n ≤ 5`. -/
theorem not_eight_mul_lt_two_pow (hn1 : 1 ≤ n) (hn5 : n ≤ 5) : ¬ (8 * n < 2 ^ n) := by
  intro h
  interval_cases n <;> norm_num at h

/-- **`P4n` holds unconditionally for `n ≤ 5`** — for EVERY task, `NoSelf` or not, on every
shortest plan, every variable.  (The `4` is not used: any bound `≥ 2^(n-1)` works here.) -/
theorem wcnt_le_four_mul_of_le_five (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    {T : Task (Fin n)} {π : List (Action (Fin n))} (hsol : T.Solves π)
    (hlen : π.length = Witness.minLen T) (v : Fin n) :
    M2Delta.wcnt π v ≤ 4 * n :=
  le_trans (FlipProfile.wcnt_le_two_pow_sub_one v hn1 hsol hlen)
    (two_pow_pred_le_four_mul hn1 hn5)

/-- **A counterexample to `max_v wcnt ≤ 4n` needs `n ≥ 6`.**  Contrapositive form of the
same arithmetic, and it needs only the two-point bound, not `NoSelf`. -/
theorem six_le_of_four_mul_lt_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) {v : Fin n}
    (h : 4 * n < M2Delta.wcnt π v) : 6 ≤ n := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v.isLt
  by_contra hcon
  have hn5 : n ≤ 5 := by omega
  have h2 := FlipProfile.two_mul_wcnt_le_two_pow (T := T) (π := π) v hsol hlen
  exact not_eight_mul_lt_two_pow (by omega) hn5 (by omega)

/-- The same statement in the shape the range reduction uses (`M3Rep.profile_four_n_of_minLen`
covers `minLen + 1 ≤ 8n`): a counterexample forces `8n + 1 ≤ minLen`. -/
theorem eight_mul_succ_le_minLen_of_four_mul_lt_wcnt {T : Task (Fin n)}
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    {v : Fin n} (h : 4 * n < M2Delta.wcnt π v) : 8 * n + 1 ≤ Witness.minLen T := by
  have h2 := FlipProfile.two_mul_wcnt_le v (FlipProfile.prefInj_of_shortest hsol hlen)
  rw [hlen] at h2
  omega

#print axioms Strips11.M4Rung.two_pow_pred_le_four_mul
#print axioms Strips11.M4Rung.not_eight_mul_lt_two_pow
#print axioms Strips11.M4Rung.wcnt_le_four_mul_of_le_five
#print axioms Strips11.M4Rung.six_le_of_four_mul_lt_wcnt
#print axioms Strips11.M4Rung.eight_mul_succ_le_minLen_of_four_mul_lt_wcnt

end M4Rung
end Strips11
