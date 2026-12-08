/-
  **ADVERSARIAL AUDIT OF ROUND TWENTY-TWO — five machine-checked findings**
  (swarm smw9w3cld, member m6, direction 8.)

  The record of round twenty-two rests on two things: `Decide`-checked tables in
  `P2nRefute` / `N5Profile` / `N6Attains` / `M3Eng7`, and two hand-written profile laws
  said to be "exact for n = 6..22".  This file records what survived an independent
  recomputation and supplies the machine-checked part of the corrections.

  WHAT IS *NOT* HERE.  The recount itself (BFS + DP over the shortest-plan DAG, from the
  definition in `Basic.lean`, re-deriving every table entry) is computation and lives in
  `.ultramath/smw9w3cld/m6/` — it is not a Lean theorem and is not claimed to be one.

  THE FIVE FINDINGS, in the order this file proves them.

  (1) `hot_of_top`: a plan of length `2^n - 1` writes SOME variable at least
      `(2^n - 1) / n` times (`FlipProfile.exists_wcnt_ge`, already in the tree).
      At `n = 6` that is `11`, at `n = 7` it is `19`, at `n = 8` it is `32`.

  (2) `no_seven_flip_hamiltonian` / `no_eighteen_flip_hamiltonian`: consequently
      "every variable is written at most `7` times (resp. `18`) in a geodesic Hamiltonian
      enumeration" is NOT an available hypothesis — it is FALSE at every `n` for which such
      an enumeration exists at all, from `n = 6` (resp. `n = 7`) on.  Addendum 296(3)
      reports `7` as the computed maximum of the flip count "anywhere in that tree" and
      296(4) proposes to prove `≤ 18`; the computation measured PARTIAL paths in a search
      that finds no complete one, and at `n ≥ 6` no complete one can have maximum `≤ 7`.
      This does not make 296(4) unsound — proving `≤ 18` is still sufficient — it makes it
      a RESTATEMENT of the target rather than a reduction, which (3) makes precise.

  (3) `flip_bound_iff`: for `n * K < 2^n - 1`, the statement

          every plan of length `2^n - 1` writes every variable at most `K` times

      is LOGICALLY EQUIVALENT to

          there is no plan of length `2^n - 1`.

      So no choice of `K(n)` with `K(n) * n < 2^n - 1` can be a route to the `2^n - 1`
      question: it is the question.  This is why addendum 296(4)'s "prove `K <= 18`"
      cannot be easier than what it replaces, and why the `log₂ n + c` suggestion of
      direction 3 is the same statement again.

  (4) `uniform_bound_necessary`: any uniform flip bound `K` that is actually TRUE at a size
      where `minLen = 2^n - 1` is attained must satisfy `2^n - 1 <= n * K`.  Since the tree
      proves `2^n - 1` is ATTAINED at `n = 2, 3, 4` (`HamCriterion.exists_geodesicEnum_*`
      plus `exists_minLen_top_iff`), no uniform `K(n)` below `(2^n - 1)/n` is true at those
      sizes: the flip bound is an exponential object exactly where the top is reached.

  (5) `p4n_excludes_top`: **the round's main target settles the round's second question
      from `n = 9` up.**  If every shortest plan writes every variable at most `4n` times,
      then `minLen T <= 4n²`, and `4n² < 2^n - 1` for `n >= 9`, so `minLen T = 2^n - 1` is
      impossible for every `n >= 9`.  With addendum 281/282 (`2^n - 1` attained at
      `n <= 4`, not attained at `n = 5, 6, 7`) this leaves `n = 8` as the only size at which
      `P4n` would not already decide the `2^n - 1` question.  This is a new implication
      between the two open questions; the record has no statement linking them.

  (6) `one_goal_no_gain`: CORRECTION to addendum 291(1) and to `M2TwoGoal`'s docstring.
      "`minLen_le_goal_card` beats `(2n+1)^|G|` **everywhere**" is false at `|G| = 1`, where
      the two counts are EQUAL (`1 + 2n = (2n+1)^1`); the improvement is strict only for
      `|G| >= 2` with `n >= 1`.  `two_goal_beats_record` is unaffected.

  (7) `forall_form_imp_exists_form` / `p2n_exists_form_false`: CORRECTION of quantifier form.
      `FlipProfile.profile_imp_length` and `polyPlans_iff_profile` consume the form
      "for every solvable `T` there EXISTS a shortest plan with `max_v wcnt <= p n`";
      `P2nRefute.p2n_false` negates the form "EVERY shortest plan has ...".  The negated one is
      the stronger.  The `∃`-form is also false at `n = 7` (`p2n_exists_form_false`, from
      `P2nRefute.every_shortest_plan_gt`), so the campaign's conclusion stands — but the two
      forms must not be quoted interchangeably.

  (8) `p4n_excludes_top`: the round's two questions are LINKED.  `P4n` (`max_v wcnt <= 4n`)
      gives `minLen T <= 4n²`, and `4n² < 2^n - 1` for `n >= 9`, so `P4n` refutes the
      attainment of `2^n - 1` for EVERY `n >= 9`.  With addendum 281 (`2^n - 1` attained at
      `n <= 4`) and 282 (not at `n = 5, 6, 7`) the only size `P4n` would leave open is `n = 8`,
      and it misses there by exactly one: `4 * 8² = 256 > 255 = 2^8 - 1`.  New: the record has
      no statement relating the two open questions.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
  Audit lines are in-file.  Everything is inside `namespace Strips11`.
-/
import Strips11.FlipProfile
import Strips11.HamCriterion
import Strips11.M2Delta
import Strips11.P2nRefute

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Strips11
namespace M6Audit

open Strips11.Witness

/-! ### §1  The pigeonhole at the top length -/

/-- **A plan of length `2^n - 1` writes some variable at least `(2^n - 1)/n` times.**
This is `FlipProfile.exists_wcnt_ge` read at the top length; record it because addendum
296's `K = 7` / `K = 18` framing contradicts it at `n >= 6`. -/
theorem hot_of_top {n : ℕ} (hn : 0 < n) {π : List (Action (Fin n))}
    (hlen : π.length = 2 ^ n - 1) :
    ∃ v : Fin n, 2 ^ n - 1 ≤ n * M2Delta.wcnt π v := by
  obtain ⟨v, hv⟩ := FlipProfile.exists_wcnt_ge π hn
  exact ⟨v, by rw [← hlen]; exact hv⟩

/-- **A uniform flip bound kills the top length.**  If every variable of `π` is written at
most `k` times and `n * k < 2^n - 1`, then `π` cannot have length `2^n - 1`. -/
theorem no_uniform_of_top {n : ℕ} {π : List (Action (Fin n))} {k : ℕ}
    (hk : n * k < 2 ^ n - 1) (hlen : π.length = 2 ^ n - 1) :
    ¬ ∀ v : Fin n, M2Delta.wcnt π v ≤ k := by
  intro h
  have h1 : π.length ≤ n * k := FlipProfile.length_le_mul_of_wcnt_le h
  rw [hlen] at h1
  omega

/-! ### §2  The three killing constants, as arithmetic -/

/-- `18 * n + 1 < 2^n` for `n >= 7`: the "`K = 18`" constant of addendum 296(4). -/
theorem eighteen_add_one : ∀ n : ℕ, 7 ≤ n → 18 * n + 1 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : (18 : ℕ) ≤ 2 ^ k := by
      have : (2 : ℕ) ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this ⊢
      omega
    have hp : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [hp]
    omega

/-- `7 * n + 1 < 2^n` for `n >= 6`: the computed "true value `K = 7`" of addendum 296(3). -/
theorem seven_add_one : ∀ n : ℕ, 6 ≤ n → 7 * n + 1 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : (7 : ℕ) ≤ 2 ^ k := by
      have : (2 : ℕ) ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this ⊢
      omega
    have hp : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [hp]
    omega

/-- `4 * n * n + 1 < 2^n` for `n >= 9`: the `P4n` constant `4n`. -/
theorem four_sq_add_one : ∀ n : ℕ, 9 ≤ n → 4 * n * n + 1 < 2 ^ n := by
  have key : ∀ m : ℕ, 9 ≤ m → 4 * m * m + 1 < 2 ^ m ∧ 8 * m + 4 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => refine ⟨by norm_num, by norm_num⟩
    | succ k hk ih =>
      obtain ⟨i1, i2⟩ := ih
      have h8 : 8 ≤ 2 ^ k := by
        have h9 : (2 : ℕ) ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h9 ⊢
        omega
      have hp : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      refine ⟨?_, ?_⟩
      · rw [hp]; nlinarith
      · rw [hp]; omega
  intro n hn
  exact (key n hn).1

/-! ### §3  The two `K` statements and why they are the target, not a reduction -/

/-- `7` flips per variable cannot hold in a length-`2^n - 1` plan for `n >= 6`. -/
theorem no_seven_flip_hamiltonian {n : ℕ} (hn : 6 ≤ n) {π : List (Action (Fin n))}
    (hlen : π.length = 2 ^ n - 1) :
    ¬ ∀ v : Fin n, M2Delta.wcnt π v ≤ 7 := by
  refine no_uniform_of_top ?_ hlen
  have := seven_add_one n hn
  omega

/-- `18` flips per variable cannot hold in a length-`2^n - 1` plan for `n >= 7`. -/
theorem no_eighteen_flip_hamiltonian {n : ℕ} (hn : 7 ≤ n) {π : List (Action (Fin n))}
    (hlen : π.length = 2 ^ n - 1) :
    ¬ ∀ v : Fin n, M2Delta.wcnt π v ≤ 18 := by
  refine no_uniform_of_top ?_ hlen
  have := eighteen_add_one n hn
  omega

/-- **THE `K(n)` ROUTE IS THE TARGET.**  For any `K` with `n * K < 2^n - 1`, "every plan of
length `2^n - 1` writes every variable at most `K` times" is EQUIVALENT to "no plan of length
`2^n - 1` exists".  So addendum 296(4)'s "prove `K <= 18`" and direction 3's "`K(n) <= log₂ n
+ c`" are not reductions of the `2^n - 1` question; they are that question, written
contrapositively. -/
theorem flip_bound_iff {n K : ℕ} (hK : n * K < 2 ^ n - 1) :
    (∀ (π : List (Action (Fin n))), π.length = 2 ^ n - 1 → ∀ v : Fin n, M2Delta.wcnt π v ≤ K)
      ↔ (∀ (π : List (Action (Fin n))), π.length = 2 ^ n - 1 → False) := by
  constructor
  · intro h π hlen
    exact no_uniform_of_top hK hlen (h π hlen)
  · intro h π hlen
    exact absurd hlen (h π)

/-! ### §4  Direction 3, formalised — and the constant it forces -/

/-- **THE REDUCTION OF DIRECTION 3 / ADDENDUM 296(4), as a theorem.**  A uniform flip bound
`K` on shortest plans, with `n * K < 2^n - 1`, excludes `minLen = 2^n - 1` at size `n`. -/
theorem no_top_of_flip_bound {n K : ℕ} (hK : n * K < 2 ^ n - 1)
    (h : ∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ K) :
    ∀ T : Task (Fin n), T.Solvable → minLen T < 2 ^ n - 1 := by
  intro T hT
  obtain ⟨π, hsol, hlen⟩ := minLen_spec hT
  have h1 : π.length ≤ n * K := FlipProfile.length_le_mul_of_wcnt_le (h T π hsol hlen)
  omega

/-- **WHAT THE FLIP BOUND MUST COST.**  At any size where `minLen = 2^n - 1` is ATTAINED, a
uniform flip bound `K` that is actually true satisfies `2^n - 1 <= n * K`.  So the profile
bound is an EXPONENTIAL object at the sizes where the top is reached, and no `K(n)` with
`K(n) * n < 2^n - 1` can be true there. -/
theorem uniform_bound_necessary {n K : ℕ}
    (h : ∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ K)
    (hTop : ∃ T : Task (Fin n), T.Solvable ∧ minLen T = 2 ^ n - 1) :
    2 ^ n - 1 ≤ n * K := by
  obtain ⟨T, hT, hmin⟩ := hTop
  obtain ⟨π, hsol, hlen⟩ := minLen_spec hT
  have hlen' : π.length = 2 ^ n - 1 := by rw [hlen, hmin]
  have h1 : π.length ≤ n * K := FlipProfile.length_le_mul_of_wcnt_le (h T π hsol hlen)
  omega

/-- `2^n - 1` IS attained at `n = 4` (addendum 281, class maximum exactly `2^n - 1`), so the
`t = 4` instance of `uniform_bound_necessary` reads `15 <= 4 * K`. -/
theorem top_at_four : ∃ T : Task (Fin 4), T.Solvable ∧ minLen T = 2 ^ 4 - 1 :=
  (HamCrit.exists_minLen_top_iff (n := 4)).1 HamCrit.exists_geodesicEnum_four

/-- The `n = 4` consequence: a uniform flip bound true at `n = 4` is at least `4`. -/
theorem bound_at_four_ge {K : ℕ}
    (h : ∀ (T : Task (Fin 4)) (π : List (Action (Fin 4))), T.Solves π →
      π.length = minLen T → ∀ v : Fin 4, M2Delta.wcnt π v ≤ K) :
    4 ≤ K := by
  have h1 := uniform_bound_necessary (n := 4) (K := K) h top_at_four
  omega

/-! ### §5  THE LINK BETWEEN THE ROUND'S TWO QUESTIONS -/

/-- **`P4n` SETTLES THE `2^n - 1` QUESTION FROM `n = 9` UP.**  If every shortest plan writes
every variable at most `4n` times, then `minLen T <= 4n²`, and `4n² < 2^n - 1` for `n >= 9`,
so `minLen T = 2^n - 1` is impossible for every `n >= 9`.  The record has no statement
connecting its two open questions; this is one. -/
theorem p4n_excludes_top : ∀ n : ℕ, 9 ≤ n →
    (∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ 4 * n) →
    ∀ T : Task (Fin n), T.Solvable → minLen T < 2 ^ n - 1 := by
  intro n hn h
  refine no_top_of_flip_bound ?_ h
  have h1 := four_sq_add_one n hn
  have h2 : n * (4 * n) + 1 < 2 ^ n := by
    have : n * (4 * n) = 4 * n * n := by ring
    omega
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- The same conclusion in the "attained" form: `P4n` at a size `n >= 9` refutes the
attainment of `2^n - 1` at that size. -/
theorem p4n_refutes_attainment {n : ℕ} (hn : 9 ≤ n)
    (h : ∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ 4 * n)
    {T : Task (Fin n)} (hT : T.Solvable) : minLen T ≠ 2 ^ n - 1 := by
  have h2 := p4n_excludes_top n hn h T hT
  omega

/-! ### §6  CORRECTION: the goal-count improvement is NOT strict at `|G| = 1` -/

/-- **`Σ_{k ≤ 1} C(2n, k) = (2n+1)^1`.**  So `M2TwoGoal.minLen_le_goal_card` at `|G| = 1`
gives exactly the record's old `Bounds.minLen_le_pow_goal_card`, not an improvement:
addendum 291(1)'s "strictly smaller at every `c`" and `M2TwoGoal`'s "improved at EVERY goal
size" are both false at `|G| = 1` (and at `|G| = 0`, where both counts are `1`).  The
improvement is strict exactly for `|G| >= 2`, `n >= 1`. -/
theorem one_goal_no_gain (n : ℕ) :
    (∑ k ∈ Finset.range (1 + 1), (2 * n).choose k) = (2 * n + 1) ^ 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.choose_one_right, pow_one]
  omega

/-- The same at `|G| = 0`: both counts are `1`. -/
theorem zero_goal_no_gain (n : ℕ) :
    (∑ k ∈ Finset.range (0 + 1), (2 * n).choose k) = (2 * n + 1) ^ 0 := by
  simp

/-- The improvement IS strict from `|G| = 2` on, for `n >= 1`: `2n² + n + 1 < (2n+1)²`. -/
theorem two_goal_gain_strict (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (2 + 1), (2 * n).choose k) < (2 * n + 1) ^ 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
  have hd : (2 * n) * (2 * n - 1) / 2 = n * (2 * n - 1) := by
    have h2 : (2 * n) * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
    rw [h2, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [hd]
  have hs : (2 * n + 1) ^ 2 = 4 * n * n + 4 * n + 1 := by ring
  rw [hs]
  have h2 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
  nlinarith

/-! ### §7  AUDIT: the two quantifier forms of the profile target, and which one `P2n` refuted -/

/-- **The `∀`-plan form implies the `∃`-plan form.**  `FlipProfile.profile_imp_length` and
`FlipProfile.polyPlans_iff_profile` consume the `∃`-plan form (`∃ π, Solves π ∧ |π| = minLen T ∧
∀ v, wcnt π v ≤ p n`).  `P2nRefute.p2n_false` negates the `∀`-plan form.  These are different
statements, and the negated one is the stronger: so `P2nRefute`'s headline, read with the
quantifier it is written with, does NOT bear on `PolyPlans` through the profile route.  The
implication below is the only direction that holds. -/
theorem forall_form_imp_exists_form {n : ℕ} {p : Fin n → ℕ}
    (h : ∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ p v) :
    ∀ T : Task (Fin n), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ v : Fin n, M2Delta.wcnt π v ≤ p v := by
  intro T hT
  obtain ⟨π, hsol, hlen⟩ := minLen_spec hT
  exact ⟨π, hsol, hlen, h T π hsol hlen⟩

/-- **The `∃`-plan form of `P2n` is FALSE — and this is the form that matters.**  At `n = 7` the
record's engine task has NO shortest plan with every variable written at most `2n = 14` times.
This follows from `P2nRefute.every_shortest_plan_gt` (a LOWER bound of `15` on one variable in
every shortest plan), which is exactly what refutes the `∃`-form; the record states only the
`∀`-form (`p2n_false`), which is a different and stronger statement to negate. -/
theorem p2n_exists_form_false :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
          ∀ v : Fin n, M2Delta.wcnt π v ≤ 2 * n) := by
  intro h
  obtain ⟨π, hsol, hlen, hb⟩ := h 7 P2nRefute.T P2nRefute.T_solvable
  have hgt := P2nRefute.every_shortest_plan_gt π hsol hlen
  have hle := hb ⟨4, by norm_num⟩
  omega

/-- The `∃`-form is sufficient for `PolyPlans`, so the campaign's profile route is unaffected in
substance: what has to be proved is the `∃`-plan form, and what `P2nRefute` killed was the
`∀`-plan form.  Recorded so the two are never quoted interchangeably again. -/
theorem p2n_exists_form_was_the_live_one {n : ℕ} {p : Fin n → ℕ}
    (_h : ∀ (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ v : Fin n, M2Delta.wcnt π v ≤ p v)
    {T : Task (Fin n)} (hT : T.Solvable) : minLen T ≤ ∑ v : Fin n, p v := by
  obtain ⟨π, -, hlen, hb⟩ := _h T hT
  calc minLen T = π.length := hlen.symm
    _ = ∑ v : Fin n, M2Delta.wcnt π v := (M2Delta.sum_wcnt π).symm
    _ ≤ ∑ v : Fin n, p v := Finset.sum_le_sum (fun v _ => hb v)

end M6Audit

/-! ### Audit (in-file, per the standing rule) -/

#print axioms Strips11.M6Audit.hot_of_top
#print axioms Strips11.M6Audit.no_uniform_of_top
#print axioms Strips11.M6Audit.eighteen_add_one
#print axioms Strips11.M6Audit.seven_add_one
#print axioms Strips11.M6Audit.four_sq_add_one
#print axioms Strips11.M6Audit.no_seven_flip_hamiltonian
#print axioms Strips11.M6Audit.no_eighteen_flip_hamiltonian
#print axioms Strips11.M6Audit.flip_bound_iff
#print axioms Strips11.M6Audit.no_top_of_flip_bound
#print axioms Strips11.M6Audit.uniform_bound_necessary
#print axioms Strips11.M6Audit.top_at_four
#print axioms Strips11.M6Audit.bound_at_four_ge
#print axioms Strips11.M6Audit.p4n_excludes_top
#print axioms Strips11.M6Audit.p4n_refutes_attainment
#print axioms Strips11.M6Audit.one_goal_no_gain
#print axioms Strips11.M6Audit.zero_goal_no_gain
#print axioms Strips11.M6Audit.two_goal_gain_strict
#print axioms Strips11.M6Audit.forall_form_imp_exists_form
#print axioms Strips11.M6Audit.p2n_exists_form_false
#print axioms Strips11.M6Audit.p2n_exists_form_was_the_live_one

/-! ### Hypothesis counts, for the record (`#check @` cannot distinguish a conditional
from an unconditional claim, so print the counts alongside the axioms) -/

#check @Strips11.M6Audit.hot_of_top
#check @Strips11.M6Audit.no_uniform_of_top
#check @Strips11.M6Audit.no_seven_flip_hamiltonian
#check @Strips11.M6Audit.no_eighteen_flip_hamiltonian
#check @Strips11.M6Audit.flip_bound_iff
#check @Strips11.M6Audit.no_top_of_flip_bound
#check @Strips11.M6Audit.uniform_bound_necessary
#check @Strips11.M6Audit.p4n_excludes_top
#check @Strips11.M6Audit.p4n_refutes_attainment
#check @Strips11.M6Audit.one_goal_no_gain
#check @Strips11.M6Audit.two_goal_gain_strict
#check @Strips11.M6Audit.forall_form_imp_exists_form
#check @Strips11.M6Audit.p2n_exists_form_false
#check @Strips11.M6Audit.p2n_exists_form_was_the_live_one

end Strips11
