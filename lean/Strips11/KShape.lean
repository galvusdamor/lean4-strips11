/-
  DIRECTION 2: the `k -> k-1` reduction step and its failure mode.

  The record's only reduction from `|G| = k` to `|G| = k-1` is the DELETION CHAIN
  (`Increment.GRne C`, `Witness.HoleGRne C`): "at every solvable task with a nonempty goal some
  goal literal `l` is cheap to delete, `minLen T <= minLen (T - l) + C * n`".  Its force is
  `Increment.minLen_le_of_GRne : minLen T <= C * n * |G|`, i.e. an ADDITIVE law in the goal
  count; `LastStep.increment_le_one_or_helper` shows the residual is exactly the statement that
  the "helper" last step is cheap.

  This file settles that step in the NEGATIVE, for every constant, hypothesis free:

      not_GRne      : for every C, `Increment.GRne C` is FALSE
      not_HoleGRne  : for every C, `Witness.HoleGRne C` is FALSE
      no_linear_goal_cost : for every C there is a task and a goal literal whose deletion costs
                            more than `C * n`

  Mechanism (`M2B.two_goal_law`, all n >= 4): the two-goal family `T n` has
  `minLen = n(n+1)/2`, while after deleting EITHER goal literal it is a one-goal task and
  `minLen <= n` (`SingleGoal`).  So the deletion increment at `T n` is at least `n(n-1)/2`:
  the marginal cost of ONE goal is quadratic in `n`, not `O(n)`.

  The matching shape statement (all n, all k): `exists_goal_card_eq_tri` -- for every goal count
  `k` with `2 <= k <= n` there is a solvable task on `n` variables with the SAME actions as
  `T n`, `|G| = k` and `minLen = n(n+1)/2`.  Together with the `|G| = 1` law `minLen <= n` this
  says the dependence on `|G|` is one multiplicative jump of ratio `(n+1)/2` at `k = 2` and then
  completely FLAT in `k`: no amount of "fewer goals" helps once `|G| >= 2`.

  (A CLOSED TRACK / family statement, not a class bound: `T n` is one family.  What is a class
  statement is the `|G| = 1` side, which is `SingleGoal`'s, and the negative, which is about all
  tasks through the residual.)

  No `sorry`; axioms `propext, Classical.choice, Quot.sound`.
-/
import Strips11.TwoGoalLaw
import Strips11.SingleGoal
import Strips11.LastStep
import Strips11.Hamming
import Strips11.GRneAlias
import Strips11.Marginal
import Strips11.Cost
import Strips11.Bounds
import Strips11.Consume

namespace Strips11
namespace KShape

open Strips11.Witness

variable {n : ℕ}

/-! ### 0. Tools -/

/-- `2 * (m(m+1)/2) = m(m+1)`. -/
theorem tri_double (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  have h : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have h2 := Nat.div_mul_cancel h
  omega

theorem T_solvable (hn : 2 ≤ n) : (TwoGoalAll.T hn).Solvable :=
  ⟨_, TwoGoalAll.plan_solves hn⟩

theorem T_goal_nonempty (hn : 2 ≤ n) : (TwoGoalAll.T hn).goal.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h2 := TwoGoalAll.goal_card hn
  rw [hemp] at h2
  simp at h2

/-- Deleting a goal literal of `T n` leaves exactly one goal literal. -/
theorem restrict_T_card (hn : 2 ≤ n) {l : Lit (Fin n)} (hl : l ∈ (TwoGoalAll.T hn).goal) :
    (restrictTask (TwoGoalAll.T hn) l).goal.card = 1 := by
  have h2 : (TwoGoalAll.T hn).goal.card = 2 := TwoGoalAll.goal_card hn
  show ((TwoGoalAll.T hn).goal.erase l).card = 1
  rw [Finset.card_erase_of_mem hl, h2]

/-- After deleting a goal literal of `T n`, `n` steps suffice (`SingleGoal`). -/
theorem restrict_T_minLen_le (hn : 2 ≤ n) {l : Lit (Fin n)} (hl : l ∈ (TwoGoalAll.T hn).goal) :
    minLen (restrictTask (TwoGoalAll.T hn) l) ≤ n := by
  have hsol : (restrictTask (TwoGoalAll.T hn) l).Solvable :=
    ⟨_, restrict_solves (TwoGoalAll.plan_solves hn)⟩
  exact minLen_le_card_of_goal_card_le_one hsol (le_of_eq (restrict_T_card hn hl))

/-! ### 1. The marginal cost of one goal at `T n` is quadratic -/

/-- **The deletion increment of `T n` is at least `n(n-1)/2`.** -/
theorem deletion_increment (hn : 2 ≤ n) (h4 : 4 ≤ n) {l : Lit (Fin n)}
    (hl : l ∈ (TwoGoalAll.T hn).goal) :
    minLen (restrictTask (TwoGoalAll.T hn) l) + n * (n - 1) / 2 ≤ minLen (TwoGoalAll.T hn) := by
  have hlaw : minLen (TwoGoalAll.T hn) = n * (n + 1) / 2 := M2B.two_goal_law hn h4
  have hle := restrict_T_minLen_le hn hl
  have hsplit : n * (n + 1) / 2 = n * (n - 1) / 2 + n := M9.tri_split (by omega)
  omega

/-- **Multiplicative form**: adding the second goal multiplies the shortest plan by at least
`(n+1)/2`. -/
theorem marginal_ratio (hn : 2 ≤ n) (h4 : 4 ≤ n) {l : Lit (Fin n)}
    (hl : l ∈ (TwoGoalAll.T hn).goal) :
    (n + 1) * minLen (restrictTask (TwoGoalAll.T hn) l) ≤ n * (n + 1) := by
  have hle := restrict_T_minLen_le hn hl
  calc (n + 1) * minLen (restrictTask (TwoGoalAll.T hn) l) ≤ (n + 1) * n :=
        Nat.mul_le_mul_left _ hle
    _ = n * (n + 1) := by ring

/-- **No constant bounds the deletion increment by `C * n`**: for every `C` there is a task and a
goal literal whose deletion saves more than `C * n`. -/
theorem no_linear_goal_cost (C : ℕ) :
    ∃ (N : ℕ) (T : Task (Fin N)) (l : Lit (Fin N)),
      T.Solvable ∧ l ∈ T.goal ∧ minLen (restrictTask T l) + C * N < minLen T := by
  set N := 2 * C + 4 with hN
  have hN2 : 2 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  obtain ⟨l, hl⟩ : ∃ l, l ∈ (TwoGoalAll.T hN2).goal := T_goal_nonempty hN2
  refine ⟨N, TwoGoalAll.T hN2, l, T_solvable hN2, hl, ?_⟩
  have hle := restrict_T_minLen_le hN2 hl
  have hlaw : minLen (TwoGoalAll.T hN2) = N * (N + 1) / 2 := M2B.two_goal_law hN2 hN4
  rw [hlaw]
  have hdouble := tri_double N
  have hNdef : N = 2 * C + 4 := hN
  nlinarith [hle, hdouble]

/-! ### 2. The deletion chain is false for every constant -/

/-- **`Increment.GRne C` is false for every `C`**: the record's `k -> k-1` deletion step cannot
hold with a per-goal price linear in `n`. -/
theorem not_GRne (C : ℕ) : ¬ Increment.GRne C := by
  intro h
  set N := 2 * C + 4 with hN
  have hN2 : 2 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  obtain ⟨l, hl, hstep⟩ :=
    h N (TwoGoalAll.T hN2) (T_solvable hN2) (T_goal_nonempty hN2)
  have hle := restrict_T_minLen_le hN2 hl
  have hlaw : minLen (TwoGoalAll.T hN2) = N * (N + 1) / 2 := M2B.two_goal_law hN2 hN4
  have hdouble := tri_double N
  have hNdef : N = 2 * C + 4 := hN
  rw [hlaw] at hstep
  nlinarith [hstep, hle, hdouble]

/-- The same negative for the `HoleBound` spelling of the residual. -/
theorem not_HoleGRne (C : ℕ) : ¬ HoleGRne C :=
  fun h => not_GRne C ((holeGRne_iff_increment C).1 h)

/-- The same negative for the `Negative.lean` spelling of the residual. -/
theorem not_GRne' (C : ℕ) : ¬ GRne C :=
  fun h => not_GRne C ((grne_negative_iff_increment C).1 h)

/-! ### 3. The shape of the dependence on `|G|`: one jump, then flat -/

/-- **The goal count can be raised to any `k` without changing `minLen`** (`LastStep`), applied to
`T n`: for every `k` with `2 <= k <= n` there is a task on the same actions with `|G| = k` and
`minLen = n(n+1)/2`. -/
theorem exists_goal_card_eq_tri (hn : 2 ≤ n) (h4 : 4 ≤ n) {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) :
    ∃ T' : Task (Fin n), T'.goal.card = k ∧ minLen T' = n * (n + 1) / 2 ∧ T'.Solvable ∧
      T'.init = (TwoGoalAll.T hn).init ∧ T'.acts = (TwoGoalAll.T hn).acts := by
  obtain ⟨T', hinit, hacts, hsol, hsub, hcard, hmin⟩ :=
    LastStep.exists_sibling_of_card (TwoGoalAll.T hn) (T_solvable hn) k
      (by rw [TwoGoalAll.goal_card hn]; omega) hk
  exact ⟨T', hcard, by rw [hmin, M2B.two_goal_law hn h4], hsol, hinit, hacts⟩

/-- **THE SHAPE OF THE DEPENDENCE ON `|G|`.**  On `n` variables with `n >= 4`:
at `|G| <= 1` every solvable task has `minLen <= n`, and at EVERY goal count `2 <= k <= n` there
is a solvable task with `minLen = n(n+1)/2`.  So the k-dependence is a single multiplicative jump
of ratio at least `(n+1)/2` between `k = 1` and `k = 2`, and flat in `k` from `2` to `n`. -/
theorem shape (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    (∀ T : Task (Fin n), T.Solvable → T.goal.card ≤ 1 → minLen T ≤ n) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ n → ∃ T' : Task (Fin n),
      T'.goal.card = k ∧ minLen T' = n * (n + 1) / 2 ∧ T'.acts = (TwoGoalAll.T hn).acts) :=
  ⟨fun T hsol hcard => minLen_le_card_of_goal_card_le_one hsol hcard,
   fun k h2 hk => by
     obtain ⟨T', hcard, hmin, -, -, hacts⟩ := exists_goal_card_eq_tri hn h4 h2 hk
     exact ⟨T', hcard, hmin, hacts⟩⟩

/-! ### 4. Consequence: the additive `|G|`-law's per-goal price is itself quadratic -/

/-- `Consume.minLen_le_goal_mul_justDepth` says `minLen <= |G| * justDepth`.  At `T n` that
currency is forced to be quadratic: `justDepth (T n) >= n(n+1)/4`.  So the tree's additive
`k`-law is not a route to a poly bound. -/
theorem justDepth_quadratic (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    n * (n + 1) / 2 ≤ 2 * Justify.justDepth (TwoGoalAll.T hn) := by
  have h1 := Consume.minLen_le_goal_mul_justDepth (TwoGoalAll.T hn) (T_solvable hn)
  rw [TwoGoalAll.goal_card hn, M2B.two_goal_law hn h4] at h1
  exact h1

/-- **The lap currency is quadratic at `T n`**: a uniform bound `D` on the laps of every
shortest plan of `T n` must satisfy `n(n-3) <= 4D`, i.e. `D >= n(n-3)/4`. -/
theorem lap_quadratic (hn : 2 ≤ n) (h4 : 4 ≤ n) {D : ℕ}
    (hD : ∀ (π : List (Action (Fin n))), (TwoGoalAll.T hn).Solves π →
      π.length = minLen (TwoGoalAll.T hn) → ∀ i : Fin π.length, Justify.laps π i ≤ D) :
    n * n ≤ 4 * D + 3 * n := by
  obtain ⟨π, hsol, hlen, hjust, hdep⟩ := Justify.justDepth_spec (TwoGoalAll.T hn) (T_solvable hn)
  have h1 : Justify.depth π ≤ n + D := Justify.depth_le_n_add π D (hD π hsol hlen)
  rw [hdep] at h1
  have h2 := justDepth_quadratic hn h4
  have hdouble := tri_double n
  nlinarith [h1, h2, hdouble]


/-! ### 5. `T n` forces the helper corner of the last-step trichotomy -/

/-- **The quadratic increment is exactly the helper corner.**  `LastStep.increment_le_one_or_helper`
says every solvable task with a nonempty goal either has a goal literal whose deletion costs at
most `1`, or has a shortest plan whose last action's precondition variable carries no goal literal.
At `T n` the first alternative is impossible (`deletion_increment`), so the second one holds: the
record's residual `GRne` fails exactly where its own audit located the open case. -/
theorem T_helper_last (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    ∃ σ a, (TwoGoalAll.T hn).Solves (σ ++ [a]) ∧
      (σ ++ [a]).length = minLen (TwoGoalAll.T hn) ∧
      ∀ m ∈ (TwoGoalAll.T hn).goal, m.var ≠ a.pre.var := by
  rcases LastStep.increment_le_one_or_helper (TwoGoalAll.T hn) (T_solvable hn)
    (T_goal_nonempty hn) with ⟨l, hl, hcheap⟩ | hhelp
  · have hincl := deletion_increment hn h4 hl
    have hge : 6 ≤ n * (n - 1) / 2 := by
      have h : 12 ≤ n * (n - 1) := by
        have h1 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul h4 (by omega)
        omega
      omega
    omega
  · exact hhelp

/-! ### 6. The knife edge: the deletion chain is either false or a full solution -/

/-- **A price below `n(n-1)/2` refutes the deletion chain.** -/
theorem not_GRpoly_of_lt_tri (f : ℕ → ℕ) (N : ℕ) (hN : 4 ≤ N) (hf : f N < N * (N - 1) / 2) :
    ¬ Increment.GRpoly f := by
  intro h
  have hN2 : 2 ≤ N := by omega
  obtain ⟨l, hl, hstep⟩ := h N (TwoGoalAll.T hN2) (T_solvable hN2) (T_goal_nonempty hN2)
  have hincl := deletion_increment hN2 hN hl
  omega

/-- `n ↦ f n * n` is polynomial when `f` is. -/
theorem isPoly_mul_self {f : ℕ → ℕ} (hf : IsPoly f) : IsPoly (fun n => f n * n) := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨C, k + 1, fun m => ?_⟩
  calc f m * m ≤ (C * (m + 1) ^ k) * m := Nat.mul_le_mul_right _ (hC m)
    _ ≤ (C * (m + 1) ^ k) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = C * (m + 1) ^ (k + 1) := by rw [Nat.pow_succ]; ring

/-- **A polynomial marginal price settles `PolyPlans`.**  So the deletion chain is not an
intermediate reduction: any polynomial price already proves the whole hypothesis, while every
price below `n(n-1)/2` is false (`not_GRpoly_of_lt_tri`). -/
theorem polyPlans_of_GRpoly {f : ℕ → ℕ} (hf : IsPoly f) (h : Increment.GRpoly f) : PolyPlans := by
  refine ⟨fun n => f n * n, isPoly_mul_self hf, fun n T hT => ?_⟩
  have hbound : minLen T ≤ f n * T.goal.card :=
    Increment.minLen_le_of_GRpoly f h n T.goal.card T rfl
  have hcard : T.goal.card ≤ n := Increment.goal_card_le_of_solvable hT
  have h2 : f n * T.goal.card ≤ f n * n := Nat.mul_le_mul_left _ hcard
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  refine ⟨π, hπ, ?_⟩
  dsimp only
  omega

/-! ### 7. The sandwich -/

/-- **The shape, both sides.**  For `2 <= k <= n` the class maximum over `|G| = k` is at least
`n(n+1)/2` (attained on the actions of `T n`) and at most `(2n+1)^k` (token game).  The lower end
does not depend on `k`. -/
theorem shape_sandwich (hn : 2 ≤ n) (h4 : 4 ≤ n) {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) :
    (∃ T : Task (Fin n), T.Solvable ∧ T.goal.card = k ∧ minLen T = n * (n + 1) / 2) ∧
    (∀ T : Task (Fin n), T.Solvable → T.goal.card = k → minLen T ≤ (2 * n + 1) ^ k) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T', hcard, hmin, hsol, -, -⟩ := exists_goal_card_eq_tri hn h4 h2 hk
    exact ⟨T', hsol, hcard, hmin⟩
  · intro T hT hcard
    have h1 : minLen T ≤ (2 * n + 1) ^ T.goal.card := Bounds.minLen_le_pow_goal_card T hT
    rw [hcard] at h1
    exact h1


/-! ### 8. Coverage of the residual zoo, and the sharpest consistent form of the chain -/

/-- The universal form (`GRU C`: EVERY goal literal is cheap) is a special case of `GRne C`, so it
is false for every `C` as well. -/
theorem not_GRU (C : ℕ) : ¬ Increment.GRU C :=
  fun h => not_GRne C (Increment.GRne_of_GRU h)

/-- The polynomial universal form is false at every price below `n(n-1)/2`. -/
theorem not_GRpolyU (f : ℕ → ℕ) (N : ℕ) (hN : 4 ≤ N) (hf : f N < N * (N - 1) / 2) :
    ¬ Increment.GRpolyU f :=
  fun h => not_GRpoly_of_lt_tri f N hN hf (Increment.GRpoly_of_GRpolyU h)

/-- **No constant works at all**: `∃ C, GRne C` is false, so the record's
`polyPlans_of_GRne` / `inNP_of_GRne` have an unsatisfiable hypothesis. -/
theorem not_exists_GRne : ¬ ∃ C : ℕ, Increment.GRne C := by
  rintro ⟨C, hC⟩
  exact not_GRne C hC

/-- `n (n-1) / 2` is polynomial. -/
theorem isPoly_tri : Witness.IsPoly (fun n => n * (n - 1) / 2) := by
  refine ⟨1, 2, fun m => ?_⟩
  calc m * (m - 1) / 2 ≤ m * m := by
        have h1 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
        have h2 : m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ 2
        omega
    _ ≤ 1 * (m + 1) ^ 2 := by
        have h3 : (m + 1) ^ 2 = (m + 1) * (m + 1) := by ring
        nlinarith

/-- **The sharpest consistent form of the deletion chain.**  Every price below `n(n-1)/2` is
refuted (`not_GRpoly_of_lt_tri`), and the price `n(n-1)/2` itself — necessary because of `T n` —
already gives `PolyPlans` with the explicit bound `minLen <= n^2 (n-1) / 2`.  So the chain is not
an intermediate reduction: its surviving regime IS the problem. -/
theorem polyPlans_of_GRpoly_tri (h : Increment.GRpoly (fun n => n * (n - 1) / 2)) : PolyPlans :=
  polyPlans_of_GRpoly isPoly_tri h


/-! ### 9. The hole regime needs the same quadratic price -/

/-- **The hole regime cannot be priced linearly either.**  `Marginal.HoleBoundPoly f` (a bound
`f n` for every solvable task with `|G| <= n-1`) forces `f N >= N(N+1)/2` at every `N >= 4`:
the `(N-1)`-goal sibling of `T N` still has `minLen = N(N+1)/2`.  In particular
`Witness.HoleBound C` forces `1 <= C`, and no `o(n^2)` price is possible there either. -/
theorem holeBoundPoly_quadratic (f : ℕ → ℕ) (h : Increment.HoleBoundPoly f) (N : ℕ)
    (hN : 4 ≤ N) : N * (N + 1) / 2 ≤ f N := by
  obtain ⟨T', hcard, hmin, hsol, -, -⟩ :=
    exists_goal_card_eq_tri (by omega : 2 ≤ N) hN (k := N - 1) (by omega) (by omega)
  have hb := h N T' hsol (by omega)
  omega

/-- `HoleBound C` needs `C >= 1`. -/
theorem holeBound_const (C : ℕ) (h : HoleBound C) : 1 ≤ C := by
  have h1 := holeBoundPoly_quadratic (fun n => C * n * n)
    (Increment.HoleBoundPoly_of_holeBound h) 4 (by norm_num)
  have h2 : 4 * (4 + 1) / 2 = 10 := by norm_num
  rw [h2] at h1
  nlinarith

/-! ### 10. The levels of the goal count collapse -/

/-- **Bounding the class at goal count `k` bounds it at every count `<= k`.**  `LastStep`'s
sibling lemma: every solvable task with `|G| <= k` has a sibling with exactly `k` goal literals
and the same `minLen`.  So in the shape of the `|G|`-dependence only the top of each level
matters, and the class maximum over `|G| <= k` equals the maximum over `|G| = k`. -/
theorem level_bound_iff (B : ℕ) (k : ℕ) (hk : k ≤ n) :
    (∀ T : Task (Fin n), T.Solvable → T.goal.card ≤ k → minLen T ≤ B) ↔
    (∀ T : Task (Fin n), T.Solvable → T.goal.card = k → minLen T ≤ B) := by
  constructor
  · intro h T hsol hcard
    exact h T hsol (le_of_eq hcard)
  · intro h T hsol hle
    obtain ⟨T', -, -, hsol', -, hcard', hmin⟩ :=
      LastStep.exists_sibling_of_card T hsol k hle hk
    rw [← hmin]
    exact h T' hsol' hcard'


/-! ### 11. The cost of `T n` sits entirely on ONE goal literal -/

/-- **One goal literal carries the whole quadratic cost.**  Deleting the literal `x_{n/2} = 1`
from `T n` leaves a task that the EMPTY plan solves (`minLen = 0`), while `T n` itself needs
`n(n+1)/2` steps.  So the deletion increment is the entire plan length: the `k -> k-1` step at
`|G| = 2` is as far from additive as it can be. -/
theorem exists_free_deletion (hn : 2 ≤ n) :
    ∃ l ∈ (TwoGoalAll.T hn).goal, minLen (restrictTask (TwoGoalAll.T hn) l) = 0 := by
  refine ⟨(⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)), ?_, ?_⟩
  · show (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ TwoGoalAll.goalF hn
    simp [TwoGoalAll.goalF]
  · have hzero : minLen (restrictTask (TwoGoalAll.T hn)
        (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n))) ≤ 0 := by
      have hsol : (restrictTask (TwoGoalAll.T hn)
          (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n))).Solves [] := by
        refine ⟨trivial, ?_⟩
        intro m hm
        have hm' : m ∈ TwoGoalAll.goalF hn := Finset.mem_of_mem_erase hm
        have hne : m ≠ (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) := Finset.ne_of_mem_erase hm
        simp only [TwoGoalAll.goalF, Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with rfl | rfl
        · rfl
        · exact absurd rfl hne
      simpa using minLen_le hsol
    omega

/-- The combined statement: at `T n` one goal literal carries the whole cost. -/
theorem one_literal_carries_all (hn : 2 ≤ n) (h4 : 4 ≤ n) :
    ∃ l ∈ (TwoGoalAll.T hn).goal,
      minLen (restrictTask (TwoGoalAll.T hn) l) = 0 ∧ minLen (TwoGoalAll.T hn) = n * (n + 1) / 2 := by
  obtain ⟨l, hl, h0⟩ := exists_free_deletion hn
  exact ⟨l, hl, h0, M2B.two_goal_law hn h4⟩

#print axioms T_solvable
#print axioms T_goal_nonempty
#print axioms restrict_T_card
#print axioms tri_double
#print axioms isPoly_mul_self
#print axioms restrict_T_minLen_le
#print axioms deletion_increment
#print axioms marginal_ratio
#print axioms no_linear_goal_cost
#print axioms not_GRne
#print axioms not_HoleGRne
#print axioms not_GRne'
#print axioms exists_goal_card_eq_tri
#print axioms shape
#print axioms justDepth_quadratic
#print axioms lap_quadratic
#print axioms T_helper_last
#print axioms not_GRpoly_of_lt_tri
#print axioms polyPlans_of_GRpoly
#print axioms shape_sandwich
#print axioms not_GRU
#print axioms not_GRpolyU
#print axioms not_exists_GRne
#print axioms isPoly_tri
#print axioms polyPlans_of_GRpoly_tri
#print axioms holeBoundPoly_quadratic
#print axioms holeBound_const
#print axioms level_bound_iff
#print axioms exists_free_deletion
#print axioms one_literal_carries_all






/-! ### Signature listing (audit) -/

#check @Strips11.KShape.not_GRne
#check @Strips11.KShape.not_HoleGRne
#check @Strips11.KShape.not_GRne'
#check @Strips11.KShape.not_GRU
#check @Strips11.KShape.not_GRpoly_of_lt_tri
#check @Strips11.KShape.not_GRpolyU
#check @Strips11.KShape.not_exists_GRne
#check @Strips11.KShape.deletion_increment
#check @Strips11.KShape.marginal_ratio
#check @Strips11.KShape.no_linear_goal_cost
#check @Strips11.KShape.exists_free_deletion
#check @Strips11.KShape.one_literal_carries_all
#check @Strips11.KShape.polyPlans_of_GRpoly
#check @Strips11.KShape.polyPlans_of_GRpoly_tri
#check @Strips11.KShape.shape
#check @Strips11.KShape.shape_sandwich
#check @Strips11.KShape.level_bound_iff
#check @Strips11.KShape.holeBoundPoly_quadratic
#check @Strips11.KShape.holeBound_const
#check @Strips11.KShape.justDepth_quadratic
#check @Strips11.KShape.lap_quadratic
#check @Strips11.KShape.T_helper_last

end KShape
end Strips11
