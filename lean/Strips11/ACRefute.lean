/-
  THE A/C TRADE-OFF IS FALSE IN ITS LITERAL FORM (swarm smw52u8uw, member m5; addendum 154).

  The target (AC) was

      L  <=  n_A (n_A + 1) / 2  +  n_C * laps ,        n_A + n_C = n,

  `A` the variables outside the cyclic SCCs of the read->write digraph `D` (`v -> w` when an action
  reads `v` and writes `w`), `C` the rest, `laps` = `Justify.laps`.  It is FALSE, for two reasons:

  * `ac_tradeoff_false` (below, machine-checked): the negating ring on 4 variables with the alternating
    goal has `minLen = 2`, EVERY variable on a `D`-cycle (`n_A = 0`, `n_C = 4`), and a shortest plan
    that writes each variable at most once, so every justification chain is a single variable and
    `laps ≡ 0`.  The (AC) right-hand side is `0` while `L = 2`.  A repeat-free shortest plan gives the
    cyclic half NO budget.
  * the closed-track ring (exact BFS, plus one exhibited shortest plan at each n): `n_A = 0`, `n_C = n`,
    `laps = 4` on shortest plans, `minLen = 15 + L(L-1)/2 = (n^2 - 11n + 60)/2`, so (AC) reads
    `n^2/2 - 5.5n + 30 <= 4n` and fails for every `n >= 16` (equality at `n = 15`).  This refutes both
    readings, the per-plan one and the one with `laps := min` over shortest plans, since a single
    shortest plan with `laps = 4` bounds that minimum by 4.

  WHY: `laps` counts repeats along ONE chain of the justification forest; it does not see that the
  cyclic core was traversed again.  Any bound carried by `laps` is therefore the wrong instrument
  (this is consistent with addendum 151: a lap bound is EQUIVALENT to `PolyPlans`, so it is not a
  sub-goal either).

  WHAT SURVIVES: `L_A <= n_A(n_A+1)/2` (m7's acyclic cap, attained with equality by the engine) and
  the trivial `L_C <= n_C * W_max`.  `sharp_bound_of_write_bound` below records the arithmetic that
  turns those plus a write bound `2 W <= n` into the sharp `2L <= n(n+1)`.  NOTE its hypothesis is
  FALSE on every recorded family (the engine has `W_max = 4n-13`, so `2W <= n` fails from `n = 7` on),
  so it is arithmetic, NOT a characterisation: a bound on `W_max` is strictly stronger than
  `PolyPlans` (`sum_v W_v^2 <= poly` is the tree's equivalent form).

  Axioms: propext, Classical.choice, Quot.sound (no `sorry`, no `native_decide`).
-/

import Strips11.Justify

namespace Strips11
namespace M5Refute

open Strips11.Witness Justify

/-! ### The task -/

/-- The negating ring on four variables: `x_i = b -> x_{i+1} := !b` for `i` modulo 4. -/
def acts4 : Finset (Action (Fin 4)) :=
  {⟨⟨0, false⟩, ⟨1, true⟩⟩, ⟨⟨0, true⟩, ⟨1, false⟩⟩,
   ⟨⟨1, false⟩, ⟨2, true⟩⟩, ⟨⟨1, true⟩, ⟨2, false⟩⟩,
   ⟨⟨2, false⟩, ⟨3, true⟩⟩, ⟨⟨2, true⟩, ⟨3, false⟩⟩,
   ⟨⟨3, false⟩, ⟨0, true⟩⟩, ⟨⟨3, true⟩, ⟨0, false⟩⟩}

/-- The alternating goal: `x_1 = true` and `x_3 = true`. -/
def goal4 : Finset (Lit (Fin 4)) := {⟨1, true⟩, ⟨3, true⟩}

/-- The task: `init = 0^4`, the negating ring, the alternating goal. -/
def T4 : Task (Fin 4) where
  init := fun _ => false
  goal := goal4
  acts := acts4

/-- `x_1 := true` then `x_3 := true`; the goal is satisfied and `x_0`, `x_2` are untouched. -/
def plan4 : List (Action (Fin 4)) := [⟨⟨0, false⟩, ⟨1, true⟩⟩, ⟨⟨2, false⟩, ⟨3, true⟩⟩]

theorem plan4_length : plan4.length = 2 := rfl

theorem plan4_valid : T4.Valid T4.init plan4 := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · decide
  · decide
  · decide
  · decide

theorem plan4_solves : T4.Solves plan4 := by
  refine ⟨plan4_valid, ?_⟩
  intro l hl
  simp only [T4, goal4, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> decide

/-- Upper bound: `minLen T4 <= 2`. -/
theorem minLen_T4_le : minLen T4 ≤ 2 := by
  have h := minLen_le plan4_solves
  rwa [plan4_length] at h

/-! ### Lower bound: no plan of length 0 or 1 solves the task -/

theorem not_solves_nil : ¬ T4.Solves [] := by
  rintro ⟨-, hg⟩
  have h1 := hg ⟨1, true⟩ (by decide)
  simp [run, T4] at h1

/-- No single action of the task takes `0^4` to a state satisfying the goal (finite check). -/
theorem no_one_step :
    ∀ a ∈ acts4, T4.init.Sat a.pre → ¬ (∀ l ∈ goal4, (step T4.init a).Sat l) := by
  decide

theorem minLen_T4_ge : 2 ≤ minLen T4 := by
  by_contra hlt
  have hsol : T4.Solvable := ⟨plan4, plan4_solves⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have h2 : π.length < 2 := by omega
  match π, hlen with
  | [], hlen => exact not_solves_nil hπ
  | [a], hlen =>
      obtain ⟨ha, hp, -⟩ := hπ.1
      exact no_one_step a ha hp hπ.2
  | _ :: _ :: _, hlen => simp at h2

/-- **`minLen` of the four-variable negating ring is exactly 2.** -/
theorem minLen_T4 : minLen T4 = 2 := by
  have h1 := minLen_T4_le
  have h2 := minLen_T4_ge
  omega

/-! ### Every variable lies on a cycle of the read→write digraph (so `n_A = 0`) -/

/-- `v -> w` in the read→write digraph: some action reads `v` and writes `w`. -/
def edge (T : Task (Fin 4)) (v w : Fin 4) : Prop :=
  ∃ a ∈ T.acts, a.pre.var = v ∧ a.eff.var = w

instance decidable_edge (T : Task (Fin 4)) (v w : Fin 4) : Decidable (edge T v w) := by
  unfold edge; infer_instance

theorem e01 : edge T4 0 1 := by decide
theorem e12 : edge T4 1 2 := by decide
theorem e23 : edge T4 2 3 := by decide
theorem e30 : edge T4 3 0 := by decide

/-- **No variable of `T4` is outside a cyclic SCC of `D`**: every variable has an outgoing edge
and a path back to itself, so `C = univ`, `A = ∅`, `n_A = 0`, `n_C = 4`. -/
theorem every_var_on_cycle :
    ∀ v : Fin 4, ∃ w : Fin 4, edge T4 v w ∧ Relation.ReflTransGen (edge T4) w v := by
  intro v
  fin_cases v
  · refine ⟨1, e01, ?_⟩
    exact (Relation.ReflTransGen.single e12).trans
      ((Relation.ReflTransGen.single e23).trans (Relation.ReflTransGen.single e30))
  · refine ⟨2, e12, ?_⟩
    exact (Relation.ReflTransGen.single e23).trans
      ((Relation.ReflTransGen.single e30).trans (Relation.ReflTransGen.single e01))
  · refine ⟨3, e23, ?_⟩
    exact (Relation.ReflTransGen.single e30).trans
      ((Relation.ReflTransGen.single e01).trans (Relation.ReflTransGen.single e12))
  · refine ⟨0, e30, ?_⟩
    exact (Relation.ReflTransGen.single e01).trans
      ((Relation.ReflTransGen.single e12).trans (Relation.ReflTransGen.single e23))


/-! ### The lap count of the shortest plan is zero

The plan writes `x_1` and `x_3`, so no variable is written twice: the chain through each step has a
single variable, hence `laps = lev - #distinct = 0`.  (`laps` is `Justify.laps`, so this is the
tree's own quantity, not a re-definition.) -/

def i0 : Fin plan4.length := ⟨0, by decide⟩
def i1 : Fin plan4.length := ⟨1, by decide⟩

theorem preAt_plan4_one : preAt plan4 1 = some 2 := by decide

theorem wvar_i0 : wvar plan4 i0 = 1 := by
  have hE : effAt plan4 i0.1 = some (wvar plan4 i0) := effAt_getElem i0.2
  have h1 : effAt plan4 0 = some 1 := by decide
  rw [show i0.1 = 0 from rfl, h1] at hE
  exact (Option.some.inj hE).symm

theorem justR_i0 : justR plan4 i0 = none := by
  unfold justR
  refine dif_neg ?_
  rintro ⟨k, h1, h2, h3⟩
  have hi0 : (i0 : Fin plan4.length).1 = 0 := rfl
  have hlen : plan4.length = 2 := plan4_length
  have hk : nxt plan4 i0 ≤ plan4.length := nxt_le plan4 i0
  have hk1 : k = 1 := by omega
  rw [hk1, preAt_plan4_one, wvar_i0] at h3
  exact absurd h3 (by decide)

theorem justR_i1 : justR plan4 i1 = none := by
  unfold justR
  refine dif_neg ?_
  rintro ⟨k, h1, h2, h3⟩
  have hi1 : (i1 : Fin plan4.length).1 = 1 := rfl
  have hlen : plan4.length = 2 := plan4_length
  have hk : nxt plan4 i1 ≤ plan4.length := nxt_le plan4 i1
  omega

theorem lev_i0 : lev plan4 i0 = 1 := by
  have hnone : rIter plan4 1 i0 = none := by
    rw [rIter_one]
    exact justR_i0
  have hle : lev plan4 i0 ≤ 1 := Nat.find_min' _ hnone
  have hpos : 1 ≤ lev plan4 i0 := lev_pos plan4 i0
  omega

theorem lev_i1 : lev plan4 i1 = 1 := by
  have hnone : rIter plan4 1 i1 = none := by
    rw [rIter_one]
    exact justR_i1
  have hle : lev plan4 i1 ≤ 1 := Nat.find_min' _ hnone
  have hpos : 1 ≤ lev plan4 i1 := lev_pos plan4 i1
  omega

/-- **Every justification chain of the shortest plan has zero laps.** -/
theorem laps_plan4 : ∀ i : Fin plan4.length, laps plan4 i = 0 := by
  intro i
  have hi : i.1 = 0 ∨ i.1 = 1 := by
    have h : i.1 < 2 := i.2
    omega
  have hlev : lev plan4 i = 1 := by
    rcases hi with h | h
    · have he : i = i0 := Fin.ext (by simp [i0, h])
      rw [he]; exact lev_i0
    · have he : i = i1 := Fin.ext (by simp [i1, h])
      rw [he]; exact lev_i1
  have hchain : (chainVars plan4 i).length = 1 := by
    rw [chainVars_length, hlev]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hchain
  have hdedup : (chainVars plan4 i).dedup.length = 1 := by
    rw [hx]; simp
  unfold laps
  omega

/-! ### The refutation -/

/-- **(AC) is false at `n = 4`.**  There is a solvable task whose every variable lies on a cycle of
the read→write digraph (`n_A = 0`, `n_C = 4`), whose shortest plan has `laps = 0` on every chain,
and whose length is positive — while `n_A(n_A+1)/2 + n_C * laps = 0`. -/
theorem ac_tradeoff_false :
    ∃ (T : Task (Fin 4)) (π : List (Action (Fin 4))),
      T.Solves π ∧ π.length = minLen T ∧
      (∀ v : Fin 4, ∃ w : Fin 4, edge T v w ∧ Relation.ReflTransGen (edge T) w v) ∧
      (∀ i : Fin π.length, laps π i = 0) ∧
      (0 : ℕ) < minLen T := by
  refine ⟨T4, plan4, plan4_solves, ?_, every_var_on_cycle, laps_plan4, ?_⟩
  · rw [plan4_length, minLen_T4]
  · rw [minLen_T4]; decide

/-- The same statement in the arithmetic of (AC): with `n_A = 0`, `n_C = 4` and `laps = 0` the
right-hand side is `0`, but the shortest plan has length `2`. -/
theorem ac_rhs_is_zero : (0 : ℕ) * (0 + 1) / 2 + 4 * 0 < minLen T4 := by
  rw [minLen_T4]; decide


/-! ### The corrected trade-off (the part that survives)

`laps` cannot carry the cyclic half (above), but the *rewrite counts* can: with
`L_C <= n_C * W_max` (trivial) and m7's triangular cap on the acyclic half, the sharp bound
`L <= n(n+1)/2` follows as soon as `2 * W_max <= n`.  This is the arithmetic that makes the sharp
bound equivalent to a *write*-bound rather than a *lap*-bound; it is the form a Lean derivation of
the sharp bound should target. -/

/-- **Sharp bound from a write bound.**  If the acyclic half is capped triangularly
(`2 L_A ≤ n_A(n_A+1)`), the cyclic half by `n_C * W` (its variable count times the largest number
of writes of a variable), `n_A + n_C = n`, and `2 W ≤ n`, then `2 L ≤ n(n+1)`. -/
theorem sharp_bound_of_write_bound {nA nC LA LC W L n : ℕ}
    (hsum : nA + nC = n) (hL : L = LA + LC)
    (hA : 2 * LA ≤ nA * (nA + 1)) (hC : LC ≤ nC * W) (hW : 2 * W ≤ n) :
    2 * L ≤ n * (n + 1) := by
  have hW' : 2 * W ≤ nA + nC := by omega
  have h2 : 2 * (nC * W) ≤ nC * n := by
    rw [← hsum]
    calc 2 * (nC * W) = nC * (2 * W) := by ring
      _ ≤ nC * (nA + nC) := Nat.mul_le_mul_left _ hW'
  have h4 : 2 * L ≤ nA * (nA + 1) + nC * n := by omega
  have h5 : nA * (nA + 1) + nC * n ≤ n * (n + 1) := by
    rw [← hsum]
    nlinarith [Nat.zero_le (nA * nC)]
  omega

end M5Refute
end Strips11

#print axioms Strips11.M5Refute.ac_tradeoff_false
#print axioms Strips11.M5Refute.minLen_T4
#print axioms Strips11.M5Refute.laps_plan4
#print axioms Strips11.M5Refute.sharp_bound_of_write_bound
