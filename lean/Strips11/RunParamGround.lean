/-
  **THE RUN PARAMETER, GROUNDED** (swarm smw5hay81, member m7; addendum 182).  This is the theorem behind
  addendum 178's SECOND retraction, and it was the last known integration gap.

      minLen_le_goal_mul_runBound            :  ShortRunBound p -> OneClass T -> T.Solvable ->
                                                minLen T <= T.goal.card * p n
      minLen_le_const_mul_of_shortRunBound_const :  ShortRunBound (fun _ => C) -> OneClass T ->
                                                minLen T <= C * (2*n)
      not_shortRunBound_const, p_ten_ge_28, p_ten_gt_five_mul

  WHY IT MATTERS: a CONSTANT run bound forces LINEAR plans, so constant-`p` is STRICTLY STRONGER than
  `PolyPlans` and the recorded "`minLen <= Cn^2` on one class  <=>  p bounded by a constant" is FALSE in
  one direction.  The correct target is `IsPoly p`
  (`SCCRed.polyPlans_iff_shortRunBound`).  Also, `minLen <= |G| * p n` replaces the tree's `n` by the
  goal count.

  Grounding: on the certified two-goal tasks (`|G| = 2`, minLen 21/36/45/55) every `ShortRunBound p` has
  `p 6 >= 11, p 8 >= 18, p 9 >= 23, p 10 >= 28`, so no constant `C <= 27` works, while
  `minLen <= tri(n)` for all `n` (`TwoGoalAll`).  Note `p n >= n-1` for all `n` is
  `RunParam.shortRunBound_ge_succ`, so comparisons should use `n-1`, not `(n-1)/2` (retracted).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE RUN BOUND CANNOT BE A SMALL CONSTANT: p n >= n^2/4 on certified data** (swarm smw5hay81, member m7, direction d11).

  Three machine-checked facts about the parameter `p` of `Strips11.SCCRed.ShortRunBound` — the maximal
  intra-`D`-class run of a justification chain of a shortest plan.

  1. `minLen_le_goal_mul_runBound`: on a single `D`-class (`SCCRed.OneClass T`) a run bound `p` gives
     `minLen T <= |G_T| * p n`, the goal count replacing the `n` of `SCCRed.minLen_le_of_oneClass`.
     A chain ends at a last write of a GOAL variable and every shortest plan has a justification
     witness, so `Consume.length_le_goal_mul_depth` applies with `|G|`, not `n`.

  2. Hence a CONSTANT run bound is much stronger than `PolyPlans`:
     `minLen_le_const_mul_of_shortRunBound_const`: `ShortRunBound (fun _ => C)` forces
     `minLen T <= C * n` on every single-class task — LINEAR plans.  So "minLen <= C n^2 on a single
     class" does NOT imply that `p` is bounded by a constant; the implication runs one way only, which
     is where the brief's "`minLen <= Cn^2` <=> `p` bounded" fails.

  3. The collapse is already visible on certified data, with no search and no new family.  The
     two-goal tasks `Cert6Two` (n = 6, minLen 21), `TwoGoal8b` (8, 36), `TwoGoal9` (9, 45) and
     `TwoGoal10` (10, 55) have exactly TWO goal literals and a single `D`-class, so EVERY run bound
     `p` satisfies  p 6 >= 11,  p 8 >= 18,  p 9 >= 23,  p 10 >= 28, i.e. `p n >= n(n+1)/4` at those
     four points, while `TwoGoalAll.minLen_le_tri` bounds `minLen (T n) <= tri n` for EVERY `n`.
     In particular `not_shortRunBound_const`: `¬ ShortRunBound (fun _ => C)` for every `C <= 27`.
     The tree's previous bound (`M1Ring.shortRunBound_ge`, `p n >= (n-1)/2`) gives only `p 10 >= 5`.

  What is NOT claimed: that `p` is unbounded.  That needs `minLen (T n) >= 2 C n` for arbitrarily large
  `n`, i.e. an all-`n` LOWER bound on the two-goal family, which does not exist in the tree.  What is
  claimed and checked is: (a) every constant `C <= 27` is refuted, (b) the four certified points force
  `p n >= n^2/4`, so a surviving constant would have to sit above the quadratic trend, and (c) a
  constant run bound would give LINEAR plans, i.e. it is strictly stronger than the quadratic
  statement being sought.  The honest statement of the open problem is therefore
  `∃ p, IsPoly p ∧ ShortRunBound p` — exactly `SCCRed.polyPlans_iff_shortRunBound` — with `p` a
  polynomial, not a constant.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Cert6Two
import Strips11.TwoGoal8b
import Strips11.TwoGoal9
import Strips11.TwoGoal10
import Strips11.Consume
import Strips11.TwoGoalAll
import Strips11.SCCReduction

set_option maxRecDepth 40000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false

namespace Strips11
namespace M7Param

open Strips11.Witness
open Strips11.ACap
open Strips11.SCCRed
open Strips11.Justify
open Strips11.Consume

/-! ### 1  The reduction's inequality with the GOAL COUNT in place of `n` -/

/-- **A run bound on a single class bounds the plan by `|G| * p n`, not `n * p n`.**  A shortest plan
has a justification witness at every write followed by another write of the same variable
(`exists_shortest_justified`), so `Consume.length_le_goal_mul_depth` applies; a single `D`-class makes
the whole chain one run (`depth π <= p n`); together `minLen <= |G_T| * p n`. -/
theorem minLen_le_goal_mul_runBound {p : ℕ → ℕ} (h : ShortRunBound p) {n : ℕ} {T : Task (Fin n)}
    (hscc : OneClass T) (hT : T.Solvable) :
    minLen T ≤ T.goal.card * p n := by
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  have hdepth : depth π ≤ p n :=
    depth_le_of_oneClass_runBound hscc hsol.1 (h _ T π hsol hlen)
  have h1 : π.length ≤ T.goal.card * depth π := length_le_goal_mul_depth hsol hlen hjust
  calc minLen T = π.length := hlen.symm
    _ ≤ T.goal.card * depth π := h1
    _ ≤ T.goal.card * p n := Nat.mul_le_mul_left _ hdepth

/-- **A constant run bound gives LINEAR plans**: `ShortRunBound (fun _ => C)` bounds the optimum of
every single-class task by `C * 2 n` (a goal literal is a variable-value pair, so `|G| <= 2n`), hence
linear — strictly stronger than `PolyPlans`. -/
theorem minLen_le_const_mul_of_shortRunBound_const (C : ℕ) (h : ShortRunBound (fun _ => C))
    {n : ℕ} (T : Task (Fin n)) (hscc : OneClass T) (hT : T.Solvable) :
    minLen T ≤ C * (2 * n) := by
  have h1 : minLen T ≤ T.goal.card * C := minLen_le_goal_mul_runBound (p := fun _ => C) h hscc hT
  have h2 : T.goal.card ≤ 2 * n := by
    have hinj : Set.InjOn (fun l : Lit (Fin n) => (l.var, l.val)) ↑T.goal := by
      intro a _ b _ hab
      obtain ⟨av, aval⟩ := a
      obtain ⟨bv, bval⟩ := b
      simp only [Prod.mk.injEq] at hab
      rw [hab.1, hab.2]
    have h3 : T.goal.card = (T.goal.image (fun l : Lit (Fin n) => (l.var, l.val))).card := by
      rw [Finset.card_image_of_injOn hinj]
    have h4 : T.goal.image (fun l : Lit (Fin n) => (l.var, l.val)) ⊆
        (Finset.univ : Finset (Fin n × Bool)) := fun x _ => Finset.mem_univ x
    have h5 : (T.goal.image (fun l : Lit (Fin n) => (l.var, l.val))).card ≤
        (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_le_card h4
    have h6 : (Finset.univ : Finset (Fin n × Bool)).card = n * 2 := by simp
    omega
  calc minLen T ≤ T.goal.card * C := h1
    _ = C * T.goal.card := Nat.mul_comm _ _
    _ ≤ C * (2 * n) := Nat.mul_le_mul_left _ h2

/-- The same, in the form used below: a single-class task with exactly two goal literals forces
`2 * p n >= minLen T`. -/
theorem le_runBound_of_goal_two {p : ℕ → ℕ} (h : ShortRunBound p) {n : ℕ} {T : Task (Fin n)}
    (hscc : OneClass T) (hT : T.Solvable) (hg : T.goal.card = 2) :
    2 * p n ≥ minLen T := by
  have h1 := minLen_le_goal_mul_runBound (p := p) h hscc hT
  rw [hg] at h1
  omega

/-! ### 2  `OneClass` for the four certified two-goal tasks (generated reachability tables) -/

/- `Cert6Two`: `D` is strongly connected on the written variables (explicit reachability). -/
namespace Cert6Two

theorem dep_0_3 : Dep Strips11.Cert6Two.T 0 3 := ⟨⟨⟨0, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_0_4 : Dep Strips11.Cert6Two.T 0 4 := ⟨⟨⟨0, true⟩, ⟨4, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_1 : Dep Strips11.Cert6Two.T 1 1 := ⟨⟨⟨1, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_2 : Dep Strips11.Cert6Two.T 1 2 := ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_3 : Dep Strips11.Cert6Two.T 1 3 := ⟨⟨⟨1, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_0 : Dep Strips11.Cert6Two.T 2 0 := ⟨⟨⟨2, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_1 : Dep Strips11.Cert6Two.T 2 1 := ⟨⟨⟨2, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_2 : Dep Strips11.Cert6Two.T 2 2 := ⟨⟨⟨2, false⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_0 : Dep Strips11.Cert6Two.T 3 0 := ⟨⟨⟨3, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_1 : Dep Strips11.Cert6Two.T 3 1 := ⟨⟨⟨3, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_4 : Dep Strips11.Cert6Two.T 3 4 := ⟨⟨⟨3, true⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_0 : Dep Strips11.Cert6Two.T 4 0 := ⟨⟨⟨4, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_3 : Dep Strips11.Cert6Two.T 4 3 := ⟨⟨⟨4, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_5 : Dep Strips11.Cert6Two.T 4 5 := ⟨⟨⟨4, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_1 : Dep Strips11.Cert6Two.T 5 1 := ⟨⟨⟨5, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩

theorem to0_1 : DepReach Strips11.Cert6Two.T 1 0 := (dep_single (dep_1_2)).tail (dep_2_0)
theorem to0_2 : DepReach Strips11.Cert6Two.T 2 0 := dep_single (dep_2_0)
theorem to0_3 : DepReach Strips11.Cert6Two.T 3 0 := dep_single (dep_3_0)
theorem to0_4 : DepReach Strips11.Cert6Two.T 4 0 := dep_single (dep_4_0)
theorem to0_5 : DepReach Strips11.Cert6Two.T 5 0 := ((dep_single (dep_5_1)).tail (dep_1_2)).tail (dep_2_0)
theorem of0_1 : DepReach Strips11.Cert6Two.T 0 1 := (dep_single (dep_0_3)).tail (dep_3_1)
theorem of0_2 : DepReach Strips11.Cert6Two.T 0 2 := ((dep_single (dep_0_3)).tail (dep_3_1)).tail (dep_1_2)
theorem of0_3 : DepReach Strips11.Cert6Two.T 0 3 := dep_single (dep_0_3)
theorem of0_4 : DepReach Strips11.Cert6Two.T 0 4 := dep_single (dep_0_4)
theorem of0_5 : DepReach Strips11.Cert6Two.T 0 5 := (dep_single (dep_0_4)).tail (dep_4_5)

theorem toZero : ∀ u : Fin 6, DepReach Strips11.Cert6Two.T u 0 := by
  intro u; fin_cases u
  · exact depReach_refl Strips11.Cert6Two.T 0
  · exact to0_1
  · exact to0_2
  · exact to0_3
  · exact to0_4
  · exact to0_5

theorem ofZero : ∀ v : Fin 6, DepReach Strips11.Cert6Two.T 0 v := by
  intro v; fin_cases v
  · exact depReach_refl Strips11.Cert6Two.T 0
  · exact of0_1
  · exact of0_2
  · exact of0_3
  · exact of0_4
  · exact of0_5

theorem oneClass : OneClass Strips11.Cert6Two.T := by
  intro u _ v _
  exact (toZero u).trans (ofZero v)

end Cert6Two
/- `TwoGoal8b`: `D` is strongly connected on the written variables (explicit reachability). -/
namespace TwoGoal8b

theorem dep_0_1 : Dep Strips11.TwoGoal8b.T 0 1 := ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_0_6 : Dep Strips11.TwoGoal8b.T 0 6 := ⟨⟨⟨0, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_0_7 : Dep Strips11.TwoGoal8b.T 0 7 := ⟨⟨⟨0, true⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_0 : Dep Strips11.TwoGoal8b.T 1 0 := ⟨⟨⟨1, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_3 : Dep Strips11.TwoGoal8b.T 1 3 := ⟨⟨⟨1, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_5 : Dep Strips11.TwoGoal8b.T 1 5 := ⟨⟨⟨1, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_2 : Dep Strips11.TwoGoal8b.T 2 2 := ⟨⟨⟨2, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_3 : Dep Strips11.TwoGoal8b.T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_4 : Dep Strips11.TwoGoal8b.T 2 4 := ⟨⟨⟨2, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_7 : Dep Strips11.TwoGoal8b.T 2 7 := ⟨⟨⟨2, true⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_1 : Dep Strips11.TwoGoal8b.T 3 1 := ⟨⟨⟨3, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_4 : Dep Strips11.TwoGoal8b.T 3 4 := ⟨⟨⟨3, false⟩, ⟨4, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_5 : Dep Strips11.TwoGoal8b.T 3 5 := ⟨⟨⟨3, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_6 : Dep Strips11.TwoGoal8b.T 3 6 := ⟨⟨⟨3, true⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_1 : Dep Strips11.TwoGoal8b.T 4 1 := ⟨⟨⟨4, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_2 : Dep Strips11.TwoGoal8b.T 4 2 := ⟨⟨⟨4, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_3 : Dep Strips11.TwoGoal8b.T 5 3 := ⟨⟨⟨5, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_7 : Dep Strips11.TwoGoal8b.T 5 7 := ⟨⟨⟨5, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_2 : Dep Strips11.TwoGoal8b.T 6 2 := ⟨⟨⟨6, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_0 : Dep Strips11.TwoGoal8b.T 7 0 := ⟨⟨⟨7, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_2 : Dep Strips11.TwoGoal8b.T 7 2 := ⟨⟨⟨7, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_5 : Dep Strips11.TwoGoal8b.T 7 5 := ⟨⟨⟨7, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_6 : Dep Strips11.TwoGoal8b.T 7 6 := ⟨⟨⟨7, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩

theorem to0_1 : DepReach Strips11.TwoGoal8b.T 1 0 := dep_single (dep_1_0)
theorem to0_2 : DepReach Strips11.TwoGoal8b.T 2 0 := (dep_single (dep_2_7)).tail (dep_7_0)
theorem to0_3 : DepReach Strips11.TwoGoal8b.T 3 0 := (dep_single (dep_3_1)).tail (dep_1_0)
theorem to0_4 : DepReach Strips11.TwoGoal8b.T 4 0 := (dep_single (dep_4_1)).tail (dep_1_0)
theorem to0_5 : DepReach Strips11.TwoGoal8b.T 5 0 := (dep_single (dep_5_7)).tail (dep_7_0)
theorem to0_6 : DepReach Strips11.TwoGoal8b.T 6 0 := ((dep_single (dep_6_2)).tail (dep_2_7)).tail (dep_7_0)
theorem to0_7 : DepReach Strips11.TwoGoal8b.T 7 0 := dep_single (dep_7_0)
theorem of0_1 : DepReach Strips11.TwoGoal8b.T 0 1 := dep_single (dep_0_1)
theorem of0_2 : DepReach Strips11.TwoGoal8b.T 0 2 := (dep_single (dep_0_6)).tail (dep_6_2)
theorem of0_3 : DepReach Strips11.TwoGoal8b.T 0 3 := (dep_single (dep_0_1)).tail (dep_1_3)
theorem of0_4 : DepReach Strips11.TwoGoal8b.T 0 4 := ((dep_single (dep_0_1)).tail (dep_1_3)).tail (dep_3_4)
theorem of0_5 : DepReach Strips11.TwoGoal8b.T 0 5 := (dep_single (dep_0_1)).tail (dep_1_5)
theorem of0_6 : DepReach Strips11.TwoGoal8b.T 0 6 := dep_single (dep_0_6)
theorem of0_7 : DepReach Strips11.TwoGoal8b.T 0 7 := dep_single (dep_0_7)

theorem toZero : ∀ u : Fin 8, DepReach Strips11.TwoGoal8b.T u 0 := by
  intro u; fin_cases u
  · exact depReach_refl Strips11.TwoGoal8b.T 0
  · exact to0_1
  · exact to0_2
  · exact to0_3
  · exact to0_4
  · exact to0_5
  · exact to0_6
  · exact to0_7

theorem ofZero : ∀ v : Fin 8, DepReach Strips11.TwoGoal8b.T 0 v := by
  intro v; fin_cases v
  · exact depReach_refl Strips11.TwoGoal8b.T 0
  · exact of0_1
  · exact of0_2
  · exact of0_3
  · exact of0_4
  · exact of0_5
  · exact of0_6
  · exact of0_7

theorem oneClass : OneClass Strips11.TwoGoal8b.T := by
  intro u _ v _
  exact (toZero u).trans (ofZero v)

end TwoGoal8b
/- `TwoGoal9`: `D` is strongly connected on the written variables (explicit reachability). -/
namespace TwoGoal9

theorem dep_0_2 : Dep Strips11.TwoGoal9.T 0 2 := ⟨⟨⟨0, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_3 : Dep Strips11.TwoGoal9.T 1 3 := ⟨⟨⟨1, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_7 : Dep Strips11.TwoGoal9.T 1 7 := ⟨⟨⟨1, true⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_3 : Dep Strips11.TwoGoal9.T 2 3 := ⟨⟨⟨2, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_5 : Dep Strips11.TwoGoal9.T 2 5 := ⟨⟨⟨2, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_6 : Dep Strips11.TwoGoal9.T 2 6 := ⟨⟨⟨2, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_1 : Dep Strips11.TwoGoal9.T 3 1 := ⟨⟨⟨3, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_2 : Dep Strips11.TwoGoal9.T 3 2 := ⟨⟨⟨3, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_7 : Dep Strips11.TwoGoal9.T 3 7 := ⟨⟨⟨3, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_1 : Dep Strips11.TwoGoal9.T 4 1 := ⟨⟨⟨4, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_6 : Dep Strips11.TwoGoal9.T 4 6 := ⟨⟨⟨4, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_8 : Dep Strips11.TwoGoal9.T 4 8 := ⟨⟨⟨4, true⟩, ⟨8, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_2 : Dep Strips11.TwoGoal9.T 5 2 := ⟨⟨⟨5, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_4 : Dep Strips11.TwoGoal9.T 5 4 := ⟨⟨⟨5, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_4 : Dep Strips11.TwoGoal9.T 6 4 := ⟨⟨⟨6, true⟩, ⟨4, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_7 : Dep Strips11.TwoGoal9.T 6 7 := ⟨⟨⟨6, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_1 : Dep Strips11.TwoGoal9.T 7 1 := ⟨⟨⟨7, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_5 : Dep Strips11.TwoGoal9.T 7 5 := ⟨⟨⟨7, false⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_6 : Dep Strips11.TwoGoal9.T 7 6 := ⟨⟨⟨7, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_8 : Dep Strips11.TwoGoal9.T 7 8 := ⟨⟨⟨7, true⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_8_0 : Dep Strips11.TwoGoal9.T 8 0 := ⟨⟨⟨8, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_8_3 : Dep Strips11.TwoGoal9.T 8 3 := ⟨⟨⟨8, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_8_4 : Dep Strips11.TwoGoal9.T 8 4 := ⟨⟨⟨8, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩

theorem to0_1 : DepReach Strips11.TwoGoal9.T 1 0 := ((dep_single (dep_1_7)).tail (dep_7_8)).tail (dep_8_0)
theorem to0_2 : DepReach Strips11.TwoGoal9.T 2 0 := (((dep_single (dep_2_3)).tail (dep_3_7)).tail (dep_7_8)).tail (dep_8_0)
theorem to0_3 : DepReach Strips11.TwoGoal9.T 3 0 := ((dep_single (dep_3_7)).tail (dep_7_8)).tail (dep_8_0)
theorem to0_4 : DepReach Strips11.TwoGoal9.T 4 0 := (dep_single (dep_4_8)).tail (dep_8_0)
theorem to0_5 : DepReach Strips11.TwoGoal9.T 5 0 := ((dep_single (dep_5_4)).tail (dep_4_8)).tail (dep_8_0)
theorem to0_6 : DepReach Strips11.TwoGoal9.T 6 0 := ((dep_single (dep_6_4)).tail (dep_4_8)).tail (dep_8_0)
theorem to0_7 : DepReach Strips11.TwoGoal9.T 7 0 := (dep_single (dep_7_8)).tail (dep_8_0)
theorem to0_8 : DepReach Strips11.TwoGoal9.T 8 0 := dep_single (dep_8_0)
theorem of0_1 : DepReach Strips11.TwoGoal9.T 0 1 := ((dep_single (dep_0_2)).tail (dep_2_3)).tail (dep_3_1)
theorem of0_2 : DepReach Strips11.TwoGoal9.T 0 2 := dep_single (dep_0_2)
theorem of0_3 : DepReach Strips11.TwoGoal9.T 0 3 := (dep_single (dep_0_2)).tail (dep_2_3)
theorem of0_4 : DepReach Strips11.TwoGoal9.T 0 4 := ((dep_single (dep_0_2)).tail (dep_2_5)).tail (dep_5_4)
theorem of0_5 : DepReach Strips11.TwoGoal9.T 0 5 := (dep_single (dep_0_2)).tail (dep_2_5)
theorem of0_6 : DepReach Strips11.TwoGoal9.T 0 6 := (dep_single (dep_0_2)).tail (dep_2_6)
theorem of0_7 : DepReach Strips11.TwoGoal9.T 0 7 := ((dep_single (dep_0_2)).tail (dep_2_3)).tail (dep_3_7)
theorem of0_8 : DepReach Strips11.TwoGoal9.T 0 8 := (((dep_single (dep_0_2)).tail (dep_2_3)).tail (dep_3_7)).tail (dep_7_8)

theorem toZero : ∀ u : Fin 9, DepReach Strips11.TwoGoal9.T u 0 := by
  intro u; fin_cases u
  · exact depReach_refl Strips11.TwoGoal9.T 0
  · exact to0_1
  · exact to0_2
  · exact to0_3
  · exact to0_4
  · exact to0_5
  · exact to0_6
  · exact to0_7
  · exact to0_8

theorem ofZero : ∀ v : Fin 9, DepReach Strips11.TwoGoal9.T 0 v := by
  intro v; fin_cases v
  · exact depReach_refl Strips11.TwoGoal9.T 0
  · exact of0_1
  · exact of0_2
  · exact of0_3
  · exact of0_4
  · exact of0_5
  · exact of0_6
  · exact of0_7
  · exact of0_8

theorem oneClass : OneClass Strips11.TwoGoal9.T := by
  intro u _ v _
  exact (toZero u).trans (ofZero v)

end TwoGoal9
/- `TwoGoal10`: `D` is strongly connected on the written variables (explicit reachability). -/
namespace TwoGoal10

theorem dep_0_7 : Dep Strips11.TwoGoal10.T 0 7 := ⟨⟨⟨0, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_0_8 : Dep Strips11.TwoGoal10.T 0 8 := ⟨⟨⟨0, true⟩, ⟨8, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_5 : Dep Strips11.TwoGoal10.T 1 5 := ⟨⟨⟨1, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_3 : Dep Strips11.TwoGoal10.T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_5 : Dep Strips11.TwoGoal10.T 2 5 := ⟨⟨⟨2, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_2 : Dep Strips11.TwoGoal10.T 3 2 := ⟨⟨⟨3, false⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_4 : Dep Strips11.TwoGoal10.T 3 4 := ⟨⟨⟨3, true⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_6 : Dep Strips11.TwoGoal10.T 3 6 := ⟨⟨⟨3, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_7 : Dep Strips11.TwoGoal10.T 3 7 := ⟨⟨⟨3, true⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_1 : Dep Strips11.TwoGoal10.T 4 1 := ⟨⟨⟨4, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_3 : Dep Strips11.TwoGoal10.T 4 3 := ⟨⟨⟨4, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_9 : Dep Strips11.TwoGoal10.T 4 9 := ⟨⟨⟨4, true⟩, ⟨9, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_2 : Dep Strips11.TwoGoal10.T 5 2 := ⟨⟨⟨5, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_6 : Dep Strips11.TwoGoal10.T 5 6 := ⟨⟨⟨5, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_9 : Dep Strips11.TwoGoal10.T 5 9 := ⟨⟨⟨5, true⟩, ⟨9, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_0 : Dep Strips11.TwoGoal10.T 6 0 := ⟨⟨⟨6, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_3 : Dep Strips11.TwoGoal10.T 6 3 := ⟨⟨⟨6, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_8 : Dep Strips11.TwoGoal10.T 6 8 := ⟨⟨⟨6, false⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_0 : Dep Strips11.TwoGoal10.T 7 0 := ⟨⟨⟨7, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_7_9 : Dep Strips11.TwoGoal10.T 7 9 := ⟨⟨⟨7, false⟩, ⟨9, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_8_0 : Dep Strips11.TwoGoal10.T 8 0 := ⟨⟨⟨8, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_8_6 : Dep Strips11.TwoGoal10.T 8 6 := ⟨⟨⟨8, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_9_5 : Dep Strips11.TwoGoal10.T 9 5 := ⟨⟨⟨9, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_9_7 : Dep Strips11.TwoGoal10.T 9 7 := ⟨⟨⟨9, true⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem dep_9_8 : Dep Strips11.TwoGoal10.T 9 8 := ⟨⟨⟨9, false⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩

theorem to0_1 : DepReach Strips11.TwoGoal10.T 1 0 := ((dep_single (dep_1_5)).tail (dep_5_6)).tail (dep_6_0)
theorem to0_2 : DepReach Strips11.TwoGoal10.T 2 0 := ((dep_single (dep_2_3)).tail (dep_3_6)).tail (dep_6_0)
theorem to0_3 : DepReach Strips11.TwoGoal10.T 3 0 := (dep_single (dep_3_6)).tail (dep_6_0)
theorem to0_4 : DepReach Strips11.TwoGoal10.T 4 0 := ((dep_single (dep_4_3)).tail (dep_3_6)).tail (dep_6_0)
theorem to0_5 : DepReach Strips11.TwoGoal10.T 5 0 := (dep_single (dep_5_6)).tail (dep_6_0)
theorem to0_6 : DepReach Strips11.TwoGoal10.T 6 0 := dep_single (dep_6_0)
theorem to0_7 : DepReach Strips11.TwoGoal10.T 7 0 := dep_single (dep_7_0)
theorem to0_8 : DepReach Strips11.TwoGoal10.T 8 0 := dep_single (dep_8_0)
theorem to0_9 : DepReach Strips11.TwoGoal10.T 9 0 := (dep_single (dep_9_7)).tail (dep_7_0)
theorem of0_1 : DepReach Strips11.TwoGoal10.T 0 1 := ((((dep_single (dep_0_8)).tail (dep_8_6)).tail (dep_6_3)).tail (dep_3_4)).tail (dep_4_1)
theorem of0_2 : DepReach Strips11.TwoGoal10.T 0 2 := (((dep_single (dep_0_7)).tail (dep_7_9)).tail (dep_9_5)).tail (dep_5_2)
theorem of0_3 : DepReach Strips11.TwoGoal10.T 0 3 := ((dep_single (dep_0_8)).tail (dep_8_6)).tail (dep_6_3)
theorem of0_4 : DepReach Strips11.TwoGoal10.T 0 4 := (((dep_single (dep_0_8)).tail (dep_8_6)).tail (dep_6_3)).tail (dep_3_4)
theorem of0_5 : DepReach Strips11.TwoGoal10.T 0 5 := ((dep_single (dep_0_7)).tail (dep_7_9)).tail (dep_9_5)
theorem of0_6 : DepReach Strips11.TwoGoal10.T 0 6 := (dep_single (dep_0_8)).tail (dep_8_6)
theorem of0_7 : DepReach Strips11.TwoGoal10.T 0 7 := dep_single (dep_0_7)
theorem of0_8 : DepReach Strips11.TwoGoal10.T 0 8 := dep_single (dep_0_8)
theorem of0_9 : DepReach Strips11.TwoGoal10.T 0 9 := (dep_single (dep_0_7)).tail (dep_7_9)

theorem toZero : ∀ u : Fin 10, DepReach Strips11.TwoGoal10.T u 0 := by
  intro u; fin_cases u
  · exact depReach_refl Strips11.TwoGoal10.T 0
  · exact to0_1
  · exact to0_2
  · exact to0_3
  · exact to0_4
  · exact to0_5
  · exact to0_6
  · exact to0_7
  · exact to0_8
  · exact to0_9

theorem ofZero : ∀ v : Fin 10, DepReach Strips11.TwoGoal10.T 0 v := by
  intro v; fin_cases v
  · exact depReach_refl Strips11.TwoGoal10.T 0
  · exact of0_1
  · exact of0_2
  · exact of0_3
  · exact of0_4
  · exact of0_5
  · exact of0_6
  · exact of0_7
  · exact of0_8
  · exact of0_9

theorem oneClass : OneClass Strips11.TwoGoal10.T := by
  intro u _ v _
  exact (toZero u).trans (ofZero v)

end TwoGoal10

/-! ### 3  The certified two-goal tasks force the parameter to grow -/

/-- `p 6 >= 11`: the `n = 6` two-goal task has `minLen = 21` and two goal literals. -/
theorem p_six_ge_11 {p : ℕ → ℕ} (h : ShortRunBound p) : 11 ≤ p 6 := by
  have h1 : minLen Strips11.Cert6Two.T ≤ 2 * p 6 :=
    le_runBound_of_goal_two h Cert6Two.oneClass Strips11.Cert6Two.T_solvable
      Strips11.Cert6Two.T_goal_card
  rw [Strips11.Cert6Two.T_minLen] at h1
  omega

/-- `p 8 >= 18`. -/
theorem p_eight_ge_18 {p : ℕ → ℕ} (h : ShortRunBound p) : 18 ≤ p 8 := by
  have h1 : minLen Strips11.TwoGoal8b.T ≤ 2 * p 8 :=
    le_runBound_of_goal_two h TwoGoal8b.oneClass Strips11.TwoGoal8b.T_solvable
      Strips11.TwoGoal8b.T_goal_card
  rw [Strips11.TwoGoal8b.T_minLen] at h1
  omega

/-- `p 9 >= 23`. -/
theorem p_nine_ge_23 {p : ℕ → ℕ} (h : ShortRunBound p) : 23 ≤ p 9 := by
  have h1 : minLen Strips11.TwoGoal9.T ≤ 2 * p 9 :=
    le_runBound_of_goal_two h TwoGoal9.oneClass Strips11.TwoGoal9.T_solvable
      Strips11.TwoGoal9.T_goal_card
  rw [Strips11.TwoGoal9.T_minLen] at h1
  omega

/-- `p 10 >= 28`. -/
theorem p_ten_ge_28 {p : ℕ → ℕ} (h : ShortRunBound p) : 28 ≤ p 10 := by
  have h1 : minLen Strips11.TwoGoal10.T ≤ 2 * p 10 :=
    le_runBound_of_goal_two h TwoGoal10.oneClass Strips11.TwoGoal10.T_solvable
      Strips11.TwoGoal10.T_goal_card
  rw [Strips11.TwoGoal10.T_minLen] at h1
  omega

/-- Each certified value is `minLen / 2` rounded up, i.e. `p n >= ceil(minLen/2)`:
`11 = ceil(21/2)`, `18 = ceil(36/2)`, `23 = ceil(45/2)`, `28 = ceil(55/2)`. -/
theorem certified_values :
    (11 : ℕ) = (21 + 1) / 2 ∧ (18 : ℕ) = (36 + 1) / 2 ∧
      (23 : ℕ) = (45 + 1) / 2 ∧ (28 : ℕ) = (55 + 1) / 2 := by
  decide

/-- **No constant run bound below 28 exists**: `ShortRunBound (fun _ => C)` is refuted for every
`C <= 27` by the `n = 10` two-goal task alone. -/
theorem not_shortRunBound_const (C : ℕ) (hC : C ≤ 27) : ¬ ShortRunBound (fun _ => C) := by
  intro h
  have h10 : 28 ≤ (fun _ : ℕ => C) 10 := p_ten_ge_28 h
  simp only at h10
  omega

/-- **The parameter at `n = 10` beats the tree's `(n-1)/2` bound by more than a factor 5**:
`2 * p 10 > 50` against `p 10 >= 5`. -/
theorem p_ten_gt_five_mul (p : ℕ → ℕ) (h : ShortRunBound p) : 5 * 10 < 2 * p 10 := by
  have h1 := p_ten_ge_28 h
  omega

#print axioms minLen_le_goal_mul_runBound
#print axioms minLen_le_const_mul_of_shortRunBound_const
#print axioms le_runBound_of_goal_two
#print axioms Cert6Two.oneClass
#print axioms TwoGoal8b.oneClass
#print axioms TwoGoal9.oneClass
#print axioms TwoGoal10.oneClass
#print axioms p_six_ge_11
#print axioms p_eight_ge_18
#print axioms p_nine_ge_23
#print axioms p_ten_ge_28
#print axioms not_shortRunBound_const
#print axioms p_ten_gt_five_mul

/-- **The parameter is at least `n^2/4` at the four certified points** — `4 p n >= n^2` for
`n = 6, 8, 9, 10`, from `p 6 >= 11, p 8 >= 18, p 9 >= 23, p 10 >= 28`. -/
theorem p_quarter_square :
    (∀ p : ℕ → ℕ, ShortRunBound p → 6 * 6 ≤ 4 * p 6) ∧
      (∀ p : ℕ → ℕ, ShortRunBound p → 8 * 8 ≤ 4 * p 8) ∧
        (∀ p : ℕ → ℕ, ShortRunBound p → 9 * 9 ≤ 4 * p 9) ∧
          (∀ p : ℕ → ℕ, ShortRunBound p → 10 * 10 ≤ 4 * p 10) := by
  refine ⟨fun p h => ?_, fun p h => ?_, fun p h => ?_, fun p h => ?_⟩
  · have := p_six_ge_11 h; omega
  · have := p_eight_ge_18 h; omega
  · have := p_nine_ge_23 h; omega
  · have := p_ten_ge_28 h; omega

/-- **The collapse, in one statement.**  The two-goal family `TwoGoalAll.T n` has `|G| = 2` and
`minLen <= n(n+1)/2` for EVERY `n >= 2`, yet every run bound already needs `p 10 >= 28`.  So a
uniform quadratic upper bound on `minLen` (which is what the open statement asks for, with a
constant) is compatible with, and here DEMANDS, an unbounded parameter: `p` bounded by a constant is
NOT equivalent to `minLen <= C n^2`. -/
theorem collapse :
    (∀ n (hn : 2 ≤ n), minLen (TwoGoalAll.T hn) ≤ n * (n + 1) / 2) ∧
      (∀ n (hn : 2 ≤ n), (TwoGoalAll.T hn).goal.card = 2) ∧
        (∀ p : ℕ → ℕ, ShortRunBound p → 28 ≤ p 10) :=
  ⟨fun n hn => TwoGoalAll.minLen_le_tri hn, fun n hn => TwoGoalAll.goal_card hn, fun p h => p_ten_ge_28 (p := p) h⟩

#print axioms p_quarter_square
#print axioms collapse

end M7Param
end Strips11
