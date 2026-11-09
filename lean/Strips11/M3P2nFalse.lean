/-
  **`P2n` IS FALSE — machine-checked, at `n = 8`**  (swarm smw9u7ohw, member m3, direction d6).

  The round's brief states

      P2n :  in every shortest plan of every solvable n-variable task, every variable is
             written at most `2n` times,

  and claims it is "consistent with every value the project has", with the attained profile ladder
  `2, 3, 5, 7, 10` at `n = 2..6`.  That ladder is a list of values ATTAINED by the record's
  long-path extremal instances (`N5`, `Path6`, `Path7`), not of MAXIMA: addendum 286's own table
  prints "`>= 7` (`N5`)" and "`10` (`Path6`)" beside the upper bounds `15` and `31`.  The maximum is
  carried by a different shape of task — the hub (`Record52`, `W = 4n - 13` per `Rounds`' `wmax.c`)
  — and it crosses `2n` at `n = 8`:

      Record52.T  :  Task (Fin 8),  |G| = 7,  minLen = 52        (`Record52.T_minLen`)
      Record52.plan  :  Solves,  length = 52 = minLen             (`plan_solves`, `plan_len`)
      M5Quad.T_writes_four_ge  :  EVERY solving plan writes variable `4` at least `19` times
      M5Quad.plan_writes_four  :  the certified shortest plan writes it exactly `19` times

  and `19 > 16 = 2 * 8`.  So the conjecture fails on an instance that is already in the tree; what
  is new here is the statement and the consequence for the round's target.

  ---------------------------------------------------------------------------------------------
  WHAT SURVIVES, and it is the thing to work on:

  * the CONSTANT: `profile_const_ge_three` below — any bound `wcnt pi v <= C n` valid for shortest
    plans of all solvable tasks forces `3 <= C`.  So `2n^2` is not available by this route; the
    tree's `M5Quad.quadWrites_const_ge_three` is the corresponding statement for the (weaker,
    existential) `Rounds.QuadWrites C`, and this file derives it from the profile form.
  * the FORM: `FlipProfile.polyPlans_iff_profile` needs `SOME shortest plan` with a small profile,
    not every one; `FlipProfile.profile_imp_length` then turns it into a length bound.
  * the CEILING is not the obstruction: `FlipProfile.two_mul_wcnt_le` gives `wcnt <= (|pi|+1)/2 = 26`
    at `n = 8`, against the forced `19`; the exponential ceiling `2^(n-1)` is far away.

  Axioms: `propext, Classical.choice, Quot.sound`; no `sorry`.
-/
import Strips11.QuadWrites2
import Strips11.FlipProfile

set_option maxRecDepth 1000000

namespace Strips11
namespace M3P2n

open Strips11.M2Delta (wcnt)
open Strips11.Witness (minLen minLen_spec)

/-! ### §1  The conjecture, as the brief states it -/

/-- **`P2n`, the round's conjecture**: in every shortest plan of every solvable `n`-variable task
every variable is written at most `2n` times.  Refuted by `not_P2n` below. -/
def P2n : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
    T.Solves π → π.length = minLen T → wcnt π v ≤ 2 * n

/-! ### §2  `wcnt` and `Rounds.writesOf` are the same function -/

/-- `M2Delta.wcnt pi v` and `Rounds.writesOf v pi` are the same definition (argument order only). -/
theorem wcnt_eq_writesOf {n : ℕ} (π : List (Action (Fin n))) (v : Fin n) :
    wcnt π v = Rounds.writesOf v π := rfl

/-! ### §3  The witness instance: `Record52` at `n = 8` -/

/-- The certified shortest plan of `Record52.T` writes variable `4` exactly `19 = 4 * 8 - 13` times. -/
theorem record52_plan_profile : wcnt Record52.plan (4 : Fin 8) = 19 := by
  rw [wcnt_eq_writesOf]
  exact M5Quad.plan_writes_four

/-- The certified plan is a SHORTEST plan: `|plan| = 52 = minLen`. -/
theorem record52_plan_shortest : Record52.plan.length = minLen Record52.T := by
  rw [Record52.plan_len, Record52.T_minLen]

/-- **`P2n` has a false instance at `n = 8`.**  `19 > 16 = 2 * 8`. -/
theorem P2n_fails :
    ∃ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
      T.Solves π ∧ π.length = minLen T ∧ 2 * n < wcnt π v := by
  refine ⟨8, Record52.T, Record52.plan, 4, Record52.plan_solves, record52_plan_shortest, ?_⟩
  rw [record52_plan_profile]
  norm_num

/-- **`P2n` IS FALSE.** -/
theorem not_P2n : ¬ P2n := by
  intro h
  obtain ⟨n, T, π, v, hs, hl, hlt⟩ := P2n_fails
  exact absurd (h n T π v hs hl) (by omega)

/-- **Even the `∀`-plan form fails**: at `Record52.T` EVERY solving plan writes variable `4` at
least `19 > 2 * 8` times.  So no choosing of a clever plan rescues the constant `2` at `n = 8`. -/
theorem P2n_fails_every_plan :
    ∃ (n : ℕ) (T : Task (Fin n)) (v : Fin n),
      T.Solvable ∧ ∀ π : List (Action (Fin n)), T.Solves π → 2 * n < wcnt π v := by
  refine ⟨8, Record52.T, 4, Record52.T_solvable, ?_⟩
  intro π hπ
  have h19 : 19 ≤ Rounds.writesOf 4 π := M5Quad.T_writes_four_ge hπ
  rw [← wcnt_eq_writesOf] at h19
  omega

/-! ### §4  The corrected constant: it cannot be below `3` -/

/-- **No profile constant below `3` can work.**  If every shortest plan of every solvable
`n`-variable task writes each variable at most `C * n` times, then `3 <= C`.  (At `n = 8` the
witness forces `19 <= 8 C`.)  This is the profile-form counterpart of the tree's
`M5Quad.quadWrites_const_ge_three`, and it is what retires the round's `2n^2` target. -/
theorem profile_const_ge_three (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
      T.Solves π → π.length = minLen T → wcnt π v ≤ C * n) : 3 ≤ C := by
  refine M5Quad.quadWrites_const_ge_three C ?_
  intro n T hT
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  exact ⟨π, hπ, fun v => by
    rw [← wcnt_eq_writesOf]
    exact h n T π v hπ hlen⟩

/-- The same for the WEAK form of the profile bound, taken over SOME shortest plan — the form that
`FlipProfile.polyPlans_iff_profile` actually needs.  It still forces `3 <= C`. -/
theorem profile_const_ge_three' (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ v : Fin n, wcnt π v ≤ C * n) : 3 ≤ C := by
  refine M5Quad.quadWrites_const_ge_three C ?_
  intro n T hT
  obtain ⟨π, hπ, -, hw⟩ := h n T hT
  exact ⟨π, hπ, fun v => by rw [← wcnt_eq_writesOf]; exact hw v⟩

/-! ### §5  Calibration: where the certified profiles sit -/

/-- The record's certified profile maxima at `n = 6, 7, 8`: `10` (`Path6`), `10` (`Path7`),
`19` (`Record52`).  The first two are below `2n`, the third is above it: **`n = 8` is the first
size at which the conjecture is refuted by a certified instance.** -/
theorem certified_profile_ladder :
    (∀ v : Fin 6, wcnt Path6.plan v ≤ 10) ∧ (∃ v : Fin 6, wcnt Path6.plan v = 10) ∧
    (∀ v : Fin 7, wcnt Path7.plan v ≤ 10) ∧ (∃ v : Fin 7, wcnt Path7.plan v = 10) ∧
    (∀ v : Fin 8, wcnt Record52.plan v ≤ 19) ∧ (∃ v : Fin 8, wcnt Record52.plan v = 19) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FlipProfile.Path6_profile.1
  · exact FlipProfile.Path6_profile.2.1
  · exact FlipProfile.Path7_profile.1
  · exact FlipProfile.Path7_profile.2.1
  · intro v
    rw [wcnt_eq_writesOf]
    exact M5Quad.plan_writes_le_nineteen v
  · exact ⟨4, record52_plan_profile⟩

#check @P2n
#check @not_P2n
#check @P2n_fails
#check @P2n_fails_every_plan
#check @profile_const_ge_three
#check @certified_profile_ladder
#check @FlipProfile.polyPlans_iff_profile
#check @FlipProfile.two_mul_wcnt_le
#check @M5Quad.quadWrites_const_ge_three

#print axioms wcnt_eq_writesOf
#print axioms record52_plan_profile
#print axioms record52_plan_shortest
#print axioms P2n_fails
#print axioms not_P2n
#print axioms P2n_fails_every_plan
#print axioms profile_const_ge_three
#print axioms profile_const_ge_three'
#print axioms certified_profile_ladder

end M3P2n
end Strips11
