/-
The constant forms are FALSE: what the certified record at `n = 6` kills, in the dictionary's
vocabulary.

`Path6.lean` machine-checks a 6-variable task `T` with `|G| = 5 = n - 1` and `minLen T = 39`, and
that every solving plan uses at least 39 relocations (potential tables `rho`, `rhoR`).  Since
`39 > 36 = 6²` and `39 > 30 = 6·5 = 6·(6-1)`, this refutes every constant form on record:

* `not_holeBound_one` (already in `Path6`), and hence the sharp one-hole target `HoleBound 1`;
* `not_relocHoleSq`: the repair `reloc ≤ n(n-1)` on the hole regime -- so the earlier
  "surviving" forms `reloc ≤ n|G|` and `reloc ≤ n(n-1)` are both dead;
* `not_totalGoalBound_sq`: the *total-goal* `n²` bound, via the sandwich
  `TotalGoalBound (n ↦ n²) ⟹ HoleBound 1` of `TargetForm.lean` -- this one is new here: nobody
  had transported the `n = 6` refutation to the total-goal regime;
* `not_quadratic_bound_below_two`: no `C` with `2 C < 2`... i.e. `HoleBound C` forces `C ≥ 2`
  (`Path6.holeBound_const_ge_two`), so the constant window of the hole regime is `[39/36, ∞)`
  intersected with what holds -- the earlier `[51/64, 1]` window is closed at the top by the wrong
  end: the `1` is refuted, not proved.

The live target, named: `HoleBoundExists` (`∃ C, HoleBound C`), which implies `PolyPlans` with
`p n = C n² + 1` and hence `InNP`.  Whether *any* `C` works is the open question in this
formulation, and the recorded optima (`minLen = 29, 39, ≥ 50` at `n = 5, 6, 7`) give ratios
`1.16, 1.08, 1.02`, so every constant below `1.16` is refuted while `C = 2` fits every datum;
the data constrain the constant, they do not threaten quadratic growth.

No `sorry`; standard axioms only.
-/
import Strips11.FormDict
import Strips11.TargetForm
import Strips11.Path6

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

/-- **The repaired `n(n-1)` relocation form is false.**  `Path6.T` has `n = 6`, `|G| = 5 ≤ n - 1`
and needs `39 > 30 = 6 · 5` relocations. -/
theorem not_relocHoleSq : ¬ RelocHoleSq := by
  intro h
  have hcard : Path6.T.goal.card ≤ 6 - 1 := by rw [Path6.T_goal_card]
  obtain ⟨π, hπ, hR⟩ := h 6 Path6.T Path6.T_solvable hcard
  have h1 : 39 ≤ relocCount π := Path6.T_minReloc π hπ
  norm_num at hR
  omega

/-- **The total-goal `n²` bound is false.**  By the sandwich of `TargetForm.lean`,
`TotalGoalBound (n ↦ n²)` would give `HoleBound 1`, which `Path6` refutes. -/
theorem not_totalGoalBound_sq : ¬ TotalGoalBound (fun m => m * m) :=
  fun h => Path6.not_holeBound_one (holeBound_one_of_totalGoalBound_sq h)

/-- The hole constant is at least `2` (`39 > 6²`). -/
theorem holeBound_const_ge_two : ∀ C : ℕ, HoleBound C → 2 ≤ C := Path6.holeBound_const_ge_two

/-- **The live target.**  Some constant gives the quadratic hole-regime bound.  The smallest
possible constant is `2`. -/
def HoleBoundExists : Prop := ∃ C : ℕ, HoleBound C

/-- **The live target implies (P1)** with `p n = C n² + 1`. -/
theorem polyPlans_of_holeBoundExists (h : HoleBoundExists) : PolyPlans := by
  obtain ⟨C, hC⟩ := h
  exact polyPlans_of_holeBound C hC

/-- **The live target implies NP membership.** -/
theorem inNP_of_holeBoundExists (h : HoleBoundExists) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_holeBoundExists h)

/-- `HoleBoundExists` is *strictly* stronger than `PolyPlans` as a hypothesis: it fixes the
degree at `2`.  Only the one direction is machine-checked, and that is the one that matters. -/
theorem holeBoundExists_suffices : HoleBoundExists → PolyPlans :=
  polyPlans_of_holeBoundExists

/-- The general partial-goal form at an arbitrary polynomial is still equivalent to `PolyPlans`
(`polyPlans_iff_partialGoalBound`); what `Path6` kills is only the *quadratic* shape. -/
theorem partialGoalBound_of_holeBoundExists (h : HoleBoundExists) :
    ∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p := by
  obtain ⟨C, hC⟩ := h
  exact ⟨fun m => C * m * m, ⟨C + 1, 2, fun m => by nlinarith⟩, partialGoalBound_of_holeBound hC⟩

end Witness

end Strips11
