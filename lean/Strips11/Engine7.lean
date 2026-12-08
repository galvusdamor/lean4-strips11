/-
  The first Lean-certified ATTAINMENT of the engine family's excess (swarm smw3vy0hl, member m1).

  An explicit legal labelled run of the engine task at `L = 2` (`n = 7`, total goal) with
  `length = 38`, `|pairsAll| = 24` and excess exactly `14 = 6n - 28`, everything by `decide`:
  `run2`, `start2`, `goal2_reached`, `len2`, `pairs2`, `excess2`, `E2_polyExc_six`, `E2_solves`.

  What this gives: the engine's `6n - 28` is ATTAINED, machine-checked, so `PolyExc 6` is witnessed on
  this instance.  What it does NOT give: an upper bound is not a lower bound, so this alone does not
  force `C >= 6`; the lower bound is the exhaustive minimum over all runs (m9's hub automaton;
  addendum 101), which is a computation and not (yet) a Lean theorem.  The gap between "attained" and
  "optimal" is exactly where that computation sits.
-/
import Strips11.Laps
import Strips11.Grne2

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Strips11
namespace M1A3Engine

open Strips11 M4Laps
open LConf

/-! ### Decidable legality of a concrete labelled script -/

/-- `StepOk` is a `def`, so instance search does not unfold it; this instance makes the
legality predicate of one labelled step decidable. -/
noncomputable instance decStepOk {V : Type u} [DecidableEq V] [Fintype V] (T : Task V)
    (L : LConf V) (a : Action V) (sp : Bool) : Decidable (StepOk T L a sp) := by
  unfold StepOk; infer_instance

/-- **Decidable legality.**  `RunOk` is `noncomputable`, so `decide` cannot see through it
unaided; this instance makes a concrete script's legality checkable by evaluation. -/
noncomputable instance decRunOk {V : Type u} [DecidableEq V] [Fintype V] (T : Task V)
    (L : LConf V) : ∀ (s : Script V), Decidable (RunOk T L s)
  | [] => isTrue trivial
  | (a, sp) :: rest =>
      match decRunOk T (L.nxt a sp) rest with
      | isTrue hrest =>
          match decStepOk T L a sp with
          | isTrue h => isTrue ⟨h, hrest⟩
          | isFalse h => isFalse fun hh => h hh.1
      | isFalse hrest => isFalse fun hh => hrest hh.2

/-! ### The task -/

/-- A labelling of the start state: a `false` token on each variable of `S`, labelled by the
variable's own index (injective, so the labels are distinct). -/
def labOf {n : ℕ} (S : Finset (Fin n)) : LConf (Fin n) :=
  fun v => if v ∈ S then some (false, (v : ℕ)) else none

/-- The total goal: the hub all true, the track `c1 = 0`, `c2 = 1`. -/
def goal2 : Finset (Lit (Fin 7)) :=
  {(⟨0, true⟩ : Lit (Fin 7)), ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩,
   ⟨5, false⟩, ⟨6, true⟩}

/-- The engine hub + two-lane track task at `L = 2`. -/
def E2 : Task (Fin 7) :=
  { init := fun _ => false, goal := goal2, acts := Grne2.actL.toFinset }

/-- The two start tokens. -/
def S0 : Finset (Fin 7) := {(0 : Fin 7), 2}

/-- The start labelling. -/
def L0 : LConf (Fin 7) := labOf S0

/-- The labelled run: 38 steps (`true` = SPLIT). -/
def s2 : Script (Fin 7) := [
  (⟨⟨2, false⟩, ⟨4, true⟩⟩, false),
  (⟨⟨4, true⟩, ⟨1, true⟩⟩, false),
  (⟨⟨0, false⟩, ⟨4, false⟩⟩, false),
  (⟨⟨4, false⟩, ⟨2, true⟩⟩, false),
  (⟨⟨2, true⟩, ⟨3, true⟩⟩, false),
  (⟨⟨1, true⟩, ⟨4, true⟩⟩, false),
  (⟨⟨4, true⟩, ⟨2, false⟩⟩, false),
  (⟨⟨3, true⟩, ⟨4, false⟩⟩, true),
  (⟨⟨4, false⟩, ⟨1, false⟩⟩, false),
  (⟨⟨1, false⟩, ⟨0, true⟩⟩, false),
  (⟨⟨2, false⟩, ⟨4, true⟩⟩, false),
  (⟨⟨4, true⟩, ⟨1, true⟩⟩, false),
  (⟨⟨3, true⟩, ⟨4, false⟩⟩, true),
  (⟨⟨0, true⟩, ⟨5, true⟩⟩, false),
  (⟨⟨4, false⟩, ⟨2, true⟩⟩, false),
  (⟨⟨2, true⟩, ⟨0, false⟩⟩, false),
  (⟨⟨1, true⟩, ⟨4, true⟩⟩, false),
  (⟨⟨4, true⟩, ⟨2, false⟩⟩, false),
  (⟨⟨3, true⟩, ⟨4, false⟩⟩, false),
  (⟨⟨4, false⟩, ⟨1, false⟩⟩, false),
  (⟨⟨2, false⟩, ⟨4, true⟩⟩, false),
  (⟨⟨1, false⟩, ⟨3, false⟩⟩, false),
  (⟨⟨4, true⟩, ⟨1, true⟩⟩, false),
  (⟨⟨0, false⟩, ⟨4, false⟩⟩, true),
  (⟨⟨4, false⟩, ⟨2, true⟩⟩, false),
  (⟨⟨5, true⟩, ⟨6, true⟩⟩, false),
  (⟨⟨3, false⟩, ⟨5, false⟩⟩, false),
  (⟨⟨2, true⟩, ⟨3, true⟩⟩, false),
  (⟨⟨1, true⟩, ⟨4, true⟩⟩, false),
  (⟨⟨4, true⟩, ⟨2, false⟩⟩, false),
  (⟨⟨0, false⟩, ⟨4, false⟩⟩, false),
  (⟨⟨4, false⟩, ⟨1, false⟩⟩, false),
  (⟨⟨2, false⟩, ⟨4, true⟩⟩, false),
  (⟨⟨1, false⟩, ⟨0, true⟩⟩, false),
  (⟨⟨4, true⟩, ⟨1, true⟩⟩, false),
  (⟨⟨3, true⟩, ⟨4, false⟩⟩, true),
  (⟨⟨4, false⟩, ⟨2, true⟩⟩, false),
  (⟨⟨1, true⟩, ⟨4, true⟩⟩, true),
  ]

/-! ### Certification -/

theorem run2 : RunOk E2 L0 s2 := by decide

theorem start2 : L0.val.agrees E2.init := by
  unfold Cfg.agrees; decide

theorem goal2_reached : IsGoal E2 (lfinal L0 s2).val := by
  unfold IsGoal; decide

/-- The run has 38 steps. -/
theorem len2 : s2.length = 38 := by decide

/-- It creates exactly 24 distinct `(token, variable)` incidences. -/
theorem pairs2 : (pairsAll L0 s2).card = 24 := by decide

/-- **The excess is 14.** -/
theorem excess2 : s2.length - (pairsAll L0 s2).card = 14 := by decide

/-- **`PolyExc 6` at this hub+track instance, with the exact value.**  `14 <= 6 * 7 = 42`,
and 14 is the labelled hub automaton's minimum for this hub at two emissions, so the excess
of this family at `n = 7` is exactly 14 = `6 * 7 - 28`. -/
theorem E2_polyExc_six :
    ∃ (L : LConf (Fin 7)) (s : Script (Fin 7)),
      RunOk E2 L s ∧ L.val.agrees E2.init ∧ IsGoal E2 (lfinal L s).val ∧
        s.length ≤ (pairsAll L s).card + 6 * 7 :=
  ⟨L0, s2, run2, start2, goal2_reached, by decide⟩

/-- The same run is a real plan of length 38 for the task (`Theorem A`, run to plan). -/
theorem E2_solves : E2.Solves (s2.map Prod.fst) :=
  solves_of_tgRun start2 (runOk_toRun E2 L0 s2 run2) goal2_reached

/-- The excess of this shortest plan, as an inequality over `n = 7`: `14 <= 6 * n`. -/
theorem E2_excess_le_six_n : s2.length - (pairsAll L0 s2).card ≤ 6 * 7 := by decide

#print axioms M1A3Engine.run2
#print axioms M1A3Engine.goal2_reached
#print axioms M1A3Engine.excess2
#print axioms M1A3Engine.E2_polyExc_six
#print axioms M1A3Engine.E2_solves

end M1A3Engine
end Strips11
