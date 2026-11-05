/-
  Retirement of the "goal configuration as slack" idea, and the exact strength of the excess
  reformulation (swarm smw3u181o, member m4).

  (1) `polyPlans_iff_excessPoly`: a polynomial plan-length bound and a polynomial bound on
      `length - #(distinct (token,variable) incidences)` are the SAME statement (the missing
      direction is trivial since excess <= length).  So the excess programme is a localisation,
      not a weakening of `PolyPlans`.

  (2) `PolyExcSup` relaxes `IsGoal T (lfinal ...)` to "the end configuration holds every goal
      literal".  `polyExcSup_of_polyExc`, `polyPlans_of_polyExcSup` (`p n = n^2 + C n`) and
      `inNP_of_polyExcSup` hold -- but `isGoal_of_holds_of_total`: on a TOTAL goal the relaxed
      condition already forces `IsGoal`, hence `polyExc_iff_polyExcSup_total`.  The total-goal
      regime is WLOG (`polyPlans_iff_totalGoalBound`) and every extremal family in the tree has
      `|goal| = n`, so no relaxation of the goal configuration can lower the constant.  This is
      the machine-checked death of the idea that the goal configuration is slack.

  Companion negative (prose, certified numerically by `final.py`): the SKIPPING regression
  (`backstep`: an action whose effect is absent is skipped, so the run has fewer steps than the
  plan) is NOT monotone in the end configuration -- on Path6's actions with goal
  `{1:1, 2:0, 3:0}`, the end config `{1:1, 2:0, 3:0}` gives excess 15 and `{1:1, 2:0, 3:0, 4:1}`
  gives 19.  That refutes monotonicity for `PolyExcSup`, not for the fixed-action-list statement
  of `HANDOFF` addendum 99, whose runs undo every action.
-/
import Strips11.CountA3
import Strips11.ExcessLocal

namespace Strips11
namespace M4Relax

open Strips11 M4Laps

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### (2a) The plan-from-run theorem with an end configuration that only *holds* the goal -/

/-- **Plan from a run that ends holding the goal literals.**  Neither the end configuration nor
even its token count is pinned: all that is used is `Pf.holds l` for `l ∈ T.goal`.  This is
`TG.solves_of_tgRun` with `IsGoal T Pf` replaced by the weaker `∀ l ∈ T.goal, Pf.holds l`. -/
theorem solves_of_tgRun_holds {T : Task V} {P Pf : Cfg V} {π : List (Action V)}
    (hstart : P.agrees T.init) (hrun : TGRun T P π Pf)
    (hgoal : ∀ l ∈ T.goal, Pf.holds l) : T.Solves π := by
  have main : ∀ {P Pf : Cfg V} {π : List (Action V)}, TGRun T P π Pf →
      ∀ {s : State V}, P.agrees s → T.Valid s π ∧ Pf.agrees (run s π) := by
    intro P Pf π hrun'
    induction hrun' with
    | nil P =>
        intro s hs
        exact ⟨trivial, by simpa [run] using hs⟩
    | @cons P P' Pf a π hstep hrest ih =>
        intro s hs
        cases hstep with
        | move ha hp hfree hP' =>
            have hpre : s.Sat a.pre := hs _ _ hp
            have hag : Cfg.agrees P' (s.set a.eff) := by
              rw [hP']
              exact Cfg.agrees_clear_set P s a hs
            obtain ⟨hv, hag'⟩ := ih (s := step s a) hag
            exact ⟨⟨ha, hpre, hv⟩, by simpa [run] using hag'⟩
        | split ha hp hfree hP' =>
            have hpre : s.Sat a.pre := hs _ _ hp
            have hag : Cfg.agrees P' (s.set a.eff) := by
              rw [hP']
              exact Cfg.agrees_set P s a.eff hs
            obtain ⟨hv, hag'⟩ := ih (s := step s a) hag
            exact ⟨⟨ha, hpre, hv⟩, by simpa [run] using hag'⟩
  obtain ⟨hv, hag⟩ := main hrun hstart
  refine ⟨hv, ?_⟩
  intro l hl
  exact hag l.var l.val (hgoal l hl)

/-! ### (2b) The relaxed hypothesis -/

/-- `PolyExc` with the end condition relaxed from "is `goalCfg T`" to "holds every goal literal".
The end configuration may carry any extra tokens. -/
def PolyExcSup (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
      RunOk T L s ∧ L.val.agrees T.init ∧
        (∀ l ∈ T.goal, (lfinal L s).val.holds l) ∧
          s.length ≤ (pairsAll L s).card + C * n

/-- The same relaxation with an arbitrary polynomial budget. -/
def ExcessPolySup : Prop :=
  ∃ q : ℕ → ℕ, Witness.IsPoly q ∧
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧
          (∀ l ∈ T.goal, (lfinal L s).val.holds l) ∧
            s.length ≤ (pairsAll L s).card + q n

/-- `PolyExc C` implies the relaxed form with the same constant: `IsGoal` implies "holds the goal
literals". -/
theorem polyExcSup_of_polyExc (C : ℕ) (h : M4Laps.PolyExc C) : PolyExcSup C := by
  intro n T hT
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T hT
  refine ⟨s, L, hrun, hstart, ?_, hlen⟩
  intro l hl
  obtain ⟨v, b⟩ := l
  exact (hgoal v b).2 hl

/-- **The relaxed hypothesis still gives `PolyPlans`.** -/
theorem polyPlans_of_polyExcSup (C : ℕ) (h : PolyExcSup C) : Witness.PolyPlans := by
  refine ⟨fun n => n * n + C * n, ?_, ?_⟩
  · refine ⟨C + 1, 2, fun m => ?_⟩
    have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    have h2 : C * m ≤ C * (m + 1) ^ 2 := by nlinarith
    calc m * m + C * m ≤ (m + 1) ^ 2 + C * (m + 1) ^ 2 := Nat.add_le_add h1 h2
      _ = (C + 1) * (m + 1) ^ 2 := by ring
  · intro n T hT
    obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T hT
    refine ⟨s.map Prod.fst,
      solves_of_tgRun_holds hstart (runOk_toRun T L s hrun) hgoal, ?_⟩
    rw [List.length_map]
    have hcard := pairsAll_card_le T L s hrun
    have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hfin] at hcard
    calc s.length ≤ (pairsAll L s).card + C * n := hlen
      _ ≤ n * n + C * n := Nat.add_le_add_right hcard _

/-- The same for an arbitrary polynomial budget. -/
theorem polyPlans_of_excessPolySup (h : ExcessPolySup) : Witness.PolyPlans := by
  obtain ⟨q, hq, hq'⟩ := h
  have hsq : Witness.IsPoly (fun m => m * m) :=
    ⟨1, 2, fun m => by rw [Nat.one_mul, Nat.pow_two]; nlinarith⟩
  refine ⟨fun n => n * n + q n, hsq.add hq, ?_⟩
  intro n T hT
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := hq' n T hT
  refine ⟨s.map Prod.fst,
    solves_of_tgRun_holds hstart (runOk_toRun T L s hrun) hgoal, ?_⟩
  rw [List.length_map]
  have hcard := pairsAll_card_le T L s hrun
  have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hfin] at hcard
  calc s.length ≤ (pairsAll L s).card + q n := hlen
    _ ≤ n * n + q n := Nat.add_le_add_right hcard _

/-! ### (1) No slack: the excess reformulation is equivalent to `PolyPlans` -/

/-- The strict end condition with an arbitrary polynomial budget. -/
def ExcessPoly : Prop :=
  ∃ q : ℕ → ℕ, Witness.IsPoly q ∧
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
          s.length ≤ (pairsAll L s).card + q n

/-- `PolyExc C` is the linear case of `ExcessPoly`. -/
theorem excessPoly_of_polyExc (C : ℕ) (h : M4Laps.PolyExc C) : ExcessPoly :=
  ⟨fun n => C * n,
    ⟨C, 1, fun m => by rw [Nat.pow_one]; exact Nat.mul_le_mul_left C (Nat.le_succ m)⟩, h⟩

/-- **No slack, forward direction.**  A polynomial bound on the shortest plan gives a polynomial
bound on the excess: the excess is at most the length, so any run whose length is `≤ p n` has
excess `≤ p n`.  (This is the direction the tree does not state.) -/
theorem excessPoly_of_polyPlans (h : Witness.PolyPlans) : ExcessPoly := by
  obtain ⟨p, hp, hplans⟩ := h
  refine ⟨p, hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hplans n T hT
  obtain ⟨hv, hgoal⟩ := hπ
  obtain ⟨π', P₀, hag, hrun, hlen'⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
  obtain ⟨sc, M, hM, hmap, hok, hfin⟩ :=
    M4Laps.exists_labelled_run T π' P₀ (goalCfg T) (M4Laps.ofCfg P₀) (M4Laps.ofCfg_val P₀) hrun
  refine ⟨sc, M4Laps.ofCfg P₀, hok, ?_, ?_, ?_⟩
  · rw [M4Laps.ofCfg_val]
    exact hag
  · rw [hfin, hM]
    exact isGoal_goalCfg T (Task.goal_consistent hgoal)
  · have hlen2 : sc.length = π'.length := by rw [← hmap, List.length_map]
    have hle : π'.length ≤ p n := le_trans hlen' hlen
    rw [hlen2]
    exact le_trans hle (Nat.le_add_left _ _)

/-- **The excess reformulation is exact**: a polynomial excess bound exists if and only if a
polynomial plan-length bound exists.  (`PolyPlans -> ExcessPoly` is
`excessPoly_of_polyPlans`; the converse is `A3Count.polyPlans_of_excess_poly`.) -/
theorem polyPlans_iff_excessPoly : Witness.PolyPlans ↔ ExcessPoly :=
  ⟨excessPoly_of_polyPlans,
    fun h => by obtain ⟨q, hq, hq'⟩ := h; exact A3Count.polyPlans_of_excess_poly q hq hq'⟩

/-- `ExcessPoly` implies the relaxed form, so the relaxed form is also *equivalent* to
`PolyPlans`: the relaxation changes the hypothesis, not the strength of the conclusion. -/
theorem excessPolySup_of_excessPoly (h : ExcessPoly) : ExcessPolySup := by
  obtain ⟨q, hq, hq'⟩ := h
  refine ⟨q, hq, fun n T hT => ?_⟩
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := hq' n T hT
  refine ⟨s, L, hrun, hstart, ?_, hlen⟩
  intro l hl
  obtain ⟨v, b⟩ := l
  exact (hgoal v b).2 hl

/-- **The relaxed excess formulation is exactly the open question.** -/
theorem polyPlans_iff_excessPolySup : Witness.PolyPlans ↔ ExcessPolySup :=
  ⟨fun h => excessPolySup_of_excessPoly (excessPoly_of_polyPlans h), polyPlans_of_excessPolySup⟩

/-- **`PolyExc` is exactly `PolyExcSup` at the level of the conclusion.**  So a proof of the
relaxed hypothesis settles the problem, and the relaxed hypothesis is the weaker obligation. -/
theorem inNP_of_polyExcSup (C : ℕ) (h : PolyExcSup C) :
    Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  Witness.inNP_of_polyPlans (polyPlans_of_polyExcSup C h)

/-! ### (2c) The relaxation is EMPTY on the total-goal regime -/

/-- **A total goal pins the end configuration.**  If every variable carries a goal literal, then
"the end configuration holds every goal literal" already forces `Pf` to be `goalCfg T`.  No
consistency hypothesis is needed: `Pf` has a single value at each variable, so the two readings of
a goal literal on the same variable coincide. -/
theorem isGoal_of_holds_of_total {T : Task V}
    (htot : ∀ v : V, ∃ b : Bool, (⟨v, b⟩ : Lit V) ∈ T.goal) {Pf : Cfg V}
    (h : ∀ l ∈ T.goal, Pf.holds l) : IsGoal T Pf := by
  intro v b
  constructor
  · intro hv
    obtain ⟨b₀, hb₀⟩ := htot v
    have h1 : Pf v = some b₀ := h ⟨v, b₀⟩ hb₀
    have h2 : b = b₀ := Option.some.inj (hv.symm.trans h1)
    rw [h2]
    exact hb₀
  · intro hb
    exact h ⟨v, b⟩ hb

/-- **The relaxation buys nothing where the question lives.**  On the total-goal regime
(`|goal| = n`, the regime `Witness.polyPlans_iff_totalGoalBound` shows to be without loss of
generality) a bound for the relaxed hypothesis is a bound for `PolyExc` itself, with the same
constant.  So no relaxation of the goal configuration can lower the constant. -/
theorem polyExc_of_polyExcSup_total (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)),
      (∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) → T.Solvable →
        ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
          RunOk T L s ∧ L.val.agrees T.init ∧
            (∀ l ∈ T.goal, (lfinal L s).val.holds l) ∧
              s.length ≤ (pairsAll L s).card + C * n) :
    ∀ (n : ℕ) (T : Task (Fin n)),
      (∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) → T.Solvable →
        ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
          RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
            s.length ≤ (pairsAll L s).card + C * n := by
  intro n T htot hT
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T htot hT
  exact ⟨s, L, hrun, hstart, isGoal_of_holds_of_total htot hgoal, hlen⟩

/-- The strict hypothesis, restricted to the total-goal regime. -/
def PolyExcTot (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)),
    (∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) → T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
          s.length ≤ (pairsAll L s).card + C * n

/-- The relaxed hypothesis, restricted to the total-goal regime. -/
def PolyExcSupTot (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)),
    (∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal) → T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧
          (∀ l ∈ T.goal, (lfinal L s).val.holds l) ∧
            s.length ≤ (pairsAll L s).card + C * n

/-- **On the total-goal regime the relaxation is vacuous**: the two hypotheses are the same
proposition.  Together with `Witness.polyPlans_iff_totalGoalBound` (the total-goal regime is
without loss of generality) this says that relaxing `IsGoal` cannot lower any constant in the
target: the families that force the constant -- the engine, the twisted cycle, `Path6` -- all have
`|goal| = n`, and there the end configuration is pinned either way. -/
theorem polyExc_iff_polyExcSup_total (C : ℕ) : PolyExcTot C ↔ PolyExcSupTot C := by
  constructor
  · intro h n T htot hT
    obtain ⟨s, L, hrun, hstart, hgoals, hlen⟩ := h n T htot hT
    exact ⟨s, L, hrun, hstart,
      fun l hl => by obtain ⟨v, b⟩ := l; exact (hgoals v b).2 hl, hlen⟩
  · exact polyExc_of_polyExcSup_total C

/-! ### (3) The currency: a run with no repeat step has excess at most zero -/

/-- If no step of a legal run is a repeat step (each step creates a new `(token, variable)`
incidence), the run has no excess at all: `length ≤ #(incidences)`.  This is the exact form the
constructive side has to reach. -/
theorem length_le_pairsAll_of_no_repeat (T : Task V) (L : LConf V) (s : Script V)
    (hok : RunOk T L s) (h : (M13.acc L (LConf.pairs L) 0 s).2.2 = 0) :
    s.length ≤ (pairsAll L s).card := by
  have hid := M13.excess_identity T L s hok
  omega

/-! ### Audit -/

#print axioms solves_of_tgRun_holds
#print axioms polyExcSup_of_polyExc
#print axioms polyPlans_of_polyExcSup
#print axioms polyPlans_of_excessPolySup
#print axioms excessPoly_of_polyPlans
#print axioms polyPlans_iff_excessPoly
#print axioms polyPlans_iff_excessPolySup
#print axioms inNP_of_polyExcSup
#print axioms isGoal_of_holds_of_total
#print axioms polyExc_of_polyExcSup_total
#print axioms polyExc_iff_polyExcSup_total
#print axioms length_le_pairsAll_of_no_repeat

end M4Relax
end Strips11
