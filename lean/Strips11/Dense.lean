/-
  The all-valid-plans run bound is UNBOUNDED at constant 9: the shortest-plan restriction in ShortRunBound is essential (swarm smw5hay81 m9; addendum 178).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE ALL-VALID-PLANS RUN BOUND FAILS ON A 4-VARIABLE TASK** (member m9).

  `SCCRed.ShortRunBound` quantifies over SHORTEST plans only; the structural version
  `SCCRed.IntraClassBound` quantifies over ALL valid plans.  Here a VALID plan `pi` of the certified
  closed track `Closed14.T` (n = 4, `minLen = 14`, ONE `D`-class) is built -- the warm-up step
  `x2 = 1 -> x3 := 1` followed by twelve laps `x3=1 -> x0 := 1`, `x0=1 -> x1 := 1`,
  `x1=1 -> x2 := 0`, `x2=0 -> x3 := 1`, each step reading exactly what the previous step wrote --
  so the justification chain through position 0 runs through ALL 49 positions:

      valid          :  T.Valid T.init pi
      j0 ... j47     :  justR pi i = some (i+1)          (consecutive, no reader or write in between)
      jlast          :  justR pi 48 = none
      lev_zero       :  lev pi 0 = 49
      depth_ge       :  49 <= depth pi
      not_intraClassBound :  NOT IntraClassBound (fun _ => 9)

  Since `depth_le_of_intraClassBound` gives `depth pi <= (n+1) * p n = 5 * 9 = 45 < 49`, the
  all-plans run bound is FALSE for the constant 9.  EXTRAPOLATION (computation, NOT machine-checked
  here): the same construction with `K` laps instead of twelve gives a valid plan of length `4K + 1`
  whose single chain has `4K + 1` positions, so the all-plans bound fails for every constant
  `C < 4K+1` -- i.e. for every constant at all, given enough laps.

  CONTRAST: `ShortRunBound` asks this only of SHORTEST plans, and this task's shortest plan has
  length 14 (`Closed14.T_minLen`), with 4 variables and one `D`-class.  So the restriction to
  SHORTEST plans in the open statement is essential: there is no plan-independent ("structural")
  run bound, and every licence or potential bound must be a bound on shortest plans.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Closed14
import Strips11.ClosedChain

set_option maxHeartbeats 2000000

namespace Strips11
namespace Dense

open Strips11.Justify

/-- Warm-up: `x2 = 1 -> x3 := 1`. -/
def warm : Action (Fin 4) := ⟨⟨2, true⟩, ⟨3, true⟩⟩

/-- One lap of the 4-cycle: every step reads the variable the previous step wrote. -/
def lap : List (Action (Fin 4)) :=
  [⟨⟨3, true⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨2, false⟩⟩,
   ⟨⟨2, false⟩, ⟨3, true⟩⟩]

/-- The plan: the warm-up, then twelve laps: 49 steps. -/
def pi : List (Action (Fin 4)) := warm :: (List.replicate 12 lap).flatten

theorem pi_len : pi.length = 49 := by decide

/-- The `k`-th position of `pi`. -/
def ix (k : ℕ) (h : k < pi.length) : Fin pi.length := ⟨k, h⟩

@[simp] theorem ix_val (k : ℕ) (h : k < pi.length) : (ix k h).1 = k := rfl

/-- The plan is valid for the certified closed track. -/
theorem valid : Closed14.T.Valid Closed14.T.init pi :=
  (M8Ring.validB_eq_true_iff Closed14.T.init pi).1 (by decide)


/-- Position `0` is justified by position `1`: the consecutive step reads exactly what it wrote. -/
theorem j0 : justR pi (ix 0 (by decide)) = some (ix 1 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 1 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `1` is justified by position `2`: the consecutive step reads exactly what it wrote. -/
theorem j1 : justR pi (ix 1 (by decide)) = some (ix 2 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 2 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `2` is justified by position `3`: the consecutive step reads exactly what it wrote. -/
theorem j2 : justR pi (ix 2 (by decide)) = some (ix 3 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 3 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `3` is justified by position `4`: the consecutive step reads exactly what it wrote. -/
theorem j3 : justR pi (ix 3 (by decide)) = some (ix 4 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 4 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `4` is justified by position `5`: the consecutive step reads exactly what it wrote. -/
theorem j4 : justR pi (ix 4 (by decide)) = some (ix 5 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 5 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `5` is justified by position `6`: the consecutive step reads exactly what it wrote. -/
theorem j5 : justR pi (ix 5 (by decide)) = some (ix 6 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 6 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `6` is justified by position `7`: the consecutive step reads exactly what it wrote. -/
theorem j6 : justR pi (ix 6 (by decide)) = some (ix 7 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 7 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `7` is justified by position `8`: the consecutive step reads exactly what it wrote. -/
theorem j7 : justR pi (ix 7 (by decide)) = some (ix 8 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 8 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `8` is justified by position `9`: the consecutive step reads exactly what it wrote. -/
theorem j8 : justR pi (ix 8 (by decide)) = some (ix 9 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 9 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `9` is justified by position `10`: the consecutive step reads exactly what it wrote. -/
theorem j9 : justR pi (ix 9 (by decide)) = some (ix 10 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 10 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `10` is justified by position `11`: the consecutive step reads exactly what it wrote. -/
theorem j10 : justR pi (ix 10 (by decide)) = some (ix 11 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 11 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `11` is justified by position `12`: the consecutive step reads exactly what it wrote. -/
theorem j11 : justR pi (ix 11 (by decide)) = some (ix 12 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 12 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `12` is justified by position `13`: the consecutive step reads exactly what it wrote. -/
theorem j12 : justR pi (ix 12 (by decide)) = some (ix 13 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 13 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `13` is justified by position `14`: the consecutive step reads exactly what it wrote. -/
theorem j13 : justR pi (ix 13 (by decide)) = some (ix 14 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 14 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `14` is justified by position `15`: the consecutive step reads exactly what it wrote. -/
theorem j14 : justR pi (ix 14 (by decide)) = some (ix 15 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 15 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `15` is justified by position `16`: the consecutive step reads exactly what it wrote. -/
theorem j15 : justR pi (ix 15 (by decide)) = some (ix 16 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 16 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `16` is justified by position `17`: the consecutive step reads exactly what it wrote. -/
theorem j16 : justR pi (ix 16 (by decide)) = some (ix 17 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 17 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `17` is justified by position `18`: the consecutive step reads exactly what it wrote. -/
theorem j17 : justR pi (ix 17 (by decide)) = some (ix 18 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 18 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `18` is justified by position `19`: the consecutive step reads exactly what it wrote. -/
theorem j18 : justR pi (ix 18 (by decide)) = some (ix 19 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 19 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `19` is justified by position `20`: the consecutive step reads exactly what it wrote. -/
theorem j19 : justR pi (ix 19 (by decide)) = some (ix 20 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 20 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `20` is justified by position `21`: the consecutive step reads exactly what it wrote. -/
theorem j20 : justR pi (ix 20 (by decide)) = some (ix 21 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 21 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `21` is justified by position `22`: the consecutive step reads exactly what it wrote. -/
theorem j21 : justR pi (ix 21 (by decide)) = some (ix 22 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 22 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `22` is justified by position `23`: the consecutive step reads exactly what it wrote. -/
theorem j22 : justR pi (ix 22 (by decide)) = some (ix 23 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 23 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `23` is justified by position `24`: the consecutive step reads exactly what it wrote. -/
theorem j23 : justR pi (ix 23 (by decide)) = some (ix 24 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 24 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `24` is justified by position `25`: the consecutive step reads exactly what it wrote. -/
theorem j24 : justR pi (ix 24 (by decide)) = some (ix 25 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 25 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `25` is justified by position `26`: the consecutive step reads exactly what it wrote. -/
theorem j25 : justR pi (ix 25 (by decide)) = some (ix 26 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 26 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `26` is justified by position `27`: the consecutive step reads exactly what it wrote. -/
theorem j26 : justR pi (ix 26 (by decide)) = some (ix 27 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 27 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `27` is justified by position `28`: the consecutive step reads exactly what it wrote. -/
theorem j27 : justR pi (ix 27 (by decide)) = some (ix 28 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 28 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `28` is justified by position `29`: the consecutive step reads exactly what it wrote. -/
theorem j28 : justR pi (ix 28 (by decide)) = some (ix 29 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 29 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `29` is justified by position `30`: the consecutive step reads exactly what it wrote. -/
theorem j29 : justR pi (ix 29 (by decide)) = some (ix 30 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 30 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `30` is justified by position `31`: the consecutive step reads exactly what it wrote. -/
theorem j30 : justR pi (ix 30 (by decide)) = some (ix 31 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 31 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `31` is justified by position `32`: the consecutive step reads exactly what it wrote. -/
theorem j31 : justR pi (ix 31 (by decide)) = some (ix 32 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 32 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `32` is justified by position `33`: the consecutive step reads exactly what it wrote. -/
theorem j32 : justR pi (ix 32 (by decide)) = some (ix 33 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 33 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `33` is justified by position `34`: the consecutive step reads exactly what it wrote. -/
theorem j33 : justR pi (ix 33 (by decide)) = some (ix 34 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 34 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `34` is justified by position `35`: the consecutive step reads exactly what it wrote. -/
theorem j34 : justR pi (ix 34 (by decide)) = some (ix 35 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 35 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `35` is justified by position `36`: the consecutive step reads exactly what it wrote. -/
theorem j35 : justR pi (ix 35 (by decide)) = some (ix 36 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 36 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `36` is justified by position `37`: the consecutive step reads exactly what it wrote. -/
theorem j36 : justR pi (ix 36 (by decide)) = some (ix 37 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 37 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `37` is justified by position `38`: the consecutive step reads exactly what it wrote. -/
theorem j37 : justR pi (ix 37 (by decide)) = some (ix 38 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 38 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `38` is justified by position `39`: the consecutive step reads exactly what it wrote. -/
theorem j38 : justR pi (ix 38 (by decide)) = some (ix 39 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 39 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `39` is justified by position `40`: the consecutive step reads exactly what it wrote. -/
theorem j39 : justR pi (ix 39 (by decide)) = some (ix 40 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 40 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `40` is justified by position `41`: the consecutive step reads exactly what it wrote. -/
theorem j40 : justR pi (ix 40 (by decide)) = some (ix 41 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 41 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `41` is justified by position `42`: the consecutive step reads exactly what it wrote. -/
theorem j41 : justR pi (ix 41 (by decide)) = some (ix 42 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 42 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `42` is justified by position `43`: the consecutive step reads exactly what it wrote. -/
theorem j42 : justR pi (ix 42 (by decide)) = some (ix 43 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 43 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `43` is justified by position `44`: the consecutive step reads exactly what it wrote. -/
theorem j43 : justR pi (ix 43 (by decide)) = some (ix 44 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 44 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `44` is justified by position `45`: the consecutive step reads exactly what it wrote. -/
theorem j44 : justR pi (ix 44 (by decide)) = some (ix 45 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 45 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `45` is justified by position `46`: the consecutive step reads exactly what it wrote. -/
theorem j45 : justR pi (ix 45 (by decide)) = some (ix 46 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 46 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `46` is justified by position `47`: the consecutive step reads exactly what it wrote. -/
theorem j46 : justR pi (ix 46 (by decide)) = some (ix 47 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 47 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega


/-- Position `47` is justified by position `48`: the consecutive step reads exactly what it wrote. -/
theorem j47 : justR pi (ix 47 (by decide)) = some (ix 48 (by decide)) := by
  refine ClosedChain.justR_eq_some_of_first (n := 4) ?_ ?_ ?_ ?_
  · simp only [ix_val]
    omega
  · simp only [ix_val]
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2 ⊢
    have hk : k = 48 := by omega
    subst hk
    decide
  · intro k h1 h2
    simp only [ix_val] at h1 h2
    omega

/-- Position 0 (the warm-up step). -/
def p0 : Fin pi.length := ix 0 (by decide)

/-- Position 48 (the last step). -/
def p48 : Fin pi.length := ix 48 (by decide)

/-- The last position has no justification witness. -/
theorem jlast : justR pi p48 = none := by
  rcases hs : justR pi p48 with _ | j
  · rfl
  · exfalso
    obtain ⟨h1, h2, h3⟩ := justR_spec hs
    have hj : (j : ℕ) < 49 := by simpa [pi_len] using j.2
    have h48 : (p48 : ℕ) = 48 := rfl
    omega

/-- The last position is the end of the chain. -/
theorem lev_last : lev pi p48 = 1 := by
  have hnone : rIter pi 1 p48 = none := by
    rw [rIter_one]
    exact jlast
  have hpos := lev_pos pi p48
  have hle : lev pi p48 <= 1 := by
    rw [lev]
    exact Nat.find_le hnone
  omega

/-- **The chain through position 0 runs through all 49 positions.** -/
theorem lev_zero : lev pi p0 = 49 := by
  rw [show p0 = ix 0 (by decide) from rfl,
    lev_succ (i := ix 0 (by decide)) (j := ix 1 (by decide)) j0, lev_succ (i := ix 1 (by decide)) (j := ix 2 (by decide)) j1, lev_succ (i := ix 2 (by decide)) (j := ix 3 (by decide)) j2, lev_succ (i := ix 3 (by decide)) (j := ix 4 (by decide)) j3, lev_succ (i := ix 4 (by decide)) (j := ix 5 (by decide)) j4, lev_succ (i := ix 5 (by decide)) (j := ix 6 (by decide)) j5, lev_succ (i := ix 6 (by decide)) (j := ix 7 (by decide)) j6, lev_succ (i := ix 7 (by decide)) (j := ix 8 (by decide)) j7, lev_succ (i := ix 8 (by decide)) (j := ix 9 (by decide)) j8, lev_succ (i := ix 9 (by decide)) (j := ix 10 (by decide)) j9, lev_succ (i := ix 10 (by decide)) (j := ix 11 (by decide)) j10, lev_succ (i := ix 11 (by decide)) (j := ix 12 (by decide)) j11, lev_succ (i := ix 12 (by decide)) (j := ix 13 (by decide)) j12, lev_succ (i := ix 13 (by decide)) (j := ix 14 (by decide)) j13, lev_succ (i := ix 14 (by decide)) (j := ix 15 (by decide)) j14, lev_succ (i := ix 15 (by decide)) (j := ix 16 (by decide)) j15, lev_succ (i := ix 16 (by decide)) (j := ix 17 (by decide)) j16, lev_succ (i := ix 17 (by decide)) (j := ix 18 (by decide)) j17, lev_succ (i := ix 18 (by decide)) (j := ix 19 (by decide)) j18, lev_succ (i := ix 19 (by decide)) (j := ix 20 (by decide)) j19, lev_succ (i := ix 20 (by decide)) (j := ix 21 (by decide)) j20, lev_succ (i := ix 21 (by decide)) (j := ix 22 (by decide)) j21, lev_succ (i := ix 22 (by decide)) (j := ix 23 (by decide)) j22, lev_succ (i := ix 23 (by decide)) (j := ix 24 (by decide)) j23, lev_succ (i := ix 24 (by decide)) (j := ix 25 (by decide)) j24, lev_succ (i := ix 25 (by decide)) (j := ix 26 (by decide)) j25, lev_succ (i := ix 26 (by decide)) (j := ix 27 (by decide)) j26, lev_succ (i := ix 27 (by decide)) (j := ix 28 (by decide)) j27, lev_succ (i := ix 28 (by decide)) (j := ix 29 (by decide)) j28, lev_succ (i := ix 29 (by decide)) (j := ix 30 (by decide)) j29, lev_succ (i := ix 30 (by decide)) (j := ix 31 (by decide)) j30, lev_succ (i := ix 31 (by decide)) (j := ix 32 (by decide)) j31, lev_succ (i := ix 32 (by decide)) (j := ix 33 (by decide)) j32, lev_succ (i := ix 33 (by decide)) (j := ix 34 (by decide)) j33, lev_succ (i := ix 34 (by decide)) (j := ix 35 (by decide)) j34, lev_succ (i := ix 35 (by decide)) (j := ix 36 (by decide)) j35, lev_succ (i := ix 36 (by decide)) (j := ix 37 (by decide)) j36, lev_succ (i := ix 37 (by decide)) (j := ix 38 (by decide)) j37, lev_succ (i := ix 38 (by decide)) (j := ix 39 (by decide)) j38, lev_succ (i := ix 39 (by decide)) (j := ix 40 (by decide)) j39, lev_succ (i := ix 40 (by decide)) (j := ix 41 (by decide)) j40, lev_succ (i := ix 41 (by decide)) (j := ix 42 (by decide)) j41, lev_succ (i := ix 42 (by decide)) (j := ix 43 (by decide)) j42, lev_succ (i := ix 43 (by decide)) (j := ix 44 (by decide)) j43, lev_succ (i := ix 44 (by decide)) (j := ix 45 (by decide)) j44, lev_succ (i := ix 45 (by decide)) (j := ix 46 (by decide)) j45, lev_succ (i := ix 46 (by decide)) (j := ix 47 (by decide)) j46, lev_succ (i := ix 47 (by decide)) (j := ix 48 (by decide)) j47]
  rw [show ix 48 (by decide) = p48 from rfl, lev_last]

/-- Consequently the justification depth of the plan is at least 49. -/
theorem depth_ge : 49 <= depth pi := by
  have h := lev_le_depth pi p0
  have h2 : lev pi p0 = 49 := lev_zero
  omega

/-- **The all-valid-plans run bound is FALSE with constant 9** on this `n = 4` task: the chain
through position 0 has 49 positions, while `depth_le_of_intraClassBound` would give
`depth pi <= (4+1) * 9 = 45`. -/
theorem not_intraClassBound : ¬ SCCRed.IntraClassBound (fun _ => 9) := by
  intro h
  have h1 : depth pi <= (4 + 1) * 9 := SCCRed.depth_le_of_intraClassBound h valid
  have h2 : 49 <= depth pi := depth_ge
  omega

end Dense
end Strips11

/-! ### Audit -/
#print axioms Strips11.Dense.valid
#print axioms Strips11.Dense.lev_zero
#print axioms Strips11.Dense.depth_ge
#print axioms Strips11.Dense.not_intraClassBound
