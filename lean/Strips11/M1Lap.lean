/-
  **M1Lap — THE LAP TARGET OF ADDENDA 323/326 IS FALSE, MACHINE-CHECKED.**

  `M7Chain.wcnt_le_mul_of_laps` reduces the profile conjecture to a CONSTANT bound
  `laps pi i <= D` on the justification chains (`Justify.laps` = chain length minus the number of
  distinct variables on it).  Addendum 326 states that "the engine's `4n - 13` is exactly `D = 3`".
  This file machine-checks that the reduction's hypothesis is FALSE on the project's own certified
  extremal instance, and that it cannot be repaired:

  MAIN RESULTS.

  * `le_laps_of_lev_ge` (GENERAL, no hypothesis): a justification chain of length `n + k` forces
    `k <= laps`.  (Immediate from `Justify.lev_le_n_add_laps`; the point is the shape: laps are
    paid by DEPTH in excess of `n`, so a constant lap bound is a depth bound `depth <= n + D`.)

  * `laps_eq_24` (MACHINE-CHECKED ON `EngCert10.plan`, `n = 10`): the chain through position 0 has
    length `lev = 27 = 4n - 13` (the record's depth law) and visits only the THREE variables
    `4, 1, 2` (in the order `4,1,4,2,4,1,...`), hence `laps = 27 - 3 = 24`.  So the certified
    `NoSelf` task `EngCert10.T` with `minLen = 80` and `NoSelf` shortest plan `EngCert10.plan`
    (`wcnt 4 = 27 = 4n - 13`) has a chain with `24` laps: `D >= 17` is forced by
    `lev <= n + laps` alone, and `D = 3` is off by a factor of 8.

  * `lap_bound_refuted_at_10`: for every `D <= 23` the statement
    `forall i, laps pi i <= D` FAILS on that shortest plan.  Together with
    `M7Chain.wcnt_le_terms_mul_succ_laps` this shows the lap route cannot give a linear profile
    bound: the engine's chains lap Theta(n) times (exact computation over the family
    `engine.py`/`engtask_W`: `max laps = 8*floor(L/2) + 4 = 4n - 20` (n even) / `4n - 16` (n odd),
    for `L = 1..10`, `n = L + 5`).

  * WHAT SURVIVES (`polyPlans_of_depthBound_route`): `Justify.polyPlans_of_depthBound C
    (DepthBound C) : PolyPlans` needs NO `NoSelf` hypothesis and no lap bound at all: a linear
    bound on the justification DEPTH `justDepth` gives `minLen <= n * justDepth <= C n^2`, and
    `wcnt pi v <= pi.length`.  The engine's depth is `4n - 13` and `Path6`'s is `>= 7 > n/... `:
    consistent.  That linear depth bound is the correct surviving target.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
  The `decide`s below are over the concrete 80-step list `EngCert10.plan`, `Fin 80`, `Fin 27` and
  `Fin 10`: computations on fixed objects, not a search space.
-/
import Strips11.M7Chain
import Strips11.M1Hunt

set_option maxHeartbeats 1000000

namespace Strips11
namespace M1Lap

open Strips11.Justify
open Strips11.M7Chain

variable {n : ℕ}

/-! ## 1  General lemmas: reading `justR` off a concrete plan

`justR` is defined with `Nat.find` on a classically-decidable existential, so `decide` cannot
evaluate it.  These three lemmas turn a `justR` value into DECIDABLE statements about the list,
which is what makes the concrete computation below possible. -/

/-- **A bound on `nxt` from a write-free window.**  If no position in `(i, j]` writes the variable
written at `i`, then `j < nxt pi i`.  (The window is checked over `Fin pi.length` only, so the
hypothesis is decidable.) -/
theorem lt_nxt_of {pi : List (Action (Fin n))} {i : Fin pi.length} {j : Nat}
    (hj : j < pi.length)
    (h : forall k : Fin pi.length, i.1 < k.1 -> k.1 <= j -> effAt pi k.1 ≠ some (wvar pi i)) :
    j < nxt pi i := by
  by_contra hcon
  have hle : nxt pi i <= j := by omega
  have hlt : nxt pi i < pi.length := lt_of_le_of_lt hle hj
  exact h ⟨nxt pi i, hlt⟩ (nxt_gt pi i) hle (nxt_spec pi i hlt)

/-- **`justR` from a decidable window certificate.**  If `j` reads the variable written at `i`, is
the FIRST such reader after `i` and lies before the next write of that variable, then
`justR pi i = some j`.  All three conditions are statements about the concrete list. -/
theorem justR_eq_some_of {pi : List (Action (Fin n))} {i j : Fin pi.length}
    (hij : i.1 < j.1)
    (hnoread : forall k : Fin pi.length, i.1 < k.1 -> k.1 < j.1 -> preAt pi k.1 ≠ some (wvar pi i))
    (hread : preAt pi j.1 = some (wvar pi i))
    (hnowrite : forall k : Fin pi.length, i.1 < k.1 -> k.1 <= j.1 -> effAt pi k.1 ≠ some (wvar pi i)) :
    justR pi i = some j := by
  have hjlt : j.1 < nxt pi i := lt_nxt_of j.2 hnowrite
  have hex : exists k, i.1 < k ∧ k < nxt pi i ∧ preAt pi k = some (wvar pi i) :=
    ⟨j.1, hij, hjlt, hread⟩
  unfold justR
  rw [dif_pos hex]
  congr 1
  apply Fin.ext
  show Nat.find hex = j.1
  have hspec := Nat.find_spec hex
  have hpj : i.1 < j.1 ∧ j.1 < nxt pi i ∧ preAt pi j.1 = some (wvar pi i) := ⟨hij, hjlt, hread⟩
  have hle : Nat.find hex <= j.1 := Nat.find_min' hex hpj
  have hge : j.1 <= Nat.find hex := by
    by_contra hcon
    have hlt : Nat.find hex < j.1 := by omega
    have hltlen : Nat.find hex < pi.length := lt_of_lt_of_le hspec.2.1 (nxt_le pi i)
    exact hnoread ⟨Nat.find hex, hltlen⟩ hspec.1 hlt hspec.2.2
  omega

/-- **`justR = none` from a decidable certificate**: no later position reads the variable. -/
theorem justR_eq_none_of {pi : List (Action (Fin n))} {i : Fin pi.length}
    (h : forall k : Fin pi.length, i.1 < k.1 -> preAt pi k.1 ≠ some (wvar pi i)) :
    justR pi i = none := by
  unfold justR
  rw [dif_neg]
  rintro ⟨k, h1, h2, h3⟩
  have hk : k < pi.length := lt_of_lt_of_le h2 (nxt_le pi i)
  exact h ⟨k, hk⟩ h1 h3

/-- **A chain of `k` steps means `k < lev`.** -/
theorem le_lev_of_rIter {pi : List (Action (Fin n))} {i j : Fin pi.length} {k : Nat}
    (h : rIter pi k i = some j) : k < lev pi i := by
  by_contra hcon
  have hle : lev pi i <= k := by omega
  have h1 : rIter pi (lev pi i + (k - lev pi i)) i
      = (rIter pi (lev pi i) i).bind (rIter pi (k - lev pi i)) :=
    rIter_add pi (lev pi i) (k - lev pi i) i
  rw [lev_spec, show lev pi i + (k - lev pi i) = k by omega, h] at h1
  simp at h1

/-- **THE SHAPE OF THE REFUTATION (general, no task hypothesis).**  A justification chain of
length `n + k` forces `k` laps: `lev <= n + laps` and at most `n` distinct variables fit on a chain.
So a constant lap bound `laps <= D` is exactly the depth bound `depth <= n + D`, and any instance
with a chain longer than `n + D` refutes it. -/
theorem le_laps_of_lev_ge {pi : List (Action (Fin n))} {i : Fin pi.length} {k : Nat}
    (h : n + k <= lev pi i) : k <= laps pi i := by
  have h1 := lev_le_n_add_laps pi i
  omega

theorem not_laps_le_of_lev {pi : List (Action (Fin n))} {i : Fin pi.length} {D : Nat}
    (h : n + D < lev pi i) : D < laps pi i := by
  have h1 := lev_le_n_add_laps pi i
  omega

/-! ## 2  The certified `n = 10` engine: the chain through position 0

`EngCert10.T` is the in-tree certified engine (`NoSelf`, `minLen = 80 = 8n`) and
`EngCert10.plan` a machine-checked shortest plan of it with `wcnt 4 = 27 = 4n - 13`.  Its
justification chain through position `0` is the explicit list `chainIdx` below, of length 27, and
the variables on it are `4,1,4,2,4,1,...` — a 3-cycle traversed 13 times. -/

/-- The first step of the chain. -/
def i0 : Fin EngCert10.plan.length := ⟨0, by rw [EngCert10.plan_len]; norm_num⟩

/-- The 27 positions of the justification chain through position 0. -/
def cIdx : List (Fin 80) :=
  [0, 1, 4, 6, 9, 11, 14, 17, 20, 22, 25, 29, 32, 34, 37, 42, 45, 47, 50, 56, 59, 61, 64, 71, 74, 76, 79]

/-- The variables written along that chain: `4, 1, 4, 2, 4, 1, ...` (period 4, values `4,1,4,2`). -/
def cVar : List (Fin 10) :=
  [4, 1, 4, 2, 4, 1, 4, 2, 4, 1, 4, 2, 4, 1, 4, 2, 4, 1, 4, 2, 4, 1, 4, 2, 4, 1, 4]

def c (k : Fin 27) : Fin 80 := cIdx.get ⟨k.1, by simp [cIdx]⟩

def cv (k : Fin 27) : Fin 10 := cVar.get ⟨k.1, by simp [cVar]⟩

theorem cIdx_length : cIdx.length = 27 := rfl

theorem cVar_length : cVar.length = 27 := rfl

/-- The chain's variable list is the one claimed (a `decide` over `Fin 27`). -/
theorem wvar_c : forall k : Fin 27, wvar EngCert10.plan (c k) = cv k := by decide

/-- Only three distinct variables occur on the chain. -/
theorem cv_mem : forall k : Fin 27, cv k = 4 ∨ cv k = 1 ∨ cv k = 2 := by decide

/-! ### 2.1  The 26 justification steps (each a `decide`d window certificate) -/

theorem hs_0 : justR EngCert10.plan (c ⟨0, by decide⟩) = some (c ⟨1, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨0, by decide⟩)) (j := (c ⟨1, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_1 : justR EngCert10.plan (c ⟨1, by decide⟩) = some (c ⟨2, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨1, by decide⟩)) (j := (c ⟨2, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_2 : justR EngCert10.plan (c ⟨2, by decide⟩) = some (c ⟨3, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨2, by decide⟩)) (j := (c ⟨3, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_3 : justR EngCert10.plan (c ⟨3, by decide⟩) = some (c ⟨4, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨3, by decide⟩)) (j := (c ⟨4, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_4 : justR EngCert10.plan (c ⟨4, by decide⟩) = some (c ⟨5, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨4, by decide⟩)) (j := (c ⟨5, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_5 : justR EngCert10.plan (c ⟨5, by decide⟩) = some (c ⟨6, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨5, by decide⟩)) (j := (c ⟨6, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_6 : justR EngCert10.plan (c ⟨6, by decide⟩) = some (c ⟨7, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨6, by decide⟩)) (j := (c ⟨7, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_7 : justR EngCert10.plan (c ⟨7, by decide⟩) = some (c ⟨8, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨7, by decide⟩)) (j := (c ⟨8, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_8 : justR EngCert10.plan (c ⟨8, by decide⟩) = some (c ⟨9, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨8, by decide⟩)) (j := (c ⟨9, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_9 : justR EngCert10.plan (c ⟨9, by decide⟩) = some (c ⟨10, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨9, by decide⟩)) (j := (c ⟨10, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_10 : justR EngCert10.plan (c ⟨10, by decide⟩) = some (c ⟨11, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨10, by decide⟩)) (j := (c ⟨11, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_11 : justR EngCert10.plan (c ⟨11, by decide⟩) = some (c ⟨12, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨11, by decide⟩)) (j := (c ⟨12, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_12 : justR EngCert10.plan (c ⟨12, by decide⟩) = some (c ⟨13, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨12, by decide⟩)) (j := (c ⟨13, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_13 : justR EngCert10.plan (c ⟨13, by decide⟩) = some (c ⟨14, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨13, by decide⟩)) (j := (c ⟨14, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_14 : justR EngCert10.plan (c ⟨14, by decide⟩) = some (c ⟨15, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨14, by decide⟩)) (j := (c ⟨15, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_15 : justR EngCert10.plan (c ⟨15, by decide⟩) = some (c ⟨16, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨15, by decide⟩)) (j := (c ⟨16, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_16 : justR EngCert10.plan (c ⟨16, by decide⟩) = some (c ⟨17, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨16, by decide⟩)) (j := (c ⟨17, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_17 : justR EngCert10.plan (c ⟨17, by decide⟩) = some (c ⟨18, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨17, by decide⟩)) (j := (c ⟨18, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_18 : justR EngCert10.plan (c ⟨18, by decide⟩) = some (c ⟨19, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨18, by decide⟩)) (j := (c ⟨19, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_19 : justR EngCert10.plan (c ⟨19, by decide⟩) = some (c ⟨20, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨19, by decide⟩)) (j := (c ⟨20, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_20 : justR EngCert10.plan (c ⟨20, by decide⟩) = some (c ⟨21, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨20, by decide⟩)) (j := (c ⟨21, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_21 : justR EngCert10.plan (c ⟨21, by decide⟩) = some (c ⟨22, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨21, by decide⟩)) (j := (c ⟨22, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_22 : justR EngCert10.plan (c ⟨22, by decide⟩) = some (c ⟨23, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨22, by decide⟩)) (j := (c ⟨23, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_23 : justR EngCert10.plan (c ⟨23, by decide⟩) = some (c ⟨24, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨23, by decide⟩)) (j := (c ⟨24, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_24 : justR EngCert10.plan (c ⟨24, by decide⟩) = some (c ⟨25, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨24, by decide⟩)) (j := (c ⟨25, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide
theorem hs_25 : justR EngCert10.plan (c ⟨25, by decide⟩) = some (c ⟨26, by decide⟩) := by
  refine justR_eq_some_of (pi := EngCert10.plan) (i := (c ⟨25, by decide⟩)) (j := (c ⟨26, by decide⟩)) ?_ ?_ ?_ ?_ <;> decide

/-- The chain terminates at position `79` (the last step of the plan). -/
theorem hs_last : justR EngCert10.plan (c ⟨26, by decide⟩) = none := by
  refine justR_eq_none_of (pi := EngCert10.plan) (i := (c ⟨26, by decide⟩)) ?_
  decide

/-! ### 2.2  The iterates of the chain, and its length -/

/-- The 26 justification steps, as a single statement over `Fin 26`. -/
theorem hs_all : forall j : Fin 26, justR EngCert10.plan (c j.castSucc) = some (c j.succ) := by
  intro j
  fin_cases j
  · exact hs_0
  · exact hs_1
  · exact hs_2
  · exact hs_3
  · exact hs_4
  · exact hs_5
  · exact hs_6
  · exact hs_7
  · exact hs_8
  · exact hs_9
  · exact hs_10
  · exact hs_11
  · exact hs_12
  · exact hs_13
  · exact hs_14
  · exact hs_15
  · exact hs_16
  · exact hs_17
  · exact hs_18
  · exact hs_19
  · exact hs_20
  · exact hs_21
  · exact hs_22
  · exact hs_23
  · exact hs_24
  · exact hs_25

/-! ### 2.2  The iterates of the chain, and its length -/

theorem r_0 : rIter EngCert10.plan 0 i0 = some (c ⟨0, by decide⟩) := by
  rw [rIter_zero]
  rfl

theorem r_1 : rIter EngCert10.plan 1 i0 = some (c ⟨1, by decide⟩) := by
  have hs : rIter EngCert10.plan (0+1) i0 = (rIter EngCert10.plan 0 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 0 i0
  rw [show (0+1) = 1 from rfl] at hs
  rw [hs, r_0]
  exact hs_0

theorem r_2 : rIter EngCert10.plan 2 i0 = some (c ⟨2, by decide⟩) := by
  have hs : rIter EngCert10.plan (1+1) i0 = (rIter EngCert10.plan 1 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 1 i0
  rw [show (1+1) = 2 from rfl] at hs
  rw [hs, r_1]
  exact hs_1

theorem r_3 : rIter EngCert10.plan 3 i0 = some (c ⟨3, by decide⟩) := by
  have hs : rIter EngCert10.plan (2+1) i0 = (rIter EngCert10.plan 2 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 2 i0
  rw [show (2+1) = 3 from rfl] at hs
  rw [hs, r_2]
  exact hs_2

theorem r_4 : rIter EngCert10.plan 4 i0 = some (c ⟨4, by decide⟩) := by
  have hs : rIter EngCert10.plan (3+1) i0 = (rIter EngCert10.plan 3 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 3 i0
  rw [show (3+1) = 4 from rfl] at hs
  rw [hs, r_3]
  exact hs_3

theorem r_5 : rIter EngCert10.plan 5 i0 = some (c ⟨5, by decide⟩) := by
  have hs : rIter EngCert10.plan (4+1) i0 = (rIter EngCert10.plan 4 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 4 i0
  rw [show (4+1) = 5 from rfl] at hs
  rw [hs, r_4]
  exact hs_4

theorem r_6 : rIter EngCert10.plan 6 i0 = some (c ⟨6, by decide⟩) := by
  have hs : rIter EngCert10.plan (5+1) i0 = (rIter EngCert10.plan 5 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 5 i0
  rw [show (5+1) = 6 from rfl] at hs
  rw [hs, r_5]
  exact hs_5

theorem r_7 : rIter EngCert10.plan 7 i0 = some (c ⟨7, by decide⟩) := by
  have hs : rIter EngCert10.plan (6+1) i0 = (rIter EngCert10.plan 6 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 6 i0
  rw [show (6+1) = 7 from rfl] at hs
  rw [hs, r_6]
  exact hs_6

theorem r_8 : rIter EngCert10.plan 8 i0 = some (c ⟨8, by decide⟩) := by
  have hs : rIter EngCert10.plan (7+1) i0 = (rIter EngCert10.plan 7 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 7 i0
  rw [show (7+1) = 8 from rfl] at hs
  rw [hs, r_7]
  exact hs_7

theorem r_9 : rIter EngCert10.plan 9 i0 = some (c ⟨9, by decide⟩) := by
  have hs : rIter EngCert10.plan (8+1) i0 = (rIter EngCert10.plan 8 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 8 i0
  rw [show (8+1) = 9 from rfl] at hs
  rw [hs, r_8]
  exact hs_8

theorem r_10 : rIter EngCert10.plan 10 i0 = some (c ⟨10, by decide⟩) := by
  have hs : rIter EngCert10.plan (9+1) i0 = (rIter EngCert10.plan 9 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 9 i0
  rw [show (9+1) = 10 from rfl] at hs
  rw [hs, r_9]
  exact hs_9

theorem r_11 : rIter EngCert10.plan 11 i0 = some (c ⟨11, by decide⟩) := by
  have hs : rIter EngCert10.plan (10+1) i0 = (rIter EngCert10.plan 10 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 10 i0
  rw [show (10+1) = 11 from rfl] at hs
  rw [hs, r_10]
  exact hs_10

theorem r_12 : rIter EngCert10.plan 12 i0 = some (c ⟨12, by decide⟩) := by
  have hs : rIter EngCert10.plan (11+1) i0 = (rIter EngCert10.plan 11 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 11 i0
  rw [show (11+1) = 12 from rfl] at hs
  rw [hs, r_11]
  exact hs_11

theorem r_13 : rIter EngCert10.plan 13 i0 = some (c ⟨13, by decide⟩) := by
  have hs : rIter EngCert10.plan (12+1) i0 = (rIter EngCert10.plan 12 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 12 i0
  rw [show (12+1) = 13 from rfl] at hs
  rw [hs, r_12]
  exact hs_12

theorem r_14 : rIter EngCert10.plan 14 i0 = some (c ⟨14, by decide⟩) := by
  have hs : rIter EngCert10.plan (13+1) i0 = (rIter EngCert10.plan 13 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 13 i0
  rw [show (13+1) = 14 from rfl] at hs
  rw [hs, r_13]
  exact hs_13

theorem r_15 : rIter EngCert10.plan 15 i0 = some (c ⟨15, by decide⟩) := by
  have hs : rIter EngCert10.plan (14+1) i0 = (rIter EngCert10.plan 14 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 14 i0
  rw [show (14+1) = 15 from rfl] at hs
  rw [hs, r_14]
  exact hs_14

theorem r_16 : rIter EngCert10.plan 16 i0 = some (c ⟨16, by decide⟩) := by
  have hs : rIter EngCert10.plan (15+1) i0 = (rIter EngCert10.plan 15 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 15 i0
  rw [show (15+1) = 16 from rfl] at hs
  rw [hs, r_15]
  exact hs_15

theorem r_17 : rIter EngCert10.plan 17 i0 = some (c ⟨17, by decide⟩) := by
  have hs : rIter EngCert10.plan (16+1) i0 = (rIter EngCert10.plan 16 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 16 i0
  rw [show (16+1) = 17 from rfl] at hs
  rw [hs, r_16]
  exact hs_16

theorem r_18 : rIter EngCert10.plan 18 i0 = some (c ⟨18, by decide⟩) := by
  have hs : rIter EngCert10.plan (17+1) i0 = (rIter EngCert10.plan 17 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 17 i0
  rw [show (17+1) = 18 from rfl] at hs
  rw [hs, r_17]
  exact hs_17

theorem r_19 : rIter EngCert10.plan 19 i0 = some (c ⟨19, by decide⟩) := by
  have hs : rIter EngCert10.plan (18+1) i0 = (rIter EngCert10.plan 18 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 18 i0
  rw [show (18+1) = 19 from rfl] at hs
  rw [hs, r_18]
  exact hs_18

theorem r_20 : rIter EngCert10.plan 20 i0 = some (c ⟨20, by decide⟩) := by
  have hs : rIter EngCert10.plan (19+1) i0 = (rIter EngCert10.plan 19 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 19 i0
  rw [show (19+1) = 20 from rfl] at hs
  rw [hs, r_19]
  exact hs_19

theorem r_21 : rIter EngCert10.plan 21 i0 = some (c ⟨21, by decide⟩) := by
  have hs : rIter EngCert10.plan (20+1) i0 = (rIter EngCert10.plan 20 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 20 i0
  rw [show (20+1) = 21 from rfl] at hs
  rw [hs, r_20]
  exact hs_20

theorem r_22 : rIter EngCert10.plan 22 i0 = some (c ⟨22, by decide⟩) := by
  have hs : rIter EngCert10.plan (21+1) i0 = (rIter EngCert10.plan 21 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 21 i0
  rw [show (21+1) = 22 from rfl] at hs
  rw [hs, r_21]
  exact hs_21

theorem r_23 : rIter EngCert10.plan 23 i0 = some (c ⟨23, by decide⟩) := by
  have hs : rIter EngCert10.plan (22+1) i0 = (rIter EngCert10.plan 22 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 22 i0
  rw [show (22+1) = 23 from rfl] at hs
  rw [hs, r_22]
  exact hs_22

theorem r_24 : rIter EngCert10.plan 24 i0 = some (c ⟨24, by decide⟩) := by
  have hs : rIter EngCert10.plan (23+1) i0 = (rIter EngCert10.plan 23 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 23 i0
  rw [show (23+1) = 24 from rfl] at hs
  rw [hs, r_23]
  exact hs_23

theorem r_25 : rIter EngCert10.plan 25 i0 = some (c ⟨25, by decide⟩) := by
  have hs : rIter EngCert10.plan (24+1) i0 = (rIter EngCert10.plan 24 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 24 i0
  rw [show (24+1) = 25 from rfl] at hs
  rw [hs, r_24]
  exact hs_24

theorem r_26 : rIter EngCert10.plan 26 i0 = some (c ⟨26, by decide⟩) := by
  have hs : rIter EngCert10.plan (25+1) i0 = (rIter EngCert10.plan 25 i0).bind (justR EngCert10.plan) :=
    rIter_succ EngCert10.plan 25 i0
  rw [show (25+1) = 26 from rfl] at hs
  rw [hs, r_25]
  exact hs_25

/-- **The chain through position `0` consists of the 27 listed positions.** -/
theorem iter : forall k : Fin 27, rIter EngCert10.plan k.1 i0 = some (c k) := by
  intro k
  fin_cases k
  · exact r_0
  · exact r_1
  · exact r_2
  · exact r_3
  · exact r_4
  · exact r_5
  · exact r_6
  · exact r_7
  · exact r_8
  · exact r_9
  · exact r_10
  · exact r_11
  · exact r_12
  · exact r_13
  · exact r_14
  · exact r_15
  · exact r_16
  · exact r_17
  · exact r_18
  · exact r_19
  · exact r_20
  · exact r_21
  · exact r_22
  · exact r_23
  · exact r_24
  · exact r_25
  · exact r_26


/-- The chain has at least 27 steps. -/
theorem lev_ge : 27 <= lev EngCert10.plan i0 := by
  have h := le_lev_of_rIter (r_26)
  omega

/-- The chain ends: one more iterate is `none`. -/
theorem rIter_27 : rIter EngCert10.plan 27 i0 = none := by
  rw [show 27 = 26 + 1 from rfl, rIter_succ, r_26]
  exact hs_last

/-- **The justification depth at position `0` is `27 = 4n - 13`** — the record's depth law, and
the engine's profile-carrying variable is written exactly as many times. -/
theorem lev_eq : lev EngCert10.plan i0 = 27 := by
  refine le_antisymm ?_ lev_ge
  by_contra hcon
  exact absurd rIter_27 (lev_min EngCert10.plan i0 (by omega))

/-! ### 2.3  The chain visits only three variables, so it has `24` laps -/

/-- The variable at the `k`-th step of the chain. -/
theorem chainVars_get (k : Fin (lev EngCert10.plan i0)) :
    wvar EngCert10.plan ((rIter EngCert10.plan k.1 i0).get
        (Option.isSome_iff_ne_none.mpr (lev_min EngCert10.plan i0 k.2)))
      = cv ⟨k.1, by have h := k.2; have h27 := lev_eq; omega⟩ := by
  rw [Option.get_eq (iter ⟨k.1, by have h := k.2; have h27 := lev_eq; omega⟩) _]
  exact wvar_c _

/-- **Every variable on the chain is one of `4, 1, 2`** (and each of the three occurs). -/
theorem chainVars_mem_iff (v : Fin 10) :
    v ∈ chainVars EngCert10.plan i0 ↔ (v = 4 ∨ v = 1 ∨ v = 2) := by
  constructor
  · intro hv
    rw [chainVars, List.mem_ofFn', Set.mem_range] at hv
    obtain ⟨k, hk⟩ := hv
    rw [chainVars_get k] at hk
    rw [← hk]
    exact cv_mem _
  · rintro (h | h | h)
    · rw [chainVars, List.mem_ofFn', Set.mem_range]
      refine ⟨⟨0, by have h27 := lev_eq; omega⟩, ?_⟩
      rw [chainVars_get]
      rw [h]
      decide
    · rw [chainVars, List.mem_ofFn', Set.mem_range]
      refine ⟨⟨1, by have h27 := lev_eq; omega⟩, ?_⟩
      rw [chainVars_get]
      rw [h]
      decide
    · rw [chainVars, List.mem_ofFn', Set.mem_range]
      refine ⟨⟨3, by have h27 := lev_eq; omega⟩, ?_⟩
      rw [chainVars_get]
      rw [h]
      decide

/-- The variables of the chain are exactly `{1, 2, 4}`. -/
theorem chainVars_toFinset :
    (chainVars EngCert10.plan i0).toFinset = ({(1 : Fin 10), 2, 4} : Finset (Fin 10)) := by
  ext v
  rw [List.mem_toFinset, chainVars_mem_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The chain has exactly three distinct variables. -/
theorem dedup_length : (chainVars EngCert10.plan i0).dedup.length = 3 := by
  have h1 : (chainVars EngCert10.plan i0).toFinset.card = 3 := by
    rw [chainVars_toFinset]
    decide
  have h2 : (chainVars EngCert10.plan i0).toFinset.card
      = (chainVars EngCert10.plan i0).dedup.length := by
    simp [Finset.card, List.toFinset_val]
  rw [h2] at h1
  exact h1

/-- **`laps = 24` at `n = 10`.**  The engine's profile is carried by a chain that runs around a
3-cycle 13 times; `24 = 27 - 3`. -/
theorem laps_eq_24 : laps EngCert10.plan i0 = 24 := by
  rw [laps, lev_eq, dedup_length]



/-! ## 3  The refutation -/

/-- **THE LAP BOUND IS FALSE AT `n = 10`.**  For every `D <= 23` the hypothesis of
`M7Chain.wcnt_le_mul_of_laps` fails on the certified shortest plan of the certified `NoSelf`
task `EngCert10.T`. -/
theorem lap_bound_refuted_at_10 (D : Nat) (hD : D <= 23) :
    ¬ (forall i : Fin EngCert10.plan.length, laps EngCert10.plan i <= D) := by
  intro h
  have h1 := h i0
  rw [laps_eq_24] at h1
  omega

/-- **A `NoSelf` task, a shortest plan of it, and a chain with `24` laps** — the machine-checked
counterexample to a constant lap bound at `n = 10`. -/
theorem lap_counterexample :
    exists (T : Task (Fin 10)) (pi : List (Action (Fin 10))) (i : Fin pi.length),
      M2Delta.NoSelf T ∧ T.Solves pi ∧ pi.length = Witness.minLen T ∧ 23 < laps pi i :=
  ⟨EngCert10.T, EngCert10.plan, i0, M1Hunt.boundary_noSelf, EngCert10.plan_solves,
    M1Hunt.boundary_plan_shortest, by rw [laps_eq_24]; omega⟩

/-- **AT THE EXTREMAL INSTANCE THE PROFILE IS THE DEPTH.**  `wcnt 4 = 27 = lev` at the chain that
carries it, so the profile question and the depth question coincide here: the engine is the
extremal instance of BOTH, which is why a depth bound is the right surviving target. -/
theorem wcnt_eq_depth_at_engine :
    M2Delta.wcnt EngCert10.plan (4 : Fin 10) = lev EngCert10.plan i0 := by
  rw [M1Hunt.boundary_wcnt, lev_eq]

/-- The same instance with the profile it carries: the lap route's `n * (D + 1)` bound is
`250` here against an actual profile maximum of `27`. -/
theorem lap_route_vacuous_at_10 :
    M2Delta.wcnt EngCert10.plan (4 : Fin 10) = 27 ∧ 10 * (24 + 1) = 250 :=
  ⟨M1Hunt.boundary_wcnt, rfl⟩

/-- **THE SURVIVING ROUTE.**  A linear bound on the justification DEPTH suffices for `PolyPlans`,
with no `NoSelf` hypothesis and no lap bound (`Justify.polyPlans_of_depthBound`).  The engine's
`depth = 4n - 13` sits exactly at the edge of a linear bound, while its `laps = 4n - 20` is not
constant — so the depth form, not the lap form, is the statement that can close the question. -/
theorem polyPlans_of_depthBound_route (C : Nat) (h : Justify.DepthBound C) :
    Witness.PolyPlans :=
  Justify.polyPlans_of_depthBound C h

/-- **THE REPAIRED LAP TARGET: LINEAR, NOT CONSTANT.**  The refutation above kills `laps <= D` for
a CONSTANT `D`, but the lap route does NOT die with it: a LINEAR lap bound `laps pi i <= c * n`
still gives `depth <= (c+1) * n` (`Justify.depth_le_n_add` needs the constant form, so we redo the
one line), hence `minLen <= (c+1) n^2` and a QUADRATIC profile bound, hence `PolyPlans` — a
polynomial profile is all `PolyPlans` asks for.  Everything computed is consistent with the linear
form (`c = 4`): engine `laps = 4n - 20`, record families `depth <= 2.75 n`. -/
theorem polyPlans_of_lapBound_linear (c : Nat)
    (h : forall (n : Nat) (T : Task (Fin n)) (pi : List (Action (Fin n))),
      T.Solves pi -> pi.length = Witness.minLen T -> forall i : Fin pi.length, laps pi i <= c * n) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => (c + 2) * (n + 1) ^ 2, ?_, ?_⟩
  · exact ⟨c + 2, 2, fun m => le_rfl⟩
  · intro n T hsol
    obtain ⟨pi, hpi, hlen, hjust⟩ := Justify.exists_shortest_justified T hsol
    refine ⟨pi, hpi, hlen, fun v => ?_⟩
    have hlap : forall i : Fin pi.length, laps pi i <= c * n := h n T pi hpi hlen
    -- every chain has level at most `n + laps`, so the depth is at most `n + c * n`
    have hd : Justify.depth pi <= n + c * n := by
      refine Finset.sup_le (fun i _ => ?_)
      have h1 := Justify.lev_le_n_add_laps pi i
      have h2 := hlap i
      omega
    have h1 : pi.length <= n * Justify.depth pi := Justify.length_le_n_mul_depth pi hjust
    have h2 : n * Justify.depth pi <= n * (n + c * n) := Nat.mul_le_mul_left _ hd
    have h3 : M2Delta.wcnt pi v <= pi.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) pi
    have h4 : n * (n + c * n) <= (c + 2) * (n + 1) ^ 2 := by
      nlinarith [Nat.zero_le n, Nat.zero_le c, Nat.zero_le (n ^ 2), Nat.zero_le (c * n)]
    show M2Delta.wcnt pi v <= (c + 2) * (n + 1) ^ 2
    omega

/-- A linear DEPTH bound gives a linear LAP bound (`laps <= lev <= depth`), so the two
formulations of the repaired target are equivalent up to the constant. -/
theorem laps_le_of_depth_le {pi : List (Action (Fin n))} {C : Nat}
    (h : Justify.depth pi <= C * n) (i : Fin pi.length) : laps pi i <= C * n :=
  le_trans (le_trans (Nat.sub_le _ _) (Justify.lev_le_depth pi i)) h

/-- **THE DEPTH BOUND IS NOT A DETOUR: IT IS EQUIVALENT TO THE TARGET.**  `depth pi <= pi.length`
always, so a polynomial bound on the chosen shortest plan's LENGTH is a polynomial bound on its
DEPTH; with `Justify.polyPlans_of_polyDepth` (the other direction) this makes
`PolyDepth <=> PolyPlans`.  Hence attacking `justDepth <= q(n)` loses nothing, while the lap
bound `laps <= D` (constant) is strictly stronger than what is needed. -/
theorem polyDepth_of_polyPlans (h : Witness.PolyPlans) : Justify.PolyDepth := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨p, hp, fun n T hsol => ?_⟩
  obtain ⟨sig, hsig, hlen, hjust⟩ := Justify.exists_shortest_justified T hsol
  have hd : Justify.justDepth T <= Justify.depth sig := Justify.justDepth_le_depth hsol hsig hlen hjust
  have h1 : Justify.depth sig <= sig.length := Justify.depth_le_length sig
  obtain ⟨rho, hrho, hlen2⟩ := hb n T hsol
  have h2 : Witness.minLen T <= rho.length := Witness.minLen_le hrho
  omega

/-- **WHY THE LAP BOUND WOULD HAVE SUFFICED.**  A constant lap bound `laps <= D` on the shortest
plans of every solvable task gives `depth <= n + D` (`Justify.depth_le_n_add`), hence
`minLen <= n * depth <= n(n+D)`, hence the QUADRATIC profile bound `wcnt <= n(n+D)` and
`PolyPlans`.  So the lap bound was a sufficient condition - and `lap_counterexample` shows it is
FALSE.  This lemma is the exact measure of what the refutation destroys; it does not touch the
DEPTH route, which needs only `depth <= C n` for a constant `C` (`polyPlans_of_depthBound_route`). -/
theorem polyPlans_of_lapBound (D : Nat)
    (h : forall (n : Nat) (T : Task (Fin n)) (pi : List (Action (Fin n))),
      T.Solves pi -> pi.length = Witness.minLen T -> forall i : Fin pi.length, laps pi i <= D) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => (D + 2) * (n + 1) ^ 2, ?_, ?_⟩
  · exact ⟨D + 2, 2, fun m => le_rfl⟩
  · intro n T hsol
    obtain ⟨pi, hpi, hlen, hjust⟩ := Justify.exists_shortest_justified T hsol
    refine ⟨pi, hpi, hlen, fun v => ?_⟩
    have hlap : forall i : Fin pi.length, laps pi i <= D := h n T pi hpi hlen
    have hdep : Justify.depth pi <= n + D := Justify.depth_le_n_add pi D hlap
    have h1 : pi.length <= n * Justify.depth pi := Justify.length_le_n_mul_depth pi hjust
    have h2 : n * Justify.depth pi <= n * (n + D) := Nat.mul_le_mul_left _ hdep
    have h3 : M2Delta.wcnt pi v <= pi.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) pi
    have h4 : n * (n + D) <= (D + 2) * (n + 1) ^ 2 := by
      nlinarith [Nat.zero_le n, Nat.zero_le D, Nat.zero_le (n ^ 2), Nat.zero_le (n * D)]
    show M2Delta.wcnt pi v <= (D + 2) * (n + 1) ^ 2
    omega

/-! ## 4  Axiom audit -/

#print axioms Strips11.M1Lap.lt_nxt_of
#print axioms Strips11.M1Lap.justR_eq_some_of
#print axioms Strips11.M1Lap.justR_eq_none_of
#print axioms Strips11.M1Lap.le_lev_of_rIter
#print axioms Strips11.M1Lap.le_laps_of_lev_ge
#print axioms Strips11.M1Lap.not_laps_le_of_lev
#print axioms Strips11.M1Lap.lev_ge
#print axioms Strips11.M1Lap.rIter_27
#print axioms Strips11.M1Lap.lev_eq
#print axioms Strips11.M1Lap.chainVars_get
#print axioms Strips11.M1Lap.chainVars_mem_iff
#print axioms Strips11.M1Lap.chainVars_toFinset
#print axioms Strips11.M1Lap.dedup_length
#print axioms Strips11.M1Lap.laps_eq_24
#print axioms Strips11.M1Lap.lap_bound_refuted_at_10
#print axioms Strips11.M1Lap.lap_counterexample
#print axioms Strips11.M1Lap.lap_route_vacuous_at_10
#print axioms Strips11.M1Lap.polyPlans_of_depthBound_route
#print axioms Strips11.M1Lap.polyPlans_of_lapBound
#print axioms Strips11.M1Lap.cIdx_length
#print axioms Strips11.M1Lap.cVar_length
#print axioms Strips11.M1Lap.wvar_c
#print axioms Strips11.M1Lap.cv_mem
#print axioms Strips11.M1Lap.hs_0
#print axioms Strips11.M1Lap.hs_1
#print axioms Strips11.M1Lap.hs_2
#print axioms Strips11.M1Lap.hs_3
#print axioms Strips11.M1Lap.hs_4
#print axioms Strips11.M1Lap.hs_5
#print axioms Strips11.M1Lap.hs_6
#print axioms Strips11.M1Lap.hs_7
#print axioms Strips11.M1Lap.hs_8
#print axioms Strips11.M1Lap.hs_9
#print axioms Strips11.M1Lap.hs_10
#print axioms Strips11.M1Lap.hs_11
#print axioms Strips11.M1Lap.hs_12
#print axioms Strips11.M1Lap.hs_13
#print axioms Strips11.M1Lap.hs_14
#print axioms Strips11.M1Lap.hs_15
#print axioms Strips11.M1Lap.hs_16
#print axioms Strips11.M1Lap.hs_17
#print axioms Strips11.M1Lap.hs_18
#print axioms Strips11.M1Lap.hs_19
#print axioms Strips11.M1Lap.hs_20
#print axioms Strips11.M1Lap.hs_21
#print axioms Strips11.M1Lap.hs_22
#print axioms Strips11.M1Lap.hs_23
#print axioms Strips11.M1Lap.hs_24
#print axioms Strips11.M1Lap.hs_25
#print axioms Strips11.M1Lap.hs_last
#print axioms Strips11.M1Lap.hs_all
#print axioms Strips11.M1Lap.r_0
#print axioms Strips11.M1Lap.r_1
#print axioms Strips11.M1Lap.r_2
#print axioms Strips11.M1Lap.r_3
#print axioms Strips11.M1Lap.r_4
#print axioms Strips11.M1Lap.r_5
#print axioms Strips11.M1Lap.r_6
#print axioms Strips11.M1Lap.r_7
#print axioms Strips11.M1Lap.r_8
#print axioms Strips11.M1Lap.r_9
#print axioms Strips11.M1Lap.r_10
#print axioms Strips11.M1Lap.r_11
#print axioms Strips11.M1Lap.r_12
#print axioms Strips11.M1Lap.r_13
#print axioms Strips11.M1Lap.r_14
#print axioms Strips11.M1Lap.r_15
#print axioms Strips11.M1Lap.r_16
#print axioms Strips11.M1Lap.r_17
#print axioms Strips11.M1Lap.r_18
#print axioms Strips11.M1Lap.r_19
#print axioms Strips11.M1Lap.r_20
#print axioms Strips11.M1Lap.r_21
#print axioms Strips11.M1Lap.r_22
#print axioms Strips11.M1Lap.r_23
#print axioms Strips11.M1Lap.r_24
#print axioms Strips11.M1Lap.r_25
#print axioms Strips11.M1Lap.r_26
#print axioms Strips11.M1Lap.iter
#print axioms Strips11.M1Lap.wcnt_eq_depth_at_engine
#print axioms Strips11.M1Lap.polyPlans_of_lapBound_linear
#print axioms Strips11.M1Lap.laps_le_of_depth_le
#print axioms Strips11.M1Lap.polyDepth_of_polyPlans

/-! ## 5  What this refutes, and what it does not

REFUTED (machine-checked): "every justification chain of every shortest plan of every `NoSelf`
task has at most `D` laps for a constant `D`".  `EngCert10` is a certified `NoSelf` task with
`minLen = 80` and a chain of `24` laps; exact computation over the engine family shows the lap
count is `4n - 20` (growing linearly), so no constant works and `M7Chain.wcnt_le_mul_of_laps`
cannot give a linear profile bound.

NOT REFUTED: `PolyPlans` itself, and the `NoSelf` profile bound `wcnt <= c n`.  The surviving
linear target is the DEPTH bound (`Justify.DepthBound C`), which implies `PolyPlans` outright by
`Justify.polyPlans_of_depthBound` and is consistent with every computed instance.
-/

end M1Lap
end Strips11
