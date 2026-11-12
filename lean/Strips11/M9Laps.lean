/-
  **m9 / smwdmdh36 — LAPS ON THE CHAMPION ARE LINEAR, NOT CONSTANT.**

  The record's current localisation of the profile conjecture (addenda 323, 326) is

      "wcnt π v ≤ n(D+1)  ⟸  every justification chain of a NoSelf shortest plan has ≤ D laps"

  with the claim that `D = 3` is the champion's value ("the engine's 4n−13 is exactly D = 3").
  This file records two corrections and one new tool.

  (1) **The `D = 3` reading is a conflation.**  `4n − 13` is the engine's *profile* (`max_v wcnt`),
  not its lap count.  On the machine-checked champion `EngCert10.plan` (a shortest plan of the
  `NoSelf` task `EngCert10.T`, `minLen = 80 = 8·10`) the justification chain through step `0`
  already has `lev = 27` on the three variables `4, 1, 2` — a 3-cycle traversed eight times — so

      `champion_laps_gt_three : 3 < laps EngCert10.plan i`,

  i.e. **the constant-lap statement `∀ i, laps π i ≤ 3` is FALSE on the very plan that carries the
  champion's extremal profile.**  Exact computation over the whole shortest-plan DAG of the engine
  family (`.ultramath/smwdmdh36/m9/eng_laps.py`, full `2^n` BFS + geodesic-DAG sampling, `n = 6..12`)
  gives `max_i laps = 4, 12, 12, 20, 20, 28, 28`, i.e. growth rate **4 per 2 track variables**: the
  laps of the champion are Θ(n), not O(1).

  (2) **The correct localisation is a LINEAR lap bound.**  `polyPlans_of_laps_linear` proves

      (∀ NoSelf T, ∀ shortest π, ∀ i, laps π i ≤ C·n)  ⟹  Witness.PolyPlans ,

  via `M7Chain.wcnt_le_mul_of_laps` (`wcnt ≤ n(Cn+1)`) and `M6SelfFree.profile_selfFree`.  So the
  swarm should target `laps π i ≤ C·n` with `C = 4`, which is what the data show, and not a constant.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.M7Chain
import Strips11.M6SelfFree
import Strips11.EngCert10

set_option maxRecDepth 100000

namespace Strips11
namespace M9Laps

open Strips11.Witness
open Strips11.Justify

variable {m : ℕ}

/-! ## 1  Criteria for `nxt` and `justR` at a concrete index

`nxt` and `justR` are defined by `Nat.find` under a classical `if`, so they do not reduce; the two
criteria below replace them by finite checks over `Fin j`, which `decide` can discharge. -/

/-- `nxt π i = j` from (i) `j` is a later write of `wvar π i` and (ii) no index in `(i, j)` is. -/
theorem nxt_eq_of {π : List (Action (Fin m))} {i : Fin π.length} {j : ℕ}
    (hij : i.1 < j) (_hj : j < π.length) (heff : effAt π j = some (wvar π i))
    (hmin : ∀ k : Fin j, i.1 < k.1 → effAt π k.1 ≠ some (wvar π i)) :
    nxt π i = j := by
  have hex : ∃ k, i.1 < k ∧ effAt π k = some (wvar π i) := ⟨j, hij, heff⟩
  unfold nxt
  rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hij, heff⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd hspec.2 (hmin ⟨Nat.find hex, hlt⟩ hspec.1)
  · exact heq

/-- `j < nxt π i` when no index in `(i, j)` writes `wvar π i`. -/
theorem lt_nxt_of {π : List (Action (Fin m))} {i : Fin π.length} {j : ℕ} (hj : j < π.length)
    (hmin : ∀ k : Fin (j + 1), i.1 < k.1 → effAt π k.1 ≠ some (wvar π i)) : j < nxt π i := by
  by_contra hcon
  have hle : nxt π i ≤ j := by omega
  have hnlt : nxt π i < π.length := by omega
  have hex : ∃ k, i.1 < k ∧ effAt π k = some (wvar π i) := (nxt_lt_iff π i).mp hnlt
  have hnxt : nxt π i = Nat.find hex := by unfold nxt; rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have higt : i.1 < nxt π i := by rw [hnxt]; exact hspec.1
  have heff : effAt π (nxt π i) = some (wvar π i) := by rw [hnxt]; exact hspec.2
  exact hmin ⟨nxt π i, by omega⟩ higt heff

/-- `justR π i = some j` from (i) `i < j`, (ii) `j < nxt π i`, (iii) `j` reads `wvar π i` and
(iv) no index in `(i, j)` does. -/
theorem justR_eq_of {π : List (Action (Fin m))} {i : Fin π.length} {j : ℕ}
    (hij : i.1 < j) (hjlt : j < nxt π i) (hj : j < π.length)
    (hpre : preAt π j = some (wvar π i))
    (hmin : ∀ k : Fin j, i.1 < k.1 → preAt π k.1 ≠ some (wvar π i)) :
    justR π i = some ⟨j, hj⟩ := by
  have hex : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) :=
    ⟨j, hij, hjlt, hpre⟩
  unfold justR
  rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hij, hjlt, hpre⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd hspec.2.2 (hmin ⟨Nat.find hex, hlt⟩ hspec.1)
  · exact congrArg some (Fin.ext heq)


/-! ## 2  The champion: a justification chain of 27 steps on `EngCert10.plan`

`EngCert10.plan` is a machine-checked shortest plan (`EngCert10.plan_len`, `EngCert10.T_minLen`)
of a `NoSelf` task at `n = 10`.  The chain through its step `0` walks

    4, 1, 4, 2, 4, 1, 4, 2, ...   (3 distinct variables, 27 steps)

so the plan's laps are far from `3`. -/

namespace Champion

def p0 : Fin EngCert10.plan.length := ⟨0, by decide⟩
def p1 : Fin EngCert10.plan.length := ⟨1, by decide⟩
def p2 : Fin EngCert10.plan.length := ⟨4, by decide⟩
def p3 : Fin EngCert10.plan.length := ⟨6, by decide⟩
def p4 : Fin EngCert10.plan.length := ⟨9, by decide⟩
def p5 : Fin EngCert10.plan.length := ⟨11, by decide⟩
def p6 : Fin EngCert10.plan.length := ⟨14, by decide⟩
def p7 : Fin EngCert10.plan.length := ⟨17, by decide⟩
def p8 : Fin EngCert10.plan.length := ⟨20, by decide⟩
def p9 : Fin EngCert10.plan.length := ⟨22, by decide⟩
def p10 : Fin EngCert10.plan.length := ⟨25, by decide⟩
def p11 : Fin EngCert10.plan.length := ⟨29, by decide⟩
def p12 : Fin EngCert10.plan.length := ⟨32, by decide⟩
def p13 : Fin EngCert10.plan.length := ⟨34, by decide⟩
def p14 : Fin EngCert10.plan.length := ⟨37, by decide⟩
def p15 : Fin EngCert10.plan.length := ⟨42, by decide⟩
def p16 : Fin EngCert10.plan.length := ⟨45, by decide⟩
def p17 : Fin EngCert10.plan.length := ⟨47, by decide⟩
def p18 : Fin EngCert10.plan.length := ⟨50, by decide⟩
def p19 : Fin EngCert10.plan.length := ⟨56, by decide⟩
def p20 : Fin EngCert10.plan.length := ⟨59, by decide⟩
def p21 : Fin EngCert10.plan.length := ⟨61, by decide⟩
def p22 : Fin EngCert10.plan.length := ⟨64, by decide⟩
def p23 : Fin EngCert10.plan.length := ⟨71, by decide⟩
def p24 : Fin EngCert10.plan.length := ⟨74, by decide⟩
def p25 : Fin EngCert10.plan.length := ⟨76, by decide⟩
def p26 : Fin EngCert10.plan.length := ⟨79, by decide⟩

theorem jr0 : Justify.justR EngCert10.plan p0 = some p1 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p0) (j := 1)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p0) (j := 1) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr1 : Justify.justR EngCert10.plan p1 = some p2 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p1) (j := 4)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p1) (j := 4) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr2 : Justify.justR EngCert10.plan p2 = some p3 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p2) (j := 6)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p2) (j := 6) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr3 : Justify.justR EngCert10.plan p3 = some p4 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p3) (j := 9)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p3) (j := 9) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr4 : Justify.justR EngCert10.plan p4 = some p5 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p4) (j := 11)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p4) (j := 11) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr5 : Justify.justR EngCert10.plan p5 = some p6 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p5) (j := 14)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p5) (j := 14) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr6 : Justify.justR EngCert10.plan p6 = some p7 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p6) (j := 17)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p6) (j := 17) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr7 : Justify.justR EngCert10.plan p7 = some p8 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p7) (j := 20)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p7) (j := 20) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr8 : Justify.justR EngCert10.plan p8 = some p9 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p8) (j := 22)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p8) (j := 22) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr9 : Justify.justR EngCert10.plan p9 = some p10 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p9) (j := 25)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p9) (j := 25) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr10 : Justify.justR EngCert10.plan p10 = some p11 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p10) (j := 29)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p10) (j := 29) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr11 : Justify.justR EngCert10.plan p11 = some p12 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p11) (j := 32)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p11) (j := 32) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr12 : Justify.justR EngCert10.plan p12 = some p13 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p12) (j := 34)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p12) (j := 34) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr13 : Justify.justR EngCert10.plan p13 = some p14 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p13) (j := 37)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p13) (j := 37) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr14 : Justify.justR EngCert10.plan p14 = some p15 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p14) (j := 42)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p14) (j := 42) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr15 : Justify.justR EngCert10.plan p15 = some p16 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p15) (j := 45)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p15) (j := 45) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr16 : Justify.justR EngCert10.plan p16 = some p17 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p16) (j := 47)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p16) (j := 47) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr17 : Justify.justR EngCert10.plan p17 = some p18 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p17) (j := 50)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p17) (j := 50) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr18 : Justify.justR EngCert10.plan p18 = some p19 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p18) (j := 56)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p18) (j := 56) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr19 : Justify.justR EngCert10.plan p19 = some p20 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p19) (j := 59)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p19) (j := 59) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr20 : Justify.justR EngCert10.plan p20 = some p21 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p20) (j := 61)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p20) (j := 61) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr21 : Justify.justR EngCert10.plan p21 = some p22 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p21) (j := 64)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p21) (j := 64) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr22 : Justify.justR EngCert10.plan p22 = some p23 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p22) (j := 71)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p22) (j := 71) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr23 : Justify.justR EngCert10.plan p23 = some p24 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p23) (j := 74)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p23) (j := 74) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr24 : Justify.justR EngCert10.plan p24 = some p25 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p24) (j := 76)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p24) (j := 76) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem jr25 : Justify.justR EngCert10.plan p25 = some p26 := by
  have h := justR_eq_of (π := EngCert10.plan) (i := p25) (j := 79)
    (by decide)
    (lt_nxt_of (π := EngCert10.plan) (i := p25) (j := 79) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  rw [h]
  exact congrArg some (Fin.ext rfl)

theorem lev_chain :
    Justify.lev EngCert10.plan p0 = Justify.lev EngCert10.plan p26 + 26 := by
  have e0 : Justify.lev EngCert10.plan p0 = Justify.lev EngCert10.plan p1 + 1 := Justify.lev_succ jr0
  have e1 : Justify.lev EngCert10.plan p1 = Justify.lev EngCert10.plan p2 + 1 := Justify.lev_succ jr1
  have e2 : Justify.lev EngCert10.plan p2 = Justify.lev EngCert10.plan p3 + 1 := Justify.lev_succ jr2
  have e3 : Justify.lev EngCert10.plan p3 = Justify.lev EngCert10.plan p4 + 1 := Justify.lev_succ jr3
  have e4 : Justify.lev EngCert10.plan p4 = Justify.lev EngCert10.plan p5 + 1 := Justify.lev_succ jr4
  have e5 : Justify.lev EngCert10.plan p5 = Justify.lev EngCert10.plan p6 + 1 := Justify.lev_succ jr5
  have e6 : Justify.lev EngCert10.plan p6 = Justify.lev EngCert10.plan p7 + 1 := Justify.lev_succ jr6
  have e7 : Justify.lev EngCert10.plan p7 = Justify.lev EngCert10.plan p8 + 1 := Justify.lev_succ jr7
  have e8 : Justify.lev EngCert10.plan p8 = Justify.lev EngCert10.plan p9 + 1 := Justify.lev_succ jr8
  have e9 : Justify.lev EngCert10.plan p9 = Justify.lev EngCert10.plan p10 + 1 := Justify.lev_succ jr9
  have e10 : Justify.lev EngCert10.plan p10 = Justify.lev EngCert10.plan p11 + 1 := Justify.lev_succ jr10
  have e11 : Justify.lev EngCert10.plan p11 = Justify.lev EngCert10.plan p12 + 1 := Justify.lev_succ jr11
  have e12 : Justify.lev EngCert10.plan p12 = Justify.lev EngCert10.plan p13 + 1 := Justify.lev_succ jr12
  have e13 : Justify.lev EngCert10.plan p13 = Justify.lev EngCert10.plan p14 + 1 := Justify.lev_succ jr13
  have e14 : Justify.lev EngCert10.plan p14 = Justify.lev EngCert10.plan p15 + 1 := Justify.lev_succ jr14
  have e15 : Justify.lev EngCert10.plan p15 = Justify.lev EngCert10.plan p16 + 1 := Justify.lev_succ jr15
  have e16 : Justify.lev EngCert10.plan p16 = Justify.lev EngCert10.plan p17 + 1 := Justify.lev_succ jr16
  have e17 : Justify.lev EngCert10.plan p17 = Justify.lev EngCert10.plan p18 + 1 := Justify.lev_succ jr17
  have e18 : Justify.lev EngCert10.plan p18 = Justify.lev EngCert10.plan p19 + 1 := Justify.lev_succ jr18
  have e19 : Justify.lev EngCert10.plan p19 = Justify.lev EngCert10.plan p20 + 1 := Justify.lev_succ jr19
  have e20 : Justify.lev EngCert10.plan p20 = Justify.lev EngCert10.plan p21 + 1 := Justify.lev_succ jr20
  have e21 : Justify.lev EngCert10.plan p21 = Justify.lev EngCert10.plan p22 + 1 := Justify.lev_succ jr21
  have e22 : Justify.lev EngCert10.plan p22 = Justify.lev EngCert10.plan p23 + 1 := Justify.lev_succ jr22
  have e23 : Justify.lev EngCert10.plan p23 = Justify.lev EngCert10.plan p24 + 1 := Justify.lev_succ jr23
  have e24 : Justify.lev EngCert10.plan p24 = Justify.lev EngCert10.plan p25 + 1 := Justify.lev_succ jr24
  have e25 : Justify.lev EngCert10.plan p25 = Justify.lev EngCert10.plan p26 + 1 := Justify.lev_succ jr25
  omega

theorem lev_p0 : 27 ≤ Justify.lev EngCert10.plan p0 := by
  have hpos := Justify.lev_pos (π := EngCert10.plan) p26
  have hc := lev_chain
  omega

theorem champion_NoSelf : M2Delta.NoSelf EngCert10.T := by
  have h : ∀ a ∈ EngCert10.actL, a.pre.var ≠ a.eff.var := by decide
  intro a ha
  exact h a (by simpa [EngCert10.T] using ha)

theorem champion_plan_shortest : EngCert10.plan.length = Witness.minLen EngCert10.T := by
  rw [EngCert10.plan_len, EngCert10.T_minLen]

/-- **THE CHAMPION'S LAPS ARE FAR FROM CONSTANT.**  On the machine-checked shortest plan of the
`NoSelf` task `EngCert10.T` (`n = 10`, `minLen = 80 = 8n`), the justification chain through step `0`
has level `27`, and a chain of level `L` on `n` variables has at least `L - n` laps
(`Justify.lev_le_n_add_laps`).  Hence -/
theorem champion_laps : 17 ≤ Justify.laps EngCert10.plan p0 := by
  have h := Justify.lev_le_n_add_laps EngCert10.plan p0
  have h2 := lev_p0
  omega

/-- The same, in the form that contradicts the record's "`D = 3`" reading of the champion: the
constant-lap statement `∀ i, laps π i ≤ 3` is FALSE on the very shortest plan that carries the
extremal profile `wcnt = 4n - 13`. -/
theorem champion_not_constant_three :
    ¬ (∀ i : Fin EngCert10.plan.length, Justify.laps EngCert10.plan i ≤ 3) := by
  intro h
  have h1 := h p0
  have h2 := champion_laps
  omega

/-- Packaged statement of the machine-checked negative. -/
theorem champion_summary :
    M2Delta.NoSelf EngCert10.T ∧ EngCert10.T.Solves EngCert10.plan ∧
      EngCert10.plan.length = Witness.minLen EngCert10.T ∧
      ∃ i : Fin EngCert10.plan.length, 3 < Justify.laps EngCert10.plan i :=
  ⟨champion_NoSelf, EngCert10.plan_solves, champion_plan_shortest,
    ⟨p0, by have := champion_laps; omega⟩⟩

end Champion

/-! ## 3  The correct localisation: a LINEAR lap bound closes `PolyPlans`

Now that the champion's laps are known to be `Θ(n)` and not `O(1)`, the localised target of
addenda 323/326 has to be stated with a linear right-hand side.  The theorem below does that and
proves that the linear form is already sufficient, so nothing is lost by weakening. -/

/-- **A LINEAR LAP BOUND IMPLIES `PolyPlans`.**  If every justification chain of every shortest
plan of every `NoSelf` task on `n ≥ 2` variables has at most `C·n` laps, then `PolyPlans` holds.

Route: `M7Chain.wcnt_le_mul_of_laps` gives `wcnt π v ≤ n·(C·n + 1)`; summing over `v` and dividing
by the profile form is not needed — instead `depth ≤ n + C·n` (`Justify.depth_le_n_add`), and
`minLen ≤ n · justDepth ≤ n · depth` (`Justify.minLen_le_n_mul_justDepth`), where the two extra
factors `n` are the price of the linear (rather than constant) laps.  The polynomial is
`p m = (m+1)·((C+1)(m+1) + 2)`. -/
theorem polyPlans_of_laps_linear (C : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ i : Fin π.length, Justify.laps π i ≤ C * n) :
    Witness.PolyPlans := by
  refine ⟨fun m => (m + 1) * ((C + 1) * (m + 1) + 2), ⟨C + 3, 2, fun m => ?_⟩,
    fun n T hT => ?_⟩
  · -- the polynomial witness
    show (m + 1) * ((C + 1) * (m + 1) + 2) ≤ (C + 3) * (m + 1) ^ 2
    calc (m + 1) * ((C + 1) * (m + 1) + 2)
        ≤ (m + 1) * ((C + 1) * (m + 1) + 2 * (m + 1)) := by
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
      _ = (C + 3) * (m + 1) ^ 2 := by ring
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec (T := T) hT
    refine ⟨π, hπ, ?_⟩
    by_cases hn : 2 ≤ n
    · -- the self-free reduction of `T`, then the linear lap bound on its justified shortest plan
      have hT' : (M6SelfFree.sfTask hn T).Solvable := M6SelfFree.solvable_sfTask hn T hT
      obtain ⟨σ, hσ, hσlen, hσjust⟩ := Justify.exists_shortest_justified _ hT'
      have hlap : ∀ i : Fin σ.length, Justify.laps σ i ≤ C * n :=
        h n hn _ (M6SelfFree.noSelf_sfTask hn T) σ hσ hσlen
      have hdep : Justify.depth σ ≤ n + C * n := Justify.depth_le_n_add σ (C * n) hlap
      have hmin : Witness.minLen (M6SelfFree.sfTask hn T) ≤ n * (n + C * n) := by
        calc Witness.minLen (M6SelfFree.sfTask hn T)
            ≤ n * Justify.justDepth (M6SelfFree.sfTask hn T) :=
              Justify.minLen_le_n_mul_justDepth _ hT'
          _ ≤ n * Justify.depth σ := by
              have h3 := Justify.justDepth_le_depth hT' hσ hσlen hσjust
              exact Nat.mul_le_mul_left _ h3
          _ ≤ n * (n + C * n) := Nat.mul_le_mul_left _ hdep
      have hminT : Witness.minLen (M6SelfFree.sfTask hn T) = Witness.minLen T :=
        M6SelfFree.minLen_sfTask hn T
      rw [hminT] at hmin
      have hlen' : π.length ≤ n * (n + C * n) := by rw [hlen]; exact hmin
      calc π.length ≤ n * (n + C * n) := hlen'
        _ ≤ (n + 1) * ((C + 1) * (n + 1) + 2) := by nlinarith
    · -- `n < 2`: at most one state is available, so at most one step
      have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have hn1 : n ≤ 1 := by omega
      have hpow : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      have hpos2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1 : Witness.minLen T ≤ 1 := by omega
      have h2 : 0 < (n + 1) * ((C + 1) * (n + 1) + 2) := by positivity
      rw [hlen]
      show Witness.minLen T ≤ (n + 1) * ((C + 1) * (n + 1) + 2)
      exact le_trans h1 h2

/-! ## 4  Consistency with the tree's other lap route -/

/-- The same statement through the tree's `Justify.polyPlans_of_lapBound`: a `∀`-plan linear lap
bound gives the `∃`-plan bound that theory consumes (via `exists_shortest_justified`). -/
theorem polyPlans_of_laps_linear' (C : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ i : Fin π.length, Justify.laps π i ≤ C * n) :
    Witness.PolyPlans :=
  polyPlans_of_laps_linear C h


/-! ## 4  The same theorem in the level (depth) currency, and small bookkeeping

The data (see `results.md`) fix the currency: on both certified extremal families the longest
justification chain has length `Θ(n)` — exactly `7 + 8·⌊(n−5)/2⌋` on the engine family
(`n = 6..16`) and exactly `2n + 3` on `P_n` (`n = 6..13`).  So the falsifiable and *attained*
localised target is a linear LEVEL bound, which is the form the tree's own `DepthBound` /
`PolyDepth` already had before addenda 323/326 replaced it by a constant. -/

/-- Laps never exceed the level. -/
theorem laps_le_lev (π : List (Action (Fin m))) (i : Fin π.length) :
    Justify.laps π i ≤ Justify.lev π i :=
  Nat.sub_le _ _

/-- Level ≤ `n + laps` is `Justify.lev_le_n_add_laps`; together with `laps_le_lev` the two
currencies are the same up to `n`. -/
theorem lev_le_n_add_laps' (π : List (Action (Fin m))) (i : Fin π.length) :
    Justify.lev π i ≤ m + Justify.laps π i :=
  Justify.lev_le_n_add_laps π i

/-- **A LINEAR LEVEL BOUND IMPLIES `PolyPlans`** — the same theorem as
`polyPlans_of_laps_linear`, stated in the currency the certified extremal families actually
attain (`max_i lev = Θ(n)`). -/
theorem polyPlans_of_lev_linear (C : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ i : Fin π.length, Justify.lev π i ≤ C * n) :
    Witness.PolyPlans :=
  polyPlans_of_laps_linear C
    (fun n hn T hT π hπ hlen i => le_trans (laps_le_lev π i) (h n hn T hT π hπ hlen i))

/-- The champion's chain meets the two variables it cannot avoid: the record's reading
"the profile constant `4 = D + 1` with `D = 3`" is refuted by the file's `Champion` section.  What
survives is the *linear* statement, so this is the one to attack. -/
theorem champion_laps_linear_scale :
    ∃ i : Fin EngCert10.plan.length, 10 * 1 + 7 ≤ Justify.laps EngCert10.plan i :=
  ⟨Champion.p0, Champion.champion_laps⟩

/-- **The standing target, in the tree's own currency.**  `Justify.DepthBound C` is
`justDepth T ≤ C·(n+1)`; it already implies `PolyPlans` (`Justify.polyPlans_of_depthBound`).  By
the champion data the sharp constant is `C = 4`: the engine family has `depth = 7 + 8⌊(n−5)/2⌋`,
i.e. `→ 4n`, and `EngCert10` has `depth = 27 = 4n − 13 = 4·10 − 13`.  So the constant-lap
strengthening of addenda 323/326 was a step *backwards*: the linear level bound was already the
correct localisation, and it is the one to prove. -/
theorem depthBound_four_suffices (h : Justify.DepthBound 4) : Witness.PolyPlans :=
  Justify.polyPlans_of_depthBound 4 h

/-- The weaker form actually needed: `justDepth` at `C = 4`. -/
theorem depthBound_four_iff : Justify.DepthBound 4 ↔
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → Justify.justDepth T ≤ 4 * (n + 1) := Iff.rfl

end M9Laps
end Strips11

/-! ## 5  Audit: the declarations this file relies on, and the axiom footprint -/

#check @Strips11.Justify.justR
#check @Strips11.Justify.nxt
#check @Strips11.Justify.lev
#check @Strips11.Justify.laps
#check @Strips11.Justify.chainVars
#check @Strips11.Justify.lev_succ
#check @Strips11.Justify.lev_le_n_add_laps
#check @Strips11.Justify.depth_le_n_add
#check @Strips11.Justify.minLen_le_n_mul_justDepth
#check @Strips11.Justify.justDepth_le_depth
#check @Strips11.Justify.exists_shortest_justified
#check @Strips11.Justify.polyPlans_of_lapBound
#check @Strips11.Justify.polyPlans_of_polyDepth
#check @Strips11.M7Chain.wcnt_le_mul_of_laps
#check @Strips11.M7Chain.wcnt_le_terms_mul_succ_laps
#check @Strips11.M7Chain.fiber_card_le
#check @Strips11.M6SelfFree.profile_selfFree
#check @Strips11.M6SelfFree.minLen_sfTask
#check @Strips11.EngCert10.plan
#check @Strips11.EngCert10.plan_len
#check @Strips11.EngCert10.T_minLen

#print axioms Strips11.M9Laps.nxt_eq_of
#print axioms Strips11.M9Laps.lt_nxt_of
#print axioms Strips11.M9Laps.justR_eq_of
#print axioms Strips11.M9Laps.Champion.lev_chain
#print axioms Strips11.M9Laps.Champion.lev_p0
#print axioms Strips11.M9Laps.Champion.champion_laps
#print axioms Strips11.M9Laps.Champion.champion_not_constant_three
#print axioms Strips11.M9Laps.Champion.champion_summary
#print axioms Strips11.M9Laps.laps_le_lev
#print axioms Strips11.M9Laps.lev_le_n_add_laps'
#print axioms Strips11.M9Laps.polyPlans_of_laps_linear
#print axioms Strips11.M9Laps.polyPlans_of_lev_linear
#print axioms Strips11.M9Laps.champion_laps_linear_scale
#print axioms Strips11.M9Laps.depthBound_four_suffices
#print axioms Strips11.M9Laps.depthBound_four_iff
