import Strips11.Pn9
import Strips11.ACap
import Strips11.SCCReduction

/-!
  **THE `n = 9` SINGLE-CLASS RECORD IS AT LEAST `56`, NOT `54`** (independent count, swarm smw96ztbe m5).

  `Strips11.Pn9.P9_minLen : minLen Pn9.P9 = 56` is machine-checked (addendum 172), and this file
  machine-checks `SCCRed.OneClass Pn9.P9`, i.e. `P_9` is a frontier instance.  Hence the
  single-class ladder entry at `n = 9` is `>= 56 > 54`, so addendum 224(3)'s "new single-class
  record 54 at n = 9" is not a record; `M3Rec9.T` (54) is strictly below `P_9` (56).

  Nothing here is new mathematics: it is the comparison addendum 224 did not make (it compared
  54 against VCP9's 51 and gateT 8's 53, not against `P_9`).  Axioms: propext, Classical.choice,
  Quot.sound.
-/

namespace Strips11
namespace M5Pn9

open Strips11.Pn9
open Witness
open Strips11.ACap
open Strips11.SCCRed

local instance : Fintype (Action (Fin 9)) :=
  Fintype.ofEquiv (Lit (Fin 9) × Lit (Fin 9))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

theorem hdep_0_1 : Dep P9 ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_1_2 : Dep P9 ⟨1, by omega⟩ ⟨2, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_2_0 : Dep P9 ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_2_3 : Dep P9 ⟨2, by omega⟩ ⟨3, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_3_4 : Dep P9 ⟨3, by omega⟩ ⟨4, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_4_5 : Dep P9 ⟨4, by omega⟩ ⟨5, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_5_6 : Dep P9 ⟨5, by omega⟩ ⟨6, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_6_7 : Dep P9 ⟨6, by omega⟩ ⟨7, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_7_8 : Dep P9 ⟨7, by omega⟩ ⟨8, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_8_0 : Dep P9 ⟨8, by omega⟩ ⟨0, by omega⟩ := by unfold ACap.Dep; decide

theorem chain_0_0 : DepReach P9 ⟨0, by omega⟩ ⟨0, by omega⟩ := depReach_refl _ _
theorem chain_0_1 : DepReach P9 ⟨0, by omega⟩ ⟨1, by omega⟩ := dep_single (hdep_0_1)
theorem chain_0_2 : DepReach P9 ⟨0, by omega⟩ ⟨2, by omega⟩ := (dep_single (hdep_0_1)).tail (hdep_1_2)
theorem chain_0_3 : DepReach P9 ⟨0, by omega⟩ ⟨3, by omega⟩ := ((dep_single (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)
theorem chain_0_4 : DepReach P9 ⟨0, by omega⟩ ⟨4, by omega⟩ := (((dep_single (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)
theorem chain_0_5 : DepReach P9 ⟨0, by omega⟩ ⟨5, by omega⟩ := ((((dep_single (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)
theorem chain_0_6 : DepReach P9 ⟨0, by omega⟩ ⟨6, by omega⟩ := (((((dep_single (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)
theorem chain_0_7 : DepReach P9 ⟨0, by omega⟩ ⟨7, by omega⟩ := ((((((dep_single (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)
theorem chain_0_8 : DepReach P9 ⟨0, by omega⟩ ⟨8, by omega⟩ := (((((((dep_single (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)
theorem chain_1_0 : DepReach P9 ⟨1, by omega⟩ ⟨0, by omega⟩ := (dep_single (hdep_1_2)).tail (hdep_2_0)
theorem chain_1_1 : DepReach P9 ⟨1, by omega⟩ ⟨1, by omega⟩ := depReach_refl _ _
theorem chain_1_2 : DepReach P9 ⟨1, by omega⟩ ⟨2, by omega⟩ := dep_single (hdep_1_2)
theorem chain_1_3 : DepReach P9 ⟨1, by omega⟩ ⟨3, by omega⟩ := (dep_single (hdep_1_2)).tail (hdep_2_3)
theorem chain_1_4 : DepReach P9 ⟨1, by omega⟩ ⟨4, by omega⟩ := ((dep_single (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)
theorem chain_1_5 : DepReach P9 ⟨1, by omega⟩ ⟨5, by omega⟩ := (((dep_single (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)
theorem chain_1_6 : DepReach P9 ⟨1, by omega⟩ ⟨6, by omega⟩ := ((((dep_single (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)
theorem chain_1_7 : DepReach P9 ⟨1, by omega⟩ ⟨7, by omega⟩ := (((((dep_single (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)
theorem chain_1_8 : DepReach P9 ⟨1, by omega⟩ ⟨8, by omega⟩ := ((((((dep_single (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)
theorem chain_2_0 : DepReach P9 ⟨2, by omega⟩ ⟨0, by omega⟩ := dep_single (hdep_2_0)
theorem chain_2_1 : DepReach P9 ⟨2, by omega⟩ ⟨1, by omega⟩ := (dep_single (hdep_2_0)).tail (hdep_0_1)
theorem chain_2_2 : DepReach P9 ⟨2, by omega⟩ ⟨2, by omega⟩ := depReach_refl _ _
theorem chain_2_3 : DepReach P9 ⟨2, by omega⟩ ⟨3, by omega⟩ := dep_single (hdep_2_3)
theorem chain_2_4 : DepReach P9 ⟨2, by omega⟩ ⟨4, by omega⟩ := (dep_single (hdep_2_3)).tail (hdep_3_4)
theorem chain_2_5 : DepReach P9 ⟨2, by omega⟩ ⟨5, by omega⟩ := ((dep_single (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)
theorem chain_2_6 : DepReach P9 ⟨2, by omega⟩ ⟨6, by omega⟩ := (((dep_single (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)
theorem chain_2_7 : DepReach P9 ⟨2, by omega⟩ ⟨7, by omega⟩ := ((((dep_single (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)
theorem chain_2_8 : DepReach P9 ⟨2, by omega⟩ ⟨8, by omega⟩ := (((((dep_single (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)
theorem chain_3_0 : DepReach P9 ⟨3, by omega⟩ ⟨0, by omega⟩ := (((((dep_single (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)
theorem chain_3_1 : DepReach P9 ⟨3, by omega⟩ ⟨1, by omega⟩ := ((((((dep_single (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)
theorem chain_3_2 : DepReach P9 ⟨3, by omega⟩ ⟨2, by omega⟩ := (((((((dep_single (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)
theorem chain_3_3 : DepReach P9 ⟨3, by omega⟩ ⟨3, by omega⟩ := depReach_refl _ _
theorem chain_3_4 : DepReach P9 ⟨3, by omega⟩ ⟨4, by omega⟩ := dep_single (hdep_3_4)
theorem chain_3_5 : DepReach P9 ⟨3, by omega⟩ ⟨5, by omega⟩ := (dep_single (hdep_3_4)).tail (hdep_4_5)
theorem chain_3_6 : DepReach P9 ⟨3, by omega⟩ ⟨6, by omega⟩ := ((dep_single (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)
theorem chain_3_7 : DepReach P9 ⟨3, by omega⟩ ⟨7, by omega⟩ := (((dep_single (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)
theorem chain_3_8 : DepReach P9 ⟨3, by omega⟩ ⟨8, by omega⟩ := ((((dep_single (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)
theorem chain_4_0 : DepReach P9 ⟨4, by omega⟩ ⟨0, by omega⟩ := ((((dep_single (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)
theorem chain_4_1 : DepReach P9 ⟨4, by omega⟩ ⟨1, by omega⟩ := (((((dep_single (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)
theorem chain_4_2 : DepReach P9 ⟨4, by omega⟩ ⟨2, by omega⟩ := ((((((dep_single (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)
theorem chain_4_3 : DepReach P9 ⟨4, by omega⟩ ⟨3, by omega⟩ := (((((((dep_single (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)
theorem chain_4_4 : DepReach P9 ⟨4, by omega⟩ ⟨4, by omega⟩ := depReach_refl _ _
theorem chain_4_5 : DepReach P9 ⟨4, by omega⟩ ⟨5, by omega⟩ := dep_single (hdep_4_5)
theorem chain_4_6 : DepReach P9 ⟨4, by omega⟩ ⟨6, by omega⟩ := (dep_single (hdep_4_5)).tail (hdep_5_6)
theorem chain_4_7 : DepReach P9 ⟨4, by omega⟩ ⟨7, by omega⟩ := ((dep_single (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)
theorem chain_4_8 : DepReach P9 ⟨4, by omega⟩ ⟨8, by omega⟩ := (((dep_single (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)
theorem chain_5_0 : DepReach P9 ⟨5, by omega⟩ ⟨0, by omega⟩ := (((dep_single (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)
theorem chain_5_1 : DepReach P9 ⟨5, by omega⟩ ⟨1, by omega⟩ := ((((dep_single (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)
theorem chain_5_2 : DepReach P9 ⟨5, by omega⟩ ⟨2, by omega⟩ := (((((dep_single (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)
theorem chain_5_3 : DepReach P9 ⟨5, by omega⟩ ⟨3, by omega⟩ := ((((((dep_single (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)
theorem chain_5_4 : DepReach P9 ⟨5, by omega⟩ ⟨4, by omega⟩ := (((((((dep_single (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)
theorem chain_5_5 : DepReach P9 ⟨5, by omega⟩ ⟨5, by omega⟩ := depReach_refl _ _
theorem chain_5_6 : DepReach P9 ⟨5, by omega⟩ ⟨6, by omega⟩ := dep_single (hdep_5_6)
theorem chain_5_7 : DepReach P9 ⟨5, by omega⟩ ⟨7, by omega⟩ := (dep_single (hdep_5_6)).tail (hdep_6_7)
theorem chain_5_8 : DepReach P9 ⟨5, by omega⟩ ⟨8, by omega⟩ := ((dep_single (hdep_5_6)).tail (hdep_6_7)).tail (hdep_7_8)
theorem chain_6_0 : DepReach P9 ⟨6, by omega⟩ ⟨0, by omega⟩ := ((dep_single (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)
theorem chain_6_1 : DepReach P9 ⟨6, by omega⟩ ⟨1, by omega⟩ := (((dep_single (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)
theorem chain_6_2 : DepReach P9 ⟨6, by omega⟩ ⟨2, by omega⟩ := ((((dep_single (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)
theorem chain_6_3 : DepReach P9 ⟨6, by omega⟩ ⟨3, by omega⟩ := (((((dep_single (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)
theorem chain_6_4 : DepReach P9 ⟨6, by omega⟩ ⟨4, by omega⟩ := ((((((dep_single (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)
theorem chain_6_5 : DepReach P9 ⟨6, by omega⟩ ⟨5, by omega⟩ := (((((((dep_single (hdep_6_7)).tail (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)
theorem chain_6_6 : DepReach P9 ⟨6, by omega⟩ ⟨6, by omega⟩ := depReach_refl _ _
theorem chain_6_7 : DepReach P9 ⟨6, by omega⟩ ⟨7, by omega⟩ := dep_single (hdep_6_7)
theorem chain_6_8 : DepReach P9 ⟨6, by omega⟩ ⟨8, by omega⟩ := (dep_single (hdep_6_7)).tail (hdep_7_8)
theorem chain_7_0 : DepReach P9 ⟨7, by omega⟩ ⟨0, by omega⟩ := (dep_single (hdep_7_8)).tail (hdep_8_0)
theorem chain_7_1 : DepReach P9 ⟨7, by omega⟩ ⟨1, by omega⟩ := ((dep_single (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)
theorem chain_7_2 : DepReach P9 ⟨7, by omega⟩ ⟨2, by omega⟩ := (((dep_single (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)
theorem chain_7_3 : DepReach P9 ⟨7, by omega⟩ ⟨3, by omega⟩ := ((((dep_single (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)
theorem chain_7_4 : DepReach P9 ⟨7, by omega⟩ ⟨4, by omega⟩ := (((((dep_single (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)
theorem chain_7_5 : DepReach P9 ⟨7, by omega⟩ ⟨5, by omega⟩ := ((((((dep_single (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)
theorem chain_7_6 : DepReach P9 ⟨7, by omega⟩ ⟨6, by omega⟩ := (((((((dep_single (hdep_7_8)).tail (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)
theorem chain_7_7 : DepReach P9 ⟨7, by omega⟩ ⟨7, by omega⟩ := depReach_refl _ _
theorem chain_7_8 : DepReach P9 ⟨7, by omega⟩ ⟨8, by omega⟩ := dep_single (hdep_7_8)
theorem chain_8_0 : DepReach P9 ⟨8, by omega⟩ ⟨0, by omega⟩ := dep_single (hdep_8_0)
theorem chain_8_1 : DepReach P9 ⟨8, by omega⟩ ⟨1, by omega⟩ := (dep_single (hdep_8_0)).tail (hdep_0_1)
theorem chain_8_2 : DepReach P9 ⟨8, by omega⟩ ⟨2, by omega⟩ := ((dep_single (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)
theorem chain_8_3 : DepReach P9 ⟨8, by omega⟩ ⟨3, by omega⟩ := (((dep_single (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)
theorem chain_8_4 : DepReach P9 ⟨8, by omega⟩ ⟨4, by omega⟩ := ((((dep_single (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)
theorem chain_8_5 : DepReach P9 ⟨8, by omega⟩ ⟨5, by omega⟩ := (((((dep_single (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)
theorem chain_8_6 : DepReach P9 ⟨8, by omega⟩ ⟨6, by omega⟩ := ((((((dep_single (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)
theorem chain_8_7 : DepReach P9 ⟨8, by omega⟩ ⟨7, by omega⟩ := (((((((dep_single (hdep_8_0)).tail (hdep_0_1)).tail (hdep_1_2)).tail (hdep_2_3)).tail (hdep_3_4)).tail (hdep_4_5)).tail (hdep_5_6)).tail (hdep_6_7)
theorem chain_8_8 : DepReach P9 ⟨8, by omega⟩ ⟨8, by omega⟩ := depReach_refl _ _

theorem reach_all : ∀ u v : Fin 9, u ∈ effVars P9 → v ∈ effVars P9 → DepReach P9 u v := by
  intro u v hu hv
  fin_cases u <;> fin_cases v <;> first | exact chain_0_0 | exact chain_0_1 | exact chain_0_2 | exact chain_0_3 | exact chain_0_4 | exact chain_0_5 | exact chain_0_6 | exact chain_0_7 | exact chain_0_8 | exact chain_1_0 | exact chain_1_1 | exact chain_1_2 | exact chain_1_3 | exact chain_1_4 | exact chain_1_5 | exact chain_1_6 | exact chain_1_7 | exact chain_1_8 | exact chain_2_0 | exact chain_2_1 | exact chain_2_2 | exact chain_2_3 | exact chain_2_4 | exact chain_2_5 | exact chain_2_6 | exact chain_2_7 | exact chain_2_8 | exact chain_3_0 | exact chain_3_1 | exact chain_3_2 | exact chain_3_3 | exact chain_3_4 | exact chain_3_5 | exact chain_3_6 | exact chain_3_7 | exact chain_3_8 | exact chain_4_0 | exact chain_4_1 | exact chain_4_2 | exact chain_4_3 | exact chain_4_4 | exact chain_4_5 | exact chain_4_6 | exact chain_4_7 | exact chain_4_8 | exact chain_5_0 | exact chain_5_1 | exact chain_5_2 | exact chain_5_3 | exact chain_5_4 | exact chain_5_5 | exact chain_5_6 | exact chain_5_7 | exact chain_5_8 | exact chain_6_0 | exact chain_6_1 | exact chain_6_2 | exact chain_6_3 | exact chain_6_4 | exact chain_6_5 | exact chain_6_6 | exact chain_6_7 | exact chain_6_8 | exact chain_7_0 | exact chain_7_1 | exact chain_7_2 | exact chain_7_3 | exact chain_7_4 | exact chain_7_5 | exact chain_7_6 | exact chain_7_7 | exact chain_7_8 | exact chain_8_0 | exact chain_8_1 | exact chain_8_2 | exact chain_8_3 | exact chain_8_4 | exact chain_8_5 | exact chain_8_6 | exact chain_8_7 | exact chain_8_8

/-- `P_9` is a frontier (`OneClass`) instance. -/
theorem P9_oneClass : OneClass P9 := fun u hu v hv => reach_all u v hu hv

/-- The `n = 9` single-class ladder entry is at least `56`: `P_9` beats `M3Rec9.T`'s 54. -/
theorem nine_record_ge_56 : 54 < minLen P9 := by
  rw [P9_minLen]
  norm_num

end M5Pn9
end Strips11

#check @Strips11.M5Pn9.P9_oneClass
#print axioms Strips11.M5Pn9.P9_oneClass
#print axioms Strips11.M5Pn9.nine_record_ge_56
