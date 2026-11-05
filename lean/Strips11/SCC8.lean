/-
  THE FIRST CERTIFIED EXTREMAL INSTANCE IN THE SINGLE-SCC CASE (swarm smw41nhmq, member m2).

  `n = 8`, total goal, `T_minLen : minLen T = 52 = 0.8125 n^2 > n^2/2`, and the single-SCC property is
  certified TWICE:

      scc_closure :  for every literal, a 16-step literal closure reaches all 16 literals
      cyc_all / cyc_nodup :  an explicit HAMILTONIAN CYCLE through all 16 literals of the digraph

  So the case m13's core cut-down leaves open (`c* = n`, one SCC) is not easy -- it carries the largest
  known value above `n^2/2` -- and it is still quadratic.  Earlier records all have fragmented literal
  digraphs (`c* = 7, 6, 7, 4`).

  Axioms: propext (and the standard three where choice is needed).
-/
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000000

namespace Strips11
namespace SCC8

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The goal: a total assignment (state 169). -/
def goalL : List (Lit (Fin 8)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, true⟩, ⟨6, false⟩, ⟨7, true⟩]

/-- The action set. -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨7, false⟩, ⟨6, false⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩
  ]

def T : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-! ### The literal digraph is a single SCC -/

/-- One step of the literal-digraph closure. -/
def succB (s : Finset (Lit (Fin 8))) : Finset (Lit (Fin 8)) :=
  s ∪ T.acts.biUnion (fun a => if a.pre ∈ s then {a.eff} else ∅)

/-- The closure after `16` steps from a single literal. -/
def reachB (src : Lit (Fin 8)) : Finset (Lit (Fin 8)) := succB^[16] {src}

/-- **The literal digraph of `T` is a single SCC**: from EVERY literal the 16-step closure is all
16 literals, so every literal is reachable from every other. -/
theorem scc_closure : ∀ src : Lit (Fin 8), reachB src = Finset.univ := by decide

/-! ### A Hamiltonian cycle through all 16 literals

`cycA` is a closed directed walk of `T`'s actions whose 16 preconditions are exactly the 16
literals, each once, and whose 16 effects are the same list shifted by one.  Together with
`scc_closure` this exhibits the literal digraph as a single SCC in a second, independent way. -/

/-- The 16 preconditions, in cycle order. -/
def cycLits : List (Lit (Fin 8)) := [
  ⟨0, false⟩,
  ⟨1, false⟩,
  ⟨5, false⟩,
  ⟨2, false⟩,
  ⟨7, false⟩,
  ⟨6, false⟩,
  ⟨3, true⟩,
  ⟨4, true⟩,
  ⟨0, true⟩,
  ⟨1, true⟩,
  ⟨5, true⟩,
  ⟨2, true⟩,
  ⟨7, true⟩,
  ⟨6, true⟩,
  ⟨3, false⟩,
  ⟨4, false⟩
  ]

/-- The same list shifted by one. -/
def cycEffs : List (Lit (Fin 8)) := [
  ⟨1, false⟩,
  ⟨5, false⟩,
  ⟨2, false⟩,
  ⟨7, false⟩,
  ⟨6, false⟩,
  ⟨3, true⟩,
  ⟨4, true⟩,
  ⟨0, true⟩,
  ⟨1, true⟩,
  ⟨5, true⟩,
  ⟨2, true⟩,
  ⟨7, true⟩,
  ⟨6, true⟩,
  ⟨3, false⟩,
  ⟨4, false⟩,
  ⟨0, false⟩
  ]

/-- The 16 actions of the Hamiltonian cycle. -/
def cycA : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩
  ]

theorem cyc_pre : cycA.map (fun a => a.pre) = cycLits := by decide

theorem cyc_eff : cycA.map (fun a => a.eff) = cycEffs := by decide

theorem cyc_all : forall l : Lit (Fin 8), l ∈ cycLits := by decide

theorem cyc_nodup : cycLits.Nodup := by decide

theorem cyc_in : forall a : Action (Fin 8), a ∈ cycA → a ∈ T.acts := by decide

theorem encv_lt (s : State (Fin 8)) : (∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0) < 256 := by
  have h : ∀ t : State (Fin 8), (∑ v : Fin 8, if t v then 2 ^ (v : ℕ) else 0) < 256 := by decide
  exact h s

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (1000 = the goal is unreachable). -/
def rwt_0_1 (_ : ℕ) : ℕ := 52
def rwt_1_2 (_ : ℕ) : ℕ := 39
def rwt_0_2 (i : ℕ) : ℕ := if i < 1 then rwt_0_1 i else rwt_1_2 i
def rwt_2_3 (_ : ℕ) : ℕ := 37
def rwt_3_4 (_ : ℕ) : ℕ := 38
def rwt_2_4 (i : ℕ) : ℕ := if i < 3 then rwt_2_3 i else rwt_3_4 i
def rwt_0_4 (i : ℕ) : ℕ := if i < 2 then rwt_0_2 i else rwt_2_4 i
def rwt_4_5 (_ : ℕ) : ℕ := 33
def rwt_5_6 (_ : ℕ) : ℕ := 20
def rwt_4_6 (i : ℕ) : ℕ := if i < 5 then rwt_4_5 i else rwt_5_6 i
def rwt_6_7 (_ : ℕ) : ℕ := 34
def rwt_7_8 (_ : ℕ) : ℕ := 35
def rwt_6_8 (i : ℕ) : ℕ := if i < 7 then rwt_6_7 i else rwt_7_8 i
def rwt_4_8 (i : ℕ) : ℕ := if i < 6 then rwt_4_6 i else rwt_6_8 i
def rwt_0_8 (i : ℕ) : ℕ := if i < 4 then rwt_0_4 i else rwt_4_8 i
def rwt_8_9 (_ : ℕ) : ℕ := 51
def rwt_9_10 (_ : ℕ) : ℕ := 38
def rwt_8_10 (i : ℕ) : ℕ := if i < 9 then rwt_8_9 i else rwt_9_10 i
def rwt_10_11 (_ : ℕ) : ℕ := 36
def rwt_11_12 (_ : ℕ) : ℕ := 37
def rwt_10_12 (i : ℕ) : ℕ := if i < 11 then rwt_10_11 i else rwt_11_12 i
def rwt_8_12 (i : ℕ) : ℕ := if i < 10 then rwt_8_10 i else rwt_10_12 i
def rwt_12_13 (_ : ℕ) : ℕ := 32
def rwt_13_14 (_ : ℕ) : ℕ := 19
def rwt_12_14 (i : ℕ) : ℕ := if i < 13 then rwt_12_13 i else rwt_13_14 i
def rwt_14_15 (_ : ℕ) : ℕ := 33
def rwt_15_16 (_ : ℕ) : ℕ := 34
def rwt_14_16 (i : ℕ) : ℕ := if i < 15 then rwt_14_15 i else rwt_15_16 i
def rwt_12_16 (i : ℕ) : ℕ := if i < 14 then rwt_12_14 i else rwt_14_16 i
def rwt_8_16 (i : ℕ) : ℕ := if i < 12 then rwt_8_12 i else rwt_12_16 i
def rwt_0_16 (i : ℕ) : ℕ := if i < 8 then rwt_0_8 i else rwt_8_16 i
def rwt_16_17 (_ : ℕ) : ℕ := 41
def rwt_17_18 (_ : ℕ) : ℕ := 40
def rwt_16_18 (i : ℕ) : ℕ := if i < 17 then rwt_16_17 i else rwt_17_18 i
def rwt_18_19 (_ : ℕ) : ℕ := 26
def rwt_19_20 (_ : ℕ) : ℕ := 39
def rwt_18_20 (i : ℕ) : ℕ := if i < 19 then rwt_18_19 i else rwt_19_20 i
def rwt_16_20 (i : ℕ) : ℕ := if i < 18 then rwt_16_18 i else rwt_18_20 i
def rwt_20_21 (_ : ℕ) : ℕ := 22
def rwt_21_22 (_ : ℕ) : ℕ := 21
def rwt_20_22 (i : ℕ) : ℕ := if i < 21 then rwt_20_21 i else rwt_21_22 i
def rwt_22_23 (_ : ℕ) : ℕ := 7
def rwt_23_24 (_ : ℕ) : ℕ := 36
def rwt_22_24 (i : ℕ) : ℕ := if i < 23 then rwt_22_23 i else rwt_23_24 i
def rwt_20_24 (i : ℕ) : ℕ := if i < 22 then rwt_20_22 i else rwt_22_24 i
def rwt_16_24 (i : ℕ) : ℕ := if i < 20 then rwt_16_20 i else rwt_20_24 i
def rwt_24_25 (_ : ℕ) : ℕ := 50
def rwt_25_26 (_ : ℕ) : ℕ := 49
def rwt_24_26 (i : ℕ) : ℕ := if i < 25 then rwt_24_25 i else rwt_25_26 i
def rwt_26_27 (_ : ℕ) : ℕ := 35
def rwt_27_28 (_ : ℕ) : ℕ := 48
def rwt_26_28 (i : ℕ) : ℕ := if i < 27 then rwt_26_27 i else rwt_27_28 i
def rwt_24_28 (i : ℕ) : ℕ := if i < 26 then rwt_24_26 i else rwt_26_28 i
def rwt_28_29 (_ : ℕ) : ℕ := 31
def rwt_29_30 (_ : ℕ) : ℕ := 30
def rwt_28_30 (i : ℕ) : ℕ := if i < 29 then rwt_28_29 i else rwt_29_30 i
def rwt_30_31 (_ : ℕ) : ℕ := 32
def rwt_31_32 (_ : ℕ) : ℕ := 45
def rwt_30_32 (i : ℕ) : ℕ := if i < 31 then rwt_30_31 i else rwt_31_32 i
def rwt_28_32 (i : ℕ) : ℕ := if i < 30 then rwt_28_30 i else rwt_30_32 i
def rwt_24_32 (i : ℕ) : ℕ := if i < 28 then rwt_24_28 i else rwt_28_32 i
def rwt_16_32 (i : ℕ) : ℕ := if i < 24 then rwt_16_24 i else rwt_24_32 i
def rwt_0_32 (i : ℕ) : ℕ := if i < 16 then rwt_0_16 i else rwt_16_32 i
def rwt_32_33 (_ : ℕ) : ℕ := 35
def rwt_33_34 (_ : ℕ) : ℕ := 22
def rwt_32_34 (i : ℕ) : ℕ := if i < 33 then rwt_32_33 i else rwt_33_34 i
def rwt_34_35 (_ : ℕ) : ℕ := 36
def rwt_35_36 (_ : ℕ) : ℕ := 37
def rwt_34_36 (i : ℕ) : ℕ := if i < 35 then rwt_34_35 i else rwt_35_36 i
def rwt_32_36 (i : ℕ) : ℕ := if i < 34 then rwt_32_34 i else rwt_34_36 i
def rwt_36_37 (_ : ℕ) : ℕ := 34
def rwt_37_38 (_ : ℕ) : ℕ := 21
def rwt_36_38 (i : ℕ) : ℕ := if i < 37 then rwt_36_37 i else rwt_37_38 i
def rwt_38_39 (_ : ℕ) : ℕ := 35
def rwt_39_40 (_ : ℕ) : ℕ := 36
def rwt_38_40 (i : ℕ) : ℕ := if i < 39 then rwt_38_39 i else rwt_39_40 i
def rwt_36_40 (i : ℕ) : ℕ := if i < 38 then rwt_36_38 i else rwt_38_40 i
def rwt_32_40 (i : ℕ) : ℕ := if i < 36 then rwt_32_36 i else rwt_36_40 i
def rwt_40_41 (_ : ℕ) : ℕ := 34
def rwt_41_42 (_ : ℕ) : ℕ := 21
def rwt_40_42 (i : ℕ) : ℕ := if i < 41 then rwt_40_41 i else rwt_41_42 i
def rwt_42_43 (_ : ℕ) : ℕ := 35
def rwt_43_44 (_ : ℕ) : ℕ := 36
def rwt_42_44 (i : ℕ) : ℕ := if i < 43 then rwt_42_43 i else rwt_43_44 i
def rwt_40_44 (i : ℕ) : ℕ := if i < 42 then rwt_40_42 i else rwt_42_44 i
def rwt_44_45 (_ : ℕ) : ℕ := 33
def rwt_45_46 (_ : ℕ) : ℕ := 20
def rwt_44_46 (i : ℕ) : ℕ := if i < 45 then rwt_44_45 i else rwt_45_46 i
def rwt_46_47 (_ : ℕ) : ℕ := 34
def rwt_47_48 (_ : ℕ) : ℕ := 35
def rwt_46_48 (i : ℕ) : ℕ := if i < 47 then rwt_46_47 i else rwt_47_48 i
def rwt_44_48 (i : ℕ) : ℕ := if i < 46 then rwt_44_46 i else rwt_46_48 i
def rwt_40_48 (i : ℕ) : ℕ := if i < 44 then rwt_40_44 i else rwt_44_48 i
def rwt_32_48 (i : ℕ) : ℕ := if i < 40 then rwt_32_40 i else rwt_40_48 i
def rwt_48_49 (_ : ℕ) : ℕ := 24
def rwt_49_50 (_ : ℕ) : ℕ := 23
def rwt_48_50 (i : ℕ) : ℕ := if i < 49 then rwt_48_49 i else rwt_49_50 i
def rwt_50_51 (_ : ℕ) : ℕ := 25
def rwt_51_52 (_ : ℕ) : ℕ := 38
def rwt_50_52 (i : ℕ) : ℕ := if i < 51 then rwt_50_51 i else rwt_51_52 i
def rwt_48_52 (i : ℕ) : ℕ := if i < 50 then rwt_48_50 i else rwt_50_52 i
def rwt_52_53 (_ : ℕ) : ℕ := 23
def rwt_53_54 (_ : ℕ) : ℕ := 22
def rwt_52_54 (i : ℕ) : ℕ := if i < 53 then rwt_52_53 i else rwt_53_54 i
def rwt_54_55 (_ : ℕ) : ℕ := 24
def rwt_55_56 (_ : ℕ) : ℕ := 37
def rwt_54_56 (i : ℕ) : ℕ := if i < 55 then rwt_54_55 i else rwt_55_56 i
def rwt_52_56 (i : ℕ) : ℕ := if i < 54 then rwt_52_54 i else rwt_54_56 i
def rwt_48_56 (i : ℕ) : ℕ := if i < 52 then rwt_48_52 i else rwt_52_56 i
def rwt_56_57 (_ : ℕ) : ℕ := 33
def rwt_57_58 (_ : ℕ) : ℕ := 32
def rwt_56_58 (i : ℕ) : ℕ := if i < 57 then rwt_56_57 i else rwt_57_58 i
def rwt_58_59 (_ : ℕ) : ℕ := 34
def rwt_59_60 (_ : ℕ) : ℕ := 47
def rwt_58_60 (i : ℕ) : ℕ := if i < 59 then rwt_58_59 i else rwt_59_60 i
def rwt_56_60 (i : ℕ) : ℕ := if i < 58 then rwt_56_58 i else rwt_58_60 i
def rwt_60_61 (_ : ℕ) : ℕ := 32
def rwt_61_62 (_ : ℕ) : ℕ := 31
def rwt_60_62 (i : ℕ) : ℕ := if i < 61 then rwt_60_61 i else rwt_61_62 i
def rwt_62_63 (_ : ℕ) : ℕ := 33
def rwt_63_64 (_ : ℕ) : ℕ := 46
def rwt_62_64 (i : ℕ) : ℕ := if i < 63 then rwt_62_63 i else rwt_63_64 i
def rwt_60_64 (i : ℕ) : ℕ := if i < 62 then rwt_60_62 i else rwt_62_64 i
def rwt_56_64 (i : ℕ) : ℕ := if i < 60 then rwt_56_60 i else rwt_60_64 i
def rwt_48_64 (i : ℕ) : ℕ := if i < 56 then rwt_48_56 i else rwt_56_64 i
def rwt_32_64 (i : ℕ) : ℕ := if i < 48 then rwt_32_48 i else rwt_48_64 i
def rwt_0_64 (i : ℕ) : ℕ := if i < 32 then rwt_0_32 i else rwt_32_64 i
def rwt_64_65 (_ : ℕ) : ℕ := 37
def rwt_65_66 (_ : ℕ) : ℕ := 24
def rwt_64_66 (i : ℕ) : ℕ := if i < 65 then rwt_64_65 i else rwt_65_66 i
def rwt_66_67 (_ : ℕ) : ℕ := 38
def rwt_67_68 (_ : ℕ) : ℕ := 39
def rwt_66_68 (i : ℕ) : ℕ := if i < 67 then rwt_66_67 i else rwt_67_68 i
def rwt_64_68 (i : ℕ) : ℕ := if i < 66 then rwt_64_66 i else rwt_66_68 i
def rwt_68_69 (_ : ℕ) : ℕ := 34
def rwt_69_70 (_ : ℕ) : ℕ := 21
def rwt_68_70 (i : ℕ) : ℕ := if i < 69 then rwt_68_69 i else rwt_69_70 i
def rwt_70_71 (_ : ℕ) : ℕ := 35
def rwt_71_72 (_ : ℕ) : ℕ := 36
def rwt_70_72 (i : ℕ) : ℕ := if i < 71 then rwt_70_71 i else rwt_71_72 i
def rwt_68_72 (i : ℕ) : ℕ := if i < 70 then rwt_68_70 i else rwt_70_72 i
def rwt_64_72 (i : ℕ) : ℕ := if i < 68 then rwt_64_68 i else rwt_68_72 i
def rwt_72_73 (_ : ℕ) : ℕ := 28
def rwt_73_74 (_ : ℕ) : ℕ := 15
def rwt_72_74 (i : ℕ) : ℕ := if i < 73 then rwt_72_73 i else rwt_73_74 i
def rwt_74_75 (_ : ℕ) : ℕ := 29
def rwt_75_76 (_ : ℕ) : ℕ := 30
def rwt_74_76 (i : ℕ) : ℕ := if i < 75 then rwt_74_75 i else rwt_75_76 i
def rwt_72_76 (i : ℕ) : ℕ := if i < 74 then rwt_72_74 i else rwt_74_76 i
def rwt_76_77 (_ : ℕ) : ℕ := 25
def rwt_77_78 (_ : ℕ) : ℕ := 12
def rwt_76_78 (i : ℕ) : ℕ := if i < 77 then rwt_76_77 i else rwt_77_78 i
def rwt_78_79 (_ : ℕ) : ℕ := 10
def rwt_79_80 (_ : ℕ) : ℕ := 11
def rwt_78_80 (i : ℕ) : ℕ := if i < 79 then rwt_78_79 i else rwt_79_80 i
def rwt_76_80 (i : ℕ) : ℕ := if i < 78 then rwt_76_78 i else rwt_78_80 i
def rwt_72_80 (i : ℕ) : ℕ := if i < 76 then rwt_72_76 i else rwt_76_80 i
def rwt_64_80 (i : ℕ) : ℕ := if i < 72 then rwt_64_72 i else rwt_72_80 i
def rwt_80_81 (_ : ℕ) : ℕ := 26
def rwt_81_82 (_ : ℕ) : ℕ := 25
def rwt_80_82 (i : ℕ) : ℕ := if i < 81 then rwt_80_81 i else rwt_81_82 i
def rwt_82_83 (_ : ℕ) : ℕ := 27
def rwt_83_84 (_ : ℕ) : ℕ := 40
def rwt_82_84 (i : ℕ) : ℕ := if i < 83 then rwt_82_83 i else rwt_83_84 i
def rwt_80_84 (i : ℕ) : ℕ := if i < 82 then rwt_80_82 i else rwt_82_84 i
def rwt_84_85 (_ : ℕ) : ℕ := 23
def rwt_85_86 (_ : ℕ) : ℕ := 22
def rwt_84_86 (i : ℕ) : ℕ := if i < 85 then rwt_84_85 i else rwt_85_86 i
def rwt_86_87 (_ : ℕ) : ℕ := 8
def rwt_87_88 (_ : ℕ) : ℕ := 37
def rwt_86_88 (i : ℕ) : ℕ := if i < 87 then rwt_86_87 i else rwt_87_88 i
def rwt_84_88 (i : ℕ) : ℕ := if i < 86 then rwt_84_86 i else rwt_86_88 i
def rwt_80_88 (i : ℕ) : ℕ := if i < 84 then rwt_80_84 i else rwt_84_88 i
def rwt_88_89 (_ : ℕ) : ℕ := 27
def rwt_89_90 (_ : ℕ) : ℕ := 26
def rwt_88_90 (i : ℕ) : ℕ := if i < 89 then rwt_88_89 i else rwt_89_90 i
def rwt_90_91 (_ : ℕ) : ℕ := 28
def rwt_91_92 (_ : ℕ) : ℕ := 41
def rwt_90_92 (i : ℕ) : ℕ := if i < 91 then rwt_90_91 i else rwt_91_92 i
def rwt_88_92 (i : ℕ) : ℕ := if i < 90 then rwt_88_90 i else rwt_90_92 i
def rwt_92_93 (_ : ℕ) : ℕ := 24
def rwt_93_94 (_ : ℕ) : ℕ := 23
def rwt_92_94 (i : ℕ) : ℕ := if i < 93 then rwt_92_93 i else rwt_93_94 i
def rwt_94_95 (_ : ℕ) : ℕ := 9
def rwt_95_96 (_ : ℕ) : ℕ := 38
def rwt_94_96 (i : ℕ) : ℕ := if i < 95 then rwt_94_95 i else rwt_95_96 i
def rwt_92_96 (i : ℕ) : ℕ := if i < 94 then rwt_92_94 i else rwt_94_96 i
def rwt_88_96 (i : ℕ) : ℕ := if i < 92 then rwt_88_92 i else rwt_92_96 i
def rwt_80_96 (i : ℕ) : ℕ := if i < 88 then rwt_80_88 i else rwt_88_96 i
def rwt_64_96 (i : ℕ) : ℕ := if i < 80 then rwt_64_80 i else rwt_80_96 i
def rwt_96_97 (_ : ℕ) : ℕ := 36
def rwt_97_98 (_ : ℕ) : ℕ := 23
def rwt_96_98 (i : ℕ) : ℕ := if i < 97 then rwt_96_97 i else rwt_97_98 i
def rwt_98_99 (_ : ℕ) : ℕ := 37
def rwt_99_100 (_ : ℕ) : ℕ := 38
def rwt_98_100 (i : ℕ) : ℕ := if i < 99 then rwt_98_99 i else rwt_99_100 i
def rwt_96_100 (i : ℕ) : ℕ := if i < 98 then rwt_96_98 i else rwt_98_100 i
def rwt_100_101 (_ : ℕ) : ℕ := 35
def rwt_101_102 (_ : ℕ) : ℕ := 22
def rwt_100_102 (i : ℕ) : ℕ := if i < 101 then rwt_100_101 i else rwt_101_102 i
def rwt_102_103 (_ : ℕ) : ℕ := 36
def rwt_103_104 (_ : ℕ) : ℕ := 37
def rwt_102_104 (i : ℕ) : ℕ := if i < 103 then rwt_102_103 i else rwt_103_104 i
def rwt_100_104 (i : ℕ) : ℕ := if i < 102 then rwt_100_102 i else rwt_102_104 i
def rwt_96_104 (i : ℕ) : ℕ := if i < 100 then rwt_96_100 i else rwt_100_104 i
def rwt_104_105 (_ : ℕ) : ℕ := 27
def rwt_105_106 (_ : ℕ) : ℕ := 14
def rwt_104_106 (i : ℕ) : ℕ := if i < 105 then rwt_104_105 i else rwt_105_106 i
def rwt_106_107 (_ : ℕ) : ℕ := 28
def rwt_107_108 (_ : ℕ) : ℕ := 29
def rwt_106_108 (i : ℕ) : ℕ := if i < 107 then rwt_106_107 i else rwt_107_108 i
def rwt_104_108 (i : ℕ) : ℕ := if i < 106 then rwt_104_106 i else rwt_106_108 i
def rwt_108_109 (_ : ℕ) : ℕ := 26
def rwt_109_110 (_ : ℕ) : ℕ := 13
def rwt_108_110 (i : ℕ) : ℕ := if i < 109 then rwt_108_109 i else rwt_109_110 i
def rwt_110_111 (_ : ℕ) : ℕ := 27
def rwt_111_112 (_ : ℕ) : ℕ := 28
def rwt_110_112 (i : ℕ) : ℕ := if i < 111 then rwt_110_111 i else rwt_111_112 i
def rwt_108_112 (i : ℕ) : ℕ := if i < 110 then rwt_108_110 i else rwt_110_112 i
def rwt_104_112 (i : ℕ) : ℕ := if i < 108 then rwt_104_108 i else rwt_108_112 i
def rwt_96_112 (i : ℕ) : ℕ := if i < 104 then rwt_96_104 i else rwt_104_112 i
def rwt_112_113 (_ : ℕ) : ℕ := 25
def rwt_113_114 (_ : ℕ) : ℕ := 24
def rwt_112_114 (i : ℕ) : ℕ := if i < 113 then rwt_112_113 i else rwt_113_114 i
def rwt_114_115 (_ : ℕ) : ℕ := 26
def rwt_115_116 (_ : ℕ) : ℕ := 39
def rwt_114_116 (i : ℕ) : ℕ := if i < 115 then rwt_114_115 i else rwt_115_116 i
def rwt_112_116 (i : ℕ) : ℕ := if i < 114 then rwt_112_114 i else rwt_114_116 i
def rwt_116_117 (_ : ℕ) : ℕ := 24
def rwt_117_118 (_ : ℕ) : ℕ := 23
def rwt_116_118 (i : ℕ) : ℕ := if i < 117 then rwt_116_117 i else rwt_117_118 i
def rwt_118_119 (_ : ℕ) : ℕ := 25
def rwt_119_120 (_ : ℕ) : ℕ := 38
def rwt_118_120 (i : ℕ) : ℕ := if i < 119 then rwt_118_119 i else rwt_119_120 i
def rwt_116_120 (i : ℕ) : ℕ := if i < 118 then rwt_116_118 i else rwt_118_120 i
def rwt_112_120 (i : ℕ) : ℕ := if i < 116 then rwt_112_116 i else rwt_116_120 i
def rwt_120_121 (_ : ℕ) : ℕ := 26
def rwt_121_122 (_ : ℕ) : ℕ := 25
def rwt_120_122 (i : ℕ) : ℕ := if i < 121 then rwt_120_121 i else rwt_121_122 i
def rwt_122_123 (_ : ℕ) : ℕ := 27
def rwt_123_124 (_ : ℕ) : ℕ := 40
def rwt_122_124 (i : ℕ) : ℕ := if i < 123 then rwt_122_123 i else rwt_123_124 i
def rwt_120_124 (i : ℕ) : ℕ := if i < 122 then rwt_120_122 i else rwt_122_124 i
def rwt_124_125 (_ : ℕ) : ℕ := 25
def rwt_125_126 (_ : ℕ) : ℕ := 24
def rwt_124_126 (i : ℕ) : ℕ := if i < 125 then rwt_124_125 i else rwt_125_126 i
def rwt_126_127 (_ : ℕ) : ℕ := 26
def rwt_127_128 (_ : ℕ) : ℕ := 39
def rwt_126_128 (i : ℕ) : ℕ := if i < 127 then rwt_126_127 i else rwt_127_128 i
def rwt_124_128 (i : ℕ) : ℕ := if i < 126 then rwt_124_126 i else rwt_126_128 i
def rwt_120_128 (i : ℕ) : ℕ := if i < 124 then rwt_120_124 i else rwt_124_128 i
def rwt_112_128 (i : ℕ) : ℕ := if i < 120 then rwt_112_120 i else rwt_120_128 i
def rwt_96_128 (i : ℕ) : ℕ := if i < 112 then rwt_96_112 i else rwt_112_128 i
def rwt_64_128 (i : ℕ) : ℕ := if i < 96 then rwt_64_96 i else rwt_96_128 i
def rwt_0_128 (i : ℕ) : ℕ := if i < 64 then rwt_0_64 i else rwt_64_128 i
def rwt_128_129 (_ : ℕ) : ℕ := 31
def rwt_129_130 (_ : ℕ) : ℕ := 18
def rwt_128_130 (i : ℕ) : ℕ := if i < 129 then rwt_128_129 i else rwt_129_130 i
def rwt_130_131 (_ : ℕ) : ℕ := 32
def rwt_131_132 (_ : ℕ) : ℕ := 33
def rwt_130_132 (i : ℕ) : ℕ := if i < 131 then rwt_130_131 i else rwt_131_132 i
def rwt_128_132 (i : ℕ) : ℕ := if i < 130 then rwt_128_130 i else rwt_130_132 i
def rwt_132_133 (_ : ℕ) : ℕ := 32
def rwt_133_134 (_ : ℕ) : ℕ := 19
def rwt_132_134 (i : ℕ) : ℕ := if i < 133 then rwt_132_133 i else rwt_133_134 i
def rwt_134_135 (_ : ℕ) : ℕ := 33
def rwt_135_136 (_ : ℕ) : ℕ := 34
def rwt_134_136 (i : ℕ) : ℕ := if i < 135 then rwt_134_135 i else rwt_135_136 i
def rwt_132_136 (i : ℕ) : ℕ := if i < 134 then rwt_132_134 i else rwt_134_136 i
def rwt_128_136 (i : ℕ) : ℕ := if i < 132 then rwt_128_132 i else rwt_132_136 i
def rwt_136_137 (_ : ℕ) : ℕ := 30
def rwt_137_138 (_ : ℕ) : ℕ := 17
def rwt_136_138 (i : ℕ) : ℕ := if i < 137 then rwt_136_137 i else rwt_137_138 i
def rwt_138_139 (_ : ℕ) : ℕ := 31
def rwt_139_140 (_ : ℕ) : ℕ := 32
def rwt_138_140 (i : ℕ) : ℕ := if i < 139 then rwt_138_139 i else rwt_139_140 i
def rwt_136_140 (i : ℕ) : ℕ := if i < 138 then rwt_136_138 i else rwt_138_140 i
def rwt_140_141 (_ : ℕ) : ℕ := 31
def rwt_141_142 (_ : ℕ) : ℕ := 18
def rwt_140_142 (i : ℕ) : ℕ := if i < 141 then rwt_140_141 i else rwt_141_142 i
def rwt_142_143 (_ : ℕ) : ℕ := 32
def rwt_143_144 (_ : ℕ) : ℕ := 33
def rwt_142_144 (i : ℕ) : ℕ := if i < 143 then rwt_142_143 i else rwt_143_144 i
def rwt_140_144 (i : ℕ) : ℕ := if i < 142 then rwt_140_142 i else rwt_142_144 i
def rwt_136_144 (i : ℕ) : ℕ := if i < 140 then rwt_136_140 i else rwt_140_144 i
def rwt_128_144 (i : ℕ) : ℕ := if i < 136 then rwt_128_136 i else rwt_136_144 i
def rwt_144_145 (_ : ℕ) : ℕ := 20
def rwt_145_146 (_ : ℕ) : ℕ := 19
def rwt_144_146 (i : ℕ) : ℕ := if i < 145 then rwt_144_145 i else rwt_145_146 i
def rwt_146_147 (_ : ℕ) : ℕ := 5
def rwt_147_148 (_ : ℕ) : ℕ := 34
def rwt_146_148 (i : ℕ) : ℕ := if i < 147 then rwt_146_147 i else rwt_147_148 i
def rwt_144_148 (i : ℕ) : ℕ := if i < 146 then rwt_144_146 i else rwt_146_148 i
def rwt_148_149 (_ : ℕ) : ℕ := 21
def rwt_149_150 (_ : ℕ) : ℕ := 20
def rwt_148_150 (i : ℕ) : ℕ := if i < 149 then rwt_148_149 i else rwt_149_150 i
def rwt_150_151 (_ : ℕ) : ℕ := 6
def rwt_151_152 (_ : ℕ) : ℕ := 35
def rwt_150_152 (i : ℕ) : ℕ := if i < 151 then rwt_150_151 i else rwt_151_152 i
def rwt_148_152 (i : ℕ) : ℕ := if i < 150 then rwt_148_150 i else rwt_150_152 i
def rwt_144_152 (i : ℕ) : ℕ := if i < 148 then rwt_144_148 i else rwt_148_152 i
def rwt_152_153 (_ : ℕ) : ℕ := 29
def rwt_153_154 (_ : ℕ) : ℕ := 28
def rwt_152_154 (i : ℕ) : ℕ := if i < 153 then rwt_152_153 i else rwt_153_154 i
def rwt_154_155 (_ : ℕ) : ℕ := 30
def rwt_155_156 (_ : ℕ) : ℕ := 43
def rwt_154_156 (i : ℕ) : ℕ := if i < 155 then rwt_154_155 i else rwt_155_156 i
def rwt_152_156 (i : ℕ) : ℕ := if i < 154 then rwt_152_154 i else rwt_154_156 i
def rwt_156_157 (_ : ℕ) : ℕ := 30
def rwt_157_158 (_ : ℕ) : ℕ := 29
def rwt_156_158 (i : ℕ) : ℕ := if i < 157 then rwt_156_157 i else rwt_157_158 i
def rwt_158_159 (_ : ℕ) : ℕ := 31
def rwt_159_160 (_ : ℕ) : ℕ := 44
def rwt_158_160 (i : ℕ) : ℕ := if i < 159 then rwt_158_159 i else rwt_159_160 i
def rwt_156_160 (i : ℕ) : ℕ := if i < 158 then rwt_156_158 i else rwt_158_160 i
def rwt_152_160 (i : ℕ) : ℕ := if i < 156 then rwt_152_156 i else rwt_156_160 i
def rwt_144_160 (i : ℕ) : ℕ := if i < 152 then rwt_144_152 i else rwt_152_160 i
def rwt_128_160 (i : ℕ) : ℕ := if i < 144 then rwt_128_144 i else rwt_144_160 i
def rwt_160_161 (_ : ℕ) : ℕ := 30
def rwt_161_162 (_ : ℕ) : ℕ := 1
def rwt_160_162 (i : ℕ) : ℕ := if i < 161 then rwt_160_161 i else rwt_161_162 i
def rwt_162_163 (_ : ℕ) : ℕ := 31
def rwt_163_164 (_ : ℕ) : ℕ := 32
def rwt_162_164 (i : ℕ) : ℕ := if i < 163 then rwt_162_163 i else rwt_163_164 i
def rwt_160_164 (i : ℕ) : ℕ := if i < 162 then rwt_160_162 i else rwt_162_164 i
def rwt_164_165 (_ : ℕ) : ℕ := 33
def rwt_165_166 (_ : ℕ) : ℕ := 20
def rwt_164_166 (i : ℕ) : ℕ := if i < 165 then rwt_164_165 i else rwt_165_166 i
def rwt_166_167 (_ : ℕ) : ℕ := 34
def rwt_167_168 (_ : ℕ) : ℕ := 35
def rwt_166_168 (i : ℕ) : ℕ := if i < 167 then rwt_166_167 i else rwt_167_168 i
def rwt_164_168 (i : ℕ) : ℕ := if i < 166 then rwt_164_166 i else rwt_166_168 i
def rwt_160_168 (i : ℕ) : ℕ := if i < 164 then rwt_160_164 i else rwt_164_168 i
def rwt_168_169 (_ : ℕ) : ℕ := 29
def rwt_169_170 (_ : ℕ) : ℕ := 0
def rwt_168_170 (i : ℕ) : ℕ := if i < 169 then rwt_168_169 i else rwt_169_170 i
def rwt_170_171 (_ : ℕ) : ℕ := 30
def rwt_171_172 (_ : ℕ) : ℕ := 31
def rwt_170_172 (i : ℕ) : ℕ := if i < 171 then rwt_170_171 i else rwt_171_172 i
def rwt_168_172 (i : ℕ) : ℕ := if i < 170 then rwt_168_170 i else rwt_170_172 i
def rwt_172_173 (_ : ℕ) : ℕ := 32
def rwt_173_174 (_ : ℕ) : ℕ := 19
def rwt_172_174 (i : ℕ) : ℕ := if i < 173 then rwt_172_173 i else rwt_173_174 i
def rwt_174_175 (_ : ℕ) : ℕ := 33
def rwt_175_176 (_ : ℕ) : ℕ := 34
def rwt_174_176 (i : ℕ) : ℕ := if i < 175 then rwt_174_175 i else rwt_175_176 i
def rwt_172_176 (i : ℕ) : ℕ := if i < 174 then rwt_172_174 i else rwt_174_176 i
def rwt_168_176 (i : ℕ) : ℕ := if i < 172 then rwt_168_172 i else rwt_172_176 i
def rwt_160_176 (i : ℕ) : ℕ := if i < 168 then rwt_160_168 i else rwt_168_176 i
def rwt_176_177 (_ : ℕ) : ℕ := 3
def rwt_177_178 (_ : ℕ) : ℕ := 2
def rwt_176_178 (i : ℕ) : ℕ := if i < 177 then rwt_176_177 i else rwt_177_178 i
def rwt_178_179 (_ : ℕ) : ℕ := 4
def rwt_179_180 (_ : ℕ) : ℕ := 33
def rwt_178_180 (i : ℕ) : ℕ := if i < 179 then rwt_178_179 i else rwt_179_180 i
def rwt_176_180 (i : ℕ) : ℕ := if i < 178 then rwt_176_178 i else rwt_178_180 i
def rwt_180_181 (_ : ℕ) : ℕ := 22
def rwt_181_182 (_ : ℕ) : ℕ := 21
def rwt_180_182 (i : ℕ) : ℕ := if i < 181 then rwt_180_181 i else rwt_181_182 i
def rwt_182_183 (_ : ℕ) : ℕ := 23
def rwt_183_184 (_ : ℕ) : ℕ := 36
def rwt_182_184 (i : ℕ) : ℕ := if i < 183 then rwt_182_183 i else rwt_183_184 i
def rwt_180_184 (i : ℕ) : ℕ := if i < 182 then rwt_180_182 i else rwt_182_184 i
def rwt_176_184 (i : ℕ) : ℕ := if i < 180 then rwt_176_180 i else rwt_180_184 i
def rwt_184_185 (_ : ℕ) : ℕ := 28
def rwt_185_186 (_ : ℕ) : ℕ := 27
def rwt_184_186 (i : ℕ) : ℕ := if i < 185 then rwt_184_185 i else rwt_185_186 i
def rwt_186_187 (_ : ℕ) : ℕ := 29
def rwt_187_188 (_ : ℕ) : ℕ := 42
def rwt_186_188 (i : ℕ) : ℕ := if i < 187 then rwt_186_187 i else rwt_187_188 i
def rwt_184_188 (i : ℕ) : ℕ := if i < 186 then rwt_184_186 i else rwt_186_188 i
def rwt_188_189 (_ : ℕ) : ℕ := 31
def rwt_189_190 (_ : ℕ) : ℕ := 30
def rwt_188_190 (i : ℕ) : ℕ := if i < 189 then rwt_188_189 i else rwt_189_190 i
def rwt_190_191 (_ : ℕ) : ℕ := 32
def rwt_191_192 (_ : ℕ) : ℕ := 45
def rwt_190_192 (i : ℕ) : ℕ := if i < 191 then rwt_190_191 i else rwt_191_192 i
def rwt_188_192 (i : ℕ) : ℕ := if i < 190 then rwt_188_190 i else rwt_190_192 i
def rwt_184_192 (i : ℕ) : ℕ := if i < 188 then rwt_184_188 i else rwt_188_192 i
def rwt_176_192 (i : ℕ) : ℕ := if i < 184 then rwt_176_184 i else rwt_184_192 i
def rwt_160_192 (i : ℕ) : ℕ := if i < 176 then rwt_160_176 i else rwt_176_192 i
def rwt_128_192 (i : ℕ) : ℕ := if i < 160 then rwt_128_160 i else rwt_160_192 i
def rwt_192_193 (_ : ℕ) : ℕ := 38
def rwt_193_194 (_ : ℕ) : ℕ := 25
def rwt_192_194 (i : ℕ) : ℕ := if i < 193 then rwt_192_193 i else rwt_193_194 i
def rwt_194_195 (_ : ℕ) : ℕ := 39
def rwt_195_196 (_ : ℕ) : ℕ := 40
def rwt_194_196 (i : ℕ) : ℕ := if i < 195 then rwt_194_195 i else rwt_195_196 i
def rwt_192_196 (i : ℕ) : ℕ := if i < 194 then rwt_192_194 i else rwt_194_196 i
def rwt_196_197 (_ : ℕ) : ℕ := 39
def rwt_197_198 (_ : ℕ) : ℕ := 26
def rwt_196_198 (i : ℕ) : ℕ := if i < 197 then rwt_196_197 i else rwt_197_198 i
def rwt_198_199 (_ : ℕ) : ℕ := 40
def rwt_199_200 (_ : ℕ) : ℕ := 41
def rwt_198_200 (i : ℕ) : ℕ := if i < 199 then rwt_198_199 i else rwt_199_200 i
def rwt_196_200 (i : ℕ) : ℕ := if i < 198 then rwt_196_198 i else rwt_198_200 i
def rwt_192_200 (i : ℕ) : ℕ := if i < 196 then rwt_192_196 i else rwt_196_200 i
def rwt_200_201 (_ : ℕ) : ℕ := 29
def rwt_201_202 (_ : ℕ) : ℕ := 16
def rwt_200_202 (i : ℕ) : ℕ := if i < 201 then rwt_200_201 i else rwt_201_202 i
def rwt_202_203 (_ : ℕ) : ℕ := 30
def rwt_203_204 (_ : ℕ) : ℕ := 31
def rwt_202_204 (i : ℕ) : ℕ := if i < 203 then rwt_202_203 i else rwt_203_204 i
def rwt_200_204 (i : ℕ) : ℕ := if i < 202 then rwt_200_202 i else rwt_202_204 i
def rwt_204_205 (_ : ℕ) : ℕ := 30
def rwt_205_206 (_ : ℕ) : ℕ := 17
def rwt_204_206 (i : ℕ) : ℕ := if i < 205 then rwt_204_205 i else rwt_205_206 i
def rwt_206_207 (_ : ℕ) : ℕ := 31
def rwt_207_208 (_ : ℕ) : ℕ := 32
def rwt_206_208 (i : ℕ) : ℕ := if i < 207 then rwt_206_207 i else rwt_207_208 i
def rwt_204_208 (i : ℕ) : ℕ := if i < 206 then rwt_204_206 i else rwt_206_208 i
def rwt_200_208 (i : ℕ) : ℕ := if i < 204 then rwt_200_204 i else rwt_204_208 i
def rwt_192_208 (i : ℕ) : ℕ := if i < 200 then rwt_192_200 i else rwt_200_208 i
def rwt_208_209 (_ : ℕ) : ℕ := 27
def rwt_209_210 (_ : ℕ) : ℕ := 26
def rwt_208_210 (i : ℕ) : ℕ := if i < 209 then rwt_208_209 i else rwt_209_210 i
def rwt_210_211 (_ : ℕ) : ℕ := 28
def rwt_211_212 (_ : ℕ) : ℕ := 41
def rwt_210_212 (i : ℕ) : ℕ := if i < 211 then rwt_210_211 i else rwt_211_212 i
def rwt_208_212 (i : ℕ) : ℕ := if i < 210 then rwt_208_210 i else rwt_210_212 i
def rwt_212_213 (_ : ℕ) : ℕ := 28
def rwt_213_214 (_ : ℕ) : ℕ := 27
def rwt_212_214 (i : ℕ) : ℕ := if i < 213 then rwt_212_213 i else rwt_213_214 i
def rwt_214_215 (_ : ℕ) : ℕ := 29
def rwt_215_216 (_ : ℕ) : ℕ := 42
def rwt_214_216 (i : ℕ) : ℕ := if i < 215 then rwt_214_215 i else rwt_215_216 i
def rwt_212_216 (i : ℕ) : ℕ := if i < 214 then rwt_212_214 i else rwt_214_216 i
def rwt_208_216 (i : ℕ) : ℕ := if i < 212 then rwt_208_212 i else rwt_212_216 i
def rwt_216_217 (_ : ℕ) : ℕ := 28
def rwt_217_218 (_ : ℕ) : ℕ := 27
def rwt_216_218 (i : ℕ) : ℕ := if i < 217 then rwt_216_217 i else rwt_217_218 i
def rwt_218_219 (_ : ℕ) : ℕ := 29
def rwt_219_220 (_ : ℕ) : ℕ := 42
def rwt_218_220 (i : ℕ) : ℕ := if i < 219 then rwt_218_219 i else rwt_219_220 i
def rwt_216_220 (i : ℕ) : ℕ := if i < 218 then rwt_216_218 i else rwt_218_220 i
def rwt_220_221 (_ : ℕ) : ℕ := 29
def rwt_221_222 (_ : ℕ) : ℕ := 28
def rwt_220_222 (i : ℕ) : ℕ := if i < 221 then rwt_220_221 i else rwt_221_222 i
def rwt_222_223 (_ : ℕ) : ℕ := 30
def rwt_223_224 (_ : ℕ) : ℕ := 43
def rwt_222_224 (i : ℕ) : ℕ := if i < 223 then rwt_222_223 i else rwt_223_224 i
def rwt_220_224 (i : ℕ) : ℕ := if i < 222 then rwt_220_222 i else rwt_222_224 i
def rwt_216_224 (i : ℕ) : ℕ := if i < 220 then rwt_216_220 i else rwt_220_224 i
def rwt_208_224 (i : ℕ) : ℕ := if i < 216 then rwt_208_216 i else rwt_216_224 i
def rwt_192_224 (i : ℕ) : ℕ := if i < 208 then rwt_192_208 i else rwt_208_224 i
def rwt_224_225 (_ : ℕ) : ℕ := 37
def rwt_225_226 (_ : ℕ) : ℕ := 24
def rwt_224_226 (i : ℕ) : ℕ := if i < 225 then rwt_224_225 i else rwt_225_226 i
def rwt_226_227 (_ : ℕ) : ℕ := 38
def rwt_227_228 (_ : ℕ) : ℕ := 39
def rwt_226_228 (i : ℕ) : ℕ := if i < 227 then rwt_226_227 i else rwt_227_228 i
def rwt_224_228 (i : ℕ) : ℕ := if i < 226 then rwt_224_226 i else rwt_226_228 i
def rwt_228_229 (_ : ℕ) : ℕ := 40
def rwt_229_230 (_ : ℕ) : ℕ := 27
def rwt_228_230 (i : ℕ) : ℕ := if i < 229 then rwt_228_229 i else rwt_229_230 i
def rwt_230_231 (_ : ℕ) : ℕ := 41
def rwt_231_232 (_ : ℕ) : ℕ := 42
def rwt_230_232 (i : ℕ) : ℕ := if i < 231 then rwt_230_231 i else rwt_231_232 i
def rwt_228_232 (i : ℕ) : ℕ := if i < 230 then rwt_228_230 i else rwt_230_232 i
def rwt_224_232 (i : ℕ) : ℕ := if i < 228 then rwt_224_228 i else rwt_228_232 i
def rwt_232_233 (_ : ℕ) : ℕ := 28
def rwt_233_234 (_ : ℕ) : ℕ := 15
def rwt_232_234 (i : ℕ) : ℕ := if i < 233 then rwt_232_233 i else rwt_233_234 i
def rwt_234_235 (_ : ℕ) : ℕ := 29
def rwt_235_236 (_ : ℕ) : ℕ := 30
def rwt_234_236 (i : ℕ) : ℕ := if i < 235 then rwt_234_235 i else rwt_235_236 i
def rwt_232_236 (i : ℕ) : ℕ := if i < 234 then rwt_232_234 i else rwt_234_236 i
def rwt_236_237 (_ : ℕ) : ℕ := 31
def rwt_237_238 (_ : ℕ) : ℕ := 18
def rwt_236_238 (i : ℕ) : ℕ := if i < 237 then rwt_236_237 i else rwt_237_238 i
def rwt_238_239 (_ : ℕ) : ℕ := 32
def rwt_239_240 (_ : ℕ) : ℕ := 33
def rwt_238_240 (i : ℕ) : ℕ := if i < 239 then rwt_238_239 i else rwt_239_240 i
def rwt_236_240 (i : ℕ) : ℕ := if i < 238 then rwt_236_238 i else rwt_238_240 i
def rwt_232_240 (i : ℕ) : ℕ := if i < 236 then rwt_232_236 i else rwt_236_240 i
def rwt_224_240 (i : ℕ) : ℕ := if i < 232 then rwt_224_232 i else rwt_232_240 i
def rwt_240_241 (_ : ℕ) : ℕ := 26
def rwt_241_242 (_ : ℕ) : ℕ := 25
def rwt_240_242 (i : ℕ) : ℕ := if i < 241 then rwt_240_241 i else rwt_241_242 i
def rwt_242_243 (_ : ℕ) : ℕ := 27
def rwt_243_244 (_ : ℕ) : ℕ := 40
def rwt_242_244 (i : ℕ) : ℕ := if i < 243 then rwt_242_243 i else rwt_243_244 i
def rwt_240_244 (i : ℕ) : ℕ := if i < 242 then rwt_240_242 i else rwt_242_244 i
def rwt_244_245 (_ : ℕ) : ℕ := 29
def rwt_245_246 (_ : ℕ) : ℕ := 28
def rwt_244_246 (i : ℕ) : ℕ := if i < 245 then rwt_244_245 i else rwt_245_246 i
def rwt_246_247 (_ : ℕ) : ℕ := 30
def rwt_247_248 (_ : ℕ) : ℕ := 43
def rwt_246_248 (i : ℕ) : ℕ := if i < 247 then rwt_246_247 i else rwt_247_248 i
def rwt_244_248 (i : ℕ) : ℕ := if i < 246 then rwt_244_246 i else rwt_246_248 i
def rwt_240_248 (i : ℕ) : ℕ := if i < 244 then rwt_240_244 i else rwt_244_248 i
def rwt_248_249 (_ : ℕ) : ℕ := 27
def rwt_249_250 (_ : ℕ) : ℕ := 26
def rwt_248_250 (i : ℕ) : ℕ := if i < 249 then rwt_248_249 i else rwt_249_250 i
def rwt_250_251 (_ : ℕ) : ℕ := 28
def rwt_251_252 (_ : ℕ) : ℕ := 41
def rwt_250_252 (i : ℕ) : ℕ := if i < 251 then rwt_250_251 i else rwt_251_252 i
def rwt_248_252 (i : ℕ) : ℕ := if i < 250 then rwt_248_250 i else rwt_250_252 i
def rwt_252_253 (_ : ℕ) : ℕ := 30
def rwt_253_254 (_ : ℕ) : ℕ := 29
def rwt_252_254 (i : ℕ) : ℕ := if i < 253 then rwt_252_253 i else rwt_253_254 i
def rwt_254_255 (_ : ℕ) : ℕ := 31
def rwt_255_256 (_ : ℕ) : ℕ := 44
def rwt_254_256 (i : ℕ) : ℕ := if i < 255 then rwt_254_255 i else rwt_255_256 i
def rwt_252_256 (i : ℕ) : ℕ := if i < 254 then rwt_252_254 i else rwt_254_256 i
def rwt_248_256 (i : ℕ) : ℕ := if i < 252 then rwt_248_252 i else rwt_252_256 i
def rwt_240_256 (i : ℕ) : ℕ := if i < 248 then rwt_240_248 i else rwt_248_256 i
def rwt_224_256 (i : ℕ) : ℕ := if i < 240 then rwt_224_240 i else rwt_240_256 i
def rwt_192_256 (i : ℕ) : ℕ := if i < 224 then rwt_192_224 i else rwt_224_256 i
def rwt_128_256 (i : ℕ) : ℕ := if i < 192 then rwt_128_192 i else rwt_192_256 i
def rwt_0_256 (i : ℕ) : ℕ := if i < 128 then rwt_0_128 i else rwt_128_256 i
def rho (i : Fin 256) : ℕ := rwt_0_256 i.val

theorem rho_init : rho (enc T.init) = 52 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- A shortest plan, of length 52. -/
def plan : List (Action (Fin 8)) := [
  ⟨⟨6, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, false⟩⟩,
  ⟨⟨7, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 52 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 52 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 52 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 52` on 8 variables, with a SINGLE-SCC literal digraph.** -/
theorem T_minLen : minLen T = 52 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 8 := by decide

end SCC8
end Strips11

#print axioms Strips11.SCC8.T_minLen
#print axioms Strips11.SCC8.scc_closure
#print axioms Strips11.SCC8.cyc_all
#print axioms Strips11.SCC8.cyc_in
#print axioms Strips11.SCC8.cyc_nodup
