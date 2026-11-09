/-
  COUNTEREXAMPLE HUNT (swarm `smw93opsu`, member m3, direction 7): the containment of the
  extremal families against the class the question is reduced to.

  `SCCRed.OneClass T` is the frontier class: `D` strongly connected on the effect variables.
  This file supplies the reusable criterion that puts a task OUTSIDE it: a `D`-sink that some
  action writes.  Instantiated at the tree's certified `n = 9` record (`EngCert9`, `minLen = 65`),
  it makes precise the computed fact that the whole quadratic ladder of the tree from `n = 9`
  upward is realised by tasks that are NOT one `D`-class, while `gateT` (`gateT_oneClass`) is.
-/
import Strips11.SCCReduction
import Strips11.EngCert9
import Strips11.EngCert10
import Strips11.EngCert11
import Strips11.EngCert12

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3Hunt

open Strips11.ACap
open Strips11.SCCRed

variable {n : ℕ}

/-- No `D`-edge leaves a variable that is never a precondition. -/
theorem not_dep_of_sink {T : Task (Fin n)} {v : Fin n}
    (hsink : ∀ a ∈ T.acts, a.pre.var ≠ v) : ∀ u : Fin n, Dep T v u → False := by
  intro u h
  obtain ⟨a, ha, hpre, -⟩ := h
  exact hsink a ha hpre

/-- Every variable reachable from a `D`-sink is the sink itself. -/
theorem depReach_of_sink {T : Task (Fin n)} {v : Fin n}
    (hsink : ∀ a ∈ T.acts, a.pre.var ≠ v) : ∀ u : Fin n, DepReach T v u → u = v := by
  intro u h
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
      have hdep : Dep T v _ := ih ▸ hbc
      exact (not_dep_of_sink hsink _ hdep).elim

/-- **The criterion.**  If a `D`-sink is written by some action, and some other written variable
exists, then `D` is not strongly connected on the effect variables: the task is outside the class
`SCCRed.OneClass`, i.e. outside the single-class case of `polyPlans_iff_shortRunBound`. -/
theorem not_oneClass_of_sink {T : Task (Fin n)} {v w : Fin n}
    (hvw : v ≠ w) (hv : v ∈ effVars T) (hw : w ∈ effVars T)
    (hsink : ∀ a ∈ T.acts, a.pre.var ≠ v) : ¬ OneClass T := by
  intro h
  have h1 : DepReach T v w := h v hv w hw
  have h2 : w = v := depReach_of_sink hsink w h1
  exact hvw h2.symm

/-! ### The tree's certified `n = 9` record is outside the frontier class -/

/-- `x 8` is never read by any action of the record: it is a `D`-sink. -/
theorem eng9_sink : ∀ a ∈ EngCert9.T.acts, a.pre.var ≠ (8 : Fin 9) := by decide

theorem eng9_mem_eight : (⟨8, by omega⟩ : Fin 9) ∈ effVars EngCert9.T := by
  rw [mem_effVars]
  exact ⟨⟨⟨7, true⟩, ⟨8, true⟩⟩, by decide, rfl⟩

theorem eng9_mem_zero : (⟨0, by omega⟩ : Fin 9) ∈ effVars EngCert9.T := by
  rw [mem_effVars]
  exact ⟨⟨⟨1, false⟩, ⟨0, true⟩⟩, by decide, rfl⟩

/-- **The `n = 9` record of the tree (`minLen = 65`) is NOT one `D`-class.** -/
theorem eng9_not_oneClass : ¬ OneClass EngCert9.T :=
  not_oneClass_of_sink (v := ⟨8, by omega⟩) (w := ⟨0, by omega⟩)
    (by decide) eng9_mem_eight eng9_mem_zero eng9_sink

/-- The same conclusion as a statement about the reduction: this task's `D` is not strongly
connected, so the single-class hypothesis of `minLen_le_of_oneClass` does not apply to it. -/
theorem eng9_not_oneClass_minLen :
    ¬ OneClass EngCert9.T ∧ Witness.minLen EngCert9.T = 65 :=
  ⟨eng9_not_oneClass, EngCert9.T_minLen⟩


/-! ### The same for the rest of the certified ladder, `n = 10, 11, 12` -/

theorem eng10_sink : ∀ a ∈ EngCert10.T.acts, a.pre.var ≠ (⟨9, by omega⟩ : Fin 10) := by decide
theorem eng10_mem : (⟨9, by omega⟩ : Fin 10) ∈ effVars EngCert10.T := by
  rw [mem_effVars]; exact ⟨⟨⟨8, false⟩, ⟨9, false⟩⟩, by decide, rfl⟩
theorem eng10_mem_zero : (⟨0, by omega⟩ : Fin 10) ∈ effVars EngCert10.T := by
  rw [mem_effVars]; exact ⟨⟨⟨2, true⟩, ⟨0, false⟩⟩, by decide, rfl⟩
theorem eng10_not_oneClass : ¬ OneClass EngCert10.T :=
  not_oneClass_of_sink (v := ⟨9, by omega⟩) (w := ⟨0, by omega⟩)
    (by decide) eng10_mem eng10_mem_zero eng10_sink

theorem eng11_sink : ∀ a ∈ EngCert11.T.acts, a.pre.var ≠ (⟨10, by omega⟩ : Fin 11) := by decide
theorem eng11_mem : (⟨10, by omega⟩ : Fin 11) ∈ effVars EngCert11.T := by
  rw [mem_effVars]; exact ⟨⟨⟨9, false⟩, ⟨10, false⟩⟩, by decide, rfl⟩
theorem eng11_mem_zero : (⟨0, by omega⟩ : Fin 11) ∈ effVars EngCert11.T := by
  rw [mem_effVars]; exact ⟨⟨⟨2, true⟩, ⟨0, false⟩⟩, by decide, rfl⟩
theorem eng11_not_oneClass : ¬ OneClass EngCert11.T :=
  not_oneClass_of_sink (v := ⟨10, by omega⟩) (w := ⟨0, by omega⟩)
    (by decide) eng11_mem eng11_mem_zero eng11_sink

theorem eng12_sink : ∀ a ∈ EngCert12.T.acts, a.pre.var ≠ (⟨11, by omega⟩ : Fin 12) := by decide
theorem eng12_mem : (⟨11, by omega⟩ : Fin 12) ∈ effVars EngCert12.T := by
  rw [mem_effVars]; exact ⟨⟨⟨10, false⟩, ⟨11, false⟩⟩, by decide, rfl⟩
theorem eng12_mem_zero : (⟨0, by omega⟩ : Fin 12) ∈ effVars EngCert12.T := by
  rw [mem_effVars]; exact ⟨⟨⟨2, true⟩, ⟨0, false⟩⟩, by decide, rfl⟩
theorem eng12_not_oneClass : ¬ OneClass EngCert12.T :=
  not_oneClass_of_sink (v := ⟨11, by omega⟩) (w := ⟨0, by omega⟩)
    (by decide) eng12_mem eng12_mem_zero eng12_sink

/-- **The certified ladder from `n = 9` to `n = 12` is entirely outside the frontier class**:
each of the tree's certified `minLen` records at those sizes has a `D`-sink, so `D` is not strongly
connected on the effect variables and `minLen_le_of_oneClass` does not apply to it. -/
theorem ladder_outside_class :
    (¬ OneClass EngCert9.T) ∧ (¬ OneClass EngCert10.T) ∧
      (¬ OneClass EngCert11.T) ∧ (¬ OneClass EngCert12.T) :=
  ⟨eng9_not_oneClass, eng10_not_oneClass, eng11_not_oneClass, eng12_not_oneClass⟩

end M3Hunt
end Strips11

#print axioms Strips11.M3Hunt.not_oneClass_of_sink
#print axioms Strips11.M3Hunt.eng9_sink
#print axioms Strips11.M3Hunt.eng9_not_oneClass
#print axioms Strips11.M3Hunt.eng9_not_oneClass_minLen
#print axioms Strips11.M3Hunt.eng10_not_oneClass
#print axioms Strips11.M3Hunt.eng11_not_oneClass
#print axioms Strips11.M3Hunt.eng12_not_oneClass
#print axioms Strips11.M3Hunt.ladder_outside_class
