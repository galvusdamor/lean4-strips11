/-
  **`OneClass` for the copy ring, via the general chain criterion**  (namespace `Strips11.RingOC`)

  `M7Ring.ringT L` is the copy ring on `L+1` variables: `writeFrom v i` writes variable `i` with value
  `v` by copying `i-1` (or, for `i = 0`, through the gate `writeFrom v 0 ∈ {gateOne L, gateZero L}`,
  which reads `lastV L`).  So the dependency graph is the single cycle `0 -> 1 -> ... -> L -> 0`.

  `ChainClass.oneClass_of_chain` then gives `SCCRed.OneClass (M7Ring.ringT L)` outright — this file is
  the instantiation, and it is the demonstration that the criterion replaces the hand proofs.

  `M7Ring.ringT` is one of the `δ = 1` families (HANDOFF addendum 229) whose exact law
  `minLen = n(n-1)/2` is in `RingT`; before this file it was single-class by computation only
  (addendum 227), so this promotes it to a certified frontier instance.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ChainClass
import Strips11.RingT

set_option maxHeartbeats 1000000

namespace Strips11
namespace RingOC

open Strips11.ACap

variable {L : ℕ}

/-- For `i ≠ 0` the action `writeFrom v i` copies `i-1` to `i`. -/
theorem writeFrom_pre_ne {v : Bool} {i : Fin (L + 1)} (h : i.val ≠ 0) :
    (M7Ring.writeFrom L v i).pre.var = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  simp [M7Ring.writeFrom, h]

theorem writeFrom_eff_ne {v : Bool} {i : Fin (L + 1)} (h : i.val ≠ 0) :
    (M7Ring.writeFrom L v i).eff.var = i := by
  simp [M7Ring.writeFrom, h]

/-- The gate action `writeFrom true 0` reads `lastV L`. -/
theorem gate_pre :
    (M7Ring.writeFrom L true (⟨0, Nat.succ_pos L⟩ : Fin (L + 1))).pre.var
      = ⟨L, Nat.lt_succ_self L⟩ := by
  simp [M7Ring.writeFrom, M7Ring.gateOne, M7Ring.lastV]

theorem gate_eff :
    (M7Ring.writeFrom L true (⟨0, Nat.succ_pos L⟩ : Fin (L + 1))).eff.var
      = ⟨0, Nat.succ_pos L⟩ := by
  simp [M7Ring.writeFrom, M7Ring.gateOne]

/-- **The copy ring is `OneClass`.** -/
theorem oneClass_ringT (hL : 1 ≤ L) : SCCRed.OneClass (M7Ring.ringT L) := by
  have hn : 2 ≤ L + 1 := by omega
  refine ChainClass.oneClass_of_chain hn _ ?_ ?_
  · -- the chain edges
    intro j hj
    have hj0 : j.val + 1 ≠ 0 := by omega
    have hlt : j.val + 1 < L + 1 := hj
    refine ⟨M7Ring.writeFrom (L := L) true ⟨j.val + 1, hlt⟩,
      M7Ring.writeFrom_mem L true _, ?_, ?_⟩
    · rw [writeFrom_pre_ne hj0]
      exact Fin.ext (by simp)
    · exact writeFrom_eff_ne hj0
  · -- the back edge
    refine ⟨M7Ring.writeFrom (L := L) true (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)),
      M7Ring.writeFrom_mem L true _, ?_, ?_⟩
    · rw [gate_pre]
      exact Fin.ext (by simp)
    · rw [gate_eff]

end RingOC
end Strips11

#print axioms Strips11.RingOC.writeFrom_pre_ne
#print axioms Strips11.RingOC.gate_pre
#print axioms Strips11.RingOC.oneClass_ringT
