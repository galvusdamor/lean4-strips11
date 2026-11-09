/-
  **`OneClass` for `flipT`, via the general chain criterion**  (namespace `Strips11.FlipOC`)

  `FlipTrack.flipT h` is `gateT` with the injector edge `0 -> 1` replaced by two flips.  Its dependency
  graph is the same single cycle on `L+1` variables:

    * `fl b` (or `flipT`'s `fl`) : `0 -> 1` for each value,
    * `cp L u _ v`               : `u -> u+1` for `1 <= u <= L-1`,
    * `gw c`, `gcopy`            : `L -> 0`.

  So `ChainClass.oneClass_of_chain` applies and `flipT` is `OneClass` — promoting it from computation
  to a certified frontier instance (addendum 227 listed it as computation; addendum 229 lists it as a
  `delta = 1` family, so this strengthens the `delta = 1` target's containment to three certified
  families).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ChainClass
import Strips11.FlipTrack

set_option maxHeartbeats 1000000

namespace Strips11
namespace FlipOC

open Strips11.ACap
open Strips11.M4Gate

/-- The chain edges of `flipT`: `0 -> 1` by the flip, `u -> u+1` by a copy for `1 <= u <= L-1`. -/
theorem oneClass_flipT (L : ℕ) (h : 0 < L) :
    SCCRed.OneClass (M12Flip.flipT L h) := by
  have hn : 2 ≤ L + 1 := by omega
  refine ChainClass.oneClass_of_chain hn _ ?_ ?_
  · -- chain edges
    intro j hj
    by_cases h0 : j.val = 0
    · -- the flip `0 -> 1`
      have hlt : (1 : ℕ) < L + 1 := by omega
      refine ⟨M12Flip.fl L h true, ?_, ?_, ?_⟩
      · exact M12Flip.fl_mem L h true
      · show (⟨0, by omega⟩ : Fin (L + 1)) = j
        exact Fin.ext (by simp [h0])
      · show (⟨1, by omega⟩ : Fin (L + 1)) = ⟨j.val + 1, hj⟩
        exact Fin.ext (by simp [h0])
    · -- a copy `u -> u+1` with `u >= 1`
      have h1 : 1 ≤ j.val := by omega
      have hu : j.val < L := by omega
      refine ⟨M4Gate.cp L j.val hu true, M12Flip.cp_mem_f L h (u := ⟨j.val, hu⟩) h1 true, ?_, ?_⟩
      · show (⟨j.val, by omega⟩ : Fin (L + 1)) = j
        exact Fin.ext rfl
      · show (⟨j.val + 1, by omega⟩ : Fin (L + 1)) = ⟨j.val + 1, hj⟩
        exact Fin.ext rfl
  · -- the back edge `L -> 0`
    refine ⟨M4Gate.gw L true, M12Flip.gw_mem_f L h true, ?_, ?_⟩
    · show (⟨L, by omega⟩ : Fin (L + 1)) = ⟨L + 1 - 1, by omega⟩
      exact Fin.ext (by simp)
    · show (⟨0, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩
      exact Fin.ext rfl

end FlipOC
end Strips11

#print axioms Strips11.FlipOC.oneClass_flipT
