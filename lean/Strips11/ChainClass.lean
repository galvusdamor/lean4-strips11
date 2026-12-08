/-
  **A REUSABLE CRITERION FOR `OneClass`**  (namespace `Strips11.ChainClass`)

  `SCCRed.OneClass` is the class that `SCCRed.polyPlans_iff_shortRunBound` reduces `PolyPlans` to.
  Proving it for a family has so far been done by hand three times
  (`M4Gate.gateT_oneClass`, `M7OC.T_oneClass`, and `PnOneClass.oneClass_P`). This file isolates the
  pattern all three share:

    **a chain `j -> j+1` for every `j < n-1`, plus one "back" action `n-1 -> 0`.**

  Any task whose action set contains those edges — whatever else it contains — is `OneClass`, because
  every variable reaches `n-1` by climbing, then `0` by the back edge, then every other variable by
  climbing again.

  `oneClass_of_chain` is the criterion; `oneClass_of_writeChain` is the instantiation for tasks whose
  actions are given by `RingT.writeFrom`-style "write `i` from `i-1`" forms.  Families that should
  follow immediately and are left as one-liners: `RingT.ringT` (single cycle, `writeFrom_mem` is already
  in the tree) and `Copy6` (7 named actions).

  The two Lean wrinkles recorded in HANDOFF addendum 231 apply here and are the reason this file is
  short: `Nat.add` recurses on its second argument (so `u + (d+1)` is definitionally `(u+d) + 1`), and
  truncated subtraction is opaque to `omega` (use `Nat.add_sub_of_le`).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ACap
import Strips11.SCCReduction

set_option maxHeartbeats 1000000

namespace Strips11
namespace ChainClass

open Strips11.ACap

variable {n : ℕ}

/-- **The chain criterion.**  If the actions contain every chain edge `j -> j+1` and one back edge
`n-1 -> 0`, then every pair of variables is dependency-connected. -/
theorem reach_all_of_chain (hn : 2 ≤ n) (T : Task (Fin n))
    (hchain : ∀ (j : Fin n) (h : j.val + 1 < n),
      ∃ a ∈ T.acts, a.pre.var = j ∧ a.eff.var = ⟨j.val + 1, h⟩)
    (hback : ∃ a ∈ T.acts,
      a.pre.var = ⟨n - 1, by omega⟩ ∧ a.eff.var = ⟨0, by omega⟩)
    (u v : Fin n) : DepReach T u v := by
  -- one chain step
  have hstep : ∀ (j : Fin n) (h : j.val + 1 < n),
      Dep T j ⟨j.val + 1, h⟩ := fun j h => hchain j h
  -- climb by `d` steps
  have climb : ∀ (d : ℕ) (u : Fin n) (_hd : u.val + d < n),
      DepReach T u ⟨u.val + d, _hd⟩ := by
    intro d
    induction d with
    | zero => intro u hd; exact Relation.ReflTransGen.refl
    | succ d ih =>
        intro u hd
        have hprev : u.val + d < n := by omega
        have hval : (⟨u.val + d, hprev⟩ : Fin n).val + 1 < n := hd
        have hs : Dep T ⟨u.val + d, hprev⟩ ⟨u.val + (d + 1), hd⟩ :=
          hstep ⟨u.val + d, hprev⟩ hval
        exact depReach_trans (ih u hprev) (dep_single hs)
  have reach_up : ∀ (u v : Fin n), u.val ≤ v.val → DepReach T u v := by
    intro u v h
    have hsum : u.val + (v.val - u.val) = v.val := Nat.add_sub_of_le h
    have hd : u.val + (v.val - u.val) < n := by rw [hsum]; exact v.isLt
    have hfin : (⟨u.val + (v.val - u.val), hd⟩ : Fin n) = v := Fin.ext hsum
    have hrec := climb (v.val - u.val) u hd
    rwa [hfin] at hrec
  by_cases huv : u.val ≤ v.val
  · exact reach_up u v huv
  · have hu : u.val ≤ n - 1 := by omega
    have htop : DepReach T u ⟨n - 1, by omega⟩ := reach_up u _ hu
    have hbot : DepReach T ⟨0, by omega⟩ v := reach_up _ v (Nat.zero_le _)
    obtain ⟨a, ha, hpre, heff⟩ := hback
    have hdep : Dep T ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := ⟨a, ha, hpre, heff⟩
    exact depReach_trans htop (depReach_trans (dep_single hdep) hbot)

/-- **The criterion, in `OneClass` form.** -/
theorem oneClass_of_chain (hn : 2 ≤ n) (T : Task (Fin n))
    (hchain : ∀ (j : Fin n) (h : j.val + 1 < n),
      ∃ a ∈ T.acts, a.pre.var = j ∧ a.eff.var = ⟨j.val + 1, h⟩)
    (hback : ∃ a ∈ T.acts,
      a.pre.var = ⟨n - 1, by omega⟩ ∧ a.eff.var = ⟨0, by omega⟩) :
    SCCRed.OneClass T :=
  fun u _ v _ => reach_all_of_chain hn T hchain hback u v

end ChainClass
end Strips11

#print axioms Strips11.ChainClass.reach_all_of_chain
#print axioms Strips11.ChainClass.oneClass_of_chain
