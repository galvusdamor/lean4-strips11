/-
Copyright: none.  Chip game on a cycle.

Two machine-checked facts about the chip game of the swarm problem:

* the chip move, the toggle model, and the defect map `c_v = p_v xor p_(v-1) xor d_v`;
* the defect map is *equivariant* for the moves, so every toggle play projects to a chip play
  of the same length with the same site counts;
* at `n = 3` the projection is *not* injective on lengths: one concrete instance has a chip
  solution of length one whose toggle counterpart needs two moves.  Hence the "exact recoding"
  of the problem statement is a two-fold cover, not an isomorphism.
-/
import Mathlib

namespace Strips11
namespace ChipCycle

/-! ## The chip game and the toggle model on three sites -/

/-- Successor on `Fin 3`. -/
def succ3 (v : Fin 3) : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Predecessor on `Fin 3`. -/
def pred3 (v : Fin 3) : Fin 3 := ⟨(v.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

/-- One chip move: the chip on site `v` steps to `succ3 v`, and annihilates with a chip already
there.  If `v` is empty the step is a no-op (it is not a legal move, so this cannot help). -/
def chipStep (c : Finset (Fin 3)) (v : Fin 3) : Finset (Fin 3) :=
  if v ∈ c then (c.erase v).erase (succ3 v) ∪ (if succ3 v ∈ c then ∅ else {succ3 v}) else c

/-- `chipReach k A B` : some sequence of at most `k` chip steps carries `A` to `B`. -/
def chipReach : ℕ → Finset (Fin 3) → Finset (Fin 3) → Bool
  | 0, A, B => decide (A = B)
  | k + 1, A, B =>
      decide (A = B) || chipReach k (chipStep A 0) B || chipReach k (chipStep A 1) B ||
        chipReach k (chipStep A 2) B

/-- The toggle model: `p v` may toggle when `p v xor p (pred3 v) xor d v = 1`
(the "defect" at `v` is a chip). -/
def allowed (d p : Fin 3 → Bool) (v : Fin 3) : Bool := (p v != p (pred3 v)) != d v

/-- The toggle step at `v`; a no-op when the move is not allowed. -/
def togStep (d : Fin 3 → Bool) (p : Fin 3 → Bool) (v : Fin 3) : Fin 3 → Bool :=
  if allowed d p v then Function.update p v (!p v) else p

/-- `togReach d k p P` : some sequence of at most `k` toggle steps carries `p` to `P`. -/
def togReach (d : Fin 3 → Bool) : ℕ → (Fin 3 → Bool) → (Fin 3 → Bool) → Bool
  | 0, p, P => decide (p = P)
  | k + 1, p, P =>
      decide (p = P) || togReach d k (togStep d p 0) P || togReach d k (togStep d p 1) P ||
        togReach d k (togStep d p 2) P

/-- The chip configuration read off a toggle state: `c_v = p_v xor p_(v-1) xor d_v`. -/
def defect (d p : Fin 3 → Bool) (v : Fin 3) : Bool := (p v != p (pred3 v)) != d v

/-- The same, as a finite set of occupied sites. -/
def defectSet (d p : Fin 3 → Bool) : Finset (Fin 3) :=
  Finset.univ.filter (fun v => defect d p v = true)

/-- **Equivariance.**  Defecting a toggle step gives exactly one chip step at the same site:
the chip game is a quotient of the toggle game, with the site counts preserved. -/
theorem defect_togStep :
    ∀ (d p : Fin 3 → Bool) (v : Fin 3),
      defectSet d (togStep d p v) = chipStep (defectSet d p) v := by
  decide

/-- The toggle step never changes a site other than `v`, so a toggle play is a chip play. -/
theorem defect_togStep_eq_or :
    ∀ (d p : Fin 3 → Bool) (v : Fin 3),
      togStep d p v = p ∨ togStep d p v = Function.update p v (!p v) := by
  decide

/-! ## One instance where the lengths differ -/

/-- Toggle data `d = (1,0,1)`. -/
def dwit : Fin 3 → Bool := ![true, false, true]

/-- Toggle goal `P = (1,1,0)`. -/
def Pwit : Fin 3 → Bool := ![true, true, false]

/-- The chip start `A = {0,2}` (the defect of the all-`false` toggle state). -/
def Awit : Finset (Fin 3) := defectSet dwit (fun _ => false)

/-- The chip target `B = {}` (the defect of `P`). -/
def Bwit : Finset (Fin 3) := defectSet dwit Pwit

theorem Awit_eq : Awit = {0, 2} := by decide

theorem Bwit_eq : Bwit = ∅ := by decide

/-- One chip move suffices for the chip instance. -/
theorem chip_wit_short : chipReach 1 Awit Bwit = true := by decide

/-- No chip move at all: the instance is not trivial. -/
theorem chip_wit_not_zero : chipReach 0 Awit Bwit = false := by decide

/-- The toggle instance needs at least two moves ... -/
theorem tog_wit_not_one : togReach dwit 1 (fun _ => false) Pwit = false := by decide

/-- ... and two moves suffice. -/
theorem tog_wit_two : togReach dwit 2 (fun _ => false) Pwit = true := by decide

/-- **The recoding is not exact.**  For one and the same pair `(d, P)` the chip instance is
solvable in one move while the toggle instance needs two: the map from toggle plays to chip plays
preserves lengths but is not surjective on lengths, so the chip statement is strictly weaker
than the toggle statement. -/
theorem recoding_not_exact :
    chipReach 1 Awit Bwit = true ∧ chipReach 0 Awit Bwit = false ∧
      togReach dwit 1 (fun _ => false) Pwit = false ∧
        togReach dwit 2 (fun _ => false) Pwit = true :=
  ⟨chip_wit_short, chip_wit_not_zero, tog_wit_not_one, tog_wit_two⟩

/-- The chip instance has a minimum-length sequence of length exactly one. -/
theorem chip_minLen_one : chipReach 1 Awit Bwit = true ∧ chipReach 0 Awit Bwit = false :=
  ⟨chip_wit_short, chip_wit_not_zero⟩

/-- The toggle instance has no sequence of length at most one, so its minimum length is at
least two, while the chip instance's is one. -/
theorem toggle_minLen_ge_two : togReach dwit 1 (fun _ => false) Pwit = false :=
  tog_wit_not_one

end ChipCycle

section General


variable {n : ℕ}

/-- the toggle model's defect at `v`: `p v xor p (v-1) xor d v` (a chip sits on `v`) -/
def defect (d p : ZMod n → Bool) (v : ZMod n) : Bool := (p v != p (v - 1)) != d v

/-- the occupied sites read off a toggle state -/
def defectSet [NeZero n] (d p : ZMod n → Bool) : Finset (ZMod n) :=
  Finset.univ.filter (fun v => defect d p v = true)

/-- **the defect map is two-to-one**: flipping every bit preserves every defect -/
theorem defect_not (d p : ZMod n → Bool) : defect d (fun v => !p v) = defect d p := by
  funext v
  simp only [defect]
  cases h1 : p v <;> cases h2 : p (v - 1) <;> cases h3 : d v <;> rfl

/-- hence the chip configuration cannot see the sheet: the two toggle states `p` and `not p`
give the same chip configuration -/
theorem defectSet_not [NeZero n] (d p : ZMod n → Bool) :
    defectSet d (fun v => !p v) = defectSet d p := by
  simp only [defectSet, defect_not]


end General
end Strips11

/-! ## Axiom audit -/

#print axioms Strips11.ChipCycle.defect_togStep
#print axioms Strips11.ChipCycle.chip_wit_short
#print axioms Strips11.ChipCycle.tog_wit_not_one
#print axioms Strips11.ChipCycle.recoding_not_exact
#print axioms Strips11.defect_not
#print axioms Strips11.defectSet_not
