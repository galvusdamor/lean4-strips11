/-
  THE `|G| * justDepth` SANDWICH — what the product route can and cannot see.

  `Consume.minLen_le_goal_mul_justDepth` gives `minLen T <= |G| * justDepth T`; the other end
  `justDepth T <= minLen T` is trivial.  Addendum 192(5) recorded that the product
  `|G| * justDepth` is therefore a SANDWICH, not an equivalent form, and that nothing more should
  be claimed for it.  This file turns that remark into the exact quantitative statement.

  §1  the two ends, machine-checked, for every solvable task;
  §2  the product COLLAPSES to `minLen` at `|G| <= 1` -- so Consume's transfer is an EQUALITY on
      an infinite family of tasks and admits no strict improvement of any kind;
  §3  a machine-checked negative: no `+c` improvement (c > 0) of the transfer holds, witnessed by
      `Witness.chainTask m` for every `m`;
  §4  the "no leverage" pair: a bound on the product gives a bound on `minLen`, and a bound on
      `minLen` gives a bound on the product with the factor `k = |G|` supplied -- so on any class
      with `|G| <= k` the product route is EQUIVALENT to the question it was meant to answer;
  §5  the closed track `gateT` (`|G| = n` there, goal total): the product is bracketed to
      `[minLen, n * minLen]` and, using the exact law `GateExact.gateT_minLen_exact`, the
      justification depth of `gateT L` is bounded BELOW by `(L*L + 5*L)/2 / (L+1) ~ L/2`:
      the deepest chain of every shortest plan of the closed track is Omega(n).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.Consume
import Strips11.GateExact
import Strips11.ChainFamily
import Strips11.Cost
import Strips11.Justify

set_option maxHeartbeats 1000000

namespace Strips11
namespace Sandwich

open Strips11.Witness
open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The two ends of the sandwich -/

/-- The depth of a shortest justified plan is at most its length: `justDepth <= minLen`. -/
theorem justDepth_le_minLen {T : Task (Fin n)} (hT : T.Solvable) : justDepth T ≤ minLen T := by
  obtain ⟨π, _hπ, hlen, _hjust, hdep⟩ := justDepth_spec T hT
  have h := depth_le_length π
  omega

/-- **The sandwich.**  For every solvable task, the product `|G| * justDepth` lies between
`minLen` and `|G| * minLen`.  The lower end is `Consume.minLen_le_goal_mul_justDepth`. -/
theorem product_sandwich {T : Task (Fin n)} (hT : T.Solvable) :
    minLen T ≤ T.goal.card * justDepth T ∧
      T.goal.card * justDepth T ≤ T.goal.card * minLen T :=
  ⟨Consume.minLen_le_goal_mul_justDepth T hT,
    Nat.mul_le_mul_left _ (justDepth_le_minLen hT)⟩

/-! ### §2  The product collapses to `minLen` at `|G| <= 1` -/

/-- An empty goal is solved by the empty plan, so `minLen = 0`. -/
theorem minLen_eq_zero_of_goal_eq_empty {T : Task (Fin n)} (h : T.goal = ∅) : minLen T = 0 := by
  have hsol : T.Solves [] := by
    refine ⟨trivial, ?_⟩
    intro l hl
    rw [h] at hl
    simp at hl
  have := minLen_le hsol
  simpa using this

/-- **The collapse.**  With at most one goal literal the product equals the shortest-plan length:
the two ends of the sandwich meet, so the transfer `minLen <= |G| * justDepth` is an equality and
carries no slack at all. -/
theorem product_eq_minLen_of_goal_card_le_one {T : Task (Fin n)} (hT : T.Solvable)
    (h : T.goal.card ≤ 1) : T.goal.card * justDepth T = minLen T := by
  have hcases : T.goal.card = 0 ∨ T.goal.card = 1 := by omega
  rcases hcases with h0 | h1
  · -- the goal is empty, so the shortest plan is the empty plan
    have hempty : T.goal = ∅ := Finset.card_eq_zero.mp h0
    have hz := minLen_eq_zero_of_goal_eq_empty hempty
    rw [h0, hz]
    simp
  · have hlow := Consume.minLen_le_goal_mul_justDepth T hT
    rw [h1, one_mul] at hlow ⊢
    exact le_antisymm (justDepth_le_minLen hT) hlow

/-- The same collapse stated on the depth itself. -/
theorem justDepth_eq_minLen_of_goal_card_eq_one {T : Task (Fin n)} (hT : T.Solvable)
    (h : T.goal.card = 1) : justDepth T = minLen T := by
  have := product_eq_minLen_of_goal_card_le_one hT (le_of_eq h)
  rw [h, one_mul] at this
  exact this

/-! ### §3  The transfer is sharp: a machine-checked negative -/

/-- The goal of `chainTask m` is a single literal. -/
theorem chainTask_goal_card (m : ℕ) : (chainTask m).goal.card = 1 := by
  simp [Witness.chainTask]

/-- `chainTask m` is solvable with `minLen = m + 1`. -/
theorem chainTask_minLen_pos (m : ℕ) : 0 < minLen (chainTask m) := by
  rw [chainTask_minLen m]
  omega

/-- **Consume's transfer is an equality on the whole chain family.** -/
theorem chainTask_product_eq (m : ℕ) :
    (chainTask m).goal.card * justDepth (chainTask m) = minLen (chainTask m) :=
  product_eq_minLen_of_goal_card_le_one (chainTask_solvable m) (le_of_eq (chainTask_goal_card m))

/-- **An exact `justDepth` law for a family**: the chain task's depth is `m + 1`.  (The depth
coordinate had no exact family law in the tree; this one is the single-goal collapse.) -/
theorem chainTask_justDepth (m : ℕ) : justDepth (chainTask m) = m + 1 := by
  rw [justDepth_eq_minLen_of_goal_card_eq_one (chainTask_solvable m) (chainTask_goal_card m),
    chainTask_minLen m]

/-- **NEGATIVE: no additive improvement of the transfer exists.**  For every `c > 0` the
inequality `minLen T + c <= |G| * justDepth T` fails, already on `chainTask 0`. -/
theorem no_additive_improvement (c : ℕ) (hc : 0 < c) :
    ¬ (minLen (chainTask 0) + c ≤ (chainTask 0).goal.card * justDepth (chainTask 0)) := by
  have heq := chainTask_product_eq 0
  have hpos := chainTask_minLen_pos 0
  omega

/-! ### §4  No leverage: the product route is equivalent to the length question -/

/-- A bound on the product is a bound on `minLen`. -/
theorem minLen_le_of_product_le {T : Task (Fin n)} (hT : T.Solvable) {B : ℕ}
    (h : T.goal.card * justDepth T ≤ B) : minLen T ≤ B :=
  le_trans (Consume.minLen_le_goal_mul_justDepth T hT) h

/-- A bound on `minLen` times the goal size is a bound on the product. -/
theorem product_le_of_minLen_le {T : Task (Fin n)} (hT : T.Solvable) {k B : ℕ}
    (hcard : T.goal.card ≤ k) (h : minLen T ≤ B) : T.goal.card * justDepth T ≤ k * B := by
  have h1 := justDepth_le_minLen hT
  calc T.goal.card * justDepth T ≤ k * justDepth T := Nat.mul_le_mul_right _ hcard
    _ ≤ k * minLen T := Nat.mul_le_mul_left _ h1
    _ ≤ k * B := Nat.mul_le_mul_left _ h

/-- **The product route's exact content, on a class with `|G| <= k`.**  A pointwise product bound
`B` is equivalent to the pointwise `minLen` bound, up to the constant `k`: the two implications in
one statement.  Nothing about the depth is gained. -/
theorem product_route_equiv {T : Task (Fin n)} (hT : T.Solvable) {k B : ℕ} (hcard : T.goal.card ≤ k) :
    (T.goal.card * justDepth T ≤ B → minLen T ≤ B) ∧
      (minLen T ≤ B → T.goal.card * justDepth T ≤ k * B) :=
  ⟨fun h => minLen_le_of_product_le hT h, fun h => product_le_of_minLen_le hT hcard h⟩

/-- **The missing direction of the depth equivalence.**  `Justify.polyPlans_of_polyDepth` is the
sufficient direction; this is the converse, and it is `justDepth <= minLen`.  Addendum 192(5)
quotes `PolyPlans <=> IsPoly d_min` as being in the tree; with this lemma and
`polyPlans_iff_polyDepth` the biconditional is a theorem. -/
theorem polyDepth_of_polyPlans (h : PolyPlans) : PolyDepth := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨p, hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hb n T hT
  calc justDepth T ≤ minLen T := justDepth_le_minLen hT
    _ ≤ π.length := minLen_le hπ
    _ ≤ p n := hlen

/-- `PolyPlans <=> PolyDepth`. -/
theorem polyPlans_iff_polyDepth : PolyPlans ↔ PolyDepth :=
  ⟨polyDepth_of_polyPlans, polyPlans_of_polyDepth⟩

/-- **No leverage, class form.**  On any class of tasks with `|G| <= c`, a polynomial bound on the
product `|G| * justDepth` is EQUIVALENT to a polynomial bound on `minLen`: the product route is
exactly the length question, up to the constant `c`. -/
theorem productRoute_iff_minLenRoute (c : ℕ) :
    (∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ c →
        T.goal.card * justDepth T ≤ q n) ↔
      (∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ c →
        minLen T ≤ q n) := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, fun n T hT hc => minLen_le_of_product_le hT (h n T hT hc)⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨C, k, hC⟩ := hq
    refine ⟨fun n => c * q n, ⟨c * C, k, fun m => ?_⟩, fun n T hT hc => ?_⟩
    · show c * q m ≤ (c * C) * (m + 1) ^ k
      calc c * q m ≤ c * (C * (m + 1) ^ k) := Nat.mul_le_mul_left _ (hC m)
        _ = (c * C) * (m + 1) ^ k := by ring
    · exact product_le_of_minLen_le hT hc (h n T hT hc)

/-! ### §5  The closed track: `|G| = n`, so the product is only bracketed to a factor `n` -/

/-- The goal of the closed track is total: `|G| = L + 1 = n`. -/
theorem ggoal_card (L : ℕ) : (M4Gate.ggoal L).card = L + 1 := by
  have hinj : Function.Injective (fun i : Fin (L + 1) => (⟨i, M4Gate.gtgt L i⟩ : Lit (Fin (L + 1)))) := by
    intro i j h
    have := congrArg Lit.var h
    simpa using this
  rw [M4Gate.ggoal, Finset.card_image_of_injective _ hinj]
  simp

/-- The goal of `gateT L` is total: `|G| = L + 1 = n`. -/
theorem gateT_goal_card (L : ℕ) : (M4Gate.gateT L).goal.card = L + 1 := by
  have h : (M4Gate.gateT L).goal = M4Gate.ggoal L := rfl
  rw [h]
  exact ggoal_card L

/-- The sandwich on the closed track. -/
theorem gateT_product_sandwich (L : ℕ) (hL : 4 ≤ L) :
    minLen (M4Gate.gateT L) ≤ (L + 1) * justDepth (M4Gate.gateT L) ∧
      (L + 1) * justDepth (M4Gate.gateT L) ≤ (L + 1) * minLen (M4Gate.gateT L) := by
  have h := product_sandwich (T := M4Gate.gateT L) (M4Gate.gateT_solvable L (by omega))
  rwa [gateT_goal_card L] at h

/-- **The depth of the closed track is `Omega(n)`.**  Every shortest plan of `gateT L` has a
justification chain of length at least `(L*L + 5*L)/2 / (L+1)`, i.e. about `n/2`: the depth
coordinate is linear even on the rankless family sitting above `n^2/2`. -/
theorem gateT_justDepth_lower (L : ℕ) (hL : 4 ≤ L) :
    L * L + 5 * L + (if L % 2 = 0 then 2 else 0) ≤ 2 * ((L + 1) * justDepth (M4Gate.gateT L)) := by
  have hsol : (M4Gate.gateT L).Solvable := M4Gate.gateT_solvable L (by omega)
  have hcons := Consume.minLen_le_goal_mul_justDepth (M4Gate.gateT L) hsol
  rw [gateT_goal_card L] at hcons
  have hex := M5Gate.gateT_minLen_exact L hL
  omega

/-- The division-free form: the deepest justification chain of every shortest plan of the closed
track is at least `L/2`. -/
theorem gateT_justDepth_linear (L : ℕ) (hL : 4 ≤ L) : L ≤ 2 * justDepth (M4Gate.gateT L) := by
  have h := gateT_justDepth_lower L hL
  have h2 : 0 ≤ (if L % 2 = 0 then 2 else 0) := by split <;> omega
  nlinarith [h, h2, Nat.zero_le L]

/-- The other end: the depth is at most the (exactly known) length. -/
theorem gateT_justDepth_upper (L : ℕ) (hL : 4 ≤ L) :
    justDepth (M4Gate.gateT L) ≤ minLen (M4Gate.gateT L) :=
  justDepth_le_minLen (M4Gate.gateT_solvable L (by omega))

end Sandwich
end Strips11

#print axioms Strips11.Sandwich.justDepth_le_minLen
#print axioms Strips11.Sandwich.product_sandwich
#print axioms Strips11.Sandwich.product_eq_minLen_of_goal_card_le_one
#print axioms Strips11.Sandwich.chainTask_product_eq
#print axioms Strips11.Sandwich.minLen_eq_zero_of_goal_eq_empty
#print axioms Strips11.Sandwich.justDepth_eq_minLen_of_goal_card_eq_one
#print axioms Strips11.Sandwich.chainTask_goal_card
#print axioms Strips11.Sandwich.chainTask_minLen_pos
#print axioms Strips11.Sandwich.minLen_le_of_product_le
#print axioms Strips11.Sandwich.product_le_of_minLen_le
#print axioms Strips11.Sandwich.polyDepth_of_polyPlans
#print axioms Strips11.Sandwich.gateT_goal_card
#print axioms Strips11.Sandwich.chainTask_justDepth
#print axioms Strips11.Sandwich.no_additive_improvement
#print axioms Strips11.Sandwich.product_route_equiv
#print axioms Strips11.Sandwich.polyPlans_iff_polyDepth
#print axioms Strips11.Sandwich.productRoute_iff_minLenRoute
#print axioms Strips11.Sandwich.ggoal_card
#print axioms Strips11.Sandwich.gateT_product_sandwich
#print axioms Strips11.Sandwich.gateT_justDepth_lower
#print axioms Strips11.Sandwich.gateT_justDepth_linear
#print axioms Strips11.Sandwich.gateT_justDepth_upper
