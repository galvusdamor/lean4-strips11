/-
  WASTE: a fourth currency for the missing lemma (swarm smw3zfbu4, member m3).

  Fix any reference value `gv v`.  A write of `v` is a FIX if it takes `v` from `!= gv v` to `= gv v`;
  every other write is WASTE.  Between two fixes of one variable there must be a write taking it back
  out (waste), so `#writes(v) <= 2*waste(v)+1` and, summing, `length_le_of_waste`:

      |pi|  <=  n + 2 * sum_v waste(v, pi)          (NO hypothesis on the plan, any gv)

  With `waste <= |pi|` trivially, `polyPlans_iff_polyWaste`: PolyPlans is equivalent to a polynomial
  bound on the waste.  Data (member's `waste.py`): an optimal plan wastes about half its writes
  (Path6 len 39 / waste 18; engine n = 6..13: 16/5, 38/16, 41/17, 65/29, 70/31, 96/44, 103/47,
  131/61), and the per-variable waste at engine n = 13 is hub-concentrated ([4,9,9,4,19,4,...]).
-/
import Strips11.Bounds

/-!
# A per-variable accounting of plan length: wasted writes

For a plan `π` of a STRIPS-1-1 task and a reference value `gv v` for each variable `v`, call a
write of `v` a **fix** if it makes `v` equal `gv v` at a moment when it was not, and **wasted**
otherwise (it breaks `gv v`, or writes the current value again).

Fact (`cnt_fix_le`): a sequence of writes that starts at `x` has at most `#wasted + [x ≠ gv v]`
fixes — two fixes are always separated by a wasted write, and the only extra fix is the first
one, which needs the initial value to be wrong.  Hence `#writes(v) ≤ 2 * #wasted(v) + 1`.

Since every action writes exactly one variable (`Bounds.plan_length_eq_sum_writes`), with **no
hypothesis on the plan at all**:

    |π| ≤ n + 2 * (total wasted writes)          (`length_le_of_waste`)

so a plan is at most twice its wasted writes plus one per variable.  Taking `gv` to be the goal
values: to bound plan length it is enough to bound, per variable, the number of writes that do
not establish its goal literal; every no-op step, break and re-write is charged to that budget,
so no normal-form hypothesis is needed.
-/

namespace Strips11
namespace M3Waste

variable {n : ℕ}

/-- The values written by `π` to the variable `v`, in order. -/
def valsOf (v : Fin n) : List (Action (Fin n)) → List Bool
  | [] => []
  | a :: t => if a.eff.var = v then a.eff.val :: valsOf v t else valsOf v t

theorem valsOf_length (v : Fin n) (π : List (Action (Fin n))) :
    (valsOf v π).length = (π.filter (fun a => decide (a.eff.var = v))).length := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      by_cases h : a.eff.var = v
      · simp [valsOf, h, ih]
      · simp [valsOf, h, ih]

/-- `cnt g x l`: (fixes, wasted) for a run of writes that starts at the value `x` and then takes
the values `l`, relative to the reference value `g`. -/
def cnt (g : Bool) : Bool → List Bool → ℕ × ℕ
  | _, [] => (0, 0)
  | x, c :: t =>
      if x ≠ g ∧ c = g then ((cnt g c t).1 + 1, (cnt g c t).2)
      else ((cnt g c t).1, (cnt g c t).2 + 1)

theorem cnt_cons (g x c t) :
    cnt g x (c :: t) =
      (if x ≠ g ∧ c = g then ((cnt g c t).1 + 1, (cnt g c t).2)
       else ((cnt g c t).1, (cnt g c t).2 + 1)) := rfl

/-- Every write is a fix or wasted. -/
theorem cnt_sum (g : Bool) : ∀ (l : List Bool) (x : Bool),
    (cnt g x l).1 + (cnt g x l).2 = l.length := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons c t ih =>
      intro x
      have hh : (cnt g c t).1 + (cnt g c t).2 = t.length := ih c
      rw [cnt_cons]
      cases x <;> cases g <;> cases c <;> simp_all <;> omega

/-- **Two fixes are separated by a wasted write**; the only extra fix is the first one, which
needs the initial value to be wrong. -/
theorem cnt_fix_le (g : Bool) : ∀ (l : List Bool) (x : Bool),
    (cnt g x l).1 ≤ (cnt g x l).2 + (if x ≠ g then 1 else 0) := by
  intro l
  induction l with
  | nil => intro x; cases x <;> cases g <;> simp [cnt]
  | cons c t ih =>
      intro x
      have hh := ih c
      rw [cnt_cons]
      cases x <;> cases g <;> cases c <;> simp_all <;> omega

/-- A value sequence of a variable satisfies the counting inequality. -/
theorem length_le_two_waste (g : Bool) (l : List Bool) (x : Bool) :
    l.length ≤ 2 * (cnt g x l).2 + 1 := by
  have h1 := cnt_sum g l x
  have h2 := cnt_fix_le g l x
  have h3 : (if x ≠ g then 1 else 0) ≤ 1 := by split <;> omega
  generalize (cnt g x l).1 = f at h1 h2
  generalize (cnt g x l).2 = w at h1 h2 ⊢
  omega

/-- **Main inequality.**  A plan is at most twice its wasted writes plus one per variable, for any
choice of reference values `gv`.  No hypothesis on `π` is used. -/
theorem length_le_of_waste (T : Task (Fin n)) (π : List (Action (Fin n))) (gv : Fin n → Bool) :
    π.length ≤ n + 2 * ∑ v : Fin n, (cnt (gv v) (T.init v) (valsOf v π)).2 := by
  have hlen : π.length = ∑ v : Fin n, (valsOf v π).length := by
    rw [Bounds.plan_length_eq_sum_writes π]
    exact Finset.sum_congr rfl (fun v _ => (valsOf_length v π).symm)
  rw [hlen]
  have hsum : (∑ v : Fin n, (valsOf v π).length)
      ≤ ∑ v : Fin n, (2 * (cnt (gv v) (T.init v) (valsOf v π)).2 + 1) :=
    Finset.sum_le_sum (fun v _ => length_le_two_waste (gv v) (valsOf v π) (T.init v))
  have hsplit : (∑ v : Fin n, (2 * (cnt (gv v) (T.init v) (valsOf v π)).2 + 1))
      = 2 * ∑ v : Fin n, (cnt (gv v) (T.init v) (valsOf v π)).2 + n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Fintype.card_fin]
  calc ∑ v : Fin n, (valsOf v π).length
      ≤ ∑ v : Fin n, (2 * (cnt (gv v) (T.init v) (valsOf v π)).2 + 1) := hsum
    _ = n + 2 * ∑ v : Fin n, (cnt (gv v) (T.init v) (valsOf v π)).2 := by
        rw [hsplit]; omega

end M3Waste
end Strips11



/-! ## The polynomial form: `PolyPlans ↔ PolyWaste` -/

namespace Strips11
namespace M3Waste

open Strips11.Witness

/-- **`PolyWaste`**: some polynomial bounds, per variable, the number of writes that do not
establish the reference value, over some solving plan of every solvable task (any reference
values).  Because `waste(v) ≤ writes(v)` and `|π| ≤ n + 2 Σ_v waste(v)`, this is exactly the
small-solution hypothesis in a strictly per-variable, goal-relative currency. -/
def PolyWaste : Prop :=
  ∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)) (gv : Fin n → Bool), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ ∀ v : Fin n,
      (cnt (gv v) (T.init v) (valsOf v π)).2 ≤ q n

/-- A polynomial bound on wasted writes bounds the plan length. -/
theorem polyPlans_of_polyWaste (h : PolyWaste) : PolyPlans := by
  obtain ⟨q, ⟨C, k, hq⟩, hw⟩ := h
  refine ⟨fun m => (2 * C + 2) * (m + 1) ^ (k + 1), ⟨2 * C + 2, k + 1, fun m => le_refl _⟩, ?_⟩
  intro n T hT
  obtain ⟨π, hπ, hb⟩ := hw n T (fun v => T.init v) hT
  refine ⟨π, hπ, ?_⟩
  have h1 : π.length ≤ n + 2 * ∑ v : Fin n, (cnt (T.init v) (T.init v) (valsOf v π)).2 :=
    length_le_of_waste T π (fun v => T.init v)
  have h2 : (∑ v : Fin n, (cnt (T.init v) (T.init v) (valsOf v π)).2) ≤ n * q n := by
    have h3 : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        (cnt (T.init v) (T.init v) (valsOf v π)).2 ≤ q n := fun v _ => hb v
    calc ∑ v : Fin n, (cnt (T.init v) (T.init v) (valsOf v π)).2
        ≤ ∑ _v : Fin n, q n := Finset.sum_le_sum h3
      _ = n * q n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h4 : q n ≤ C * (n + 1) ^ k := hq n
  have h5 : n ≤ (n + 1) ^ (k + 1) := by
    have : n ≤ n + 1 := Nat.le_succ n
    calc n ≤ n + 1 := this
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.zero_lt_succ n) (Nat.le_add_left 1 k)
  have h6 : n * q n ≤ C * (n + 1) ^ (k + 1) := by
    calc n * q n ≤ n * (C * (n + 1) ^ k) := Nat.mul_le_mul_left n h4
      _ = C * (n * (n + 1) ^ k) := by ring
      _ ≤ C * ((n + 1) * (n + 1) ^ k) := by
          refine Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ ?_)
          exact Nat.le_succ n
      _ = C * (n + 1) ^ (k + 1) := by rw [← pow_succ']
  have h7 : 2 * ∑ v : Fin n, (cnt (T.init v) (T.init v) (valsOf v π)).2 ≤ 2 * (n * q n) := by
    exact Nat.mul_le_mul_left 2 h2
  have h8 : 2 * (n * q n) ≤ 2 * (C * (n + 1) ^ (k + 1)) := Nat.mul_le_mul_left 2 h6
  have h9 : n + 2 * (n * q n) ≤ (2 * C + 2) * (n + 1) ^ (k + 1) := by
    have h10 : n + 2 * (n * q n) ≤ (n + 1) ^ (k + 1) + 2 * (C * (n + 1) ^ (k + 1)) :=
      Nat.add_le_add h5 h8
    have h11 : (n + 1) ^ (k + 1) + 2 * (C * (n + 1) ^ (k + 1))
        = (2 * C + 1) * (n + 1) ^ (k + 1) := by ring
    rw [h11] at h10
    calc n + 2 * (n * q n) ≤ (2 * C + 1) * (n + 1) ^ (k + 1) := h10
      _ ≤ (2 * C + 2) * (n + 1) ^ (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  change π.length ≤ (2 * C + 2) * (n + 1) ^ (k + 1)
  omega

/-- Conversely a plan-length bound bounds the wasted writes: waste is at most the length. -/
theorem polyWaste_of_polyPlans (h : PolyPlans) : PolyWaste := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨p, hp, ?_⟩
  intro n T gv hT
  obtain ⟨π, hπ, hlen⟩ := hl n T hT
  refine ⟨π, hπ, fun v => ?_⟩
  have h1 := cnt_sum (gv v) (valsOf v π) (T.init v)
  have h2 : (valsOf v π).length ≤ π.length := by
    rw [valsOf_length]
    exact Bounds.writes_le_length π v
  omega

/-- **The small-solution hypothesis, in the wasted-write currency.** -/
theorem polyPlans_iff_polyWaste : PolyPlans ↔ PolyWaste :=
  ⟨polyWaste_of_polyPlans, polyPlans_of_polyWaste⟩

end M3Waste
end Strips11

#print axioms Strips11.M3Waste.polyPlans_of_polyWaste
#print axioms Strips11.M3Waste.polyWaste_of_polyPlans
#print axioms Strips11.M3Waste.polyPlans_iff_polyWaste
