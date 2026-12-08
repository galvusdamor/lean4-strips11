/-
  **THE DELTA / LEVELS MECHANISM OF ADDENDUM 218, FORMALISED, AND ITS FIRST HALF REFUTED.**

  Addendum 218 proposes the shape

      delta(D) <= K  ==>  minLen T <= C_K * n^2 ,

  with the missing lemma stated as: *a shortest plan has at most `n` levels, and each level
  writes each position at most `delta` times*, the notion of level being `Justify.lev`.

  This file does three things, all machine-checked.

  §1  THE MECHANISM.  `levCard π k v` is the number of positions of level `k` writing `v`, and
      `levMult π` is the largest value of `levCard` over the pairs `(lev π i, wvar π i)`
      actually realised by the plan.  Then, with NO hypothesis on `π` at all (the empty plan is
      the base case),

        length_le_depth_mul_mult :  π.length <= depth π * (n * levMult π)

      i.e. length = (number of levels) × (per-level write multiplicity) × (number of variables).
      That is exactly the quantitative content of the shape: the "delta" of the shape would have
      to be `levMult π`, and `levMult` is a property of the PLAN, not of the dependency graph `D`.
      Per variable the same decomposition gives

        posCnt_le_depth_mul_mult :  #{i | wvar π i = v} <= depth π * levMult π

      so the number of levels controls the write profile of direction 5 as well.

  §2  THE FIRST HALF IS FALSE AT CONSTANT 1.  The mechanisms `length <= n * depth`
      (`Justify.length_le_n_mul_depth`) and `minLen <= n * justDepth`
      (`Justify.minLen_le_n_mul_justDepth`) turn any task with `minLen > n^2` into a task whose
      every shortest JUSTIFIED plan has MORE than `n` levels (`justDepth` is the least depth over
      shortest justified plans, by `Justify.justDepth_spec`):

        levels_gt_of_sq_lt_minLen :  n*n < minLen T  ->  n < justDepth T
        path6_levels             :  6 < justDepth Path6.T

      `Path6` (n = 6, `minLen = 39 > 36 = n^2`, machine-checked in `Strips11.Path6`; its `D` is a
      single SCC on all six variables, on the 19 `Dep` edges of its action list) is therefore a
      counterexample to "a shortest plan has at most n levels" for a single-`D`-SCC task, so half
      (i) of the shape fails at constant 1 and the true statement must carry a constant > 1
      (`not_levelBound_one`; `Path6` forces `C >= 2` for integer `C` at `n = 6`).

  §3  THE CONSEQUENCE FOR THE SHAPE.  Combining §1 with the tree's own depth reduction gives

        minLen T <= (n * levMult π) * justDepth T

      for some shortest `π`: the shape's two halves are (a) a bound on `levMult` and (b) a bound on
      `justDepth`, and (b) alone is a known equivalent form of the frontier question
      (`Justify.PolyDepth`, `Justify.polyPlans_of_polyDepth`).  So `delta` does not replace the
      depth bound; it multiplies it.  This is recorded here as a correction to addendum 218.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
-/
import Strips11.Justify
import Strips11.Path6
import Strips11.NoFreeLap
import Strips11.M2Delta

set_option maxHeartbeats 1000000

namespace Strips11
namespace LevMech

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The per-level write multiplicity and the mechanism -/

/-- **The number of positions of level `k` that write the variable `v`.** -/
noncomputable def levCard (π : List (Action (Fin n))) (k : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.length => lev π i = k ∧ wvar π i = v)).card

/-- **The per-level write multiplicity of a plan**: the largest number of times one variable is
written at one level, over the pairs (level, variable) that the plan realises. -/
noncomputable def levMult (π : List (Action (Fin n))) : ℕ :=
  Finset.univ.sup (fun i : Fin π.length => levCard π (lev π i) (wvar π i))

/-- Every realised per-level count is at most the multiplicity. -/
theorem levCard_le_mult (π : List (Action (Fin n))) (k : ℕ) (v : Fin n) :
    levCard π k v ≤ levMult π := by
  classical
  by_cases h : (Finset.univ.filter (fun i : Fin π.length => lev π i = k ∧ wvar π i = v)).Nonempty
  · obtain ⟨i, hi⟩ := h
    have h1 : lev π i = k := (Finset.mem_filter.mp hi).2.1
    have h2 : wvar π i = v := (Finset.mem_filter.mp hi).2.2
    have h3 : levCard π (lev π i) (wvar π i) = levCard π k v := by rw [h1, h2]
    have h4 : levCard π (lev π i) (wvar π i) ≤ levMult π :=
      Finset.le_sup (f := fun i : Fin π.length => levCard π (lev π i) (wvar π i))
        (Finset.mem_univ i)
    rwa [h3] at h4
  · have hempty : (Finset.univ.filter
        (fun i : Fin π.length => lev π i = k ∧ wvar π i = v)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h
    simp [levCard, hempty]

/-- Each realised per-level count is at least one. -/
theorem one_le_levCard_self (π : List (Action (Fin n))) (i : Fin π.length) :
    1 ≤ levCard π (lev π i) (wvar π i) := by
  classical
  rw [levCard]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

/-- The per-level multiplicity of a nonempty plan is at least one. -/
theorem one_le_levMult (π : List (Action (Fin n))) (h : 0 < π.length) : 1 ≤ levMult π := by
  classical
  exact le_trans (one_le_levCard_self π ⟨0, h⟩) (levCard_le_mult π (lev π ⟨0, h⟩) (wvar π ⟨0, h⟩))

/-- **The level-`k` positions split by the variable they write.** -/
theorem level_card_eq_sum_levCard (π : List (Action (Fin n))) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
      = ∑ v : Fin n, levCard π k v := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun i : Fin π.length => lev π i = k))
    (t := (Finset.univ : Finset (Fin n))) (f := fun i : Fin π.length => wvar π i)
    (fun i _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have : (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).filter
      (fun i => wvar π i = v)
      = Finset.univ.filter (fun i : Fin π.length => lev π i = k ∧ wvar π i = v) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact congrArg Finset.card this

/-- **THE MECHANISM**: a plan of `n` variables with `depth π` levels and per-level write
multiplicity `levMult π` has length at most `depth π * (n * levMult π)`. -/
theorem length_le_depth_mul_mult (π : List (Action (Fin n))) :
    π.length ≤ depth π * (n * levMult π) := by
  classical
  by_cases h0 : π.length = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 0 < π.length := Nat.pos_of_ne_zero h0
    have hd : 1 ≤ depth π := one_le_depth π hpos
    have hsplit : π.length = ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card :=
      card_eq_sum_lev π (depth π) (fun i => lev_le_depth π i)
    have hbound : ∀ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
          ≤ n * levMult π := by
      intro k _
      rw [level_card_eq_sum_levCard]
      calc ∑ v : Fin n, levCard π k v ≤ ∑ _v : Fin n, levMult π :=
            Finset.sum_le_sum (fun v _ => levCard_le_mult π k v)
        _ = n * levMult π := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc π.length = ∑ k ∈ Finset.Icc 1 (depth π),
          (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card := hsplit
      _ ≤ ∑ _k ∈ Finset.Icc 1 (depth π), n * levMult π := Finset.sum_le_sum hbound
      _ = depth π * (n * levMult π) := by
          have hc : (Finset.Icc 1 (depth π)).card = depth π := by
            rw [Nat.card_Icc]; omega
          rw [Finset.sum_const, smul_eq_mul, hc]

/-- **The number of steps writing a fixed variable is bounded by the level count times the
multiplicity** — the per-position profile in the sense of direction 5. -/
theorem posCnt_le_depth_mul_mult (π : List (Action (Fin n))) (v : Fin n) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).card
      ≤ depth π * levMult π := by
  classical
  have hsplit : (Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).card
      = ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k ∧ wvar π i = v)).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun i : Fin π.length => wvar π i = v))
      (t := Finset.Icc 1 (depth π)) (f := fun i : Fin π.length => lev π i)
      (fun i _ => Finset.mem_Icc.mpr ⟨lev_pos π i, lev_le_depth π i⟩)
    rw [h]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hsplit]
  calc ∑ k ∈ Finset.Icc 1 (depth π), levCard π k v
      ≤ ∑ _k ∈ Finset.Icc 1 (depth π), levMult π :=
        Finset.sum_le_sum (fun k _ => levCard_le_mult π k v)
    _ = depth π * levMult π := by
        have hc : (Finset.Icc 1 (depth π)).card = depth π := by
          rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, smul_eq_mul, hc]

/-- **The mechanism at a shortest plan**: some shortest plan of a solvable task satisfies the
level bound with its own number of levels and its own per-level multiplicity. -/
theorem exists_shortest_length_le (T : Task (Fin n)) (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      π.length ≤ depth π * (n * levMult π) := by
  obtain ⟨π, hsol, hlen, -, -⟩ := justDepth_spec T hT
  exact ⟨π, hsol, hlen, length_le_depth_mul_mult π⟩

/-! ### §2  The first half of the shape is false at constant 1 -/

/-- **A task whose shortest plan is longer than `n^2` has more than `n` levels.**  This is the
exact form in which `minLen <= n * justDepth` refutes "at most `n` levels". -/
theorem levels_gt_of_sq_lt_minLen (T : Task (Fin n)) (hT : T.Solvable)
    (h : n * n < Witness.minLen T) : n < justDepth T := by
  by_contra hc
  have h1 : Witness.minLen T ≤ n * justDepth T := minLen_le_n_mul_justDepth T hT
  have h2 : n * justDepth T ≤ n * n := Nat.mul_le_mul_left n (by omega)
  omega

/-- **`Path6` refutes "a shortest plan has at most `n` levels".**  `Path6` has `n = 6`, one
`D`-class, and `minLen = 39 > 36 = n^2` (`Strips11.Path6.T_minLen`), so `justDepth > 6`. -/
theorem path6_levels : 6 < justDepth Path6.T := by
  have h : (6 : ℕ) * 6 < Witness.minLen Path6.T := by
    rw [Path6.T_minLen]; decide
  exact levels_gt_of_sq_lt_minLen (T := Path6.T) Path6.T_solvable (n := 6) h

/-- The same statement in the form used by the shape: **no shortest justified plan of `Path6` has at
most `6 = n` levels** (`justDepth` is the least depth over shortest justified plans, so
`justDepth > 6` means every one of them has more than `n` levels): half (i) with the constant of
`n` fails outright. -/
theorem path6_levels_ge_seven : 7 ≤ justDepth Path6.T := path6_levels

/-! ### §4  The corrected shape: `delta` must be `levMult`, and the level bound is a separate input

Addendum 218's shape reads `delta(D) <= K ==> minLen <= C_K n^2`.  §1 shows the mechanism
produces `depth * (n * levMult)`; §2 shows the level count is not bounded by `n`.  The theorems
below state the shape in the only form the mechanism supports: a per-level write multiplicity
bound `K` (a PLAN quantity, `levMult`, which the record calls `delta`) AND a linear level bound
`justDepth <= C n` (which is `Justify.PolyDepth`, an equivalent form of the frontier question).
Neither is supplied by `D`; their product is the class bound. -/

/-- **The constant-`C` level bound**: every solvable `n`-variable task has a shortest justified
plan with at most `C n` levels. -/
def LevelBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → justDepth T ≤ C * n

/-- **The level bound at `C = 1` is FALSE** — `Path6` has `justDepth > 6 = n`, so the "at most `n`
levels" half of the shape fails already at a single machine-checked task. -/
theorem not_levelBound_one : ¬ LevelBound 1 := by
  intro h
  have h6 : justDepth Path6.T ≤ 1 * 6 := h 6 Path6.T Path6.T_solvable
  have h7 : 6 < justDepth Path6.T := path6_levels
  omega

/-- **The level bound (at any constant) settles `PolyPlans`** — this is the known depth route, so
the level half of the shape is not a way around the frontier question, it is a restatement of it. -/
theorem polyPlans_of_levelBound (C : ℕ) (h : LevelBound C) : Witness.PolyPlans := by
  refine polyPlans_of_depthBound C ?_
  intro n T hT
  calc justDepth T ≤ C * n := h n T hT
    _ ≤ C * (n + 1) := Nat.mul_le_mul_left C (Nat.le_succ n)

/-- **The corrected shape, pointwise**: if a shortest plan of `T` has per-level write multiplicity
at most `K`, then `minLen T <= justDepth T * (n * K)`.  The record's `delta` must be `K` here, and
`K` is a property of the plan, not of `D`. -/
theorem minLen_le_justDepth_mul_of_mult (T : Task (Fin n)) (hT : T.Solvable) (K : ℕ)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      depth π = justDepth T ∧ levMult π ≤ K) :
    Witness.minLen T ≤ justDepth T * (n * K) := by
  obtain ⟨π, _hsol, hlen, hdep, hK⟩ := h
  have h1 : π.length ≤ depth π * (n * levMult π) := length_le_depth_mul_mult π
  have h2 : depth π * (n * levMult π) ≤ justDepth T * (n * K) := by
    rw [← hdep]
    exact Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul_left n hK)
  omega

/-- **THE CLASS BOUND IN ITS CORRECTED FORM.**  Suppose a class of tasks has (a) a linear level
bound with constant `C` and (b) a uniform bound `K` on the per-level write multiplicity of some
shortest plan.  Then `minLen <= C * K * n^2`.  This is addendum 218's shape with `delta` replaced
by the only quantity the level argument uses, `levMult`; the two hypotheses are displayed here
rather than assumed.  What the shape would need is the implication `delta(D) <= K ==> levMult <=
K'`; nothing in the tree establishes it (nor the reverse), and `levMult` is bounded by the
profile, `levMult π <= max_v wcnt π v`, so `K'` can always be read off the profile of direction 5. -/
theorem minLen_le_sq_of_bounds (C K : ℕ) (hC : LevelBound C)
    (hK : ∀ (m : ℕ) (T : Task (Fin m)), T.Solvable → ∃ π : List (Action (Fin m)),
      T.Solves π ∧ π.length = Witness.minLen T ∧ depth π = justDepth T ∧ levMult π ≤ K)
    (m : ℕ) (T : Task (Fin m)) (hT : T.Solvable) :
    Witness.minLen T ≤ C * K * (m * m) := by
  have h1 : Witness.minLen T ≤ justDepth T * (m * K) :=
    minLen_le_justDepth_mul_of_mult T hT K (hK m T hT)
  have h2 : justDepth T ≤ C * m := hC m T hT
  have h3 : justDepth T * (m * K) ≤ (C * m) * (m * K) := Nat.mul_le_mul h2 (le_refl _)
  have h4 : (C * m) * (m * K) = C * K * (m * m) := by ring
  omega

/-- **`LevelBound` sits between the known depth forms**: a linear depth bound at `C` gives a linear
level bound at `2C`, and (see `polyPlans_of_levelBound`) a linear level bound gives `PolyPlans`.
So the level half of addendum 218's shape is an intermediate form of the frontier question, not a
way around it. -/
theorem levelBound_of_depthBound (C : ℕ) (h : DepthBound C) : LevelBound (2 * C) := by
  intro n T hT
  have h1 : justDepth T ≤ C * (n + 1) := h n T hT
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    obtain ⟨π, -, -, hdep⟩ := justDepth_spec T hT
    have hnil : π = [] := by
      rcases π with _ | ⟨a, t⟩
      · rfl
      · exact Fin.elim0 a.eff.var
    rw [hnil] at hdep
    have hz : justDepth T = 0 := by
      rw [← hdep.2]
      simp [depth]
    rw [hz]
    omega
  · have h2 : C * (n + 1) ≤ 2 * C * n := by
      have h3 : n + 1 ≤ 2 * n := by omega
      calc C * (n + 1) ≤ C * (2 * n) := Nat.mul_le_mul_left C h3
        _ = 2 * C * n := by ring
    omega

#print axioms Strips11.LevMech.levelBound_of_depthBound


#check @LevelBound
#check @not_levelBound_one
#check @levelBound_of_depthBound
#check @polyPlans_of_levelBound
#check @minLen_le_justDepth_mul_of_mult
#check @minLen_le_sq_of_bounds

#print axioms Strips11.LevMech.not_levelBound_one
#print axioms Strips11.LevMech.polyPlans_of_levelBound
#print axioms Strips11.LevMech.minLen_le_justDepth_mul_of_mult
#print axioms Strips11.LevMech.minLen_le_sq_of_bounds

/-! ### §5  The mechanism in the write-count vocabulary (`wcnt`): the per-position profile -/

/-  Direction 5's object is the profile `v ↦ wcnt π v` and the record's `wcnt` is the list filter
`(π.filter (fun a => a.eff.var = v)).length`.  The lemmas below identify it with the position count
of §1, so §1's per-position bound is a statement about `wcnt` — hence about the profile. -/

/-- **The write count is the sum of the indicators of the written positions.** -/
theorem wcnt_eq_sum_positions (π : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt π v = ∑ i : Fin π.length, (if wvar π i = v then 1 else 0) := by
  induction π with
  | nil => simp [M2Delta.wcnt]
  | cons a t ih =>
      have hstep : M2Delta.wcnt (a :: t) v
          = M2Delta.wcnt t v + (if a.eff.var = v then 1 else 0) := by
        simp only [M2Delta.wcnt, List.filter_cons]
        by_cases h : a.eff.var = v <;> simp [h]
      have h0 : wvar (a :: t) (0 : Fin (t.length + 1)) = a.eff.var := rfl
      have hs : ∀ i : Fin t.length, wvar (a :: t) i.succ = wvar t i := fun i => rfl
      rw [hstep, ih]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [h0, hs]
      omega

/-- **The write count is the number of positions writing the variable.** -/
theorem wcnt_eq_posCnt (π : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt π v
      = (Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).card := by
  classical
  rw [wcnt_eq_sum_positions, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- **THE PER-POSITION PROFILE IS BOUNDED BY LEVELS TIMES MULTIPLICITY**:
`wcnt π v <= depth π * levMult π` for every variable. -/
theorem wcnt_le_depth_mul_mult (π : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt π v ≤ depth π * levMult π := by
  rw [wcnt_eq_posCnt]
  exact posCnt_le_depth_mul_mult π v

/-- The same mechanism derived through `sum_wcnt`: `π.length <= n * (depth π * levMult π)`. -/
theorem length_le_n_mul_depth_mul_mult (π : List (Action (Fin n))) :
    π.length ≤ n * (depth π * levMult π) := by
  rw [← M2Delta.sum_wcnt]
  calc ∑ v : Fin n, M2Delta.wcnt π v ≤ ∑ _v : Fin n, depth π * levMult π :=
        Finset.sum_le_sum (fun v _ => wcnt_le_depth_mul_mult π v)
    _ = n * (depth π * levMult π) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


/-! ### §3  The audit -/

#check @levCard
#check @levMult
#check @levCard_le_mult
#check @level_card_eq_sum_levCard
#check @length_le_depth_mul_mult
#check @posCnt_le_depth_mul_mult
#check @exists_shortest_length_le
#check @levels_gt_of_sq_lt_minLen
#check @path6_levels

#print axioms Strips11.LevMech.levCard_le_mult
#print axioms Strips11.LevMech.level_card_eq_sum_levCard
#print axioms Strips11.LevMech.length_le_depth_mul_mult
#print axioms Strips11.LevMech.posCnt_le_depth_mul_mult
#print axioms Strips11.LevMech.exists_shortest_length_le
#print axioms Strips11.LevMech.levels_gt_of_sq_lt_minLen
#print axioms Strips11.LevMech.path6_levels
#print axioms Strips11.LevMech.one_le_levMult
/-- **`levMult` is bounded by the profile**: some variable is written at least `levMult π` times.
Together with `wcnt_le_depth_mul_mult` this pins `levMult` between the profile and `depth * levMult`,
i.e. `levMult π <= max_v wcnt π v <= depth π * levMult π`. -/
theorem levMult_le_wcnt (π : List (Action (Fin n))) (h : 0 < π.length) :
    ∃ v : Fin n, levMult π ≤ M2Delta.wcnt π v := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin π.length))
    ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (f := fun i : Fin π.length => levCard π (lev π i) (wvar π i))
  refine ⟨wvar π i, ?_⟩
  simp only [levMult]
  rw [hi, wcnt_eq_posCnt]
  -- the level-(lev π i) positions writing `wvar π i` are among the positions writing `wvar π i`
  exact Finset.card_le_card (by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2)

#print axioms Strips11.LevMech.levMult_le_wcnt


#print axioms Strips11.LevMech.wcnt_eq_sum_positions
#print axioms Strips11.LevMech.wcnt_eq_posCnt
#print axioms Strips11.LevMech.wcnt_le_depth_mul_mult
#print axioms Strips11.LevMech.length_le_n_mul_depth_mul_mult

end LevMech
end Strips11