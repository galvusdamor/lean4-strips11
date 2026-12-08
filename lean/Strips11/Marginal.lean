/-
The marginal (deletion-increment) form of the small-solution question, with **any polynomial**
in place of a constant multiple of `n`.

The residual of the development is `Increment.GRne C`:

    minLen T ≤ minLen (T with one goal literal deleted) + C * n        (some literal, all solvable T)

and `polyPlans_of_GRne` derives `PolyPlans` from it.  The point of this file is that nothing about
the constant `C` or about the linearity in `n` is needed:

* `GRpoly f` is the same statement with `f n` in place of `C * n` (existential literal),
* `minLen_le_of_GRpoly`: the deletion chain gives `minLen T ≤ f n * |goal|`,
* `polyPlans_of_GRpoly`: a *polynomially bounded* `f` therefore gives `PolyPlans`,
* `GRpoly_of_polyPlans`: conversely `PolyPlans` gives `GRpoly` for `f = p` itself,
* `polyPlans_iff_exists_GRpoly`: the two statements are **equivalent**, so the open question is
  exactly "is the cheapest deletion increment polynomially bounded?", with no constant to chase;
* `not_polyPlans_iff`: if the answer is negative then for every polynomial `f` there is a solvable
  task on which *every* single deletion is more expensive than `f n` — the failure mode, exactly;
* `GRpolyU` (every goal literal cheap, not just one) is also equivalent to `PolyPlans`, so the
  universal and existential forms of the residual coincide once the bound is allowed to be any
  polynomial.

Nothing here proves `GRpoly`; it only shows that the swarm's residual may be weakened from
`C * n` to any polynomial without losing the implication to `PolyPlans`.
-/
import Strips11.HoleBound
import Strips11.Hamming
import Strips11.Sens
import Strips11.RelocNP

namespace Strips11

open Strips11.Witness
open Strips11.Witness.Sens

namespace Increment

open Classical

variable {n : ℕ}

/-! ### The polynomial-increment residual -/

/-- **The marginal form of the residual.**  `f` bounds the *cheapest* deletion increment of every
solvable task with non-empty goal: some goal literal can be deleted at cost at most `f n`. -/
def GRpoly (f : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + f n

/-- **The universal marginal form**: *every* goal literal can be deleted at cost at most `f n`.
This is `GRU` with `f n` in place of `C * n`. -/
def GRpolyU (f : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∀ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + f n

theorem GRpoly_of_GRpolyU {f : ℕ → ℕ} (h : GRpolyU f) : GRpoly f := by
  intro n T hT hne
  obtain ⟨l, hl⟩ := hne
  exact ⟨l, hl, h n T hT ⟨l, hl⟩ l hl⟩

/-- The constant-multiple residual `GRne C` is the special case `f n = C * n`. -/
theorem GRpoly_of_GRne {C : ℕ} (h : GRne C) : GRpoly (fun n => C * n) := by
  intro n T hT hne
  exact h n T hT hne

/-- The universal constant-multiple residual `GRU C` is the special case `f n = C * n`. -/
theorem GRpolyU_of_GRU {C : ℕ} (h : GRU C) : GRpolyU (fun n => C * n) := by
  intro n T hT hne l hl
  exact h n T l hT hl

/-! ### The deletion chain -/

/-- **The deletion chain with an arbitrary increment function.**  Deleting goal literals one at a
time down to the empty goal costs at most `f n` per literal, and there are at most `|goal|` of
them, so `minLen T ≤ f n * |goal|`. -/
theorem minLen_le_of_GRpoly (f : ℕ → ℕ) (h : GRpoly f) (n : ℕ) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → minLen T ≤ f n * T.goal.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk
    by_cases hsol : T.Solvable
    · by_cases hemp : T.goal = ∅
      · have h0 : T.Solves [] := by
          refine ⟨trivial, ?_⟩
          intro l hl
          rw [hemp] at hl
          exact absurd hl (by simp)
        have h1 : minLen T ≤ 0 := by simpa using minLen_le h0
        rw [hemp]
        simp
        omega
      · obtain ⟨l, hl, hstep⟩ := h n T hsol (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hcardeq : (restrictTask T l).goal.card = T.goal.card - 1 := by
          show (T.goal.erase l).card = T.goal.card - 1
          rw [Finset.card_erase_of_mem hl]
        have hpos : 1 ≤ T.goal.card := Finset.card_pos.mpr ⟨l, hl⟩
        have hlt : (restrictTask T l).goal.card < k := by omega
        have hT' : (restrictTask T l).Solvable := by
          obtain ⟨π, hπ, _⟩ := minLen_spec hsol
          exact ⟨π, restrict_solves hπ⟩
        have hih := ih _ hlt (restrictTask T l) rfl
        have hexp : f n * T.goal.card = f n * ((restrictTask T l).goal.card + 1) := by
          rw [hcardeq]
          have hone : T.goal.card - 1 + 1 = T.goal.card := by omega
          rw [hone]
        calc minLen T ≤ minLen (restrictTask T l) + f n := hstep
          _ ≤ f n * (restrictTask T l).goal.card + f n := Nat.add_le_add_right hih (f n)
          _ = f n * ((restrictTask T l).goal.card + 1) := by ring
          _ = f n * T.goal.card := hexp.symm
    · rw [minLen_eq_zero_of_not_solvable hsol]
      simp

/-! ### The implication to `PolyPlans` -/

/-- A goal that holds in some state fixes at most one value per variable. -/
theorem goal_card_le_of_solvable {T : Task (Fin n)} (hT : T.Solvable) : T.goal.card ≤ n := by
  obtain ⟨σ, hσ, _⟩ := minLen_spec hT
  have hc := Task.goal_consistent (T := T) (s := run T.init σ) hσ.2
  refine goal_card_le_of_consistent T ?_
  rintro ⟨v, b⟩ hl ⟨v', b'⟩ hl' h
  subst h
  rw [hc v b b' hl hl']

/-- **A polynomial bound on the cheapest deletion increment gives `PolyPlans`.**  The constant and
the linearity of `GRne C` are not used anywhere: any polynomial `f` will do. -/
theorem polyPlans_of_GRpoly {f : ℕ → ℕ} (hf : IsPoly f) (h : GRpoly f) : PolyPlans := by
  refine ⟨fun m => f m * m, ?_, fun n T hT => ?_⟩
  · obtain ⟨C, k, hC⟩ := hf
    refine ⟨C, k + 1, fun m => ?_⟩
    have h1 : f m ≤ C * (m + 1) ^ k := hC m
    have h2 : m ≤ m + 1 := by omega
    calc f m * m ≤ (C * (m + 1) ^ k) * (m + 1) := Nat.mul_le_mul h1 h2
      _ = C * ((m + 1) ^ k * (m + 1)) := by ring
      _ = C * (m + 1) ^ (k + 1) := by rw [Nat.pow_succ]
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    have h1 : minLen T ≤ f n * T.goal.card := minLen_le_of_GRpoly f h n T.goal.card T rfl
    have h2 : T.goal.card ≤ n := goal_card_le_of_solvable hT
    refine ⟨π, hπ, ?_⟩
    rw [hlen]
    calc minLen T ≤ f n * T.goal.card := h1
      _ ≤ f n * n := Nat.mul_le_mul_left (f n) h2

theorem polyPlans_of_exists_GRpoly (h : ∃ f : ℕ → ℕ, IsPoly f ∧ GRpoly f) : PolyPlans := by
  obtain ⟨f, hf, hg⟩ := h
  exact polyPlans_of_GRpoly hf hg

theorem inNP_of_GRpoly {f : ℕ → ℕ} (hf : IsPoly f) (h : GRpoly f) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_GRpoly hf h)

/-! ### The converse: `PolyPlans` bounds the increments -/

/-- **`PolyPlans` implies the marginal residual with the same polynomial**: `minLen T ≤ p n` and
`minLen (T - l) ≥ 0` give the increment bound with no work at all. -/
theorem GRpoly_of_polyPlans (h : PolyPlans) : ∃ f : ℕ → ℕ, IsPoly f ∧ GRpoly f := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨p, hp, ?_⟩
  intro n T hT hne
  obtain ⟨l, hl⟩ := hne
  refine ⟨l, hl, ?_⟩
  have h1 : minLen T ≤ p n := by
    obtain ⟨π, hπ, hlen⟩ := hb n T hT
    calc minLen T ≤ π.length := minLen_le hπ
      _ ≤ p n := hlen
  have h0 : 0 ≤ minLen (restrictTask T l) := Nat.zero_le _
  omega

/-- **The marginal form is equivalent to the small-solution hypothesis**: the open question is
exactly "is the cheapest deletion increment bounded by some polynomial?".  No constant is needed,
so a proof of `f n = n ^ 3` (say) settles the question just as well as `f n = 11 * n`. -/
theorem polyPlans_iff_exists_GRpoly :
    PolyPlans ↔ ∃ f : ℕ → ℕ, IsPoly f ∧ GRpoly f :=
  ⟨GRpoly_of_polyPlans, polyPlans_of_exists_GRpoly⟩

/-- **The failure mode of the marginal form.**  If `PolyPlans` fails, then no polynomial `f`
bounds even the cheapest deletion increment: for every polynomial there is a solvable task, with
non-empty goal, on which *every* single goal-literal deletion is more expensive than `f n`. -/
theorem not_polyPlans_iff :
    ¬ PolyPlans ↔
      ∀ f : ℕ → ℕ, IsPoly f → ∃ (n : ℕ) (T : Task (Fin n)),
        T.Solvable ∧ T.goal.Nonempty ∧
          ∀ l ∈ T.goal, minLen (restrictTask T l) + f n < minLen T := by
  constructor
  · intro hnp f hf
    by_contra hcon
    push Not at hcon
    refine hnp (polyPlans_of_GRpoly hf ?_)
    intro n T hT hne
    obtain ⟨l, hl, hle⟩ := hcon n T hT hne
    exact ⟨l, hl, by omega⟩
  · intro h hP
    obtain ⟨f, hf, hG⟩ := GRpoly_of_polyPlans hP
    obtain ⟨n, T, hT, hne, hlt⟩ := h f hf
    obtain ⟨l, hl, hstep⟩ := hG n T hT hne
    have := hlt l hl
    omega

/-! ### The universal marginal form is equivalent as well -/

theorem polyPlans_of_GRpolyU {f : ℕ → ℕ} (hf : IsPoly f) (h : GRpolyU f) : PolyPlans :=
  polyPlans_of_GRpoly hf (GRpoly_of_GRpolyU h)

/-- **The universal marginal form is equivalent to `PolyPlans` too.**  So once the increment bound
is allowed to be any polynomial, "one cheap literal exists" and "every literal is cheap" say the
same thing about the open question. -/
theorem polyPlans_iff_exists_GRpolyU :
    PolyPlans ↔ ∃ f : ℕ → ℕ, IsPoly f ∧ GRpolyU f := by
  constructor
  · intro h
    obtain ⟨p, hp, hb⟩ := h
    refine ⟨p, hp, ?_⟩
    intro n T hT hne l hl
    have h1 : minLen T ≤ p n := by
      obtain ⟨π, hπ, hlen⟩ := hb n T hT
      calc minLen T ≤ π.length := minLen_le hπ
        _ ≤ p n := hlen
    omega
  · rintro ⟨f, hf, hG⟩
    exact polyPlans_of_GRpolyU hf hG

/-! ### The hole regime needs only a polynomial bound as well -/

/-- **The hole-regime hypothesis with an arbitrary bound.**  Every solvable task whose goal leaves
at least one variable free has a plan of length at most `f n`.  This is `Witness.HoleBound C` with
`f n = C * n * n`; the degree of the bound is irrelevant, any polynomial does. -/
def HoleBoundPoly (f : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n - 1 → minLen T ≤ f n

theorem HoleBoundPoly_of_holeBound {C : ℕ} (h : HoleBound C) :
    HoleBoundPoly (fun n => C * n * n) := by
  intro n T hT hcard
  exact h n T hT hcard

/-- The marginal residual implies the hole-regime bound with `f n = f n * n` (a hole goal has at
most `n - 1 ≤ n` literals). -/
theorem HoleBoundPoly_of_GRpoly {f : ℕ → ℕ} (h : GRpoly f) : HoleBoundPoly (fun n => f n * n) := by
  intro n T hT hcard
  calc minLen T ≤ f n * T.goal.card := minLen_le_of_GRpoly f h n T.goal.card T rfl
    _ ≤ f n * n := Nat.mul_le_mul_left (f n) (by omega)

/-- **A hole-regime bound at any `f`, plus the free step at total goals, bounds every task.**
This is `minLen_le_of_holeBound` with `C * n * n` replaced by `f n`. -/
theorem minLen_le_succ_of_HoleBoundPoly {f : ℕ → ℕ} (h : HoleBoundPoly f) (n : ℕ)
    (T : Task (Fin n)) (hT : T.Solvable) : minLen T ≤ f n + 1 := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
    intro l hl l' hl' hv
    have hsat := hπ.2
    have e1 : (run T.init π) l.var = l.val := hsat l hl
    have e2 : (run T.init π) l'.var = l'.val := hsat l' hl'
    rw [← hv] at e2
    rw [e1] at e2
    cases l; cases l'; simp_all
  have hcard : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
  by_cases hsmall : T.goal.card ≤ n - 1
  · have h1 := h n T hT hsmall
    omega
  · have hcardn : T.goal.card = n := by omega
    have hn : 0 < n := by omega
    obtain ⟨l, hl, hstep⟩ := minLen_le_succ_of_total_goal hT hcardn hn
    have hsub : (restrictTask T l).Solvable := ⟨π, restrict_solves hπ⟩
    have hc' : (restrictTask T l).goal.card ≤ n - 1 := by
      show (T.goal.erase l).card ≤ n - 1
      rw [Finset.card_erase_of_mem hl, hcardn]
    have h2 := h n (restrictTask T l) hsub hc'
    omega

/-- **A polynomial hole-regime bound gives `PolyPlans`**: only the total-goal level costs one extra
step, and there it is free.  The quadratic shape `C * n * n` of `HoleBound C` is not needed. -/
theorem polyPlans_of_HoleBoundPoly {f : ℕ → ℕ} (hf : IsPoly f) (h : HoleBoundPoly f) : PolyPlans := by
  refine ⟨fun m => f m + 1, ?_, fun n T hT => ?_⟩
  · obtain ⟨C, k, hC⟩ := hf
    refine ⟨C + 1, k, fun m => ?_⟩
    have h1 : f m ≤ C * (m + 1) ^ k := hC m
    have h2 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    calc f m + 1 ≤ C * (m + 1) ^ k + (m + 1) ^ k := Nat.add_le_add h1 h2
      _ = (C + 1) * (m + 1) ^ k := by ring
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    exact ⟨π, hπ, by rw [hlen]; exact minLen_le_succ_of_HoleBoundPoly h n T hT⟩

/-- **The one-hole form of the question is equivalent to `PolyPlans`** — with any polynomial in the
hole regime, not the sharp quadratic constant.  So a proof of `|G| = n - 1 ⇒ L ≤ n ^ 5` settles the
question exactly as well as a proof of `L ≤ C n²`. -/
theorem polyPlans_iff_exists_HoleBoundPoly :
    PolyPlans ↔ ∃ f : ℕ → ℕ, IsPoly f ∧ HoleBoundPoly f := by
  constructor
  · intro h
    obtain ⟨p, hp, hb⟩ := h
    refine ⟨p, hp, ?_⟩
    intro n T hT _
    obtain ⟨π, hπ, hlen⟩ := hb n T hT
    calc minLen T ≤ π.length := minLen_le hπ
      _ ≤ p n := hlen
  · rintro ⟨f, hf, hG⟩
    exact polyPlans_of_HoleBoundPoly hf hG

/-! ### The general one-literal flip law (all goals, not only total ones) -/

/-- Flipping one goal literal: the same task with `l` replaced by its twin. -/
def flipGoal (T : Task (Fin n)) (l : Lit (Fin n)) : Task (Fin n) :=
  goalSet T (insert (Lit.twin l) (T.goal.erase l))

theorem restrict_eq_goalSet (T : Task (Fin n)) (l : Lit (Fin n)) :
    restrictTask T l = goalSet T (T.goal.erase l) := rfl

/-- The state satisfies the twin exactly when it does not satisfy the literal. -/
theorem sat_twin_iff (s : State (Fin n)) (l : Lit (Fin n)) :
    s.Sat (Lit.twin l) ↔ ¬ s.Sat l := by
  constructor
  · intro h hc
    have h1 : s l.var = (Lit.twin l).val := h
    have h2 : s l.var = l.val := hc
    rw [h2] at h1
    simp [Lit.twin] at h1
  · intro h
    have hv : s l.var ≠ l.val := h
    cases hb : s l.var <;> cases hl : l.val <;> simp_all [Lit.twin, State.Sat]

/-- **The one-literal flip law at an arbitrary goal.**  Freeing the variable of a goal literal `l`
gives the easier of the two tasks obtained by fixing that variable either way: reaching `T.goal`
itself, or reaching `T.goal` with `l` replaced by its twin.  `minLen_erase_goal` (Sens.lean) is the
special case of a total goal, where the flipped goal is again total. -/
theorem minLen_restrict_eq_min_flip (T : Task (Fin n)) (l : Lit (Fin n))
    (h1 : T.Solvable) (h2 : (flipGoal T l).Solvable) :
    minLen (restrictTask T l) = min (minLen T) (minLen (flipGoal T l)) := by
  have hsub1 : T.goal.erase l ⊆ T.goal := Finset.erase_subset _ _
  have hsub2 : T.goal.erase l ⊆ insert (Lit.twin l) (T.goal.erase l) := Finset.subset_insert _ _
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have h := minLen_goalSet_le (T := T) hsub1 h1
      have hT_eq : goalSet T T.goal = T := rfl
      rw [hT_eq] at h
      rw [restrict_eq_goalSet]
      exact h
    · have h := minLen_goalSet_le (T := T) hsub2 h2
      rw [restrict_eq_goalSet, flipGoal]
      exact h
  · have hsol : (restrictTask T l).Solvable := by
      obtain ⟨σ, hσ⟩ := h1
      exact ⟨σ, restrict_solves hσ⟩
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
    have hval : T.Valid T.init π := (valid_restrictTask T l T.init π).1 hπ.1
    have hgoal : ∀ l' ∈ T.goal.erase l, (run T.init π).Sat l' := hπ.2
    by_cases hsat : (run T.init π).Sat l
    · have hT : T.Solves π := by
        refine ⟨hval, ?_⟩
        intro l' hl'
        by_cases hll : l' = l
        · subst hll; exact hsat
        · exact hgoal l' (Finset.mem_erase.mpr ⟨hll, hl'⟩)
      calc min (minLen T) (minLen (flipGoal T l)) ≤ minLen T := min_le_left _ _
        _ ≤ π.length := minLen_le hT
        _ = minLen (restrictTask T l) := hlen
    · have hsat' : (run T.init π).Sat (Lit.twin l) := (sat_twin_iff _ l).2 hsat
      have hT : (flipGoal T l).Solves π := by
        refine ⟨(valid_goalSet T _ T.init π).2 hval, ?_⟩
        intro l' hl'
        rcases Finset.mem_insert.mp hl' with hll | hll
        · subst hll; exact hsat'
        · exact hgoal l' hll
      calc min (minLen T) (minLen (flipGoal T l)) ≤ minLen (flipGoal T l) := min_le_right _ _
        _ ≤ π.length := minLen_le hT
        _ = minLen (restrictTask T l) := hlen

/-- **The increment is the drop in optimal length when one goal literal is flipped**: at *any* goal
(not only a total one), `L(T) − L(T − l) = max 0 (L(T) − L(T with l flipped))`. -/
theorem increment_eq_flip (T : Task (Fin n)) (l : Lit (Fin n))
    (h1 : T.Solvable) (h2 : (flipGoal T l).Solvable) :
    minLen T - minLen (restrictTask T l) = max 0 (minLen T - minLen (flipGoal T l)) := by
  rw [minLen_restrict_eq_min_flip T l h1 h2]
  omega

/-! ### The same marginal form in the relocation currency -/

/-- `f` is closed under multiplication by the argument (needed to turn `f n` per goal literal into
a polynomial in `n`). -/
theorem IsPoly.mul_id {f : ℕ → ℕ} (hf : IsPoly f) : IsPoly (fun m => f m * m) := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨C, k + 1, fun m => ?_⟩
  have h1 : f m ≤ C * (m + 1) ^ k := hC m
  have h2 : m ≤ m + 1 := Nat.le_succ m
  calc f m * m ≤ (C * (m + 1) ^ k) * (m + 1) := Nat.mul_le_mul h1 h2
    _ = C * ((m + 1) ^ k * (m + 1)) := by ring
    _ = C * (m + 1) ^ (k + 1) := by rw [Nat.pow_succ]

/-- The minimum number of relocations of a solving plan, or `0` if the task is unsolvable. -/
noncomputable def minReloc (T : Task (Fin n)) : ℕ :=
  if h : ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π = m
  then Nat.find h else 0

theorem exists_reloc_of_solvable {T : Task (Fin n)} (h : T.Solvable) :
    ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π = m := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨relocCount π, π, hπ, rfl⟩

theorem minReloc_spec {T : Task (Fin n)} (h : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π = minReloc T := by
  have h' := exists_reloc_of_solvable h
  have hdef : minReloc T = Nat.find h' := by simp only [minReloc, dif_pos h']
  rw [hdef]
  obtain ⟨π, hπ, hlen⟩ := Nat.find_spec h'
  exact ⟨π, hπ, hlen⟩

theorem minReloc_le {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) :
    minReloc T ≤ relocCount π := by
  have h' := exists_reloc_of_solvable ⟨π, h⟩
  have hdef : minReloc T = Nat.find h' := by simp only [minReloc, dif_pos h']
  rw [hdef]
  exact Nat.find_min' h' ⟨π, h, rfl⟩

theorem minReloc_eq_zero_of_not_solvable {T : Task (Fin n)} (h : ¬ T.Solvable) :
    minReloc T = 0 := by
  have h' : ¬ ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π = m := by
    intro hm
    obtain ⟨_, π, hπ, _⟩ := hm
    exact h ⟨π, hπ⟩
  simp only [minReloc, dif_neg h']

theorem minReloc_restrict_le {T : Task (Fin n)} (hT : T.Solvable) (l : Lit (Fin n)) :
    minReloc (restrictTask T l) ≤ minReloc T := by
  obtain ⟨π, hπ, hlen⟩ := minReloc_spec hT
  have h1 : minReloc (restrictTask T l) ≤ relocCount π := minReloc_le (restrict_solves hπ)
  rw [hlen] at h1
  exact h1

/-- **The marginal form in the relocation currency**: some goal literal can be deleted at a cost of
at most `g n` relocations. -/
def RelocMarg (g : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, minReloc T ≤ minReloc (restrictTask T l) + g n

/-- The deletion chain in the relocation currency. -/
theorem minReloc_le_of_RelocMarg (g : ℕ → ℕ) (h : RelocMarg g) (n : ℕ) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → minReloc T ≤ g n * T.goal.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk
    by_cases hsol : T.Solvable
    · by_cases hemp : T.goal = ∅
      · have h0 : T.Solves [] := by
          refine ⟨trivial, ?_⟩
          intro l hl
          rw [hemp] at hl
          exact absurd hl (by simp)
        have h1 : minReloc T ≤ 0 := by
          simpa [relocCount] using minReloc_le h0
        rw [hemp]
        simp
        omega
      · obtain ⟨l, hl, hstep⟩ := h n T hsol (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hcardeq : (restrictTask T l).goal.card = T.goal.card - 1 := by
          show (T.goal.erase l).card = T.goal.card - 1
          rw [Finset.card_erase_of_mem hl]
        have hpos : 1 ≤ T.goal.card := Finset.card_pos.mpr ⟨l, hl⟩
        have hlt : (restrictTask T l).goal.card < k := by omega
        have hT' : (restrictTask T l).Solvable := by
          obtain ⟨π, hπ, _⟩ := minReloc_spec hsol
          exact ⟨π, restrict_solves hπ⟩
        have hih := ih _ hlt (restrictTask T l) rfl
        have hexp : g n * T.goal.card = g n * ((restrictTask T l).goal.card + 1) := by
          rw [hcardeq]
          have hone : T.goal.card - 1 + 1 = T.goal.card := by omega
          rw [hone]
        calc minReloc T ≤ minReloc (restrictTask T l) + g n := hstep
          _ ≤ g n * (restrictTask T l).goal.card + g n := Nat.add_le_add_right hih (g n)
          _ = g n * ((restrictTask T l).goal.card + 1) := by ring
          _ = g n * T.goal.card := hexp.symm
    · rw [minReloc_eq_zero_of_not_solvable hsol]
      simp

/-- **A polynomial relocation-increment bound gives `PolyReloc`.** -/
theorem polyReloc_of_RelocMarg {g : ℕ → ℕ} (hg : IsPoly g) (h : RelocMarg g) : PolyReloc := by
  refine ⟨fun m => g m * m, IsPoly.mul_id hg, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := minReloc_spec hT
  refine ⟨π, hπ, ?_⟩
  rw [hlen]
  calc minReloc T ≤ g n * T.goal.card := minReloc_le_of_RelocMarg g h n T.goal.card T rfl
    _ ≤ g n * n := Nat.mul_le_mul_left (g n) (goal_card_le_of_solvable hT)

/-- **`PolyReloc` implies the relocation-increment bound** with the same polynomial. -/
theorem RelocMarg_of_polyReloc (h : PolyReloc) : ∃ g : ℕ → ℕ, IsPoly g ∧ RelocMarg g := by
  obtain ⟨q, hq, hb⟩ := h
  refine ⟨q, hq, ?_⟩
  intro n T hT hne
  obtain ⟨l, hl⟩ := hne
  refine ⟨l, hl, ?_⟩
  obtain ⟨π, hπ, hrel⟩ := hb n T hT
  have h1 : minReloc T ≤ q n := le_trans (minReloc_le hπ) hrel
  have h0 : 0 ≤ minReloc (restrictTask T l) := Nat.zero_le _
  omega

/-- **The relocation currency is equivalent with any polynomial increment bound**: chasing
`reloc ≤ n|G|` (false, f34 of d1) is not necessary — any polynomial increment suffices. -/
theorem polyReloc_iff_exists_RelocMarg :
    PolyReloc ↔ ∃ g : ℕ → ℕ, IsPoly g ∧ RelocMarg g :=
  ⟨RelocMarg_of_polyReloc, fun h => by
    obtain ⟨g, hg, hgm⟩ := h
    exact polyReloc_of_RelocMarg hg hgm⟩

/-- The same statement transported to plan length. -/
theorem polyPlans_iff_exists_RelocMarg :
    PolyPlans ↔ ∃ g : ℕ → ℕ, IsPoly g ∧ RelocMarg g :=
  polyPlans_iff_polyReloc.trans polyReloc_iff_exists_RelocMarg

theorem inNP_of_RelocMarg {g : ℕ → ℕ} (hg : IsPoly g) (h : RelocMarg g) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyReloc (polyReloc_of_RelocMarg hg h)

end Increment

end Strips11
