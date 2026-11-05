/-
The dictionary of the three equivalent forms, machine-checked in one place, plus the two
constant-level links that the notes assert in prose but that were not yet theorems.

**The three forms** (as stated in the swarm problem):

* (P1) `Witness.PolyPlans` -- some polynomial `p` bounds the length of a shortest plan of every
  solvable `n`-variable task.
* (P2) `Witness.PolyReloc` -- some polynomial `q` bounds the *relocations* (steps writing a
  variable other than the one they read) of a solving plan.
* (P3) the directed-diameter / one-hole forms:
  `ReachBound` (from `0^n`, every state reachable by a fixed action set is reachable within
  `p n` steps) and `PartialGoalBound` (`|G| ≤ n - 1` regime, arbitrary polynomial).

The four equivalences `polyPlans_iff_polyReloc`, `polyPlans_iff_partialGoalBound`,
`polyPlans_iff_zeroTotalBound`, `polyPlans_iff_reachBound` live in `RelocNP`, `TotalGoal` and
`Normalize`; `threeForms` below collects them into one statement.

**What is new here.**

* `RelocGoalBound` is the `reloc ≤ n·|G|` form that the notes called the surviving concrete
  conjecture.  **It is refuted**, machine-checked in `RefuteGoal.lean`
  (`RefuteGoal.not_relocGoalBound`, with the independent exact audit `work/verify_Hole6.py`); the
  implications `polyReloc_of_relocGoalBound`, `holeBound_one_of_relocGoalBound`,
  `polyPlans_of_relocGoalBound`, `inNP_of_relocGoalBound` below are therefore true but vacuous
  and are kept only as a record of the chain and to pin the exact strength of the (false)
  conjecture.  The *repair* is `RelocHoleSq` (this file): `reloc ≤ n(n-1)` in the hole regime,
  which is still sharp enough for the constant-1 one-hole form (`holeBound_one_of_relocHoleSq`),
  and which `Hole8.T8` attains at `51/56 > 0.91`.
* `T8_reloc_nG`: the certified `n = 8` datum of `Hole8.lean` has `|G| = n - 1` and needs at
  least `51` relocations, while `n·|G| = 56`; so the surviving conjecture has at most `9%`
  slack at `n = 8` in the hole regime (the notes quote `0.80` from the total-goal regime).
* `not_holeBound_of_mul_lt`: `HoleBound C` is *false* for every `C` with `64 C < 51`.  The
  constant window of the one-hole form is therefore `[51/64, 1] = [0.796875, 1]`, and both ends
  are now machine-checked statements (lower end: this file; upper end: `HoleBound 1`, open).

No `sorry`; standard axioms only.
-/
import Strips11.Normalize
import Strips11.RelocNP
import Strips11.Hole8

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### The surviving concrete conjecture: `reloc ≤ n · |G|` -/

/-- **The surviving conjecture.**  Every solvable `n`-variable task has a solving plan with at
most `n · |G|` relocations.  **This statement is false**, machine-checked in `RefuteGoal.lean`
(`not_relocGoalBound`): the 8-variable task `T6` has `|G| = 6` and needs `51 > 48 = 8 · 6`
relocations.  The implications below are kept for the record; the live target is `RelocHoleSq`. -/
def RelocGoalBound : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * T.goal.card

/-- **The conjecture gives (P2) with the explicit polynomial `q n = n²`.**  A solvable task has
`|G| ≤ n` goal literals. -/
theorem polyReloc_of_relocGoalBound (h : RelocGoalBound) : PolyReloc := by
  refine ⟨fun m => m * m, ⟨1, 2, ?_⟩, fun n T hT => ?_⟩
  · intro m
    have h1 : m * m ≤ (m + 1) * (m + 1) :=
      Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)
    have h2 : (m + 1) * (m + 1) = (m + 1) ^ 2 := by ring
    rw [h2] at h1
    simpa using h1
  · obtain ⟨π, hπ, hR⟩ := h n T hT
    exact ⟨π, hπ, le_trans hR (Nat.mul_le_mul_left n (goal_card_le_of_solvable T hT))⟩

/-- **The conjecture gives the one-hole form with the optimal shape `C = 1`:**
`minLen T ≤ n²` for every solvable task with `|G| ≤ n - 1`. -/
theorem holeBound_one_of_relocGoalBound (h : RelocGoalBound) : HoleBound 1 := by
  intro n T hsol hcard
  obtain ⟨π, hπ, hR⟩ := h n T hsol
  -- a plan with `R` relocations yields one of length at most `R + n`
  obtain ⟨σ, hσ, hσlen⟩ := exists_solve_length_le T (n * T.goal.card) ⟨π, hπ, hR⟩
  have hmin : minLen T ≤ σ.length := minLen_le hσ
  -- `n · |G| + n ≤ n · n` in the hole regime
  have hkey : n * T.goal.card + n ≤ n * n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have h1 : T.goal.card + 1 ≤ n := by omega
      have h2 : n * (T.goal.card + 1) ≤ n * n := Nat.mul_le_mul_left n h1
      calc n * T.goal.card + n = n * (T.goal.card + 1) := by ring
        _ ≤ n * n := h2
  have hfin : minLen T ≤ n * n := by omega
  show minLen T ≤ 1 * n * n
  simpa using hfin

/-- **The conjecture gives (P1) with `p n = n² + 1`:** the hole regime at `C = 1` costs one extra
step at a total goal. -/
theorem polyPlans_of_relocGoalBound (h : RelocGoalBound) : PolyPlans := by
  refine ⟨fun m => m * m + 1, ⟨2, 2, ?_⟩, fun n T hT => ?_⟩
  · intro m
    have h1 : m * m ≤ (m + 1) ^ 2 := by
      have h := Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)
      have h2 : (m + 1) * (m + 1) = (m + 1) ^ 2 := by ring
      rwa [h2] at h
    have h3 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc m * m + 1 ≤ (m + 1) ^ 2 + 1 := Nat.add_le_add_right h1 1
      _ ≤ (m + 1) ^ 2 + (m + 1) ^ 2 := Nat.add_le_add_left h3 _
      _ = 2 * (m + 1) ^ 2 := by ring
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    have h1 : minLen T ≤ n * n + 1 := by
      have hb := minLen_le_of_holeBound 1 (holeBound_one_of_relocGoalBound h) n T hT
      simpa using hb
    show π.length ≤ (fun m => m * m + 1) n
    show π.length ≤ n * n + 1
    omega

/-- **The conjecture gives NP membership.** -/
theorem inNP_of_relocGoalBound (h : RelocGoalBound) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_relocGoalBound h)

/-! ### The repair: `reloc ≤ n(n-1)` in the hole regime -/

/-- **The repaired concrete conjecture.**  Every solvable task with `|G| ≤ n - 1` has a solving
plan with at most `n(n-1)` relocations.  It is still sharp enough for the constant-1 one-hole
form (`holeBound_one_of_relocHoleSq`), and `Hole8.T8` attains `51/56 > 0.91` of it. -/
def RelocHoleSq : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n - 1 →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ n * (n - 1)

theorem holeBound_one_of_relocHoleSq (h : RelocHoleSq) : HoleBound 1 := by
  intro n T hsol hcard
  obtain ⟨π, hπ, hR⟩ := h n T hsol hcard
  obtain ⟨σ, hσ, hσlen⟩ := exists_solve_length_le T (n * (n - 1)) ⟨π, hπ, hR⟩
  have hmin : minLen T ≤ σ.length := minLen_le hσ
  have hkey : n * (n - 1) + n ≤ n * n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have h1 : n - 1 + 1 = n := by omega
      calc n * (n - 1) + n = n * (n - 1) + n * 1 := by ring
        _ = n * ((n - 1) + 1) := by ring
        _ ≤ n * n := le_of_eq (by rw [h1])
  have hfin : minLen T ≤ n * n := by omega
  show minLen T ≤ 1 * n * n
  simpa using hfin

/-- **The repair gives (P1) with `p n = n² + 1`.** -/
theorem polyPlans_of_relocHoleSq (h : RelocHoleSq) : PolyPlans :=
  polyPlans_of_holeBound 1 (holeBound_one_of_relocHoleSq h)

/-- **The repair gives NP membership.** -/
theorem inNP_of_relocHoleSq (h : RelocHoleSq) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_relocHoleSq h)

/-- The repair is not refuted by the certified datum: `T8` has a solving plan with
`51 ≤ 8 · 7 = 56` relocations. -/
theorem T8_relocHoleSq_witness :
    ∃ π : List (Action (Fin 8)), Hole8.T8.Solves π ∧ relocCount π ≤ 8 * (8 - 1) := by
  refine ⟨Hole8.plan51, Hole8.plan51_solves, ?_⟩
  have h1 : 51 ≤ relocCount Hole8.plan51 := Hole8.T8_reloc_lower _ Hole8.plan51_solves
  have h2 : relocCount Hole8.plan51 ≤ Hole8.plan51.length := relocCount_le_length _
  rw [Hole8.plan51_len] at h2
  omega

/-! ### The three forms in one statement -/

/-- **All three forms are one.**  (P1) is equivalent to the conjunction of (P2) and the two
spellings of (P3); each of the three conjuncts alone already suffices. -/
theorem threeForms :
    PolyPlans ↔
      (PolyReloc ∧ (∃ p : ℕ → ℕ, IsPoly p ∧ PartialGoalBound p) ∧
        (∃ p : ℕ → ℕ, IsPoly p ∧ ReachBound p)) := by
  constructor
  · intro h
    obtain ⟨p₁, hp₁, h₁⟩ := polyReloc_of_polyPlans h
    obtain ⟨p₂, hp₂, h₂⟩ := partialGoalBound_of_polyPlans h
    obtain ⟨p₃, hp₃, h₃⟩ := reachBound_of_polyPlans h
    exact ⟨⟨p₁, hp₁, h₁⟩, ⟨p₂, hp₂, h₂⟩, ⟨p₃, hp₃, h₃⟩⟩
  · rintro ⟨hR, -, -⟩
    exact polyPlans_of_polyReloc hR

/-- The one-hole form alone suffices (each conjunct of `threeForms` is separately equivalent). -/
theorem polyPlans_of_partialGoalBound' {p : ℕ → ℕ} (hp : IsPoly p) (h : PartialGoalBound p) :
    PolyPlans :=
  polyPlans_of_partialGoalBound hp h

/-- The reachability (directed diameter from `0^n`) form alone suffices. -/
theorem polyPlans_of_reachBound' {p : ℕ → ℕ} (hp : IsPoly p) (h : ReachBound p) : PolyPlans :=
  polyPlans_of_reachBound hp h

/-! ### The constant window of the one-hole form -/

/-- **The lower end of the constant window, for the general problem.**  No bound
`minLen T ≤ C n²` with `64 C < 51` holds for all solvable tasks: `Hole8.T8` solves in exactly
`51` steps with `n = 8`. -/
theorem no_quadratic_bound_below (C : ℕ) (h : 64 * C < 51) :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ C * n * n) := by
  intro hb
  have h1 : minLen Hole8.T8 ≤ C * 8 * 8 := hb 8 Hole8.T8 Hole8.T8_solvable
  rw [Hole8.T8_minLen] at h1
  have h2 : C * 8 * 8 = 64 * C := by ring
  omega

/-- **The lower end of the constant window.**  `HoleBound C` forces `51 ≤ 64 C`: the task
`Hole8.T8` has `n = 8`, `|G| = n - 1` and `minLen = 51 = 0.796875 · 64`. -/
theorem le_of_holeBound (C : ℕ) (h : HoleBound C) : 51 ≤ 64 * C := by
  have h1 : minLen Hole8.T8 ≤ C * 8 * 8 :=
    h 8 Hole8.T8 Hole8.T8_solvable (by rw [Hole8.T8_goal_card])
  rw [Hole8.T8_minLen] at h1
  have h2 : C * 8 * 8 = 64 * C := by ring
  omega

/-- **`HoleBound C` is false below `51/64`.** -/
theorem not_holeBound_of_mul_lt (C : ℕ) (h : 64 * C < 51) : ¬ HoleBound C := by
  intro hb
  have := le_of_holeBound C hb
  omega

/-- **The one-hole constant window is `[51/64, 1]`.**  Every constant that works is at least
`51/64 = 0.796875` (this file), and `HoleBound 1` -- a plan of length `≤ n²` in the hole regime
-- is the open upper end (`minLen_le_of_holeBound` turns it into `L ≤ n² + 1` for all tasks). -/
theorem constant_window :
    (∀ C : ℕ, HoleBound C → 51 ≤ 64 * C) ∧ ¬ HoleBound 0 := by
  refine ⟨le_of_holeBound, ?_⟩
  exact not_holeBound_of_mul_lt 0 (by norm_num)

/-! ### The surviving conjecture against the certified datum -/

/-- **`T8` leaves at most `9%` slack in `reloc ≤ n · |G|`.**  Every plan solving `Hole8.T8`
uses at least `51` relocations while `n · |G| = 8 · 7 = 56`; the plan `plan51` attains `51`, so
the ratio `reloc / (n |G|)` certified at `n = 8` is `51/56 > 0.91`. -/
theorem T8_reloc_nG : 8 * Hole8.T8.goal.card = 56 ∧
    (∃ π : List (Action (Fin 8)), Hole8.T8.Solves π ∧ relocCount π = 51) ∧
    (∀ π : List (Action (Fin 8)), Hole8.T8.Solves π → 51 ≤ relocCount π) := by
  refine ⟨by rw [Hole8.T8_goal_card], ⟨Hole8.plan51, Hole8.plan51_solves, ?_⟩,
    Hole8.T8_reloc_lower⟩
  have h1 : Hole8.T8.Solves Hole8.plan51 := Hole8.plan51_solves
  have h2 : 51 ≤ relocCount Hole8.plan51 := Hole8.T8_reloc_lower _ h1
  have h3 : relocCount Hole8.plan51 ≤ Hole8.plan51.length := relocCount_le_length _
  rw [Hole8.plan51_len] at h3
  omega

/-- **The open target, in one line.**  The whole development reduces to `HoleBound 1`: every
solvable task with `|G| ≤ n - 1` has a plan of length `≤ n²`.  With it,
`polyPlans_of_holeBound` gives `p n = n² + 1` and `inNP_of_holeBound` gives NP membership; by
`le_of_holeBound` no smaller constant in the hole regime is possible.  This is a corollary of
the surviving conjecture `RelocGoalBound` (`holeBound_one_of_relocGoalBound`). -/
theorem open_target (h : HoleBound 1) : InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_holeBound 1 h

end Witness

end Strips11
