/-
Canonical form of the open question.

Combining three machine-checked normal forms — complementing against the initial state
(`Normalize.compTask`), the total-goal sibling of a shortest plan (`TotalGoal.padTask`), and the
elimination of self-reading actions (`NoFlip.extTask`) — the small-solution hypothesis is
equivalent to its restriction to tasks that

  (i) have no self-reading action (`a.pre.var ≠ a.eff.var` for every action),
  (ii) have a total goal (`|goal| = n`),
  (iii) start at `0^n`.

In that regime every step is a relocation (`relocCount π = π.length`), so the surviving
conjecture `relocCount π ≤ n·|G|` there is exactly the statement `minLen ≤ n²`.
-/
import Strips11.Normalize
import Strips11.TotalGoal
import Strips11.RelocNP
import Strips11.NoFlip

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

theorem extState_allFalse (n : ℕ) : extState (allFalse n) = allFalse (n + 1) := by
  funext v
  rcases Fin.eq_castSucc_or_eq_last v with ⟨u, rfl⟩ | rfl
  · rw [extState_orig, allFalse, allFalse]
  · rw [extState_ext, allFalse]

/-- A bound for the canonical regime: no self-reading action, total goal, start `0^n`. -/
def NoFlipZeroTotalBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n → T.goal.card = n →
    (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → minLen T ≤ p n

/-- Shifting a polynomial bound by one keeps it polynomial. -/
theorem isPoly_shift {p : ℕ → ℕ} (hp : IsPoly p) : IsPoly (fun m => p (m + 1)) := by
  obtain ⟨C, k, hC⟩ := hp
  refine ⟨C * 2 ^ k, k, fun m => ?_⟩
  have h1 : p (m + 1) ≤ C * (m + 1 + 1) ^ k := hC (m + 1)
  have h2 : (m + 1 + 1) ^ k ≤ (2 * (m + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  have h3 : (2 * (m + 1)) ^ k = 2 ^ k * (m + 1) ^ k := Nat.mul_pow 2 (m + 1) k
  calc p (m + 1) ≤ C * (m + 1 + 1) ^ k := h1
    _ ≤ C * (2 * (m + 1)) ^ k := Nat.mul_le_mul_left C h2
    _ = C * 2 ^ k * (m + 1) ^ k := by rw [h3]; ring

theorem noFlipZeroTotalBound_of_polyPlans (h : PolyPlans) :
    ∃ p : ℕ → ℕ, IsPoly p ∧ NoFlipZeroTotalBound p := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun m T hT _ _ _ => by
    obtain ⟨π, hπ, hlen⟩ := hb m T hT
    exact (minLen_le hπ).trans hlen⟩

/-- **The canonical regime suffices.** -/
theorem polyPlans_of_noFlipZeroTotalBound {p : ℕ → ℕ} (hp : IsPoly p)
    (h : NoFlipZeroTotalBound p) : PolyPlans := by
  refine polyPlans_of_noFlip (fun m => p (m + 1)) (isPoly_shift hp) ?_
  intro m T hnf hT
  -- (1) complement against the initial state: the start becomes `0^m`
  set T₁ := compTask T.init T with hT₁
  have h1sol : T₁.Solvable := (compTask_solvable T.init T).1 hT
  have h1min : minLen T₁ = minLen T := compTask_minLen _ _
  have h1init : T₁.init = allFalse m := compTask_self_init T
  -- (2) eliminate self-reading actions: one extra variable, still `0^(m+1)`
  have h2sol : (extTask T₁).Solvable := (solvable_iff_ext T₁).mp h1sol
  have h2min : minLen (extTask T₁) = minLen T₁ := minLen_ext T₁
  have h2nf : ∀ a ∈ (extTask T₁).acts, a.pre.var ≠ a.eff.var := extTask_noFlip T₁
  have h2init : (extTask T₁).init = allFalse (m + 1) := by
    show extState T₁.init = allFalse (m + 1)
    rw [h1init, extState_allFalse]
  -- (3) pad the goal to the total goal at the end of a shortest plan
  obtain ⟨π, hπ, hlen⟩ := minLen_spec h2sol
  obtain ⟨hv, hg⟩ := hπ
  have h3sol : (padTask (extTask T₁) (run (extTask T₁).init π)).Solvable :=
    ⟨π, (padTask_solves_iff _ _ π).2 ⟨hv, rfl⟩⟩
  have h3le : minLen (padTask (extTask T₁) (run (extTask T₁).init π)) ≤ minLen (extTask T₁) := by
    rw [← hlen]
    exact minLen_le ((padTask_solves_iff _ _ π).2 ⟨hv, rfl⟩)
  have h3ge : minLen (extTask T₁) ≤ minLen (padTask (extTask T₁) (run (extTask T₁).init π)) := by
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec h3sol
    have h1 : minLen (extTask T₁) ≤ σ.length :=
      minLen_le (solves_of_padTask hg hσ)
    omega
  have h3min : minLen (padTask (extTask T₁) (run (extTask T₁).init π)) = minLen (extTask T₁) :=
    le_antisymm h3le h3ge
  have h3init : (padTask (extTask T₁) (run (extTask T₁).init π)).init = allFalse (m + 1) := by
    show (extTask T₁).init = allFalse (m + 1)
    exact h2init
  have h3nf : ∀ a ∈ (padTask (extTask T₁) (run (extTask T₁).init π)).acts,
      a.pre.var ≠ a.eff.var := h2nf
  have h3card : (padTask (extTask T₁) (run (extTask T₁).init π)).goal.card = m + 1 :=
    card_padTask _ _
  have hbound := h (m + 1) _ h3sol h3init h3card h3nf
  rw [h3min, h2min, h1min] at hbound
  exact hbound

/-- **Canonical form of the small-solution hypothesis.** -/
theorem polyPlans_iff_noFlipZeroTotalBound :
    PolyPlans ↔ ∃ p : ℕ → ℕ, IsPoly p ∧ NoFlipZeroTotalBound p := by
  constructor
  · exact noFlipZeroTotalBound_of_polyPlans
  · rintro ⟨p, hp, h⟩
    exact polyPlans_of_noFlipZeroTotalBound hp h

/-- **In the canonical regime every step is a relocation**, so a bound on relocations is a bound
on plan length and conversely. -/
theorem relocCount_eq_length_canonical {T : Task (Fin n)}
    (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {π : List (Action (Fin n))} (hπ : T.Valid T.init π) :
    relocCount π = π.length :=
  relocCount_eq_length_of_noFlip π fun a ha => h a (valid_mem_acts T T.init π hπ a ha)

end Witness

end Strips11

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### The relocation form on the canonical regime -/

/-- A polynomial bound on the relocations of a solving plan, for canonical tasks only. -/
def CanonicalRelocBound (q : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.init = allFalse n → T.goal.card = n →
    (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ q n

theorem canonicalRelocBound_of_polyReloc (h : PolyReloc) :
    ∃ q : ℕ → ℕ, IsPoly q ∧ CanonicalRelocBound q := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, fun m T hT _ _ _ => hb m T hT⟩

/-- **The relocation form of the question is decided on the canonical regime.** -/
theorem polyReloc_of_canonicalRelocBound {q : ℕ → ℕ} (hq : IsPoly q)
    (h : CanonicalRelocBound q) : PolyReloc := by
  refine ⟨fun m => q (m + 1), isPoly_shift hq, fun m T hT => ?_⟩
  -- canonicalise exactly as in `polyPlans_of_noFlipZeroTotalBound`
  set T₁ := compTask T.init T with hT₁
  have h1sol : T₁.Solvable := (compTask_solvable T.init T).1 hT
  have h1min : minLen T₁ = minLen T := compTask_minLen _ _
  have h1init : T₁.init = allFalse m := compTask_self_init T
  have h2sol : (extTask T₁).Solvable := (solvable_iff_ext T₁).mp h1sol
  have h2min : minLen (extTask T₁) = minLen T₁ := minLen_ext T₁
  have h2nf : ∀ a ∈ (extTask T₁).acts, a.pre.var ≠ a.eff.var := extTask_noFlip T₁
  have h2init : (extTask T₁).init = allFalse (m + 1) := by
    show extState T₁.init = allFalse (m + 1)
    rw [h1init, extState_allFalse]
  obtain ⟨π, hπ, hlen⟩ := minLen_spec h2sol
  obtain ⟨hv, hg⟩ := hπ
  set T₂ := padTask (extTask T₁) (run (extTask T₁).init π) with hT₂
  have h3sol : T₂.Solvable := ⟨π, (padTask_solves_iff _ _ π).2 ⟨hv, rfl⟩⟩
  have h3le : minLen T₂ ≤ minLen (extTask T₁) := by
    rw [← hlen]
    exact minLen_le ((padTask_solves_iff _ _ π).2 ⟨hv, rfl⟩)
  have h3ge : minLen (extTask T₁) ≤ minLen T₂ := by
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec h3sol
    have h1 : minLen (extTask T₁) ≤ σ.length := minLen_le (solves_of_padTask hg hσ)
    omega
  have h3min : minLen T₂ = minLen (extTask T₁) := le_antisymm h3le h3ge
  have h3init : T₂.init = allFalse (m + 1) := h2init
  have h3nf : ∀ a ∈ T₂.acts, a.pre.var ≠ a.eff.var := h2nf
  have h3card : T₂.goal.card = m + 1 := card_padTask _ _
  obtain ⟨ρ, hρ, hρlen⟩ := h (m + 1) T₂ h3sol h3init h3card h3nf
  have hρnf : relocCount ρ = ρ.length :=
    relocCount_eq_length_of_noFlip ρ
      (fun a ha => h3nf a (valid_mem_acts T₂ T₂.init ρ hρ.1 a ha))
  have hmin3 : minLen T₂ ≤ q (m + 1) := by
    calc minLen T₂ ≤ ρ.length := minLen_le hρ
      _ = relocCount ρ := hρnf.symm
      _ ≤ q (m + 1) := hρlen
  have hmin : minLen T ≤ q (m + 1) := by
    rw [← h1min, ← h2min, ← h3min]
    exact hmin3
  obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hT
  refine
    ⟨σ, hσ, by
      calc relocCount σ ≤ σ.length := relocCount_le_length σ
        _ = minLen T := hσlen
        _ ≤ q (m + 1) := hmin⟩

theorem polyReloc_iff_canonicalRelocBound :
    PolyReloc ↔ ∃ q : ℕ → ℕ, IsPoly q ∧ CanonicalRelocBound q := by
  constructor
  · exact canonicalRelocBound_of_polyReloc
  · rintro ⟨q, hq, h⟩
    exact polyReloc_of_canonicalRelocBound hq h

end Witness

end Strips11
