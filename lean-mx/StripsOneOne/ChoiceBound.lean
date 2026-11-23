import StripsOneOne.Star

/-!
# The counting form of the open hypothesis (HANDOFF.md §32)

Theorem K bounds the length of a shortest solution by its number of literal-level choice changes.
So it suffices that *some* shortest solution of every self-flip-free task has polynomially many
choice changes (`ChoiceBound`).  ConjD\* (`CausalSepStar`) is one way to get this
(`choiceChanges_le_of_causalSepStar`); the counting route of HANDOFF §32 aims at the bound
directly.  `plan_bound_of_choiceBound` is the NP consequence; `choiceBound_of_causalSepStar` shows
that the counting form is implied by the ConjD* form.
-/

namespace STRIPS.OneOne

/-- Every solvable self-flip-free task on `m` variables has a shortest solution with at most `B m`
choice changes. -/
def ChoiceBound (B : ℕ → ℕ) : Prop :=
  ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
    ∃ P₀ ss, IsShortest T P₀ ss ∧ choiceChanges ss ≤ B m

variable {n : ℕ}

/-- **Polynomial plans from a bound on choice changes.** -/
theorem plan_bound_of_choiceBound {B : ℕ → ℕ} (hB : ChoiceBound B) {T : Task n}
    {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (9 * n + B (3 * n) + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hC⟩ := hB _ _ π₁ T.sf_noflip h₁
  have hK := theoremK h T.sf_noflip
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  refine le_trans hlen' (le_trans hK (Nat.mul_le_mul_right _ ?_))
  omega

/-- ConjD\* for some shortest solution of every task gives the counting form. -/
theorem choiceBound_of_causalSepStar {r : Bool}
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) →
      T.IsPlan π → ∃ P₀ ss, IsShortest T P₀ ss ∧ CausalSepStar r P₀ ss) :
    ChoiceBound (fun m => 2 * m * (2 * ((2 * m + 1) * (2 * m) + m) + 1)) := by
  intro m T π hf hπ
  obtain ⟨P₀, ss, h, hsep⟩ := hS m T π hf hπ
  exact ⟨P₀, ss, h, choiceChanges_le_of_causalSepStar h hsep⟩

end STRIPS.OneOne
