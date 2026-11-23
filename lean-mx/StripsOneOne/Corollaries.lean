import StripsOneOne.Convoy

/-!
# Corollaries of the convoy lemma

`enter_once`: if no action of the task has effect `¬l`, a shortest solution enters `l` at most
once (Corollary K2 of the project notes: such a literal never changes its exit).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- If no action has the twin of `l` as effect, a shortest solution enters `l` at most once. -/
theorem enter_once {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {l : Lit n} (htwin : ∀ a ∈ T.acts, a.eff ≠ l.neg) {i j : ℕ} (hij : i < j)
    (hj : j < ss.length) (hi : (ss[i]'(by omega)).act.eff = l) (hjl : ss[j].act.eff = l) : False := by
  classical
  have hent : ∀ k (hk : k < ss.length), ss[k].act.eff.var = l.var → ss[k].act.eff = l := by
    intro k hk hv
    rcases Lit.eq_or_eq_neg_of_var_eq hv.symm with h1 | h1
    · exact h1
    · exact absurd h1 (htwin _ (valid_conf h.1.2 k hk).1)
  -- the next entry into the variable of `l` after `i`
  have hex : ∃ d, ∃ hd : i + 1 + d < ss.length, ss[i + 1 + d].act.eff.var = l.var :=
    ⟨j - i - 1, by omega, by simp only [show i + 1 + (j - i - 1) = j by omega]; rw [hjl]⟩
  obtain ⟨hd, hvar⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hno : ∀ k (hk : k < ss.length), i < k → k < i + 1 + d →
      ss[k].act.eff.var ≠ (ss[i]'(by omega)).act.eff.var := by
    intro k hk h1 h2 hv
    rw [hi] at hv
    exact Nat.find_min hex (show k - (i + 1) < d by omega)
      ⟨by omega, by simpa [show i + 1 + (k - (i + 1)) = k by omega] using hv⟩
  exact convoy_steps h (by omega : i < i + 1 + d) hd hno (by rw [hent _ hd hvar, hi])

end STRIPS.OneOne
