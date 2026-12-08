import StripsOneOne.TheoremK
import StripsOneOne.Corollaries

/-!
# Polynomial classes (Corollaries K1 and K2) and the plan version of Theorem K

* `exists_shortest`: a solvable task has a shortest TG solution.
* `plan_bound`: a solvable task without self-flips has a plan of length
  `≤ (3n + C + 1)·(Q n + 1)`, where `C` counts the literal-level choice changes of a shortest TG
  solution.
* `choiceChanges_eq_zero_of_deterministic` (K1): if no literal is the precondition of two
  different actions, there are no choice changes.
* `choiceChanges_eq_zero_of_twin` (K2): if the twin of every *branching* literal (precondition of
  two different actions) is no action effect, a shortest solution has no choice changes.
* `plan_bound_K1`, `plan_bound_K2`: hence polynomial plans, `≤ (3n + 1)·(Q n + 1)`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A solvable task has a shortest TG solution. -/
theorem exists_shortest {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ P₀ ss, IsShortest T P₀ ss := by
  classical
  have hex : ∃ L, ∃ P₀ ss, IsTGSolution T P₀ ss ∧ ss.length = L := by
    obtain ⟨P₀, ss, hsol, _⟩ := tgSolution_of_plan hπ
    exact ⟨_, P₀, ss, hsol, rfl⟩
  obtain ⟨P₀, ss, hsol, hlen⟩ := Nat.find_spec hex
  refine ⟨P₀, ss, hsol, fun P₀' ss' hsol' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨P₀', ss', hsol', rfl⟩

/-- **Theorem K for plans.**  A solvable task without self-flips has a plan whose length is
bounded in terms of the choice changes of a shortest TG solution. -/
theorem plan_bound {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) :
    ∃ P₀ ss, IsShortest T P₀ ss ∧ T.IsPlan (ss.map Step.act) ∧
      ss.length ≤ (3 * n + choiceChanges ss + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  exact ⟨P₀, ss, h, plan_of_tgSolution h.1, theoremK h hflip⟩

/-- Exits are effects of moves of the run. -/
lemma exitAt_witness {ss : List (Step n)} :
    ∀ k l e, exitAt ss k l = some e →
      ∃ j, ∃ hj : j < ss.length, j < k ∧ ss[j].split = false ∧ ss[j].act.pre = l ∧ ss[j].act.eff = e := by
  intro k
  induction k with
  | zero => intro l e h; simp [exitAt] at h
  | succ k ih =>
    intro l e h
    unfold exitAt at h
    split at h
    · rename_i st hst
      have hk : k < ss.length := by
        by_contra hcon; rw [List.getElem?_eq_none (by omega)] at hst; cases hst
      rw [getElem?_some hk] at hst; cases hst
      split_ifs at h with hc
      · cases h; exact ⟨k, hk, by omega, hc.1, hc.2, rfl⟩
      · obtain ⟨j, hj, h1, h2⟩ := ih l e h; exact ⟨j, hj, by omega, h2⟩
    · obtain ⟨j, hj, h1, h2⟩ := ih l e h; exact ⟨j, hj, by omega, h2⟩

/-- **Corollary K1.**  If no literal is the precondition of two different actions, a TG run has
no literal-level choice changes. -/
theorem choiceChanges_eq_zero_of_deterministic {T : Task n} {P Q : Finset (Lit n)}
    {ss : List (Step n)} (hrun : TGRun T P ss Q)
    (hdet : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a = b) : choiceChanges ss = 0 := by
  refine choiceChanges_eq_zero_of (fun k hk _ e he => ?_)
  by_contra hne
  obtain ⟨j, hj, _, _, hpre, heff⟩ := exitAt_witness k _ e he
  have := hdet _ (valid_conf hrun j hj).1 _ (valid_conf hrun k hk).1 hpre
  exact hne (heff ▸ this ▸ rfl)

/-- A literal present at time `k` but not at time `0` was entered before `k`. -/
lemma entered_of_mem {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)}
    (hrun : TGRun T P ss Q) {l : Lit n} :
    ∀ a k, a ≤ k → k ≤ ss.length → l ∉ conf P ss a → l ∈ conf P ss k →
      ∃ i, ∃ hi : i < ss.length, a ≤ i ∧ i < k ∧ ss[i].act.eff = l := by
  intro a k hak hk hla hlk
  induction k, hak using Nat.le_induction with
  | base => exact absurd hlk hla
  | succ k hak ih =>
    have hkL : k < ss.length := by omega
    by_cases hl' : l ∈ conf P ss k
    · obtain ⟨i, hi, h1, h2, h3⟩ := ih (by omega) hl'
      exact ⟨i, hi, h1, by omega, h3⟩
    · rw [conf_succ P ss k hkL, Step.next, Finset.mem_insert] at hlk
      rcases hlk with h | h
      · exact ⟨k, hkL, hak, by omega, h.symm⟩
      · exact absurd (ss[k].base_subset _ h) hl'

/-- **Corollary K2.**  If the twin of every branching literal is no action effect, a shortest
solution has no literal-level choice changes. -/
theorem choiceChanges_eq_zero_of_twin {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss)
    (htwin : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → ∀ c ∈ T.acts, c.eff ≠ a.pre.neg) :
    choiceChanges ss = 0 := by
  have hrun := h.1.2
  refine choiceChanges_eq_zero_of (fun k hk hsk e he => ?_)
  by_contra hne
  obtain ⟨j, hj, hjk, hsj, hpre, heff⟩ := exitAt_witness k _ e he
  have hbranch : ss[j].act ≠ ss[k].act := fun h' => hne (by rw [← heff, h'])
  have hnotw : ∀ c ∈ T.acts, c.eff ≠ ss[k].act.pre.neg := by
    intro c hc
    have := htwin _ (valid_conf hrun j hj).1 _ (valid_conf hrun k hk).1 (by rw [hpre]) hbranch c hc
    rwa [hpre] at this
  set l := ss[k].act.pre with hl
  have hlj : l ∈ conf P₀ ss j := hpre ▸ (valid_conf hrun j hj).2.1
  have hlk : l ∈ conf P₀ ss k := (valid_conf hrun k hk).2.1
  -- step `j` moves the token away from `l`
  have hlj1 : l ∉ conf P₀ ss (j + 1) := by
    have hnext := conf_succ P₀ ss j hj
    have hstut := h.conf_succ_ne j hj
    intro hm
    rw [hnext, Step.next, Finset.mem_insert] at hm
    rcases hm with hm | hm
    · -- a move `l → l` would be a stutter
      apply hstut
      rw [hnext, Step.next, ← hm]
      simp only [Step.base, hsj, Bool.false_eq_true, if_false, hpre]
      exact Finset.insert_erase hlj
    · simp only [Step.base, hsj, Bool.false_eq_true, if_false, Finset.mem_erase] at hm
      exact hm.1 hpre.symm
  -- `l` was entered again between `j` and `k`
  obtain ⟨i, hi, hji, hik, hie⟩ := entered_of_mem hrun (j + 1) k (by omega) (by omega) hlj1 hlk
  -- every entry into the variable of `l` is into `l`
  have honly : ∀ k' (hk' : k' < ss.length), ss[k'].act.eff.var = l.var → ss[k'].act.eff = l := by
    intro k' hk' hv
    rcases Lit.eq_or_eq_neg_of_var_eq hv.symm with h1 | h1
    · exact h1
    · exact absurd h1 (hnotw _ (valid_conf hrun k' hk').1)
  by_cases h0 : l ∈ conf P₀ ss 0
  · -- `l` is initially occupied: the first entry into its variable contradicts `convoy_initial`
    classical
    have hex : ∃ i', ∃ hi' : i' < ss.length, ss[i'].act.eff.var = l.var := ⟨i, hi, by rw [hie]⟩
    obtain ⟨hi'L, hi'v⟩ := Nat.find_spec hex
    apply convoy_initial h (by simpa using h0) hi'L (fun k' hk' hlt hv => Nat.find_min hex hlt ⟨hk', hv⟩)
    exact honly _ hi'L hi'v
  · -- `l` was entered before `j` as well: two entries contradict `enter_once`
    obtain ⟨i₀, hi₀, -, hi₀j, hi₀e⟩ := entered_of_mem hrun 0 j (by omega) (by omega) h0 hlj
    exact enter_once h hnotw (by omega : i₀ < i) hi hi₀e hie

/-- **Corollary K1 for plans.**  If no literal is the precondition of two different actions and
there are no self-flips, every solvable task has a plan of length `≤ (3n + 1)·(Q n + 1)`. -/
theorem plan_bound_K1 {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hdet : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a = b) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (3 * n + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h, hplan, hlen⟩ := plan_bound hπ hflip
  rw [choiceChanges_eq_zero_of_deterministic h.1.2 hdet] at hlen
  exact ⟨_, hplan, by simpa using hlen⟩

/-- **Corollary K2 for plans.** -/
theorem plan_bound_K2 {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (htwin : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → ∀ c ∈ T.acts, c.eff ≠ a.pre.neg) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (3 * n + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h, hplan, hlen⟩ := plan_bound hπ hflip
  rw [choiceChanges_eq_zero_of_twin h htwin] at hlen
  exact ⟨_, hplan, by simpa using hlen⟩

end STRIPS.OneOne
