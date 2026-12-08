import StripsOneOne.DelayCausal
import StripsOneOne.PolyClasses

/-!
# Conjecture D implies STRIPS-1-1 ∈ NP (HANDOFF.md §28a–§28e)

`ConjD` is the open conjecture in a form without token identities.  In a Φ-minimal shortest
solution, take consecutive literal-level choice changes `k₁ < k₂` out of the same literal, with
`b` the effect of `k₁`.  If some step strictly between them in the causal past of `k₂` touches the
variable of `b`, then a novelty event (first departure or split, refreshing convention) lies in the
causal past of `k₂` but not in that of `k₁`.

The remaining windows are handled by the Delay corollary `delay_causal`, and splits are novelty.
So `ConjD` gives causal-past Sep⁺ for every Φ-minimal shortest solution
(`causalSep_of_conjD`), hence polynomial plans for every STRIPS-1-1 task (`plan_bound_of_conjD`).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- **Conjecture D** (identity-free form). -/
def ConjD : Prop :=
  ∀ m (T : Task m) (P₀ : Finset (Lit m)) (ss : List (Step m)),
    (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → PhiMin T P₀ ss →
    ∀ k₁ k₂ (h₁ : k₁ < ss.length) (h₂ : k₂ < ss.length), k₁ < k₂ →
      isChange ss k₁ = true → isChange ss k₂ = true → ss[k₁].act.pre = ss[k₂].act.pre →
      (∀ j (hj : j < ss.length), k₁ < j → j < k₂ → isChange ss j = true →
        ss[j].act.pre ≠ ss[k₁].act.pre) →
      (∃ j, ∃ hj : j < ss.length, k₁ < j ∧ j < k₂ ∧ CLe ss j k₂ ∧
        ¬ ss[j].Avoids ss[k₁].act.eff.var) →
      ∃ f, IsNov true P₀ ss f ∧ CLe ss f k₂ ∧ ¬ CLe ss f k₁

lemma CLe.le {ss : List (Step n)} {i j : ℕ} (h : CLe ss i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hd ih => exact ih.trans hd.1.le

/-- Steps with the same precondition variable are causally ordered by time. -/
lemma CLe_of_pre_var {ss : List (Step n)} {i j : ℕ} (hij : i ≤ j) (hi : i < ss.length)
    (hj : j < ss.length) (h : ss[i].act.pre.var = ss[j].act.pre.var) : CLe ss i j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hlt, hi, hj, Or.inl h⟩

/-- Every solvable task has a Φ-minimal shortest solution. -/
theorem exists_phiMin {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ P₀ ss, PhiMin T P₀ ss := by
  classical
  have hex : ∃ v, ∃ P₀ ss, IsShortest T P₀ ss ∧ phi P₀ ss = v := by
    obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
    exact ⟨_, P₀, ss, h, rfl⟩
  obtain ⟨P₀, ss, hs, hv⟩ := Nat.find_spec hex
  refine ⟨P₀, ss, hs, fun P' ss' hs' => ?_⟩
  rw [hv]
  exact Nat.find_min' hex ⟨P', ss', hs', rfl⟩

/-- **Conjecture D gives causal-past Sep⁺ for Φ-minimal shortest solutions.** -/
theorem causalSep_of_conjD (hD : ConjD) {T : Task n} (hnf : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : PhiMin T P₀ ss) : CausalSepPlus true P₀ ss := by
  classical
  intro k₁ k₂ h₁ h₂ hlt hc₁ hc₂ hpre
  have hrun := h.1.1.2
  set p := ss[k₁].act.pre with hp
  -- the last change out of p before k₂, at or after k₁
  let S := (Finset.range k₂).filter (fun j => k₁ ≤ j ∧ ∃ hj : j < ss.length,
    isChange ss j = true ∧ ss[j].act.pre = p)
  have hS : S.Nonempty := by
    refine ⟨k₁, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, le_rfl, h₁, hc₁, hp.symm⟩
  obtain ⟨k₁', hk₁'⟩ : ∃ k, k = S.max' hS := ⟨_, rfl⟩
  have hk₁'S : k₁' ∈ S := by rw [hk₁']; exact S.max'_mem hS
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk₁'S
  obtain ⟨hk₁'k₂, hk₁k₁', hk₁'L, hc₁', hpre₁'⟩ := hk₁'S
  have hcons : ∀ j (hj : j < ss.length), k₁' < j → j < k₂ → isChange ss j = true →
      ss[j].act.pre ≠ ss[k₁'].act.pre := by
    intro j hj h1 h2 hc he
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨h2, by omega, hj, hc, by rw [he, hpre₁']⟩
    have := S.le_max' j hjS
    rw [← hk₁'] at this
    omega
  have hk₁le : CLe ss k₁ k₁' := CLe_of_pre_var hk₁k₁' h₁ hk₁'L (by rw [hpre₁'])
  -- it suffices to find a witness for the consecutive window (k₁', k₂)
  suffices hw : ∃ f, IsNov true P₀ ss f ∧ CLe ss f k₂ ∧ ¬ CLe ss f k₁' by
    obtain ⟨f, hf, h1, h2⟩ := hw
    exact ⟨f, hf, h1, fun h3 => h2 (h3.trans hk₁le)⟩
  obtain ⟨_, hs₁', hex₁'⟩ := isChange_iff.1 hc₁'
  obtain ⟨_, hs₂, hex₂⟩ := isChange_iff.1 hc₂
  by_contra hno
  -- a split in the window would be novelty
  have hmoves : ∀ j (hj : j < ss.length), k₁' < j → j < k₂ → CLe ss j k₂ → ss[j].split = false := by
    intro j hj h1 h2 h3
    by_contra hsp
    simp only [Bool.not_eq_false] at hsp
    exact hno ⟨j, Or.inr ⟨hj, hsp⟩, h3, fun h4 => absurd h4.le (by omega)⟩
  -- a step touching var(b) would give novelty by Conjecture D
  have havoid : ∀ j (hj : j < ss.length), k₁' < j → j < k₂ → CLe ss j k₂ →
      ss[j].Avoids ss[k₁'].act.eff.var := by
    intro j hj h1 h2 h3
    by_contra hav
    exact hno (hD n T P₀ ss hnf h k₁' k₂ hk₁'L h₂ (by omega) hc₁' hc₂
      (by rw [hpre₁', hpre]) hcons ⟨j, hj, h1, h2, h3, hav⟩)
  -- otherwise the Delay corollary applies
  have hact := (valid_conf hrun k₁' hk₁'L).1
  exact delay_causal h (by omega) h₂ (p := p) (b := ss[k₁'].act.eff)
    (by rw [← hpre₁']; exact hnf _ hact) ⟨hs₁', hpre₁', rfl⟩ hs₂ hpre.symm
    (fun j hj h1 h2 h3 => ⟨hmoves j hj h1 h2 h3, havoid j hj h1 h2 h3⟩)

/-- **Conjecture D ⇒ STRIPS-1-1 ∈ NP**: every solvable task has a plan of polynomial length. -/
theorem plan_bound_of_conjD (hD : ConjD) {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (9 * n + 2 * (3 * n) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n + 1) + 1) * (Q (3 * n) + 1) :=
  plan_bound_of_causalSep (r := true) (fun m T' π' hnf hπ' => by
    obtain ⟨P₀, ss, h⟩ := exists_phiMin hπ'
    exact ⟨P₀, ss, h.1, causalSep_of_conjD hD hnf h⟩) hπ

end STRIPS.OneOne
