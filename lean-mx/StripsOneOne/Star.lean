import StripsOneOne.ConjD

/-!
# Conjecture ConjD* (HANDOFF.md §29)

Causal-past Sep⁺ asks, for consecutive changes `k₁ < k₂` out of a literal `p`, for a novelty event
in `past(k₂) \ past(k₁)`.  Its known counterexamples all have the paying novelty in the chain that
freed the target of `k₁`, i.e. in `past(k₁)` but not below the previous event on `p`'s variable.
*ConjD\** (`CausalSepStar`) only excludes the causal past of the events on `p`'s variable *before*
`k₁`.  Each novelty event then pays for at most two changes out of the same literal, so ConjD*
still bounds the choice changes polynomially (`choiceChanges_le_of_causalSepStar`), and it gives
polynomial plans (`plan_bound_of_causalSepStar`).  On the data it holds for *every* shortest
solution, with no Φ-minimality.
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-- The step touches the variable `v` (precondition or effect). -/
def Step.Touches (st : Step n) (v : Fin n) : Prop := st.act.pre.var = v ∨ st.act.eff.var = v

/-- **Conjecture ConjD\***: between two changes out of a literal, a novelty event lies in the causal
past of the second change but below no event on the literal's variable before the first. -/
def CausalSepStar (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ k₁ k₂ (h₁ : k₁ < ss.length) (h₂ : k₂ < ss.length), k₁ < k₂ →
    isChange ss k₁ = true → isChange ss k₂ = true → ss[k₁].act.pre = ss[k₂].act.pre →
    ∃ f, IsNov r P₀ ss f ∧ CLe ss f k₂ ∧
      ∀ j (hj : j < ss.length), j < k₁ → ss[j].Touches ss[k₁].act.pre.var → ¬ CLe ss f j

/-- **ConjD\* bounds the choice changes**: each novelty event pays for at most two changes out of
the same literal. -/
theorem choiceChanges_le_of_causalSepStar {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hsep : CausalSepStar r P₀ ss) :
    choiceChanges ss ≤ 2 * n * (2 * ((2 * n + 1) * (2 * n) + n) + 1) := by
  classical
  set S := (Finset.range ss.length).filter (fun k => isChange ss k = true) with hS
  have hSL : ∀ k ∈ S, k < ss.length ∧ isChange ss k = true := by
    intro k hk; simpa [hS] using hk
  let Pv : ℕ → ℕ → Prop := fun k j => j < k ∧ ∃ (hj : j < ss.length) (hk : k < ss.length),
    isChange ss j = true ∧ ss[j].act.pre = ss[k].act.pre
  let pv : ℕ → ℕ := fun k => Nat.findGreatest (Pv k) k
  have hw : ∀ k ∈ S, (∃ j, Pv k j) → ∃ f, IsNov r P₀ ss f ∧ CLe ss f k ∧
      ∀ j (hj : j < ss.length), j < pv k →
        (∃ hk : k < ss.length, ss[j].Touches ss[k].act.pre.var) → ¬ CLe ss f j := by
    intro k hk ⟨j, hj⟩
    have hspec : Pv k (pv k) := Nat.findGreatest_spec (P := Pv k) (m := j) (n := k)
      (by have := hj.1; omega) hj
    obtain ⟨hlt, hjL, hkL, hc, hpre⟩ := hspec
    obtain ⟨f, hf, h1, h2⟩ := hsep (pv k) k hjL hkL hlt hc (hSL k hk).2 hpre
    exact ⟨f, hf, h1, fun j hj hjk ⟨_, ht⟩ => h2 j hj hjk (by rw [hpre]; exact ht)⟩
  choose! w hw using hw
  unfold choiceChanges
  rw [← hS]
  let S₁ := S.filter (fun k => ∃ j, Pv k j)
  let S₀ := S.filter (fun k => ¬ ∃ j, Pv k j)
  have hsplit : S.card = S₁.card + S₀.card := (Finset.card_filter_add_card_filter_not _).symm
  have hS₀ : S₀.card ≤ 2 * n := by
    have : S₀.card ≤ (Finset.univ : Finset (Lit n)).card := by
      by_cases hne : S₀.Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne
        have hk₀L : k₀ < ss.length := (hSL k₀ (Finset.mem_filter.1 hk₀).1).1
        apply Finset.card_le_card_of_injOn
          (fun k => if hk : k < ss.length then ss[k].act.pre else ss[k₀].act.pre)
        · intro _ _; exact Finset.mem_univ _
        · intro k hk k' hk' heq
          replace hk := Finset.mem_coe.1 hk
          replace hk' := Finset.mem_coe.1 hk'
          obtain ⟨hkS, hknot⟩ := Finset.mem_filter.1 hk
          obtain ⟨hkS', hknot'⟩ := Finset.mem_filter.1 hk'
          obtain ⟨hkL, hc⟩ := hSL k hkS
          obtain ⟨hkL', hc'⟩ := hSL k' hkS'
          simp only [hkL, hkL', dite_true] at heq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact hknot' ⟨k, hlt, hkL, hkL', hc, heq⟩
          · exact hknot ⟨k', hlt, hkL', hkL, hc', heq.symm⟩
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using this
  have hS₁ : S₁.card ≤ 2 * (2 * n * ((2 * n + 1) * (2 * n) + n)) := by
    by_cases hne : S₁.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀L : k₀ < ss.length := (hSL k₀ (Finset.mem_filter.1 hk₀).1).1
      let F : ℕ → Lit n × ℕ :=
        fun k => if hk : k < ss.length then (ss[k].act.pre, w k) else (ss[k₀].act.pre, 0)
      -- the image lies in literals × novelty events
      have himg : S₁.image F ⊆ (Finset.univ : Finset (Lit n)) ×ˢ novSet r P₀ ss := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hkS, hex⟩ := Finset.mem_filter.1 hk
        obtain ⟨hkL, _⟩ := hSL k hkS
        obtain ⟨hnov, -, -⟩ := hw k hkS hex
        simp only [F, hkL, dite_true, Finset.mem_product, Finset.mem_univ, true_and, novSet,
          Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hnov⟩
        rcases hnov with ⟨hf, -⟩ | ⟨hf, -⟩ <;> exact hf
      -- no three changes out of one literal share a witness
      have key : ∀ a c (ha : a < ss.length) (hc : c < ss.length), a ∈ S₁ → c ∈ S₁ →
          (∃ b ∈ S₁, a < b ∧ b < c ∧ ∃ hb : b < ss.length, ss[b].act.pre = ss[c].act.pre) →
          ss[a].act.pre = ss[c].act.pre → w a ≠ w c := by
        intro a c ha hc haS hcS ⟨b, hbS, hab, hbc, hbL, hbpre⟩ hpac heq
        obtain ⟨haS', hexa⟩ := Finset.mem_filter.1 haS
        obtain ⟨hcS', hexc⟩ := Finset.mem_filter.1 hcS
        obtain ⟨hbS', _⟩ := Finset.mem_filter.1 hbS
        have hPb : Pv c b := ⟨hbc, hbL, hc, (hSL b hbS').2, hbpre⟩
        have hle : b ≤ pv c := Nat.le_findGreatest (by omega) hPb
        obtain ⟨-, hwa, -⟩ := hw a haS' hexa
        obtain ⟨-, -, hwc⟩ := hw c hcS' hexc
        exact hwc a ha (by omega) ⟨hc, Or.inl (by rw [hpac])⟩ (heq ▸ hwa)
      have hfib : ∀ x ∈ S₁.image F, (S₁.filter (fun k => F k = x)).card ≤ 2 := by
        intro x _
        by_contra hgt
        push Not at hgt
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hgt
        -- order the three elements
        have hmem : ∀ k ∈ S₁.filter (fun k => F k = x), k ∈ S₁ ∧ F k = x :=
          fun k hk => Finset.mem_filter.1 hk
        obtain ⟨haS, hFa⟩ := hmem a ha
        obtain ⟨hbS, hFb⟩ := hmem b hb
        obtain ⟨hcS, hFc⟩ := hmem c hc
        have hL : ∀ k ∈ S₁, k < ss.length := fun k hk => (hSL k (Finset.mem_filter.1 hk).1).1
        have hFk : ∀ k (hk : k < ss.length), F k = (ss[k].act.pre, w k) := fun k hk => dite_eq_left hk
        have hsame : ∀ k k' (hk : k < ss.length) (hk' : k' < ss.length), F k = x → F k' = x →
            ss[k].act.pre = ss[k'].act.pre ∧ w k = w k' := by
          intro k k' hk hk' h1 h2
          have := h1.trans h2.symm
          rw [hFk k hk, hFk k' hk', Prod.mk.injEq] at this
          exact this
        -- sort a, b, c and apply `key` to the outer two
        have ac : ∀ p q s (hp : p ∈ S₁) (hq : q ∈ S₁) (hs : s ∈ S₁), F p = x → F q = x → F s = x →
            p < q → q < s → False := by
          intro p q s hp hq hs hFp hFq hFs hpq hqs
          obtain ⟨h1, h2⟩ := hsame p s (hL p hp) (hL s hs) hFp hFs
          obtain ⟨h3, -⟩ := hsame q s (hL q hq) (hL s hs) hFq hFs
          exact key p s (hL p hp) (hL s hs) hp hs ⟨q, hq, hpq, hqs, hL q hq, h3⟩ h1 h2
        rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hbc with h2 | h2 <;>
          rcases Nat.lt_or_gt_of_ne hac with h3 | h3
        all_goals first
          | exact ac a b c haS hbS hcS hFa hFb hFc h1 h2
          | exact ac c b a hcS hbS haS hFc hFb hFa h2 h1
          | exact ac b a c hbS haS hcS hFb hFa hFc h1 h3
          | exact ac b c a hbS hcS haS hFb hFc hFa h2 h3
          | exact ac a c b haS hcS hbS hFa hFc hFb h3 h2
          | exact ac c a b hcS haS hbS hFc hFa hFb h3 h1
      have h1 := Finset.card_le_mul_card_image S₁ 2 hfib
      have h2 := Finset.card_le_card himg
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool] at h2
      have h3 := card_nov_le (r := r) h
      calc S₁.card ≤ 2 * (S₁.image F).card := h1
        _ ≤ 2 * (n * 2 * (novSet r P₀ ss).card) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 * (2 * n * ((2 * n + 1) * (2 * n) + n)) := by
            rw [Nat.mul_comm n 2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  rw [hsplit]
  calc S₁.card + S₀.card ≤ 2 * (2 * n * ((2 * n + 1) * (2 * n) + n)) + 2 * n := by omega
    _ = 2 * n * (2 * ((2 * n + 1) * (2 * n) + n) + 1) := by ring

/-- **STRIPS-1-1 ∈ NP follows from ConjD\*** for some shortest solution of each solvable
self-flip-free task. -/
theorem plan_bound_of_causalSepStar
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ CausalSepStar r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (9 * n + 2 * (3 * n) * (2 * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) + 1) + 1) *
        (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hsep⟩ := hS _ _ π₁ T.sf_noflip h₁
  have hK := theoremK h T.sf_noflip
  have hC := choiceChanges_le_of_causalSepStar h hsep
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  refine le_trans hlen' (le_trans hK (Nat.mul_le_mul_right _ ?_))
  omega

end STRIPS.OneOne
