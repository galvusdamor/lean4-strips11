import StripsOneOne.SelfFlip

/-!
# Token identities and the separation conjecture

We give the tokens of a token-game run identities.  An initial token is named by its literal; the
token created by a split at step `k` is named `k`.  A move carries the token from the precondition
to the effect, overwriting a token that may sit there.

A *first departure* is a move by which a token leaves a literal for the first time.  There are at
most `(2n + 1)·2n` first departures (`card_fd_le`), because a shortest solution has at most `n`
initial tokens and splits together.

Which copy of a split is "new" is a convention.  All definitions take a parameter `r : Bool`:
with `r = false` the token on the precondition keeps its name; with `r = true` (*refreshing*
splits) it is renamed as well.  Refreshing only adds novelty, so the hypotheses with `r = true`
are weaker, and all theorems below hold for both conventions.

**Conjecture Sep** (`ChangeSep`): between two literal-level choice changes out of the same
literal, some token makes a first departure.  It follows from conjectures S′ and W
(HANDOFF.md §28).  Sep bounds the number of choice changes by `2n·(2n + 1)·2n`
(`choiceChanges_le_of_sep`).  With Theorem K and the removal of self-flips, Sep for the shortest
solutions of self-flip-free tasks gives polynomial plans for every STRIPS-1-1 task
(`plan_bound_of_sep`; `plan_bound_of_sep_exists` needs Sep only for *some* shortest solution).
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-- Token names: an initial token is named by its literal, a split token by its step. -/
abbrev Tok (n : ℕ) := Lit n ⊕ ℕ

/-- The token on literal `l` after `k` steps, if any.  The split at step `k` creates the token
`2k` on the effect.  Under the *refreshing* convention (`r = true`) the token that stays on the
precondition is renamed `2k + 1`; otherwise it keeps its name. -/
def tokAt (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : ℕ → Lit n → Option (Tok n)
  | 0, l => if l ∈ P₀ then some (.inl l) else none
  | k + 1, l =>
    if hk : k < ss.length then
      if l = ss[k].act.eff then
        (if ss[k].split then some (.inr (2 * k)) else tokAt r P₀ ss k ss[k].act.pre)
      else if ss[k].split = false ∧ l = ss[k].act.pre then none
      else if r = true ∧ ss[k].split = true ∧ l = ss[k].act.pre then some (.inr (2 * k + 1))
      else tokAt r P₀ ss k l
    else tokAt r P₀ ss k l

/-- Step `k` is a first departure: a move whose token has never left its precondition before. -/
def IsFD (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) (k : ℕ) : Prop :=
  ∃ hk : k < ss.length, ss[k].split = false ∧
    ∀ j (hj : j < ss.length), j < k → ss[j].split = false → ss[j].act.pre = ss[k].act.pre →
      tokAt r P₀ ss j ss[j].act.pre ≠ tokAt r P₀ ss k ss[k].act.pre

/-- The token names that occur in a run. -/
def tokRange (P₀ : Finset (Lit n)) (ss : List (Step n)) : Finset (Option (Tok n)) :=
  insert none (P₀.image (fun l => some (.inl l)) ∪
    (((Finset.range ss.length).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)).image
      (fun j => some (.inr (2 * j))) ∪
    ((Finset.range ss.length).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)).image
      (fun j => some (.inr (2 * j + 1)))))

lemma tokAt_mem (P₀ : Finset (Lit n)) (ss : List (Step n)) :
    ∀ k l, tokAt r P₀ ss k l ∈ tokRange P₀ ss := by
  intro k
  induction k with
  | zero =>
    intro l; simp only [tokAt]; split
    · simp [tokRange, *]
    · simp [tokRange]
  | succ k ih =>
    intro l; simp only [tokAt]
    split
    · rename_i hk
      split
      · split
        · rename_i hs
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hk, hs⟩, rfl⟩)))
        · exact ih _
      · split
        · simp [tokRange]
        · split
          · rename_i hc
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hk, hc.2.1⟩, rfl⟩)))
          · exact ih _
    · exact ih _

lemma card_tokRange_le {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) : (tokRange P₀ ss).card ≤ 2 * n + 1 := by
  classical
  have hrun := h.1.2
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have h1 := card_conf hrun ss.length le_rfl
  have h2 := card_le_of_consistent (hcons ss.length le_rfl)
  unfold tokRange
  set Sp := (Finset.range ss.length).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_union_le (P₀.image (fun l => some (Sum.inl l) : Lit n → Option (Tok n)))
    (Sp.image (fun j => some (Sum.inr (2 * j))) ∪ Sp.image (fun j => some (Sum.inr (2 * j + 1))) :
      Finset (Option (Tok n)))
  have h5 := Finset.card_union_le (Sp.image (fun j => some (Sum.inr (2 * j))) : Finset (Option (Tok n)))
    (Sp.image (fun j => some (Sum.inr (2 * j + 1))))
  have h3 := Finset.card_image_le (s := P₀) (f := (fun l => some (Sum.inl l) : Lit n → Option (Tok n)))
  have h4 := Finset.card_image_le (s := Sp) (f := (fun j => some (Sum.inr (2 * j)) : ℕ → Option (Tok n)))
  have h6 := Finset.card_image_le (s := Sp) (f := (fun j => some (Sum.inr (2 * j + 1)) : ℕ → Option (Tok n)))
  omega

open Classical in
/-- The first departures of a run. -/
noncomputable def fdSet (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Finset ℕ :=
  (Finset.range ss.length).filter (IsFD r P₀ ss)

/-- **At most `(2n + 1)·2n` first departures.** -/
theorem card_fd_le {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    (fdSet r P₀ ss).card ≤ (2 * n + 1) * (2 * n) := by
  classical
  by_cases hne : (fdSet r P₀ ss).Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have hk₀L : k₀ < ss.length := by
      simp only [fdSet, Finset.mem_filter, Finset.mem_range] at hk₀; exact hk₀.1
    let l₀ : Lit n := ss[k₀].act.pre
    have : (fdSet r P₀ ss).card ≤ (tokRange P₀ ss ×ˢ (Finset.univ : Finset (Lit n))).card := by
      apply Finset.card_le_card_of_injOn
        (fun k => if hk : k < ss.length then (tokAt r P₀ ss k ss[k].act.pre, ss[k].act.pre)
          else (none, l₀))
      · intro k _
        rw [Finset.mem_coe, Finset.mem_product]
        simp only [Finset.mem_univ, and_true]
        split
        · exact tokAt_mem _ _ _ _
        · simp [tokRange]
      · intro k hk k' hk' heq
        replace hk := Finset.mem_coe.1 hk
        replace hk' := Finset.mem_coe.1 hk'
        simp only [fdSet, Finset.mem_filter] at hk hk'
        obtain ⟨-, hkL, hks, hkfd⟩ := hk
        obtain ⟨-, hkL', hks', hkfd'⟩ := hk'
        simp only [hkL, hkL', dite_true, Prod.mk.injEq] at heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hkfd' k hkL hlt hks heq.2 heq.1
        · exact hkfd k' hkL' hlt hks' heq.2.symm heq.1.symm
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at this
    have h2 := card_tokRange_le h
    calc (fdSet r P₀ ss).card ≤ (tokRange P₀ ss).card * (n * 2) := this
      _ ≤ (2 * n + 1) * (2 * n) := by rw [Nat.mul_comm n 2]; exact Nat.mul_le_mul_right _ h2
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- Every move out of a literal is preceded (weakly) by a first departure from it. -/
lemma exists_fd_le {P₀ : Finset (Lit n)} {ss : List (Step n)} {j₀ : ℕ} (hj₀ : j₀ < ss.length)
    (hs : ss[j₀].split = false) : ∃ f, f ≤ j₀ ∧ IsFD r P₀ ss f := by
  classical
  let P : ℕ → Prop := fun j => ∃ hj : j < ss.length, ss[j].split = false ∧
    ss[j].act.pre = ss[j₀].act.pre ∧ tokAt r P₀ ss j ss[j].act.pre = tokAt r P₀ ss j₀ ss[j₀].act.pre
  have hP : ∃ j, P j := ⟨j₀, hj₀, hs, rfl, rfl⟩
  obtain ⟨hfL, hfs, hfpre, hftok⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, Nat.find_min' hP ⟨hj₀, hs, rfl, rfl⟩, hfL, hfs, ?_⟩
  intro j hj hjf hjs hjpre htok
  exact Nat.find_min hP hjf ⟨hj, hjs, hjpre.trans hfpre, htok.trans hftok⟩

/-- **Conjecture Sep.**  Between two literal-level choice changes out of the same literal, some
token makes a first departure. -/
def ChangeSep (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ k₁ k₂ (h₁ : k₁ < ss.length) (h₂ : k₂ < ss.length), k₁ < k₂ →
    isChange ss k₁ = true → isChange ss k₂ = true → ss[k₁].act.pre = ss[k₂].act.pre →
    ∃ f, k₁ < f ∧ f < k₂ ∧ IsFD r P₀ ss f

/-- **Sep bounds the choice changes**: at most `2n·(2n + 1)·2n` of them. -/
theorem choiceChanges_le_of_sep {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hsep : ChangeSep r P₀ ss) :
    choiceChanges ss ≤ 2 * n * ((2 * n + 1) * (2 * n)) := by
  classical
  -- the last first departure before step `k`
  let g : ℕ → ℕ := fun k => Nat.findGreatest (fun f => f < k ∧ IsFD r P₀ ss f) k
  have hg : ∀ k (hk : k < ss.length), isChange ss k = true → g k < k ∧ IsFD r P₀ ss (g k) ∧
      ∀ f, f < k → IsFD r P₀ ss f → f ≤ g k := by
    intro k hk hc
    obtain ⟨hkL, hs, e, he, -⟩ := isChange_iff.1 hc
    obtain ⟨j₀, hj₀, hj₀k, hsj₀, -, -⟩ := exitAt_witness k _ e he
    obtain ⟨f₀, hf₀, hfd₀⟩ := exists_fd_le (P₀ := P₀) hj₀ hsj₀
    have hspec := Nat.findGreatest_spec (P := fun f => f < k ∧ IsFD r P₀ ss f) (m := f₀) (n := k) (by omega)
      ⟨by omega, hfd₀⟩
    exact ⟨hspec.1, hspec.2, fun f hf hfd => Nat.le_findGreatest (by omega) ⟨hf, hfd⟩⟩
  unfold choiceChanges
  by_cases hne : ((Finset.range ss.length).filter (fun k => isChange ss k = true)).Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have hk₀L : k₀ < ss.length := by
      simp only [Finset.mem_filter, Finset.mem_range] at hk₀; exact hk₀.1
    let l₀ : Lit n := ss[k₀].act.pre
    have : ((Finset.range ss.length).filter (fun k => isChange ss k = true)).card ≤
        ((Finset.univ : Finset (Lit n)) ×ˢ fdSet r P₀ ss).card := by
      apply Finset.card_le_card_of_injOn
        (fun k => if hk : k < ss.length then (ss[k].act.pre, g k) else (l₀, 0))
      · intro k hk
        replace hk := Finset.mem_coe.1 hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hkL, hc⟩ := hk
        rw [Finset.mem_coe]
        simp only [hkL, dite_true, Finset.mem_product, Finset.mem_univ, true_and, fdSet,
          Finset.mem_filter, Finset.mem_range]
        obtain ⟨h1, h2, -⟩ := hg k hkL hc
        exact ⟨by omega, h2⟩
      · intro k hk k' hk' heq
        replace hk := Finset.mem_coe.1 hk
        replace hk' := Finset.mem_coe.1 hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
        obtain ⟨hkL, hc⟩ := hk
        obtain ⟨hkL', hc'⟩ := hk'
        simp only [hkL, hkL', dite_true, Prod.mk.injEq] at heq
        obtain ⟨hpre, hgeq⟩ := heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨f, hf1, hf2, hfd⟩ := hsep k k' hkL hkL' hlt hc hc' hpre
          have := (hg k' hkL' hc').2.2 f hf2 hfd
          have := (hg k hkL hc).1
          omega
        · obtain ⟨f, hf1, hf2, hfd⟩ := hsep k' k hkL' hkL hlt hc' hc hpre.symm
          have := (hg k hkL hc).2.2 f hf2 hfd
          have := (hg k' hkL' hc').1
          omega
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at this
    calc _ ≤ n * 2 * (fdSet r P₀ ss).card := this
      _ ≤ 2 * n * ((2 * n + 1) * (2 * n)) := by
          rw [Nat.mul_comm n 2]; exact Nat.mul_le_mul_left _ (card_fd_le (r := r) h)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **STRIPS-1-1 ∈ NP follows from conjecture Sep.**  If the shortest solutions of self-flip-free
tasks satisfy Sep, every solvable task on `n` variables has a plan of length
`≤ (9n + 4·(3n)²·(3n + 1) + 1)·(Q (3n) + 1)`. -/
theorem plan_bound_of_sep
    (hS : ∀ m (T : Task m) P₀ ss, (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) →
      IsShortest T P₀ ss → ChangeSep r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧
      π'.length ≤ (9 * n + 4 * (3 * n) * (3 * n) * (2 * (3 * n) + 1) + 1) * (Q (3 * n) + 1) := by
  refine plan_bound_of_choice_bound (fun m => 4 * m * m * (2 * m + 1)) ?_ hπ
  intro m T P₀ ss hflip h
  have := choiceChanges_le_of_sep h (hS m T P₀ ss hflip h)
  calc choiceChanges ss ≤ 2 * m * ((2 * m + 1) * (2 * m)) := this
    _ = 4 * m * m * (2 * m + 1) := by ring

/-- **STRIPS-1-1 ∈ NP follows from conjecture Sep, existential form.**  It suffices that every
solvable self-flip-free task has *some* shortest solution satisfying Sep. -/
theorem plan_bound_of_sep_exists
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ ChangeSep r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧
      π'.length ≤ (9 * n + 4 * (3 * n) * (3 * n) * (2 * (3 * n) + 1) + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hsep⟩ := hS _ _ π₁ T.sf_noflip h₁
  have hK := theoremK h T.sf_noflip
  have hC := choiceChanges_le_of_sep h hsep
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  refine le_trans hlen' (le_trans hK (Nat.mul_le_mul_right _ ?_))
  have : 2 * (3 * n) * ((2 * (3 * n) + 1) * (2 * (3 * n))) = 4 * (3 * n) * (3 * n) * (2 * (3 * n) + 1) := by ring
  omega

/-- **Conjecture Sep_c.**  Among any `c + 1` literal-level choice changes out of the same literal,
some token makes a first departure (strictly between the first and the last of them).
`ChangeSep` is the case `c = 1`. -/
def ChangeSepC (r : Bool) (c : ℕ) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ K : Finset ℕ, ∀ hK : K.Nonempty, c < K.card →
    (∀ k ∈ K, isChange ss k = true) →
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ (h₁ : k₁ < ss.length) (h₂ : k₂ < ss.length),
      ss[k₁].act.pre = ss[k₂].act.pre) →
    ∃ f, K.min' hK < f ∧ f < K.max' hK ∧ IsFD r P₀ ss f

/-- **Sep_c bounds the choice changes**: at most `c·2n·(2n + 1)·2n` of them. -/
theorem choiceChanges_le_of_sepC {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (c : ℕ)
    (h : IsShortest T P₀ ss) (hsep : ChangeSepC r c P₀ ss) :
    choiceChanges ss ≤ c * (2 * n * ((2 * n + 1) * (2 * n))) := by
  classical
  let g : ℕ → ℕ := fun k => Nat.findGreatest (fun f => f < k ∧ IsFD r P₀ ss f) k
  have hg : ∀ k (hk : k < ss.length), isChange ss k = true → g k < k ∧ IsFD r P₀ ss (g k) ∧
      ∀ f, f < k → IsFD r P₀ ss f → f ≤ g k := by
    intro k hk hc
    obtain ⟨hkL, hs, e, he, -⟩ := isChange_iff.1 hc
    obtain ⟨j₀, hj₀, hj₀k, hsj₀, -, -⟩ := exitAt_witness k _ e he
    obtain ⟨f₀, hf₀, hfd₀⟩ := exists_fd_le (P₀ := P₀) hj₀ hsj₀
    have hspec := Nat.findGreatest_spec (P := fun f => f < k ∧ IsFD r P₀ ss f) (m := f₀) (n := k)
      (by omega) ⟨by omega, hfd₀⟩
    exact ⟨hspec.1, hspec.2, fun f hf hfd => Nat.le_findGreatest (by omega) ⟨hf, hfd⟩⟩
  set S := (Finset.range ss.length).filter (fun k => isChange ss k = true) with hS
  have hSL : ∀ k ∈ S, k < ss.length ∧ isChange ss k = true := by
    intro k hk; simpa [hS] using hk
  unfold choiceChanges
  rw [← hS]
  by_cases hne : S.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have hk₀L := (hSL k₀ hk₀).1
    let l₀ : Lit n := ss[k₀].act.pre
    let F : ℕ → Lit n × ℕ := fun k => if hk : k < ss.length then (ss[k].act.pre, g k) else (l₀, 0)
    -- every fibre of `F` has at most `c` elements
    have hfib : ∀ x ∈ S.image F, (S.filter (fun k => F k = x)).card ≤ c := by
      intro x _
      by_contra hlt
      push_neg at hlt
      set K := S.filter (fun k => F k = x) with hK
      have hKne : K.Nonempty := Finset.card_pos.1 (by omega)
      have hKS : ∀ k ∈ K, k ∈ S ∧ F k = x := fun k hk => by simpa [hK] using hk
      obtain ⟨f, hf1, hf2, hfd⟩ := hsep K hKne hlt (fun k hk => (hSL k (hKS k hk).1).2)
        (by
          intro k₁ hk₁ k₂ hk₂ h₁ h₂
          have e₁ := (hKS k₁ hk₁).2; have e₂ := (hKS k₂ hk₂).2
          simp only [F, h₁, h₂, dite_true] at e₁ e₂
          rw [← e₂] at e₁
          exact (Prod.mk.inj e₁).1)
      have hmin := Finset.min'_mem K hKne
      have hmax := Finset.max'_mem K hKne
      obtain ⟨hminS, hminF⟩ := hKS _ hmin
      obtain ⟨hmaxS, hmaxF⟩ := hKS _ hmax
      obtain ⟨hminL, hminC⟩ := hSL _ hminS
      obtain ⟨hmaxL, hmaxC⟩ := hSL _ hmaxS
      have hgeq : g (K.min' hKne) = g (K.max' hKne) := by
        rw [← hmaxF] at hminF
        simp only [F, hminL, hmaxL, dite_true] at hminF
        exact (Prod.mk.inj hminF).2
      have := (hg _ hmaxL hmaxC).2.2 f hf2 hfd
      have := (hg _ hminL hminC).1
      omega
    have hcard := Finset.card_le_mul_card_image (f := F) S c hfib
    have himg : S.image F ⊆ (Finset.univ : Finset (Lit n)) ×ˢ fdSet r P₀ ss := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hkL, hc⟩ := hSL k hk
      simp only [F, hkL, dite_true, Finset.mem_product, Finset.mem_univ, true_and, fdSet,
        Finset.mem_filter, Finset.mem_range]
      obtain ⟨h1, h2, -⟩ := hg k hkL hc
      exact ⟨by omega, h2⟩
    have h2 := Finset.card_le_card himg
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at h2
    have h3 := card_fd_le (r := r) h
    calc S.card ≤ c * (S.image F).card := hcard
      _ ≤ c * (n * 2 * (fdSet r P₀ ss).card) := Nat.mul_le_mul_left _ h2
      _ ≤ c * (2 * n * ((2 * n + 1) * (2 * n))) := by
          rw [Nat.mul_comm n 2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **STRIPS-1-1 ∈ NP follows from Sep_c for a constant (or polynomial) `c`.**  If every
solvable self-flip-free task on `m` variables has a shortest solution satisfying `Sep_{c m}`,
every solvable task has a plan of polynomial length. -/
theorem plan_bound_of_sepC (c : ℕ → ℕ)
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ ChangeSepC r (c m) P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (9 * n + c (3 * n) * (2 * (3 * n) * ((2 * (3 * n) + 1) * (2 * (3 * n)))) + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hsep⟩ := hS _ _ π₁ T.sf_noflip h₁
  have hK := theoremK h T.sf_noflip
  have hC := choiceChanges_le_of_sepC (c (3 * n)) h hsep
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  refine le_trans hlen' (le_trans hK (Nat.mul_le_mul_right _ ?_))
  omega

/-! ### Sep⁺: splits count as novelty, and the window includes its right end

Sep and Sep_c are false as stated (HANDOFF.md §28): the second change can be made by a token that
a split has just created, and that move is itself the token's first departure.  Sep⁺ counts
splits as novelty and admits the second change itself as the witness. -/

/-- A novelty event: a first departure or a split. -/
def IsNov (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) (f : ℕ) : Prop :=
  IsFD r P₀ ss f ∨ ∃ hf : f < ss.length, ss[f].split = true

open Classical in
/-- The novelty events of a run. -/
noncomputable def novSet (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Finset ℕ :=
  (Finset.range ss.length).filter (IsNov r P₀ ss)

theorem card_nov_le {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    (novSet r P₀ ss).card ≤ (2 * n + 1) * (2 * n) + n := by
  classical
  have hrun := h.1.2
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have h1 := card_conf hrun ss.length le_rfl
  have h2 := card_le_of_consistent (hcons ss.length le_rfl)
  have hsub : novSet r P₀ ss ⊆ fdSet r P₀ ss ∪
      (Finset.range ss.length).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true) := by
    intro f hf
    simp only [novSet, fdSet, IsNov, Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hf ⊢
    rcases hf.2 with h' | h'
    · exact Or.inl ⟨hf.1, h'⟩
    · exact Or.inr ⟨hf.1, h'⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := card_fd_le (r := r) h
  omega

/-- **Conjecture Sep⁺_c.**  Among any `c + 1` literal-level choice changes out of the same literal,
a novelty event (first departure or split) occurs after the first of them, up to and including
the last. -/
def ChangeSepPlus (r : Bool) (c : ℕ) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ K : Finset ℕ, ∀ hK : K.Nonempty, c < K.card →
    (∀ k ∈ K, isChange ss k = true) →
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ (h₁ : k₁ < ss.length) (h₂ : k₂ < ss.length),
      ss[k₁].act.pre = ss[k₂].act.pre) →
    ∃ f, K.min' hK < f ∧ f ≤ K.max' hK ∧ IsNov r P₀ ss f

/-- **Sep⁺_c bounds the choice changes**: at most `c·2n·((2n + 1)·2n + n)` of them. -/
theorem choiceChanges_le_of_sepPlus {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (c : ℕ)
    (h : IsShortest T P₀ ss) (hsep : ChangeSepPlus r c P₀ ss) :
    choiceChanges ss ≤ c * (2 * n * ((2 * n + 1) * (2 * n) + n)) := by
  classical
  -- the last novelty event up to step `k`
  let g : ℕ → ℕ := fun k => Nat.findGreatest (fun f => IsNov r P₀ ss f) k
  have hg : ∀ k (hk : k < ss.length), isChange ss k = true → g k ≤ k ∧ IsNov r P₀ ss (g k) ∧
      ∀ f, f ≤ k → IsNov r P₀ ss f → f ≤ g k := by
    intro k hk hc
    obtain ⟨hkL, hs, e, he, -⟩ := isChange_iff.1 hc
    obtain ⟨j₀, hj₀, hj₀k, hsj₀, -, -⟩ := exitAt_witness k _ e he
    obtain ⟨f₀, hf₀, hfd₀⟩ := exists_fd_le (P₀ := P₀) hj₀ hsj₀
    have hspec := Nat.findGreatest_spec (P := fun f => IsNov r P₀ ss f) (m := f₀) (n := k)
      (by omega) (Or.inl hfd₀)
    exact ⟨Nat.findGreatest_le k, hspec, fun f hf hfd => Nat.le_findGreatest hf hfd⟩
  set S := (Finset.range ss.length).filter (fun k => isChange ss k = true) with hS
  have hSL : ∀ k ∈ S, k < ss.length ∧ isChange ss k = true := by
    intro k hk; simpa [hS] using hk
  unfold choiceChanges
  rw [← hS]
  by_cases hne : S.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have hk₀L := (hSL k₀ hk₀).1
    let l₀ : Lit n := ss[k₀].act.pre
    let F : ℕ → Lit n × ℕ := fun k => if hk : k < ss.length then (ss[k].act.pre, g k) else (l₀, 0)
    have hfib : ∀ x ∈ S.image F, (S.filter (fun k => F k = x)).card ≤ c := by
      intro x _
      by_contra hlt
      push_neg at hlt
      set K := S.filter (fun k => F k = x) with hK
      have hKne : K.Nonempty := Finset.card_pos.1 (by omega)
      have hKS : ∀ k ∈ K, k ∈ S ∧ F k = x := fun k hk => by simpa [hK] using hk
      obtain ⟨f, hf1, hf2, hfd⟩ := hsep K hKne hlt (fun k hk => (hSL k (hKS k hk).1).2)
        (by
          intro k₁ hk₁ k₂ hk₂ h₁ h₂
          have e₁ := (hKS k₁ hk₁).2; have e₂ := (hKS k₂ hk₂).2
          simp only [F, h₁, h₂, dite_true] at e₁ e₂
          rw [← e₂] at e₁
          exact (Prod.mk.inj e₁).1)
      have hmin := Finset.min'_mem K hKne
      have hmax := Finset.max'_mem K hKne
      obtain ⟨hminS, hminF⟩ := hKS _ hmin
      obtain ⟨hmaxS, hmaxF⟩ := hKS _ hmax
      obtain ⟨hminL, hminC⟩ := hSL _ hminS
      obtain ⟨hmaxL, hmaxC⟩ := hSL _ hmaxS
      have hgeq : g (K.min' hKne) = g (K.max' hKne) := by
        rw [← hmaxF] at hminF
        simp only [F, hminL, hmaxL, dite_true] at hminF
        exact (Prod.mk.inj hminF).2
      have := (hg _ hmaxL hmaxC).2.2 f hf2 hfd
      have := (hg _ hminL hminC).1
      omega
    have hcard := Finset.card_le_mul_card_image (f := F) S c hfib
    have himg : S.image F ⊆ (Finset.univ : Finset (Lit n)) ×ˢ novSet r P₀ ss := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hkL, hc⟩ := hSL k hk
      simp only [F, hkL, dite_true, Finset.mem_product, Finset.mem_univ, true_and, novSet,
        Finset.mem_filter, Finset.mem_range]
      obtain ⟨h1, h2, -⟩ := hg k hkL hc
      exact ⟨by omega, h2⟩
    have h2 := Finset.card_le_card himg
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at h2
    have h3 := card_nov_le (r := r) h
    calc S.card ≤ c * (S.image F).card := hcard
      _ ≤ c * (n * 2 * (novSet r P₀ ss).card) := Nat.mul_le_mul_left _ h2
      _ ≤ c * (2 * n * ((2 * n + 1) * (2 * n) + n)) := by
          rw [Nat.mul_comm n 2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **STRIPS-1-1 ∈ NP follows from Sep⁺_c for polynomial `c`**, needed only for *some* shortest
solution of each solvable self-flip-free task. -/
theorem plan_bound_of_sepPlus (c : ℕ → ℕ)
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ ChangeSepPlus r (c m) P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (9 * n + c (3 * n) * (2 * (3 * n) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n)) + 1) *
        (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hsep⟩ := hS _ _ π₁ T.sf_noflip h₁
  have hK := theoremK h T.sf_noflip
  have hC := choiceChanges_le_of_sepPlus (c (3 * n)) h hsep
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  refine le_trans hlen' (le_trans hK (Nat.mul_le_mul_right _ ?_))
  omega

/-! ### Causal-past Sep⁺ (trace-invariant)

Steps on disjoint variables commute.  The causal past of a step is generated by "earlier and
sharing a variable".  Causal-past Sep⁺ asks that between consecutive changes `k₁ < k₂` out of the
same literal, some novelty event lies in the causal past of `k₂` but not in that of `k₁`. -/

/-- Step `i` directly precedes step `j` causally: earlier, and sharing a variable. -/
def Dep (ss : List (Step n)) (i j : ℕ) : Prop :=
  i < j ∧ ∃ (hi : i < ss.length) (hj : j < ss.length),
    ss[i].act.pre.var = ss[j].act.pre.var ∨ ss[i].act.pre.var = ss[j].act.eff.var ∨
    ss[i].act.eff.var = ss[j].act.pre.var ∨ ss[i].act.eff.var = ss[j].act.eff.var

/-- The causal order (reflexive). -/
def CLe (ss : List (Step n)) : ℕ → ℕ → Prop := Relation.ReflTransGen (Dep ss)

/-- **Conjecture causal-past Sep⁺.** -/
def CausalSepPlus (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ k₁ k₂ (h₁ : k₁ < ss.length) (h₂ : k₂ < ss.length), k₁ < k₂ →
    isChange ss k₁ = true → isChange ss k₂ = true → ss[k₁].act.pre = ss[k₂].act.pre →
    ∃ f, IsNov r P₀ ss f ∧ CLe ss f k₂ ∧ ¬ CLe ss f k₁

/-- **Causal-past Sep⁺ bounds the choice changes** by `2n·((2n + 1)·2n + n + 1)`. -/
theorem choiceChanges_le_of_causalSep {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hsep : CausalSepPlus r P₀ ss) :
    choiceChanges ss ≤ 2 * n * ((2 * n + 1) * (2 * n) + n + 1) := by
  classical
  set S := (Finset.range ss.length).filter (fun k => isChange ss k = true) with hS
  have hSL : ∀ k ∈ S, k < ss.length ∧ isChange ss k = true := by
    intro k hk; simpa [hS] using hk
  -- the previous change out of the same literal, if any
  let Pv : ℕ → ℕ → Prop := fun k j => j < k ∧ ∃ (hj : j < ss.length) (hk : k < ss.length),
    isChange ss j = true ∧ ss[j].act.pre = ss[k].act.pre
  let pv : ℕ → ℕ := fun k => Nat.findGreatest (Pv k) k
  -- a witness for a change with a previous change
  have hw : ∀ k ∈ S, (∃ j, Pv k j) → ∃ f, IsNov r P₀ ss f ∧ CLe ss f k ∧ ¬ CLe ss f (pv k) := by
    intro k hk ⟨j, hj⟩
    have hspec : Pv k (pv k) := Nat.findGreatest_spec (P := Pv k) (m := j) (n := k)
      (by have := hj.1; omega) hj
    obtain ⟨hlt, hjL, hkL, hc, hpre⟩ := hspec
    exact hsep (pv k) k hjL hkL hlt hc (hSL k hk).2 hpre
  choose! w hw using hw
  -- departures from the same literal are causally ordered
  have hcle : ∀ a b (ha : a < ss.length) (hb : b < ss.length), a ≤ b →
      ss[a].act.pre = ss[b].act.pre → CLe ss a b := by
    intro a b ha hb hab hpre
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · exact Relation.ReflTransGen.single ⟨hlt, ha, hb, Or.inl (by rw [hpre])⟩
    · exact Relation.ReflTransGen.refl
  unfold choiceChanges
  rw [← hS]
  -- split into first changes (one per literal) and the rest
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
  have hS₁ : S₁.card ≤ 2 * n * ((2 * n + 1) * (2 * n) + n) := by
    by_cases hne : S₁.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀L : k₀ < ss.length := (hSL k₀ (Finset.mem_filter.1 hk₀).1).1
      have : S₁.card ≤ ((Finset.univ : Finset (Lit n)) ×ˢ novSet r P₀ ss).card := by
        apply Finset.card_le_card_of_injOn
          (fun k => if hk : k < ss.length then (ss[k].act.pre, w k) else (ss[k₀].act.pre, 0))
        · intro k hk
          replace hk := Finset.mem_coe.1 hk
          obtain ⟨hkS, hex⟩ := Finset.mem_filter.1 hk
          obtain ⟨hkL, _⟩ := hSL k hkS
          obtain ⟨hnov, hle, _⟩ := hw k hkS hex
          rw [Finset.mem_coe]
          simp only [hkL, dite_true, Finset.mem_product, Finset.mem_univ, true_and, novSet,
            Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hnov⟩
          rcases hnov with ⟨hf, -⟩ | ⟨hf, -⟩ <;> exact hf
        · intro k hk k' hk' heq
          replace hk := Finset.mem_coe.1 hk
          replace hk' := Finset.mem_coe.1 hk'
          obtain ⟨hkS, hex⟩ := Finset.mem_filter.1 hk
          obtain ⟨hkS', hex'⟩ := Finset.mem_filter.1 hk'
          obtain ⟨hkL, hc⟩ := hSL k hkS
          obtain ⟨hkL', hc'⟩ := hSL k' hkS'
          simp only [hkL, hkL', dite_true, Prod.mk.injEq] at heq
          obtain ⟨hpre, hweq⟩ := heq
          -- for `k < k'`: `k ≤ pv k'`, so `w k ∈ past k ⊆ past (pv k')`, but `w k' ∉ past (pv k')`
          have key : ∀ a b (ha : a < ss.length) (hb : b < ss.length), a ∈ S₁ → b ∈ S₁ → a < b →
              ss[a].act.pre = ss[b].act.pre → w a ≠ w b := by
            intro a b ha hb haS hbS hab hpab
            obtain ⟨haS', hexa⟩ := Finset.mem_filter.1 haS
            obtain ⟨hbS', hexb⟩ := Finset.mem_filter.1 hbS
            have hPa : Pv b a := ⟨hab, ha, hb, (hSL a haS').2, hpab⟩
            have hle : a ≤ pv b := Nat.le_findGreatest (by omega) hPa
            have hspec : Pv b (pv b) := Nat.findGreatest_spec (P := Pv b) (m := a) (n := b)
              (by omega) hPa
            obtain ⟨-, hpL, hbL, -, hppre⟩ := hspec
            have hc1 : CLe ss a (pv b) := hcle a (pv b) ha hpL hle (hpab.trans hppre.symm)
            obtain ⟨-, hwa, -⟩ := hw a haS' hexa
            obtain ⟨-, -, hwb⟩ := hw b hbS' hexb
            intro heq
            exact hwb (heq ▸ hwa.trans hc1)
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact key k k' hkL hkL' (Finset.mem_filter.2 ⟨hkS, hex⟩) (Finset.mem_filter.2 ⟨hkS', hex'⟩)
              hlt hpre hweq
          · exact key k' k hkL' hkL (Finset.mem_filter.2 ⟨hkS', hex'⟩) (Finset.mem_filter.2 ⟨hkS, hex⟩)
              hlt hpre.symm hweq.symm
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool] at this
      have h3 := card_nov_le (r := r) h
      calc S₁.card ≤ n * 2 * (novSet r P₀ ss).card := this
        _ ≤ 2 * n * ((2 * n + 1) * (2 * n) + n) := by
            rw [Nat.mul_comm n 2]; exact Nat.mul_le_mul_left _ h3
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  rw [hsplit]
  calc S₁.card + S₀.card ≤ 2 * n * ((2 * n + 1) * (2 * n) + n) + 2 * n := by omega
    _ = 2 * n * ((2 * n + 1) * (2 * n) + n + 1) := by ring

/-- **STRIPS-1-1 ∈ NP follows from causal-past Sep⁺** for some shortest solution of each solvable
self-flip-free task. -/
theorem plan_bound_of_causalSep
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ CausalSepPlus r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (9 * n + 2 * (3 * n) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n + 1) + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hsep⟩ := hS _ _ π₁ T.sf_noflip h₁
  have hK := theoremK h T.sf_noflip
  have hC := choiceChanges_le_of_causalSep h hsep
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  refine le_trans hlen' (le_trans hK (Nat.mul_le_mul_right _ ?_))
  omega

end STRIPS.OneOne
