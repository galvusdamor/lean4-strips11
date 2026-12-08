import StripsOneOne.NoChange

/-!
# Tracking token names (HANDOFF.md §31, towards ConjD\*)

Token names (`tokAt`) are unique at every time (`tokAt_unique`), sit only on occupied literals
(`tokAt_mem_conf`), and a name that is present at two times is present in between
(`tokAt_alive_between`).  A name present on `[d₁, d₂]` therefore has a position function with the
walk property used by the exchange lemmas (`tokPos_walk`), and the exit-blocking lemma applies to
token names (`exit_blocked_tok`).
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-- Split names created before time `k` are smaller than `2k`. -/
lemma tokAt_inr_lt (P₀ : Finset (Lit n)) (ss : List (Step n)) :
    ∀ k l m, tokAt r P₀ ss k l = some (.inr m) → m < 2 * k := by
  intro k
  induction k with
  | zero => intro l m h; simp only [tokAt] at h; split at h <;> simp at h
  | succ k ih =>
    intro l m h
    simp only [tokAt] at h
    split at h
    · split at h
      · split at h
        · cases h; omega
        · have := ih _ _ h; omega
      · split at h
        · cases h
        · split at h
          · cases h; omega
          · have := ih _ _ h; omega
    · have := ih _ _ h; omega

/-- The four ways a name sits on a literal after a step. -/
lemma tokAt_succ_cases {P₀ : Finset (Lit n)} {ss : List (Step n)} {k : ℕ} (hk : k < ss.length)
    {l : Lit n} {τ : Tok n} (h : tokAt r P₀ ss (k + 1) l = some τ) :
    (l = ss[k].act.eff ∧ ss[k].split = true ∧ τ = .inr (2 * k)) ∨
    (l = ss[k].act.eff ∧ ss[k].split = false ∧ tokAt r P₀ ss k ss[k].act.pre = some τ) ∨
    (l ≠ ss[k].act.eff ∧ l = ss[k].act.pre ∧ ss[k].split = true ∧ r = true ∧ τ = .inr (2 * k + 1)) ∨
    (l ≠ ss[k].act.eff ∧ ¬ (ss[k].split = false ∧ l = ss[k].act.pre) ∧
      ¬ (r = true ∧ ss[k].split = true ∧ l = ss[k].act.pre) ∧ tokAt r P₀ ss k l = some τ) := by
  simp only [tokAt, hk, dite_true] at h
  by_cases e : l = ss[k].act.eff
  · rw [if_pos e] at h
    cases hs : ss[k].split
    · rw [hs] at h; simp only [Bool.false_eq_true, if_false] at h
      exact Or.inr (Or.inl ⟨e, rfl, h⟩)
    · rw [hs] at h; simp only [if_true, Option.some.injEq] at h
      exact Or.inl ⟨e, rfl, h.symm⟩
  · rw [if_neg e] at h
    by_cases m : ss[k].split = false ∧ l = ss[k].act.pre
    · rw [if_pos m] at h; cases h
    · rw [if_neg m] at h
      by_cases c : r = true ∧ ss[k].split = true ∧ l = ss[k].act.pre
      · rw [if_pos c] at h; cases h
        exact Or.inr (Or.inr (Or.inl ⟨e, c.2.2, c.2.1, c.1, rfl⟩))
      · rw [if_neg c] at h
        exact Or.inr (Or.inr (Or.inr ⟨e, m, c, h⟩))

/-- **Token names are unique at every time.** -/
lemma tokAt_unique (P₀ : Finset (Lit n)) (ss : List (Step n)) :
    ∀ k l l' τ, tokAt r P₀ ss k l = some τ → tokAt r P₀ ss k l' = some τ → l = l' := by
  intro k
  induction k with
  | zero =>
    intro l l' τ h1 h2
    simp only [tokAt] at h1 h2
    split_ifs at h1 h2
    cases h1; cases h2; rfl
  | succ k ih =>
    intro l l' τ h1 h2
    by_cases hk : k < ss.length
    · have bd : ∀ x m, tokAt r P₀ ss k x = some (.inr m) → m < 2 * k :=
        fun x m h => tokAt_inr_lt P₀ ss k x m h
      rcases tokAt_succ_cases hk h1 with ⟨a1, a2, a3⟩ | ⟨b1, b2, b3⟩ | ⟨c1, c2, c3, c4, c5⟩ |
          ⟨d1, d2, d3, d4⟩ <;>
        rcases tokAt_succ_cases hk h2 with ⟨a1', a2', a3'⟩ | ⟨b1', b2', b3'⟩ |
          ⟨c1', c2', c3', c4', c5'⟩ | ⟨d1', d2', d3', d4'⟩
      · rw [a1, a1']
      · simp [a2] at b2'
      · rw [a3] at c5'; simp only [Sum.inr.injEq] at c5'; omega
      · rw [a3] at d4'; have := bd _ _ d4'; omega
      · simp [b2] at a2'
      · rw [b1, b1']
      · simp [b2] at c3'
      · exact absurd ⟨b2, (ih _ _ _ b3 d4').symm⟩ d2'
      · rw [c5] at a3'; simp only [Sum.inr.injEq] at a3'; omega
      · simp [c3] at b2'
      · rw [c2, c2']
      · rw [c5] at d4'; have := bd _ _ d4'; omega
      · rw [a3'] at d4; have := bd _ _ d4; omega
      · exact absurd ⟨b2', ih _ _ _ d4 b3'⟩ d2
      · rw [c5'] at d4; have := bd _ _ d4; omega
      · exact ih _ _ _ d4 d4'
    · simp only [tokAt, hk, dite_false] at h1 h2
      exact ih _ _ _ h1 h2

/-- Names sit on occupied literals. -/
lemma tokAt_mem_conf {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)}
    (hrun : TGRun T P₀ ss Q) :
    ∀ k, k ≤ ss.length → ∀ l τ, tokAt r P₀ ss k l = some τ → l ∈ conf P₀ ss k := by
  intro k
  induction k with
  | zero =>
    intro _ l τ h
    simp only [tokAt] at h
    split_ifs at h with hl
    simpa using hl
  | succ k ih =>
    intro hk l τ h
    have hkL : k < ss.length := by omega
    have hv := (valid_conf hrun k hkL).2
    rw [conf_succ P₀ ss k hkL, Step.next]
    rcases tokAt_succ_cases hkL h with ⟨a1, -, -⟩ | ⟨b1, -, -⟩ | ⟨-, c2, c3, -, -⟩ | ⟨d1, d2, -, d4⟩
    · rw [a1]; exact Finset.mem_insert_self _ _
    · rw [b1]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Step.base_of_split _ c3, c2]; exact hv.1
    · apply Finset.mem_insert_of_mem
      have hl := ih (by omega) l τ d4
      cases hs : ss[k].split
      · exact ss[k].mem_base_of_ne (fun e => d2 ⟨hs, e⟩) hl
      · rw [Step.base_of_split _ hs]; exact hl

/-- A name present at two times is present in between. -/
lemma tokAt_alive_between {P₀ : Finset (Lit n)} {ss : List (Step n)} {τ : Tok n} {d₁ d₂ : ℕ}
    {l₁ l₂ : Lit n} (h₁ : tokAt r P₀ ss d₁ l₁ = some τ) (h₂ : tokAt r P₀ ss d₂ l₂ = some τ)
    (_hd : d₁ ≤ d₂) : ∀ t, d₁ ≤ t → t ≤ d₂ → ∃ l, tokAt r P₀ ss t l = some τ := by
  have back : ∀ t, d₁ ≤ t → (∃ l, tokAt r P₀ ss (t + 1) l = some τ) →
      ∃ l, tokAt r P₀ ss t l = some τ := by
    intro t ht ⟨l, hl⟩
    by_cases hk : t < ss.length
    · have fresh : ∀ m, τ = .inr m → m < 2 * t := by
        intro m hm; rw [hm] at h₁; have := tokAt_inr_lt P₀ ss d₁ l₁ m h₁; omega
      rcases tokAt_succ_cases hk hl with ⟨-, -, a3⟩ | ⟨-, -, b3⟩ | ⟨-, -, -, -, c5⟩ | ⟨-, -, -, d4⟩
      · have := fresh _ a3; omega
      · exact ⟨_, b3⟩
      · have := fresh _ c5; omega
      · exact ⟨_, d4⟩
    · simp only [tokAt, hk, dite_false] at hl; exact ⟨l, hl⟩
  have key : ∀ d t, t + d = d₂ → d₁ ≤ t → ∃ l, tokAt r P₀ ss t l = some τ := by
    intro d
    induction d with
    | zero => intro t ht _; exact ⟨l₂, by rw [← ht] at h₂; simpa using h₂⟩
    | succ d ih => intro t ht h1; exact back t h1 (ih (t + 1) (by omega) (by omega))
  intro t h1 h2
  exact key (d₂ - t) t (by omega) h1

open Classical in
/-- The literal carrying name `τ` at time `t` (`l₀` if none). -/
noncomputable def tokPos (P₀ : Finset (Lit n)) (ss : List (Step n)) (τ : Tok n) (l₀ : Lit n) (t : ℕ) :
    Lit n :=
  if h : ∃ l, tokAt true P₀ ss t l = some τ then Classical.choose h else l₀

lemma tokPos_spec {P₀ : Finset (Lit n)} {ss : List (Step n)} {τ : Tok n} {l₀ : Lit n} {t : ℕ}
    (h : ∃ l, tokAt true P₀ ss t l = some τ) : tokAt true P₀ ss t (tokPos P₀ ss τ l₀ t) = some τ := by
  unfold tokPos; rw [dif_pos h]; exact Classical.choose_spec h

lemma tokPos_eq {P₀ : Finset (Lit n)} {ss : List (Step n)} {τ : Tok n} {l₀ : Lit n} {t : ℕ}
    {l : Lit n} (h : tokAt true P₀ ss t l = some τ) : tokPos P₀ ss τ l₀ t = l :=
  tokAt_unique P₀ ss t _ _ τ (tokPos_spec ⟨l, h⟩) h

/-- **The walk of a living name** (refreshing convention). -/
lemma tokPos_walk {P₀ : Finset (Lit n)} {ss : List (Step n)} {τ : Tok n} {l₀ : Lit n} {t : ℕ}
    (ht : t < ss.length) (h0 : ∃ l, tokAt true P₀ ss t l = some τ)
    (h1 : ∃ l, tokAt true P₀ ss (t + 1) l = some τ) :
    (ss[t].split = false ∧ ss[t].act.pre = tokPos P₀ ss τ l₀ t ∧
      ss[t].act.eff = tokPos P₀ ss τ l₀ (t + 1)) ∨
    (tokPos P₀ ss τ l₀ (t + 1) = tokPos P₀ ss τ l₀ t ∧ ss[t].act.pre ≠ tokPos P₀ ss τ l₀ t) := by
  have hs0 := tokPos_spec (l₀ := l₀) h0
  have hs1 := tokPos_spec (l₀ := l₀) h1
  have fresh : ∀ m, τ = .inr m → m < 2 * t := by
    intro m hm; rw [hm] at hs0; exact tokAt_inr_lt P₀ ss t _ m hs0
  rcases tokAt_succ_cases ht hs1 with ⟨-, -, a3⟩ | ⟨b1, b2, b3⟩ | ⟨-, -, -, -, c5⟩ | ⟨-, d2, d3, d4⟩
  · have := fresh _ a3; omega
  · exact Or.inl ⟨b2, (tokPos_eq b3).symm, b1.symm⟩
  · have := fresh _ c5; omega
  · have he : tokPos P₀ ss τ l₀ (t + 1) = tokPos P₀ ss τ l₀ t :=
      tokAt_unique P₀ ss t _ _ τ d4 hs0
    refine Or.inr ⟨he, fun e => ?_⟩
    rw [← he] at e
    cases hs : ss[t].split
    · exact d2 ⟨hs, e.symm⟩
    · exact d3 ⟨rfl, hs, e.symm⟩

/-- **Exit-blocking for token names.**  If the token named `τ` departs `p` at `d₁` and again at
`d₂ > d₁` (moves), some other token holds the variable of the exit taken at `d₂` at some time in
`[d₁, d₂]`. -/
theorem exit_blocked_tok {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {d₁ d₂ : ℕ} (hd : d₁ < d₂) (hd₂ : d₂ < ss.length) {τ : Tok n}
    (_hs₁ : (ss[d₁]'(by omega)).split = false) (hs₂ : ss[d₂].split = false)
    (hp : (ss[d₁]'(by omega)).act.pre = ss[d₂].act.pre)
    (ht₁ : tokAt true P₀ ss d₁ (ss[d₁]'(by omega)).act.pre = some τ)
    (ht₂ : tokAt true P₀ ss d₂ ss[d₂].act.pre = some τ) :
    ∃ t, d₁ ≤ t ∧ t ≤ d₂ ∧ ∃ l ∈ conf P₀ ss t, l.var = ss[d₂].act.eff.var ∧
      tokAt true P₀ ss t l ≠ some τ := by
  by_contra hno
  push Not at hno
  set l₀ := ss[d₂].act.pre
  set pos := tokPos P₀ ss τ l₀ with hpos
  have alive := tokAt_alive_between ht₁ ht₂ hd.le
  have hpd₁ : pos d₁ = (ss[d₁]'(by omega)).act.pre := tokPos_eq ht₁
  have hpd₂ : pos d₂ = ss[d₂].act.pre := tokPos_eq ht₂
  apply exit_blocked h hd hd₂ pos
  · rcases tokPos_walk (l₀ := l₀) (by omega : d₁ < ss.length) (alive d₁ le_rfl hd.le)
      (alive (d₁ + 1) (by omega) (by omega)) with hx | ho
    · exact hx
    · exact absurd hpd₁.symm ho.2
  · exact ⟨hs₂, by rw [hpd₁, hp], by rw [hpd₂, hpd₁, hp]⟩
  · intro t ht h1 h2
    exact tokPos_walk ht (alive t h1.le h2.le) (alive (t + 1) (by omega) (by omega))
  · intro t h1 h2 l hl hv
    obtain ⟨hlne, hlC⟩ := Finset.mem_erase.1 hl
    have := hno t h1 h2 l hlC hv
    exact hlne (tokAt_unique P₀ ss t _ _ τ this (tokPos_spec (alive t h1 h2)))

/-- A literal that becomes unoccupied is left by a move. -/
lemma exit_of_mem {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)} (_hrun : TGRun T P₀ ss Q)
    {l : Lit n} {t : ℕ} (hl : l ∈ conf P₀ ss t) :
    ∀ k, t ≤ k → k ≤ ss.length → l ∉ conf P₀ ss k →
      ∃ j, ∃ hj : j < ss.length, t ≤ j ∧ j < k ∧ ss[j].split = false ∧ ss[j].act.pre = l := by
  intro k htk
  induction k, htk using Nat.le_induction with
  | base => intro _ h; exact absurd hl h
  | succ k htk ih =>
    intro hk hn
    by_cases hlk : l ∈ conf P₀ ss k
    · rw [conf_succ P₀ ss k (by omega), Step.next] at hn
      by_cases hm : ss[k].split = false ∧ ss[k].act.pre = l
      · exact ⟨k, by omega, htk, by omega, hm.1, hm.2⟩
      · exfalso; apply hn
        apply Finset.mem_insert_of_mem
        cases hs : ss[k].split
        · exact ss[k].mem_base_of_ne (fun e => hm ⟨hs, e.symm⟩) hlk
        · rw [Step.base_of_split _ hs]; exact hlk
    · obtain ⟨j, hj, h1, h2, h3⟩ := ih (by omega) hlk
      exact ⟨j, hj, h1, by omega, h3⟩

/-- **The blocker of a new exit leaves inside the ConjD\* window.**  If the token named `τ` departs
`p` at `d₁` and again at `d₂ > d₁`, then some move `j ∈ [d₁, d₂)` takes a token off the variable of
the exit taken at `d₂`, and `j` lies in the causal past of `d₂`. -/
theorem blocker_departure {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {d₁ d₂ : ℕ}
    (hd : d₁ < d₂) (hd₂ : d₂ < ss.length) {τ : Tok n}
    (hs₁ : (ss[d₁]'(by omega)).split = false) (hs₂ : ss[d₂].split = false)
    (hp : (ss[d₁]'(by omega)).act.pre = ss[d₂].act.pre)
    (ht₁ : tokAt true P₀ ss d₁ (ss[d₁]'(by omega)).act.pre = some τ)
    (ht₂ : tokAt true P₀ ss d₂ ss[d₂].act.pre = some τ) :
    ∃ j, ∃ hj : j < ss.length, d₁ ≤ j ∧ j < d₂ ∧ ss[j].split = false ∧
      ss[j].act.pre.var = ss[d₂].act.eff.var ∧ CLe ss j d₂ := by
  have hrun := h.1.2
  obtain ⟨t, h1, h2, l, hlC, hlv, -⟩ := exit_blocked_tok h hd hd₂ hs₁ hs₂ hp ht₁ ht₂
  have hv := (valid_conf hrun d₂ hd₂).2
  -- l is not on the board at d₂: the variable of the new exit is free there
  have hlpre : l ≠ ss[d₂].act.pre := fun e =>
    hflip _ (valid_conf hrun d₂ hd₂).1 (by rw [← e, hlv])
  have hnot : l ∉ conf P₀ ss d₂ := by
    intro hl2
    have := hv.2 l (by rw [Step.base_of_move _ hs₂]; exact Finset.mem_erase.2 ⟨hlpre, hl2⟩)
    exact this hlv
  obtain ⟨j, hj, hj1, hj2, hjs, hjpre⟩ := exit_of_mem hrun hlC d₂ h2 hd₂.le hnot
  refine ⟨j, hj, by omega, hj2, hjs, by rw [hjpre, hlv], ?_⟩
  exact Relation.ReflTransGen.single ⟨hj2, hj, hd₂, Or.inr (Or.inl (by rw [hjpre, hlv]))⟩

end STRIPS.OneOne
