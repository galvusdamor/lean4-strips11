import StripsOneOne.DeleteBack

/-!
# The convoy lemma (and the Return lemma)

**Convoy lemma.**  In a shortest TG solution, consecutive entries into a variable go to opposite
literals; the initial occupant counts as an entry.  Formally (`convoy`): if the literal `l` carries
a token at time `a`, no step in `[a, j)` enters the variable of `l`, then step `j` does not enter
`l`.

The proof is run surgery on anonymous configurations (HANDOFF.md §25): let `t₁` be the step at
which the token on `l` leaves.  Make that step a split (the token stays on `l`), delete the history
of the token that enters `l` at step `j` (`del_back`), and observe that step `j` becomes a stutter.
If the deleted history runs through the move at `t₁` (the same token returns, i.e. the Return
lemma), the token simply stays on `l` instead.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

open Classical in
lemma cost_le (C : ℕ → Finset (Lit n)) (L : ℕ) : cost C L ≤ L := by
  unfold cost
  calc _ ≤ (Finset.range L).card := Finset.card_filter_le _ _
    _ = L := Finset.card_range L

open Classical in
lemma cost_lt_of_stutter {C : ℕ → Finset (Lit n)} {L j : ℕ} (hj : j < L) (h : C (j + 1) = C j) :
    cost C L < L := by
  unfold cost
  calc ((Finset.range L).filter _).card < (Finset.range L).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub (Finset.mem_range.2 hj)
        simp [h] at this
    _ = L := Finset.card_range L

lemma seqStepA_insert {a : Act n} {D D' : Finset (Lit n)} (h : SeqStepA a D D') {l : Lit n}
    (hl : l ∉ D) (hv : l.var ≠ a.eff.var) : SeqStepA a (insert l D) (insert l D') := by
  rcases h with h | ⟨b, hval, hnext⟩
  · left; rw [h]
  · have hpre : l ≠ (Step.mk a b).act.pre := fun he => hl (he ▸ hval.1)
    right
    exact ⟨b, Step.valid_insert hval hpre hv, by rw [hnext, Step.next_insert _ _ hpre]⟩

/-- Three-piece sequences: `A` up to `t`, `B` on `(t, j]`, `E` after `j`. -/
def piece3 (t j : ℕ) (A B E : ℕ → Finset (Lit n)) (k : ℕ) : Finset (Lit n) :=
  if k ≤ t then A k else if k ≤ j then B k else E k

lemma piece3_le {t j : ℕ} {A B E : ℕ → Finset (Lit n)} {k : ℕ} (hk : k ≤ t) :
    piece3 t j A B E k = A k := by simp [piece3, hk]

lemma piece3_mid {t j : ℕ} {A B E : ℕ → Finset (Lit n)} {k : ℕ} (h1 : t < k) (h2 : k ≤ j) :
    piece3 t j A B E k = B k := by simp [piece3, show ¬ k ≤ t by omega, h2]

lemma piece3_gt {t j : ℕ} {A B E : ℕ → Finset (Lit n)} {k : ℕ} (h1 : t ≤ j) (h2 : j < k) :
    piece3 t j A B E k = E k := by simp [piece3, show ¬ k ≤ t by omega, show ¬ k ≤ j by omega]

/-- **Convoy lemma.**  If `l` carries a token at time `a` and no step in `[a, j)` enters the
variable of `l`, then step `j` of a shortest solution does not enter `l`. -/
theorem convoy {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {l : Lit n} {a j : ℕ} (haj : a ≤ j) (hj : j < ss.length) (hl : l ∈ conf P₀ ss a)
    (hno : ∀ k (hk : k < ss.length), a ≤ k → k < j → ss[k].act.eff.var ≠ l.var)
    (hent : ss[j].act.eff = l) : False := by
  classical
  have hrun := h.1.2
  obtain ⟨C, hC⟩ : ∃ C, C = conf P₀ ss := ⟨_, rfl⟩
  rw [← hC] at hl
  have hcons : ∀ k ≤ ss.length, Consistent (C k) := by
    rw [hC]; exact consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hneq : ∀ k < ss.length, C (k + 1) ≠ C k := by rw [hC]; exact h.conf_succ_ne
  have hstep : ∀ k (hk : k < ss.length), ss[k].Valid (C k) ∧ C (k + 1) = ss[k].next (C k) := by
    intro k hk; rw [hC]; exact ⟨(valid_conf hrun k hk).2, conf_succ P₀ ss k hk⟩
  have hact : ∀ k (hk : k < ss.length), ss[k].act ∈ T.acts := fun k hk => (valid_conf hrun k hk).1
  have horig : ∀ k (hk : k < ss.length), SeqStep T (C k) (C (k + 1)) := by
    rw [hC]; exact (isSeq_conf hrun).1
  have hgoal : C ss.length = T.goal := by rw [hC]; exact conf_length hrun
  have hstart : ↑(C 0) ⊆ lits T.init := by rw [hC]; simpa using h.1.1
  -- every token on the variable of `l` in `[a, j]` is `l`
  have hA : ∀ k, a ≤ k → k ≤ j → ∀ z ∈ C k, z.var = l.var → z = l := by
    intro k hak hkj
    induction k, hak using Nat.le_induction with
    | base => exact fun z hz hv => hcons a (by omega) z hz l hl hv
    | succ k hak ih =>
      intro z hz hv
      rw [(hstep k (by omega)).2, Step.next, Finset.mem_insert] at hz
      rcases hz with hz | hz
      · rw [hz] at hv; exact absurd hv (hno k (by omega) hak (by omega))
      · exact ih (by omega) z (ss[k].base_subset _ hz) hv
  -- `l` is free just before step `j`
  have hlj : l ∉ C j := by
    intro hlC
    have hv := (hstep j hj).1
    by_cases hb : l ∈ ss[j].base (C j)
    · exact hv.2 l hb (by rw [hent])
    · have hsj : ss[j].split = false := by
        cases hs : ss[j].split
        · rfl
        · exact absurd hlC (by simpa [Step.base, hs] using hb)
      have hpj : ss[j].act.pre = l := by
        by_contra hp
        exact hb (by simpa [Step.base, hsj] using And.intro (Ne.symm hp) hlC)
      apply hneq j hj
      rw [(hstep j hj).2, Step.next, hent]
      simp only [Step.base, hsj, Bool.false_eq_true, ite_false, hpj]
      exact Finset.insert_erase hlC
  have haj' : a < j := by
    rcases Nat.lt_or_eq_of_le haj with h' | h'
    · exact h'
    · exact absurd (h' ▸ hl) hlj
  -- the departure time `t₁` of the token on `l`
  obtain ⟨t₁, hat₁, ht₁j, hlt₁, hlt₁'⟩ :
      ∃ t₁, a ≤ t₁ ∧ t₁ < j ∧ l ∈ C t₁ ∧ l ∉ C (t₁ + 1) := by
    have hex : ∃ d, l ∉ C (a + d + 1) :=
      ⟨j - a - 1, by rw [show a + (j - a - 1) + 1 = j by omega]; exact hlj⟩
    have hmin := fun d (hd : d < Nat.find hex) => Nat.find_min hex hd
    have hin : ∀ d ≤ Nat.find hex, l ∈ C (a + d) := by
      intro d hd
      induction d with
      | zero => simpa using hl
      | succ d _ =>
        have := hmin d (by omega)
        simpa [Nat.add_assoc] using this
    refine ⟨a + Nat.find hex, by omega, ?_, hin _ le_rfl, Nat.find_spec hex⟩
    by_contra hcon
    have := hin (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at this
    exact hlj this
  have ht₁L : t₁ < ss.length := by omega
  have hfreeL : ∀ k, t₁ < k → k ≤ j → l ∉ C k := by
    intro k hk hkj
    induction k, hk using Nat.le_induction with
    | base => exact hlt₁'
    | succ k hk ih =>
      intro hm
      rw [(hstep k (by omega)).2, Step.next, Finset.mem_insert] at hm
      rcases hm with hm | hm
      · exact hno k (by omega) (by omega) (by omega) (by rw [← hm])
      · exact ih (by omega) (ss[k].base_subset _ hm)
  -- the step at `t₁` is a move from `l` to `e`
  obtain ⟨e, he⟩ : ∃ e, ss[t₁].act.eff = e := ⟨_, rfl⟩
  have hval₁ := (hstep t₁ ht₁L).1
  have hsp₁ : ss[t₁].split = false := by
    cases hs : ss[t₁].split
    · rfl
    · exfalso; apply hlt₁'
      rw [(hstep t₁ ht₁L).2, Step.next]; simp [Step.base, hs, hlt₁]
  have hpre₁ : ss[t₁].act.pre = l := by
    by_contra hp
    apply hlt₁'
    rw [(hstep t₁ ht₁L).2, Step.next]
    simp [Step.base, hsp₁, Ne.symm hp, hlt₁]
  have hev : e.var ≠ l.var := he ▸ hno t₁ ht₁L hat₁ ht₁j
  have hel : e ≠ l := fun h' => hev (congrArg Lit.var h')
  have hC₁ : C (t₁ + 1) = insert e ((C t₁).erase l) := by
    rw [(hstep t₁ ht₁L).2, Step.next]; simp [Step.base, hsp₁, hpre₁, he]
  have hfree₁ : Free ((C t₁).erase l) e.var := by
    have := hval₁.2; simpa [Step.base, hsp₁, hpre₁, he] using this
  have heC₁ : e ∉ C t₁ := fun hm => hfree₁ e (Finset.mem_erase.2 ⟨hel, hm⟩) rfl
  -- the split version of the step at `t₁`
  have hsplit₁ : ∀ D : Finset (Lit n), l ∈ D → Free (D.erase l) e.var →
      SeqStep T D (insert e D) := by
    intro D hD hfr
    refine Or.inr ⟨⟨ss[t₁].act, true⟩, hact t₁ ht₁L, ⟨by simpa [hpre₁] using hD, ?_⟩,
      by simp [Step.next, Step.base, he]⟩
    intro z hz
    by_cases hzl : z = l
    · rw [hzl, he]; exact Ne.symm hev
    · rw [he]; exact hfr z (Finset.mem_erase.2 ⟨hzl, hz⟩)
  -- a sequence with a stutter at `j` contradicts minimality
  have finish : ∀ C' : ℕ → Finset (Lit n), IsSeq T C' ss.length → ↑(C' 0) ⊆ lits T.init →
      C' ss.length = T.goal → C' (j + 1) = C' j → False := by
    intro C' hseq h0 hLg hst
    have := h.le_cost hseq h0 hLg
    have := cost_lt_of_stutter (C := C') hj hst
    omega
  -- adding `l` strictly between `t₁` and `j`
  have hins : ∀ (D D' : Finset (Lit n)) k (hk : k < ss.length), t₁ < k → k < j → D ⊆ C k →
      SeqStepA ss[k].act D D' → SeqStep T (insert l D) (insert l D') := by
    intro D D' k hk h1 h2 hsub hs
    exact seqStep_of_seqStepA (hact k hk)
      (seqStepA_insert hs (fun hm => hfreeL k h1 (by omega) (hsub hm))
        (Ne.symm (hno k hk (by omega) h2)))
  by_cases hsj : ss[j].split = true
  · ------------------------------------------------------------------ step `j` is a split
    have hCj : C (j + 1) = insert l (C j) := by
      rw [(hstep j hj).2, Step.next, hent]; simp [Step.base, hsj]
    let C' := piece3 t₁ j C (fun k => insert l (C k)) C
    refine finish C' ?_ ?_ ?_ ?_
    · intro k hk
      rcases Nat.lt_or_ge k t₁ with hk1 | hk1
      · rw [show C' k = C k from piece3_le (by omega), show C' (k + 1) = C (k + 1) from
          piece3_le (by omega)]
        exact horig k hk
      rcases Nat.lt_or_ge t₁ k with hk2 | hk2
      · rcases Nat.lt_or_ge k j with hk3 | hk3
        · rw [show C' k = insert l (C k) from piece3_mid hk2 (by omega),
            show C' (k + 1) = insert l (C (k + 1)) from piece3_mid (by omega) hk3]
          exact hins _ _ k hk hk2 hk3 le_rfl
            (Or.inr ⟨ss[k].split, (hstep k hk).1, (hstep k hk).2⟩)
        · rcases Nat.lt_or_ge j k with hk4 | hk4
          · rw [show C' k = C k from piece3_gt (by omega) hk4,
              show C' (k + 1) = C (k + 1) from piece3_gt (by omega) (by omega)]
            exact horig k hk
          · have hkj : k = j := by omega
            rw [hkj, show C' j = insert l (C j) from piece3_mid (by omega) le_rfl,
              show C' (j + 1) = C (j + 1) from piece3_gt (by omega) (by omega), hCj]
            left; rfl
      · have hkt : k = t₁ := by omega
        rw [hkt, show C' t₁ = C t₁ from piece3_le le_rfl,
          show C' (t₁ + 1) = insert l (C (t₁ + 1)) from piece3_mid (by omega) (by omega), hC₁,
          Finset.insert_comm, Finset.insert_erase hlt₁]
        exact hsplit₁ _ hlt₁ hfree₁
    · rw [show C' 0 = C 0 from piece3_le (by omega)]; exact hstart
    · rw [show C' ss.length = C ss.length from piece3_gt (by omega) hj]; exact hgoal
    · rw [show C' (j + 1) = C (j + 1) from piece3_gt (by omega) (by omega),
        show C' j = insert l (C j) from piece3_mid ht₁j le_rfl, hCj]
  · ------------------------------------------------------------------ step `j` is a move
    have hsj' : ss[j].split = false := by simpa using hsj
    have hpC : ss[j].act.pre ∈ C j := (hstep j hj).1.1
    have hCj : C (j + 1) = insert l ((C j).erase ss[j].act.pre) := by
      rw [(hstep j hj).2, Step.next, hent]; simp [Step.base, hsj']
    obtain ⟨Y, hYj, hY⟩ := del_back hrun j (by omega) ss[j].act.pre (by rw [← hC]; exact hpC)
    let D : ℕ → Finset (Lit n) := fun k => without (C k) (Y k)
    have hDsub : ∀ k, D k ⊆ C k := fun k => without_subset _ _
    have hDj : D j = (C j).erase ss[j].act.pre := by simp [D, hYj]
    have hYstep : ∀ k (hk : k < ss.length), k < j → SeqStepA ss[k].act (D k) (D (k + 1)) := by
      intro k hk hkj
      have := hY.step k hkj hk
      rw [← hC] at this; exact this
    have hlast : insert l (D j) = C (j + 1) := by rw [hDj, hCj]
    by_cases hR : Y (t₁ + 1) = some e
    · ---------------------------------------------------------------- Return case: same token
      let C' := piece3 t₁ j C (fun k => insert l (D k)) C
      refine finish C' ?_ ?_ ?_ ?_
      · intro k hk
        rcases Nat.lt_or_ge k t₁ with hk1 | hk1
        · rw [show C' k = C k from piece3_le (by omega), show C' (k + 1) = C (k + 1) from
            piece3_le (by omega)]
          exact horig k hk
        rcases Nat.lt_or_ge t₁ k with hk2 | hk2
        · rcases Nat.lt_or_ge k j with hk3 | hk3
          · rw [show C' k = insert l (D k) from piece3_mid hk2 (by omega),
              show C' (k + 1) = insert l (D (k + 1)) from piece3_mid (by omega) hk3]
            exact hins _ _ k hk hk2 hk3 (hDsub k) (hYstep k hk hk3)
          · rcases Nat.lt_or_ge j k with hk4 | hk4
            · rw [show C' k = C k from piece3_gt (by omega) hk4,
                show C' (k + 1) = C (k + 1) from piece3_gt (by omega) (by omega)]
              exact horig k hk
            · have hkj : k = j := by omega
              rw [hkj, show C' j = insert l (D j) from piece3_mid (by omega) le_rfl,
                show C' (j + 1) = C (j + 1) from piece3_gt (by omega) (by omega), hlast]
              left; rfl
        · have hkt : k = t₁ := by omega
          rw [hkt, show C' t₁ = C t₁ from piece3_le le_rfl,
            show C' (t₁ + 1) = insert l (D (t₁ + 1)) from piece3_mid (by omega) (by omega)]
          left
          simp only [D, hR, without_some, hC₁]
          rw [Finset.erase_insert (fun hm => heC₁ (Finset.mem_of_mem_erase hm)),
            Finset.insert_erase hlt₁]
      · rw [show C' 0 = C 0 from piece3_le (by omega)]; exact hstart
      · rw [show C' ss.length = C ss.length from piece3_gt (by omega) hj]; exact hgoal
      · rw [show C' (j + 1) = C (j + 1) from piece3_gt (by omega) (by omega),
          show C' j = insert l (D j) from piece3_mid ht₁j le_rfl, hlast]
    · ---------------------------------------------------------------- general case
      let C' := piece3 t₁ j D (fun k => insert l (D k)) C
      have heD : e ∈ D (t₁ + 1) := by
        simp only [D]
        cases hY1 : Y (t₁ + 1) with
        | none => simp [hC₁]
        | some z =>
          have hze : z ≠ e := fun h' => hR (by rw [hY1, h'])
          simp [hC₁, Ne.symm hze]
      have heD' : e ∉ D t₁ := fun hm => heC₁ (hDsub t₁ hm)
      refine finish C' ?_ ?_ ?_ ?_
      · intro k hk
        rcases Nat.lt_or_ge k t₁ with hk1 | hk1
        · rw [show C' k = D k from piece3_le (by omega), show C' (k + 1) = D (k + 1) from
            piece3_le (by omega)]
          exact seqStep_of_seqStepA (hact k hk) (hYstep k hk (by omega))
        rcases Nat.lt_or_ge t₁ k with hk2 | hk2
        · rcases Nat.lt_or_ge k j with hk3 | hk3
          · rw [show C' k = insert l (D k) from piece3_mid hk2 (by omega),
              show C' (k + 1) = insert l (D (k + 1)) from piece3_mid (by omega) hk3]
            exact hins _ _ k hk hk2 hk3 (hDsub k) (hYstep k hk hk3)
          · rcases Nat.lt_or_ge j k with hk4 | hk4
            · rw [show C' k = C k from piece3_gt (by omega) hk4,
                show C' (k + 1) = C (k + 1) from piece3_gt (by omega) (by omega)]
              exact horig k hk
            · have hkj : k = j := by omega
              rw [hkj, show C' j = insert l (D j) from piece3_mid (by omega) le_rfl,
                show C' (j + 1) = C (j + 1) from piece3_gt (by omega) (by omega), hlast]
              left; rfl
        · have hkt : k = t₁ := by omega
          rw [hkt, show C' t₁ = D t₁ from piece3_le le_rfl,
            show C' (t₁ + 1) = insert l (D (t₁ + 1)) from piece3_mid (by omega) (by omega)]
          rcases hYstep t₁ ht₁L ht₁j with heq | ⟨b, hvb, hnb⟩
          · exact absurd (heq ▸ heD) heD'
          · have hlD : l ∈ D t₁ := by simpa [hpre₁] using hvb.1
            cases b with
            | true =>
              have hins' : insert l (D (t₁ + 1)) = D (t₁ + 1) := by
                rw [hnb]
                exact Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (by simpa [Step.base] using hlD))
              rw [hins', hnb]
              exact Or.inr ⟨⟨ss[t₁].act, true⟩, hact t₁ ht₁L, hvb, rfl⟩
            | false =>
              have hfr : Free ((D t₁).erase l) e.var := by
                have := hvb.2; simpa [Step.base, hpre₁, he] using this
              rw [hnb]
              simp only [Step.next, Step.base, Bool.false_eq_true, ite_false, hpre₁, he]
              rw [Finset.insert_comm, Finset.insert_erase hlD]
              exact hsplit₁ _ hlD hfr
      · rw [show C' 0 = D 0 from piece3_le (by omega)]
        exact fun z hz => hstart (hDsub 0 hz)
      · rw [show C' ss.length = C ss.length from piece3_gt (by omega) hj]; exact hgoal
      · rw [show C' (j + 1) = C (j + 1) from piece3_gt (by omega) (by omega),
          show C' j = insert l (D j) from piece3_mid ht₁j le_rfl, hlast]

/-- **Convoy lemma, step form.**  Two entries into the same variable of a shortest solution
without another entry into that variable in between go to different literals. -/
theorem convoy_steps {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {i j : ℕ} (hij : i < j) (hj : j < ss.length)
    (hno : ∀ k (hk : k < ss.length), i < k → k < j →
      ss[k].act.eff.var ≠ (ss[i]'(by omega)).act.eff.var) :
    ss[j].act.eff ≠ (ss[i]'(by omega)).act.eff := by
  intro heq
  have hi : i < ss.length := by omega
  apply convoy h (a := i + 1) (l := ss[i].act.eff) (by omega) hj ?_ (fun k hk h1 h2 => hno k hk h1 h2) heq
  rw [conf_succ P₀ ss i hi, Step.next]
  exact Finset.mem_insert_self _ _

/-- **Convoy lemma, initial form.**  The first entry into a variable occupied in `P₀` goes to the
other literal. -/
theorem convoy_initial {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {l : Lit n} (hl : l ∈ P₀) {j : ℕ} (hj : j < ss.length)
    (hno : ∀ k (hk : k < ss.length), k < j → ss[k].act.eff.var ≠ l.var) :
    ss[j].act.eff ≠ l := fun heq =>
  convoy h (a := 0) (by omega) hj (by simpa using hl) (fun k hk _ h2 => hno k hk h2) heq

/-- **Twin alternation in STRIPS-1-1.**  Consecutive entries into a variable of a shortest solution
go to complementary literals. -/
theorem alternation {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {i j : ℕ} (hij : i < j) (hj : j < ss.length)
    (hvar : ss[j].act.eff.var = (ss[i]'(by omega)).act.eff.var)
    (hno : ∀ k (hk : k < ss.length), i < k → k < j →
      ss[k].act.eff.var ≠ (ss[i]'(by omega)).act.eff.var) :
    ss[j].act.eff = (ss[i]'(by omega)).act.eff.neg := by
  rcases Lit.eq_or_eq_neg_of_var_eq hvar.symm with h1 | h1
  · exact absurd h1 (convoy_steps h hij hj hno)
  · exact h1

/-- **Return lemma** (anonymous form).  If the token on the precondition `l` of step `t` of a
shortest solution leaves `l`, then `l` is entered again only after the variable of `l` has been
entered in between (by the twin literal, by `convoy`). -/
theorem return_lemma {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {t j : ℕ} (htj : t < j) (hj : j < ss.length)
    (hent : ss[j].act.eff = (ss[t]'(by omega)).act.pre) :
    ∃ k, ∃ (hk : k < ss.length), t ≤ k ∧ k < j ∧
      ss[k].act.eff.var = (ss[t]'(by omega)).act.pre.var := by
  by_contra hcon
  push_neg at hcon
  have ht : t < ss.length := by omega
  exact convoy h (a := t) (l := ss[t].act.pre) (by omega) hj (valid_conf h.1.2 t ht).2.1
    (fun k hk h1 h2 => hcon k hk h1 h2) hent

end STRIPS.OneOne
