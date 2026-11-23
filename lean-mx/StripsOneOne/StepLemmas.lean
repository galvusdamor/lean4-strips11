import StripsOneOne.Sequences

/-!
# Lemmas about single steps and about the configurations of a run

* `conf_succ`, `valid_conf`: the configurations of a TG run and the validity of its steps.
* Removing a token that the step does not use, or adding a token on another variable, commutes
  with the step (`Step.valid_erase`, `Step.next_erase`, `Step.valid_insert`, `Step.next_insert`).
* `consistent_conf`: configurations of runs from consistent starts hold ≤ 1 token per variable.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

lemma conf_succ (P : Finset (Lit n)) :
    ∀ (ss : List (Step n)) (k : ℕ) (hk : k < ss.length), conf P ss (k + 1) = ss[k].next (conf P ss k)
  | [], k, hk => by simp at hk
  | st :: rest, 0, _ => by simp [conf]
  | st :: rest, k + 1, hk => by
    simp only [conf, List.getElem_cons_succ]
    exact conf_succ (st.next P) rest k (by simpa using hk)

lemma valid_conf {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q) :
    ∀ (k : ℕ) (hk : k < ss.length), ss[k].act ∈ T.acts ∧ ss[k].Valid (conf P ss k) := by
  induction h with
  | nil P => intro k hk; simp at hk
  | @cons st P rest Q hact hval _ ih =>
    intro k hk
    cases k with
    | zero => exact ⟨hact, by simpa [conf] using hval⟩
    | succ k =>
      simpa [conf] using ih k (by simpa using hk)

lemma conf_length {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q) :
    conf P ss ss.length = Q := (isSeq_conf h).2

/-! ### Single steps -/

namespace Step

lemma base_erase (st : Step n) (P : Finset (Lit n)) (z : Lit n) :
    st.base (P.erase z) = (st.base P).erase z := by
  unfold base; split
  · rfl
  · exact Finset.erase_right_comm

lemma base_insert (st : Step n) (P : Finset (Lit n)) {z : Lit n} (hz : z ≠ st.act.pre) :
    st.base (insert z P) = insert z (st.base P) := by
  unfold base; split
  · rfl
  · exact Finset.erase_insert_of_ne hz

lemma free_erase {Q : Finset (Lit n)} {v : Fin n} (h : Free Q v) (z : Lit n) : Free (Q.erase z) v :=
  fun l hl => h l (Finset.mem_of_mem_erase hl)

lemma valid_erase {st : Step n} {P : Finset (Lit n)} (h : st.Valid P) {z : Lit n}
    (hz : z ≠ st.act.pre) : st.Valid (P.erase z) :=
  ⟨Finset.mem_erase.2 ⟨hz.symm, h.1⟩, by rw [base_erase]; exact free_erase h.2 z⟩

lemma next_erase (st : Step n) (P : Finset (Lit n)) {z : Lit n} (hz : z ≠ st.act.eff) :
    st.next (P.erase z) = (st.next P).erase z := by
  rw [next, next, base_erase, Finset.erase_insert_of_ne hz.symm]

lemma valid_insert {st : Step n} {P : Finset (Lit n)} (h : st.Valid P) {z : Lit n}
    (hz : z ≠ st.act.pre) (hv : z.var ≠ st.act.eff.var) : st.Valid (insert z P) := by
  refine ⟨Finset.mem_insert_of_mem h.1, ?_⟩
  rw [base_insert st P hz]
  intro l hl
  rcases Finset.mem_insert.1 hl with rfl | hl
  · exact hv
  · exact h.2 l hl

lemma next_insert (st : Step n) (P : Finset (Lit n)) {z : Lit n} (hz : z ≠ st.act.pre) :
    st.next (insert z P) = insert z (st.next P) := by
  rw [next, next, base_insert st P hz, Finset.insert_comm]

/-- The effect of a valid step is not among the remaining tokens. -/
lemma eff_notMem_base {st : Step n} {P : Finset (Lit n)} (h : st.Valid P) :
    st.act.eff ∉ st.base P := fun hm => h.2 _ hm rfl

end Step

/-! ### Consistency -/

/-- At most one token per variable. -/
def Consistent (P : Finset (Lit n)) : Prop := ∀ l ∈ P, ∀ l' ∈ P, l.var = l'.var → l = l'

lemma consistent_next {st : Step n} {P : Finset (Lit n)} (hP : Consistent P) (h : st.Valid P) :
    Consistent (st.next P) := by
  intro l hl l' hl' hv
  simp only [Step.next, Finset.mem_insert] at hl hl'
  rcases hl with rfl | hl <;> rcases hl' with rfl | hl'
  · rfl
  · exact absurd hv.symm (h.2 _ hl')
  · exact absurd hv (h.2 _ hl)
  · exact hP l (st.base_subset P hl) l' (st.base_subset P hl') hv

lemma consistent_of_subset_lits {P : Finset (Lit n)} {s : State n} (h : ↑P ⊆ lits s) :
    Consistent P := by
  intro l hl l' hl' hv
  rcases Lit.eq_or_eq_neg_of_var_eq hv with h1 | h1
  · exact h1.symm
  · exfalso
    have a : l.Holds s := h hl
    have b : l'.Holds s := h hl'
    rw [h1] at b
    exact Lit.holds_neg_iff.1 b a

lemma consistent_conf {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q)
    (hP : Consistent P) : ∀ k ≤ ss.length, Consistent (conf P ss k) := by
  intro k hk
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [conf_succ P ss k hk]
    exact consistent_next (ih (Nat.le_of_succ_le hk)) (valid_conf h k hk).2

/-- In a shortest solution no step leaves the configuration unchanged. -/
lemma IsShortest.conf_succ_ne {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) : ∀ k < ss.length, conf P₀ ss (k + 1) ≠ conf P₀ ss k := by
  classical
  intro k hk heq
  have hseq := isSeq_conf h.1.2
  have hle := h.le_cost hseq.1 (by simpa using h.1.1) hseq.2
  -- the cost counts only changing transitions, and transition `k` does not change
  have : cost (conf P₀ ss) ss.length < ss.length := by
    unfold cost
    calc ((Finset.range ss.length).filter _).card
        < (Finset.range ss.length).card := by
          apply Finset.card_lt_card
          refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
          have := hsub (Finset.mem_range.2 hk)
          simp [heq] at this
      _ = ss.length := Finset.card_range _
  omega

end STRIPS.OneOne
