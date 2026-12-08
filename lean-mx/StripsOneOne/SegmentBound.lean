import StripsOneOne.SegmentRun

/-!
# Theorem K, segment form

**`segment_bound`.**  Let `A` be a set of actions forming disjoint cycles without self-flips.  If
the steps `α, …, β-1` of a shortest TG solution are all moves with actions in `A`, then
`β - α < |A|²`.

Proof: the segment is a firing sequence of the marked graph of `A` (forward step lemma and turn
polarities).  If all transitions of a nonempty closed set fired, deleting their first occurrences
would give a firing sequence that lifts back (backward step lemma) to a cheaper token-game
solution.  So no round can be deleted, and the marked-graph bound applies.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

namespace Cyclic

variable {A : Finset (Act n)} (hA : Cyclic A)
include hA

/-- Markings of consistent configurations satisfy the place invariants. -/
lemma inv_mark {C : Finset (Lit n)} (hC : Consistent C) (θ : Fin n → Bool) :
    Inv (mark (A := A) C θ) := by
  classical
  refine ⟨fun l h => ?_, fun l h => ?_⟩
  · simp only [mark]; split_ifs <;> simp
  · simp only [mark, Lit.neg_neg]
    by_cases h1 : l ∈ C
    · have h2 : l.neg ∉ C := fun h' => Lit.neg_ne l (hC _ h' _ h1 rfl)
      simp [h1, h2]
    · by_cases h2 : l.neg ∈ C
      · simp [h1, h2]
      · have hv : l.neg.var = l.var := rfl
        simp only [h1, h2, not_false_eq_true, true_and, if_false, ite_false, zero_add, hv,
          neg_snd]
        cases θ l.var <;> cases hl : l.2 <;> simp

/-- A configuration is recovered from its marking and its tokens off the cycles. -/
lemma cfg_mark (C : Finset (Lit n)) (θ : Fin n → Bool) :
    cfg (A := A) (C.filter (· ∉ cycLits A)) (mark (A := A) C θ) = C := by
  classical
  ext z
  have hdisj : Disjoint (C.filter (· ∉ cycLits A)) (cycLits A) :=
    Finset.disjoint_left.2 (fun x hx hx' => by
      simp only [Finset.mem_filter] at hx; exact hx.2 hx')
  by_cases hz : z ∈ cycLits A
  · rw [mem_cfg hdisj hz]
    simp only [mark]; split_ifs with h <;> simp [h]
  · rw [mem_cfg_of_not hz]; simp [hz]

end Cyclic

/-- **Theorem K, segment form.** -/
theorem segment_bound {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {A : Finset (Act n)} (hA : Cyclic A) {α β : ℕ} (hαβ : α ≤ β) (hβ : β ≤ ss.length)
    (hseg : ∀ k (hk : k < ss.length), α ≤ k → k < β → ss[k].split = false ∧ ss[k].act ∈ A) :
    β - α ≤ A.card * A.card := by
  classical
  have hrun := h.1.2
  obtain ⟨C, hCdef⟩ : ∃ C, C = conf P₀ ss := ⟨_, rfl⟩
  have hcons : ∀ k ≤ ss.length, Consistent (C k) := by
    rw [hCdef]; exact consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hstepC : ∀ k (hk : k < ss.length), ss[k].Valid (C k) ∧ C (k + 1) = ss[k].next (C k) := by
    intro k hk; rw [hCdef]; exact ⟨(valid_conf hrun k hk).2, conf_succ P₀ ss k hk⟩
  have horig : ∀ k (hk : k < ss.length), SeqStep T (C k) (C (k + 1)) := by
    rw [hCdef]; exact (isSeq_conf hrun).1
  have hgoal : C ss.length = T.goal := by rw [hCdef]; exact conf_length hrun
  have hstart : ↑(C 0) ⊆ lits T.init := by rw [hCdef]; simpa using h.1.1
  -- the static tokens
  obtain ⟨S, hSdef⟩ : ∃ S, S = (C α).filter (· ∉ cycLits A) := ⟨_, rfl⟩
  have hSdisj : Disjoint S (cycLits A) := Finset.disjoint_left.2 (fun x hx hx' => by
    rw [hSdef, Finset.mem_filter] at hx; exact hx.2 hx')
  have hpreL : ∀ k (hk : k < ss.length), α ≤ k → k < β → ss[k].act.pre ∈ cycLits A :=
    fun k hk h1 h2 => Finset.mem_image.2 ⟨_, (hseg k hk h1 h2).2, rfl⟩
  have heffL : ∀ k (hk : k < ss.length), α ≤ k → k < β → ss[k].act.eff ∈ cycLits A :=
    fun k hk h1 h2 => hA.eff_mem (hseg k hk h1 h2).2
  have hstatic : ∀ k, α ≤ k → k ≤ β → (C k).filter (· ∉ cycLits A) = S := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hSdef.symm
    | succ k hk ih =>
      rw [← ih (by omega)]
      have hkL : k < ss.length := by omega
      rw [(hstepC k hkL).2]
      ext z
      simp only [Finset.mem_filter, Step.next, Step.base, (hseg k hkL hk (by omega)).1,
        Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | ⟨_, h1⟩, h2⟩
        · exact absurd (h1 ▸ heffL k hkL hk (by omega)) h2
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr ⟨fun h' => h2 (h' ▸ hpreL k hkL hk (by omega)), h1⟩, h2⟩
  have hSsub : ∀ k, α ≤ k → k ≤ β → S ⊆ C k := by
    intro k h1 h2 z hz
    rw [← hstatic k h1 h2, Finset.mem_filter] at hz; exact hz.1
  have hcfgC : ∀ k, α ≤ k → k ≤ β → ∀ θ, Cyclic.cfg (A := A) S (Cyclic.mark (A := A) (C k) θ) = C k := by
    intro k h1 h2 θ
    rw [← hstatic k h1 h2]; exact hA.cfg_mark (C k) θ
  -- the segment as a firing sequence
  let M : ℕ → Pl A → ℕ := fun k => Cyclic.mark (A := A) (C k) (turnPol ss k)
  let Allowed : Tr A → Prop := fun t => ∃ k, ∃ hk : k < ss.length, α ≤ k ∧ k < β ∧ ss[k].act = t.1
  have hfires : ∀ b, α ≤ b → b ≤ β → ∃ σ : List (Tr A), σ.length = b - α ∧
      hA.net.Fires (M α) σ (M b) ∧ ∀ t ∈ σ, Allowed t := by
    intro b hb1 hb2
    induction b, hb1 using Nat.le_induction with
    | base => exact ⟨[], by simp, .nil _, by simp⟩
    | succ b hb ih =>
      obtain ⟨σ, hlen, hσ, hmem⟩ := ih (by omega)
      have hbL : b < ss.length := by omega
      obtain ⟨hsp, hact⟩ := hseg b hbL hb (by omega)
      let a : Tr A := ⟨ss[b].act, hact⟩
      have hval := (hstepC b hbL).1
      have hfree : Free ((C b).erase a.1.pre) a.1.eff.var := by
        have := hval.2; simpa [Step.base, hsp] using this
      have hvar : ss[b].act.pre.var ≠ ss[b].act.eff.var := hA.noflip _ hact
      obtain ⟨hen, hfire⟩ := hA.fire_mark (hcons b (by omega)) (θ := turnPol ss b)
        (θ' := turnPol ss (b + 1)) a hval.1 hfree (turnPol_eff hbL)
        (turnPol_succ_pre h hbL hsp hvar)
        (fun x h1 h2 => turnPol_succ_other hbL (Ne.symm h2) (fun _ => Ne.symm h1))
      have hCb : C (b + 1) = insert a.1.eff ((C b).erase a.1.pre) := by
        rw [(hstepC b hbL).2]; simp [Step.next, Step.base, hsp, a]
      refine ⟨σ ++ [a], by simp [hlen]; omega, ?_, ?_⟩
      · have := MarkedGraph.Net.Fires.snoc _ hσ hen
        rw [hfire, ← hCb] at this
        exact this
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hmem t ht
        · simp only [List.mem_singleton] at ht
          exact ⟨b, hbL, hb, by omega, by rw [ht]⟩
  obtain ⟨σ, hlen, hσ, hmem⟩ := hfires β hαβ le_rfl
  have hallowed : ∀ t, Allowed t → t.1 ∈ T.acts ∧ t.1.eff.neg ∉ S := by
    rintro t ⟨k, hk, h1, h2, hka⟩
    refine ⟨hka ▸ (valid_conf hrun k hk).1, fun hS => ?_⟩
    have hval := (hstepC k hk).1
    have hsp := (hseg k hk h1 h2).1
    have hvar : ss[k].act.pre.var ≠ ss[k].act.eff.var := hA.noflip _ (hseg k hk h1 h2).2
    have hne : ss[k].act.eff.neg ≠ ss[k].act.pre := fun h' => hvar (by rw [← h']; rfl)
    have hmemC : ss[k].act.eff.neg ∈ (C k).erase ss[k].act.pre :=
      Finset.mem_erase.2 ⟨hne, hSsub k h1 (by omega) (hka ▸ hS)⟩
    have := hval.2
    simp only [Step.base, hsp, Bool.false_eq_true, ite_false] at this
    exact this _ hmemC rfl
  -- no round of the marked graph can be deleted
  have hround : ∀ K : Finset (Tr A), K.Nonempty → hA.net.Closed K → ∃ t ∈ K, t ∉ σ := by
    intro K hK hcl
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hdel := hA.net.fires_delFirst hσ hcon hcl
    have hdellen := MarkedGraph.Net.length_delFirst K σ hcon
    have hKpos := Finset.card_pos.2 hK
    obtain ⟨D, hD0, hDl, hDR⟩ := hA.net.lift (Cyclic.Inv (A := A)) (Cyclic.cfg (A := A) S)
      (fun X Y => SeqStep T X Y) Allowed
      (fun M' t hinv hen hall => by
        obtain ⟨hact, hneg⟩ := hallowed t hall
        obtain ⟨hinv', hv, hnx⟩ := hA.step_of_fire hSdisj hinv t hen hneg
        exact ⟨hinv', Or.inr ⟨⟨t.1, false⟩, hact, hv, hnx⟩⟩)
      hdel (hA.inv_mark (hcons α (by omega)) _)
      (fun t ht => hmem t (MarkedGraph.Net.mem_of_mem_delFirst K σ t ht))
    set m := (MarkedGraph.Net.delFirst K σ).length with hm
    have hmβ : α + m < β := by omega
    have hD0' : D 0 = C α := by rw [hD0]; exact hcfgC α le_rfl hαβ _
    have hDm : D m = C β := by rw [hDl]; exact hcfgC β hαβ le_rfl _
    let C' : ℕ → Finset (Lit n) := fun k =>
      if k ≤ α then C k else if k ≤ α + m then D (k - α) else if k ≤ β then C β else C k
    have hseq : IsSeq T C' ss.length := by
      intro k hk
      by_cases h1 : k < α
      · simp only [C', show k ≤ α by omega, show k + 1 ≤ α by omega, ite_true]
        exact horig k hk
      by_cases h2 : k < α + m
      · have e1 : C' k = D (k - α) := by
          by_cases hka : k = α
          · simp only [C', hka, le_refl, ite_true]; rw [Nat.sub_self, hD0']
          · simp only [C', show ¬ k ≤ α by omega, show k ≤ α + m by omega, ite_false, ite_true]
        have e2 : C' (k + 1) = D (k - α + 1) := by
          simp only [C', show ¬ k + 1 ≤ α by omega, show k + 1 ≤ α + m by omega, ite_false,
            ite_true]
          congr 1; omega
        rw [e1, e2]
        exact hDR (k - α) (by omega)
      by_cases h3 : k < β
      · have e1 : C' k = C β := by
          by_cases hkm : k = α + m
          · by_cases hka : k = α
            · simp only [C', hka, le_refl, ite_true]
              have : m = 0 := by omega
              rw [← hD0', ← hDm, this]
            · simp only [C', show ¬ k ≤ α by omega, show k ≤ α + m by omega, ite_false,
                ite_true]
              rw [show k - α = m by omega, hDm]
          · simp only [C', show ¬ k ≤ α by omega, show ¬ k ≤ α + m by omega,
              show k ≤ β by omega, ite_false, ite_true]
        have e2 : C' (k + 1) = C β := by
          simp only [C', show ¬ k + 1 ≤ α by omega, show ¬ k + 1 ≤ α + m by omega,
            show k + 1 ≤ β by omega, ite_false, ite_true]
        rw [e1, e2]; left; rfl
      · have e1 : C' k = C k := by
          by_cases hkb : k = β
          · subst hkb
            by_cases hka : k = α
            · simp only [C', hka, le_refl, ite_true]
            · simp only [C', show ¬ k ≤ α by omega, show ¬ k ≤ α + m by omega, le_refl,
                ite_false, ite_true]
          · simp only [C', show ¬ k ≤ α by omega, show ¬ k ≤ α + m by omega,
              show ¬ k ≤ β by omega, ite_false]
        have e2 : C' (k + 1) = C (k + 1) := by
          simp only [C', show ¬ k + 1 ≤ α by omega, show ¬ k + 1 ≤ α + m by omega,
            show ¬ k + 1 ≤ β by omega, ite_false]
        rw [e1, e2]; exact horig k hk
    have h0 : ↑(C' 0) ⊆ lits T.init := by
      simp only [C', Nat.zero_le, ite_true]; exact hstart
    have hL : C' ss.length = T.goal := by
      by_cases hLα : ss.length ≤ α
      · have : α = ss.length := by omega
        have : β = α := by omega
        omega
      · by_cases hLb : ss.length = β
        · simp only [C']
          rw [if_neg hLα, if_neg (by omega), if_pos (by omega), ← hLb]; exact hgoal
        · simp only [C', hLα, ite_false, show ¬ ss.length ≤ α + m by omega,
            show ¬ ss.length ≤ β by omega]
          exact hgoal
    have hst : C' (α + m + 1) = C' (α + m) := by
      have e2 : C' (α + m + 1) = C β := by
        simp only [C', show ¬ α + m + 1 ≤ α by omega, show ¬ α + m + 1 ≤ α + m by omega,
          show α + m + 1 ≤ β by omega, ite_false, ite_true]
      have e1 : C' (α + m) = C β := by
        by_cases hm0 : m = 0
        · simp only [C', hm0, Nat.add_zero, le_refl, ite_true]
          rw [← hD0', ← hDm, hm0]
        · simp only [C', show ¬ α + m ≤ α by omega, le_refl, ite_false, ite_true]
          rw [show α + m - α = m by omega, hDm]
      rw [e1, e2]
    have := h.le_cost hseq h0 hL
    have := cost_lt_of_stutter (C := C') (by omega : α + m < ss.length) hst
    omega
  have hsafe : ∀ k p, M k p ≤ 1 := by
    intro k ⟨⟨kind, l⟩, hp⟩
    cases kind <;> simp only [M, Cyclic.mark] <;> split_ifs <;> simp
  have hcount := hA.net.count_lt_of_no_round hσ hround (hsafe α) (hsafe β)
  have hcard : Fintype.card (Tr A) = A.card := Fintype.card_coe A
  rw [← hlen, MarkedGraph.Net.length_eq_sum_count]
  calc _ ≤ ∑ _t : Tr A, A.card :=
        Finset.sum_le_sum (fun t _ => by have := hcount t; omega)
    _ = A.card * A.card := by simp [hcard]

end STRIPS.OneOne
