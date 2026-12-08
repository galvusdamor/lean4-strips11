import StripsOneOne.TGDom

/-!
# The freeze lemma for the token game (PLAN.md WP5c)

The token-game analogue of `MX.freeze` (`MXFreeze.lean`), stated on literals so that anonymous
tokens need no names.  Take times `t₁ ≤ t₂` of a shortest solution and let `D` be the set of
literals occupied at exactly one of the two times (the symmetric difference of the
configurations).  Suppose that no step in between is a split and that no step crosses between `D`
and its complement (its precondition lies in `D` iff its effect does).

**`freeze_tg`**: then every step in between has its precondition in `D`.  The steps outside `D` are
redundant: the sequence that keeps the literals occupied at both times (`A`) frozen and follows the
run on `D` is valid (a move inside `D` stays a move, a step outside `D` becomes a stutter), and it
has the same end points.  So the tokens that occupy the same literals at both times are idle,
provided the others only move among the literals of `D`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- **Freeze lemma (TG).** -/
theorem freeze_tg {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ ss.length)
    (hns : ∀ t (ht : t < ss.length), t₁ ≤ t → t < t₂ → ss[t].split = false)
    (hcross : ∀ t (ht : t < ss.length), t₁ ≤ t → t < t₂ →
      (ss[t].act.pre ∈ symmDiff (conf P₀ ss t₁) (conf P₀ ss t₂) ↔
        ss[t].act.eff ∈ symmDiff (conf P₀ ss t₁) (conf P₀ ss t₂)))
    {t : ℕ} (ht : t < ss.length) (h1t : t₁ ≤ t) (ht2 : t < t₂) :
    ss[t].act.pre ∈ symmDiff (conf P₀ ss t₁) (conf P₀ ss t₂) := by
  classical
  by_contra hout
  have hrun := h.1.2
  set C := conf P₀ ss with hC
  set D := symmDiff (C t₁) (C t₂) with hD
  set A := C t₁ ∩ C t₂ with hA
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hAD : ∀ x, x ∈ A → x ∉ D := by
    intro x hx hxD
    rw [hD, Finset.mem_symmDiff] at hxD
    rw [hA, Finset.mem_inter] at hx
    rcases hxD with ⟨_, h'⟩ | ⟨_, h'⟩ <;> tauto
  -- the frozen sequence
  set C' : ℕ → Finset (Lit n) := fun u => if t₁ ≤ u ∧ u ≤ t₂ then A ∪ (C u ∩ D) else C u with hC'
  have hend₁ : A ∪ (C t₁ ∩ D) = C t₁ := by
    ext x; simp only [hA, hD, Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]; tauto
  have hend₂ : A ∪ (C t₂ ∩ D) = C t₂ := by
    ext x; simp only [hA, hD, Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]; tauto
  have hC'out : ∀ u, ¬ (t₁ < u ∧ u < t₂) → C' u = C u := by
    intro u hu
    simp only [hC']
    split_ifs with hin
    · rcases Nat.eq_or_lt_of_le hin.1 with e | e
      · subst e; exact hend₁
      · have : u = t₂ := by omega
        subst this; exact hend₂
    · rfl
  -- inside the window every transition is a move inside `D` or a stutter
  have hstep : ∀ u (hu : u < ss.length), t₁ ≤ u → u < t₂ →
      (ss[u].act.pre ∉ D ∧ C' (u + 1) = C' u) ∨
      (ss[u].act.pre ∈ D ∧ ss[u].act.eff ∈ D ∧ ss[u].Valid (C' u) ∧ C' (u + 1) = ss[u].next (C' u)) := by
    intro u hu hu1 hu2
    obtain ⟨hact, hval⟩ := valid_conf hrun u hu
    have hsplit := hns u hu hu1 hu2
    have hsucc : C (u + 1) = insert ss[u].act.eff ((C u).erase ss[u].act.pre) := by
      rw [hC, conf_succ P₀ ss u hu, Step.next, Step.base_of_move _ hsplit]
    have hin : t₁ ≤ u ∧ u ≤ t₂ := ⟨hu1, by omega⟩
    have hin' : t₁ ≤ u + 1 ∧ u + 1 ≤ t₂ := ⟨by omega, by omega⟩
    have eC' : C' u = A ∪ (C u ∩ D) := by simp only [hC', hin, and_self, ite_true]
    have eC'' : C' (u + 1) = A ∪ (C (u + 1) ∩ D) := by simp only [hC', hin', and_self, ite_true]
    by_cases hp : ss[u].act.pre ∈ D
    · right
      have he : ss[u].act.eff ∈ D := (hcross u hu hu1 hu2).1 hp
      have hpA : ss[u].act.pre ∉ A := fun hx => hAD _ hx hp
      have heA : ss[u].act.eff ∉ A := fun hx => hAD _ hx he
      have hnext : C' (u + 1) = insert ss[u].act.eff ((C' u).erase ss[u].act.pre) := by
        rw [eC'', eC', hsucc]
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (hx | ⟨hx | ⟨hx1, hx2⟩, hxD⟩)
          · right; exact ⟨fun e => hpA (e ▸ hx), Or.inl hx⟩
          · left; exact hx
          · right; exact ⟨hx1, Or.inr ⟨hx2, hxD⟩⟩
        · rintro (hx | ⟨hx1, hx | ⟨hx2, hxD⟩⟩)
          · right; exact ⟨Or.inl hx, hx ▸ he⟩
          · left; exact hx
          · right; exact ⟨Or.inr ⟨hx1, hx2⟩, hxD⟩
      refine ⟨hp, he, ⟨?_, ?_⟩, ?_⟩
      · rw [eC']; exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hval.1, hp⟩)
      · intro x hx hxv
        rw [Step.base_of_move _ hsplit, eC'] at hx
        obtain ⟨hxp, hx⟩ := Finset.mem_erase.1 hx
        rcases Finset.mem_union.1 hx with hxA | hxCD
        · -- a frozen literal on the variable of the effect: impossible by consistency
          rw [hA, Finset.mem_inter] at hxA
          rw [hD, Finset.mem_symmDiff] at he
          rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · exact he2 (by
              have := (hcons t₁ (by omega)) x hxA.1 _ he1 hxv
              rw [← this]; exact hxA.2)
          · exact he2 (by
              have := (hcons t₂ h2) x hxA.2 _ he1 hxv
              rw [← this]; exact hxA.1)
        · have hfree := hval.2
          rw [Step.base_of_move _ hsplit] at hfree
          exact hfree x (Finset.mem_erase.2 ⟨hxp, (Finset.mem_inter.1 hxCD).1⟩) hxv
      · rw [hnext, Step.next, Step.base_of_move _ hsplit]
    · left
      have he : ss[u].act.eff ∉ D := fun he => hp ((hcross u hu hu1 hu2).2 he)
      refine ⟨hp, ?_⟩
      rw [eC'', eC', hsucc]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (hx | ⟨hx | ⟨_, hx⟩, hxD⟩)
        · left; exact hx
        · exact absurd (hx ▸ hxD) he
        · right; exact ⟨hx, hxD⟩
      · rintro (hx | ⟨hx, hxD⟩)
        · left; exact hx
        · right; exact ⟨Or.inr ⟨fun e => hp (e ▸ hxD), hx⟩, hxD⟩
  -- the frozen sequence is a sequence of the task
  have hseq : IsSeq T C' ss.length := by
    intro u hu
    by_cases hw : t₁ ≤ u ∧ u < t₂
    · rcases hstep u hu hw.1 hw.2 with ⟨_, he⟩ | ⟨_, _, hv, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨ss[u], (valid_conf hrun u hu).1, hv, he⟩
    · rw [hC'out u (by omega), hC'out (u + 1) (by omega)]
      rw [hC, conf_succ P₀ ss u hu]
      obtain ⟨hact, hval⟩ := valid_conf hrun u hu
      exact Or.inr ⟨ss[u], hact, hval, rfl⟩
  -- it is cheaper: the step at `t` became a stutter
  have hcost : cost C' ss.length < ss.length := by
    have hst : C' (t + 1) = C' t := by
      rcases hstep t ht h1t ht2 with ⟨_, he⟩ | ⟨hp, _⟩
      · exact he
      · exact absurd hp hout
    exact cost_lt_of_stutter ht hst
  have h0 : C' 0 = P₀ := by rw [hC'out 0 (by omega)]; simp [hC]
  have hL : C' ss.length = T.goal := by
    rw [hC'out ss.length (by omega), hC, conf_length hrun]
  have := h.le_cost hseq (by rw [h0]; exact h.1.1) hL
  omega

end STRIPS.OneOne
