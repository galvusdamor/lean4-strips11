import StripsOneOne.DelayCausal

/-!
# Split relocation (HANDOFF.md §30)

A split at step `s` from `w` leaves a token on `w` that waits there, unused, until its first move at
step `c₁` from `w` to `x`.  If at that time another token sits on `z` and `z → x` is an action, the
waiting copy is unnecessary: turn the split at `s` into a move and create the token on `x` at `c₁`
by the split `z → x`.  The run has the same length and strictly smaller token-time
(`relocate_stay`).  So a Φ-minimal shortest solution has no relocatable staying copy
(`PhiMin.no_relocate`).  (For a new copy that waits, the same exchange shortens the run; that
case is `clone_one`.)
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- **Split relocation, staying copy.** -/
theorem relocate_stay {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (hsol : IsTGSolution T P₀ ss) {s c₁ : ℕ} (hsc : s < c₁) (hc₁ : c₁ < ss.length)
    {w x z : Lit n}
    (hs : (ss[s]'(by omega)).split = true ∧ (ss[s]'(by omega)).act.pre = w)
    (hwait : ∀ j (hj : j < ss.length), s < j → j < c₁ → ss[j].act.pre ≠ w)
    (hc : ss[c₁].split = false ∧ ss[c₁].act.pre = w ∧ ss[c₁].act.eff = x)
    (hz : z ∈ conf P₀ ss c₁) (hzw : z ≠ w) (hact : (⟨z, x⟩ : Act n) ∈ T.acts) :
    ∃ ss', IsTGSolution T P₀ ss' ∧ ss'.length = ss.length ∧ phi P₀ ss' < phi P₀ ss := by
  classical
  have hrun := hsol.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  -- w carries a token from s + 1 to c₁
  have hwC : ∀ t, s < t → t ≤ c₁ → w ∈ C t := by
    intro t h1 h2
    induction t with
    | zero => omega
    | succ t ih =>
      rw [hsucc t (by omega)]
      rcases Nat.eq_or_lt_of_le (show s ≤ t by omega) with heq | hlt
      · subst heq
        rw [Step.next, Step.base_of_split _ hs.1]
        exact Finset.mem_insert_of_mem (hs.2 ▸ (hval s (by omega)).2.1)
      · exact Finset.mem_insert_of_mem (ss[t].mem_base_of_ne (Ne.symm (hwait t (by omega) hlt (by omega)))
          (ih hlt (by omega)))
  let g : ℕ → Step n := fun t => if ht : t < L then ss[t] else ss[c₁]
  have hg : ∀ t (ht : t < L), g t = ss[t] := fun t ht => dite_eq_left ht
  let D : ℕ → Finset (Lit n) := fun t => if s < t ∧ t ≤ c₁ then (C t).erase w else C t
  let f : ℕ → Step n := fun t =>
    if t = s then ⟨ss[s].act, false⟩ else if t = c₁ then ⟨⟨z, x⟩, true⟩ else g t
  have hstep : ∀ t < L, (f t).act ∈ T.acts ∧ (f t).Valid (D t) ∧ (f t).next (D t) = D (t + 1) := by
    intro t ht
    rcases Nat.lt_or_ge t s with hts | hts
    · have hD : D t = C t := ite_eq_right (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_right (by omega)
      have hf : f t = ss[t] := by simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
    rcases Nat.eq_or_lt_of_le hts with hts' | hts
    · -- the split at s becomes a move
      have hst : t = s := hts'.symm
      subst hst
      have hD : D t = C t := ite_eq_right (by omega)
      have hD' : D (t + 1) = (C (t + 1)).erase w := ite_eq_left (by omega)
      have hf : f t = ⟨ss[t].act, false⟩ := ite_eq_left rfl
      obtain ⟨hact, hpre, hfree⟩ := hval t ht
      rw [Step.base_of_split _ hs.1] at hfree
      have hwt : w ∈ C t := hs.2 ▸ hpre
      have hne : ss[t].act.eff ≠ w := fun h' => hfree w hwt (by rw [h'])
      rw [hD, hD', hf, hsucc t ht]
      refine ⟨hact, ⟨hpre, ?_⟩, ?_⟩
      · rw [Step.base_of_move _ rfl]; exact Step.free_erase hfree _
      · rw [Step.next, Step.base_of_move _ rfl, Step.next, Step.base_of_split _ hs.1]
        show insert _ ((C t).erase ss[t].act.pre) = _
        rw [hs.2, Finset.erase_insert_of_ne hne]
    rcases Nat.lt_or_ge t c₁ with htc | htc
    · -- the copy is absent while it would wait
      have hD : D t = (C t).erase w := ite_eq_left (by omega)
      have hD' : D (t + 1) = (C (t + 1)).erase w := ite_eq_left (by omega)
      have hf : f t = ss[t] := by simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hg t ht]
      have hpre := hwait t ht hts htc
      have hv := (hval t ht).2
      have hne : w ≠ ss[t].act.eff := by
        intro h'
        exact hv.2 w (ss[t].mem_base_of_ne (Ne.symm hpre) (hwC t hts (by omega))) (by rw [h'])
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, Step.valid_erase hv (Ne.symm hpre), Step.next_erase _ _ hne⟩
    rcases Nat.eq_or_lt_of_le htc with htc' | htc
    · -- at c₁ the token on x is created by the split z → x
      have hct : t = c₁ := htc'.symm
      subst hct
      have hD : D t = (C t).erase w := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_right (by omega)
      have hf : f t = ⟨⟨z, x⟩, true⟩ := by simp only [f]; rw [ite_eq_right (by omega), ite_eq_left trivial]
      obtain ⟨-, -, hfree⟩ := hval t ht
      rw [Step.base_of_move _ hc.1, hc.2.1, hc.2.2] at hfree
      rw [hD, hD', hf]
      refine ⟨hact, ⟨Finset.mem_erase.2 ⟨hzw, hz⟩, ?_⟩, ?_⟩
      · rw [Step.base_of_split _ rfl]; exact hfree
      · rw [Step.next, Step.base_of_split _ rfl, hsucc t ht, Step.next, Step.base_of_move _ hc.1, hc.2.1, hc.2.2]
    · have hD : D t = C t := ite_eq_right (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_right (by omega)
      have hf : f t = ss[t] := by simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
  obtain ⟨hrun', hconf'⟩ := run_of_fun L D f hstep
  have hD0 : D 0 = P₀ := by simp only [D]; rw [ite_eq_right (by omega)]; simp [C]
  have hDL : D L = T.goal := by simp only [D]; rw [ite_eq_right (by omega)]; simpa [C] using conf_length hrun
  rw [hD0, hDL] at hrun'
  rw [hD0] at hconf'
  refine ⟨(List.range L).map f, ⟨hsol.1, hrun'⟩, by simp, ?_⟩
  unfold phi
  rw [List.length_map, List.length_range]
  apply Finset.sum_lt_sum
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [hconf' t ht.le]
    show (D t).card ≤ (C t).card
    simp only [D]
    split_ifs
    · exact Finset.card_erase_le
    · exact le_refl _
  · refine ⟨s + 1, Finset.mem_range.2 (by omega), ?_⟩
    rw [hconf' (s + 1) (by omega)]
    show (D (s + 1)).card < (C (s + 1)).card
    have hD' : D (s + 1) = (C (s + 1)).erase w := ite_eq_left (by omega)
    rw [hD']
    exact Finset.card_erase_lt_of_mem (hwC (s + 1) (by omega) (by omega))

/-- A Φ-minimal shortest solution has no relocatable staying copy. -/
theorem PhiMin.no_relocate {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : PhiMin T P₀ ss) {s c₁ : ℕ} (hsc : s < c₁) (hc₁ : c₁ < ss.length) {w x z : Lit n}
    (hs : (ss[s]'(by omega)).split = true ∧ (ss[s]'(by omega)).act.pre = w)
    (hwait : ∀ j (hj : j < ss.length), s < j → j < c₁ → ss[j].act.pre ≠ w)
    (hc : ss[c₁].split = false ∧ ss[c₁].act.pre = w ∧ ss[c₁].act.eff = x)
    (hz : z ∈ conf P₀ ss c₁) (hzw : z ≠ w) (hact : (⟨z, x⟩ : Act n) ∈ T.acts) : False := by
  obtain ⟨ss', hsol', hlen, hlt⟩ := relocate_stay h.1.1 hsc hc₁ hs hwait hc hz hzw hact
  have hs' : IsShortest T P₀ ss' := ⟨hsol', fun P' s' hs'' => by rw [hlen]; exact h.1.2 P' s' hs''⟩
  have := h.2 P₀ ss' hs'
  omega

end STRIPS.OneOne
