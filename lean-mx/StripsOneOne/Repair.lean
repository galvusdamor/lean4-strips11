import StripsOneOne.Core

/-!
# Repairs of core windows (HANDOFF.md §30, proof plan for NoCore)

A core window is repaired by one of three exchanges, depending on how the visitor `W` of the
crossed literal enters it:
* **re-sourcing** (`resource`): a split `w → e` is replaced by the split `z → e` from another
  occupied literal `z`.  The configurations do not change, so the run stays valid and neither its
  length nor its token-time changes; only the renaming moves from the token on `w` to the token
  on `z`.
* the clone lemma (`clone_one`), and
* relocation (Φ drops).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

lemma conf_append_left (P : Finset (Lit n)) :
    ∀ (l₁ l₂ : List (Step n)) (k : ℕ), k ≤ l₁.length → conf P (l₁ ++ l₂) k = conf P l₁ k
  | [], _, k, hk => by simp at hk; subst hk; simp
  | st :: l₁, l₂, k, hk => by
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, conf]
      exact conf_append_left _ l₁ l₂ k (by simpa using hk)

/-- **Re-sourcing.**  Replacing the parent of a split by any other occupied literal with an action
onto the same effect keeps the run valid, its length and its token-time. -/
theorem resource {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P₀ ss Q)
    {s : ℕ} (hs : s < ss.length) (hsp : ss[s].split = true) {z : Lit n}
    (hz : z ∈ conf P₀ ss s) (hact : (⟨z, ss[s].act.eff⟩ : Act n) ∈ T.acts) :
    TGRun T P₀ (ss.set s ⟨⟨z, ss[s].act.eff⟩, true⟩) Q ∧
      phi P₀ (ss.set s ⟨⟨z, ss[s].act.eff⟩, true⟩) = phi P₀ ss := by
  set st' : Step n := ⟨⟨z, ss[s].act.eff⟩, true⟩ with hst'
  have hdec : ss = ss.take s ++ ss[s] :: ss.drop (s + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hset : ss.set s st' = ss.take s ++ st' :: ss.drop (s + 1) :=
    by rw [List.set_eq_take_append_cons_drop, ite_eq_left hs]
  have h' := h
  rw [hdec] at h'
  obtain ⟨R, h1, h2⟩ := tgRun_append.1 h'
  cases h2 with
  | cons hact0 hval hrest =>
    have hR : conf P₀ ss s = R := by
      conv_lhs => rw [hdec]
      rw [conf_append_left _ _ _ _ (by simp; omega)]
      have := conf_length h1
      rwa [show (ss.take s).length = s by simp; omega] at this
    rw [hR] at hz
    -- the new step is valid and leads to the same configuration
    have hb : ∀ P, ss[s].base P = P := fun P => Step.base_of_split _ hsp P
    have hb' : ∀ P, st'.base P = P := fun P => Step.base_of_split st' rfl P
    have hval' : st'.Valid R := ⟨hz, by
      have := hval.2; rw [hb] at this; rw [hb']; exact this⟩
    have hnext : st'.next R = ss[s].next R := by
      unfold Step.next; rw [hb', hb]
    have hrun' : TGRun T P₀ (ss.set s st') Q := by
      rw [hset]
      exact tgRun_append.2 ⟨R, h1, .cons hact hval' (hnext ▸ hrest)⟩
    refine ⟨hrun', ?_⟩
    rw [hset, phi_append h1, phi_cons, hnext]
    conv_rhs => rw [hdec]
    rw [phi_append h1, phi_cons]

/-- **Relocation.**  A token `W` sits on `w` from its birth `a` (initial, or the renamed copy that
stays on the precondition of the split at `a - 1`) until its first move `τ : w → x̂`, and nothing
departs from `w` in between.  If another token sits on `z` with an action `z → x̂` at time `τ`, then
`W` can be created at `τ` by the split `z → x̂` instead: the run keeps its length and its token-time
drops. -/
theorem relocate {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (hsol : IsTGSolution T P₀ ss) {a τ : ℕ} (haτ : a ≤ τ) (hτ : τ < ss.length) {w z : Lit n}
    (hbirth : (a = 0 ∧ w ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.pre = w))
    (hwait : ∀ t (ht : t < ss.length), a ≤ t → t < τ → ss[t].act.pre ≠ w)
    (hτm : ss[τ].split = false) (hτw : ss[τ].act.pre = w)
    (hz : z ∈ conf P₀ ss τ) (hzw : z ≠ w) (hact : (⟨z, ss[τ].act.eff⟩ : Act n) ∈ T.acts) :
    ∃ P' ss', IsTGSolution T P' ss' ∧ ss'.length = ss.length ∧ phi P' ss' < phi P₀ ss := by
  classical
  have hrun := hsol.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hC0 : C 0 = P₀ := by simp [C]
  -- W stays on w from a to τ
  have hbase : w ∈ C a := by
    rcases hbirth with ⟨ha0, hp⟩ | ⟨s, hs, hsa, hspl, hpre⟩
    · rw [ha0, hC0]; exact hp
    · rw [hsa, hsucc s hs, Step.next, Step.base_of_split _ hspl, ← hpre]
      exact Finset.mem_insert_of_mem (hval s hs).2.1
  have hmem : ∀ t, a ≤ t → t ≤ τ → w ∈ C t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; exact hbase
    | succ t ht ih =>
      intro h2
      rw [hsucc t (by omega)]
      exact Finset.mem_insert_of_mem
        (ss[t].mem_base_of_ne (Ne.symm (hwait t (by omega) ht (by omega))) (ih (by omega)))
  have hother : ∀ t (ht : t < L), a ≤ t → t < τ →
      ss[t].Valid ((C t).erase w) ∧ ss[t].next ((C t).erase w) = (C (t + 1)).erase w := by
    intro t ht h1 h2
    have hv := (hval t ht).2
    have hpre := hwait t ht h1 h2
    have hne : w ≠ ss[t].act.eff := by
      intro h'
      exact hv.2 w (ss[t].mem_base_of_ne (Ne.symm hpre) (hmem t h1 h2.le)) (by rw [h'])
    refine ⟨Step.valid_erase hv (Ne.symm hpre), ?_⟩
    rw [Step.next_erase _ _ hne, hsucc t ht]
  -- the new configurations and steps
  let D : ℕ → Finset (Lit n) := fun t => if t < a then C t else if t ≤ τ then (C t).erase w else C t
  let g : ℕ → Step n := fun t => (ss[t]?).getD ss[τ]
  have hg : ∀ t (ht : t < L), g t = ss[t] := fun t ht => by
    simp only [g, List.getElem?_eq_getElem (show t < ss.length from ht), Option.getD_some]
  let f : ℕ → Step n := fun t =>
    if t + 1 = a then ⟨(g t).act, false⟩ else if t = τ then ⟨⟨z, ss[τ].act.eff⟩, true⟩ else g t
  have hstep : ∀ t < L, (f t).act ∈ T.acts ∧ (f t).Valid (D t) ∧ (f t).next (D t) = D (t + 1) := by
    intro t ht
    rcases Nat.lt_or_ge (t + 1) a with h1 | h1
    · -- before the birth
      have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_left h1
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · -- the birth split of a renamed copy becomes a move
      rcases hbirth with ⟨ha0, _⟩ | ⟨s, hs, hsa, hspl, hpre⟩
      · omega
      obtain rfl : t = s := by omega
      have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = (C (t + 1)).erase w := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hf : f t = ⟨ss[t].act, false⟩ := by
        simp only [f]; rw [ite_eq_left h1.symm, hg t ht]
      rw [hD, hD', hf]
      have hv := (hval t ht).2
      have hb : ss[t].base (C t) = C t := Step.base_of_split _ hspl _
      have hfree := hv.2
      rw [hb] at hfree
      have hpC : ss[t].act.pre ∈ C t := hv.1
      have hne : ss[t].act.eff ≠ ss[t].act.pre := fun h' => hfree _ hpC (by rw [h'])
      refine ⟨(hval t ht).1, ⟨hpC, ?_⟩, ?_⟩
      · rw [Step.base_of_move _ rfl]; exact Step.free_erase hfree _
      · rw [hsucc t ht]
        simp only [Step.next]
        rw [hb, Step.base_of_move _ rfl, ← hpre]
        exact (Finset.erase_insert_of_ne hne).symm
    rcases Nat.lt_or_ge t τ with h2 | h2
    · -- W's waiting time: W is absent
      have hD : D t = (C t).erase w := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase w := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hg t ht]
      rw [hD, hD', hf]
      obtain ⟨hv, hn⟩ := hother t ht (by omega) h2
      exact ⟨(hval t ht).1, hv, hn⟩
    rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · -- at τ: the split z → x̂ creates W
      subst h2
      have hD : D τ = (C τ).erase w := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
      have hD' : D (τ + 1) = C (τ + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hf : f τ = ⟨⟨z, ss[τ].act.eff⟩, true⟩ := by
        simp only [f]; rw [ite_eq_right (by omega)]; simp
      rw [hD, hD', hf]
      have hv := (hval τ hτ).2.2
      rw [Step.base_of_move _ hτm, hτw] at hv
      refine ⟨hact, ⟨Finset.mem_erase.2 ⟨hzw, hz⟩, ?_⟩, ?_⟩
      · rw [Step.base_of_split _ rfl]; exact hv
      · rw [hsucc τ hτ, Step.next, Step.next, Step.base_of_split _ rfl, Step.base_of_move _ hτm, hτw]
    · -- after τ
      have hD : D t = C t := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
  obtain ⟨hrun', hconf'⟩ := run_of_fun L D f hstep
  have hDL : D L = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C] using conf_length hrun
  have hD0 : D 0 ⊆ P₀ := by
    rw [← hC0]; simp only [D]; split_ifs
    · exact le_rfl
    · exact Finset.erase_subset _ _
    · exact le_rfl
  rw [hDL] at hrun'
  refine ⟨D 0, (List.range L).map f,
    ⟨fun l hl => hsol.1 (hD0 (Finset.mem_coe.1 hl)), hrun'⟩, by simp, ?_⟩
  unfold phi
  rw [List.length_map, List.length_range]
  apply Finset.sum_lt_sum
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [hconf' t ht.le]
    show (D t).card ≤ (C t).card
    simp only [D]
    split_ifs
    · exact le_rfl
    · exact Finset.card_erase_le
    · exact le_rfl
  · refine ⟨τ, Finset.mem_range.2 hτ, ?_⟩
    rw [hconf' τ hτ.le]
    show (D τ).card < (C τ).card
    have : D τ = (C τ).erase w := by
      simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
    rw [this]
    exact Finset.card_erase_lt_of_mem (hmem τ haτ le_rfl)

/-- Relocation contradicts Φ-minimality. -/
theorem PhiMin.not_relocatable {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : PhiMin T P₀ ss) {a τ : ℕ} (haτ : a ≤ τ) (hτ : τ < ss.length) {w z : Lit n}
    (hbirth : (a = 0 ∧ w ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.pre = w))
    (hwait : ∀ t (ht : t < ss.length), a ≤ t → t < τ → ss[t].act.pre ≠ w)
    (hτm : ss[τ].split = false) (hτw : ss[τ].act.pre = w)
    (hz : z ∈ conf P₀ ss τ) (hzw : z ≠ w) (hact : (⟨z, ss[τ].act.eff⟩ : Act n) ∈ T.acts) :
    False := by
  obtain ⟨P', ss', hsol', hlen, hphi⟩ :=
    relocate h.1.1 haτ hτ hbirth hwait hτm hτw hz hzw hact
  have hsh : IsShortest T P' ss' := ⟨hsol', fun P'' s'' h'' => by rw [hlen]; exact h.1.2 _ _ h''⟩
  have := h.2 _ _ hsh
  omega

end STRIPS.OneOne
