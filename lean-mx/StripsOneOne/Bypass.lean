import StripsOneOne.Delay

/-!
# The Bypass lemma (HANDOFF.md §28b)

A token `X` leaves `p` at step `k₁`, walks, comes back to `p` and leaves it at step `k₂` towards
`e`.  Its position is described by a function `pos` on `(k₁, k₂]`: every step strictly between
`k₁` and `k₂` is either a move of `X` (from `pos t` to `pos (t+1)`) or another step that does not
start from `X`'s literal.  Suppose the steps strictly between `k₁` and `k₂` split at `s` into a part
that avoids the variable of `p` (before `s`) and a part that avoids the variable of `e` (from `s`
on).  Then `X` could have stayed on `p` during the first part, gone to `e` at `s`, and the run is
not shortest (`bypass`).

In HANDOFF §28b the split point comes from a step-aside window: the first part is the set of
events of the window that are not causally above the crossing `c` of `var p`, the second part is
the rest.  The lemma then says that the freeing `v₂` of `var e` must be causally above `c`.  As for
the Delay lemma, the re-interleaving is done on paper and the lemma is stated for the
re-interleaved run.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- After a move, removing the token from the effect gives back the configuration without the
token on the precondition. -/
lemma Step.next_erase_eff {st : Step n} {P : Finset (Lit n)} (hv : st.Valid P)
    (hs : st.split = false) : (st.next P).erase st.act.eff = P.erase st.act.pre := by
  have hb := st.base_of_move hs P
  rw [Step.next, Finset.erase_insert (Step.eff_notMem_base hv), hb]

/-- **Bypass lemma.**  See the module docstring. -/
theorem bypass {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {k₁ s k₂ : ℕ} (hks : k₁ < s) (hsk : s ≤ k₂) (hk₂ : k₂ < ss.length)
    {p e : Lit n} (pos : ℕ → Lit n)
    (hk₁ : (ss[k₁]'(by omega)).split = false ∧ (ss[k₁]'(by omega)).act.pre = p ∧
      (ss[k₁]'(by omega)).act.eff = pos (k₁ + 1))
    (hb : (pos (k₁ + 1)).var ≠ p.var)
    (hk₂' : ss[k₂].split = false ∧ ss[k₂].act.pre = p ∧ ss[k₂].act.eff = e)
    (hpos : pos k₂ = p)
    (hwalk : ∀ t (ht : t < ss.length), k₁ < t → t < k₂ →
      (ss[t].split = false ∧ ss[t].act.pre = pos t ∧ ss[t].act.eff = pos (t + 1)) ∨
      (pos (t + 1) = pos t ∧ ss[t].act.pre ≠ pos t))
    (hA : ∀ t (ht : t < ss.length), k₁ < t → t < s → ss[t].Avoids p.var)
    (hB : ∀ t (ht : t < ss.length), s ≤ t → t < k₂ → ss[t].Avoids e.var) : False := by
  classical
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  -- X's literal is in the configuration
  have hmem : ∀ t, k₁ < t → t ≤ k₂ → pos t ∈ C t := by
    intro t h1 h2
    induction t with
    | zero => omega
    | succ t ih =>
      rw [hsucc t (by omega)]
      by_cases htk : t = k₁
      · subst htk
        rw [← hk₁.2.2]; exact Finset.mem_insert_self _ _
      · rcases hwalk t (by omega) (by omega) (by omega) with hx | ho
        · rw [← hx.2.2]; exact Finset.mem_insert_self _ _
        · rw [ho.1]
          exact Finset.mem_insert_of_mem (ss[t].mem_base_of_ne (Ne.symm ho.2) (ih (by omega) (by omega)))
  -- a move of X does not change the configuration without X
  have hXer : ∀ t (ht : t < L), ss[t].split = false → ss[t].act.pre = pos t →
      ss[t].act.eff = pos (t + 1) → (C (t + 1)).erase (pos (t + 1)) = (C t).erase (pos t) := by
    intro t ht h1 h2 h3
    rw [hsucc t ht, ← h3, Step.next_erase_eff (hval t ht).2 h1, h2]
  -- before s: X stays off var p, and nothing else is on var p
  have hI : ∀ t, k₁ < t → t ≤ s → (pos t).var ≠ p.var ∧ Free ((C t).erase (pos t)) p.var := by
    intro t h1 h2
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases htk : t = k₁
      · subst htk
        refine ⟨hb, ?_⟩
        rw [erase_k₁ hrun (by omega) hk₁]
        intro l hl hlv
        obtain ⟨hlp, hl⟩ := Finset.mem_erase.1 hl
        have hpC : p ∈ C t := hk₁.2.1 ▸ (hval t (by omega)).2.1
        exact hlp (hcons t (by omega) l hl p hpC hlv)
      · have ih' := ih (by omega) (by omega)
        have hav := hA t (by omega) (by omega) (by omega)
        rcases hwalk t (by omega) (by omega) (by omega) with hx | ho
        · refine ⟨?_, ?_⟩
          · rw [← hx.2.2]; exact hav.2
          · rw [hXer t (by omega) hx.1 hx.2.1 hx.2.2]; exact ih'.2
        · refine ⟨ho.1 ▸ ih'.1, fun l hl hlv => ?_⟩
          rw [ho.1, hsucc t (by omega)] at hl
          obtain ⟨hlx, hl⟩ := Finset.mem_erase.1 hl
          rcases Finset.mem_insert.1 hl with h' | hl
          · rw [h'] at hlv; exact hav.2 hlv
          · exact ih'.2 l (Finset.mem_erase.2 ⟨hlx, Step.base_subset _ _ hl⟩) hlv
  -- from s on: nothing but possibly X is on var e
  have hJ : ∀ i, i ≤ k₂ - s → Free ((C (k₂ - i)).erase (pos (k₂ - i))) e.var := by
    intro i hi
    induction i with
    | zero =>
      have hv := (hval k₂ hk₂).2.2
      rw [Step.base_of_move _ hk₂'.1, hk₂'.2.1, hk₂'.2.2] at hv
      simpa [hpos] using hv
    | succ i ih =>
      have ih' := ih (by omega)
      set t := k₂ - (i + 1) with ht
      have htt : k₂ - i = t + 1 := by omega
      rw [htt] at ih'
      have hav := hB t (by omega) (by omega) (by omega)
      rcases hwalk t (by omega) (by omega) (by omega) with hx | ho
      · rw [← hXer t (by omega) hx.1 hx.2.1 hx.2.2]; exact ih'
      · intro l hl hlv
        obtain ⟨hlx, hl⟩ := Finset.mem_erase.1 hl
        have hlpre : l ≠ ss[t].act.pre := fun h' => hav.1 (h' ▸ hlv)
        have : l ∈ (C (t + 1)).erase (pos (t + 1)) := by
          rw [ho.1, hsucc t (by omega)]
          exact Finset.mem_erase.2 ⟨hlx, Finset.mem_insert_of_mem (ss[t].mem_base_of_ne hlpre hl)⟩
        exact ih' l this hlv
  have hJ' : ∀ t, s ≤ t → t ≤ k₂ → Free ((C t).erase (pos t)) e.var := by
    intro t h1 h2
    have := hJ (k₂ - t) (by omega)
    rwa [show k₂ - (k₂ - t) = t by omega] at this
  -- the return of X: some move of X between s and k₂
  let g : ℕ → Step n := fun t => if ht : t < L then ss[t] else ss[k₂]
  have hg : ∀ t (ht : t < L), g t = ss[t] := fun t ht => dite_eq_left ht
  let isX : ℕ → Prop := fun t =>
    (g t).split = false ∧ (g t).act.pre = pos t ∧ (g t).act.eff = pos (t + 1)
  obtain ⟨r, hr1, hr2, hrX⟩ : ∃ r, s ≤ r ∧ r < k₂ ∧ isX r := by
    by_contra hno
    push Not at hno
    have hconst : ∀ t, s ≤ t → t ≤ k₂ → pos t = pos s := by
      intro t h1 h2
      induction t with
      | zero => obtain rfl : s = 0 := by omega
                rfl
      | succ t ih =>
        rcases Nat.eq_or_lt_of_le h1 with heq | hlt
        · rw [heq]
        · have hnX := hno t (by omega) (by omega)
          rcases hwalk t (by omega) (by omega) (by omega) with hx | ho
          · exact absurd (by simp only [isX, hg t (by omega)]; exact hx) hnX
          · rw [ho.1]; exact ih (by omega) (by omega)
    have := (hI s hks le_rfl).1
    rw [← hconst k₂ hsk le_rfl, hpos] at this
    exact this rfl
  -- the new sequence, of length L + 1
  let D : ℕ → Finset (Lit n) := fun t =>
    if t ≤ k₁ then C t else if t ≤ s then insert p ((C t).erase (pos t))
    else if t ≤ k₂ + 1 then insert e ((C (t - 1)).erase (pos (t - 1))) else C (t - 1)
  -- another step commutes with putting X elsewhere
  have hother : ∀ t (ht : t < L) (z : Lit n), pos (t + 1) = pos t → ss[t].act.pre ≠ pos t →
      z ≠ ss[t].act.pre → z.var ≠ ss[t].act.eff.var → k₁ < t → t ≤ k₂ →
      ss[t].Valid (insert z ((C t).erase (pos t))) ∧
        ss[t].next (insert z ((C t).erase (pos t))) = insert z ((C (t + 1)).erase (pos (t + 1))) := by
    intro t ht z hp hpre hz hzv h1 h2
    have hv := (hval t ht).2
    have hposC := hmem t h1 h2
    have hne : pos t ≠ ss[t].act.eff := by
      intro h'
      exact hv.2 (pos t) (ss[t].mem_base_of_ne (Ne.symm hpre) hposC) (by rw [h'])
    refine ⟨Step.valid_insert (Step.valid_erase hv (Ne.symm hpre)) hz hzv, ?_⟩
    rw [Step.next_insert _ _ hz, Step.next_erase _ _ hne, hp, hsucc t ht]
  have hseq : IsSeq T D (L + 1) := by
    intro t ht
    rcases Nat.lt_or_ge t k₁ with htk | htk
    · -- before k₁
      have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_left (by omega)
      rw [hD, hD', hsucc t (by omega)]
      exact Or.inr ⟨ss[t], (hval t (by omega)).1, (hval t (by omega)).2, rfl⟩
    rcases Nat.eq_or_lt_of_le htk with htk' | htk
    · -- k₁ becomes a stutter: X stays on p
      obtain rfl : t = k₁ := htk'.symm
      left
      have hD : D t = C t := ite_eq_left le_rfl
      have hD' : D (t + 1) = insert p ((C (t + 1)).erase (pos (t + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hpC : p ∈ C t := hk₁.2.1 ▸ (hval t (by omega)).2.1
      rw [hD, hD', erase_k₁ hrun (by omega) hk₁, Finset.insert_erase hpC]
    rcases Nat.lt_or_ge t s with hts | hts
    · -- before s: X on p
      have hD : D t = insert p ((C t).erase (pos t)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = insert p ((C (t + 1)).erase (pos (t + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD']
      rcases hwalk t (by omega) htk (by omega) with hx | ho
      · left; rw [hXer t (by omega) hx.1 hx.2.1 hx.2.2]
      · right
        have hav := hA t (by omega) htk hts
        obtain ⟨hv, hn⟩ := hother t (by omega) p ho.1 ho.2 (fun h' => hav.1 (h' ▸ rfl))
          (fun h' => hav.2 h'.symm) htk (by omega)
        exact ⟨ss[t], (hval t (by omega)).1, hv, hn.symm⟩
    rcases Nat.eq_or_lt_of_le hts with hts' | hts
    · -- at s: X goes from p to e
      obtain rfl : t = s := hts'.symm
      right
      have hD : D t = insert p ((C t).erase (pos t)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
      have hD' : D (t + 1) = insert e ((C t).erase (pos t)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      have hpX : p ∉ (C t).erase (pos t) := fun hm => (hI t hks le_rfl).2 p hm rfl
      refine ⟨⟨ss[k₂].act, false⟩, (hval k₂ hk₂).1, ⟨?_, ?_⟩, ?_⟩
      · rw [hD, hk₂'.2.1]; exact Finset.mem_insert_self _ _
      · rw [hD, Step.base_of_move _ rfl]
        show Free ((insert p ((C t).erase (pos t))).erase ss[k₂].act.pre) ss[k₂].act.eff.var
        rw [hk₂'.2.1, Finset.erase_insert hpX, hk₂'.2.2]
        exact hJ' t le_rfl hsk
      · rw [hD, hD', Step.next, Step.base_of_move _ rfl]
        show insert e ((C t).erase (pos t)) =
          insert ss[k₂].act.eff ((insert p ((C t).erase (pos t))).erase ss[k₂].act.pre)
        rw [hk₂'.2.1, Finset.erase_insert hpX, hk₂'.2.2]
    rcases Nat.lt_or_ge t (k₂ + 1) with htk₂ | htk₂
    · -- between s and k₂ (shifted by one): X on e
      have hD : D t = insert e ((C (t - 1)).erase (pos (t - 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = insert e ((C (t - 1 + 1)).erase (pos (t - 1 + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 3 <;> omega
      rw [hD, hD']
      rcases hwalk (t - 1) (by omega) (by omega) (by omega) with hx | ho
      · left; rw [hXer (t - 1) (by omega) hx.1 hx.2.1 hx.2.2]
      · right
        have hav := hB (t - 1) (by omega) (by omega) (by omega)
        obtain ⟨hv, hn⟩ := hother (t - 1) (by omega) e ho.1 ho.2 (fun h' => hav.1 (h' ▸ rfl))
          (fun h' => hav.2 h'.symm) (by omega) (by omega)
        exact ⟨ss[t - 1], (hval (t - 1) (by omega)).1, hv, hn.symm⟩
    rcases Nat.eq_or_lt_of_le htk₂ with htk₂' | htk₂
    · -- k₂ becomes a stutter: X is already on e
      obtain rfl : t = k₂ + 1 := htk₂'.symm
      left
      have hD : D (k₂ + 1) = insert e ((C k₂).erase (pos k₂)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl]
        rfl
      have hD' : D (k₂ + 1 + 1) = C (k₂ + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
      rw [hD, hD', hsucc k₂ hk₂, Step.next, Step.base_of_move _ hk₂'.1, hk₂'.2.1, hk₂'.2.2, hpos]
    · -- after k₂: the original steps, shifted by one
      right
      have hD : D t = C (t - 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t - 1 + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1; omega
      rw [hD, hD', hsucc (t - 1) (by omega)]
      exact ⟨ss[t - 1], (hval (t - 1) (by omega)).1, (hval (t - 1) (by omega)).2, rfl⟩
  have hD0 : D 0 = P₀ := by simp only [D]; rw [ite_eq_left (Nat.zero_le _)]; simp [C]
  have hDL : D (L + 1) = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C] using conf_length hrun
  have hle := h.le_cost hseq (by rw [hD0]; exact h.1.1) hDL
  -- three stutters: k₁, the return of X (r + 1), and k₂ + 1
  have hst : ∀ t ∈ ({k₁, r + 1, k₂ + 1} : Finset ℕ), D (t + 1) = D t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · have hD : D t = C t := ite_eq_left le_rfl
      have hD' : D (t + 1) = insert p ((C (t + 1)).erase (pos (t + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hpC : p ∈ C t := hk₁.2.1 ▸ (hval t (by omega)).2.1
      rw [hD, hD', erase_k₁ hrun (by omega) hk₁, Finset.insert_erase hpC]
    · have hD : D (r + 1) = insert e ((C r).erase (pos r)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      have hD' : D (r + 1 + 1) = insert e ((C (r + 1)).erase (pos (r + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      obtain ⟨h1, h2, h3⟩ := hrX
      rw [hg r (by omega)] at h1 h2 h3
      rw [hD, hD', hXer r (by omega) h1 h2 h3]
    · have hD : D (k₂ + 1) = insert e ((C k₂).erase (pos k₂)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl]
        rfl
      have hD' : D (k₂ + 1 + 1) = C (k₂ + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
      rw [hD, hD', hsucc k₂ hk₂, Step.next, Step.base_of_move _ hk₂'.1, hk₂'.2.1, hk₂'.2.2, hpos]
  have hcost : cost D (L + 1) + 3 ≤ L + 1 := by
    unfold cost
    have hsub : (Finset.range (L + 1)).filter (fun k => D (k + 1) ≠ D k) ⊆
        Finset.range (L + 1) \ {k₁, r + 1, k₂ + 1} := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      refine Finset.mem_sdiff.2 ⟨ht.1, fun hm => ht.2 (hst t hm)⟩
    have h3 : ({k₁, r + 1, k₂ + 1} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    have hsub2 : ({k₁, r + 1, k₂ + 1} : Finset ℕ) ⊆ Finset.range (L + 1) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub2, h3, Finset.card_range] at this
    omega
  omega

end STRIPS.OneOne
