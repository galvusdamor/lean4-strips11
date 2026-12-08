import StripsOneOne.Bypass

/-!
# The clone lemma for paths of length one (HANDOFF.md §24, §28d)

A token `X` is followed from time `a` (its *birth*) to time `T` by a position function `pos`: every
step in `[a, T)` is a move of `X` or a step that does not start from `X`'s literal.  Its birth is
one of: `X` is initial (`a = 0`), `X` is the new copy of the split at `a - 1`, or `X` is the copy
that stays on the precondition of the split at `a - 1` (the *refreshing* convention).  If at time
`T` another token sits on `z` and `z → pos T` is an action, then `X`'s trajectory can be deleted and
`X` re-created at `T` by the split `z → pos T`.  So the run is not shortest as soon as two steps
become superfluous: two moves of `X`, or one move and the split that created `X` as a new copy
(`clone_one`).

With refreshing identities this gives the *isolation lemma* I1 of HANDOFF §28d: a token that has
made two moves since its birth (one, if it was born as a new copy) never has another token on a
literal with an action into its literal.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- **Clone lemma, path length one.**  See the module docstring. -/
theorem clone_one {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {a τ : ℕ} (haτ : a ≤ τ) (hτ : τ ≤ ss.length) (pos : ℕ → Lit n)
    (hbirth : (a = 0 ∧ pos 0 ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.eff = pos a) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.pre = pos a))
    (hwalk : ∀ t (ht : t < ss.length), a ≤ t → t < τ →
      (ss[t].split = false ∧ ss[t].act.pre = pos t ∧ ss[t].act.eff = pos (t + 1)) ∨
      (pos (t + 1) = pos t ∧ ss[t].act.pre ≠ pos t))
    {z : Lit n} (hz : z ∈ conf P₀ ss τ) (hzx : z ≠ pos τ) (hact : (⟨z, pos τ⟩ : Act n) ∈ T.acts)
    (htwo : ∃ i j, i < j ∧ j < τ ∧
      (∀ k ∈ ({i, j} : Finset ℕ), ∃ hk : k < ss.length,
        (a ≤ k ∧ ss[k].split = false ∧ ss[k].act.pre = pos k ∧ ss[k].act.eff = pos (k + 1)) ∨
        (k + 1 = a ∧ ss[k].split = true ∧ ss[k].act.eff = pos a))) : False := by
  classical
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hC0 : C 0 = P₀ := by simp [C]
  -- X is present from its birth to τ
  have hbase : pos a ∈ C a := by
    rcases hbirth with ⟨ha0, hp⟩ | ⟨s, hs, hsa, hspl, heff⟩ | ⟨s, hs, hsa, hspl, hpre⟩
    · rw [ha0, hC0]; exact hp
    · rw [hsa] at heff ⊢
      rw [hsucc s hs, ← heff]; exact Finset.mem_insert_self _ _
    · rw [hsa] at hpre ⊢
      rw [hsucc s hs, Step.next, Step.base_of_split _ hspl, ← hpre]
      exact Finset.mem_insert_of_mem (hval s hs).2.1
  have hmem : ∀ t, a ≤ t → t ≤ τ → pos t ∈ C t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; exact hbase
    | succ t ht ih =>
      intro h2
      rw [hsucc t (by omega)]
      rcases hwalk t (by omega) ht (by omega) with hx | ho
      · rw [← hx.2.2]; exact Finset.mem_insert_self _ _
      · rw [ho.1]
        exact Finset.mem_insert_of_mem (ss[t].mem_base_of_ne (Ne.symm ho.2) (ih (by omega)))
  -- configurations without X
  have hXer : ∀ t (ht : t < L), ss[t].split = false → ss[t].act.pre = pos t →
      ss[t].act.eff = pos (t + 1) → (C (t + 1)).erase (pos (t + 1)) = (C t).erase (pos t) := by
    intro t ht h1 h2 h3
    rw [hsucc t ht, ← h3, Step.next_erase_eff (hval t ht).2 h1, h2]
  have hother : ∀ t (ht : t < L), a ≤ t → t < τ → pos (t + 1) = pos t → ss[t].act.pre ≠ pos t →
      ss[t].Valid ((C t).erase (pos t)) ∧
        ss[t].next ((C t).erase (pos t)) = (C (t + 1)).erase (pos (t + 1)) := by
    intro t ht h1 h2 hp hpre
    have hv := (hval t ht).2
    have hne : pos t ≠ ss[t].act.eff := by
      intro h'
      exact hv.2 (pos t) (ss[t].mem_base_of_ne (Ne.symm hpre) (hmem t h1 h2.le)) (by rw [h'])
    refine ⟨Step.valid_erase hv (Ne.symm hpre), ?_⟩
    rw [Step.next_erase _ _ hne, hp, hsucc t ht]
  -- the new sequence, of length L + 1
  let D : ℕ → Finset (Lit n) := fun t =>
    if t < a then C t else if t ≤ τ then (C t).erase (pos t) else C (t - 1)
  -- the birth step: a stutter for a new copy, a move for a renamed copy
  have hbstep : ∀ s (hs : s < L), s + 1 = a → ss[s].split = true →
      SeqStep T (C s) ((C (s + 1)).erase (pos (s + 1))) := by
    intro s hs hsa hspl
    have hv := (hval s hs).2
    have hbase : ss[s].base (C s) = C s := Step.base_of_split _ hspl _
    rcases hbirth with ⟨ha0, _⟩ | ⟨s', hs', hsa', _, heff⟩ | ⟨s', hs', hsa', _, hpre⟩
    · omega
    · obtain rfl : s = s' := by omega
      left
      have hnot : ss[s].act.eff ∉ C s := by
        have := Step.eff_notMem_base hv; rwa [hbase] at this
      rw [hsucc s hs, Step.next, hbase, hsa, ← heff, Finset.erase_insert hnot]
    · obtain rfl : s = s' := by omega
      right
      have hfree := hv.2
      rw [hbase] at hfree
      have hpC : ss[s].act.pre ∈ C s := hv.1
      have hne : ss[s].act.eff ≠ ss[s].act.pre := fun h' => hfree _ hpC (by rw [h'])
      refine ⟨⟨ss[s].act, false⟩, (hval s hs).1, ⟨hpC, ?_⟩, ?_⟩
      · rw [Step.base_of_move _ rfl]; exact Step.free_erase hfree _
      · rw [hsucc s hs, Step.next, hbase, Step.next, Step.base_of_move _ rfl, hsa, ← hpre]
        exact Finset.erase_insert_of_ne hne
  have hseq : IsSeq T D (L + 1) := by
    intro t ht
    rcases Nat.lt_or_ge (t + 1) a with hta | hta
    · -- before the birth
      have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_left hta
      rw [hD, hD', hsucc t (by omega)]
      exact Or.inr ⟨ss[t], (hval t (by omega)).1, (hval t (by omega)).2, rfl⟩
    rcases Nat.eq_or_lt_of_le hta with hta' | hta
    · -- the birth step
      have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = (C (t + 1)).erase (pos (t + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD']
      rcases hbirth with ⟨ha0, _⟩ | ⟨s, hs, hsa, hspl, _⟩ | ⟨s, hs, hsa, hspl, _⟩
      · omega
      · have hts : t = s := Nat.succ.inj (hta'.symm.trans hsa)
        subst hts
        exact hbstep t (by omega) hta'.symm hspl
      · have hts : t = s := Nat.succ.inj (hta'.symm.trans hsa)
        subst hts
        exact hbstep t (by omega) hta'.symm hspl
    rcases Nat.lt_or_ge t τ with htτ | htτ
    · -- X's lifetime: X is absent
      have hD : D t = (C t).erase (pos t) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase (pos (t + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD']
      rcases hwalk t (by omega) (by omega) htτ with hx | ho
      · left; exact hXer t (by omega) hx.1 hx.2.1 hx.2.2
      · right
        obtain ⟨hv, hn⟩ := hother t (by omega) (by omega) htτ ho.1 ho.2
        exact ⟨ss[t], (hval t (by omega)).1, hv, hn.symm⟩
    rcases Nat.eq_or_lt_of_le htτ with htτ' | htτ
    · -- at τ: the split z → pos τ re-creates X
      obtain rfl : t = τ := htτ'.symm
      right
      have hD : D t = (C t).erase (pos t) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
      have hD' : D (t + 1) = C t := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      have hxC := hmem t (by omega) le_rfl
      refine ⟨⟨⟨z, pos t⟩, true⟩, hact, ⟨by rw [hD]; exact Finset.mem_erase.2 ⟨hzx, hz⟩, ?_⟩, ?_⟩
      · rw [hD, Step.base_of_split _ rfl]
        intro l hl hlv
        obtain ⟨hlx, hl⟩ := Finset.mem_erase.1 hl
        exact hlx (hcons t hτ l hl (pos t) hxC hlv)
      · rw [hD, hD', Step.next, Step.base_of_split _ rfl]
        exact (Finset.insert_erase hxC).symm
    · -- after τ: the original steps, shifted by one
      right
      have hD : D t = C (t - 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t - 1 + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1; omega
      rw [hD, hD', hsucc (t - 1) (by omega)]
      exact ⟨ss[t - 1], (hval (t - 1) (by omega)).1, (hval (t - 1) (by omega)).2, rfl⟩
  have hD0 : ↑(D 0) ⊆ lits T.init := by
    simp only [D]
    split_ifs
    · rw [hC0]; exact h.1.1
    · rw [hC0]; exact fun l hl => h.1.1 (Finset.mem_of_mem_erase hl)
    · omega
  have hDL : D (L + 1) = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C] using conf_length hrun
  have hle := h.le_cost hseq hD0 hDL
  -- two stutters
  obtain ⟨i, j, hij, hjτ, hS⟩ := htwo
  have hst : ∀ k ∈ ({i, j} : Finset ℕ), D (k + 1) = D k := by
    intro k hk
    obtain ⟨hkL, hx | hb⟩ := hS k hk
    · have hkτ : k < τ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      have hD : D k = (C k).erase (pos k) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (k + 1) = (C (k + 1)).erase (pos (k + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD', hXer k hkL hx.2.1 hx.2.2.1 hx.2.2.2]
    · obtain ⟨hka, hspl, heff⟩ := hb
      have hD : D k = C k := ite_eq_left (by omega)
      have hD' : D (k + 1) = (C (k + 1)).erase (pos (k + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hv := (hval k hkL).2
      have hbase : ss[k].base (C k) = C k := Step.base_of_split _ hspl _
      have hnot : ss[k].act.eff ∉ C k := by
        have := Step.eff_notMem_base hv; rwa [hbase] at this
      rw [hD, hD', hsucc k hkL, Step.next, hbase, hka, ← heff, Finset.erase_insert hnot]
  have hcost : cost D (L + 1) + 2 ≤ L + 1 := by
    unfold cost
    have hsub : (Finset.range (L + 1)).filter (fun k => D (k + 1) ≠ D k) ⊆
        Finset.range (L + 1) \ {i, j} := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      exact Finset.mem_sdiff.2 ⟨ht.1, fun hm => ht.2 (hst t hm)⟩
    have hsub2 : ({i, j} : Finset ℕ) ⊆ Finset.range (L + 1) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair (by omega), Finset.card_range] at this
    omega
  omega

/-- **Clone lemma, general clear path** (HANDOFF §24).  As `clone_one`, but `X` is re-created at
`τ` along a path `z = path 0 → path 1 → … → path d = pos τ` of actions whose inner variables are
free at `τ`.  The run is not shortest as soon as `d + 1` steps of `X`'s life are superfluous. -/
theorem clone_path {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {a τ : ℕ} (haτ : a ≤ τ) (hτ : τ ≤ ss.length) (pos : ℕ → Lit n)
    (hbirth : (a = 0 ∧ pos 0 ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.eff = pos a) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.pre = pos a))
    (hwalk : ∀ t (ht : t < ss.length), a ≤ t → t < τ →
      (ss[t].split = false ∧ ss[t].act.pre = pos t ∧ ss[t].act.eff = pos (t + 1)) ∨
      (pos (t + 1) = pos t ∧ ss[t].act.pre ≠ pos t))
    {d : ℕ} (hd : 1 ≤ d) (path : ℕ → Lit n) (hz : path 0 ∈ conf P₀ ss τ) (hzx : path 0 ≠ pos τ)
    (hend : path d = pos τ) (hacts : ∀ i < d, (⟨path i, path (i + 1)⟩ : Act n) ∈ T.acts)
    (hinner : ∀ i, 1 ≤ i → i < d → Free (conf P₀ ss τ) (path i).var)
    (S : Finset ℕ) (hS : S.card = d + 1)
    (hSmem : ∀ k ∈ S, k < τ ∧ ∃ hk : k < ss.length,
        (a ≤ k ∧ ss[k].split = false ∧ ss[k].act.pre = pos k ∧ ss[k].act.eff = pos (k + 1)) ∨
        (k + 1 = a ∧ ss[k].split = true ∧ ss[k].act.eff = pos a)) : False := by
  classical
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hC0 : C 0 = P₀ := by simp [C]
  have hbase : pos a ∈ C a := by
    rcases hbirth with ⟨ha0, hp⟩ | ⟨s, hs, hsa, hspl, heff⟩ | ⟨s, hs, hsa, hspl, hpre⟩
    · rw [ha0, hC0]; exact hp
    · rw [hsa] at heff ⊢
      rw [hsucc s hs, ← heff]; exact Finset.mem_insert_self _ _
    · rw [hsa] at hpre ⊢
      rw [hsucc s hs, Step.next, Step.base_of_split _ hspl, ← hpre]
      exact Finset.mem_insert_of_mem (hval s hs).2.1
  have hmem : ∀ t, a ≤ t → t ≤ τ → pos t ∈ C t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; exact hbase
    | succ t ht ih =>
      intro h2
      rw [hsucc t (by omega)]
      rcases hwalk t (by omega) ht (by omega) with hx | ho
      · rw [← hx.2.2]; exact Finset.mem_insert_self _ _
      · rw [ho.1]
        exact Finset.mem_insert_of_mem (ss[t].mem_base_of_ne (Ne.symm ho.2) (ih (by omega)))
  have hXer : ∀ t (ht : t < L), ss[t].split = false → ss[t].act.pre = pos t →
      ss[t].act.eff = pos (t + 1) → (C (t + 1)).erase (pos (t + 1)) = (C t).erase (pos t) := by
    intro t ht h1 h2 h3
    rw [hsucc t ht, ← h3, Step.next_erase_eff (hval t ht).2 h1, h2]
  have hother : ∀ t (ht : t < L), a ≤ t → t < τ → pos (t + 1) = pos t → ss[t].act.pre ≠ pos t →
      ss[t].Valid ((C t).erase (pos t)) ∧
        ss[t].next ((C t).erase (pos t)) = (C (t + 1)).erase (pos (t + 1)) := by
    intro t ht h1 h2 hp hpre
    have hv := (hval t ht).2
    have hne : pos t ≠ ss[t].act.eff := by
      intro h'
      exact hv.2 (pos t) (ss[t].mem_base_of_ne (Ne.symm hpre) (hmem t h1 h2.le)) (by rw [h'])
    refine ⟨Step.valid_erase hv (Ne.symm hpre), ?_⟩
    rw [Step.next_erase _ _ hne, hp, hsucc t ht]
  have hbstep : ∀ s (hs : s < L), s + 1 = a → ss[s].split = true →
      SeqStep T (C s) ((C (s + 1)).erase (pos (s + 1))) := by
    intro s hs hsa hspl
    have hv := (hval s hs).2
    have hbase' : ss[s].base (C s) = C s := Step.base_of_split _ hspl _
    rcases hbirth with ⟨ha0, _⟩ | ⟨s', hs', hsa', _, heff⟩ | ⟨s', hs', hsa', _, hpre⟩
    · omega
    · obtain rfl : s = s' := by omega
      left
      have hnot : ss[s].act.eff ∉ C s := by
        have := Step.eff_notMem_base hv; rwa [hbase'] at this
      rw [hsucc s hs, Step.next, hbase', hsa, ← heff, Finset.erase_insert hnot]
    · obtain rfl : s = s' := by omega
      right
      have hfree := hv.2
      rw [hbase'] at hfree
      have hpC : ss[s].act.pre ∈ C s := hv.1
      have hne : ss[s].act.eff ≠ ss[s].act.pre := fun h' => hfree _ hpC (by rw [h'])
      refine ⟨⟨ss[s].act, false⟩, (hval s hs).1, ⟨hpC, ?_⟩, ?_⟩
      · rw [Step.base_of_move _ rfl]; exact Step.free_erase hfree _
      · rw [hsucc s hs, Step.next, hbase', Step.next, Step.base_of_move _ rfl, hsa, ← hpre]
        exact Finset.erase_insert_of_ne hne
  -- the configuration without X at τ, and the re-creation along the path
  set X0 := (C τ).erase (pos τ) with hX0
  have hxC := hmem τ haτ le_rfl
  have hX0free : ∀ i, 1 ≤ i → i ≤ d → Free X0 (path i).var := by
    intro i h1 h2
    rcases Nat.lt_or_ge i d with hlt | hge
    · exact Step.free_erase (hinner i h1 hlt) _
    · obtain rfl : i = d := by omega
      intro l hl hlv
      obtain ⟨hlx, hl⟩ := Finset.mem_erase.1 hl
      rw [hend] at hlv
      exact hlx (hcons τ hτ l hl (pos τ) hxC hlv)
  have hpathnot : ∀ i, 1 ≤ i → i ≤ d → path i ∉ X0 := fun i h1 h2 hm => hX0free i h1 h2 _ hm rfl
  let D : ℕ → Finset (Lit n) := fun t =>
    if t < a then C t else if t ≤ τ then (C t).erase (pos t)
    else if t < τ + d then insert (path (t - τ)) X0 else C (t - d)
  have hseq : IsSeq T D (L + d) := by
    intro t ht
    rcases Nat.lt_or_ge (t + 1) a with hta | hta
    · have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_left hta
      rw [hD, hD', hsucc t (by omega)]
      exact Or.inr ⟨ss[t], (hval t (by omega)).1, (hval t (by omega)).2, rfl⟩
    rcases Nat.eq_or_lt_of_le hta with hta' | hta
    · have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = (C (t + 1)).erase (pos (t + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD']
      rcases hbirth with ⟨ha0, _⟩ | ⟨s, hs, hsa, hspl, _⟩ | ⟨s, hs, hsa, hspl, _⟩
      · omega
      · have hts : t = s := Nat.succ.inj (hta'.symm.trans hsa)
        subst hts
        exact hbstep t (by omega) hta'.symm hspl
      · have hts : t = s := Nat.succ.inj (hta'.symm.trans hsa)
        subst hts
        exact hbstep t (by omega) hta'.symm hspl
    rcases Nat.lt_or_ge t τ with htτ | htτ
    · have hD : D t = (C t).erase (pos t) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase (pos (t + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD']
      rcases hwalk t (by omega) (by omega) htτ with hx | ho
      · left; exact hXer t (by omega) hx.1 hx.2.1 hx.2.2
      · right
        obtain ⟨hv, hn⟩ := hother t (by omega) (by omega) htτ ho.1 ho.2
        exact ⟨ss[t], (hval t (by omega)).1, hv, hn.symm⟩
    rcases Nat.lt_or_ge t (τ + d) with htd | htd
    · -- the re-creation: a split, then moves along the path
      right
      -- the configuration after the step: the path literal, or X back home at the end
      have hD' : D (t + 1) = insert (path (t + 1 - τ)) X0 := by
        rcases Nat.lt_or_ge (t + 1) (τ + d) with h1 | h1
        · simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]
        · have he : t + 1 - τ = d := by omega
          simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            he, hend, hX0, Finset.insert_erase hxC]
          congr 1; omega
      rcases Nat.eq_or_lt_of_le htτ with htτ' | htτ
      · -- the split z → path 1
        obtain rfl : t = τ := htτ'.symm
        have hD : D t = X0 := by
          simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
        rw [hD, hD', show t + 1 - t = 1 by omega]
        refine ⟨⟨⟨path 0, path 1⟩, true⟩, hacts 0 (by omega), ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_erase.2 ⟨hzx, hz⟩
        · rw [Step.base_of_split _ rfl]; exact hX0free 1 le_rfl hd
        · rw [Step.next, Step.base_of_split _ rfl]
      · -- the move path i → path (i + 1)
        have hD : D t = insert (path (t - τ)) X0 := by
          simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hi : t + 1 - τ = (t - τ) + 1 := by omega
        rw [hD, hD', hi]
        refine ⟨⟨⟨path (t - τ), path (t - τ + 1)⟩, false⟩, hacts (t - τ) (by omega), ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_insert_self _ _
        · rw [Step.base_of_move _ rfl]
          show Free ((insert (path (t - τ)) X0).erase (path (t - τ))) _
          rw [Finset.erase_insert (hpathnot _ (by omega) (by omega))]
          exact hX0free _ (by omega) (by omega)
        · rw [Step.next, Step.base_of_move _ rfl]
          show insert (path (t - τ + 1)) X0 =
            insert (path (t - τ + 1)) ((insert (path (t - τ)) X0).erase (path (t - τ)))
          rw [Finset.erase_insert (hpathnot _ (by omega) (by omega))]
    · -- after the re-creation: the original steps, shifted by d
      right
      have hD : D t = C (t - d) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t - d + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1; omega
      rw [hD, hD', hsucc (t - d) (by omega)]
      exact ⟨ss[t - d], (hval (t - d) (by omega)).1, (hval (t - d) (by omega)).2, rfl⟩
  have hD0 : ↑(D 0) ⊆ lits T.init := by
    simp only [D]
    split_ifs
    · rw [hC0]; exact h.1.1
    · rw [hC0]; exact fun l hl => h.1.1 (Finset.mem_of_mem_erase hl)
    · omega
    · omega
  have hDL : D (L + d) = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C, show L + d - d = L by omega] using conf_length hrun
  have hle := h.le_cost hseq hD0 hDL
  have hst : ∀ k ∈ S, D (k + 1) = D k := by
    intro k hk
    obtain ⟨hkτ, hkL, hx | hb⟩ := hSmem k hk
    · have hD : D k = (C k).erase (pos k) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (k + 1) = (C (k + 1)).erase (pos (k + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hD, hD', hXer k hkL hx.2.1 hx.2.2.1 hx.2.2.2]
    · obtain ⟨hka, hspl, heff⟩ := hb
      have hD : D k = C k := ite_eq_left (by omega)
      have hD' : D (k + 1) = (C (k + 1)).erase (pos (k + 1)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hv := (hval k hkL).2
      have hbase' : ss[k].base (C k) = C k := Step.base_of_split _ hspl _
      have hnot : ss[k].act.eff ∉ C k := by
        have := Step.eff_notMem_base hv; rwa [hbase'] at this
      rw [hD, hD', hsucc k hkL, Step.next, hbase', hka, ← heff, Finset.erase_insert hnot]
  have hcost : cost D (L + d) + (d + 1) ≤ L + d := by
    unfold cost
    have hsub : (Finset.range (L + d)).filter (fun k => D (k + 1) ≠ D k) ⊆ Finset.range (L + d) \ S := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      exact Finset.mem_sdiff.2 ⟨ht.1, fun hm => ht.2 (hst t hm)⟩
    have hsub2 : S ⊆ Finset.range (L + d) := by
      intro t ht; have := (hSmem t ht).1; simp only [Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub2, hS, Finset.card_range] at this
    obtain ⟨k0, hk0⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have := (hSmem k0 hk0).1
    omega
  omega

end STRIPS.OneOne
