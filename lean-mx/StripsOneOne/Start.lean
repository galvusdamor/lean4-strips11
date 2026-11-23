import StripsOneOne.Clone

/-!
# The late-start lemma: the start options in Lean (HANDOFF.md §30)

The TX counterexamples to LapStar (HANDOFF §30) show that a proof has to use the *start options*:
`P₀` may be any subset of the initially true literals.  This file proves the basic exchange that
uses them.

A token `X` is followed from its birth `a` to time `τ` by a position function `pos`, as in the
clone lemma (`clone_one`).  If `pos τ` is initially true and no other token touches the variable
of `pos τ` during `[0, τ]`, then `X` can start on `pos τ` instead: put `pos τ` into `P₀` and delete
`X`'s trajectory before `τ`.  So the run is not shortest as soon as one step of `X`'s life is
superfluous: a move of `X`, or the split that created `X` as a new copy (`late_start`).

In words: in a shortest solution, a token that arrives at an initially true literal by a move
always finds that some other token has used the literal's variable before.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A sequence step keeps a literal whose variable is free before and after it. -/
lemma seqStep_insert {T : Task n} {A B : Finset (Lit n)} {p : Lit n} (h : SeqStep T A B)
    (hA : Free A p.var) (hB : Free B p.var) : SeqStep T (insert p A) (insert p B) := by
  rcases h with h | ⟨st, hact, hv, hn⟩
  · left; rw [h]
  · right
    have hpre : st.act.pre.var ≠ p.var := hA _ hv.1
    have heff : st.act.eff.var ≠ p.var := hB _ (by rw [hn]; exact Finset.mem_insert_self _ _)
    have hne : p ≠ st.act.pre := fun h' => hpre (by rw [h'])
    have hbase : st.base (insert p A) = insert p (st.base A) := by
      unfold Step.base; split
      · rfl
      · exact Finset.erase_insert_of_ne hne
    refine ⟨st, hact, ⟨Finset.mem_insert_of_mem hv.1, ?_⟩, ?_⟩
    · rw [hbase]
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact fun h' => heff h'.symm
      · exact hv.2 l hl
    · rw [hn, Step.next, Step.next, hbase, Finset.insert_comm]

/-- **Late-start lemma.**  See the module docstring.  `hfree` says that, apart from `X` itself,
the variable of `pos τ` is free at every time `t ≤ τ`. -/
theorem late_start {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {a τ : ℕ} (haτ : a ≤ τ) (hτ : τ ≤ ss.length) (pos : ℕ → Lit n)
    (hbirth : (a = 0 ∧ pos 0 ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.eff = pos a) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.pre = pos a))
    (hwalk : ∀ t (ht : t < ss.length), a ≤ t → t < τ →
      (ss[t].split = false ∧ ss[t].act.pre = pos t ∧ ss[t].act.eff = pos (t + 1)) ∨
      (pos (t + 1) = pos t ∧ ss[t].act.pre ≠ pos t))
    (hinit : pos τ ∈ lits T.init)
    (hfree : ∀ t ≤ τ, Free (if t < a then conf P₀ ss t else (conf P₀ ss t).erase (pos t))
      (pos τ).var)
    (hone : ∃ k, k < τ ∧ ∃ hk : k < ss.length,
      (a ≤ k ∧ ss[k].split = false ∧ ss[k].act.pre = pos k ∧ ss[k].act.eff = pos (k + 1)) ∨
      (k + 1 = a ∧ ss[k].split = true ∧ ss[k].act.eff = pos a)) : False := by
  classical
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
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
  -- the configurations without X, and the new sequence with X on `pos τ` from the start
  let E : ℕ → Finset (Lit n) := fun t => if t < a then C t else (C t).erase (pos t)
  let D : ℕ → Finset (Lit n) := fun t => if t ≤ τ then insert (pos τ) (E t) else C t
  have hDle : ∀ t, t ≤ τ → D t = insert (pos τ) (E t) := fun t ht => ite_eq_left ht
  have hDτ : D τ = C τ := by
    rw [hDle τ le_rfl]
    simp only [E]; rw [ite_eq_right (by omega)]
    exact Finset.insert_erase (hmem τ haτ le_rfl)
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
  -- the sequence without X
  have hE : ∀ t, t < τ → SeqStep T (E t) (E (t + 1)) := by
    intro t htτ
    have htL : t < L := by omega
    rcases Nat.lt_or_ge (t + 1) a with hta | hta
    · -- before the birth
      have hD : E t = C t := ite_eq_left (by omega)
      have hD' : E (t + 1) = C (t + 1) := ite_eq_left hta
      rw [hD, hD', hsucc t htL]
      exact Or.inr ⟨ss[t], (hval t htL).1, (hval t htL).2, rfl⟩
    rcases Nat.eq_or_lt_of_le hta with hta' | hta
    · -- the birth step
      have hD : E t = C t := ite_eq_left (by omega)
      have hD' : E (t + 1) = (C (t + 1)).erase (pos (t + 1)) := ite_eq_right (by omega)
      rw [hD, hD']
      rcases hbirth with ⟨ha0, _⟩ | ⟨s, hs, hsa, hspl, _⟩ | ⟨s, hs, hsa, hspl, _⟩
      · omega
      · have hts : t = s := Nat.succ.inj (hta'.symm.trans hsa)
        subst hts
        exact hbstep t htL hta'.symm hspl
      · have hts : t = s := Nat.succ.inj (hta'.symm.trans hsa)
        subst hts
        exact hbstep t htL hta'.symm hspl
    · -- X's lifetime: X is absent
      have hD : E t = (C t).erase (pos t) := ite_eq_right (by omega)
      have hD' : E (t + 1) = (C (t + 1)).erase (pos (t + 1)) := ite_eq_right (by omega)
      rw [hD, hD']
      rcases hwalk t htL (by omega) htτ with hx | ho
      · left; exact hXer t htL hx.1 hx.2.1 hx.2.2
      · right
        obtain ⟨hv, hn⟩ := hother t htL (by omega) htτ ho.1 ho.2
        exact ⟨ss[t], (hval t htL).1, hv, hn.symm⟩
  have hseq : IsSeq T D L := by
    intro t ht
    rcases Nat.lt_or_ge t τ with htτ | htτ
    · rw [hDle t htτ.le, hDle (t + 1) htτ]
      exact seqStep_insert (hE t htτ) (hfree t htτ.le) (hfree (t + 1) htτ)
    · have hD : D t = C t := by
        rcases Nat.eq_or_lt_of_le htτ with rfl | h'
        · exact hDτ
        · exact ite_eq_right (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_right (by omega)
      rw [hD, hD', hsucc t ht]
      exact Or.inr ⟨ss[t], (hval t ht).1, (hval t ht).2, rfl⟩
  have hD0 : ↑(D 0) ⊆ lits T.init := by
    rw [hDle 0 (Nat.zero_le _)]
    intro l hl
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hl) with rfl | hl
    · exact hinit
    · apply h.1.1
      rw [Finset.mem_coe, ← hC0]
      simp only [E] at hl
      split_ifs at hl
      · exact hl
      · exact Finset.mem_of_mem_erase hl
  have hDL : D L = T.goal := by
    rcases Nat.eq_or_lt_of_le hτ with heq | hlt
    · rw [← heq, hDτ]; simpa [C, heq] using conf_length hrun
    · rw [show D L = C L from ite_eq_right (by omega)]; simpa [C] using conf_length hrun
  have hle := h.le_cost hseq hD0 hDL
  -- one stutter
  obtain ⟨k, hkτ, hkL, hS⟩ := hone
  have hst : D (k + 1) = D k := by
    rw [hDle k hkτ.le, hDle (k + 1) hkτ]
    congr 1
    rcases hS with hx | hb
    · have hD : E k = (C k).erase (pos k) := ite_eq_right (by omega)
      have hD' : E (k + 1) = (C (k + 1)).erase (pos (k + 1)) := ite_eq_right (by omega)
      rw [hD, hD', hXer k hkL hx.2.1 hx.2.2.1 hx.2.2.2]
    · obtain ⟨hka, hspl, heff⟩ := hb
      have hD : E k = C k := ite_eq_left (by omega)
      have hD' : E (k + 1) = (C (k + 1)).erase (pos (k + 1)) := ite_eq_right (by omega)
      have hv := (hval k hkL).2
      have hbase : ss[k].base (C k) = C k := Step.base_of_split _ hspl _
      have hnot : ss[k].act.eff ∉ C k := by
        have := Step.eff_notMem_base hv; rwa [hbase] at this
      rw [hD, hD', hsucc k hkL, Step.next, hbase, hka, ← heff, Finset.erase_insert hnot]
  have hcost : cost D L + 1 ≤ L := by
    unfold cost
    have hsub : (Finset.range L).filter (fun k => D (k + 1) ≠ D k) ⊆ (Finset.range L).erase k := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      exact Finset.mem_erase.2 ⟨fun h' => ht.2 (h' ▸ hst), ht.1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hkL), Finset.card_range] at this
    have : 0 < L := by omega
    omega
  omega

end STRIPS.OneOne
