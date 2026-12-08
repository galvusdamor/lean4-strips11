import StripsOneOne.Star
import StripsOneOne.Start

/-!
# Choice changes need an entry into the twin (HANDOFF.md §21 Corollary F1, §31)

A literal-level choice change out of `p` means that `p` is left twice.  By the Return lemma
(`return_lemma`) the variable of `p` is entered in between, and by the convoy lemma that entry goes
to `¬p` (`change_needs_twin_entry`).  So if every literal with two different exits has a twin that no
action enters, shortest solutions have no choice changes (`choiceChanges_eq_zero_of_noTwinEntry`),
and Theorem K gives plans of polynomial length (`plan_bound_of_noTwinEntry`).  This is the base
case of ConjD\*: the witness of a choice change has to come from the history of that twin entry.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A literal that becomes occupied is entered. -/
lemma entry_of_mem {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)} (_hrun : TGRun T P₀ ss Q)
    {p : Lit n} {i : ℕ} (hi : p ∉ conf P₀ ss i) :
    ∀ k, i ≤ k → k ≤ ss.length → p ∈ conf P₀ ss k →
      ∃ j, ∃ hj : j < ss.length, i ≤ j ∧ j < k ∧ ss[j].act.eff = p := by
  intro k hik
  induction k, hik using Nat.le_induction with
  | base => intro _ h; exact absurd h hi
  | succ k hik ih =>
    intro hk hp
    by_cases hpk : p ∈ conf P₀ ss k
    · obtain ⟨j, hj, h1, h2, h3⟩ := ih (by omega) hpk
      exact ⟨j, hj, h1, by omega, h3⟩
    · rw [conf_succ P₀ ss k (by omega), Step.next] at hp
      rcases Finset.mem_insert.1 hp with h | h
      · exact ⟨k, by omega, hik, by omega, h.symm⟩
      · exact absurd (ss[k].base_subset _ h) hpk

/-- An exit comes from an earlier move out of the literal. -/
lemma exitAt_spec {ss : List (Step n)} {l m : Lit n} :
    ∀ k, exitAt ss k l = some m →
      ∃ j, ∃ hj : j < ss.length, j < k ∧ ss[j].split = false ∧ ss[j].act.pre = l ∧ ss[j].act.eff = m := by
  intro k
  induction k with
  | zero => intro h; simp [exitAt] at h
  | succ k ih =>
    intro h
    by_cases hk : k < ss.length
    · rw [exitAt_succ hk] at h
      split_ifs at h with hc
      · cases h; exact ⟨k, hk, by omega, hc.1, hc.2, rfl⟩
      · obtain ⟨j, hj, h1, h2⟩ := ih h; exact ⟨j, hj, by omega, h2⟩
    · have : exitAt ss (k + 1) l = exitAt ss k l := by
        simp [exitAt, List.getElem?_eq_none (show ss.length ≤ k by omega)]
      rw [this] at h
      obtain ⟨j, hj, h1, h2⟩ := ih h; exact ⟨j, hj, by omega, h2⟩

/-- **A choice change out of `p` needs an action entering `¬p`.** -/
theorem change_needs_twin_entry {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {k : ℕ}
    (hc : isChange ss k = true) :
    ∃ hk : k < ss.length, ∃ e₀, (⟨ss[k].act.pre, e₀⟩ : Act n) ∈ T.acts ∧ e₀ ≠ ss[k].act.eff ∧
      ∃ a ∈ T.acts, a.eff = ss[k].act.pre.neg := by
  classical
  have hrun := h.1.2
  obtain ⟨hk, hks, e₀, hex, hne⟩ := isChange_iff.1 hc
  refine ⟨hk, e₀, exitAt_act hrun k hk.le _ _ hex, hne, ?_⟩
  set p := ss[k].act.pre with hp
  obtain ⟨k₀, hk₀, hk₀k, hs₀, hpre₀, heff₀⟩ := exitAt_spec k hex
  have hv₀ := valid_conf hrun k₀ hk₀
  -- p is left at k₀ and occupied at k, so it is entered in between
  have hnot : p ∉ conf P₀ ss (k₀ + 1) := by
    rw [conf_succ P₀ ss k₀ hk₀, Step.next, Step.base_of_move _ hs₀]
    intro hmem
    rcases Finset.mem_insert.1 hmem with h' | h'
    · exact hflip _ hv₀.1 (by rw [← h', hpre₀])
    · exact (Finset.mem_erase.1 h').1 hpre₀.symm
  have hpk : p ∈ conf P₀ ss k := (valid_conf hrun k hk).2.1
  have hent : ∃ j, ∃ hj : j < ss.length, k₀ + 1 ≤ j ∧ j < k ∧ ss[j].act.eff = p :=
    entry_of_mem hrun hnot k (by omega) hk.le hpk
  -- the first entry into p after k₀
  let P : ℕ → Prop := fun j => ∃ hj : j < ss.length, k₀ + 1 ≤ j ∧ j < k ∧ ss[j].act.eff = p
  have hex' : ∃ j, P j := hent
  obtain ⟨hjL, hj1, hj2, hjeff⟩ := Nat.find_spec hex'
  set j := Nat.find hex' with hjdef
  obtain ⟨k', hk'L, hk'1, hk'2, hk'var⟩ :=
    return_lemma h (t := k₀) (j := j) (by omega) hjL (by rw [hjeff, hpre₀])
  rw [hpre₀] at hk'var
  have hk'ne : k' ≠ k₀ := by
    rintro rfl
    exact hflip _ hv₀.1 (by rw [hpre₀, ← hk'var])
  rcases Lit.eq_or_eq_neg_of_var_eq hk'var.symm with h' | h'
  · exfalso
    have := Nat.find_min hex' (show k' < j by omega)
    exact this ⟨hk'L, by omega, by omega, h'⟩
  · exact ⟨_, (valid_conf hrun k' hk'L).1, h'⟩

/-- No literal with two exits has an enterable twin. -/
def NoTwinEntry (T : Task n) : Prop :=
  ∀ p e₁ e₂, (⟨p, e₁⟩ : Act n) ∈ T.acts → (⟨p, e₂⟩ : Act n) ∈ T.acts → e₁ ≠ e₂ →
    ∀ a ∈ T.acts, a.eff ≠ p.neg

theorem choiceChanges_eq_zero_of_noTwinEntry {T : Task n} {P₀ : Finset (Lit n)}
    {ss : List (Step n)} (h : IsShortest T P₀ ss) (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hT : NoTwinEntry T) : choiceChanges ss = 0 := by
  classical
  unfold choiceChanges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hc
  obtain ⟨hk, e₀, hact₀, hne, a, ha, haeff⟩ := change_needs_twin_entry h hflip hc
  exact hT _ _ _ hact₀ (valid_conf h.1.2 k hk).1 hne a ha haeff

/-- **Tasks without enterable twins of branching literals have polynomial plans.** -/
theorem plan_bound_of_noTwinEntry {T : Task n} (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hT : NoTwinEntry T) {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (3 * n + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  have hK := theoremK h hflip
  rw [choiceChanges_eq_zero_of_noTwinEntry h hflip hT] at hK
  exact ⟨_, plan_of_tgSolution h.1, by simpa using hK⟩

end STRIPS.OneOne

/-! ### Taking the new exit earlier -/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- **Exit-blocking lemma.**  A token `X` (followed by `pos`) departs `p = pos d₁` at `d₁`, walks,
is back on `p` at `d₂` and departs it there to `b′`.  If no other token touches the variable of `b′`
during `[d₁, d₂]`, then `X` could have gone to `b′` already at `d₁` and waited there; the run would
be shorter.  So in a shortest solution, at a choice change some other token holds the variable of
the new exit between the two departures. -/
theorem exit_blocked {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {d₁ d₂ : ℕ} (hd : d₁ < d₂) (hd₂ : d₂ < ss.length) (pos : ℕ → Lit n)
    (h₁ : (ss[d₁]'(by omega)).split = false ∧ (ss[d₁]'(by omega)).act.pre = pos d₁ ∧
      (ss[d₁]'(by omega)).act.eff = pos (d₁ + 1))
    (h₂ : ss[d₂].split = false ∧ ss[d₂].act.pre = pos d₁ ∧ pos d₂ = pos d₁)
    (hwalk : ∀ t (ht : t < ss.length), d₁ < t → t < d₂ →
      (ss[t].split = false ∧ ss[t].act.pre = pos t ∧ ss[t].act.eff = pos (t + 1)) ∨
      (pos (t + 1) = pos t ∧ ss[t].act.pre ≠ pos t))
    (hfree : ∀ t, d₁ ≤ t → t ≤ d₂ → Free ((conf P₀ ss t).erase (pos t)) ss[d₂].act.eff.var) :
    False := by
  classical
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  set b' := ss[d₂].act.eff with hb'
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hd₁L : d₁ < L := by omega
  -- X is present from d₁ + 1 to d₂
  have hmem : ∀ t, d₁ + 1 ≤ t → t ≤ d₂ → pos t ∈ C t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [hsucc d₁ hd₁L, Step.next, ← h₁.2.2]; exact Finset.mem_insert_self _ _
    | succ t ht ih =>
      intro h2
      rw [hsucc t (by omega)]
      rcases hwalk t (by omega) (by omega) (by omega) with hx | ho
      · rw [← hx.2.2]; exact Finset.mem_insert_self _ _
      · rw [ho.1]
        exact Finset.mem_insert_of_mem (ss[t].mem_base_of_ne (Ne.symm ho.2) (ih (by omega)))
  have hXer : ∀ t (ht : t < L), ss[t].split = false → ss[t].act.pre = pos t →
      ss[t].act.eff = pos (t + 1) → (C (t + 1)).erase (pos (t + 1)) = (C t).erase (pos t) := by
    intro t ht h1 h2 h3
    rw [hsucc t ht, ← h3, Step.next_erase_eff (hval t ht).2 h1, h2]
  have hother : ∀ t (ht : t < L), d₁ < t → t < d₂ → pos (t + 1) = pos t → ss[t].act.pre ≠ pos t →
      ss[t].Valid ((C t).erase (pos t)) ∧
        ss[t].next ((C t).erase (pos t)) = (C (t + 1)).erase (pos (t + 1)) := by
    intro t ht h1 h2 hp hpre
    have hv := (hval t ht).2
    have hne : pos t ≠ ss[t].act.eff := by
      intro h'
      exact hv.2 (pos t) (ss[t].mem_base_of_ne (Ne.symm hpre) (hmem t (by omega) h2.le))
        (by rw [h'])
    refine ⟨Step.valid_erase hv (Ne.symm hpre), ?_⟩
    rw [Step.next_erase _ _ hne, hp, hsucc t ht]
  -- X waits on b′ from d₁ + 1 to d₂
  let D : ℕ → Finset (Lit n) := fun t =>
    if t ≤ d₁ then C t else if t ≤ d₂ then insert b' ((C t).erase (pos t)) else C t
  have hDd₂ : D (d₂ + 1) = D d₂ := by
    have e1 : D (d₂ + 1) = C (d₂ + 1) := by
      simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e2 : D d₂ = insert b' ((C d₂).erase (pos d₂)) := by
      simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
    rw [e1, e2, hsucc d₂ hd₂, Step.next, Step.base_of_move _ h₂.1, h₂.2.1, h₂.2.2]
  have hseq : IsSeq T D L := by
    intro t ht
    rcases Nat.lt_or_ge t d₁ with h0 | h0
    · have e1 : D t = C t := ite_eq_left h0.le
      have e2 : D (t + 1) = C (t + 1) := ite_eq_left (by omega)
      rw [e1, e2, hsucc t ht]
      exact Or.inr ⟨ss[t], (hval t ht).1, (hval t ht).2, rfl⟩
    rcases Nat.eq_or_lt_of_le h0 with h0 | h0
    · -- step d₁ becomes the move p → b′
      subst h0
      have e1 : D d₁ = C d₁ := ite_eq_left le_rfl
      have e2 : D (d₁ + 1) = insert b' ((C (d₁ + 1)).erase (pos (d₁ + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [e1, e2, hXer d₁ ht h₁.1 h₁.2.1 h₁.2.2]
      have hv := (hval d₁ ht).2
      have hpC : pos d₁ ∈ C d₁ := by rw [← h₁.2.1]; exact hv.1
      refine Or.inr ⟨⟨⟨pos d₁, b'⟩, false⟩, ?_, ⟨hpC, ?_⟩, ?_⟩
      · have := (hval d₂ hd₂).1
        rw [show ss[d₂].act = ⟨pos d₁, b'⟩ by rw [← h₂.2.1]] at this
        exact this
      · rw [Step.base_of_move _ rfl]; exact hfree d₁ le_rfl hd.le
      · rw [Step.next, Step.base_of_move _ rfl]
    rcases Nat.lt_or_ge t d₂ with h3 | h3
    · -- X waits on b′
      have e1 : D t = insert b' ((C t).erase (pos t)) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left h3.le]
      have e2 : D (t + 1) = insert b' ((C (t + 1)).erase (pos (t + 1))) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [e1, e2]
      rcases hwalk t ht h0 h3 with hx | ho
      · left; rw [hXer t ht hx.1 hx.2.1 hx.2.2]
      · obtain ⟨hv, hn⟩ := hother t ht h0 h3 ho.1 ho.2
        exact seqStep_insert (Or.inr ⟨ss[t], (hval t ht).1, hv, hn.symm⟩)
          (hfree t h0.le h3.le) (hfree (t + 1) (by omega) (by omega))
    rcases Nat.eq_or_lt_of_le h3 with h3 | h3
    · subst h3; left; exact hDd₂
    · have e1 : D t = C t := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have e2 : D (t + 1) = C (t + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [e1, e2, hsucc t ht]
      exact Or.inr ⟨ss[t], (hval t ht).1, (hval t ht).2, rfl⟩
  have hD0 : ↑(D 0) ⊆ lits T.init := by
    have : D 0 = C 0 := ite_eq_left (Nat.zero_le _)
    rw [this]; simpa [C] using h.1.1
  have hDL : D L = T.goal := by
    have : D L = C L := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; simpa [C] using conf_length hrun
  have hle := h.le_cost hseq hD0 hDL
  have : cost D L < L := cost_lt_of_stutter hd₂ hDd₂
  omega

end STRIPS.OneOne
