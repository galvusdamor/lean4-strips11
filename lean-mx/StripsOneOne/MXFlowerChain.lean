import StripsOneOne.MXFlowerBound

/-!
# The partner case of the pairing-mismatch freeze (HANDOFF.md §46)

When a killing pairing mismatch points the hub-orbit token at a copy `a'` of the *partner*
(`lnext h₀ = cp (!b) a'`), the partner's entry through `a'` is blocked (`blocked`), and its entry
through `!a'` can happen at most once: along the lobe after `a'` the partner sits on at most one
position (`lobe_iter2`, `sum_marks_le`).  So the partner enters its hub at most once and the
deviating flower at most twice in every regular window after the mismatch
(`MDev.partner_freeze`).
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

/-- The lobe after copy `a`, with its states indexed injectively along the hub cycle. -/
lemma lobe_iter2 (b a : Bool) : ∃ N, D.nextP^[N] (D.cp b a) = D.cp b (!a) ∧
    ∃ e : ℕ → ℕ, (∀ j < N, e j < D.len b ∧
        D.st (D.nextP^[j] (D.cp b a)) = D.nxt^[e j] (D.hub b)) ∧
      ∀ i j, i < N → j < N → e i = e j → i = j := by
  have hp := D.pos_pos b
  have hl := D.pos_lt b
  cases a
  · have e0 : D.cp b false = .inl (D.hub b) := by simp [cp]
    refine ⟨D.pos b + 1, by rw [e0, D.nextP_iter_mid]; simp [cp], id, fun j hj => ⟨by simp; omega, ?_⟩,
      fun i j _ _ e => e⟩
    rw [e0, D.nextP_iter_hub b (by omega), st_inl]; rfl
  · have e0 : D.cp b true = .inr b := by simp [cp]
    refine ⟨D.len b - D.pos b, ?_, fun j => if j = 0 then 0 else D.pos b + j,
      fun j hj => ⟨by simp only; split_ifs <;> omega, ?_⟩, fun i j hi hj e => ?_⟩
    · rw [e0, D.nextP_iter_snd b (by omega) (by omega),
        show D.pos b + (D.len b - D.pos b) = D.len b by omega, D.per]
      simp [cp]
    · rw [e0]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [D.nextP_iter_snd b hj0 (by omega), st_inl]
        simp only [show j ≠ 0 by omega, ite_false]
    · simp only at e
      split_ifs at e <;> omega

/-- Along a lobe, a flower sits on at most one position. -/
lemma sum_marks_le (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) (b a : Bool)
    {N : ℕ} {e : ℕ → ℕ} (he : ∀ j < N, e j < D.len b ∧
        D.st (D.nextP^[j] (D.cp b a)) = D.nxt^[e j] (D.hub b))
    (hinj : ∀ i j, i < N → j < N → e i = e j → i = j) :
    ∑ j ∈ Finset.range N, D.mark tw c lk h₀ (.inl (D.nextP^[j] (D.cp b a))) ≤ 1 := by
  classical
  have hle : ∀ j ∈ Finset.range N, D.mark tw c lk h₀ (.inl (D.nextP^[j] (D.cp b a))) ≤
      if c (D.tk b) = D.nxt^[e j] (D.hub b) then 1 else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [mark]
    split_ifs with h1 h2 <;> try omega
    exfalso
    apply h2
    rw [← (he j hj).2, ← h1.2, D.own_iter_nextP, D.st_cp, D.own_hub]
  refine le_trans (Finset.sum_le_sum hle) ?_
  rw [← Finset.card_filter]
  apply Finset.card_le_one.2
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  have := hi.2.symm.trans hj.2
  exact hinj i j hi.1 hj.1 (D.iter_inj b (he i hi.1).1 (he j hj.1).1 this)

section PFreeze

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A killing pairing mismatch towards the partner** (`lnext h₀ = cp (!b) a'`): in every
regular window after it, the partner enters its hub at most once and `b` at most twice. -/
theorem MDev.partner_freeze {tw b c a' : Bool} {A t : ℕ} {h₀ : Pos m}
    (hd : D.MDev tw conf o L b c A t h₀) (hpart : D.lnext tw h₀ = D.cp (!b) a')
    (h : IsShortest I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc)
    (hdead : MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b c)) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    {A'' : ℕ} (hA'' : t + 1 ≤ A'') (hA''L : A'' ≤ L)
    (hreg : D.Reg tw conf o (t + 1) A'' (D.cp b c)) :
    nEnt o (D.tk (!b)) (D.hub (!b)) (t + 1) A'' ≤ 1 ∧
      nEnt o (D.tk b) (D.hub b) (t + 1) A'' ≤ 2 := by
  classical
  have htL := hd.tL
  have hAt := hd.lt
  obtain ⟨i, hi⟩ := MDev.kills D hd h hown hvalA lk hlk hnext (D.hub_lnext_symm tw b c) hc
    hdead hlive
  have hcb : conf (t + 1) (D.tk b) = D.head b c := conf_entry h.1 htL hd.dep
  have hlobe' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
    intro b''
    rcases bool_cases b'' b with rfl | rfl
    · rw [hcb]; exact D.head_ne_hub _ _ _
    · exact MDev.partner_off D hd h.1 (t + 1) (by omega) le_rfl
  have hnext' := (D.lkT_spec tw h hown (A' := t + 1) (by omega) (by omega) hvalA lk hlk hnext
    h₀).2.2
  have h1 : D.cnt conf o (t + 1) A'' (D.cp (!b) a') = 0 := by
    have := D.blocked tw h hown hA''L hlobe' _ hnext' hreg hc hdead i
    rw [hi] at this
    change D.cnt conf o (t + 1) A'' (D.lnext tw h₀) = 0 at this
    rwa [hpart] at this
  have h2 : D.cnt conf o (t + 1) A'' (D.cp (!b) (!a')) ≤ 1 := by
    obtain ⟨N, hN, e, he, hinj⟩ := D.lobe_iter2 (!b) a'
    have := D.chain_dom tw h hown hA''L hlobe' _ hnext' hreg hA'' le_rfl (D.cp (!b) a') N
    rw [hN, h1] at this
    have := D.sum_marks_le tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b c)
      (!b) a' he hinj
    omega
  have hX := D.nEnt_hub h.1 hown (A := t + 1) hA''L (!b)
  have e0 : D.cnt conf o (t + 1) A'' (.inl (D.hub (!b))) + D.cnt conf o (t + 1) A'' (.inr (!b)) =
      D.cnt conf o (t + 1) A'' (D.cp (!b) a') + D.cnt conf o (t + 1) A'' (D.cp (!b) (!a')) := by
    cases a' <;> simp [cp, add_comm]
  have hY := D.hub_alternation h b (t + 1) A'' hA''L
  omega

/-- **Flower entries in a regular window**, hub entries at most `K`. -/
theorem flower_ent_leK (K : ℕ) (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {T : ℕ} (hTL : T ≤ L)
    (hlobe : ∀ b, conf T (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf T (I.owner s) ≠ s → conf T (I.owner s') ≠ s' →
      ∀ a, T ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, T ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o T L h₀) (b : Bool)
    (hhub : nEnt o (D.tk b) (D.hub b) T L ≤ K)
    {s : Fin m} (hs : ∃ j < D.len b, s = D.nxt^[j] (D.hub b)) :
    nEnt o (D.tk b) s T L ≤ K + D.len b := by
  obtain ⟨j, hj, rfl⟩ := hs
  have hX := D.nEnt_hub h.1 hown (A := T) le_rfl b
  have hc0 : D.cnt conf o T L (D.cp b false) ≤ K := by simp only [cp]; simp at hX ⊢; omega
  have hc1 : D.cnt conf o T L (D.cp b true) ≤ K := by simp only [cp]; simp at hX ⊢; omega
  have hsum : ∀ (i : Pos m) (n : ℕ), D.cnt conf o T L (D.nextP^[n] i) ≤
      D.cnt conf o T L i + n := by
    intro i n
    have := D.chain_dom tw h hown le_rfl hlobe lk hnext hreg hTL le_rfl i n
    have h2 : ∑ j ∈ Finset.range n, D.mark tw (conf T) lk h₀ (.inl (D.nextP^[j] i)) ≤ n := by
      have := Finset.sum_le_card_nsmul (Finset.range n)
        (fun j => D.mark tw (conf T) lk h₀ (.inl (D.nextP^[j] i))) 1
        (fun j _ => D.mark_inl_le tw _ lk h₀ _)
      simpa using this
    omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [Function.iterate_zero, id]; omega
  have hnh : ∀ b', D.nxt^[j] (D.hub b) ≠ D.hub b' := fun b' => D.iter_ne_hub b b' hj0 hj
  have hown' : I.owner (D.nxt^[j] (D.hub b)) = D.tk b := by rw [D.own_iter, D.own_hub]
  rw [← hown', ← D.cnt_inl h.1 hown (A := T) le_rfl hnh]
  by_cases hjp : j ≤ D.pos b
  · have e : (.inl (D.nxt^[j] (D.hub b)) : Pos m) = D.nextP^[j] (D.cp b false) := by
      rw [show D.cp b false = .inl (D.hub b) by simp [cp], D.nextP_iter_hub b hjp]
    rw [e]
    have := hsum (D.cp b false) j
    omega
  · have e : (.inl (D.nxt^[j] (D.hub b)) : Pos m) = D.nextP^[j - D.pos b] (D.cp b true) := by
      rw [show D.cp b true = .inr b by simp [cp], D.nextP_iter_snd b (by omega) (by omega),
        show D.pos b + (j - D.pos b) = j by omega]
    rw [e]
    have := hsum (D.cp b true) (j - D.pos b)
    omega

/-- **Frozen runs are short**, hub entries at most `K` per flower. -/
theorem frozen_boundK (K : ℕ) (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {T : ℕ} (hTL : T ≤ L)
    (hlobe : ∀ b, conf T (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf T (I.owner s) ≠ s → conf T (I.owner s') ≠ s' →
      ∀ a, T ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, T ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o T L h₀)
    (hhub : ∀ b, nEnt o (D.tk b) (D.hub b) T L ≤ K)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o L ≤ nMoves o T + m * (D.len false + D.len true + 2 * δ + K + 4) := by
  classical
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have hfl : ∀ b s, I.owner s = D.tk b → nEnt o (D.tk b) s T L ≤ K + D.len b :=
    fun b s hs => D.flower_ent_leK K tw h hown' hTL hlobe lk hnext hreg b (hhub b) (hcyc b s hs)
  have hlen : ∀ b, D.len b ≤ D.len false + D.len true := by
    intro b; cases b <;> omega
  -- the cycle token twinned to `ℓ`
  have hl1 : nEnt o (I.owner ℓ') ℓ' T L ≤ nEnt o (D.tk b₀) ℓ T L + 1 :=
    nEnt_twin_le D.symm h (D.symm _ _ hℓ) hℓo
      (fun e => D.noself _ _ hℓ (by rw [hℓo, e])) T L le_rfl
  have hl2 := hfl b₀ ℓ hℓo
  have hbound : ∀ s, nEnt o (I.owner s) s T L ≤ D.len false + D.len true + 2 * δ + K + 4 := by
    intro s
    by_cases hf : ∃ b, I.owner s = D.tk b
    · obtain ⟨b, hb⟩ := hf
      have := hfl b s hb
      rw [hb]
      have := hlen b
      omega
    · push Not at hf
      have hz := hC _ hf
      obtain ⟨d, hd, hw⟩ := hconn _ hℓC _ hz
      have := nEnt_within_win D.symm h hown hS (a := T) le_rfl hℓC (s' := ℓ') rfl _ d hw s rfl
      have := hlen b₀
      omega
  rw [nMoves_eq_add_sum h.1 hTL]
  have := Finset.sum_le_card_nsmul Finset.univ (fun s => nEnt o (I.owner s) s T L)
    (D.len false + D.len true + 2 * δ + K + 4) (fun s _ => hbound s)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega


/-- **After a killing pairing mismatch** (partner case), either a later hub event is irregular, or
the run makes at most `m · (len X + len Y + 2δ + 5)` more moves. -/
theorem MDev.partner_frozen_tail {tw b c a' : Bool} {A t : ℕ} {h₀ : Pos m}
    (hd : D.MDev tw conf o L b c A t h₀) (hpart : D.lnext tw h₀ = D.cp (!b) a')
    (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc)
    (hdead : MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b c)) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    (hreg : D.Reg tw conf o (t + 1) L (D.cp b c))
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o L ≤ nMoves o (t + 1) + m * (D.len false + D.len true + 2 * δ + 6) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have htL := hd.tL
  have hcb : conf (t + 1) (D.tk b) = D.head b c := conf_entry h.1 htL hd.dep
  have hlobe' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
    intro b''
    rcases bool_cases b'' b with rfl | rfl
    · rw [hcb]; exact D.head_ne_hub _ _ _
    · exact MDev.partner_off D hd h.1 (t + 1) (by have := hd.lt; omega) le_rfl
  have hnext' := (D.lkT_spec tw h hown' (A' := t + 1) (by have := hd.lt; omega) (by omega)
    hvalA lk hlk hnext h₀).2.2
  obtain ⟨f1, f2⟩ := MDev.partner_freeze D hd hpart h hown' hvalA lk hlk hnext hc hdead hlive
    (by omega) le_rfl hreg
  have hhub : ∀ b', nEnt o (D.tk b') (D.hub b') (t + 1) L ≤ 2 := by
    intro b'
    rcases bool_cases b' b with rfl | rfl
    · exact f2
    · omega
  exact D.frozen_boundK 2 tw h hown (by omega) hlobe' _ hnext' hreg hhub hcyc hS hconn hC hℓ hℓo hℓC


end PFreeze

end FlowerFold

end MX
