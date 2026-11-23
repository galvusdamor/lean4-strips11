import StripsOneOne.MXFlowerTheorem
import StripsOneOne.MXLobeCount

/-!
# Frozen flower folds have short tails (HANDOFF.md §46, step 3 of the two-lobe theorem)

After a killing deviation (`Dev.freeze`, `MXFlowerTheorem.lean`) the deviating flower never
enters its hub again and the partner enters its hub at most once, as long as no further hub
event is irregular.  Here we show that such a frozen run is short, under the rigidity
hypotheses of `nEnt_rigid_win`.

* `flower_ent_le`: in a regular window from an off-hub cut `T`, a flower whose hub is entered at
  most once enters each of its states at most `1 + len` times.  Its states lie on its fold cycle
  (`hcyc`), and `chain_dom` runs from the hub copies.
* **`frozen_bound`** (2b): if moreover the hub of each flower is entered at most once on
  `[T, L)`, every other token belongs to a set `C` of cycle tokens joined within `δ`, and some
  flower state is twinned into `C`, then
  `nMoves L ≤ nMoves T + m · (len X + len Y + 2δ + 5)`.
* **`Dev.frozen_tail`**: the same bound after a killing deviation, if the rest of the run is
  regular.  So a killing deviation is followed by an irregular hub event, or the run ends within
  `m · (len X + len Y + 2δ + 5)` moves.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section Frozen

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma mark_inl_le (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) (i : Pos m) :
    D.mark tw c lk h₀ (.inl i) ≤ 1 := by
  simp only [mark]
  split_ifs <;> omega

/-- **Flower entries in a regular window.** -/
theorem flower_ent_le (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {T : ℕ} (hTL : T ≤ L)
    (hlobe : ∀ b, conf T (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf T (I.owner s) ≠ s → conf T (I.owner s') ≠ s' →
      ∀ a, T ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, T ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o T L h₀) (b : Bool)
    (hhub : nEnt o (D.tk b) (D.hub b) T L ≤ 1)
    {s : Fin m} (hs : ∃ j < D.len b, s = D.nxt^[j] (D.hub b)) :
    nEnt o (D.tk b) s T L ≤ 1 + D.len b := by
  obtain ⟨j, hj, rfl⟩ := hs
  have hX := D.nEnt_hub h.1 hown (A := T) le_rfl b
  have hc0 : D.cnt conf o T L (D.cp b false) ≤ 1 := by simp only [cp]; simp at hX ⊢; omega
  have hc1 : D.cnt conf o T L (D.cp b true) ≤ 1 := by simp only [cp]; simp at hX ⊢; omega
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

/-- **Frozen runs are short** (2b). -/
theorem frozen_bound (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {T : ℕ} (hTL : T ≤ L)
    (hlobe : ∀ b, conf T (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf T (I.owner s) ≠ s → conf T (I.owner s') ≠ s' →
      ∀ a, T ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, T ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o T L h₀)
    (hhub : ∀ b, nEnt o (D.tk b) (D.hub b) T L ≤ 1)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o L ≤ nMoves o T + m * (D.len false + D.len true + 2 * δ + 5) := by
  classical
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have hfl : ∀ b s, I.owner s = D.tk b → nEnt o (D.tk b) s T L ≤ 1 + D.len b :=
    fun b s hs => D.flower_ent_le tw h hown' hTL hlobe lk hnext hreg b (hhub b) (hcyc b s hs)
  have hlen : ∀ b, D.len b ≤ D.len false + D.len true := by
    intro b; cases b <;> omega
  -- the cycle token twinned to `ℓ`
  have hl1 : nEnt o (I.owner ℓ') ℓ' T L ≤ nEnt o (D.tk b₀) ℓ T L + 1 :=
    nEnt_twin_le D.symm h (D.symm _ _ hℓ) hℓo
      (fun e => D.noself _ _ hℓ (by rw [hℓo, e])) T L le_rfl
  have hl2 := hfl b₀ ℓ hℓo
  have hbound : ∀ s, nEnt o (I.owner s) s T L ≤ D.len false + D.len true + 2 * δ + 5 := by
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
    (D.len false + D.len true + 2 * δ + 5) (fun s _ => hbound s)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- **After a killing deviation**, either some later hub event is irregular, or the rest of the
run is short: if `[t + 1, L)` is regular, the run makes at most
`m · (len X + len Y + 2δ + 5)` moves after `t + 1`. -/
theorem Dev.frozen_tail {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}
    (hd : D.Dev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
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
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b (!c))) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    (hreg : D.Reg tw conf o (t + 1) L (D.cp b (!c)))
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o L ≤ nMoves o (t + 1) + m * (D.len false + D.len true + 2 * δ + 5) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have htL := hd.tL
  have hcb : conf (t + 1) (D.tk b) = D.head b (!c) := conf_entry h.1 htL hd.dev
  have hlobe' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
    intro b''
    rcases bool_cases b'' b with rfl | rfl
    · rw [hcb]; exact D.head_ne_hub _ _ _
    · exact Dev.partner_off D hd h.1 (t + 1) (by have := hd.lt; omega) le_rfl
  have hnext' := (D.lkT_spec tw h hown' (A' := t + 1) (by have := hd.lt; omega) (by omega)
    hvalA lk hlk hnext h₀).2.2
  obtain ⟨f1, f2⟩ := Dev.freeze D hd h hown' hvalA lk hlk hnext hc hdead hlive (by omega) le_rfl hreg
  have hhub : ∀ b', nEnt o (D.tk b') (D.hub b') (t + 1) L ≤ 1 := by
    intro b'
    rcases bool_cases b' b with rfl | rfl
    · omega
    · exact f2
  exact D.frozen_bound tw h hown (by omega) hlobe' _ hnext' hreg hhub hcyc hS hconn hC hℓ hℓo hℓC

end Frozen

end FlowerFold

end MX
