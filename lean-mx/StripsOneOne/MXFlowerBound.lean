import StripsOneOne.MXFlowerAssembly

/-!
# Freezing after a pairing mismatch (HANDOFF.md §46)

The analogue of `Dev.freeze` / `Dev.frozen_tail` for the pairing-mismatch event `MDev`, in the
case where the hub-orbit token pointed to the *other* copy of the same flower
(`lnext h₀ = x^{!c}`).  Then the flower is pinned automatically: it has just started lobe `c`,
so its other entry lies a lobe further.  The case where `lnext h₀` is a copy of the partner needs
a hypothesis on the partner's position and is left open.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section MFreeze

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A killing pairing mismatch freezes the flower** (self case `lnext h₀ = x^{!c}`): in every
regular window after it, `b` never enters its hub and the partner enters at most once. -/
theorem MDev.freeze {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}
    (hd : D.MDev tw conf o L b c A t h₀) (hself : D.lnext tw h₀ = D.cp b (!c))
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
    nEnt o (D.tk b) (D.hub b) (t + 1) A'' = 0 ∧
      nEnt o (D.tk (!b)) (D.hub (!b)) (t + 1) A'' ≤ 1 := by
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
  have h1 : D.cnt conf o (t + 1) A'' (D.cp b (!c)) = 0 := by
    have := D.blocked tw h hown hA''L hlobe' _ hnext' hreg hc hdead i
    rw [hi] at this
    change D.cnt conf o (t + 1) A'' (D.lnext tw h₀) = 0 at this
    rwa [hself] at this
  have h2 : D.cnt conf o (t + 1) A'' (D.cp b c) = 0 := by
    obtain ⟨N, hN, hst⟩ := D.lobe_iter b (!c)
    rw [Bool.not_not] at hN hst
    have := D.chain_dom tw h hown hA''L hlobe' _ hnext' hreg hA'' le_rfl (D.cp b (!c)) N
    rw [hN, h1, Finset.sum_eq_zero] at this
    · omega
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [mark]
      rw [ite_eq_right]
      rintro ⟨-, e⟩
      rw [D.own_iter_nextP, D.st_cp, D.own_hub, hcb] at e
      exact hst j hj e.symm
  have hX := D.nEnt_hub h.1 hown (A := t + 1) hA''L b
  have e0 : D.cnt conf o (t + 1) A'' (.inl (D.hub b)) + D.cnt conf o (t + 1) A'' (.inr b) =
      D.cnt conf o (t + 1) A'' (D.cp b c) + D.cnt conf o (t + 1) A'' (D.cp b (!c)) := by
    cases c <;> simp [cp, add_comm]
  have hY := D.hub_alternation h (!b) (t + 1) A'' hA''L
  rw [Bool.not_not] at hY
  omega

/-- **After a killing pairing mismatch** (self case), either a later hub event is irregular, or
the run makes at most `m · (len X + len Y + 2δ + 5)` more moves. -/
theorem MDev.frozen_tail {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}
    (hd : D.MDev tw conf o L b c A t h₀) (hself : D.lnext tw h₀ = D.cp b (!c))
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
    nMoves o L ≤ nMoves o (t + 1) + m * (D.len false + D.len true + 2 * δ + 5) := by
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
  obtain ⟨f1, f2⟩ := MDev.freeze D hd hself h hown' hvalA lk hlk hnext hc hdead hlive
    (by omega) le_rfl hreg
  have hhub : ∀ b', nEnt o (D.tk b') (D.hub b') (t + 1) L ≤ 1 := by
    intro b'
    rcases bool_cases b' b with rfl | rfl
    · omega
    · exact f2
  exact D.frozen_bound tw h hown (by omega) hlobe' _ hnext' hreg hhub hcyc hS hconn hC hℓ hℓo hℓC

end MFreeze

end FlowerFold

end MX
