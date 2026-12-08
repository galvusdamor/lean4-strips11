import StripsOneOne.MXFlowerDead

/-!
# Dead stretches and lobe switches (HANDOFF.md §46, steps (3.3)–(3.4))

`Core` collects the hypotheses of the two-lobe minimal core on a cheapest run: `C` consists of
cycle tokens joined within `δ` and contains every token except the flowers, the flowers are not
in `C`, flower states lie on the fold cycles, and each lobe has a state twinned into `C`.

**Rigidity on windows.**
* `lobe_state_head`, `hub_le_heads`: a lobe state and its lobe head are entered equally often up
  to one; hub entries are at most lobe starts plus one.
* `Core.C_bound`: if every `C` state is entered at most `K` times on `[T, B)`, the window has at
  most `m · (2δ + 2K + 9)` moves.
* **`Core.one_bound`**: if a *single* state is entered at most `K` times on `[T, B)`, the window
  has at most `m · (6δ + 2K + 17)` moves.
* **`Core.switch_free`** (3.4): if on `[T, B)` each flower starts only one of its lobes (no lobe
  switch), the window has at most `m · (4δ + 10)` moves (`lobe_block_zero` plus `hub_boundK`).

**Dead windows.**
* **`Core.dead_regular`**: from *any* off-hub cut with an admissible fold marking that has a
  token-free circuit, every regular window has at most `m · (6δ + 17)` moves.  So the
  "persisting dead circuit" outcome of `next_event` is no longer special.
* **`Core.next_live_or_short`**: from any admissible off-hub cut, the first irregular hub event
  is one of two things.  It may start a final stay, leaving a tail of at most `m · (2δ + 5)`
  moves.  Or it belongs to an irregular hub stay `[A, t]`; after that stay the marking is either
  live, or every regular window has at most `m · (6δ + 17)` moves.  No liveness is assumed at the
  cut.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

/-- The hypotheses of the **two-lobe minimal core** on a cheapest run: every token other than
the flowers belongs to a set `C` of cycle tokens joined within `δ`, the flowers are not in `C`,
their states lie on their fold cycles, and each lobe has a state twinned into `C`. -/
structure Core (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (C : Finset (Fin k)) (nxtC : Fin k → Fin m → Fin m) (δ : ℕ) : Prop where
  short : IsShortest I conf o L
  own : ∀ t z, I.owner (conf t z) = z
  cyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b)
  S : ∀ z ∈ C, I.CycleTok z (nxtC z)
  conn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d
  inC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C
  outC : ∀ b, D.tk b ∉ C
  lobeC : ∀ b a, ∃ j, 0 < j ∧ j < D.len b ∧ decide (D.pos b < j) = a ∧
    ∃ s', I.twin (D.nxt^[j] (D.hub b)) = some s' ∧ I.owner s' ∈ C

section Core

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} {δ : ℕ}

lemma Core.own' (hc : D.Core conf o L C nxtC δ) : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z :=
  fun t _ z => hc.own t z

/-- `hub_boundK` under the core hypotheses. -/
lemma Core.hub_bound (hc : D.Core conf o L C nxtC δ) (K : ℕ) {T B : ℕ} (hTB : T ≤ B)
    (hBL : B ≤ L) (hhub : ∀ b, nEnt o (D.tk b) (D.hub b) T B ≤ K) :
    nMoves o B ≤ nMoves o T + m * (2 * δ + K + 4) := by
  obtain ⟨j, -, -, -, s', hs', hsC⟩ := hc.lobeC false false
  exact D.hub_boundK K hc.short hc.own hTB hBL hhub hc.cyc hc.S hc.conn hc.inC hs'
    (by rw [D.own_iter, D.own_hub]) hsC

/-- A lobe state and the head of its lobe are entered equally often up to one. -/
lemma lobe_state_head (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b : Bool) {j : ℕ} (h0 : 0 < j) (hj : j < D.len b) :
    nEnt o (D.tk b) (D.head b (decide (D.pos b < j))) T B ≤
        nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) T B + 1 ∧
      nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) T B ≤
        nEnt o (D.tk b) (D.head b (decide (D.pos b < j))) T B + 1 := by
  obtain ⟨i, hi, hp, e, he, hinj⟩ := D.lobe_param b (decide (D.pos b < j)) h0 hj rfl
  have f := D.lobe_flow h hown hTB hBL b _ hi he hinj
  rw [hp, D.cnt_inl h hown hBL (fun b' => D.iter_ne_hub b b' h0 hj), D.own_iter, D.own_hub,
    D.nextP_cp_head, D.cnt_inl h hown hBL (D.head_ne_hub _ _), D.own_head] at f
  exact f

/-- Hub entries are bounded by lobe starts plus one. -/
lemma hub_le_heads (h : IsRun I conf o L) {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b : Bool) :
    nEnt o (D.tk b) (D.hub b) T B ≤
      nEnt o (D.tk b) (D.head b false) T B + nEnt o (D.tk b) (D.head b true) T B + 1 := by
  classical
  have fl := nEnt_flow h (D.tk b) (D.hub b) hTB hBL
  have hex : nExit conf o (D.tk b) (D.hub b) T B ≤
      nEnt o (D.tk b) (D.head b false) T B + nEnt o (D.tk b) (D.head b true) T B := by
    unfold nExit nEnt entSet
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro r
    simp only [Finset.mem_filter, Finset.mem_union]
    rintro ⟨hr, hc, s', ho⟩
    rcases D.dep_to h (by rw [Finset.mem_Ico] at hr; omega) hc ho with e | e <;> rw [e] at ho
    · exact Or.inl ⟨hr, ho⟩
    · exact Or.inr ⟨hr, ho⟩
  split_ifs at fl <;> omega

/-- **Bounded `C` gives a short window.** -/
lemma Core.C_bound (hc : D.Core conf o L C nxtC δ) {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L)
    {K : ℕ} (hK : ∀ s, I.owner s ∈ C → nEnt o (I.owner s) s T B ≤ K) :
    nMoves o B ≤ nMoves o T + m * (2 * δ + 2 * K + 9) := by
  have hown' := Core.own' D hc
  have hhead : ∀ b a, nEnt o (D.tk b) (D.head b a) T B ≤ K + 2 := by
    intro b a
    obtain ⟨j, h0, hj, ha, s', hs', hsC⟩ := hc.lobeC b a
    have f := (D.lobe_state_head hc.short.1 hown' hTB hBL b h0 hj).1
    rw [ha] at f
    have t1 := nEnt_twin_le D.symm hc.short hs' rfl (u := D.tk b)
      (fun e => hc.outC b (by rw [← e]; exact hsC)) T B hBL
    have := hK s' hsC
    omega
  apply Core.hub_bound D hc (2 * K + 5) hTB hBL
  intro b
  have := D.hub_le_heads hc.short.1 hTB hBL b
  have := hhead b false
  have := hhead b true
  omega

/-- **One rarely entered state makes the window short** (global rigidity): if some state is
entered at most `K` times on `[T, B)`, the run makes at most `m · (6δ + 2K + 17)` moves there. -/
theorem Core.one_bound (hc : D.Core conf o L C nxtC δ) {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L)
    {s : Fin m} {K : ℕ} (hs : nEnt o (I.owner s) s T B ≤ K) :
    nMoves o B ≤ nMoves o T + m * (6 * δ + 2 * K + 17) := by
  have hown' := Core.own' D hc
  -- a bounded state of `C` bounds all of `C`
  have hCb : ∀ {s₀ : Fin m} {K₀ : ℕ}, I.owner s₀ ∈ C → nEnt o (I.owner s₀) s₀ T B ≤ K₀ →
      nMoves o B ≤ nMoves o T + m * (6 * δ + 2 * K₀ + 11) := by
    intro s₀ K₀ h0 hK0
    have := Core.C_bound D hc hTB hBL (K := K₀ + 2 * δ + 1) (fun s hsC => by
      obtain ⟨d, hd, hw⟩ := hc.conn _ h0 _ hsC
      have := nEnt_within_win D.symm hc.short hc.own hc.S (a := T) hBL h0 (s' := s₀) rfl _ d hw
        s rfl
      omega)
    have : m * (2 * δ + 2 * (K₀ + 2 * δ + 1) + 9) = m * (6 * δ + 2 * K₀ + 11) := by ring
    omega
  by_cases hf : ∃ b, I.owner s = D.tk b
  · obtain ⟨b, hb⟩ := hf
    obtain ⟨j, hj, rfl⟩ := hc.cyc b s hb
    rw [hb] at hs
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · -- the hub
      have := Core.hub_bound D hc (K + 1) hTB hBL (fun b' => by
        rcases bool_cases b' b with rfl | rfl
        · simp only [Function.iterate_zero, id] at hs; omega
        · have := D.hub_alternation hc.short (!b) T B hBL
          rw [Bool.not_not] at this
          simp only [Function.iterate_zero, id] at hs
          omega)
      have : m * (2 * δ + (K + 1) + 4) ≤ m * (6 * δ + 2 * K + 17) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · -- a lobe state: its lobe head, then the twinned state of that lobe
      obtain ⟨j', h0', hj', ha', s', hs', hsC⟩ := hc.lobeC b (decide (D.pos b < j))
      have f1 := (D.lobe_state_head hc.short.1 hown' hTB hBL b hj0 hj).1
      have f2 := (D.lobe_state_head hc.short.1 hown' hTB hBL b h0' hj').2
      rw [ha'] at f2
      have t1 := nEnt_twin_le D.symm hc.short (D.symm _ _ hs') (by rw [D.own_iter, D.own_hub])
        (fun e => hc.outC b (by rw [e]; exact hsC)) T B hBL
      have := hCb (K₀ := K + 3) hsC (by omega)
      have : m * (6 * δ + 2 * (K + 3) + 11) = m * (6 * δ + 2 * K + 17) := by ring
      omega
  · push Not at hf
    have := hCb (K₀ := K) (hc.inC _ hf) hs
    have : m * (6 * δ + 2 * K + 11) ≤ m * (6 * δ + 2 * K + 17) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Windows without lobe switches are short** (3.4): if on `[T, B)` each flower starts only one
of its lobes, the run makes at most `m · (4δ + 10)` moves there. -/
theorem Core.switch_free (hc : D.Core conf o L C nxtC δ) {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L)
    (hsw : ∀ b, ∃ a, nEnt o (D.tk b) (D.head b (!a)) T B = 0) :
    nMoves o B ≤ nMoves o T + m * (4 * δ + 10) := by
  have := Core.hub_bound D hc (2 * δ + 6) hTB hBL (fun b => by
    obtain ⟨a, ha⟩ := hsw b
    obtain ⟨j₁, h01, hj1, ha1, s₁', ht1, h1C⟩ := hc.lobeC b a
    obtain ⟨j₂, h02, hj2, ha2, s₂', ht2, h2C⟩ := hc.lobeC b (!a)
    have := D.lobe_block_zero hc.short hc.own hc.S hc.conn b a (hc.outC b) h01 hj1 ha1 h02 hj2
      ha2 ht1 h1C ht2 h2C hTB hBL ha
    have := D.hub_le_heads hc.short.1 hTB hBL b
    cases a <;> simp only [Bool.not_false, Bool.not_true] at ha <;> omega)
  have : m * (2 * δ + (2 * δ + 6) + 4) = m * (4 * δ + 10) := by ring
  omega

/-- **Dead regular windows are short** (from any dead cut, not only after a killing event): if the
admissible fold marking at an off-hub cut `T` has a token-free circuit and `[T, B)` is regular,
the run makes at most `m · (6δ + 17)` moves there.  The circuit's transitions never fire
(`blocked`); a dead hub copy freezes the fold (`freeze_of_zero`), a dead lobe or `C` state bounds
everything by rigidity (`Core.one_bound`). -/
theorem Core.dead_regular (hc : D.Core conf o L C nxtC δ) (tw : Bool) {T B : ℕ} (hTB : T ≤ B)
    (hBL : B ≤ L) (hlobe : ∀ b, conf T (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf T (I.owner s) ≠ s → conf T (I.owner s') ≠ s' →
      ∀ a, T ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, T ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o T B h₀) {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl}
    (hcirc : (D.fold tw).net.IsCircuit cc)
    (hdead : MarkedGraph.Net.tok (D.mark tw (conf T) lk h₀) cc = 0) :
    nMoves o B ≤ nMoves o T + m * (6 * δ + 17) := by
  have hown' := Core.own' D hc
  have hz := D.blocked tw hc.short hown' hBL hlobe lk hnext hreg hcirc hdead 0
  by_cases hh : D.Hub ((D.fold tw).net.outT (cc 0))
  · obtain ⟨b, a, e⟩ := D.cp_of_hub hh
    rw [e] at hz
    obtain ⟨f1, f2⟩ := D.freeze_of_zero tw hc.short hown' hTB hBL hlobe lk hnext hreg hz
    have := Core.hub_bound D hc 2 hTB hBL (fun b' => by
      rcases bool_cases b' b with rfl | rfl <;> omega)
    have : m * (2 * δ + 2 + 4) ≤ m * (6 * δ + 17) := Nat.mul_le_mul_left _ (by omega)
    omega
  · obtain ⟨s, e, hs⟩ := D.exists_inl_of_not_hub hh
    rw [e, D.cnt_inl hc.short.1 hown' hBL hs] at hz
    have := Core.one_bound D hc hTB hBL (K := 0) (le_of_eq hz)
    simpa using this

/-- **One step of the chain from an arbitrary admissible cut.**  Let `A₀` be an off-hub cut with
an admissible fold marking `(tw, lk, h₀)` and `r` the first irregular hub event after it.  Then
either `r` starts a final hub stay and the run ends within `m · (2δ + 5)` moves, or `r` belongs to
an irregular hub stay `[A, t]` (`Irr`) after which the transported marking is live, or every
regular window after it has at most `m · (6δ + 17)` moves. -/
theorem Core.next_live_or_short (hc : D.Core conf o L C nxtC δ) (tw : Bool)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {A₀ r : ℕ} (hA₀r : A₀ ≤ r) (hrL : r < L) (hlobe : ∀ b, conf A₀ (D.tk b) ≠ D.hub b)
    {h₀ : Pos m} (hh₀ : D.Hub h₀) (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A₀ (I.owner s) ≠ s ∧ conf A₀ (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A₀ (I.owner s) ≠ s → conf A₀ (I.owner s') ≠ s' →
      ∀ a, A₀ ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A₀ ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (hreg : D.Reg tw conf o A₀ r h₀) (hirr : ¬ D.Reg tw conf o A₀ (r + 1) h₀) :
    (∃ b, o r = some (D.tk b, D.hub b) ∧ nMoves o L ≤ nMoves o (r + 1) + m * (2 * δ + 5)) ∨
    ∃ b c A t post, A₀ ≤ A ∧ A ≤ r ∧ r ≤ t ∧
      D.Irr tw conf o L b c A t (D.orb conf o A₀ h₀ A) post ∧
      ((∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc) ∨
        (∀ A'', t + 1 ≤ A'' → A'' ≤ L → D.Reg tw conf o (t + 1) A'' post →
          nMoves o A'' ≤ nMoves o (t + 1) + m * (6 * δ + 17))) := by
  have hown' := Core.own' D hc
  obtain ⟨j, -, -, -, s', hs', hsC⟩ := hc.lobeC false false
  have key : ∀ b c A t post, A₀ ≤ A → A ≤ r → o A = some (D.tk b, D.hub b) →
      D.Irr tw conf o L b c A t (D.orb conf o A₀ h₀ A) post →
      ((∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc) ∨
        (∀ A'', t + 1 ≤ A'' → A'' ≤ L → D.Reg tw conf o (t + 1) A'' post →
          nMoves o A'' ≤ nMoves o (t + 1) + m * (6 * δ + 17))) := by
    intro b c A t post h1 h2 he hi
    have hlt := Irr.lt D hi
    have spec := D.lkT_spec tw hc.short hown' h1 (by omega) (hval A₀) lk hlk hnext h₀
    have spec2 := D.lkT_spec tw hc.short hown' (A := A) (A' := t + 1) (by omega) (by omega)
      (hval A) _ spec.2.1 spec.2.2 (D.orb conf o A₀ h₀ A)
    by_cases hall : ∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
        1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
          (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
          post) cc
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨n, cc, hcirc, h0⟩ := hall
      intro A'' hA'' hA''L hreg'
      exact Core.dead_regular D hc tw hA'' hA''L (Irr.lobe D hi hc.short.1) _ spec2.2.2 hreg'
        hcirc (by omega)
  obtain ⟨b, hb⟩ := D.classify tw hc.short.1 hown' hA₀r hrL hlobe hh₀ hreg hirr
  rcases hb with ⟨A, c, h1, h2, hd⟩ | ⟨c, t, hm | hm⟩ | ⟨he, hst⟩
  · exact Or.inr ⟨b, c, A, r, _, h1, h2.le, le_rfl, Or.inl ⟨hd, rfl⟩,
      key b c A r _ h1 h2.le hd.ent (Or.inl ⟨hd, rfl⟩)⟩
  · exact Or.inr ⟨b, c, r, t, _, hA₀r, le_rfl, hm.lt.le, Or.inr (Or.inl ⟨hm, rfl⟩),
      key b c r t _ hA₀r le_rfl hm.ent (Or.inr (Or.inl ⟨hm, rfl⟩))⟩
  · exact Or.inr ⟨b, c, r, t, _, hA₀r, le_rfl, hm.lt.le, Or.inr (Or.inr ⟨hm, rfl⟩),
      key b c r t _ hA₀r le_rfl hm.ent (Or.inr (Or.inr ⟨hm, rfl⟩))⟩
  · exact Or.inl ⟨b, he, D.final_stay_tail hc.short hc.own hrL he hst hc.cyc hc.S hc.conn hc.inC
      hs' (by rw [D.own_iter, D.own_hub]) hsC⟩

end Core

end FlowerFold

end MX
