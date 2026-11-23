import StripsOneOne.MXFlowerBlocks

/-!
# Dead stretches of the flower fold (HANDOFF.md §46, step (3.3))

`MXFlowerBlocks.lean` classified the first irregular hub event after an off-hub cut (`classify`)
and proved that each kind of killing event freezes the fold.  Here the pieces are combined into
one step of the chain argument.

**Hub-bounded windows** (no regularity needed).
* `head_le_exit`, `flower_le_hub`: on every window each state of a flower is entered at most
  twice more often than its hub (lobe flow, `lobe_flow`).
* **`hub_boundK`**: if each hub is entered at most `K` times on `[T, B)`, the run makes at most
  `m · (2δ + K + 4)` moves there.  This improves `frozen_boundK`, with no `len` term and no
  regularity or off-hub hypothesis.
* **`final_stay_tail`** (the third case of `classify`): a flower that enters its hub and never
  leaves leaves at most `m · (2δ + 5)` moves for the rest of the run.

**Irregular hub stays.**
* `Irr`: a `Dev`, `MDev` or `CDev`, with the hub-orbit token `post` after it.
* **`Irr.freeze`**: after a killing irregular stay, each hub is entered at most twice in every
  regular window.  The `MDev` case splits into the self and partner cases.
* **`Irr.dead_tail`**: such a regular window has at most `m · (2δ + 6)` moves.

**The chain step** (3.3).
* **`first_event`**: from a live admissible off-hub cut, the first irregular event is a final
  stay with a short tail, or an irregular stay after which the marking is live again or every
  regular window is short.
* **`next_event`**: the same from an arbitrary admissible cut.  A third outcome remains: every
  circuit dead after the stay was already dead at the cut (a persisting dead circuit).
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section HubBound

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Every start of a lobe is an exit from the hub. -/
lemma head_le_exit (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hBL : B ≤ L) (b a : Bool) :
    nEnt o (D.tk b) (D.head b a) T B ≤ nExit conf o (D.tk b) (D.hub b) T B := by
  have e := D.cnt_inl h hown (A := T) hBL (D.head_ne_hub b a)
  rw [D.own_head] at e
  rw [← e]
  unfold cnt nExit
  apply Finset.card_le_card
  intro r
  simp only [Finset.mem_filter, st_inl, D.own_head, D.prev_head, D.st_cp]
  rintro ⟨hr, ho, hc⟩
  exact ⟨hr, hc, _, ho⟩

/-- **Flower states are bounded by hub entries** on every window, without any regularity: each
state of `b` is entered at most twice more often than its hub. -/
lemma flower_le_hub (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b : Bool) {s : Fin m}
    (hs : ∃ j < D.len b, s = D.nxt^[j] (D.hub b)) :
    nEnt o (D.tk b) s T B ≤ nEnt o (D.tk b) (D.hub b) T B + 2 := by
  obtain ⟨j, hj, rfl⟩ := hs
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  obtain ⟨i, hi, hp, e, he, hinj⟩ := D.lobe_param b (decide (D.pos b < j)) hj0 hj rfl
  have f := (D.lobe_flow h hown hTB hBL b _ hi he hinj).2
  rw [hp, D.cnt_inl h hown hBL (fun b' => D.iter_ne_hub b b' hj0 hj), D.own_iter, D.own_hub,
    D.nextP_cp_head, D.cnt_inl h hown hBL (D.head_ne_hub _ _), D.own_head] at f
  have h1 := D.head_le_exit h hown (T := T) hBL b (decide (D.pos b < j))
  have h2 := nEnt_flow h (D.tk b) (D.hub b) hTB hBL
  split_ifs at h2 <;> omega

/-- **Bounded hub entries give a short window** (no regularity needed): if each flower enters its
hub at most `K` times on `[T, B)`, the run makes at most `m · (2δ + K + 4)` moves there. -/
theorem hub_boundK (K : ℕ) (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L)
    (hhub : ∀ b, nEnt o (D.tk b) (D.hub b) T B ≤ K)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o B ≤ nMoves o T + m * (2 * δ + K + 4) := by
  classical
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have hfl : ∀ b s, I.owner s = D.tk b → nEnt o (D.tk b) s T B ≤ K + 2 := by
    intro b s hs
    have := D.flower_le_hub h.1 hown' hTB hBL b (hcyc b s hs)
    have := hhub b
    omega
  have hl1 : nEnt o (I.owner ℓ') ℓ' T B ≤ nEnt o (D.tk b₀) ℓ T B + 1 :=
    nEnt_twin_le D.symm h (D.symm _ _ hℓ) hℓo
      (fun e => D.noself _ _ hℓ (by rw [hℓo, e])) T B hBL
  have hl2 := hfl b₀ ℓ hℓo
  have hbound : ∀ s, nEnt o (I.owner s) s T B ≤ 2 * δ + K + 4 := by
    intro s
    by_cases hf : ∃ b, I.owner s = D.tk b
    · obtain ⟨b, hb⟩ := hf
      have := hfl b s hb
      rw [hb]
      omega
    · push Not at hf
      have hz := hC _ hf
      obtain ⟨d, hd, hw⟩ := hconn _ hℓC _ hz
      have := nEnt_within_win D.symm h hown hS (a := T) hBL hℓC (s' := ℓ') rfl _ d hw s rfl
      omega
  rw [nMoves_eq_add_sum (L := B) (fun t ht => h.1 t (by omega)) hTB]
  have := Finset.sum_le_card_nsmul Finset.univ (fun s => nEnt o (I.owner s) s T B)
    (2 * δ + K + 4) (fun s _ => hbound s)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- **The final stay** (the third case of `classify`): if `b` enters its hub at `r` and stays
there to the end of the run, the run makes at most `m · (2δ + 5)` moves after `r + 1`. -/
theorem final_stay_tail (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    {r : ℕ} (hrL : r < L) {b : Bool} (he : o r = some (D.tk b, D.hub b))
    (hst : ∀ r', r < r' → r' ≤ L → conf r' (D.tk b) = D.hub b)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o L ≤ nMoves o (r + 1) + m * (2 * δ + 5) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have h0 : nEnt o (D.tk b) (D.hub b) (r + 1) L = 0 := by
    unfold nEnt entSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hou
    rw [Finset.mem_Ico] at hu
    exact D.ent_off h.1 hown' hu.2 hou (hst u (by omega) hu.2.le)
  have h1 := D.hub_alternation h (!b) (r + 1) L le_rfl
  rw [Bool.not_not] at h1
  have hhub : ∀ b', nEnt o (D.tk b') (D.hub b') (r + 1) L ≤ 1 := by
    intro b'
    rcases bool_cases b' b with rfl | rfl <;> omega
  have := D.hub_boundK 1 h hown (by omega) le_rfl hhub hcyc hS hconn hC hℓ hℓo hℓC
  omega

end HubBound

/-! ### Irregular hub stays -/

section Irr

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- An *irregular hub stay* of `b` on `[A, t]`: a deviation, a pairing mismatch or a combined
event, with hub-orbit token `h₀` before and `post` after it. -/
def Irr (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (b c : Bool) (A t : ℕ) (h₀ post : Pos m) : Prop :=
  (D.Dev tw conf o L b c A t h₀ ∧ post = D.cp b (!c)) ∨
    (D.MDev tw conf o L b c A t h₀ ∧ post = D.cp b c) ∨
    (D.CDev tw conf o L b c A t h₀ ∧ post = D.cp b (!c))

variable {tw b c : Bool} {A t : ℕ} {h₀ post : Pos m}

lemma Irr.lt (hi : D.Irr tw conf o L b c A t h₀ post) : A < t ∧ t < L := by
  rcases hi with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨hd, -⟩ <;> exact ⟨hd.lt, hd.tL⟩

/-- After an irregular hub stay both flowers are inside lobes. -/
lemma Irr.lobe (hi : D.Irr tw conf o L b c A t h₀ post) (h : IsRun I conf o L) :
    ∀ b', conf (t + 1) (D.tk b') ≠ D.hub b' := by
  intro b'
  rcases hi with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨hd, -⟩
  · rcases bool_cases b' b with rfl | rfl
    · rw [conf_entry h hd.tL hd.dev]; exact D.head_ne_hub _ _ _
    · exact Dev.partner_off D hd h (t + 1) (by have := hd.lt; omega) le_rfl
  · rcases bool_cases b' b with rfl | rfl
    · rw [conf_entry h hd.tL hd.dep]; exact D.head_ne_hub _ _ _
    · exact MDev.partner_off D hd h (t + 1) (by have := hd.lt; omega) le_rfl
  · rcases bool_cases b' b with rfl | rfl
    · rw [conf_entry h hd.tL hd.dev]; exact D.head_ne_hub _ _ _
    · exact Dev.partner_off D (CDev.toDev D hd) h (t + 1) (by have := hd.lt; omega) le_rfl

/-- **A killing irregular hub stay freezes the fold**: in every regular window after it, each
flower enters its hub at most twice. -/
theorem Irr.freeze (hi : D.Irr tw conf o L b c A t h₀ post) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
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
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) post) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    {A'' : ℕ} (hA'' : t + 1 ≤ A'') (hA''L : A'' ≤ L)
    (hreg : D.Reg tw conf o (t + 1) A'' post) :
    ∀ b', nEnt o (D.tk b') (D.hub b') (t + 1) A'' ≤ 2 := by
  rcases hi with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  · obtain ⟨f1, f2⟩ := Dev.freeze D hd h hown hvalA lk hlk hnext hc hdead hlive hA'' hA''L hreg
    intro b'
    rcases bool_cases b' b with rfl | rfl <;> omega
  · obtain ⟨b₁, a₁, e⟩ := D.cp_of_hub ((D.hub_lnext_iff tw h₀).2 hd.hub0)
    rcases bool_cases b₁ b with rfl | rfl
    · have ha : a₁ = !c := by
        have := hd.mis
        rw [e] at this
        cases a₁ <;> cases c <;> simp_all
      subst ha
      obtain ⟨f1, f2⟩ := MDev.freeze D hd e h hown hvalA lk hlk hnext hc hdead hlive hA'' hA''L
        hreg
      intro b'
      rcases bool_cases b' b₁ with rfl | rfl <;> omega
    · obtain ⟨f1, f2⟩ := MDev.partner_freeze D hd e h hown hvalA lk hlk hnext hc hdead hlive hA''
        hA''L hreg
      intro b'
      rcases bool_cases b' b with rfl | rfl <;> omega
  · exact CDev.freeze D hd h hown hvalA lk hlk hnext hc hdead hlive hA'' hA''L hreg

/-- **Dead stretches are short**: after a killing irregular hub stay, every regular window
`[t + 1, A'')` contains at most `m · (2δ + 6)` moves. -/
theorem Irr.dead_tail (hi : D.Irr tw conf o L b c A t h₀ post) (h : IsShortest I conf o L)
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
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) post) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    {A'' : ℕ} (hA'' : t + 1 ≤ A'') (hA''L : A'' ≤ L)
    (hreg : D.Reg tw conf o (t + 1) A'' post)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o A'' ≤ nMoves o (t + 1) + m * (2 * δ + 6) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have := D.hub_boundK 2 h hown hA'' hA''L
    (Irr.freeze D hi h hown' hvalA lk hlk hnext hc hdead hlive hA'' hA''L hreg)
    hcyc hS hconn hC hℓ hℓo hℓC
  omega

end Irr

/-! ### From a live cut to the next one (3.3) -/

section Step

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **One step of the chain argument** (3.3).  Let `A₀` be an off-hub cut whose fold marking
`(tw, lk, h₀)` is admissible and live (every circuit carries a token), and let `r` be the first
irregular hub event after `A₀`.  Then either the event at `r` is a final hub stay and the run
ends within `m · (2δ + 5)` moves, or it belongs to an irregular hub stay `[A, t]` of some flower
(`Irr`, entered at `A ∈ [A₀, r]`) with the transported marking at `A`, and
* either the marking after it is live again, so `t + 1` is a new live off-hub cut (`Irr.lobe`,
  `lkT_spec`);
* or it is dead, and every regular window after it has at most `m · (2δ + 6)` moves. -/
theorem first_event (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {A₀ r : ℕ} (hA₀r : A₀ ≤ r) (hrL : r < L) (hlobe : ∀ b, conf A₀ (D.tk b) ≠ D.hub b)
    {h₀ : Pos m} (hh₀ : D.Hub h₀) (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A₀ (I.owner s) ≠ s ∧ conf A₀ (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A₀ (I.owner s) ≠ s → conf A₀ (I.owner s') ≠ s' →
      ∀ a, A₀ ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A₀ ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (hlive : ∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
      1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A₀) lk h₀) cc)
    (hreg : D.Reg tw conf o A₀ r h₀) (hirr : ¬ D.Reg tw conf o A₀ (r + 1) h₀)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    (∃ b, o r = some (D.tk b, D.hub b) ∧ nMoves o L ≤ nMoves o (r + 1) + m * (2 * δ + 5)) ∨
    ∃ b c A t post, A₀ ≤ A ∧ A ≤ r ∧ r ≤ t ∧
      D.Irr tw conf o L b c A t (D.orb conf o A₀ h₀ A) post ∧
      ((∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc) ∨
        ∀ A'', t + 1 ≤ A'' → A'' ≤ L → D.Reg tw conf o (t + 1) A'' post →
          nMoves o A'' ≤ nMoves o (t + 1) + m * (2 * δ + 6)) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have key : ∀ b c A t post, A₀ ≤ A → A ≤ r → o A = some (D.tk b, D.hub b) →
      D.Irr tw conf o L b c A t (D.orb conf o A₀ h₀ A) post →
      ((∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc) ∨
        ∀ A'', t + 1 ≤ A'' → A'' ≤ L → D.Reg tw conf o (t + 1) A'' post →
          nMoves o A'' ≤ nMoves o (t + 1) + m * (2 * δ + 6)) := by
    intro b c A t post h1 h2 he hi
    have hregA : D.Reg tw conf o A₀ A h₀ := fun b' u u1 u2 => hreg b' u u1 (by omega)
    have hlobeA : ∀ b', conf A (D.tk b') ≠ D.hub b' := by
      intro b'
      rcases bool_cases b' b with rfl | rfl
      · exact D.ent_off h.1 hown' (by omega) he
      · exact D.ent_other_off h.1 (by omega) he
    have spec := D.lkT_spec tw h hown' h1 (by omega) (hval A₀) lk hlk hnext h₀
    have hliveA := D.live_transport tw h hown' h1 (by omega) (hval A₀) hlobe hlobeA lk hlk hnext
      hregA hlive
    by_cases hall : ∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
        1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
          (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
          post) cc
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨n, cc, hc, h0⟩ := hall
      intro A'' hA'' hA''L hreg'
      exact Irr.dead_tail D hi h hown (hval A) _ spec.2.1 spec.2.2 hc (by omega) (hliveA n cc hc)
        hA'' hA''L hreg' hcyc hS hconn hC hℓ hℓo hℓC
  obtain ⟨b, hb⟩ := D.classify tw h.1 hown' hA₀r hrL hlobe hh₀ hreg hirr
  rcases hb with ⟨A, c, h1, h2, hd⟩ | ⟨c, t, hm | hm⟩ | ⟨he, hst⟩
  · exact Or.inr ⟨b, c, A, r, _, h1, h2.le, le_rfl, Or.inl ⟨hd, rfl⟩,
      key b c A r _ h1 h2.le hd.ent (Or.inl ⟨hd, rfl⟩)⟩
  · exact Or.inr ⟨b, c, r, t, _, hA₀r, le_rfl, hm.lt.le, Or.inr (Or.inl ⟨hm, rfl⟩),
      key b c r t _ hA₀r le_rfl hm.ent (Or.inr (Or.inl ⟨hm, rfl⟩))⟩
  · exact Or.inr ⟨b, c, r, t, _, hA₀r, le_rfl, hm.lt.le, Or.inr (Or.inr ⟨hm, rfl⟩),
      key b c r t _ hA₀r le_rfl hm.ent (Or.inr (Or.inr ⟨hm, rfl⟩))⟩
  · exact Or.inl ⟨b, he, D.final_stay_tail h hown hrL he hst hcyc hS hconn hC hℓ hℓo hℓC⟩


/-- **One step from an arbitrary admissible cut** (the chain case of (3.3)).  As `first_event`,
but without liveness at `A₀`.  After the irregular hub stay `[A, t]` following the first
irregular event `r`, either the marking is live, or some circuit was killed by the stay (live at
`A₀`, dead at `t + 1`) and every regular window after it has at most `m · (2δ + 6)` moves, or
every circuit dead at `t + 1` was already dead at `A₀` (a *persisting* dead circuit). -/
theorem next_event (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {A₀ r : ℕ} (hA₀r : A₀ ≤ r) (hrL : r < L) (hlobe : ∀ b, conf A₀ (D.tk b) ≠ D.hub b)
    {h₀ : Pos m} (hh₀ : D.Hub h₀) (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A₀ (I.owner s) ≠ s ∧ conf A₀ (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A₀ (I.owner s) ≠ s → conf A₀ (I.owner s') ≠ s' →
      ∀ a, A₀ ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A₀ ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (hreg : D.Reg tw conf o A₀ r h₀) (hirr : ¬ D.Reg tw conf o A₀ (r + 1) h₀)
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    (∃ b, o r = some (D.tk b, D.hub b) ∧ nMoves o L ≤ nMoves o (r + 1) + m * (2 * δ + 5)) ∨
    ∃ b c A t post, A₀ ≤ A ∧ A ≤ r ∧ r ≤ t ∧
      D.Irr tw conf o L b c A t (D.orb conf o A₀ h₀ A) post ∧
      ((∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc) ∨
        (∀ A'', t + 1 ≤ A'' → A'' ≤ L → D.Reg tw conf o (t + 1) A'' post →
          nMoves o A'' ≤ nMoves o (t + 1) + m * (2 * δ + 6)) ∨
        (∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc = 0 → MarkedGraph.Net.tok (D.mark tw (conf A₀) lk h₀) cc = 0)) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have key : ∀ b c A t post, A₀ ≤ A → A ≤ r → o A = some (D.tk b, D.hub b) →
      D.Irr tw conf o L b c A t (D.orb conf o A₀ h₀ A) post →
      ((∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc) ∨
        (∀ A'', t + 1 ≤ A'' → A'' ≤ L → D.Reg tw conf o (t + 1) A'' post →
          nMoves o A'' ≤ nMoves o (t + 1) + m * (2 * δ + 6)) ∨
        (∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
          MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc = 0 → MarkedGraph.Net.tok (D.mark tw (conf A₀) lk h₀) cc = 0)) := by
    intro b c A t post h1 h2 he hi
    have hregA : D.Reg tw conf o A₀ A h₀ := fun b' u u1 u2 => hreg b' u u1 (by omega)
    have hlobeA : ∀ b', conf A (D.tk b') ≠ D.hub b' := by
      intro b'
      rcases bool_cases b' b with rfl | rfl
      · exact D.ent_off h.1 hown' (by omega) he
      · exact D.ent_other_off h.1 (by omega) he
    have spec := D.lkT_spec tw h hown' h1 (by omega) (hval A₀) lk hlk hnext h₀
    have htok : ∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
        MarkedGraph.Net.tok (D.mark tw (conf A) (D.lkT tw conf o A₀ A lk h₀)
          (D.orb conf o A₀ h₀ A)) cc = MarkedGraph.Net.tok (D.mark tw (conf A₀) lk h₀) cc :=
      fun n cc hc => D.tok_transport tw h hown' h1 (by omega) (hval A₀) hlobe hlobeA lk hlk hnext
        hregA hc
    by_cases hall : ∀ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc →
        1 ≤ MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
          (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
          post) cc
    · exact Or.inl hall
    · by_cases hkill : ∃ (n : ℕ) (cc : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit cc ∧
          MarkedGraph.Net.tok (D.mark tw (conf (t + 1))
            (D.lkT tw conf o A (t + 1) (D.lkT tw conf o A₀ A lk h₀) (D.orb conf o A₀ h₀ A))
            post) cc = 0 ∧ 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A₀) lk h₀) cc
      · obtain ⟨n, cc, hc, h0, hl⟩ := hkill
        refine Or.inr (Or.inl ?_)
        intro A'' hA'' hA''L hreg'
        exact Irr.dead_tail D hi h hown (hval A) _ spec.2.1 spec.2.2 hc h0
          (by rw [htok n cc hc]; exact hl) hA'' hA''L hreg' hcyc hS hconn hC hℓ hℓo hℓC
      · refine Or.inr (Or.inr ?_)
        intro n cc hc h0
        by_contra hne
        exact hkill ⟨n, cc, hc, h0, by omega⟩
  obtain ⟨b, hb⟩ := D.classify tw h.1 hown' hA₀r hrL hlobe hh₀ hreg hirr
  rcases hb with ⟨A, c, h1, h2, hd⟩ | ⟨c, t, hm | hm⟩ | ⟨he, hst⟩
  · exact Or.inr ⟨b, c, A, r, _, h1, h2.le, le_rfl, Or.inl ⟨hd, rfl⟩,
      key b c A r _ h1 h2.le hd.ent (Or.inl ⟨hd, rfl⟩)⟩
  · exact Or.inr ⟨b, c, r, t, _, hA₀r, le_rfl, hm.lt.le, Or.inr (Or.inl ⟨hm, rfl⟩),
      key b c r t _ hA₀r le_rfl hm.ent (Or.inr (Or.inl ⟨hm, rfl⟩))⟩
  · exact Or.inr ⟨b, c, r, t, _, hA₀r, le_rfl, hm.lt.le, Or.inr (Or.inr ⟨hm, rfl⟩),
      key b c r t _ hA₀r le_rfl hm.ent (Or.inr (Or.inr ⟨hm, rfl⟩))⟩
  · exact Or.inl ⟨b, he, D.final_stay_tail h hown hrL he hst hcyc hS hconn hC hℓ hℓo hℓC⟩

end Step

end FlowerFold

end MX
