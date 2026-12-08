import StripsOneOne.MXBridgeStar

/-!
# The hybrid principle: bridge-star tops over arbitrary components (HANDOFF.md §44)

`MXBridgeStar.lean` rebuilds arbitrary runs and shortens components by Theorem E.  Here the
components are arbitrary, and they are **replayed**: every component performs exactly its moves
of the given run, only in pieces at different times.

* `radv`: the replay advance.  Its cost is the number of moves of the advanced components in the
  clock interval (`ccnt`).
* `rtpA1`, `rtpA2`, `rtpC1`, `rtpC2`: the teleport constructions of §43 with replayed components.
  Each one rebuilds a stretch `[t, t']` with exactly the component moves of the run and at most
  `8` moves of `X` and `Y`.
* `segMoves_le_of_reach`: segments of cheapest runs are cheapest between their end points.

**Theorem (`core_moves_le`).**  Take a cheapest run of a bridge-star top (`BridgeTop`, no
assumption on the components) and times `t ≤ t'` with the same positions of `X` and `Y`.  Then
`X` and `Y` make at most `8` moves in `[t, t')`, unless they cycle all the time on the two leaves
of one common component (a *gear interval*).

This is the formal base of the hybrid principle: cheapness plus replay bounds the core, and the
accounting is additive in the components.
-/

open Classical

namespace MX

variable {k m : ℕ}

/-! ### Counting moves in time intervals -/

section Count

variable (o : ℕ → Option (Fin k × Fin m)) (X Y : Fin k) (cmp : Fin k → ℕ)

/-- Moves of non-core tokens whose component satisfies `P`, at times in `[a, b)`. -/
noncomputable def ccnt (P : ℕ → Prop) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun r => ∃ i s, o r = some (i, s) ∧ i ≠ X ∧ i ≠ Y ∧ P (cmp i))).card

/-- Moves of `X` or `Y` at times in `[a, b)`. -/
noncomputable def coreMoves (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun r => ∃ s, o r = some (X, s) ∨ o r = some (Y, s))).card

/-- All moves at times in `[a, b)`. -/
noncomputable def segMoves (a b : ℕ) : ℕ := ((Finset.Ico a b).filter (fun r => o r ≠ none)).card

end Count

variable {o : ℕ → Option (Fin k × Fin m)} {X Y : Fin k} {cmp : Fin k → ℕ}

lemma ccnt_split (P : ℕ → Prop) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ccnt o X Y cmp P a b + ccnt o X Y cmp P b c = ccnt o X Y cmp P a c := by
  unfold ccnt
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma ccnt_mono_int (P : ℕ → Prop) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) :
    ccnt o X Y cmp P a' b' ≤ ccnt o X Y cmp P a b := by
  unfold ccnt
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  exact ⟨⟨by omega, by omega⟩, hr.2⟩

lemma ccnt_disj {P Q R : ℕ → Prop} (hPQ : ∀ d, P d → Q d → False) (hP : ∀ d, P d → R d)
    (hQ : ∀ d, Q d → R d) (a b : ℕ) :
    ccnt o X Y cmp P a b + ccnt o X Y cmp Q a b ≤ ccnt o X Y cmp R a b := by
  unfold ccnt
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr ⊢
    rcases hr with ⟨h1, i, s, h2, h3, h4, h5⟩ | ⟨h1, i, s, h2, h3, h4, h5⟩
    · exact ⟨h1, i, s, h2, h3, h4, hP _ h5⟩
    · exact ⟨h1, i, s, h2, h3, h4, hQ _ h5⟩
  · rw [Finset.disjoint_filter]
    rintro r _ ⟨i, s, h2, _, _, h5⟩ ⟨i', s', h2', _, _, h5'⟩
    rw [h2] at h2'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2')
    exact hPQ _ h5 h5'

lemma ccnt_mono_pred {P Q : ℕ → Prop} (h : ∀ d, P d → Q d) (a b : ℕ) :
    ccnt o X Y cmp P a b ≤ ccnt o X Y cmp Q a b := by
  unfold ccnt
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  obtain ⟨h1, i, s, h2, h3, h4, h5⟩ := hr
  exact ⟨h1, i, s, h2, h3, h4, h _ h5⟩

lemma ccnt_add_core_le (P : ℕ → Prop) (a b : ℕ) :
    ccnt o X Y cmp P a b + coreMoves o X Y a b ≤ segMoves o a b := by
  unfold ccnt coreMoves segMoves
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr ⊢
    rcases hr with ⟨h1, i, s, h2, _⟩ | ⟨h1, s, h2 | h2⟩ <;> exact ⟨h1, by rw [h2]; simp⟩
  · rw [Finset.disjoint_filter]
    rintro r _ ⟨i, s, h2, hX, hY, _⟩ ⟨s', h2' | h2'⟩ <;> rw [h2] at h2' <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at h2'
    · exact hX h2'.1
    · exact hY h2'.1

lemma segMoves_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segMoves o a b + segMoves o b c = segMoves o a c := by
  unfold segMoves
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

/-- Re-indexing a shifted window. -/
lemma card_shift (p : ℕ → Prop) (a n : ℕ) :
    ((Finset.range n).filter (fun t => p (a + t))).card =
      ((Finset.Ico a (a + n)).filter p).card := by
  apply Finset.card_bij (fun t _ => a + t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  · intro t₁ _ t₂ _ e; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    refine ⟨r - a, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [show a + (r - a) = r by omega]; exact hr.2⟩

lemma nMoves_shift (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) (hab : a ≤ b) :
    nMoves (fun r => o (a + r)) (b - a) = segMoves o a b := by
  unfold nMoves segMoves
  apply Finset.card_bij (fun t _ => a + t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  · intro t₁ _ t₂ _ e; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    refine ⟨r - a, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [show a + (r - a) = r by omega]; exact hr.2⟩

/-- A segment of a run. -/
lemma reach_seg {I : Inst k m} {conf : ℕ → Conf k m} {L : ℕ} (h : IsRun I conf o L)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) : Reach I (conf a) (conf b) (segMoves o a b) := by
  refine ⟨fun r => conf (a + r), fun r => o (a + r), b - a, ?_, by simp, ?_,
    nMoves_shift o a b hab⟩
  · intro r hr
    have := h (a + r) (by omega)
    simp only [show a + (r + 1) = a + r + 1 by omega]
    exact this
  · simp only [show a + (b - a) = b by omega]

/-- **Segments of cheapest runs are cheapest.** -/
lemma segMoves_le_of_reach {I : Inst k m} {conf : ℕ → Conf k m} {L : ℕ}
    (h : IsShortest I conf o L) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) {N : ℕ}
    (hr : Reach I (conf a) (conf b) N) : segMoves o a b ≤ N := by
  have h1 := reach_seg h.1 (Nat.zero_le a) (by omega)
  have h3' := reach_seg h.1 hb le_rfl
  have := h.2 _ (reach_trans (reach_trans h1 hr) h3')
  have e1 : nMoves o L = segMoves o 0 L := by
    unfold nMoves segMoves; rw [Finset.range_eq_Ico]
  have e2 := segMoves_split (o := o) (Nat.zero_le a) hab
  have e3 := segMoves_split (o := o) (le_trans (Nat.zero_le a) hab) hb
  omega

lemma segMoves_le (hXY : X ≠ Y) (a b : ℕ) :
    segMoves o a b ≤ ccnt o X Y cmp (fun _ => True) a b + coreMoves o X Y a b := by
  unfold ccnt coreMoves segMoves
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_union] at hr ⊢
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 h2
  by_cases hiX : i = X
  · subst hiX; exact Or.inr ⟨h1, s, Or.inl hp⟩
  · by_cases hiY : i = Y
    · subst hiY; exact Or.inr ⟨h1, s, Or.inr hp⟩
    · exact Or.inl ⟨h1, i, s, hp, hiX, hiY, trivial⟩

variable {I : Inst k m} {hx hy : Fin m} {conf : ℕ → Conf k m} {L : ℕ}

/-- The moves of a projection. -/
lemma nMoves_proj (P : ℕ → Prop) (c : Conf k m) (τ n : ℕ) :
    nMoves (projStep (fun z => z ≠ X ∧ z ≠ Y ∧ P (cmp z)) o τ) n =
      ccnt o X Y cmp P τ (τ + n) := by
  unfold nMoves ccnt
  apply Finset.card_bij (fun t _ => τ + t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    obtain ⟨_, hne⟩ := ht
    unfold projStep at hne
    cases hot : o (τ + t) with
    | none => rw [hot] at hne; exact absurd rfl hne
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hne
      by_cases hQ : i ≠ X ∧ i ≠ Y ∧ P (cmp i)
      · exact ⟨i, s, rfl, hQ⟩
      · simp only [hQ, ite_false] at hne; exact absurd rfl hne
  · intro t₁ _ t₂ _ e; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    obtain ⟨⟨h1, h2⟩, i, s, hot, hQ⟩ := hr
    refine ⟨r - τ, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    unfold projStep
    rw [show τ + (r - τ) = r by omega, hot]
    simp [hQ]

/-- **Replay advance**: the components in `P` replay their moves of `[τ, τ')`. -/
theorem StarTop.radv (hB : StarTop I X Y hx hy cmp) (h : IsRun I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (P : ℕ → Prop)
    {τ τ' : ℕ} (hττ : τ ≤ τ') (hτ' : τ' ≤ L) {px py : Fin m} {κ : ℕ → ℕ}
    (_hinv : Inv I (mix conf X Y cmp px py κ))
    (hκ : ∀ z, z ≠ X → z ≠ Y → P (cmp z) → κ (cmp z) = τ)
    (hnbX : ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → i ≠ X → i ≠ Y → P (cmp i) →
      I.twin s ≠ some px)
    (hnbY : ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → i ≠ X → i ≠ Y → P (cmp i) →
      I.twin s ≠ some py) :
    RB I (mix conf X Y cmp px py κ) (mix conf X Y cmp px py (upd P τ' κ))
      (ccnt o X Y cmp P τ τ') := by
  set Q : Fin k → Prop := fun z => z ≠ X ∧ z ≠ Y ∧ P (cmp z) with hQ
  set c := mix conf X Y cmp px py κ with hcdef
  have hrun := proj_isRun h Q c (τ := τ) (n := τ' - τ) (by omega) (by
    intro r h1 h2 i s hot hQi w hQw e
    have hmv := h r (by omega)
    rw [hot] at hmv
    have hos : I.owner s = i := hmv.1.2.1
    by_cases hwX : w = X
    · subst hwX
      simp only [hcdef, mix, ite_true] at e
      exact hnbX r h1 (by omega) i s hot hQi.1 hQi.2.1 hQi.2.2 e
    · by_cases hwY : w = Y
      · subst hwY
        simp only [hcdef, mix, hwX, ite_false, ite_true] at e
        exact hnbY r h1 (by omega) i s hot hQi.1 hQi.2.1 hQi.2.2 e
      · simp only [hcdef, mix, hwX, hwY, ite_false] at e
        have hw : I.owner (conf (κ (cmp w)) w) = w := hown _ w
        have := hB.comp s _ e (by rw [hos]; exact hQi.1) (by rw [hos]; exact hQi.2.1)
          (by rw [hw]; exact hwX) (by rw [hw]; exact hwY)
        rw [hos, hw] at this
        exact hQw ⟨hwX, hwY, this ▸ hQi.2.2⟩)
  have h0 : projConf Q conf c τ 0 = c := by
    funext z; simp only [projConf, Nat.add_zero]
    split_ifs with hz
    · simp only [hcdef, mix, hz.1, hz.2.1, ite_false]; rw [hκ z hz.1 hz.2.1 hz.2.2]
    · rfl
  have hend : projConf Q conf c τ (τ' - τ) = mix conf X Y cmp px py (upd P τ' κ) := by
    funext z
    simp only [projConf, show τ + (τ' - τ) = τ' by omega, hcdef, mix, upd, hQ]
    by_cases hzX : z = X
    · simp [hzX]
    · by_cases hzY : z = Y
      · simp [hzY]
      · simp only [hzX, hzY, ite_false, ne_eq, not_false_eq_true, true_and]
        split_ifs <;> rfl
  refine ⟨_, le_of_eq ?_, projConf Q conf c τ, projStep Q o τ, τ' - τ, hrun, h0, hend, rfl⟩
  have := nMoves_proj (o := o) (X := X) (Y := Y) (cmp := cmp) P c τ (τ' - τ)
  rw [show τ + (τ' - τ) = τ' by omega] at this
  convert this using 2

/-- **Replay segment.** -/
theorem StarTop.rseg (_hB : StarTop I X Y hx hy cmp) (h : IsRun I conf o L) {t t' : ℕ}
    (htt : t ≤ t') (ht' : t' ≤ L) {aX cY : Fin m} (_haX : I.owner aX = X)
    (_hcY : I.owner cY = Y)
    (_hin : ∀ r, t ≤ r → r ≤ t' → (conf r X = hx ∨ conf r X = aX) ∧
      (conf r Y = hy ∨ conf r Y = cY)) :
    RB I (conf t) (conf t') (segMoves o t t') :=
  ⟨_, le_rfl, reach_seg h htt ht'⟩

/-- A resting core makes no moves (stars have no loops). -/
lemma StarTop.core_static (hB : StarTop I X Y hx hy cmp) (h : IsRun I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {a b : ℕ} (hb : b ≤ L)
    (hX : ∀ r, a ≤ r → r ≤ b → conf r X = conf a X)
    (hY : ∀ r, a ≤ r → r ≤ b → conf r Y = conf a Y) : coreMoves o X Y a b = 0 := by
  unfold coreMoves
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro r hr ⟨s, hot | hot⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    have hmv := h r (by omega)
    rw [hot] at hmv
    have hs : conf (r + 1) X = s := by rw [hmv.2, Function.update_self]
    have he := hmv.1.1
    rw [← hs, hX (r + 1) (by omega) (by omega), ← hX r h1 (by omega)] at he
    rcases (hB.starX _ _ (hown r X)).1 he with ⟨e, _, hne⟩ | ⟨hne, e⟩
    · exact hne e
    · exact hne e
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    have hmv := h r (by omega)
    rw [hot] at hmv
    have hs : conf (r + 1) Y = s := by rw [hmv.2, Function.update_self]
    have he := hmv.1.1
    rw [← hs, hY (r + 1) (by omega) (by omega), ← hY r h1 (by omega)] at he
    rcases (hB.starY _ _ (hown r Y)).1 he with ⟨e, _, hne⟩ | ⟨hne, e⟩
    · exact hne e
    · exact hne e

section Replay

variable {conf : ℕ → Conf k m} {L : ℕ}

/-- **Replay teleport, case A1**: `X` on its hub at both ends, `Y` on the leaf `c`; in between `X` visits a
leaf `a` (at time `s`) of a component not attached to `c`. -/
theorem StarTop.rtpA1 (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' s : ℕ} (hts : t ≤ s) (hst' : s ≤ t') (ht' : t' ≤ L)
    (hX : conf t X = hx) (hX' : conf t' X = hx) (hY' : conf t' Y = conf t Y)
    (hsX : conf s X ≠ hx)
    (hsep : ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t Y) d) :
    RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + 4) := by
  set c := conf t Y with hc
  set a := conf s X with ha
  have hcY : I.owner c = Y := hown t Y
  have haX : I.owner a = X := hown s X
  have hchy : c ≠ hy := by
    intro e; have := hval t X Y hB.ne; rw [hX, ← hc, e, hB.htw] at this; exact this rfl
  have htt' : t ≤ t' := le_trans hts hst'
  have hsL : s ≤ L := le_trans hst' ht'
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp hx c κ0 = conf t := mix_eq_conf hX rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp hx c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp a d with hP1
  set P2 : ℕ → Prop := fun d => attached I cmp a d with hP2
  set P5 : ℕ → Prop := fun d => attached I cmp c d with hP5
  set κ1 := upd P1 t' κ0 with hκ1
  set κ2 := upd P2 s κ1 with hκ2
  set κ5 := upd P5 t' κ2 with hκ5
  set κ8 := upd P2 t' κ5 with hκ8
  have efin : mix conf X Y cmp hx c κ8 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ8, hκ5, hκ2, hκ1, upd, hP1, hP2, hP5]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have k2 : ∀ d, P2 d → κ2 d = s := fun d hd => by simp only [hκ2, upd, ite_eq_left hd]
  have k5c : ∀ d, P5 d → κ5 d = t' := fun d hd => by simp only [hκ5, upd, ite_eq_left hd]
  have acc1 : ccnt o X Y cmp P2 t s + ccnt o X Y cmp P2 s t' = ccnt o X Y cmp P2 t t' :=
    ccnt_split P2 hts hst'
  have acc2 : ccnt o X Y cmp P1 t t' + ccnt o X Y cmp P2 t t' ≤
      ccnt o X Y cmp (fun d => P1 d ∨ P2 d) t t' :=
    ccnt_disj (fun d h1 h2 => h1.2 h2) (fun d hd => Or.inl hd) (fun d hd => Or.inr hd) t t'
  have acc3 : ccnt o X Y cmp (fun d => P1 d ∨ P2 d) t t' + ccnt o X Y cmp P5 t t' ≤
      ccnt o X Y cmp (fun _ => True) t t' :=
    ccnt_disj (fun d h1 h2 => by rcases h1 with h1 | h1; exact h1.1 h2; exact hsep d h1 h2)
      (fun _ _ => trivial) (fun _ _ => trivial) t t'
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.radv h hown P1 htt' ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (hB.det_hx P1) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')) fun v1 =>
    RB.bind hI v1
    (hB.radv h hown P2 hts hsL v1
      (fun z _ _ hz => by
        simp only [hκ1, upd, hP1, hP2] at hz ⊢
        rw [ite_eq_right (fun hh => hh.2 hz)])
      (nb_det hI h (hB.det_hx P2) hsL)
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hP hd)) hsL)) fun v2 =>
    RB.bind hI v2
    (hB.moveX_in κ2 haX hsX hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_valid hval (i := X)) (fun s' e => k2 _ (attached_of_twin e)) j hj)) fun v3 =>
    RB.bind hI v3 (hB.moveY_out hI hown κ2 hcY hchy hsX) fun v4 =>
    RB.bind hI v4
    (hB.radv h hown P5 htt' ht' v4
      (fun z _ _ hz => by
        simp only [hκ2, hκ1, upd, hP1, hP2, hP5] at hz ⊢
        rw [ite_eq_right (fun hh => hsep _ hh hz), ite_eq_right (fun hh => hh.1 hz)])
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI P5) ht')) fun v5 =>
    RB.bind hI v5
    (hB.moveY_in hI κ5 hcY hchy haX (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s' e => k5c _ (attached_of_twin e)) j hj)) fun v6 =>
    RB.bind hI v6 (hB.moveX_out hown κ5 haX hsX hchy) fun v7 =>
    hB.radv h hown P2 hst' ht' v7
      (fun z _ _ hz => by
        simp only [hκ5, upd, hP5]
        rw [ite_eq_right (fun hh => hsep _ hz hh)]; exact k2 _ hz)
      (nb_det hI h (hB.det_hx P2) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hP hd)) ht'))
    (by omega)) e0 efin

/-- **Replay teleport, case A2**: `X` on its hub at both ends and `Y` on the leaf `c`; every leaf visited by
`X` is attached to `c`'s component; `Y` visits another leaf `c'` at time `s'`. -/
theorem BridgeTop.rtpA2 (hB : BridgeTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (ht' : t' ≤ L)
    (hX : conf t X = hx) (hX' : conf t' X = hx) (hY' : conf t' Y = conf t Y)
    {s₁ : ℕ} (hs₁ : t ≤ s₁) (hs₁' : s₁ ≤ t') (hs₁X : conf s₁ X ≠ hx)
    (hall : ∀ s, t ≤ s → s ≤ t' → conf s X ≠ hx →
      ∃ d, attached I cmp (conf s X) d ∧ attached I cmp (conf t Y) d)
    {s' : ℕ} (hs't : t ≤ s') (hs't' : s' ≤ t') (hs'1 : conf s' Y ≠ hy)
    (hs'2 : conf s' Y ≠ conf t Y) :
    RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + 8) := by
  set c := conf t Y with hc
  set c' := conf s' Y with hc'
  have hcY : I.owner c = Y := hown t Y
  have hc'Y : I.owner c' = Y := hown s' Y
  have hchy : c ≠ hy := by
    intro e; have := hval t X Y hB.ne; rw [hX, ← hc, e, hB.htw] at this; exact this rfl
  -- the first move of `X`
  have hp : ∃ r, t ≤ r ∧ conf (r + 1) X ≠ hx := by
    refine ⟨s₁ - 1, ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · omega
    · rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · rw [show s₁ - 1 + 1 = s₁ by omega]; exact hs₁X
  set r₀ := Nat.find hp with hr₀
  obtain ⟨hr₀t, hr₀X⟩ := Nat.find_spec hp
  have hr₀s : r₀ < t' := by
    have : r₀ ≤ s₁ - 1 := Nat.find_min' hp ⟨by
      rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · omega, by
      rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · rw [show s₁ - 1 + 1 = s₁ by omega]; exact hs₁X⟩
    have : s₁ ≠ t := fun e => hs₁X (e ▸ hX)
    omega
  have hXr₀ : ∀ r, t ≤ r → r ≤ r₀ → conf r X = hx := by
    intro r h1 h2
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact hX
    · have := Nat.find_min hp (m := r - 1) (by omega)
      push Not at this
      have h3 := this (by omega)
      rwa [show r - 1 + 1 = r by omega] at h3
  set a := conf (r₀ + 1) X with ha
  have haX : I.owner a = X := hown _ X
  have hoa : o r₀ = some (X, a) := moved_of_ne h (by omega) (by rw [hXr₀ r₀ hr₀t le_rfl]; exact hr₀X)
  -- the last return of `X`
  have hr₂ex : ∃ r, r ≤ t' ∧ conf r X ≠ hx := ⟨r₀ + 1, by omega, hr₀X⟩
  set r₂ := Nat.findGreatest (fun r => conf r X ≠ hx) t' with hr₂
  have hr₂X : conf r₂ X ≠ hx := by
    obtain ⟨r, h1, h2⟩ := hr₂ex
    exact Nat.findGreatest_spec (P := fun r => conf r X ≠ hx) h1 h2
  have hr₂le : r₀ + 1 ≤ r₂ := Nat.le_findGreatest (P := fun r => conf r X ≠ hx) (by omega) hr₀X
  have hr₂t' : r₂ ≤ t' := Nat.findGreatest_le t'
  have hr₂lt : r₂ < t' := by
    rcases Nat.eq_or_lt_of_le hr₂t' with e | e
    · rw [e] at hr₂X; exact absurd hX' hr₂X
    · exact e
  have hXafter : ∀ r, r₂ < r → r ≤ t' → conf r X = hx := by
    intro r h1 h2
    by_contra hne
    exact Nat.findGreatest_is_greatest (P := fun r => conf r X ≠ hx) h1 h2 hne
  have hor₂ : o r₂ = some (X, hx) := by
    have := moved_of_ne h (r := r₂) (by omega) (z := X)
      (by rw [hXafter (r₂ + 1) (by omega) (by omega)]; exact fun e => hr₂X e.symm)
    rwa [hXafter (r₂ + 1) (by omega) (by omega)] at this
  -- the components
  obtain ⟨dD, hDa, hDc⟩ := hall (r₀ + 1) (by omega) (by omega) hr₀X
  have hr₂a : conf r₂ X = a := by
    obtain ⟨d₂, h2a, h2c⟩ := hall r₂ (by omega) hr₂t' hr₂X
    have hd := attached_unique h2c hDc
    obtain ⟨u, hu, rfl⟩ := hDa
    obtain ⟨u₂, hu₂, hu₂d⟩ := h2a
    exact hB.oneX _ _ _ _ (hown r₂ X) hr₂X haX hr₀X hu₂ hu (by rw [hu₂d, hd])
  have hca : ∀ d, attached I cmp a d ↔ attached I cmp c d := by
    intro d; constructor
    · intro hd; rw [attached_unique hd hDa]; exact hDc
    · intro hd; rw [attached_unique hd hDc]; exact hDa
  have hcc' : ∀ d, attached I cmp c d → ¬ attached I cmp c' d := by
    intro d h1 h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨u', hu', hu'd⟩ := h2
    exact hs'2 (hB.oneY _ _ _ _ hc'Y hs'1 hcY hchy hu' hu hu'd)
  -- `Y` rests on `c` while `X` is on its hub
  have hYr₀ : ∀ r, t ≤ r → r ≤ r₀ → conf r Y = c :=
    hB.Y_stays hI h hown hval (by omega) hXr₀
  have hYend : ∀ r, r₂ + 1 ≤ r → r ≤ t' → conf r Y = c := by
    have := hB.Y_stays hI h hown hval ht' (t₁ := r₂ + 1) (fun r h1 h2 => hXafter r (by omega) h2)
    intro r h1 h2
    rw [this r h1 h2, ← this t' (by omega) le_rfl, hY']
  have hYr₂ : conf r₂ Y = c := by
    rw [← others_stay h (by omega) hor₂ hB.ne.symm]; exact hYend (r₂ + 1) le_rfl (by omega)
  have hr₀s' : r₀ ≤ s' := by
    by_contra hlt
    exact hs'2 (hYr₀ s' hs't (by omega))
  -- clocks
  set κ1 : ℕ → ℕ := fun _ => r₀ with hκ1
  set P2 : ℕ → Prop := fun d => attached I cmp c' d with hP2
  set P7 : ℕ → Prop := fun d => attached I cmp c d with hP7
  set P14 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp c' d with hP14
  set κ2 := upd P2 s' κ1 with hκ2
  set κ7 := upd P7 r₂ κ2 with hκ7
  set κ7' := upd P7 (r₂ + 1) κ2 with hκ7'
  set κ12 := upd P7 t' κ7' with hκ12
  set κ13 := upd P2 t' κ12 with hκ13
  set κ14 := upd P14 t' κ13 with hκ14
  have e1 : mix conf X Y cmp hx c κ1 = conf r₀ :=
    mix_eq_conf (hXr₀ r₀ hr₀t le_rfl) (hYr₀ r₀ hr₀t le_rfl) (fun _ _ _ => rfl)
  have e7 : mix conf X Y cmp hx c κ7 = mix conf X Y cmp hx c κ7' := by
    funext z
    simp only [mix, hκ7, hκ7', upd]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · exact (others_stay h (by omega) hor₂ h1).symm
    · rfl
  have efin : mix conf X Y cmp hx c κ14 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ14, hκ13, hκ12, hκ7', hκ2, upd, hP2, hP7, hP14]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have k2c : ∀ d, attached I cmp c d → κ2 d = r₀ := fun d hd => by
    simp only [hκ2, upd, hP2]; rw [ite_eq_right (hcc' d hd)]
  have k7c : ∀ d, attached I cmp c d → κ7 d = r₂ := fun d hd => by
    simp only [hκ7, upd, hP7]; rw [ite_eq_left hd]
  have hv1 : Inv I (mix conf X Y cmp hx c κ1) := by rw [e1]; exact ⟨hown _, hval _⟩
  have S1 : RB I (conf t) (mix conf X Y cmp hx c κ1) (segMoves o t r₀) := by
    rw [e1]
    exact hB.rseg h hr₀t (by omega) hB.hxo hcY
      (fun r h1 h2 => ⟨Or.inl (hXr₀ r h1 h2), Or.inr (hYr₀ r h1 h2)⟩)
  have accS : segMoves o t r₀ ≤ ccnt o X Y cmp (fun _ => True) t r₀ := by
    have h1 := segMoves_le (o := o) (cmp := cmp) hB.ne t r₀
    have h2 := hB.core_static h hown (a := t) (b := r₀) (by omega)
      (fun r g1 g2 => by rw [hXr₀ r g1 g2, hX]) (fun r g1 g2 => hYr₀ r g1 g2)
    omega
  have accA : ccnt o X Y cmp P2 r₀ s' + ccnt o X Y cmp P2 s' t' = ccnt o X Y cmp P2 r₀ t' :=
    ccnt_split P2 hr₀s' hs't'
  have accB : ccnt o X Y cmp P7 r₀ r₂ + ccnt o X Y cmp P7 (r₂ + 1) t' ≤
      ccnt o X Y cmp P7 r₀ t' := by
    have e1 := ccnt_split (o := o) (X := X) (Y := Y) (cmp := cmp) P7 (show r₀ ≤ r₂ by omega)
      hr₂t'
    have e2 := ccnt_mono_int (o := o) (X := X) (Y := Y) (cmp := cmp) P7
      (show r₂ ≤ r₂ + 1 by omega) (le_refl t')
    omega
  have accC : ccnt o X Y cmp P2 r₀ t' + ccnt o X Y cmp P7 r₀ t' ≤
      ccnt o X Y cmp (fun d => P2 d ∨ P7 d) r₀ t' :=
    ccnt_disj (fun d h1 h2 => hcc' d h2 h1) (fun d hd => Or.inl hd) (fun d hd => Or.inr hd) r₀ t'
  have accD : ccnt o X Y cmp (fun d => P2 d ∨ P7 d) r₀ t' + ccnt o X Y cmp P14 r₀ t' ≤
      ccnt o X Y cmp (fun _ => True) r₀ t' :=
    ccnt_disj (fun d h1 h2 => by rcases h1 with h1 | h1; exact h2.2 h1; exact h2.1 h1)
      (fun _ _ => trivial) (fun _ _ => trivial) r₀ t'
  have accE : ccnt o X Y cmp (fun _ => True) t r₀ + ccnt o X Y cmp (fun _ => True) r₀ t' =
      ccnt o X Y cmp (fun _ => True) t t' :=
    ccnt_split _ hr₀t (by omega)
  refine RB.cast (RB.mono (RB.bind hI ⟨hown t, hval t⟩ S1 fun _ =>
    RB.bind hI hv1
    (hB.radv h hown P2 hr₀s' (le_trans hs't' ht') hv1 (fun _ _ _ _ => rfl)
      (nb_det hI h (hB.det_hx P2) (le_trans hs't' ht'))
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hd hP)) (le_trans hs't' ht'))) fun v2 =>
    RB.bind hI v2
    (hB.moveX_in κ2 haX hr₀X hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_move h (by omega) hoa)
      (fun s'' e => k2c _ ((hca _).1 (attached_of_twin e))) j hj)) fun v3 =>
    RB.bind hI v3 (hB.moveY_out hI hown κ2 hcY hchy hr₀X) fun v4 =>
    RB.bind hI v4
    (hB.moveY_in hI κ2 hc'Y hs'1 haX (fun j _ hj => free_of_clock hown (W := Y)
      (free_of_valid hval (i := Y))
      (fun s'' e => by simp only [hκ2, upd, hP2]; rw [ite_eq_left (attached_of_twin e)]) j hj))
      fun v5 =>
    RB.bind hI v5 (hB.moveX_out hown κ2 haX hr₀X hs'1) fun v6 =>
    RB.bind hI v6
    (hB.radv h hown P7 (τ := r₀) (τ' := r₂) (by omega) (by omega) v6 (fun z _ _ hz => k2c _ hz)
      (nb_det hI h (hB.det_hx P7) (by omega))
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hP hd)) (by omega))) fun v7 =>
    RB.bind hI v7
    (hB.moveX_in κ7 haX hr₀X hc'Y (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hr₂a]; exact free_of_valid hval (i := X))
      (fun s'' e => k7c _ ((hca _).1 (attached_of_twin e))) j hj)) fun v8 =>
    RB.bind hI v8 (hB.moveY_out hI hown κ7 hc'Y hs'1 hr₀X) fun v9 =>
    RB.bind hI v9
    (hB.moveY_in hI κ7 hcY hchy haX (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hYr₂]; exact free_of_valid hval (i := Y))
      (fun s'' e => k7c _ (attached_of_twin e)) j hj)) fun v10 =>
    RB.bind hI v10 (hB.moveX_out hown κ7 haX hr₀X hchy) fun v11 =>
    RB.bind hI v11
    (RB.cast (hB.radv h hown P7 (τ := r₂ + 1) (by omega) ht' (e7 ▸ v11)
      (fun z _ _ hz => by simp only [hκ7', upd, hP7] at hz ⊢; rw [ite_eq_left hz])
      (nb_det hI h (hB.det_hx P7) ht')
      (fun r h1 h2 i s hot hiX hiY _ => nb_stay h ht' (W := Y)
        (fun r h1 h2 => hYend r h1 (by omega)) r h1 h2 i s hot hiX hiY hiY))
      e7.symm rfl) fun v12 =>
    RB.bind hI v12
    (hB.radv h hown P2 (τ := s') hs't' ht' v12
      (fun z _ _ hz => by
        simp only [hP2] at hz
        have hnc : ¬ attached I cmp c (cmp z) := fun hh => hcc' _ hh hz
        simp [hκ12, hκ7', hκ2, upd, hP7, hP2, hnc, hz])
      (nb_det hI h (hB.det_hx P2) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hd hP)) ht')) fun v13 =>
    hB.radv h hown P14 (τ := r₀) (by omega) ht' v13
      (fun z _ _ hz => by
        simp only [hP14] at hz
        simp [hκ13, hκ12, hκ7', hκ2, hκ1, upd, hP7, hP2, hz.1, hz.2])
      (nb_det hI h (hB.det_hx P14) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht'))
    (by omega)) rfl efin

/-- **Replay teleport, case C1**: `X` and `Y` on leaves of different components at both ends. -/
theorem StarTop.rtpC1 (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) (hXa : conf t X ≠ hx)
    (hYc : conf t Y ≠ hy)
    (hsep : ∀ d, attached I cmp (conf t X) d → ¬ attached I cmp (conf t Y) d) :
    RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + 4) := by
  set a := conf t X with ha
  set c := conf t Y with hc
  have haX : I.owner a = X := hown t X
  have hcY : I.owner c = Y := hown t Y
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp a c κ0 = conf t := mix_eq_conf rfl rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp a c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp a d with hP1
  set PA : ℕ → Prop := fun d => attached I cmp a d with hPA
  set PC : ℕ → Prop := fun d => attached I cmp c d with hPC
  set κ1 := upd P1 t' κ0 with hκ1
  set κ3 := upd PA t' κ1 with hκ3
  set κ6 := upd PC t' κ3 with hκ6
  have efin : mix conf X Y cmp a c κ6 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ6, hκ3, hκ1, upd, hP1, hPA, hPC]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have acc1 : ccnt o X Y cmp P1 t t' + ccnt o X Y cmp PA t t' ≤
      ccnt o X Y cmp (fun d => P1 d ∨ PA d) t t' :=
    ccnt_disj (fun d h1 h2 => h1.2 h2) (fun d hd => Or.inl hd) (fun d hd => Or.inr hd) t t'
  have acc2 : ccnt o X Y cmp (fun d => P1 d ∨ PA d) t t' + ccnt o X Y cmp PC t t' ≤
      ccnt o X Y cmp (fun _ => True) t t' :=
    ccnt_disj (fun d h1 h2 => by rcases h1 with h1 | h1; exact h1.1 h2; exact hsep d h1 h2)
      (fun _ _ => trivial) (fun _ _ => trivial) t t'
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.radv h hown P1 htt ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (det_leaf (fun d hd hP => hP.2 hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')) fun v1 =>
    RB.bind hI v1 (hB.moveX_out hown κ1 haX hXa hYc) fun v2 =>
    RB.bind hI v2
    (hB.radv h hown PA (τ := t) htt ht' v2
      (fun z _ _ hz => by
        simp only [hPA] at hz
        simp [hκ1, hκ0, upd, hP1, hz])
      (nb_det hI h (hB.det_hx PA) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hP hd)) ht')) fun v3 =>
    RB.bind hI v3
    (hB.moveX_in κ3 haX hXa hcY (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hX']; exact free_of_valid hval (i := X))
      (fun s'' e => by simp [hκ3, upd, hPA, attached_of_twin e]) j hj)) fun v4 =>
    RB.bind hI v4 (hB.moveY_out hI hown κ3 hcY hYc hXa) fun v5 =>
    RB.bind hI v5
    (hB.radv h hown PC (τ := t) htt ht' v5
      (fun z _ _ hz => by
        simp only [hPC] at hz
        have hna : ¬ attached I cmp a (cmp z) := fun hh => hsep _ hh hz
        simp [hκ3, hκ1, hκ0, upd, hPA, hP1, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI PC) ht')) fun v6 =>
    hB.moveY_in hI κ6 hcY hYc haX (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s'' e => by simp [hκ6, upd, hPC, attached_of_twin e]) j hj))
    (by omega)) e0 efin

/-- **Replay teleport, case C2**: `X` and `Y` on leaves of a common component at both ends; in between `X`
visits another leaf `a'` at time `s`. -/
theorem BridgeTop.rtpC2 (hB : BridgeTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) (hXa : conf t X ≠ hx)
    (hYc : conf t Y ≠ hy)
    (hsame : ∃ d, attached I cmp (conf t X) d ∧ attached I cmp (conf t Y) d)
    {s : ℕ} (hts : t ≤ s) (hst' : s ≤ t') (hs1 : conf s X ≠ hx) (hs2 : conf s X ≠ conf t X) :
    RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + 6) := by
  set a := conf t X with ha
  set c := conf t Y with hc
  set a' := conf s X with ha'
  have haX : I.owner a = X := hown t X
  have hcY : I.owner c = Y := hown t Y
  have ha'X : I.owner a' = X := hown s X
  have htt : t ≤ t' := le_trans hts hst'
  have hsL : s ≤ L := le_trans hst' ht'
  obtain ⟨dD, hDa, hDc⟩ := hsame
  have hca : ∀ d, attached I cmp c d → attached I cmp a d := by
    intro d hd; rw [attached_unique hd hDc]; exact hDa
  have haa' : ∀ d, attached I cmp a' d → ¬ attached I cmp a d := by
    intro d h1 h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨u', hu', hu'd⟩ := h2
    exact hs2 (hB.oneX _ _ _ _ ha'X hs1 haX hXa hu hu' hu'd.symm)
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp a c κ0 = conf t := mix_eq_conf rfl rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp a c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp a d ∧ ¬ attached I cmp a' d with hP1
  set P2 : ℕ → Prop := fun d => attached I cmp a' d with hP2
  set PA : ℕ → Prop := fun d => attached I cmp a d with hPA
  set κ1 := upd P1 t' κ0 with hκ1
  set κ2 := upd P2 s κ1 with hκ2
  set κ6 := upd PA t' κ2 with hκ6
  set κ10 := upd P2 t' κ6 with hκ10
  have efin : mix conf X Y cmp a c κ10 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ10, hκ6, hκ2, hκ1, upd, hP1, hP2, hPA]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have acc1 : ccnt o X Y cmp P2 t s + ccnt o X Y cmp P2 s t' = ccnt o X Y cmp P2 t t' :=
    ccnt_split P2 hts hst'
  have acc2 : ccnt o X Y cmp P1 t t' + ccnt o X Y cmp P2 t t' ≤
      ccnt o X Y cmp (fun d => P1 d ∨ P2 d) t t' :=
    ccnt_disj (fun d h1 h2 => h1.2 h2) (fun d hd => Or.inl hd) (fun d hd => Or.inr hd) t t'
  have acc3 : ccnt o X Y cmp (fun d => P1 d ∨ P2 d) t t' + ccnt o X Y cmp PA t t' ≤
      ccnt o X Y cmp (fun _ => True) t t' :=
    ccnt_disj (fun d h1 h2 => by rcases h1 with h1 | h1; exact h1.1 h2; exact haa' d h1 h2)
      (fun _ _ => trivial) (fun _ _ => trivial) t t'
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.radv h hown P1 htt ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 (hca d hd))) ht')) fun v1 =>
    RB.bind hI v1
    (hB.radv h hown P2 (τ := t) hts hsL v1
      (fun z _ _ hz => by
        simp only [hP2] at hz
        simp [hκ1, hκ0, upd, hP1, hz])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP hd)) hsL)
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP (hca d hd))) hsL)) fun v2 =>
    RB.bind hI v2 (hB.moveX_out hown κ2 haX hXa hYc) fun v3 =>
    RB.bind hI v3
    (hB.moveX_in κ2 ha'X hs1 hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_valid hval (i := X))
      (fun s'' e => by
        have he : attached I cmp a' (cmp (I.owner s'')) := attached_of_twin e
        simp [hκ2, upd, hP2, he]) j hj)) fun v4 =>
    RB.bind hI v4 (hB.moveY_out hI hown κ2 hcY hYc hs1) fun v5 =>
    RB.bind hI v5
    (hB.radv h hown PA (τ := t) htt ht' v5
      (fun z _ _ hz => by
        simp only [hPA] at hz
        have hna : ¬ attached I cmp a' (cmp z) := fun hh => haa' _ hh hz
        simp [hκ2, hκ1, hκ0, upd, hP2, hP1, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI PA) ht')) fun v6 =>
    RB.bind hI v6
    (hB.moveY_in hI κ6 hcY hYc ha'X (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s'' e => by simp [hκ6, upd, hPA, hca _ (attached_of_twin e)]) j hj)) fun v7 =>
    RB.bind hI v7 (hB.moveX_out hown κ6 ha'X hs1 hYc) fun v8 =>
    RB.bind hI v8
    (hB.moveX_in κ6 haX hXa hcY (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hX']; exact free_of_valid hval (i := X))
      (fun s'' e => by simp [hκ6, upd, hPA, attached_of_twin e]) j hj)) fun v9 =>
    hB.radv h hown P2 (τ := s) hst' ht' v9
      (fun z _ _ hz => by
        simp only [hP2] at hz
        have hna : ¬ attached I cmp a (cmp z) := haa' _ hz
        simp [hκ6, hκ2, upd, hPA, hP2, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP (hca d hd))) ht'))
    (by omega)) e0 efin


/-- **Replay teleport, case A2 for star tops**: `X` on its hub at both ends and `Y` on the leaf `c`; every leaf visited by
`X` is attached to `c`'s component; `Y` visits another leaf `c'` at time `s'`. -/
theorem StarTop.sA2 (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (ht' : t' ≤ L)
    (hX : conf t X = hx) (hX' : conf t' X = hx) (hY' : conf t' Y = conf t Y)
    {s₁ : ℕ} (hs₁ : t ≤ s₁) (hs₁' : s₁ ≤ t') (hs₁X : conf s₁ X ≠ hx)
    (hall : ∀ s, t ≤ s → s ≤ t' → conf s X ≠ hx →
      ∃ d, attached I cmp (conf s X) d ∧ attached I cmp (conf t Y) d)
    {s' : ℕ} (hs't : t ≤ s') (hs't' : s' ≤ t') (hs'1 : conf s' Y ≠ hy)
    (hsep' : ∀ d, attached I cmp (conf t Y) d → ¬ attached I cmp (conf s' Y) d) :
    RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + 8) := by
  set c := conf t Y with hc
  set c' := conf s' Y with hc'
  have hcY : I.owner c = Y := hown t Y
  have hc'Y : I.owner c' = Y := hown s' Y
  have hchy : c ≠ hy := by
    intro e; have := hval t X Y hB.ne; rw [hX, ← hc, e, hB.htw] at this; exact this rfl
  -- the first move of `X`
  have hp : ∃ r, t ≤ r ∧ conf (r + 1) X ≠ hx := by
    refine ⟨s₁ - 1, ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · omega
    · rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · rw [show s₁ - 1 + 1 = s₁ by omega]; exact hs₁X
  set r₀ := Nat.find hp with hr₀
  obtain ⟨hr₀t, hr₀X⟩ := Nat.find_spec hp
  have hr₀s : r₀ < t' := by
    have : r₀ ≤ s₁ - 1 := Nat.find_min' hp ⟨by
      rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · omega, by
      rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · rw [show s₁ - 1 + 1 = s₁ by omega]; exact hs₁X⟩
    have : s₁ ≠ t := fun e => hs₁X (e ▸ hX)
    omega
  have hXr₀ : ∀ r, t ≤ r → r ≤ r₀ → conf r X = hx := by
    intro r h1 h2
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact hX
    · have := Nat.find_min hp (m := r - 1) (by omega)
      push Not at this
      have h3 := this (by omega)
      rwa [show r - 1 + 1 = r by omega] at h3
  set a := conf (r₀ + 1) X with ha
  have haX : I.owner a = X := hown _ X
  have hoa : o r₀ = some (X, a) := moved_of_ne h (by omega) (by rw [hXr₀ r₀ hr₀t le_rfl]; exact hr₀X)
  -- the last return of `X`
  have hr₂ex : ∃ r, r ≤ t' ∧ conf r X ≠ hx := ⟨r₀ + 1, by omega, hr₀X⟩
  set r₂ := Nat.findGreatest (fun r => conf r X ≠ hx) t' with hr₂
  have hr₂X : conf r₂ X ≠ hx := by
    obtain ⟨r, h1, h2⟩ := hr₂ex
    exact Nat.findGreatest_spec (P := fun r => conf r X ≠ hx) h1 h2
  have hr₂le : r₀ + 1 ≤ r₂ := Nat.le_findGreatest (P := fun r => conf r X ≠ hx) (by omega) hr₀X
  have hr₂t' : r₂ ≤ t' := Nat.findGreatest_le t'
  have hr₂lt : r₂ < t' := by
    rcases Nat.eq_or_lt_of_le hr₂t' with e | e
    · rw [e] at hr₂X; exact absurd hX' hr₂X
    · exact e
  have hXafter : ∀ r, r₂ < r → r ≤ t' → conf r X = hx := by
    intro r h1 h2
    by_contra hne
    exact Nat.findGreatest_is_greatest (P := fun r => conf r X ≠ hx) h1 h2 hne
  have hor₂ : o r₂ = some (X, hx) := by
    have := moved_of_ne h (r := r₂) (by omega) (z := X)
      (by rw [hXafter (r₂ + 1) (by omega) (by omega)]; exact fun e => hr₂X e.symm)
    rwa [hXafter (r₂ + 1) (by omega) (by omega)] at this
  -- the components
  obtain ⟨dD, hDa, hDc⟩ := hall (r₀ + 1) (by omega) (by omega) hr₀X
  set a₂ := conf r₂ X with ha₂
  have ha₂X : I.owner a₂ = X := hown r₂ X
  have hca₂ : ∀ d, attached I cmp a₂ d → attached I cmp c d := by
    intro d hd
    obtain ⟨d₂, h2a, h2c⟩ := hall r₂ (by omega) hr₂t' hr₂X
    rw [attached_unique hd h2a]; exact h2c
  have hca : ∀ d, attached I cmp a d ↔ attached I cmp c d := by
    intro d; constructor
    · intro hd; rw [attached_unique hd hDa]; exact hDc
    · intro hd; rw [attached_unique hd hDc]; exact hDa
  have hcc' : ∀ d, attached I cmp c d → ¬ attached I cmp c' d := hsep'
  -- `Y` rests on `c` while `X` is on its hub
  have hYr₀ : ∀ r, t ≤ r → r ≤ r₀ → conf r Y = c :=
    hB.Y_stays hI h hown hval (by omega) hXr₀
  have hYend : ∀ r, r₂ + 1 ≤ r → r ≤ t' → conf r Y = c := by
    have := hB.Y_stays hI h hown hval ht' (t₁ := r₂ + 1) (fun r h1 h2 => hXafter r (by omega) h2)
    intro r h1 h2
    rw [this r h1 h2, ← this t' (by omega) le_rfl, hY']
  have hYr₂ : conf r₂ Y = c := by
    rw [← others_stay h (by omega) hor₂ hB.ne.symm]; exact hYend (r₂ + 1) le_rfl (by omega)
  have hr₀s' : r₀ ≤ s' := by
    by_contra hlt
    have e : c' = c := hYr₀ s' hs't (by omega)
    exact hcc' dD hDc (by rw [e]; exact hDc)
  -- clocks
  set κ1 : ℕ → ℕ := fun _ => r₀ with hκ1
  set P2 : ℕ → Prop := fun d => attached I cmp c' d with hP2
  set P7 : ℕ → Prop := fun d => attached I cmp c d with hP7
  set P14 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp c' d with hP14
  set κ2 := upd P2 s' κ1 with hκ2
  set κ7 := upd P7 r₂ κ2 with hκ7
  set κ7' := upd P7 (r₂ + 1) κ2 with hκ7'
  set κ12 := upd P7 t' κ7' with hκ12
  set κ13 := upd P2 t' κ12 with hκ13
  set κ14 := upd P14 t' κ13 with hκ14
  have e1 : mix conf X Y cmp hx c κ1 = conf r₀ :=
    mix_eq_conf (hXr₀ r₀ hr₀t le_rfl) (hYr₀ r₀ hr₀t le_rfl) (fun _ _ _ => rfl)
  have e7 : mix conf X Y cmp hx c κ7 = mix conf X Y cmp hx c κ7' := by
    funext z
    simp only [mix, hκ7, hκ7', upd]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · exact (others_stay h (by omega) hor₂ h1).symm
    · rfl
  have efin : mix conf X Y cmp hx c κ14 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ14, hκ13, hκ12, hκ7', hκ2, upd, hP2, hP7, hP14]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have k2c : ∀ d, attached I cmp c d → κ2 d = r₀ := fun d hd => by
    simp only [hκ2, upd, hP2]; rw [ite_eq_right (hcc' d hd)]
  have k7c : ∀ d, attached I cmp c d → κ7 d = r₂ := fun d hd => by
    simp only [hκ7, upd, hP7]; rw [ite_eq_left hd]
  have hv1 : Inv I (mix conf X Y cmp hx c κ1) := by rw [e1]; exact ⟨hown _, hval _⟩
  have S1 : RB I (conf t) (mix conf X Y cmp hx c κ1) (segMoves o t r₀) := by
    rw [e1]
    exact hB.rseg h hr₀t (by omega) hB.hxo hcY
      (fun r h1 h2 => ⟨Or.inl (hXr₀ r h1 h2), Or.inr (hYr₀ r h1 h2)⟩)
  have accS : segMoves o t r₀ ≤ ccnt o X Y cmp (fun _ => True) t r₀ := by
    have h1 := segMoves_le (o := o) (cmp := cmp) hB.ne t r₀
    have h2 := hB.core_static h hown (a := t) (b := r₀) (by omega)
      (fun r g1 g2 => by rw [hXr₀ r g1 g2, hX]) (fun r g1 g2 => hYr₀ r g1 g2)
    omega
  have accA : ccnt o X Y cmp P2 r₀ s' + ccnt o X Y cmp P2 s' t' = ccnt o X Y cmp P2 r₀ t' :=
    ccnt_split P2 hr₀s' hs't'
  have accB : ccnt o X Y cmp P7 r₀ r₂ + ccnt o X Y cmp P7 (r₂ + 1) t' ≤
      ccnt o X Y cmp P7 r₀ t' := by
    have e1 := ccnt_split (o := o) (X := X) (Y := Y) (cmp := cmp) P7 (show r₀ ≤ r₂ by omega)
      hr₂t'
    have e2 := ccnt_mono_int (o := o) (X := X) (Y := Y) (cmp := cmp) P7
      (show r₂ ≤ r₂ + 1 by omega) (le_refl t')
    omega
  have accC : ccnt o X Y cmp P2 r₀ t' + ccnt o X Y cmp P7 r₀ t' ≤
      ccnt o X Y cmp (fun d => P2 d ∨ P7 d) r₀ t' :=
    ccnt_disj (fun d h1 h2 => hcc' d h2 h1) (fun d hd => Or.inl hd) (fun d hd => Or.inr hd) r₀ t'
  have accD : ccnt o X Y cmp (fun d => P2 d ∨ P7 d) r₀ t' + ccnt o X Y cmp P14 r₀ t' ≤
      ccnt o X Y cmp (fun _ => True) r₀ t' :=
    ccnt_disj (fun d h1 h2 => by rcases h1 with h1 | h1; exact h2.2 h1; exact h2.1 h1)
      (fun _ _ => trivial) (fun _ _ => trivial) r₀ t'
  have accE : ccnt o X Y cmp (fun _ => True) t r₀ + ccnt o X Y cmp (fun _ => True) r₀ t' =
      ccnt o X Y cmp (fun _ => True) t t' :=
    ccnt_split _ hr₀t (by omega)
  refine RB.cast (RB.mono (RB.bind hI ⟨hown t, hval t⟩ S1 fun _ =>
    RB.bind hI hv1
    (hB.radv h hown P2 hr₀s' (le_trans hs't' ht') hv1 (fun _ _ _ _ => rfl)
      (nb_det hI h (hB.det_hx P2) (le_trans hs't' ht'))
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hd hP)) (le_trans hs't' ht'))) fun v2 =>
    RB.bind hI v2
    (hB.moveX_in κ2 haX hr₀X hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_move h (by omega) hoa)
      (fun s'' e => k2c _ ((hca _).1 (attached_of_twin e))) j hj)) fun v3 =>
    RB.bind hI v3 (hB.moveY_out hI hown κ2 hcY hchy hr₀X) fun v4 =>
    RB.bind hI v4
    (hB.moveY_in hI κ2 hc'Y hs'1 haX (fun j _ hj => free_of_clock hown (W := Y)
      (free_of_valid hval (i := Y))
      (fun s'' e => by simp only [hκ2, upd, hP2]; rw [ite_eq_left (attached_of_twin e)]) j hj))
      fun v5 =>
    RB.bind hI v5 (hB.moveX_out hown κ2 haX hr₀X hs'1) fun v6 =>
    RB.bind hI v6
    (hB.radv h hown P7 (τ := r₀) (τ' := r₂) (by omega) (by omega) v6 (fun z _ _ hz => k2c _ hz)
      (nb_det hI h (hB.det_hx P7) (by omega))
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hP hd)) (by omega))) fun v7 =>
    RB.bind hI v7
    (hB.moveX_in κ7 ha₂X hr₂X hc'Y (fun j hj _ => free_of_clock hown (W := X)
      (free_of_valid hval (i := X))
      (fun s'' e => k7c _ (hca₂ _ (attached_of_twin e))) j hj)) fun v8 =>
    RB.bind hI v8 (hB.moveY_out hI hown κ7 hc'Y hs'1 hr₂X) fun v9 =>
    RB.bind hI v9
    (hB.moveY_in hI κ7 hcY hchy ha₂X (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hYr₂]; exact free_of_valid hval (i := Y))
      (fun s'' e => k7c _ (attached_of_twin e)) j hj)) fun v10 =>
    RB.bind hI v10 (hB.moveX_out hown κ7 ha₂X hr₂X hchy) fun v11 =>
    RB.bind hI v11
    (RB.cast (hB.radv h hown P7 (τ := r₂ + 1) (by omega) ht' (e7 ▸ v11)
      (fun z _ _ hz => by simp only [hκ7', upd, hP7] at hz ⊢; rw [ite_eq_left hz])
      (nb_det hI h (hB.det_hx P7) ht')
      (fun r h1 h2 i s hot hiX hiY _ => nb_stay h ht' (W := Y)
        (fun r h1 h2 => hYend r h1 (by omega)) r h1 h2 i s hot hiX hiY hiY))
      e7.symm rfl) fun v12 =>
    RB.bind hI v12
    (hB.radv h hown P2 (τ := s') hs't' ht' v12
      (fun z _ _ hz => by
        simp only [hP2] at hz
        have hnc : ¬ attached I cmp c (cmp z) := fun hh => hcc' _ hh hz
        simp [hκ12, hκ7', hκ2, upd, hP7, hP2, hnc, hz])
      (nb_det hI h (hB.det_hx P2) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hd hP)) ht')) fun v13 =>
    hB.radv h hown P14 (τ := r₀) (by omega) ht' v13
      (fun z _ _ hz => by
        simp only [hP14] at hz
        simp [hκ13, hκ12, hκ7', hκ2, hκ1, upd, hP7, hP2, hz.1, hz.2])
      (nb_det hI h (hB.det_hx P14) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht'))
    (by omega)) rfl efin

/-- **Replay teleport, case C2 for star tops**: `X` and `Y` on leaves of a common component at both ends; in between `X`
visits another leaf `a'` at time `s`. -/
theorem StarTop.sC2 (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) (hXa : conf t X ≠ hx)
    (hYc : conf t Y ≠ hy)
    (hsame : ∃ d, attached I cmp (conf t X) d ∧ attached I cmp (conf t Y) d)
    {s : ℕ} (hts : t ≤ s) (hst' : s ≤ t') (hs1 : conf s X ≠ hx) (hsep' : ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t X) d) :
    RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + 6) := by
  set a := conf t X with ha
  set c := conf t Y with hc
  set a' := conf s X with ha'
  have haX : I.owner a = X := hown t X
  have hcY : I.owner c = Y := hown t Y
  have ha'X : I.owner a' = X := hown s X
  have htt : t ≤ t' := le_trans hts hst'
  have hsL : s ≤ L := le_trans hst' ht'
  obtain ⟨dD, hDa, hDc⟩ := hsame
  have hca : ∀ d, attached I cmp c d → attached I cmp a d := by
    intro d hd; rw [attached_unique hd hDc]; exact hDa
  have haa' : ∀ d, attached I cmp a' d → ¬ attached I cmp a d := hsep'
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp a c κ0 = conf t := mix_eq_conf rfl rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp a c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp a d ∧ ¬ attached I cmp a' d with hP1
  set P2 : ℕ → Prop := fun d => attached I cmp a' d with hP2
  set PA : ℕ → Prop := fun d => attached I cmp a d with hPA
  set κ1 := upd P1 t' κ0 with hκ1
  set κ2 := upd P2 s κ1 with hκ2
  set κ6 := upd PA t' κ2 with hκ6
  set κ10 := upd P2 t' κ6 with hκ10
  have efin : mix conf X Y cmp a c κ10 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ10, hκ6, hκ2, hκ1, upd, hP1, hP2, hPA]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have acc1 : ccnt o X Y cmp P2 t s + ccnt o X Y cmp P2 s t' = ccnt o X Y cmp P2 t t' :=
    ccnt_split P2 hts hst'
  have acc2 : ccnt o X Y cmp P1 t t' + ccnt o X Y cmp P2 t t' ≤
      ccnt o X Y cmp (fun d => P1 d ∨ P2 d) t t' :=
    ccnt_disj (fun d h1 h2 => h1.2 h2) (fun d hd => Or.inl hd) (fun d hd => Or.inr hd) t t'
  have acc3 : ccnt o X Y cmp (fun d => P1 d ∨ P2 d) t t' + ccnt o X Y cmp PA t t' ≤
      ccnt o X Y cmp (fun _ => True) t t' :=
    ccnt_disj (fun d h1 h2 => by rcases h1 with h1 | h1; exact h1.1 h2; exact haa' d h1 h2)
      (fun _ _ => trivial) (fun _ _ => trivial) t t'
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.radv h hown P1 htt ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 (hca d hd))) ht')) fun v1 =>
    RB.bind hI v1
    (hB.radv h hown P2 (τ := t) hts hsL v1
      (fun z _ _ hz => by
        simp only [hP2] at hz
        simp [hκ1, hκ0, upd, hP1, hz])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP hd)) hsL)
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP (hca d hd))) hsL)) fun v2 =>
    RB.bind hI v2 (hB.moveX_out hown κ2 haX hXa hYc) fun v3 =>
    RB.bind hI v3
    (hB.moveX_in κ2 ha'X hs1 hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_valid hval (i := X))
      (fun s'' e => by
        have he : attached I cmp a' (cmp (I.owner s'')) := attached_of_twin e
        simp [hκ2, upd, hP2, he]) j hj)) fun v4 =>
    RB.bind hI v4 (hB.moveY_out hI hown κ2 hcY hYc hs1) fun v5 =>
    RB.bind hI v5
    (hB.radv h hown PA (τ := t) htt ht' v5
      (fun z _ _ hz => by
        simp only [hPA] at hz
        have hna : ¬ attached I cmp a' (cmp z) := fun hh => haa' _ hh hz
        simp [hκ2, hκ1, hκ0, upd, hP2, hP1, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI PA) ht')) fun v6 =>
    RB.bind hI v6
    (hB.moveY_in hI κ6 hcY hYc ha'X (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s'' e => by simp [hκ6, upd, hPA, hca _ (attached_of_twin e)]) j hj)) fun v7 =>
    RB.bind hI v7 (hB.moveX_out hown κ6 ha'X hs1 hYc) fun v8 =>
    RB.bind hI v8
    (hB.moveX_in κ6 haX hXa hcY (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hX']; exact free_of_valid hval (i := X))
      (fun s'' e => by simp [hκ6, upd, hPA, attached_of_twin e]) j hj)) fun v9 =>
    hB.radv h hown P2 (τ := s) hst' ht' v9
      (fun z _ _ hz => by
        simp only [hP2] at hz
        have hna : ¬ attached I cmp a (cmp z) := haa' _ hz
        simp [hκ6, hκ2, upd, hPA, hP2, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP (hca d hd))) ht'))
    (by omega)) e0 efin

end Replay

/-! ### The hybrid theorem -/

/-- A **gear interval**: `X` and `Y` cycle all the time on the two leaves of one common
component. -/
def Gear (I : Inst k m) (cmp : Fin k → ℕ) (conf : ℕ → Conf k m) (X Y : Fin k) (hx hy : Fin m)
    (t t' : ℕ) : Prop :=
  ∃ a c d, a ≠ hx ∧ c ≠ hy ∧ attached I cmp a d ∧ attached I cmp c d ∧
    ∀ r, t ≤ r → r ≤ t' → (conf r X = hx ∨ conf r X = a) ∧ (conf r Y = hy ∨ conf r Y = c)

lemma gear_swap {I : Inst k m} {conf : ℕ → Conf k m} {hx hy : Fin m} {t t' : ℕ}
    (hg : Gear I cmp conf Y X hy hx t t') : Gear I cmp conf X Y hx hy t t' := by
  obtain ⟨a, c, d, h1, h2, h3, h4, h5⟩ := hg
  exact ⟨c, a, d, h2, h1, h4, h3, fun r r1 r2 => ⟨(h5 r r1 r2).2, (h5 r r1 r2).1⟩⟩

lemma coreMoves_swap (a b : ℕ) : coreMoves o Y X a b = coreMoves o X Y a b := by
  unfold coreMoves
  congr 1
  ext r
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, s, h | h⟩
  · exact ⟨h1, s, Or.inr h⟩
  · exact ⟨h1, s, Or.inl h⟩
  · exact ⟨h1, s, Or.inr h⟩
  · exact ⟨h1, s, Or.inl h⟩

section Hybrid

variable {I : Inst k m} {hx hy : Fin m} {conf : ℕ → Conf k m} {L : ℕ}

/-- A replay construction bounds the core moves of a cheapest run. -/
lemma core_le_of_RB
    (hcheap : ∀ a b N, a ≤ b → b ≤ L → Reach I (conf a) (conf b) N → segMoves o a b ≤ N)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) {c : ℕ}
    (hr : RB I (conf t) (conf t') (ccnt o X Y cmp (fun _ => True) t t' + c)) :
    coreMoves o X Y t t' ≤ c := by
  obtain ⟨N, hN, hr⟩ := hr
  have h1 := hcheap t t' N htt ht' hr
  have h2 := ccnt_add_core_le (o := o) (X := X) (Y := Y) (cmp := cmp) (fun _ => True) t t'
  omega

/-- The hybrid bound when `X` is on its hub. -/
theorem BridgeTop.core_hubX (hB : BridgeTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t))
    (hcheap : ∀ a b N, a ≤ b → b ≤ L → Reach I (conf a) (conf b) N → segMoves o a b ≤ N)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) (hX : conf t X = hx)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y)
    (hng : ¬ Gear I cmp conf X Y hx hy t t') : coreMoves o X Y t t' ≤ 8 := by
  have hX'' : conf t' X = hx := by rw [hX', hX]
  have hchy : conf t Y ≠ hy := by
    intro e; have := hval t X Y hB.ne; rw [hX, e, hB.htw] at this; exact this rfl
  by_cases hA1 : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s X ≠ hx ∧
      ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t Y) d
  · obtain ⟨s, h1, h2, h3, h4⟩ := hA1
    have := core_le_of_RB hcheap htt ht' (hB.rtpA1 hI h hown hval h1 h2 ht' hX hX'' hY' h3 h4)
    omega
  push Not at hA1
  by_cases hleaf : ∃ s₁, t ≤ s₁ ∧ s₁ ≤ t' ∧ conf s₁ X ≠ hx
  · obtain ⟨s₁, h1, h2, h3⟩ := hleaf
    by_cases hA2 : ∃ s', t ≤ s' ∧ s' ≤ t' ∧ conf s' Y ≠ hy ∧ conf s' Y ≠ conf t Y
    · obtain ⟨s', g1, g2, g3, g4⟩ := hA2
      exact core_le_of_RB hcheap htt ht'
        (hB.rtpA2 hI h hown hval ht' hX hX'' hY' h1 h2 h3 hA1 g1 g2 g3 g4)
    · push Not at hA2
      exfalso
      obtain ⟨d', he1, he2⟩ := hA1 s₁ h1 h2 h3
      refine hng ⟨conf s₁ X, conf t Y, d', h3, hchy, he1, he2, fun r r1 r2 => ⟨?_, ?_⟩⟩
      · by_cases hr : conf r X = hx
        · exact Or.inl hr
        · right
          obtain ⟨d, hd1, hd2⟩ := hA1 r r1 r2 hr
          have hdd := attached_unique hd2 he2
          obtain ⟨u, hu, rfl⟩ := hd1
          obtain ⟨u', hu', hu'd⟩ := he1
          exact hB.oneX _ _ _ _ (hown r X) hr (hown s₁ X) h3 hu hu' (by rw [hu'd, hdd])
      · by_cases hr : conf r Y = hy
        · exact Or.inl hr
        · exact Or.inr (hA2 r r1 r2 hr)
  · push Not at hleaf
    have hYs := hB.Y_stays hI h hown hval ht' (t₁ := t) (t₂ := t') (fun r r1 r2 => hleaf r r1 r2)
    have := hB.core_static h hown ht' (a := t) (b := t')
      (fun r r1 r2 => by rw [hleaf r r1 r2, hX]) hYs
    omega

/-- **The hybrid theorem** for runs with the invariants at all times. -/
theorem BridgeTop.core_moves_le' (hB : BridgeTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t))
    (hcheap : ∀ a b N, a ≤ b → b ≤ L → Reach I (conf a) (conf b) N → segMoves o a b ≤ N)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y)
    (hng : ¬ Gear I cmp conf X Y hx hy t t') : coreMoves o X Y t t' ≤ 8 := by
  by_cases hXh : conf t X = hx
  · exact hB.core_hubX hI h hown hval hcheap htt ht' hXh hX' hY' hng
  by_cases hYh : conf t Y = hy
  · rw [← coreMoves_swap]
    exact (hB.swap hI).core_hubX hI h hown hval hcheap htt ht' hYh hY' hX'
      (fun hg => hng (gear_swap hg))
  by_cases hsame : ∃ d, attached I cmp (conf t X) d ∧ attached I cmp (conf t Y) d
  · by_cases hXv : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s X ≠ hx ∧ conf s X ≠ conf t X
    · obtain ⟨s, h1, h2, h3, h4⟩ := hXv
      have := core_le_of_RB hcheap htt ht'
        (hB.rtpC2 hI h hown hval ht' hX' hY' hXh hYh hsame h1 h2 h3 h4)
      omega
    by_cases hYv : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s Y ≠ hy ∧ conf s Y ≠ conf t Y
    · obtain ⟨s, h1, h2, h3, h4⟩ := hYv
      obtain ⟨d, hd1, hd2⟩ := hsame
      have := core_le_of_RB hcheap htt ht'
        ((hB.swap hI).rtpC2 hI h hown hval ht' hY' hX' hYh hXh ⟨d, hd2, hd1⟩ h1 h2 h3 h4)
      rw [coreMoves_swap] at this
      omega
    · exfalso
      push Not at hXv hYv
      obtain ⟨d, hd1, hd2⟩ := hsame
      refine hng ⟨conf t X, conf t Y, d, hXh, hYh, hd1, hd2, fun r r1 r2 => ⟨?_, ?_⟩⟩
      · by_cases hr : conf r X = hx
        · exact Or.inl hr
        · exact Or.inr (hXv r r1 r2 hr)
      · by_cases hr : conf r Y = hy
        · exact Or.inl hr
        · exact Or.inr (hYv r r1 r2 hr)
  · push Not at hsame
    have := core_le_of_RB hcheap htt ht' (hB.rtpC1 hI h hown hval htt ht' hX' hY' hXh hYh hsame)
    omega

end Hybrid

/-- **The hybrid theorem.**  In a cheapest run of a bridge-star top over arbitrary components,
between two times with the same positions of `X` and `Y`, the core makes at most `8` moves unless
the interval is a gear interval. -/
theorem BridgeTop.core_moves_le {I : Inst k m} {hx hy : Fin m} {conf : ℕ → Conf k m} {L : ℕ}
    (hB : BridgeTop I X Y hx hy cmp) (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' ≤ L) (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y)
    (hng : ¬ Gear I cmp conf X Y hx hy t t') : coreMoves o X Y t t' ≤ 8 := by
  set conf' : ℕ → Conf k m := fun t => conf (min t L) with hconf'
  have h' : IsShortest I conf' o L := isShortest_trunc h
  have e : ∀ r, r ≤ L → conf' r = conf r := fun r hr => by simp only [hconf', min_eq_left hr]
  have hown' : ∀ t z, I.owner (conf' t z) = z := fun t z =>
    owner_conf h.1 hown _ (min_le_right _ _) z
  have hval' : ∀ t, Valid I (conf' t) := fun t =>
    valid_run hI h.1 hval _ (min_le_right _ _)
  refine hB.core_moves_le' hI h'.1 hown' hval'
    (fun a b N hab hb hr => segMoves_le_of_reach h' hab hb hr) htt ht'
    (by rw [e t' ht', e t (by omega)]; exact hX') (by rw [e t' ht', e t (by omega)]; exact hY') ?_
  rintro ⟨a, c, d, h1, h2, h3, h4, h5⟩
  exact hng ⟨a, c, d, h1, h2, h3, h4, fun r r1 r2 => by
    have := h5 r r1 r2; rwa [e r (by omega)] at this⟩

/-! ### Star tops: everything outside shared gears is bounded -/

/-- A **shared gear interval**: `X` and `Y` use only their hubs and leaves attached to one common
component `d`. -/
def SharedGear (I : Inst k m) (cmp : Fin k → ℕ) (conf : ℕ → Conf k m) (X Y : Fin k)
    (hx hy : Fin m) (t t' : ℕ) : Prop :=
  ∃ d, ∀ r, t ≤ r → r ≤ t' → (conf r X = hx ∨ attached I cmp (conf r X) d) ∧
    (conf r Y = hy ∨ attached I cmp (conf r Y) d)

lemma sharedGear_swap {I : Inst k m} {conf : ℕ → Conf k m} {hx hy : Fin m} {t t' : ℕ}
    (hg : SharedGear I cmp conf Y X hy hx t t') : SharedGear I cmp conf X Y hx hy t t' := by
  obtain ⟨d, h⟩ := hg
  exact ⟨d, fun r r1 r2 => ⟨(h r r1 r2).2, (h r r1 r2).1⟩⟩

section StarHybrid

variable {I : Inst k m} {hx hy : Fin m} {conf : ℕ → Conf k m} {L : ℕ}

theorem StarTop.core_hubX (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t))
    (hcheap : ∀ a b N, a ≤ b → b ≤ L → Reach I (conf a) (conf b) N → segMoves o a b ≤ N)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) (hX : conf t X = hx)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y)
    (hng : ¬ SharedGear I cmp conf X Y hx hy t t') : coreMoves o X Y t t' ≤ 8 := by
  have hX'' : conf t' X = hx := by rw [hX', hX]
  by_cases hA1 : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s X ≠ hx ∧
      ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t Y) d
  · obtain ⟨s, h1, h2, h3, h4⟩ := hA1
    have := core_le_of_RB hcheap htt ht' (hB.rtpA1 hI h hown hval h1 h2 ht' hX hX'' hY' h3 h4)
    omega
  push Not at hA1
  by_cases hleaf : ∃ s₁, t ≤ s₁ ∧ s₁ ≤ t' ∧ conf s₁ X ≠ hx
  · obtain ⟨s₁, h1, h2, h3⟩ := hleaf
    obtain ⟨d₀, hd₀a, hd₀c⟩ := hA1 s₁ h1 h2 h3
    by_cases hA2 : ∃ s', t ≤ s' ∧ s' ≤ t' ∧ conf s' Y ≠ hy ∧
        ∀ d, attached I cmp (conf t Y) d → ¬ attached I cmp (conf s' Y) d
    · obtain ⟨s', g1, g2, g3, g4⟩ := hA2
      exact core_le_of_RB hcheap htt ht'
        (hB.sA2 hI h hown hval ht' hX hX'' hY' h1 h2 h3 hA1 g1 g2 g3 g4)
    · push Not at hA2
      exfalso
      refine hng ⟨d₀, fun r r1 r2 => ⟨?_, ?_⟩⟩
      · by_cases hr : conf r X = hx
        · exact Or.inl hr
        · obtain ⟨d, hd1, hd2⟩ := hA1 r r1 r2 hr
          rw [attached_unique hd2 hd₀c] at hd1
          exact Or.inr hd1
      · by_cases hr : conf r Y = hy
        · exact Or.inl hr
        · obtain ⟨d, hd1, hd2⟩ := hA2 r r1 r2 hr
          rw [attached_unique hd1 hd₀c] at hd2
          exact Or.inr hd2
  · push Not at hleaf
    have hYs := hB.Y_stays hI h hown hval ht' (t₁ := t) (t₂ := t') (fun r r1 r2 => hleaf r r1 r2)
    have := hB.core_static h hown ht' (a := t) (b := t')
      (fun r r1 r2 => by rw [hleaf r r1 r2, hX]) hYs
    omega

theorem StarTop.core_moves_le' (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t))
    (hcheap : ∀ a b N, a ≤ b → b ≤ L → Reach I (conf a) (conf b) N → segMoves o a b ≤ N)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y)
    (hng : ¬ SharedGear I cmp conf X Y hx hy t t') : coreMoves o X Y t t' ≤ 8 := by
  by_cases hXh : conf t X = hx
  · exact hB.core_hubX hI h hown hval hcheap htt ht' hXh hX' hY' hng
  by_cases hYh : conf t Y = hy
  · rw [← coreMoves_swap]
    exact (hB.swap hI).core_hubX hI h hown hval hcheap htt ht' hYh hY' hX'
      (fun hg => hng (sharedGear_swap hg))
  by_cases hsame : ∃ d, attached I cmp (conf t X) d ∧ attached I cmp (conf t Y) d
  · obtain ⟨d₀, hd₀a, hd₀c⟩ := hsame
    by_cases hXv : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s X ≠ hx ∧
        ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t X) d
    · obtain ⟨s, h1, h2, h3, h4⟩ := hXv
      have := core_le_of_RB hcheap htt ht'
        (hB.sC2 hI h hown hval ht' hX' hY' hXh hYh ⟨d₀, hd₀a, hd₀c⟩ h1 h2 h3 h4)
      omega
    by_cases hYv : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s Y ≠ hy ∧
        ∀ d, attached I cmp (conf s Y) d → ¬ attached I cmp (conf t Y) d
    · obtain ⟨s, h1, h2, h3, h4⟩ := hYv
      have := core_le_of_RB hcheap htt ht'
        ((hB.swap hI).sC2 hI h hown hval ht' hY' hX' hYh hXh ⟨d₀, hd₀c, hd₀a⟩ h1 h2 h3 h4)
      rw [coreMoves_swap] at this
      omega
    · exfalso
      push Not at hXv hYv
      refine hng ⟨d₀, fun r r1 r2 => ⟨?_, ?_⟩⟩
      · by_cases hr : conf r X = hx
        · exact Or.inl hr
        · obtain ⟨d, hd1, hd2⟩ := hXv r r1 r2 hr
          rw [attached_unique hd2 hd₀a] at hd1
          exact Or.inr hd1
      · by_cases hr : conf r Y = hy
        · exact Or.inl hr
        · obtain ⟨d, hd1, hd2⟩ := hYv r r1 r2 hr
          rw [attached_unique hd2 hd₀c] at hd1
          exact Or.inr hd1
  · push Not at hsame
    have := core_le_of_RB hcheap htt ht' (hB.rtpC1 hI h hown hval htt ht' hX' hY' hXh hYh hsame)
    omega

end StarHybrid

/-- **The hybrid theorem for star tops.**  In a cheapest run of a star top over arbitrary
components, between two times with the same positions of `X` and `Y`, the core makes at most `8`
moves unless the interval is a shared gear interval (`X`, `Y` use only leaves of one common
component). -/
theorem StarTop.core_moves_le {I : Inst k m} {hx hy : Fin m} {conf : ℕ → Conf k m} {L : ℕ}
    (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' ≤ L) (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y)
    (hng : ¬ SharedGear I cmp conf X Y hx hy t t') : coreMoves o X Y t t' ≤ 8 := by
  set conf' : ℕ → Conf k m := fun t => conf (min t L) with hconf'
  have h' : IsShortest I conf' o L := isShortest_trunc h
  have e : ∀ r, r ≤ L → conf' r = conf r := fun r hr => by simp only [hconf', min_eq_left hr]
  have hown' : ∀ t z, I.owner (conf' t z) = z := fun t z =>
    owner_conf h.1 hown _ (min_le_right _ _) z
  have hval' : ∀ t, Valid I (conf' t) := fun t =>
    valid_run hI h.1 hval _ (min_le_right _ _)
  refine hB.core_moves_le' hI h'.1 hown' hval'
    (fun a b N hab hb hr => segMoves_le_of_reach h' hab hb hr) htt ht'
    (by rw [e t' ht', e t (by omega)]; exact hX') (by rw [e t' ht', e t (by omega)]; exact hY') ?_
  rintro ⟨d, hd⟩
  exact hng ⟨d, fun r r1 r2 => by have := hd r r1 r2; rwa [e r (by omega)] at this⟩

end MX
