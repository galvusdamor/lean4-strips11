import StripsOneOne.MXTheoremF

/-!
# The core as a choice-change problem: one token may change its choices freely (HANDOFF.md §45)

Theorem F (`theoremF`) bounds a cheapest run by `(newMoves + 1)·poly`.  Here it suffices to count
the new moves of all tokens except one distinguished token `W`.

* `NewMoveExcept conf o W t`: the move at time `t` is new and its token is not `W`
  (`newMoveExcept_iff`).  `newMovesExcept conf o W L` counts them at times `< L`.
* `Inst.FunctionalExcept W`: every token other than `W` has a functional digraph.  `run_iter_tok`
  and `cyc_of_return_tok` are `run_iter` and `cyc_of_return` for one token `z ≠ W`.
* **`functionalExcept_bound`**: if every token other than `W` is functional, a cheapest run has at
  most `(m + 1)·(B + 1)` moves, with `B = m·((m + 1)·(m(2(k − 1) + 3) + 1))` the bound of
  `oneChoice_bound_st`.
  * Segment at the moves of tokens `≠ W` out of tail states (states off the cycles of
    `Inst.fsucc`).  A token leaves each tail state at most once, so there are at most `m` of them.
  * Inside a segment every token `≠ W` runs around its cycle or stands still, and `W` is arbitrary.
    Restricted to these live sets the segment is a cheapest run, bounded by `oneChoice_bound_st`.
* **`theoremF_except`**: a cheapest run has at most `(N_W + 1)·((m + 1)·(B + 1) + 1)` moves, where
  `N_W` counts the new moves of tokens `≠ W`.  Inside a segment without such moves every token
  `≠ W` repeats its departures, so keeping only the arcs these tokens use (and all arcs of `W`)
  gives an instance that is functional except at `W`.
* **`polyBound_of_newMoveBoundExcept`**: a polynomial bound on the new moves of all tokens but one
  (`NewMoveBoundExcept`) gives the MX target `PolyBound`.

So the core of MX is a choice-change problem in which one token may change its choices freely.
-/

namespace MX

variable {k m : ℕ}

/-! ### New moves of the tokens other than `W` -/

/-- A new move (`NewMove`) of a token other than `W`. -/
def NewMoveExcept (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (W : Fin k) (t : ℕ) :
    Prop :=
  ∃ z s, o t = some (z, s) ∧ z ≠ W ∧ ¬ Repeats conf o t z s

open Classical in
/-- The number of new moves of tokens other than `W` among the first `L` steps. -/
noncomputable def newMovesExcept (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (W : Fin k) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (NewMoveExcept conf o W)).card

lemma newMoveExcept_iff {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {W : Fin k}
    {t : ℕ} :
    NewMoveExcept conf o W t ↔ NewMove conf o t ∧ ∀ z s, o t = some (z, s) → z ≠ W := by
  constructor
  · rintro ⟨z, s, hot, hzW, hn⟩
    refine ⟨⟨z, s, hot, hn⟩, fun z' s' hot' => ?_⟩
    rw [hot] at hot'
    simp only [Option.some.injEq, Prod.mk.injEq] at hot'
    rw [← hot'.1]
    exact hzW
  · rintro ⟨⟨z, s, hot, hn⟩, hW⟩
    exact ⟨z, s, hot, hW z s hot, hn⟩

lemma newMovesExcept_le (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (W : Fin k)
    (L : ℕ) : newMovesExcept conf o W L ≤ newMoves conf o L := by
  classical
  unfold newMovesExcept newMoves
  apply Finset.card_le_card
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, (newMoveExcept_iff.1 ht.2).1⟩

/-! ### Instances that are functional except at `W` -/

/-- Every token other than `W` has a functional digraph. -/
def Inst.FunctionalExcept (I : Inst k m) (W : Fin k) : Prop :=
  ∀ s s₁ s₂, I.owner s ≠ W → I.edge s s₁ → I.edge s s₂ → I.owner s₁ = I.owner s →
    I.owner s₂ = I.owner s → s₁ = s₂

lemma Inst.fsucc_eq_except {I : Inst k m} {W : Fin k} (hF : I.FunctionalExcept W)
    {s s' : Fin m} (hs : I.owner s ≠ W) (he : I.edge s s') (ho : I.owner s' = I.owner s) :
    s' = I.fsucc s := by
  unfold Inst.fsucc
  split_ifs with h
  · exact hF _ _ _ hs he h.choose_spec.1 ho h.choose_spec.2
  · exact absurd ⟨s', he, ho⟩ h

/-- `run_iter` for one token `z ≠ W`. -/
theorem run_iter_tok {I : Inst k m} {W z : Fin k} (hF : I.FunctionalExcept W) (hzW : z ≠ W)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {a : ℕ} :
    ∀ t, a ≤ t → t ≤ L → conf t z = I.fsucc^[zMoves o z a t] (conf a z) := by
  intro t hat htL
  induction t, hat using Nat.le_induction with
  | base => simp [zMoves]
  | succ t hat ih =>
    rw [zMoves_succ o z hat]
    have hmv := h t (by omega)
    have ih := ih (by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hmv
      simp only [reduceCtorEq, exists_false, ite_false, add_zero]
      rw [hmv, ih]
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hmv
      by_cases hiz : i = z
      · subst hiz
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq', ite_true]
        rw [hmv.2, Function.update_self, Function.iterate_succ_apply', ← ih]
        exact I.fsucc_eq_except hF (by rw [hown t (by omega)]; exact hzW) hmv.1.1
          (by rw [hmv.1.2.1, hown t (by omega)])
      · have : ¬ ∃ s', some (i, s) = some (z, s') := by
          rintro ⟨s', hs'⟩
          exact hiz (Prod.ext_iff.1 (Option.some_inj.1 hs')).1
        rw [ite_eq_right_iff.2 (fun h => absurd h this), hmv.2,
          Function.update_of_ne (Ne.symm hiz), ih]
        rfl

/-- `cyc_of_return` for one token `z ≠ W`. -/
lemma cyc_of_return_tok {I : Inst k m} {W : Fin k} (hF : I.FunctionalExcept W)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {z : Fin k} (hzW : z ≠ W) {t₁ t₂ : ℕ}
    (h12 : t₁ < t₂) (ht₂ : t₂ ≤ L) {s : Fin m} (hot : o t₁ = some (z, s))
    (hc : conf t₂ z = conf t₁ z) :
    IsCyc I.fsucc (conf t₁ z) := by
  classical
  refine ⟨zMoves o z t₁ t₂, ?_, ?_⟩
  · unfold zMoves
    exact Finset.card_pos.2 ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, h12⟩, s, hot⟩⟩
  · rw [← run_iter_tok hF hzW h hown t₂ h12.le ht₂, hc]

/-- **Functional except at one token.**  If every token other than `W` has a functional digraph, a
cheapest run has at most `(m + 1)·(B + 1)` moves, with `B` the bound of `oneChoice_bound_st`. -/
theorem functionalExcept_bound {I : Inst k m} (hI : I.SymmTwin) {W : Fin k}
    (hF : I.FunctionalExcept W) {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ (m + 1) * (m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) + 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  -- the moves of tokens `≠ W` out of tail states
  set P : ℕ → Prop :=
    fun t => ∃ i s, o t = some (i, s) ∧ i ≠ W ∧ ¬ IsCyc I.fsucc (conf t i) with hP
  have hcount : ((Finset.range L).filter P).card ≤ m := by
    calc ((Finset.range L).filter P).card
        ≤ ((Finset.univ : Finset (Fin m)).image some).card := by
          apply Finset.card_le_card_of_injOn (fun t => (o t).map (fun x => conf t x.1))
          · intro t ht
            obtain ⟨_, i, s, hot, _⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
            exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨conf t i, Finset.mem_univ _, by simp [hot]⟩)
          · intro t₁ ht₁ t₂ ht₂ heq
            obtain ⟨ht₁L, i₁, s₁, hot₁, hW₁, hc₁⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht₁)
            obtain ⟨ht₂L, i₂, s₂, hot₂, hW₂, hc₂⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht₂)
            rw [Finset.mem_range] at ht₁L ht₂L
            simp only [hot₁, hot₂, Option.map_some, Option.some.injEq] at heq
            have hi : i₁ = i₂ := by
              rw [← hownt t₁ (by omega) i₁, ← hownt t₂ (by omega) i₂, heq]
            subst hi
            rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
            · exact absurd (cyc_of_return_tok hF h.1 hownt hW₁ hlt (by omega) hot₁ heq.symm) hc₁
            · exact heq'
            · exact absurd (cyc_of_return_tok hF h.1 hownt hW₂ hgt (by omega) hot₂ heq) hc₂
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  refine le_trans (nMoves_le_of_pred P (E := m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1))) ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro a b hab hbL hno
  -- tokens `≠ W` on tail states stand still
  have hstay : ∀ z, z ≠ W → ¬ IsCyc I.fsucc (conf a z) → ∀ r, a ≤ r → r ≤ b →
      conf r z = conf a z := by
    intro z hzW hz r har hrb
    induction r, har using Nat.le_induction with
    | base => rfl
    | succ r har ih =>
      have ih := ih (by omega)
      have hst := h.1 r (by omega)
      cases hot : o r with
      | none => rw [hot] at hst; rw [hst, ih]
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hst
        by_cases hiz : i = z
        · exact (hno r har (by omega)
            ⟨i, s, hot, by rw [hiz]; exact hzW, by rw [hiz, ih]; exact hz⟩).elim
        · rw [hst.2, Function.update_of_ne (Ne.symm hiz), ih]
  -- live sets: everything for `W`, the cycle of a token on a cyclic state, the state of a token on
  -- a tail state
  set St₁ : Fin k → Set (Fin m) := fun z => if z = W then Set.univ else
    if IsCyc I.fsucc (conf a z) then {s | ∃ n, I.fsucc^[n] (conf a z) = s} else {conf a z}
    with hSt₁
  set nxt₁ : Fin k → Fin m → Fin m := fun z =>
    if IsCyc I.fsucc (conf a z) then I.fsucc else fun _ => conf a z with hnxt₁
  set I₁ := I.restrict St₁
  have hI₁ : I₁.SymmTwin := hI
  set len := b - a
  have hrun : IsRun I (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    intro r hr
    have := h.1 (a + r) (by omega)
    simp only [show a + (r + 1) = a + r + 1 by omega]
    exact this
  have hin : ∀ r ≤ len, ∀ z, conf (a + r) z ∈ St₁ z := by
    intro r hr z
    by_cases hzW : z = W
    · simp [hSt₁, hzW]
    by_cases hc : IsCyc I.fsucc (conf a z)
    · simp only [hSt₁, hzW, hc, ite_true, ite_false, Set.mem_ofPred_eq]
      exact ⟨zMoves o z a (a + r), (run_iter_tok hF hzW h.1 hownt (a + r) (by omega)
        (by omega)).symm⟩
    · simp only [hSt₁, hzW, hc, ite_false, Set.mem_singleton_iff]
      exact hstay z hzW hc (a + r) (by omega) (by omega)
  have hrun₁ : IsRun I₁ (fun r => conf (a + r)) (fun r => o (a + r)) len :=
    isRun_restrict hrun (fun r hr z => hownt (a + r) (by omega) z) hin
  have hsh₁ : IsShortest I₁ (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    refine ⟨hrun₁, fun N hN => ?_⟩
    obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := hN
    have hR : Reach I (conf a) (conf b) N := by
      refine ⟨cf, of, Lf, isRun_of_restrict hrf, ?_, ?_, hNf⟩
      · rw [h0f]; simp
      · rw [hLf]; simp only [len]; rw [show a + (b - a) = b by omega]
    have := segMoves_le_of_reach h hab hbL hR
    rw [nMoves_shift o a b hab]
    exact this
  have htr := isShortest_trunc hsh₁
  have hbound := oneChoice_bound_st (I := I₁) hI₁ (W := W) (nxt := nxt₁) (St := St₁)
    (fun z hzW s s' hs he => by
      obtain ⟨he', hsSt, hs'St⟩ := he
      show s' = nxt₁ z s
      have hos : I.owner s = z := hs
      rw [hos] at hsSt hs'St
      by_cases hc : IsCyc I.fsucc (conf a z)
      · simp only [hSt₁, hzW, hc, ite_true, ite_false, Set.mem_ofPred_eq] at hs'St
        simp only [hnxt₁, hc, ite_true]
        obtain ⟨n, hn⟩ := hs'St
        have ho' : I.owner s' = I.owner s := by
          rw [← hn, I.owner_iterate_fsucc, hownt a (by omega) z, hos]
        exact I.fsucc_eq_except hF (by rw [hos]; exact hzW) he' ho'
      · simp only [hSt₁, hzW, hc, ite_false, Set.mem_singleton_iff] at hs'St
        simp only [hnxt₁, hc, ite_false]
        exact hs'St)
    (fun z hzW s hs s' hs' hne => by
      by_cases hc : IsCyc I.fsucc (conf a z)
      · simp only [hSt₁, hzW, hc, ite_true, ite_false, Set.mem_ofPred_eq] at hs hs'
        simp only [hnxt₁, hc, ite_true]
        obtain ⟨x, rfl⟩ := hs
        obtain ⟨y, rfl⟩ := hs'
        exact onEveryReturn_of_orbit hc hne
      · simp only [hSt₁, hzW, hc, ite_false, Set.mem_singleton_iff] at hs hs'
        exact absurd (hs.trans hs'.symm) hne)
    htr (fun t z => hownt _ (by omega) z)
    (fun t z z' hzz => hvalt _ (by omega) z z' hzz)
    (fun t z _ => hin _ (min_le_right _ _) z)
  rw [← nMoves_shift o a b hab]
  exact hbound

/-! ### Theorem F, counting the new moves of all tokens but one -/

/-- **Theorem F except at one token.**  A cheapest run has at most
`(N_W + 1)·((m + 1)·(B + 1) + 1)` moves, where `N_W` is the number of new moves of tokens other
than `W` and `B = m·((m + 1)·(m(2(k − 1) + 3) + 1))` is the bound of `oneChoice_bound_st`. -/
theorem theoremF_except {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) (W : Fin k) :
    nMoves o L ≤ (newMovesExcept conf o W L + 1) *
      ((m + 1) * (m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) + 1) + 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  apply nMoves_le_of_pred (NewMoveExcept conf o W)
  intro a b hab hbL hno
  -- inside the segment all departures of a token `≠ W` from one state go to the same target
  have hsame : ∀ r₂ r₁ z s₁ s₂, z ≠ W → a ≤ r₁ → r₁ < r₂ → r₂ < b → o r₁ = some (z, s₁) →
      o r₂ = some (z, s₂) → conf r₁ z = conf r₂ z → s₁ = s₂ := by
    intro r₂
    induction r₂ using Nat.strong_induction_on with
    | _ r₂ ih =>
    intro r₁ z s₁ s₂ hzW h1 h2 h3 ho1 ho2 hc
    have hrep : Repeats conf o r₂ z s₂ := by
      by_contra hc'
      exact hno r₂ (by omega) h3 ⟨z, s₂, ho2, hzW, hc'⟩
    obtain ⟨u, hu, hou, hcu, hbet⟩ := hrep
    rcases lt_trichotomy r₁ u with hlt | heq | hgt
    · exact ih u hu r₁ z s₁ s₂ hzW h1 hlt (by omega) ho1 hou (hc.trans hcu.symm)
    · subst heq
      rw [ho1] at hou
      exact (Prod.ext_iff.1 (Option.some_inj.1 hou)).2
    · exact absurd hc (hbet r₁ hgt h2 s₁ ho1)
  -- all arcs of `W`, and the arcs the other tokens use in the segment
  set E : Fin m → Fin m → Prop := fun s s' => I.owner s = W ∨
    ∃ r, a ≤ r ∧ r < b ∧ conf r (I.owner s) = s ∧ o r = some (I.owner s, s') with hE
  set I' := I.restrictEdges E with hI'
  have hF : I'.FunctionalExcept W := by
    intro s s₁ s₂ hsW he₁ he₂ _ _
    obtain ⟨_, hW₁ | ⟨r₁, h11, h12, hc1, ho1⟩⟩ := he₁
    · exact absurd hW₁ hsW
    obtain ⟨_, hW₂ | ⟨r₂, h21, h22, hc2, ho2⟩⟩ := he₂
    · exact absurd hW₂ hsW
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact hsame r₂ r₁ _ s₁ s₂ hsW h11 hlt h22 ho1 ho2 (hc1.trans hc2.symm)
    · subst heq
      rw [ho1] at ho2
      exact (Prod.ext_iff.1 (Option.some_inj.1 ho2)).2
    · exact (hsame r₁ r₂ _ s₂ s₁ hsW h21 hgt h12 ho2 ho1 (hc2.trans hc1.symm)).symm
  -- the shifted segment is a cheapest run of the restricted instance
  set len := b - a
  have hrun : IsRun I (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    intro r hr
    have := h.1 (a + r) (by omega)
    simp only [show a + (r + 1) = a + r + 1 by omega]
    exact this
  have hrun' : IsRun I' (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    refine isRun_restrictEdges hrun (fun r hr i s hot => Or.inr ?_)
    have ho : I.owner (conf (a + r) i) = i := hownt (a + r) (by omega) i
    refine ⟨a + r, by omega, by omega, ?_, ?_⟩
    · simp only [ho]
    · simp only [ho]; exact hot
  have hsh' : IsShortest I' (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    refine ⟨hrun', fun N hN => ?_⟩
    obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := hN
    have hR : Reach I (conf a) (conf b) N := by
      refine ⟨cf, of, Lf, isRun_of_restrictEdges hrf, ?_, ?_, hNf⟩
      · rw [h0f]; simp
      · rw [hLf]; simp only [len]; rw [show a + (b - a) = b by omega]
    have := segMoves_le_of_reach h hab hbL hR
    rw [nMoves_shift o a b hab]
    exact this
  have hb := functionalExcept_bound (I := I') hI hF hsh'
    (fun z => by show I.owner (conf (a + 0) z) = z; rw [Nat.add_zero]; exact hownt a (by omega) z)
    (by show Valid I (conf (a + 0)); rw [Nat.add_zero]; exact hvalt a (by omega))
  rw [← nMoves_shift o a b hab]
  exact hb

/-! ### The core of MX: bounding the choice changes of all tokens but one -/

/-- Every cheapest run (from a valid configuration, tokens on their own states, at least one token)
has a token `W` such that the other tokens make at most `q m k` new moves. -/
def NewMoveBoundExcept (q : ℕ → ℕ → ℕ) : Prop :=
  ∀ k m (I : Inst k m), 0 < k → I.SymmTwin → ∀ (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (L : ℕ), IsShortest I conf o L → Valid I (conf 0) →
    (∀ j, I.owner (conf 0 j) = j) → ∃ W, newMovesExcept conf o W L ≤ q m k

/-- Without tokens there are no moves. -/
lemma nMoves_eq_zero_of_fin_zero (o : ℕ → Option (Fin 0 × Fin m)) (L : ℕ) : nMoves o L = 0 := by
  unfold nMoves
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  cases hot : o t with
  | none => exact ht hot
  | some p => exact p.1.elim0

/-- **Bounding the choice changes of all tokens but one bounds MX.**  A bound `q` as in
`NewMoveBoundExcept` gives the MX target `PolyBound` with
`(q m k + 1)·((m + 1)·(m·((m + 1)·(m(2(k − 1) + 3) + 1)) + 1) + 1)`. -/
theorem polyBound_of_newMoveBoundExcept {q : ℕ → ℕ → ℕ} (hq : NewMoveBoundExcept q) :
    PolyBound (fun m k => (q m k + 1) *
      ((m + 1) * (m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) + 1) + 1)) := by
  intro k m I hI conf o L h hv h0
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [nMoves_eq_zero_of_fin_zero o L]
    exact Nat.zero_le _
  obtain ⟨W, hW⟩ := hq k m I hk hI conf o L h hv h0
  exact le_trans (theoremF_except hI h h0 hv W) (Nat.mul_le_mul_right _ (by omega))

end MX
