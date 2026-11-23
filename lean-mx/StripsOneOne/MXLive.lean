import StripsOneOne.MXAlmostCyclic

/-!
# Live states: one doubly-cyclic token among almost-cyclic tokens (HANDOFF.md §45)

`component_bound` and `oneChoice_bound` on *live* states, in the style of `theoremE_live'`:
* every token other than `W` stays in a set `St z` of live states, follows `nxt z`, and has all live
  states on every return;
* dead states may be twinned arbitrarily, because their owners never enter them.

* `component_bound_st`, `oneChoice_bound_st`: the live-state versions.
* `nMoves_le_of_seg`: the segmentation of `nMoves_le_of_special` with an arbitrary per-segment bound.
* **`doublyCyclic_bound`**: let one token `X` be arbitrary and every other token almost cyclic with
  private bounded states (as in `almostCyclic_private`).  Then a cheapest run is polynomial.
  * Segment at the special moves of the other tokens.
  * Inside a segment every other token is a cycle token on its live cycle or stands still.  So the
    segment is a cheapest run of the restricted instance, bounded by `oneChoice_bound_st`.

So exponential behaviour in MX needs two or more doubly-cyclic tokens in one live system.
-/

namespace MX

variable {k m : ℕ}

/-- `p` is a live port of `C` at `W`: a state of `W` twinned to a live state of a token of `C`. -/
def IsPortSt (I : Inst k m) (St : Fin k → Set (Fin m)) (W : Fin k) (C : Finset (Fin k))
    (p : Fin m) : Prop :=
  I.owner p = W ∧ ∃ s, I.twin p = some s ∧ I.owner s ∈ C ∧ s ∈ St (I.owner s)

open Classical in
/-- The live ports of `C` that `W` visits up to time `L`. -/
noncomputable def portsVSt (I : Inst k m) (St : Fin k → Set (Fin m)) (conf : ℕ → Conf k m)
    (W : Fin k) (C : Finset (Fin k)) (L : ℕ) : Finset (Fin m) :=
  (visW conf W L).filter (IsPortSt I St W C)

open Classical in
/-- Entries into the states of `C` and into its live ports, at times in `[a, b)`. -/
noncomputable def cEntSt (I : Inst k m) (St : Fin k → Set (Fin m)) (o : ℕ → Option (Fin k × Fin m))
    (W : Fin k) (C : Finset (Fin k)) (a b : ℕ) : ℕ :=
  ∑ s, if I.owner s ∈ C ∨ IsPortSt I St W C s then nEnt o (I.owner s) s a b else 0

lemma cEntSt_split {I : Inst k m} {St : Fin k → Set (Fin m)} (o : ℕ → Option (Fin k × Fin m))
    (W : Fin k) (C : Finset (Fin k)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cEntSt I St o W C a c = cEntSt I St o W C a b + cEntSt I St o W C b c := by
  classical
  unfold cEntSt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · exact nEnt_split o _ s hab hbc
  · rfl

lemma cEntSt_step {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (St : Fin k → Set (Fin m)) (W : Fin k) (C : Finset (Fin k)) {t : ℕ}
    (ht : t + 1 ≤ L) : cEntSt I St o W C t (t + 1) ≤ 1 := by
  classical
  have e := nMoves_eq_add_sum (L := t + 1) (fun r hr => h r (by omega)) (T := t) (by omega)
  have hs := nMoves_succ_le o t
  have : cEntSt I St o W C t (t + 1) ≤ ∑ s, nEnt o (I.owner s) s t (t + 1) := by
    unfold cEntSt
    apply Finset.sum_le_sum
    intro s _
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  omega

lemma nEnt_le_cEntSt {I : Inst k m} {St : Fin k → Set (Fin m)} (o : ℕ → Option (Fin k × Fin m))
    (W : Fin k) (C : Finset (Fin k)) {s : Fin m} (hs : I.owner s ∈ C ∨ IsPortSt I St W C s)
    (a b : ℕ) : nEnt o (I.owner s) s a b ≤ cEntSt I St o W C a b := by
  classical
  unfold cEntSt
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  rw [ite_eq_left hs]

/-- Dead states are never entered. -/
lemma nEnt_dead {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {z : Fin k} {Sz : Set (Fin m)} (hSt : ∀ t, conf t z ∈ Sz) {s : Fin m}
    (hs : s ∉ Sz) (a b : ℕ) (hb : b ≤ L) : nEnt o z s a b = 0 := by
  unfold nEnt entSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hot
  rw [Finset.mem_Ico] at ht
  have hmv := h t (by omega)
  rw [hot] at hmv
  have := hSt (t + 1)
  rw [hmv.2, Function.update_self] at this
  exact hs this

/-- **Relative Lipschitz on live states.** -/
theorem nEnt_within_rel_st {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {B : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    {St : Fin k → Set (Fin m)} (hfol : ∀ z ∈ B, I.Follows z (nxt z))
    (hcyc : ∀ z ∈ B, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s) (T₀ : ℕ)
    {a : Fin k} (ha : a ∈ B) {s' : Fin m} (hs' : s' ∈ St a) :
    ∀ z d, Within I St B a z d → ∀ s ∈ St z, nEnt o z s T₀ L ≤ nEnt o a s' T₀ L + 2 * d + 1 := by
  have hunif : ∀ z ∈ B, ∀ s ∈ St z, ∀ s₁ ∈ St z, nEnt o z s T₀ L ≤ nEnt o z s₁ T₀ L + 1 := by
    intro z hz s hs s₁ hs₁
    by_cases he : s₁ = s
    · subst he; omega
    · exact nEnt_cycle_le h.1 (hfol z hz) (hown · z) he (hcyc z hz s₁ hs₁ s hs he) T₀ L le_rfl
  intro z d hw
  induction hw with
  | base => intro s hs; have := hunif a ha s hs s' hs'; omega
  | @step z z' d hw hz' hadj ih =>
    intro s hs
    obtain ⟨s₁, hs₁, s₁', hs₁', htw, hz₁, _, hne⟩ := hadj
    have e1 := nEnt_twin_le hI h htw hz₁ hne T₀ L le_rfl
    have e2 := ih s₁ hs₁
    have e3 := hunif z' hz' s hs s₁' hs₁'
    omega

section CompSt

variable {I : Inst k m} (hI : I.SymmTwin) {W : Fin k} {C : Finset (Fin k)} (hWC : W ∉ C)
  (hCne : C.Nonempty) {nxt : Fin k → Fin m → Fin m} {St : Fin k → Set (Fin m)}
  (hfolC : ∀ z ∈ C, I.Follows z (nxt z))
  (hcycC : ∀ z ∈ C, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s) {δ : ℕ}
  (hconn : ∀ a ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I St C a z d)
  (hcl : ∀ s s', I.owner s ∈ C → s ∈ St (I.owner s) → I.twin s = some s' →
    I.owner s' = W ∨ (I.owner s' ≠ W ∧ (I.owner s' ∈ C ∨ s' ∉ St (I.owner s'))))

include hfolC hcycC in
/-- Visibility of a watched state not owned by `W`: a live state of `C` is seen by its cycle token,
a dead state is never entered. -/
lemma vis_nonW_st {K : Finset (Fin k)} (hCK : C ⊆ K) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (hSt : ∀ t z, z ≠ W → conf t z ∈ St z) {T₀ : ℕ}
    {s' : Fin m} (hnW : I.owner s' ≠ W) (hcase : I.owner s' ∈ C ∨ s' ∉ St (I.owner s'))
    (hne' : s' ≠ conf T₀ (I.owner s')) :
    (I.owner s' ∈ K ∧ ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (I.owner s', conf T₀ (I.owner s')) →
      ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (I.owner s', s')) ∨
      ∀ t, T₀ ≤ t → t < L → o t ≠ some (I.owner s', s') := by
  by_cases hl : s' ∈ St (I.owner s')
  · have hC : I.owner s' ∈ C := hcase.resolve_right (fun hd => hd hl)
    exact Or.inl ⟨hCK hC, fun t₂ h1 h2 h3 => cycle_from h (hfolC _ hC) (hown · _) hne'
      (hcycC _ hC s' hl _ (hSt T₀ _ hnW) hne') h1 h2 rfl h3⟩
  · right
    intro t _ ht hot
    have hmv := h t ht
    rw [hot] at hmv
    have hc : conf (t + 1) (I.owner s') = s' := by rw [hmv.2, Function.update_self]
    have := hSt (t + 1) _ hnW
    rw [hc] at this
    exact hl this

include hI hWC hfolC hcycC hconn in
/-- After a weak anchor on a live state of `C`, at most `m(2δ + 3)` entries. -/
theorem cEntSt_suffix_le {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hSt : ∀ t z, z ≠ W → conf t z ∈ St z) {T₀ : ℕ} {y : Fin k} (hyC : y ∈ C) {s₀ : Fin m}
    (_hs₀ : I.owner s₀ = y) (hs₀l : s₀ ∈ St y) (hle : nEnt o y s₀ T₀ L ≤ 1) :
    cEntSt I St o W C T₀ L ≤ m * (2 * δ + 3) := by
  classical
  have hCle : ∀ z ∈ C, ∀ s, I.owner s = z → nEnt o z s T₀ L ≤ 2 * δ + 2 := by
    intro z hz s _
    by_cases hl : s ∈ St z
    · obtain ⟨d, hd, hw⟩ := hconn y hyC z hz
      have := nEnt_within_rel_st hI h hown hfolC hcycC T₀ hyC hs₀l z d hw s hl
      omega
    · have := nEnt_dead h.1 (fun t => hSt t z (fun e => hWC (e ▸ hz))) hl T₀ L le_rfl
      omega
  unfold cEntSt
  calc _ ≤ ∑ _s : Fin m, (2 * δ + 3) := by
        apply Finset.sum_le_sum
        intro s _
        split_ifs with hs
        · rcases hs with hsC | ⟨hoW, s', htw, hs'C, _⟩
          · have := hCle _ hsC s rfl; omega
          · have hne : I.owner s' ≠ I.owner s := by
              rw [hoW]; exact fun e => hWC (e ▸ hs'C)
            have e1 := nEnt_twin_le hI h htw rfl hne T₀ L le_rfl
            have e2 := hCle _ hs'C s' rfl
            omega
        · exact Nat.zero_le _
    _ = m * (2 * δ + 3) := by simp

include hI hWC in
/-- An anchor of `C ∪ {W}` at a time at which `W` is on a live port gives a weak anchor in `C`. -/
lemma weak_of_anchor_st {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hSt : ∀ t z, z ≠ W → conf t z ∈ St z) {T₀ : ℕ}
    (hu : IsPortSt I St W C (conf T₀ W)) {y : Fin k} (hyK : y ∈ insert W C)
    (hy : ∀ t, T₀ ≤ t → t < L → o t ≠ some (y, conf T₀ y)) :
    ∃ y' ∈ C, ∃ s₀, I.owner s₀ = y' ∧ s₀ ∈ St y' ∧ nEnt o y' s₀ T₀ L ≤ 1 := by
  have hzero : nEnt o y (conf T₀ y) T₀ L = 0 := by
    unfold nEnt entSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu'; rw [Finset.mem_Ico] at hu'; exact hy u hu'.1 hu'.2
  rcases Finset.mem_insert.1 hyK with hyW | hyC
  · obtain ⟨hoW, s, htw, hsC, hsl⟩ := hu
    rw [hyW] at hzero
    have e := nEnt_twin_le hI h (hI _ _ htw) hoW (fun e => hWC (e ▸ hsC)) T₀ L le_rfl
    exact ⟨I.owner s, hsC, s, rfl, hsl, by omega⟩
  · exact ⟨y, hyC, conf T₀ y, hown T₀ y, hSt T₀ y (fun e => hWC (e ▸ hyC)), by omega⟩

include hI hWC hCne hfolC hcycC hconn hcl in
/-- **`component_bound` on live states.** -/
theorem component_bound_st :
    ∀ n L (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)), IsShortest I conf o L →
      (∀ t z, I.owner (conf t z) = z) →
      (∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) →
      (∀ t z, z ≠ W → conf t z ∈ St z) →
      (portsVSt I St conf W C L).card ≤ n →
      cEntSt I St o W C 0 L ≤ (n + 1) * (m * (2 * δ + 3) + 1) := by
  classical
  -- the case without visited ports
  have hnoport : ∀ L (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)),
      IsShortest I conf o L → (∀ t z, I.owner (conf t z) = z) →
      (∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) →
      (∀ t z, z ≠ W → conf t z ∈ St z) →
      portsVSt I St conf W C L = ∅ → cEntSt I St o W C 0 L ≤ m * (2 * δ + 3) := by
    intro L conf o h hown hval hSt hemp
    obtain ⟨y, hyC, hy⟩ := anchor_vis hI h hown C hCne (T₀ := 0) (by
      intro z hz s' hs' hne
      have hne' : s' ≠ conf 0 (I.owner s') := fun e =>
        hval 0 z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
      have hzW : z ≠ W := fun e => hWC (e ▸ hz)
      have hlive : conf 0 z ∈ St (I.owner (conf 0 z)) := by rw [hown]; exact hSt 0 z hzW
      rcases hcl _ s' (by rw [hown]; exact hz) hlive hs' with hW' | ⟨hnW, hcase⟩
      swap
      · exact vis_nonW_st hfolC hcycC (subset_refl C) h.1 hown hSt hnW hcase hne'
      · refine Or.inr (fun t _ ht hot => ?_)
        have hmv := h.1 t ht
        rw [hot] at hmv
        have hc : conf (t + 1) (I.owner s') = s' := by rw [hmv.2, Function.update_self]
        rw [hW'] at hc
        have hp : IsPortSt I St W C s' := ⟨hW', conf 0 z, hI _ _ hs', by rw [hown]; exact hz, hlive⟩
        have : s' ∈ portsVSt I St conf W C L := by
          unfold portsVSt
          rw [Finset.mem_filter]
          exact ⟨mem_visW.2 ⟨t + 1, by omega, hc⟩, hp⟩
        rw [hemp] at this
        exact absurd this (Finset.notMem_empty _))
    have hzero : nEnt o y (conf 0 y) 0 L = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu; rw [Finset.mem_Ico] at hu; exact hy u hu.1 hu.2
    exact cEntSt_suffix_le hI hWC hfolC hcycC hconn h hown hSt hyC (hown 0 y)
      (hSt 0 y (fun e => hWC (e ▸ hyC))) (by omega)
  intro n
  induction n with
  | zero =>
    intro L conf o h hown hval hSt hcard
    have := hnoport L conf o h hown hval hSt (Finset.card_eq_zero.1 (by omega))
    omega
  | succ n ih =>
    intro L conf o h hown hval hSt hcard
    set V := portsVSt I St conf W C L with hVdef
    by_cases hVe : V = ∅
    · have := hnoport L conf o h hown hval hSt hVe
      nlinarith
    have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.2 hVe
    have hmemV : ∀ u, u ∈ V ↔ IsPortSt I St W C u ∧ ∃ t, t ≤ L ∧ conf t W = u := by
      intro u
      simp only [hVdef, portsVSt, Finset.mem_filter, mem_visW]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    have hex : ∀ u ∈ V, ∃ t, 0 ≤ t ∧ t ≤ L ∧ conf t W = u := by
      intro u hu; obtain ⟨_, t, ht, he⟩ := (hmemV u).1 hu; exact ⟨t, Nat.zero_le t, ht, he⟩
    -- the last first visit of a port
    obtain ⟨u₀, hu₀V, hT₁⟩ := Finset.exists_mem_eq_sup V hVne (firstAt conf W 0 L)
    set T₁ := V.sup (firstAt conf W 0 L)
    obtain ⟨_, hT₁L, hcT₁, hmin₁⟩ := firstAt_spec (hex u₀ hu₀V)
    rw [← hT₁] at hT₁L hcT₁ hmin₁
    have hu₀p : IsPortSt I St W C u₀ := ((hmemV u₀).1 hu₀V).1
    have hpre : ∀ T, T < T₁ → (portsVSt I St conf W C T).card ≤ n := by
      intro T hT
      have hsub : portsVSt I St conf W C T ⊆ V.erase u₀ := by
        intro u hu
        unfold portsVSt at hu
        rw [Finset.mem_filter] at hu
        obtain ⟨t, ht, he⟩ := mem_visW.1 hu.1
        refine Finset.mem_erase.2 ⟨?_, (hmemV u).2 ⟨hu.2, t, by omega, he⟩⟩
        rintro rfl
        have := hmin₁ t (Nat.zero_le t) (by omega) he
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu₀V] at this
      omega
    have hIH : ∀ T, T < T₁ → cEntSt I St o W C 0 T ≤ (n + 1) * (m * (2 * δ + 3) + 1) := fun T hT =>
      ih T conf o (isShortest_prefix h (by omega)) hown hval hSt (hpre T hT)
    by_cases hrest : ∀ t, T₁ ≤ t → t ≤ L → IsPortSt I St W C (conf t W) → conf t W = u₀
    · -- after `T₁` the only port `W` uses is `u₀`
      obtain ⟨y, hyK, hy⟩ := anchor_vis hI h hown (insert W C) ⟨W, Finset.mem_insert_self _ _⟩
        (T₀ := T₁) (by
          intro z hz s' hs' hne
          have hne' : s' ≠ conf T₁ (I.owner s') := fun e =>
            hval T₁ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
          rcases Finset.mem_insert.1 hz with hzW | hzC
          · rw [hzW, hcT₁] at hs'
            obtain ⟨_, s'', htw, hs''C, _⟩ := hu₀p
            rw [htw] at hs'
            cases Option.some_inj.1 hs'
            exact vis_nonW_st hfolC hcycC (Finset.subset_insert W C) h.1 hown hSt
              (fun e => hWC (e ▸ hs''C)) (Or.inl hs''C) hne'
          · have hzW : z ≠ W := fun e => hWC (e ▸ hzC)
            have hlive : conf T₁ z ∈ St (I.owner (conf T₁ z)) := by rw [hown]; exact hSt T₁ z hzW
            rcases hcl _ s' (by rw [hown]; exact hzC) hlive hs' with hW' | ⟨hnW, hcase⟩
            swap
            · exact vis_nonW_st hfolC hcycC (Finset.subset_insert W C) h.1 hown hSt hnW hcase hne'
            · refine Or.inr (fun t ht1 ht hot => ?_)
              have hmv := h.1 t ht
              rw [hot] at hmv
              have hc : conf (t + 1) (I.owner s') = s' := by rw [hmv.2, Function.update_self]
              rw [hW'] at hc
              have hp : IsPortSt I St W C s' := ⟨hW', conf T₁ z, hI _ _ hs', by rw [hown]; exact hzC,
                hlive⟩
              have := hrest (t + 1) (by omega) (by omega) (hc ▸ hp)
              rw [hc] at this
              exact hval T₁ z W hzW (by rw [hs', this, hcT₁]))
      obtain ⟨y', hy'C, s₀, hs₀, hs₀l, hle⟩ := weak_of_anchor_st hI hWC h hown hSt (by rw [hcT₁]; exact hu₀p)
        hyK hy
      have hsuf := cEntSt_suffix_le hI hWC hfolC hcycC hconn h hown hSt hy'C hs₀ hs₀l hle
      rcases Nat.eq_zero_or_pos T₁ with h0 | hpos
      · rw [h0] at hsuf; nlinarith
      · have h1 := hIH (T₁ - 1) (by omega)
        have h2 := cEntSt_step h.1 St W C (t := T₁ - 1) (by omega)
        have s1 := cEntSt_split (I := I) (St := St) o W C (Nat.zero_le (T₁ - 1)) (show T₁ - 1 ≤ T₁ by omega)
        have s2 := cEntSt_split (I := I) (St := St) o W C (Nat.zero_le T₁) hT₁L
        rw [show T₁ - 1 + 1 = T₁ by omega] at h2
        nlinarith
    · -- `W` uses another port after `T₁`
      push Not at hrest
      obtain ⟨t₃, ht₃a, ht₃b, ht₃p, ht₃c⟩ := hrest
      set S' := ((Finset.Icc T₁ L).image (fun t => conf t W)).filter (IsPortSt I St W C)
      have hexS : ∀ u ∈ S', ∃ t, T₁ ≤ t ∧ t ≤ L ∧ conf t W = u := by
        intro u hu
        obtain ⟨t, ht, he⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hu).1
        rw [Finset.mem_Icc] at ht
        exact ⟨t, ht.1, ht.2, he⟩
      have hmemS : ∀ t, T₁ ≤ t → t ≤ L → IsPortSt I St W C (conf t W) → conf t W ∈ S' :=
        fun t h1 h2 hp => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩, hp⟩
      have hportS : ∀ u ∈ S', IsPortSt I St W C u := fun u hu => (Finset.mem_filter.1 hu).2
      obtain ⟨us, husS, hmax⟩ := Finset.exists_max_image S' (firstAt conf W T₁ L)
        ⟨_, hmemS T₁ le_rfl hT₁L (by rw [hcT₁]; exact hu₀p)⟩
      obtain ⟨hFa, hFL, hcF, hFmin⟩ := firstAt_spec (hexS us husS)
      have hFlt : T₁ < firstAt conf W T₁ L us := by
        by_contra hle
        have hFeq : firstAt conf W T₁ L us = T₁ := by omega
        apply ht₃c
        obtain ⟨_, _, hcF', _⟩ := firstAt_spec (hexS _ (hmemS t₃ ht₃a ht₃b ht₃p))
        have := hmax _ (hmemS t₃ ht₃a ht₃b ht₃p)
        have hF3 : firstAt conf W T₁ L (conf t₃ W) = T₁ := by
          obtain ⟨h1, _, _, _⟩ := firstAt_spec (hexS _ (hmemS t₃ ht₃a ht₃b ht₃p))
          omega
        rw [hF3] at hcF'
        rw [← hcF', hcT₁]
      have husne : us ≠ conf T₁ W := by
        intro he
        have := hFmin T₁ le_rfl hT₁L he.symm
        omega
      have husV : us ∈ V := by
        obtain ⟨t, _, h2, h3⟩ := hexS us husS
        exact (hmemV us).2 ⟨hportS us husS, t, h2, h3⟩
      obtain ⟨_, _, hcτ, _⟩ := firstAt_spec (hex us husV)
      have hτ : firstAt conf W 0 L us ≤ T₁ := Finset.le_sup husV
      set T₀ := Nat.findGreatest (fun t => conf t W = us) T₁
      have hcT₀ : conf T₀ W = us := Nat.findGreatest_spec (P := fun t => conf t W = us) hτ hcτ
      have hT₀le : T₀ ≤ T₁ := Nat.findGreatest_le T₁
      have hgap : ∀ t, T₀ < t → t ≤ T₁ → conf t W ≠ us := fun t h1 h2 =>
        Nat.findGreatest_is_greatest (P := fun t => conf t W = us) h1 h2
      have hT₀lt : T₀ < T₁ := by
        rcases Nat.lt_or_eq_of_le hT₀le with hl | he
        · exact hl
        · exfalso; rw [he] at hcT₀; exact husne hcT₀.symm
      have hret : o (firstAt conf W T₁ L us - 1) = some (W, us) := by
        have hne : conf (firstAt conf W T₁ L us - 1 + 1) W ≠ conf (firstAt conf W T₁ L us - 1) W := by
          rw [show firstAt conf W T₁ L us - 1 + 1 = firstAt conf W T₁ L us by omega, hcF]
          intro he
          have := hFmin (firstAt conf W T₁ L us - 1) (by omega) (by omega) he.symm
          omega
        have := move_of_ne h.1 (t := firstAt conf W T₁ L us - 1) (by omega) hne
        rwa [show firstAt conf W T₁ L us - 1 + 1 = firstAt conf W T₁ L us by omega, hcF] at this
      -- visibility of the ports at `T₀`
      have hvisW : ∀ s', IsPortSt I St W C s' → s' ≠ us →
          (∃ t', T₀ ≤ t' ∧ t' < L ∧ o t' = some (W, s')) →
          ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (W, us) →
            ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (W, s') := by
        intro s' hs'p hs'u ⟨t', ht'1, ht'2, ht'3⟩ t₂ h1 h2 h3
        have hc2 : conf (t₂ + 1) W = us := by
          have := h.1 t₂ h2; rw [h3] at this; rw [this.2, Function.update_self]
        have hT₁t₂ : T₁ ≤ t₂ := by
          by_contra hc
          exact hgap (t₂ + 1) (by omega) (by omega) hc2
        have hFu : firstAt conf W T₁ L us ≤ t₂ + 1 := hFmin (t₂ + 1) (by omega) (by omega) hc2
        by_cases ht'T : t' < T₁
        · exact ⟨t', ht'1, by omega, ht'3⟩
        · have hc' : conf (t' + 1) W = s' := by
            have := h.1 t' ht'2; rw [ht'3] at this; rw [this.2, Function.update_self]
          have hs'S : s' ∈ S' := hc' ▸ hmemS (t' + 1) (by omega) (by omega) (hc'.symm ▸ hs'p)
          obtain ⟨hF1, hF2, hF3, _⟩ := firstAt_spec (hexS s' hs'S)
          have hle := hmax s' hs'S
          have hFne : firstAt conf W T₁ L s' ≠ firstAt conf W T₁ L us := by
            intro he; rw [he, hcF] at hF3; exact hs'u hF3.symm
          obtain ⟨t₁, a1, a2, a3⟩ := exists_entry h.1 (z := W) (s := s') (a := T₀)
            (b := firstAt conf W T₁ L s') hF2 (by rw [hcT₀]; exact Ne.symm hs'u) hF3 (by omega)
          exact ⟨t₁, a1, by omega, a3⟩
      obtain ⟨y, hyK, hy⟩ := anchor_vis hI h hown (insert W C) ⟨W, Finset.mem_insert_self _ _⟩
        (T₀ := T₀) (by
          intro z hz s' hs' hne
          have hne' : s' ≠ conf T₀ (I.owner s') := fun e =>
            hval T₀ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
          rcases Finset.mem_insert.1 hz with hzW | hzC
          · rw [hzW, hcT₀] at hs'
            obtain ⟨_, s'', htw, hs''C, _⟩ := hportS us husS
            rw [htw] at hs'
            cases Option.some_inj.1 hs'
            exact vis_nonW_st hfolC hcycC (Finset.subset_insert W C) h.1 hown hSt
              (fun e => hWC (e ▸ hs''C)) (Or.inl hs''C) hne'
          · have hzW : z ≠ W := fun e => hWC (e ▸ hzC)
            have hlive : conf T₀ z ∈ St (I.owner (conf T₀ z)) := by rw [hown]; exact hSt T₀ z hzW
            rcases hcl _ s' (by rw [hown]; exact hzC) hlive hs' with hW' | ⟨hnW, hcase⟩
            swap
            · exact vis_nonW_st hfolC hcycC (Finset.subset_insert W C) h.1 hown hSt hnW hcase hne'
            · have hp : IsPortSt I St W C s' := ⟨hW', conf T₀ z, hI _ _ hs', by rw [hown]; exact hzC,
                hlive⟩
              have hs'u : s' ≠ us := fun e => hval T₀ z W hzW (by rw [hs', e, hcT₀])
              rw [hW'] at hne' ⊢
              by_cases hent : ∃ t', T₀ ≤ t' ∧ t' < L ∧ o t' = some (W, s')
              · refine Or.inl ⟨Finset.mem_insert_self _ _, ?_⟩
                rw [hcT₀]
                exact hvisW s' hp hs'u hent
              · push Not at hent
                exact Or.inr hent)
      have hyC : y ∈ C := by
        rcases Finset.mem_insert.1 hyK with hyW | hyC
        · rw [hyW] at hy
          exact absurd (by rw [hcT₀]; exact hret)
            (hy (firstAt conf W T₁ L us - 1) (by omega) (by omega))
        · exact hyC
      have hzero : nEnt o y (conf T₀ y) T₀ L = 0 := by
        unfold nEnt entSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu; rw [Finset.mem_Ico] at hu; exact hy u hu.1 hu.2
      have hsuf := cEntSt_suffix_le hI hWC hfolC hcycC hconn h hown hSt (T₀ := T₀) hyC (hown T₀ y)
        (hSt T₀ y (fun e => hWC (e ▸ hyC))) (by omega)
      have h1 := hIH T₀ hT₀lt
      have s1 := cEntSt_split (I := I) (St := St) o W C (Nat.zero_le T₀) (show T₀ ≤ L by omega)
      nlinarith

end CompSt

/-! ### One choice token on live states -/

/-- **`oneChoice_bound` on live states.** -/
theorem oneChoice_bound_st {I : Inst k m} (hI : I.SymmTwin) {W : Fin k}
    {nxt : Fin k → Fin m → Fin m} {St : Fin k → Set (Fin m)}
    (hfol : ∀ z, z ≠ W → I.Follows z (nxt z))
    (hcyc : ∀ z, z ≠ W → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hSt : ∀ t z, z ≠ W → conf t z ∈ St z) :
    nMoves o L ≤ m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) := by
  classical
  set St' : Fin k → Set (Fin m) := fun z => if z = W then ∅ else St z with hSt'def
  have hSt'ne : ∀ u, u ≠ W → St' u = St u := fun u hu => by simp [hSt'def, hu]
  have hnotW : ∀ u v, (twinGraphSt I St').Adj u v → v ≠ W := by
    intro u v huv hvW
    rcases (SimpleGraph.fromRel_adj _ u v).1 huv with ⟨_, hr | hr⟩
    · obtain ⟨_, _, s', hs', _⟩ := hr
      rw [hvW] at hs'; simp [hSt'def] at hs'
    · obtain ⟨s, hs, _⟩ := hr
      rw [hvW] at hs; simp [hSt'def] at hs
  set B := (m + 1) * (m * (2 * (k - 1) + 3) + 1)
  have hcomp : ∀ z, z ≠ W → cEntSt I St o W (compSt I St' z) 0 L ≤ B := by
    intro z hz
    set C := compSt I St' z with hCdef
    have hzC : z ∈ C := self_mem_compSt I St' z
    have hCW : ∀ u ∈ C, u ≠ W := by
      intro u hu huW
      obtain ⟨p⟩ := mem_compSt.1 hu
      have hlen : 0 < p.length := by
        by_contra h0
        have := p.eq_of_length_eq_zero (by omega)
        exact hz (this.trans huW)
      have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hadj
      exact hnotW _ _ hadj huW
    have hWC : W ∉ C := fun hW => hCW W hW rfl
    refine component_bound_st hI hWC ⟨z, hzC⟩ (nxt := nxt) (St := St)
      (fun u hu => hfol u (hCW u hu)) (fun u hu => hcyc u (hCW u hu)) (δ := k - 1)
      (fun a ha u hu => by
        obtain ⟨d, hd, hw⟩ := compSt_within hI St' z a ha u hu
        exact ⟨d, hd, within_congr_st ha (fun v hv => hSt'ne v (hCW v hv)) hw⟩)
      (fun s s' hsC hsl htw => by
        by_cases hW' : I.owner s' = W
        · exact Or.inl hW'
        refine Or.inr ⟨hW', ?_⟩
        by_cases hsame : I.owner s' = I.owner s
        · exact Or.inl (hsame ▸ hsC)
        have hsSt : s ∈ St' (I.owner s) := by rw [hSt'ne _ (hCW _ hsC)]; exact hsl
        rcases compSt_closed hI St' z (I.owner s) hsC s hsSt s' htw rfl hsame with hC' | hd
        · exact Or.inl hC'
        · right; rw [hSt'ne _ hW'] at hd; exact hd)
      m L conf o h hown hval hSt ?_
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  rw [nMoves_eq_sum_nEnt h.1]
  calc _ ≤ ∑ _s : Fin m, B := by
        apply Finset.sum_le_sum
        intro s _
        have hB1 : 1 ≤ B := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _)
        by_cases hsW : I.owner s = W
        · by_cases hp : ∃ s', I.twin s = some s' ∧ I.owner s' ≠ W ∧ s' ∈ St (I.owner s')
          · obtain ⟨s', htw, hs'W, hs'l⟩ := hp
            have hport : IsPortSt I St W (compSt I St' (I.owner s')) s :=
              ⟨hsW, s', htw, self_mem_compSt I St' _, hs'l⟩
            exact le_trans (nEnt_le_cEntSt o W _ (Or.inr hport) 0 L) (hcomp _ hs'W)
          · have := nEnt_le_one_of h (z := I.owner s) (s := s) (a := 0) (b := L) le_rfl (by
              intro t _ ht i s₂ hi hot htw
              have hmv := h.1 t ht
              rw [hot] at hmv
              have hown₂ : I.owner s₂ = i := hmv.1.2.1
              have hiW : i ≠ W := by rw [hsW] at hi; exact hi
              have hl : s₂ ∈ St i := by
                have := hSt (t + 1) i hiW
                rwa [hmv.2, Function.update_self] at this
              exact hp ⟨s₂, hI _ _ htw, by rw [hown₂]; exact hiW, by rw [hown₂]; exact hl⟩)
            omega
        · by_cases hl : s ∈ St (I.owner s)
          · exact le_trans (nEnt_le_cEntSt o W _ (Or.inl (self_mem_compSt I St' _)) 0 L)
              (hcomp _ hsW)
          · have := nEnt_dead h.1 (fun t => hSt t (I.owner s) hsW) hl 0 L le_rfl
            omega
    _ = m * B := by simp

/-! ### Segmentation with an arbitrary segment bound -/

/-- If every segment without special moves costs at most `E`, a run costs at most
`(S + 1)·(E + 1)`. -/
theorem nMoves_le_of_seg {St : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L E : ℕ}
    (hseg : ∀ a b, a ≤ b → b ≤ L → spMoves St conf o a b = 0 → segMoves o a b ≤ E) :
    nMoves o L ≤ (spMoves St conf o 0 L + 1) * (E + 1) := by
  classical
  have key : ∀ n a, a ≤ L → spMoves St conf o a L ≤ n → segMoves o a L ≤ (n + 1) * (E + 1) := by
    intro n
    induction n with
    | zero =>
      intro a ha hc
      have := hseg a L ha le_rfl (by omega)
      nlinarith
    | succ n ih =>
      intro a ha hc
      by_cases h0 : spMoves St conf o a L = 0
      · have := hseg a L ha le_rfl h0; nlinarith
      · set F := (Finset.Ico a L).filter (Special St conf o)
        have hne : F.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro e; apply h0; show F.card = 0; rw [e]; rfl
        obtain ⟨r, hrF, hrmin⟩ : ∃ r ∈ F, ∀ u ∈ F, r ≤ u :=
          ⟨F.min' hne, F.min'_mem hne, fun u hu => F.min'_le u hu⟩
        obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hrF
        rw [Finset.mem_Ico] at hr1
        have hbefore : spMoves St conf o a r = 0 := by
          unfold spMoves
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hP
          rw [Finset.mem_Ico] at hu
          have := hrmin u (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hu.1, by omega⟩, hP⟩)
          omega
        have hat : spMoves St conf o r (r + 1) = 1 := by
          have := spMoves_one (St := St) (conf := conf) (o := o) r
          have hpos : 0 < spMoves St conf o r (r + 1) := by
            unfold spMoves
            exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, hr2⟩⟩
          omega
        have s1 := spMoves_split (St := St) (conf := conf) (o := o) hr1.1 (show r ≤ r + 1 by omega)
        have s2 := spMoves_split (St := St) (conf := conf) (o := o) (show a ≤ r + 1 by omega)
          (show r + 1 ≤ L by omega)
        have e1 := hseg a r hr1.1 (by omega) hbefore
        have e2 := segMoves_one (o := o) r
        have e3 := ih (r + 1) (by omega) (by omega)
        have g1 := segMoves_split (o := o) hr1.1 (show r ≤ r + 1 by omega)
        have g2 := segMoves_split (o := o) (show a ≤ r + 1 by omega) (show r + 1 ≤ L by omega)
        nlinarith
  have := key _ 0 (Nat.zero_le L) le_rfl
  have e : nMoves o L = segMoves o 0 L := by
    unfold nMoves segMoves; rw [Finset.range_eq_Ico]
  rw [e]; exact this

/-! ### One doubly-cyclic token -/

/-- **One doubly-cyclic token among almost-cyclic tokens.**  Every token `z ≠ X` has a live cycle
`St z` (no chords), a set `Bd z` of states entered at most `B` times, and a rank as in
`almostCyclic_bound`.  `X` is arbitrary.  Then a cheapest run is polynomial. -/
theorem doublyCyclic_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) (X : Fin k)
    (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hfol : ∀ z, z ≠ X → ∀ s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z →
      s' = nxt z s)
    (hcyc : ∀ z, z ≠ X → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Bd : Fin k → Finset (Fin m)) (ρ : Fin k → Fin m → ℕ)
    (hρc : ∀ z, z ≠ X → ∀ s s', s ∈ St z → s' ∈ St z → ρ z s = ρ z s')
    (hρ : ∀ z, z ≠ X → ∀ s s', I.owner s = z → I.edge s s' → s ∉ Bd z → s' ∉ Bd z →
      ¬ (s ∈ St z ∧ s' ∈ St z) → ρ z s < ρ z s')
    {B : ℕ} (hB : ∀ z, z ≠ X → ∀ d ∈ Bd z, nEnt o z d 0 L ≤ B) :
    nMoves o L ≤ (k * (2 * (m * (m * B + 1)) + 1) + 1) *
      (m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) + 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  set S2 : Fin k → Set (Fin m) := fun z => if z = X then Set.univ else St z with hS2def
  have hS2X : S2 X = Set.univ := by simp [hS2def]
  have hS2 : ∀ z, z ≠ X → S2 z = St z := fun z hz => by simp [hS2def, hz]
  -- the special moves are few
  have hz : ∀ z, zSp S2 conf o z 0 L ≤ 2 * (m * (m * B + 1)) + 1 := by
    intro z
    have e1 := zSp_le h.1 S2 z
    by_cases hzX : z = X
    · have : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro s _ hs; rw [hzX, hS2X] at hs; exact hs.2 trivial
      rw [this, Finset.sum_empty] at e1
      omega
    have e2 : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z)).sum
        (fun s => nEnt o z s 0 L) ≤ m * (m * B + 1) := by
      calc _ ≤ ∑ _s ∈ Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z), (m * B + 1) := by
            apply Finset.sum_le_sum
            intro s hs
            obtain ⟨_, hsS⟩ := (Finset.mem_filter.1 hs).2
            rw [hS2 z hzX] at hsS
            by_cases hsB : s ∈ Bd z
            · have := hB z hzX s hsB
              have : B ≤ m * B := Nat.le_mul_of_pos_left B (Fin.pos s)
              omega
            · have e := nEnt_le_bd h.1 hown (hρc z hzX) (hρ z hzX) hsS hsB (a := 0) (b := L) le_rfl
              have e' : ∑ d ∈ Bd z, nEnt o z d 0 L ≤ ∑ _d ∈ Bd z, B :=
                Finset.sum_le_sum (hB z hzX)
              rw [Finset.sum_const, smul_eq_mul] at e'
              have hc : (Bd z).card ≤ m := by
                calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
                  _ = m := by simp
              have : (Bd z).card * B ≤ m * B := Nat.mul_le_mul_right B hc
              omega
        _ ≤ m * (m * B + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
            apply Nat.mul_le_mul_right
            calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := by simp
    omega
  have hS : spMoves S2 conf o 0 L ≤ k * (2 * (m * (m * B + 1)) + 1) := by
    calc _ ≤ ∑ z, zSp S2 conf o z 0 L := spMoves_le_sum S2
      _ ≤ ∑ _z : Fin k, (2 * (m * (m * B + 1)) + 1) := Finset.sum_le_sum (fun z _ => hz z)
      _ = k * (2 * (m * (m * B + 1)) + 1) := by simp
  -- each segment is one choice token over cycle tokens
  set B₁ := m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1))
  have hseg : ∀ a b, a ≤ b → b ≤ L → spMoves S2 conf o a b = 0 → segMoves o a b ≤ B₁ := by
    intro a b hab hbL h0
    have hns : ∀ r, a ≤ r → r < b → ¬ Special S2 conf o r := by
      intro r h1 h2 hsp
      unfold spMoves at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_Ico.2 ⟨h1, h2⟩) hsp
    have hinv : ∀ r, a ≤ r → r ≤ b → ∀ z,
        (conf a z ∈ S2 z → conf r z ∈ S2 z) ∧ (conf a z ∉ S2 z → conf r z = conf a z) := by
      intro r h1 h2
      induction r with
      | zero =>
        intro z
        have : a = 0 := by omega
        subst this
        exact ⟨id, fun _ => rfl⟩
      | succ r ih =>
        intro z
        rcases Nat.eq_or_lt_of_le h1 with e | hlt
        · rw [← e]; exact ⟨id, fun _ => rfl⟩
        obtain ⟨i1, i2⟩ := ih (by omega) (by omega) z
        have hst := h.1 r (by omega)
        cases hot : o r with
        | none => rw [hot] at hst; rw [hst]; exact ⟨i1, i2⟩
        | some p =>
          obtain ⟨i, s⟩ := p
          rw [hot] at hst
          have hnot := hns r (by omega) (by omega)
          by_cases hiz : i = z
          · subst hiz
            have hlive : conf r i ∈ S2 i ∧ s ∈ S2 i := by
              by_contra hc
              apply hnot
              refine ⟨i, s, hot, ?_⟩
              by_cases h1 : conf r i ∈ S2 i
              · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
              · exact Or.inl h1
            have hc1 : conf (r + 1) i = s := by rw [hst.2, Function.update_self]
            refine ⟨fun _ => hc1 ▸ hlive.2, fun hna => ?_⟩
            exact absurd (i2 hna ▸ hlive.1) hna
          · rw [hst.2, Function.update_of_ne (Ne.symm hiz)]; exact ⟨i1, i2⟩
    set St₁ : Fin k → Set (Fin m) := fun z => if conf a z ∈ S2 z then S2 z else {conf a z}
      with hSt₁def
    set nxt₁ : Fin k → Fin m → Fin m :=
      fun z => if conf a z ∈ S2 z then nxt z else fun _ => conf a z with hnxt₁def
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
      simp only [hSt₁def]
      split_ifs with e
      · exact (hinv (a + r) (by omega) (by omega) z).1 e
      · exact (hinv (a + r) (by omega) (by omega) z).2 e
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
    have hbound := oneChoice_bound_st (I := I₁) hI₁ (W := X) (nxt := nxt₁) (St := St₁)
      (fun z hzX s s' hs he => by
        obtain ⟨he', hsSt, hs'St⟩ := he
        show s' = nxt₁ z s
        have hos : I.owner s = z := hs
        rw [hos] at hsSt hs'St
        simp only [hSt₁def] at hsSt hs'St
        simp only [hnxt₁def]
        split_ifs at hsSt hs'St ⊢ with e
        · rw [hS2 z hzX] at hsSt hs'St
          exact hfol z hzX s s' hsSt hs'St he' hos
        · exact hs'St)
      (fun z hzX s hs s' hs' hne => by
        simp only [hSt₁def] at hs hs'
        simp only [hnxt₁def]
        split_ifs at hs hs' ⊢ with e
        · rw [hS2 z hzX] at hs hs'
          exact hcyc z hzX s hs s' hs' hne
        · exact absurd (hs.trans hs'.symm) hne)
      htr (fun t z => hownt _ (by omega) z)
      (fun t z z' hzz => hvalt _ (by omega) z z' hzz)
      (fun t z _ => hin _ (min_le_right _ _) z)
    rw [← nMoves_shift o a b hab]
    exact hbound
  have := nMoves_le_of_seg hseg
  calc nMoves o L ≤ (spMoves S2 conf o 0 L + 1) * (B₁ + 1) := this
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end MX
