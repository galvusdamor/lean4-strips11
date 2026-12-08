import StripsOneOne.MXChoice
import StripsOneOne.MXCycleSt
import StripsOneOne.MXDomSet

/-!
# Cycle components attached to a single token (HANDOFF.md §45)

Let `C` be a set of cycle tokens joined inside `C` within distance `δ`, and let every twin of a
`C`-state be a `C`-state or a state of one token `W ∉ C`.  The states of `W` twinned into `C` are the
*ports* of `C`.  Nothing is assumed about `W` or the other tokens.  In a cheapest run, the entries
into `C`-states and into ports are at most `(n + 1)(m(2δ + 3) + 1)`, where `n` is the number of
ports `W` visits (`component_bound`).

The proof is `choice_bound`'s induction, run on the ports alone.
* `T₁` is the first visit of the port that `W` visits last for the first time.
* `u*` is the port whose first visit at or after `T₁` comes last.
* `T₀` is the last visit of `u*` up to `T₁`.
* At `T₀`, `W` enters every port it enters later before returning to `u*`.  So `anchor_vis` applies
  to `K = C ∪ {W}`, which is closed because `C`'s twins lie in `C ∪ {W}`.
* Deleting `W`'s window only frees the other tokens, so they need no conditions.

**Corollary (`oneChoice_bound`): an instance in which every token but one is a cycle token has
cheapest runs of at most `m·(m + 1)·(m(2k + 1) + 1)` moves.**  Its cycle tokens split into components
of the twin graph without `W`, and each component is bounded separately.  This extends Theorem E
and `choice_bound` (one component).

The remaining core is a cycle component whose external twins belong to *two or more* tokens.
-/

namespace MX

variable {k m : ℕ}

/-- `p` is a port of `C` at `W`: a state of `W` twinned into `C`. -/
def IsPort (I : Inst k m) (W : Fin k) (C : Finset (Fin k)) (p : Fin m) : Prop :=
  I.owner p = W ∧ ∃ s, I.twin p = some s ∧ I.owner s ∈ C

open Classical in
/-- The ports of `C` that `W` visits up to time `L`. -/
noncomputable def portsV (I : Inst k m) (conf : ℕ → Conf k m) (W : Fin k) (C : Finset (Fin k))
    (L : ℕ) : Finset (Fin m) :=
  (visW conf W L).filter (IsPort I W C)

open Classical in
/-- Entries into the states of `C` and into the ports of `C`, at times in `[a, b)`. -/
noncomputable def cEnt (I : Inst k m) (o : ℕ → Option (Fin k × Fin m)) (W : Fin k)
    (C : Finset (Fin k)) (a b : ℕ) : ℕ :=
  ∑ s, if I.owner s ∈ C ∨ IsPort I W C s then nEnt o (I.owner s) s a b else 0

lemma cEnt_split {I : Inst k m} (o : ℕ → Option (Fin k × Fin m)) (W : Fin k) (C : Finset (Fin k))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cEnt I o W C a c = cEnt I o W C a b + cEnt I o W C b c := by
  classical
  unfold cEnt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · exact nEnt_split o _ s hab hbc
  · rfl

lemma cEnt_self {I : Inst k m} (o : ℕ → Option (Fin k × Fin m)) (W : Fin k) (C : Finset (Fin k))
    (a : ℕ) : cEnt I o W C a a = 0 := by
  classical
  unfold cEnt
  apply Finset.sum_eq_zero
  intro s _
  split_ifs
  · simp [nEnt, entSet]
  · rfl

lemma cEnt_step {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (W : Fin k) (C : Finset (Fin k)) {t : ℕ} (ht : t + 1 ≤ L) :
    cEnt I o W C t (t + 1) ≤ 1 := by
  classical
  have e := nMoves_eq_add_sum (L := t + 1) (fun r hr => h r (by omega)) (T := t) (by omega)
  have hs := nMoves_succ_le o t
  have : cEnt I o W C t (t + 1) ≤ ∑ s, nEnt o (I.owner s) s t (t + 1) := by
    unfold cEnt
    apply Finset.sum_le_sum
    intro s _
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  omega

lemma within_congr_st {I : Inst k m} {St St' : Fin k → Set (Fin m)} {B : Finset (Fin k)}
    {a z : Fin k} {d : ℕ} (ha : a ∈ B) (hSt : ∀ z ∈ B, St z = St' z)
    (hw : Within I St B a z d) : Within I St' B a z d := by
  induction hw with
  | base => exact Within.base
  | @step z z' d hw hz' hadj ih =>
    refine Within.step ih hz' ?_
    obtain ⟨s, hs, s', hs', htw, h1, h2, hne⟩ := hadj
    have hz : z ∈ B := within_mem hw ha
    exact ⟨s, hSt z hz ▸ hs, s', hSt z' hz' ▸ hs', htw, h1, h2, hne⟩

section Comp

variable {I : Inst k m} (hI : I.SymmTwin) {W : Fin k} {C : Finset (Fin k)} (hWC : W ∉ C)
  (hCne : C.Nonempty) {nxt : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxt z)) {δ : ℕ}
  (hconn : ∀ a ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C a z d)
  (hcl : ∀ s s', I.owner s ∈ C → I.twin s = some s' → I.owner s' ∈ C ∨ I.owner s' = W)

include hI hWC hS hconn in
/-- **After a weak anchor in `C`, at most `m(2δ + 3)` entries.** -/
theorem cEnt_suffix_le {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {T₀ : ℕ} {y : Fin k}
    (hyC : y ∈ C) {s₀ : Fin m} (hs₀ : I.owner s₀ = y) (hle : nEnt o y s₀ T₀ L ≤ 1) :
    cEnt I o W C T₀ L ≤ m * (2 * δ + 3) := by
  classical
  have hCle : ∀ z ∈ C, ∀ s, I.owner s = z → nEnt o z s T₀ L ≤ 2 * δ + 2 := by
    intro z hz s hs
    obtain ⟨d, hd, hw⟩ := hconn y hyC z hz
    have := nEnt_within_rel hI h hown hS T₀ hyC hs₀ z d hw s hs
    omega
  unfold cEnt
  calc _ ≤ ∑ _s : Fin m, (2 * δ + 3) := by
        apply Finset.sum_le_sum
        intro s _
        split_ifs with hs
        · rcases hs with hsC | ⟨hoW, s', htw, hs'C⟩
          · have := hCle _ hsC s rfl; omega
          · have hne : I.owner s' ≠ I.owner s := by
              rw [hoW]; exact fun e => hWC (e ▸ hs'C)
            have e1 := nEnt_twin_le hI h htw rfl hne T₀ L le_rfl
            have e2 := hCle _ hs'C s' rfl
            omega
        · exact Nat.zero_le _
    _ = m * (2 * δ + 3) := by simp

include hI hWC in
/-- An anchor of `C ∪ {W}` at a time at which `W` sits on a port gives a weak anchor in `C`. -/
lemma weak_of_anchor {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {T₀ : ℕ}
    (hu : IsPort I W C (conf T₀ W)) {y : Fin k} (hyK : y ∈ insert W C)
    (hy : ∀ t, T₀ ≤ t → t < L → o t ≠ some (y, conf T₀ y)) :
    ∃ y' ∈ C, ∃ s₀, I.owner s₀ = y' ∧ nEnt o y' s₀ T₀ L ≤ 1 := by
  have hzero : nEnt o y (conf T₀ y) T₀ L = 0 := by
    unfold nEnt entSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu'; rw [Finset.mem_Ico] at hu'; exact hy u hu'.1 hu'.2
  rcases Finset.mem_insert.1 hyK with hyW | hyC
  · obtain ⟨hoW, s, htw, hsC⟩ := hu
    rw [hyW] at hzero
    have e := nEnt_twin_le hI h (hI _ _ htw) hoW (fun e => hWC (e ▸ hsC)) T₀ L le_rfl
    exact ⟨I.owner s, hsC, s, rfl, by omega⟩
  · exact ⟨y, hyC, conf T₀ y, hown T₀ y, by omega⟩

include hI hWC hCne hS hconn hcl in
/-- **A cycle component attached to one token is polynomial.**  See the module docstring. -/
theorem component_bound :
    ∀ n L (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)), IsShortest I conf o L →
      (∀ t z, I.owner (conf t z) = z) →
      (∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) →
      (portsV I conf W C L).card ≤ n →
      cEnt I o W C 0 L ≤ (n + 1) * (m * (2 * δ + 3) + 1) := by
  classical
  -- the case without visited ports
  have hnoport : ∀ L (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)),
      IsShortest I conf o L → (∀ t z, I.owner (conf t z) = z) →
      (∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) →
      portsV I conf W C L = ∅ → cEnt I o W C 0 L ≤ m * (2 * δ + 3) := by
    intro L conf o h hown hval hemp
    obtain ⟨y, hyC, hy⟩ := anchor_vis hI h hown C hCne (T₀ := 0) (by
      intro z hz s' hs' hne
      have hne' : s' ≠ conf 0 (I.owner s') := fun e =>
        hval 0 z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
      rcases hcl _ s' (by rw [hown]; exact hz) hs' with hC' | hW'
      · exact Or.inl ⟨hC', cycle_vis h.1 hown (hS _ hC') rfl hne'⟩
      · refine Or.inr (fun t _ ht hot => ?_)
        have hmv := h.1 t ht
        rw [hot] at hmv
        have hc : conf (t + 1) (I.owner s') = s' := by rw [hmv.2, Function.update_self]
        rw [hW'] at hc
        have hp : IsPort I W C s' := ⟨hW', conf 0 z, hI _ _ hs', by rw [hown]; exact hz⟩
        have : s' ∈ portsV I conf W C L := by
          unfold portsV
          rw [Finset.mem_filter]
          exact ⟨mem_visW.2 ⟨t + 1, by omega, hc⟩, hp⟩
        rw [hemp] at this
        exact absurd this (Finset.notMem_empty _))
    have hzero : nEnt o y (conf 0 y) 0 L = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu; rw [Finset.mem_Ico] at hu; exact hy u hu.1 hu.2
    exact cEnt_suffix_le hI hWC hS hconn h hown hyC (hown 0 y) (by omega)
  intro n
  induction n with
  | zero =>
    intro L conf o h hown hval hcard
    have := hnoport L conf o h hown hval (Finset.card_eq_zero.1 (by omega))
    omega
  | succ n ih =>
    intro L conf o h hown hval hcard
    set V := portsV I conf W C L with hVdef
    by_cases hVe : V = ∅
    · have := hnoport L conf o h hown hval hVe
      nlinarith
    have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.2 hVe
    have hmemV : ∀ u, u ∈ V ↔ IsPort I W C u ∧ ∃ t, t ≤ L ∧ conf t W = u := by
      intro u
      simp only [hVdef, portsV, Finset.mem_filter, mem_visW]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    have hex : ∀ u ∈ V, ∃ t, 0 ≤ t ∧ t ≤ L ∧ conf t W = u := by
      intro u hu; obtain ⟨_, t, ht, he⟩ := (hmemV u).1 hu; exact ⟨t, Nat.zero_le t, ht, he⟩
    -- the last first visit of a port
    obtain ⟨u₀, hu₀V, hT₁⟩ := Finset.exists_mem_eq_sup V hVne (firstAt conf W 0 L)
    set T₁ := V.sup (firstAt conf W 0 L)
    obtain ⟨_, hT₁L, hcT₁, hmin₁⟩ := firstAt_spec (hex u₀ hu₀V)
    rw [← hT₁] at hT₁L hcT₁ hmin₁
    have hu₀p : IsPort I W C u₀ := ((hmemV u₀).1 hu₀V).1
    have hpre : ∀ T, T < T₁ → (portsV I conf W C T).card ≤ n := by
      intro T hT
      have hsub : portsV I conf W C T ⊆ V.erase u₀ := by
        intro u hu
        unfold portsV at hu
        rw [Finset.mem_filter] at hu
        obtain ⟨t, ht, he⟩ := mem_visW.1 hu.1
        refine Finset.mem_erase.2 ⟨?_, (hmemV u).2 ⟨hu.2, t, by omega, he⟩⟩
        rintro rfl
        have := hmin₁ t (Nat.zero_le t) (by omega) he
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu₀V] at this
      omega
    have hIH : ∀ T, T < T₁ → cEnt I o W C 0 T ≤ (n + 1) * (m * (2 * δ + 3) + 1) := fun T hT =>
      ih T conf o (isShortest_prefix h (by omega)) hown hval (hpre T hT)
    by_cases hrest : ∀ t, T₁ ≤ t → t ≤ L → IsPort I W C (conf t W) → conf t W = u₀
    · -- after `T₁` the only port `W` uses is `u₀`
      obtain ⟨y, hyK, hy⟩ := anchor_vis hI h hown (insert W C) ⟨W, Finset.mem_insert_self _ _⟩
        (T₀ := T₁) (by
          intro z hz s' hs' hne
          have hne' : s' ≠ conf T₁ (I.owner s') := fun e =>
            hval T₁ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
          rcases Finset.mem_insert.1 hz with hzW | hzC
          · rw [hzW, hcT₁] at hs'
            obtain ⟨_, s'', htw, hs''C⟩ := hu₀p
            rw [htw] at hs'
            cases Option.some_inj.1 hs'
            exact Or.inl ⟨Finset.mem_insert_of_mem hs''C, cycle_vis h.1 hown (hS _ hs''C) rfl hne'⟩
          · rcases hcl _ s' (by rw [hown]; exact hzC) hs' with hC' | hW'
            · exact Or.inl ⟨Finset.mem_insert_of_mem hC', cycle_vis h.1 hown (hS _ hC') rfl hne'⟩
            · refine Or.inr (fun t ht1 ht hot => ?_)
              have hmv := h.1 t ht
              rw [hot] at hmv
              have hc : conf (t + 1) (I.owner s') = s' := by rw [hmv.2, Function.update_self]
              rw [hW'] at hc
              have hp : IsPort I W C s' := ⟨hW', conf T₁ z, hI _ _ hs', by rw [hown]; exact hzC⟩
              have := hrest (t + 1) (by omega) (by omega) (hc ▸ hp)
              rw [hc] at this
              have hzW : z ≠ W := fun e => hWC (e ▸ hzC)
              exact hval T₁ z W hzW (by rw [hs', this, hcT₁]))
      obtain ⟨y', hy'C, s₀, hs₀, hle⟩ := weak_of_anchor hI hWC h hown (by rw [hcT₁]; exact hu₀p)
        hyK hy
      have hsuf := cEnt_suffix_le hI hWC hS hconn h hown hy'C hs₀ hle
      rcases Nat.eq_zero_or_pos T₁ with h0 | hpos
      · rw [h0] at hsuf; nlinarith
      · have h1 := hIH (T₁ - 1) (by omega)
        have h2 := cEnt_step h.1 W C (t := T₁ - 1) (by omega)
        have s1 := cEnt_split (I := I) o W C (Nat.zero_le (T₁ - 1)) (show T₁ - 1 ≤ T₁ by omega)
        have s2 := cEnt_split (I := I) o W C (Nat.zero_le T₁) hT₁L
        rw [show T₁ - 1 + 1 = T₁ by omega] at h2
        nlinarith
    · -- `W` uses another port after `T₁`
      push Not at hrest
      obtain ⟨t₃, ht₃a, ht₃b, ht₃p, ht₃c⟩ := hrest
      set S' := ((Finset.Icc T₁ L).image (fun t => conf t W)).filter (IsPort I W C)
      have hexS : ∀ u ∈ S', ∃ t, T₁ ≤ t ∧ t ≤ L ∧ conf t W = u := by
        intro u hu
        obtain ⟨t, ht, he⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hu).1
        rw [Finset.mem_Icc] at ht
        exact ⟨t, ht.1, ht.2, he⟩
      have hmemS : ∀ t, T₁ ≤ t → t ≤ L → IsPort I W C (conf t W) → conf t W ∈ S' :=
        fun t h1 h2 hp => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩, hp⟩
      have hportS : ∀ u ∈ S', IsPort I W C u := fun u hu => (Finset.mem_filter.1 hu).2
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
      have hvisW : ∀ s', IsPort I W C s' → s' ≠ us →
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
            obtain ⟨_, s'', htw, hs''C⟩ := hportS us husS
            rw [htw] at hs'
            cases Option.some_inj.1 hs'
            exact Or.inl ⟨Finset.mem_insert_of_mem hs''C, cycle_vis h.1 hown (hS _ hs''C) rfl hne'⟩
          · rcases hcl _ s' (by rw [hown]; exact hzC) hs' with hC' | hW'
            · exact Or.inl ⟨Finset.mem_insert_of_mem hC', cycle_vis h.1 hown (hS _ hC') rfl hne'⟩
            · have hp : IsPort I W C s' := ⟨hW', conf T₀ z, hI _ _ hs', by rw [hown]; exact hzC⟩
              have hzW : z ≠ W := fun e => hWC (e ▸ hzC)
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
      have hsuf := cEnt_suffix_le hI hWC hS hconn h hown (T₀ := T₀) hyC (hown T₀ y) (by omega)
      have h1 := hIH T₀ hT₀lt
      have s1 := cEnt_split (I := I) o W C (Nat.zero_le T₀) (show T₀ ≤ L by omega)
      nlinarith

end Comp

/-! ### One non-cycle token -/

/-- A state's entries are at most the component count that contains it. -/
lemma nEnt_le_cEnt {I : Inst k m} (o : ℕ → Option (Fin k × Fin m)) (W : Fin k)
    (C : Finset (Fin k)) {s : Fin m} (hs : I.owner s ∈ C ∨ IsPort I W C s) (a b : ℕ) :
    nEnt o (I.owner s) s a b ≤ cEnt I o W C a b := by
  classical
  unfold cEnt
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  rw [ite_eq_left hs]

/-- **Every token but one is a cycle token: cheapest runs are polynomial.** -/
theorem oneChoice_bound {I : Inst k m} (hI : I.SymmTwin) {W : Fin k} {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ W → I.CycleTok z (nxt z)) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) :
    nMoves o L ≤ m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) := by
  classical
  set St : Fin k → Set (Fin m) := fun z => if z = W then ∅ else ownStates I z with hStdef
  have hStne : ∀ u, u ≠ W → St u = ownStates I u := fun u hu => by simp [hStdef, hu]
  have hnotW : ∀ u v, (twinGraphSt I St).Adj u v → v ≠ W := by
    intro u v huv hvW
    rcases (SimpleGraph.fromRel_adj _ u v).1 huv with ⟨_, hr | hr⟩
    · obtain ⟨_, _, s', hs', _⟩ := hr
      rw [hvW] at hs'; simp [hStdef] at hs'
    · obtain ⟨s, hs, _⟩ := hr
      rw [hvW] at hs; simp [hStdef] at hs
  set B := (m + 1) * (m * (2 * (k - 1) + 3) + 1)
  have hcomp : ∀ z, z ≠ W → cEnt I o W (compSt I St z) 0 L ≤ B := by
    intro z hz
    set C := compSt I St z with hCdef
    have hzC : z ∈ C := self_mem_compSt I St z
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
    refine component_bound hI hWC ⟨z, hzC⟩ (nxt := nxt) (fun u hu => hcyc u (hCW u hu))
      (δ := k - 1)
      (fun a ha u hu => by
        obtain ⟨d, hd, hw⟩ := compSt_within hI St z a ha u hu
        exact ⟨d, hd, within_congr_st ha (fun v hv => hStne v (hCW v hv)) hw⟩)
      (fun s s' hsC htw => by
        by_cases hsame : I.owner s' = I.owner s
        · exact Or.inl (hsame ▸ hsC)
        · have hsSt : s ∈ St (I.owner s) := by
            rw [hStne _ (hCW _ hsC)]; rfl
          rcases compSt_closed hI St z (I.owner s) hsC s hsSt s' htw rfl hsame with hC' | hd
          · exact Or.inl hC'
          · by_contra hno
            push Not at hno
            exact hd (by rw [hStne _ hno.2]; rfl))
      m L conf o h hown hval ?_
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  rw [nMoves_eq_sum_nEnt h.1]
  calc _ ≤ ∑ _s : Fin m, B := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hsW : I.owner s = W
        · by_cases hp : ∃ s', I.twin s = some s' ∧ I.owner s' ≠ W
          · obtain ⟨s', htw, hs'W⟩ := hp
            have hport : IsPort I W (compSt I St (I.owner s')) s :=
              ⟨hsW, s', htw, self_mem_compSt I St _⟩
            exact le_trans (nEnt_le_cEnt o W _ (Or.inr hport) 0 L) (hcomp _ hs'W)
          · have := nEnt_le_one_of h (z := I.owner s) (s := s) (a := 0) (b := L) le_rfl (by
              intro t _ ht i s₂ hi hot htw
              have hmv := h.1 t ht
              rw [hot] at hmv
              have hown₂ : I.owner s₂ = i := hmv.1.2.1
              exact hp ⟨s₂, hI _ _ htw, by rw [hown₂]; rw [hsW] at hi; exact hi⟩)
            have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _)
            omega
        · exact le_trans (nEnt_le_cEnt o W _ (Or.inl (self_mem_compSt I St _)) 0 L) (hcomp _ hsW)
    _ = m * B := by simp

/-! ### Tokens whose cycles pass private ports -/

/-- **A token whose every cycle passes a port of a private cycle component is polynomial.**  Let
`D` be a feedback set of `X` (`OnAllCyclesSet`), and let every `d ∈ D` be a port of a cycle
component private to `X`.  Then `X` enters every state at most `|D|·(m + 1)(m(2δ + 3) + 1) + 1`
times.  This holds whatever else `X` is twinned to, e.g. for every token of a top cycle of any
length whose cycles all carry private ports. -/
theorem privateDom_bound {I : Inst k m} (hI : I.SymmTwin) {X : Fin k} {D : Finset (Fin m)}
    {ρ : Fin m → ℕ} (hcyc : OnAllCyclesSet I X D ρ) {nxt : Fin k → Fin m → Fin m} {δ : ℕ}
    (hpriv : ∀ d ∈ D, ∃ C : Finset (Fin k), X ∉ C ∧ (∀ z ∈ C, I.CycleTok z (nxt z)) ∧
      (∀ a ∈ C, ∀ z ∈ C, ∃ e ≤ δ, Within I (ownStates I) C a z e) ∧
      (∀ s s', I.owner s ∈ C → I.twin s = some s' → I.owner s' ∈ C ∨ I.owner s' = X) ∧
      IsPort I X C d)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) (s : Fin m) :
    nEnt o X s 0 L ≤ D.card * ((m + 1) * (m * (2 * δ + 3) + 1)) + 1 := by
  classical
  set B := (m + 1) * (m * (2 * δ + 3) + 1)
  have hD : ∀ d ∈ D, nEnt o X d 0 L ≤ B := by
    intro d hd
    obtain ⟨C, hXC, hS, hconn, hcl, hp⟩ := hpriv d hd
    obtain ⟨hoX, s', _, hs'C⟩ := id hp
    have hb := component_bound hI hXC ⟨_, hs'C⟩ hS hconn hcl m L conf o h hown hval (by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp)
    have := nEnt_le_cEnt (I := I) o X C (s := d) (Or.inr hp) 0 L
    rw [hoX] at this
    exact le_trans this hb
  by_cases hs : s ∈ D
  · have := hD s hs
    have : B ≤ D.card * B := Nat.le_mul_of_pos_left B (Finset.card_pos.2 ⟨s, hs⟩)
    omega
  · have e1 := nEnt_le_domset h.1 (hown 0) hcyc hs (a := 0) (b := L) le_rfl
    have e2 : ∑ d ∈ D, nEnt o X d 0 L ≤ ∑ _d ∈ D, B := Finset.sum_le_sum hD
    rw [Finset.sum_const, smul_eq_mul] at e2
    omega

end MX
