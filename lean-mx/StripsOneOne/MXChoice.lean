import StripsOneOne.MXOneChoice
import StripsOneOne.MXWindowAnchor

/-!
# One choice token over a connected set of cycle tokens (HANDOFF.md §45)

Let `W` be a token with an *arbitrary* digraph, and let `B ∌ W` be a set of cycle tokens in which any
two tokens are joined by twin adjacencies inside `B` within distance `D`.  All other tokens never
move.  Then a cheapest run has at most `n·(m(2D + 2) + 1)` moves, where `n` is the number of states
`W` visits (`choice_bound`), hence at most `m·(m(2D + 2) + 1)` (`choice_bound'`).

Unlike `one_choice_bound` (`MXOneChoice.lean`), `W` needs no dominating state, and its states may be
twinned anywhere.  The proof is an induction on the number of states `W` visits.
* `T₁` is the first visit of the state `u₀` that `W` visits last for the first time.  Before `T₁`,
  `W` visits one state fewer.
* If `W` rests from `T₁` on, an anchor in `B` bounds the rest (`anchor_of_rest`).
* Otherwise let `u*` be the state whose first visit at or after `T₁` comes last, and `T₀ < T₁` the
  last time up to `T₁` at which `W` sits on `u*`.  Every state `W` enters after `T₀` is entered before
  `W` returns to `u*` (full visibility), so `anchor_vis` applies to `B ∪ {W}` at `T₀`.  `W` returns to
  `u*`, so the anchor lies in `B`.
* From an anchor in `B`, relative Lipschitz bounds every state of `B`, twin alternation bounds the
  states of `W` twinned into `B`, and every other state of `W` is entered at most once
  (`nEnt_le_one_of`).  So the moves after the anchor time are at most `m(2D + 2)`
  (`suffix_moves_le`).

The virtual-token reduction of HANDOFF §45 turns the shared gears of `StarTop.core_moves_le` into
instances of this theorem.
-/

namespace MX

variable {k m : ℕ}

/-! ### Counting helpers -/

/-- Entries split at an intermediate time. -/
lemma nEnt_split (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) : nEnt o z s a c = nEnt o z s a b + nEnt o z s b c := by
  unfold nEnt entSet
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

/-- The moves of a run are the moves of a prefix plus the entries after it. -/
lemma nMoves_eq_add_sum {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {T : ℕ} (hT : T ≤ L) :
    nMoves o L = nMoves o T + ∑ s, nEnt o (I.owner s) s T L := by
  rw [nMoves_eq_sum_nEnt h, nMoves_eq_sum_nEnt (L := T) (fun t ht => h t (by omega)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun s _ => nEnt_split o _ s (Nat.zero_le T) hT)

lemma nMoves_succ_le (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : nMoves o (t + 1) ≤ nMoves o t + 1 := by
  rw [nMoves_split o t 1]
  have : nMoves (fun r => o (t + r)) 1 ≤ 1 := by
    unfold nMoves
    calc _ ≤ (Finset.range 1).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  omega

/-- A change of position is a move of that token. -/
lemma move_of_ne {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {z : Fin k} (hne : conf (t + 1) z ≠ conf t z) :
    o t = some (z, conf (t + 1) z) := by
  have hs := h t ht
  cases hot : o t with
  | none => rw [hot] at hs; exact absurd (by rw [hs]) hne
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hs
    by_cases hiz : i = z
    · subst hiz; rw [hs.2, Function.update_self]
    · exact absurd (by rw [hs.2, Function.update_of_ne (Ne.symm hiz)]) hne

/-- A token that is not on `s` at time `a` and on `s` at time `b` enters `s` in between. -/
lemma exists_entry {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {z : Fin k} {s : Fin m} {a b : ℕ} (hb : b ≤ L)
    (ha : conf a z ≠ s) (hb' : conf b z = s) (hab : a ≤ b) :
    ∃ t, a ≤ t ∧ t < b ∧ o t = some (z, s) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact absurd hb' ha
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra hc
      have : a = b + 1 := by omega
      subst this; exact ha hb'
    by_cases hcb : conf b z = s
    · obtain ⟨t, h1, h2, h3⟩ := ih (by omega) hcb hab'
      exact ⟨t, h1, by omega, h3⟩
    · refine ⟨b, hab', by omega, ?_⟩
      have := move_of_ne h (t := b) (by omega) (z := z) (by rw [hb']; exact Ne.symm hcb)
      rw [this, hb']

/-- Cycle tokens see every other state of theirs before they return. -/
lemma cycle_vis {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {u : Fin k}
    {nxt : Fin m → Fin m} (hu : I.CycleTok u nxt) {T₀ : ℕ} {s' : Fin m} (hs' : I.owner s' = u)
    (hne : s' ≠ conf T₀ u) :
    ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (u, conf T₀ u) →
      ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (u, s') :=
  fun _ h1 h2 h3 =>
    cycle_from h hu.1 (hown · u) hne (hu.2 s' (conf T₀ u) hs' (hown T₀ u) hne) h1 h2 rfl h3

/-- **A state whose twin no other token enters is entered at most once** in a cheapest run. -/
theorem nEnt_le_one_of {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {z : Fin k} {s : Fin m} {a b : ℕ} (hb : b ≤ L)
    (hno : ∀ t, a ≤ t → t < b → ∀ i s₂, i ≠ z → o t = some (i, s₂) → I.twin s₂ ≠ some s) :
    nEnt o z s a b ≤ 1 := by
  have := card_le_of_between (entSet o z s a b) ∅ (by
    intro t ht t' ht' htt
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at ht ht'
    have hc : ∀ u, u < L → o u = some (z, s) → conf (u + 1) z = s := by
      intro u hu hou; have := h.1 u hu; rw [hou] at this; rw [this.2, Function.update_self]
    obtain ⟨u, _, i, s₂, hou, _, z', hz', hzi, h1, h2, htw⟩ :=
      blocked_of_shortest h {z} (fun _ => t + 1) (fun _ => t' + 1)
        (fun z' hz' => by
          rw [Finset.mem_singleton] at hz'; subst hz'
          exact ⟨by omega, by rw [hc t' (by omega) ht'.2, hc t (by omega) ht.2]⟩)
        (by omega) ht'.2 ⟨Finset.mem_singleton_self z, by omega, by omega⟩
    rw [Finset.mem_singleton] at hz'
    subst hz'
    rw [hc t (by omega) ht.2] at htw
    exact (hno u (by omega) (by omega) i s₂ (Ne.symm hzi) hou htw).elim)
  simpa [nEnt] using this

/-! ### The bound after an anchor -/

section Suffix

variable {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
  {L : ℕ} (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {W : Fin k}
  {B : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m} (hS : ∀ z ∈ B, I.CycleTok z (nxt z)) {D : ℕ}
  (hconn : ∀ a ∈ B, ∀ z ∈ B, ∃ d ≤ D, Within I (ownStates I) B a z d)
  (hfroz : ∀ t < L, ∀ i s, o t = some (i, s) → i = W ∨ i ∈ B)
include hI h hown hS hconn hfroz

/-- **Every state is entered at most `2D + 2` times after an anchor in `B`.** -/
theorem suffix_le_of_anchor {T₀ : ℕ} {y : Fin k} (hyB : y ∈ B)
    (hy : ∀ t, T₀ ≤ t → t < L → o t ≠ some (y, conf T₀ y)) (s : Fin m) :
    nEnt o (I.owner s) s T₀ L ≤ 2 * D + 2 := by
  have hzero : nEnt o y (conf T₀ y) T₀ L = 0 := by
    unfold nEnt entSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu; rw [Finset.mem_Ico] at hu; exact hy u hu.1 hu.2
  have hBle : ∀ z ∈ B, ∀ s, I.owner s = z → nEnt o z s T₀ L ≤ 2 * D + 1 := by
    intro z hz s hs
    obtain ⟨d, hdD, hw⟩ := hconn y hyB z hz
    have := nEnt_within_rel hI h hown hS T₀ hyB (s' := conf T₀ y) (hown T₀ y) z d hw s hs
    omega
  by_cases hsB : I.owner s ∈ B
  · have := hBle _ hsB s rfl; omega
  by_cases hsW : I.owner s = W
  · by_cases htB : ∃ s', I.twin s = some s' ∧ I.owner s' ∈ B
    · obtain ⟨s', hss', hs'B⟩ := htB
      have hne : I.owner s' ≠ I.owner s := fun e => hsB (e ▸ hs'B)
      have e1 := nEnt_twin_le hI h hss' rfl hne T₀ L le_rfl
      have e2 := hBle _ hs'B s' rfl
      omega
    · have := nEnt_le_one_of h (z := I.owner s) (s := s) (a := T₀) (b := L) le_rfl (by
        intro t _ h2 i s₂ hi hot htw
        have hmv := h.1 t h2
        rw [hot] at hmv
        have hown₂ : I.owner s₂ = i := hmv.1.2.1
        rcases hfroz t h2 i s₂ hot with hiW | hiB
        · exact hi (hiW.trans hsW.symm)
        · exact htB ⟨s₂, hI _ _ htw, by rw [hown₂]; exact hiB⟩)
      omega
  · have : nEnt o (I.owner s) s T₀ L = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hou
      rw [Finset.mem_Ico] at hu
      rcases hfroz u hu.2 _ _ hou with h1 | h1
      · exact hsW h1
      · exact hsB h1
    omega

/-- **At most `m(2D + 2)` moves after an anchor in `B`.** -/
theorem suffix_moves_le {T₀ : ℕ} (hT₀ : T₀ ≤ L) {y : Fin k} (hyB : y ∈ B)
    (hy : ∀ t, T₀ ≤ t → t < L → o t ≠ some (y, conf T₀ y)) :
    nMoves o L ≤ nMoves o T₀ + m * (2 * D + 2) := by
  rw [nMoves_eq_add_sum h.1 hT₀]
  have hsum : ∑ s, nEnt o (I.owner s) s T₀ L ≤ ∑ _s : Fin m, (2 * D + 2) :=
    Finset.sum_le_sum (fun s _ =>
      suffix_le_of_anchor hI h hown hS hconn hfroz hyB hy s)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

omit hconn in
/-- **If `W` rests from `T₀` on, some token of `B` never re-enters its time-`T₀` state.** -/
theorem anchor_of_rest (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hWB : W ∉ B) (hB : B.Nonempty) {T₀ : ℕ}
    (hrest : ∀ t, T₀ ≤ t → t ≤ L → conf t W = conf T₀ W) :
    ∃ y ∈ B, ∀ t, T₀ ≤ t → t < L → o t ≠ some (y, conf T₀ y) := by
  apply anchor_vis hI h hown B hB
  intro z hz s' hs' hne
  by_cases hs'B : I.owner s' ∈ B
  · left
    refine ⟨hs'B, cycle_vis h.1 hown (hS _ hs'B) rfl ?_⟩
    intro he
    exact hval T₀ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some he))
  · right
    intro t h1 h2 hot
    rcases hfroz t h2 _ _ hot with hW | hB'
    · have hmv := h.1 t h2
      rw [hot] at hmv
      have hc : conf (t + 1) (I.owner s') = s' := by rw [hmv.2, Function.update_self]
      rw [hW, hrest (t + 1) (by omega) (by omega)] at hc
      have hzW : z ≠ W := fun e => hWB (e ▸ hz)
      exact hval T₀ z W hzW (by rw [hs', hc])
    · exact hs'B hB'

end Suffix

/-! ### The induction on visited states -/

/-- The states `W` visits up to time `L`. -/
def visW (conf : ℕ → Conf k m) (W : Fin k) (L : ℕ) : Finset (Fin m) :=
  (Finset.range (L + 1)).image (fun t => conf t W)

lemma mem_visW {conf : ℕ → Conf k m} {W : Fin k} {L : ℕ} {u : Fin m} :
    u ∈ visW conf W L ↔ ∃ t, t ≤ L ∧ conf t W = u := by
  simp only [visW, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, he⟩; exact ⟨t, by omega, he⟩
  · rintro ⟨t, ht, he⟩; exact ⟨t, by omega, he⟩

open Classical in
/-- The first time in `[a, L]` at which `W` sits on `u` (`0` if there is none). -/
noncomputable def firstAt (conf : ℕ → Conf k m) (W : Fin k) (a L : ℕ) (u : Fin m) : ℕ :=
  if h : ∃ t, a ≤ t ∧ t ≤ L ∧ conf t W = u then Nat.find h else 0

lemma firstAt_spec {conf : ℕ → Conf k m} {W : Fin k} {a L : ℕ} {u : Fin m}
    (h : ∃ t, a ≤ t ∧ t ≤ L ∧ conf t W = u) :
    a ≤ firstAt conf W a L u ∧ firstAt conf W a L u ≤ L ∧ conf (firstAt conf W a L u) W = u ∧
      ∀ t, a ≤ t → t ≤ L → conf t W = u → firstAt conf W a L u ≤ t := by
  classical
  unfold firstAt
  split
  · rename_i h'
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec h'
    exact ⟨h1, h2, h3, fun t ht1 ht2 ht3 => Nat.find_min' h' ⟨ht1, ht2, ht3⟩⟩
  · contradiction

/-- **One choice token over a connected set of cycle tokens.**  See the module docstring. -/
theorem choice_bound {I : Inst k m} (hI : I.SymmTwin) {W : Fin k} {B : Finset (Fin k)}
    (hWB : W ∉ B) (hB : B.Nonempty) {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ B, I.CycleTok z (nxt z)) {D : ℕ}
    (hconn : ∀ a ∈ B, ∀ z ∈ B, ∃ d ≤ D, Within I (ownStates I) B a z d) :
    ∀ n L (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)), IsShortest I conf o L →
      (∀ t z, I.owner (conf t z) = z) →
      (∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) →
      (∀ t < L, ∀ i s, o t = some (i, s) → i = W ∨ i ∈ B) →
      (visW conf W L).card ≤ n + 1 → nMoves o L ≤ (n + 1) * (m * (2 * D + 2) + 1) := by
  intro n
  induction n with
  | zero =>
    intro L conf o h hown hval hfroz hcard
    have hrest : ∀ t, 0 ≤ t → t ≤ L → conf t W = conf 0 W := by
      intro t _ ht
      exact Finset.card_le_one.1 hcard _ (mem_visW.2 ⟨t, ht, rfl⟩) _
        (mem_visW.2 ⟨0, Nat.zero_le L, rfl⟩)
    obtain ⟨y, hyB, hy⟩ := anchor_of_rest hI h hown hS hfroz hval hWB hB hrest
    have := suffix_moves_le hI h hown hS hconn hfroz (Nat.zero_le L) hyB hy
    have h0 : nMoves o 0 = 0 := by simp [nMoves]
    nlinarith
  | succ n ih =>
    intro L conf o h hown hval hfroz hcard
    set V := visW conf W L
    have hVne : V.Nonempty := ⟨_, mem_visW.2 ⟨0, Nat.zero_le L, rfl⟩⟩
    have hex : ∀ u ∈ V, ∃ t, 0 ≤ t ∧ t ≤ L ∧ conf t W = u := by
      intro u hu; obtain ⟨t, ht, he⟩ := mem_visW.1 hu; exact ⟨t, Nat.zero_le t, ht, he⟩
    -- the last first visit
    obtain ⟨u₀, hu₀V, hT₁⟩ := Finset.exists_mem_eq_sup V hVne (firstAt conf W 0 L)
    set T₁ := V.sup (firstAt conf W 0 L)
    obtain ⟨_, hT₁L, hcT₁, hmin₁⟩ := firstAt_spec (hex u₀ hu₀V)
    rw [← hT₁] at hT₁L hcT₁ hmin₁
    -- prefixes before `T₁` miss `u₀`
    have hpre : ∀ T, T < T₁ → (visW conf W T).card ≤ n + 1 := by
      intro T hT
      have hsub : visW conf W T ⊆ V.erase u₀ := by
        intro u hu
        obtain ⟨t, ht, he⟩ := mem_visW.1 hu
        refine Finset.mem_erase.2 ⟨?_, mem_visW.2 ⟨t, by omega, he⟩⟩
        rintro rfl
        have := hmin₁ t (Nat.zero_le t) (by omega) he
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu₀V] at this
      omega
    have hIH : ∀ T, T < T₁ → nMoves o T ≤ (n + 1) * (m * (2 * D + 2) + 1) := fun T hT =>
      ih T conf o (isShortest_prefix h (by omega)) hown hval
        (fun t ht => hfroz t (by omega)) (hpre T hT)
    by_cases hrest : ∀ t, T₁ ≤ t → t ≤ L → conf t W = conf T₁ W
    · -- `W` rests from `T₁` on
      obtain ⟨y, hyB, hy⟩ := anchor_of_rest hI h hown hS hfroz hval hWB hB hrest
      have hsuf := suffix_moves_le hI h hown hS hconn hfroz hT₁L hyB hy
      rcases Nat.eq_zero_or_pos T₁ with h0 | hpos
      · rw [h0] at hsuf
        have : nMoves o 0 = 0 := by simp [nMoves]
        nlinarith
      · have h1 := hIH (T₁ - 1) (by omega)
        have h2 := nMoves_succ_le o (T₁ - 1)
        rw [show T₁ - 1 + 1 = T₁ by omega] at h2
        nlinarith
    · -- `W` moves on after `T₁`
      push Not at hrest
      obtain ⟨t₃, ht₃a, ht₃b, ht₃c⟩ := hrest
      set S' := (Finset.Icc T₁ L).image (fun t => conf t W)
      have hexS : ∀ u ∈ S', ∃ t, T₁ ≤ t ∧ t ≤ L ∧ conf t W = u := by
        intro u hu
        obtain ⟨t, ht, he⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_Icc] at ht
        exact ⟨t, ht.1, ht.2, he⟩
      have hmemS : ∀ t, T₁ ≤ t → t ≤ L → conf t W ∈ S' := fun t h1 h2 =>
        Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩
      obtain ⟨us, husS, hmax⟩ := Finset.exists_max_image S' (firstAt conf W T₁ L) ⟨_, hmemS T₁ le_rfl hT₁L⟩
      obtain ⟨hFa, hFL, hcF, hFmin⟩ := firstAt_spec (hexS us husS)
      -- `u*` is first reached strictly after `T₁`
      have hFlt : T₁ < (firstAt conf W T₁ L) us := by
        by_contra hle
        have hFeq : (firstAt conf W T₁ L) us = T₁ := by omega
        apply ht₃c
        obtain ⟨hFa', _, hcF', _⟩ := firstAt_spec (hexS _ (hmemS t₃ ht₃a ht₃b))
        have := hmax _ (hmemS t₃ ht₃a ht₃b)
        have hF3 : (firstAt conf W T₁ L) (conf t₃ W) = T₁ := by omega
        rw [hF3] at hcF'
        rw [hFeq] at hcF
        rw [hcF']
      have husne : us ≠ conf T₁ W := by
        intro he
        have := hFmin T₁ le_rfl hT₁L he.symm
        omega
      -- `u*` was visited up to `T₁`
      have husV : us ∈ V := by
        obtain ⟨t, h1, h2, h3⟩ := hexS us husS
        exact mem_visW.2 ⟨t, h2, h3⟩
      obtain ⟨_, _, hcτ, _⟩ := firstAt_spec (hex us husV)
      have hτ : firstAt conf W 0 L us ≤ T₁ := Finset.le_sup husV
      -- the last visit of `u*` up to `T₁`
      set T₀ := Nat.findGreatest (fun t => conf t W = us) T₁
      have hcT₀ : conf T₀ W = us := Nat.findGreatest_spec (P := fun t => conf t W = us) hτ hcτ
      have hT₀le : T₀ ≤ T₁ := Nat.findGreatest_le T₁
      have hgap : ∀ t, T₀ < t → t ≤ T₁ → conf t W ≠ us := fun t h1 h2 =>
        Nat.findGreatest_is_greatest (P := fun t => conf t W = us) h1 h2
      have hT₀lt : T₀ < T₁ := by
        rcases Nat.lt_or_eq_of_le hT₀le with hl | he
        · exact hl
        · exfalso; rw [he] at hcT₀; exact husne hcT₀.symm
      -- `W` re-enters `u*` at `F u* - 1`
      have hret : o ((firstAt conf W T₁ L) us - 1) = some (W, us) := by
        have hne : conf ((firstAt conf W T₁ L) us - 1 + 1) W ≠ conf ((firstAt conf W T₁ L) us - 1) W := by
          rw [show (firstAt conf W T₁ L) us - 1 + 1 = (firstAt conf W T₁ L) us by omega, hcF]
          intro he
          have := hFmin ((firstAt conf W T₁ L) us - 1) (by omega) (by omega) he.symm
          omega
        have := move_of_ne h.1 (t := (firstAt conf W T₁ L) us - 1) (by omega) hne
        rwa [show (firstAt conf W T₁ L) us - 1 + 1 = (firstAt conf W T₁ L) us by omega, hcF] at this
      -- full visibility of `W` at `T₀`
      have hvisW : ∀ s', s' ≠ us → (∃ t', T₀ ≤ t' ∧ t' < L ∧ o t' = some (W, s')) →
          ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (W, us) →
            ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (W, s') := by
        intro s' hs'u ⟨t', ht'1, ht'2, ht'3⟩ t₂ h1 h2 h3
        have hc2 : conf (t₂ + 1) W = us := by
          have := h.1 t₂ h2; rw [h3] at this; rw [this.2, Function.update_self]
        have hT₁t₂ : T₁ ≤ t₂ := by
          by_contra hc
          exact hgap (t₂ + 1) (by omega) (by omega) hc2
        have hFu : (firstAt conf W T₁ L) us ≤ t₂ + 1 := hFmin (t₂ + 1) (by omega) (by omega) hc2
        by_cases ht'T : t' < T₁
        · exact ⟨t', ht'1, by omega, ht'3⟩
        · have hc' : conf (t' + 1) W = s' := by
            have := h.1 t' ht'2; rw [ht'3] at this; rw [this.2, Function.update_self]
          have hs'S : s' ∈ S' := hc' ▸ hmemS (t' + 1) (by omega) (by omega)
          obtain ⟨hF1, hF2, hF3, _⟩ := firstAt_spec (hexS s' hs'S)
          have hle := hmax s' hs'S
          have hFne : (firstAt conf W T₁ L) s' ≠ (firstAt conf W T₁ L) us := by
            intro he; rw [he, hcF] at hF3; exact hs'u hF3.symm
          obtain ⟨t₁, a1, a2, a3⟩ := exists_entry h.1 (z := W) (s := s') (a := T₀) (b := (firstAt conf W T₁ L) s')
            hF2 (by rw [hcT₀]; exact Ne.symm hs'u) hF3 (by omega)
          exact ⟨t₁, a1, by omega, a3⟩
      obtain ⟨y, hyK, hy⟩ := anchor_vis hI h hown (insert W B) ⟨W, Finset.mem_insert_self _ _⟩
        (T₀ := T₀) (by
          intro z hz s' hs' hne
          have hne' : s' ≠ conf T₀ (I.owner s') := by
            intro he
            exact hval T₀ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some he))
          by_cases hs'B : I.owner s' ∈ B
          · exact Or.inl ⟨Finset.mem_insert_of_mem hs'B,
              cycle_vis h.1 hown (hS _ hs'B) rfl hne'⟩
          by_cases hs'W : I.owner s' = W
          · rw [hs'W] at hne' ⊢
            rw [hcT₀] at hne'
            by_cases hent : ∃ t', T₀ ≤ t' ∧ t' < L ∧ o t' = some (W, s')
            · left
              refine ⟨Finset.mem_insert_self _ _, ?_⟩
              rw [hcT₀]
              exact hvisW s' hne' hent
            · right
              push Not at hent
              exact hent
          · right
            intro t h1 h2 hot
            rcases hfroz t h2 _ _ hot with h3 | h3
            · exact hs'W h3
            · exact hs'B h3)
      -- the anchor is not `W`
      have hyB : y ∈ B := by
        rcases Finset.mem_insert.1 hyK with hyW | hyB
        · rw [hyW] at hy
          exact absurd (by rw [hcT₀]; exact hret)
            (hy ((firstAt conf W T₁ L) us - 1) (by omega) (by omega))
        · exact hyB
      have hsuf := suffix_moves_le hI h hown hS hconn hfroz (by omega) hyB hy
      have h1 := hIH T₀ hT₀lt
      nlinarith

/-- **One choice token over a connected set of cycle tokens: at most `m(m(2D + 2) + 1)` moves.** -/
theorem choice_bound' {I : Inst k m} (hI : I.SymmTwin) {W : Fin k} {B : Finset (Fin k)}
    (hWB : W ∉ B) (hB : B.Nonempty) {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ B, I.CycleTok z (nxt z)) {D : ℕ}
    (hconn : ∀ a ∈ B, ∀ z ∈ B, ∃ d ≤ D, Within I (ownStates I) B a z d)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hfroz : ∀ t < L, ∀ i s, o t = some (i, s) → i = W ∨ i ∈ B) :
    nMoves o L ≤ m * (m * (2 * D + 2) + 1) := by
  have hm : 0 < m := (conf 0 W).pos
  have hcard : (visW conf W L).card ≤ (m - 1) + 1 := by
    have := Finset.card_le_univ (visW conf W L)
    simp only [Fintype.card_fin] at this
    omega
  have := choice_bound hI hWB hB hS hconn (m - 1) L conf o h hown hval hfroz hcard
  rwa [show m - 1 + 1 = m by omega] at this

end MX
