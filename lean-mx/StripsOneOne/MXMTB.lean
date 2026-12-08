import StripsOneOne.MXSep

/-!
# The multi-token two-block shortcut (HANDOFF.md §35–§36)

Interval of steps `t₁ ≤ t < t₂`.  A set `K` of tokens gives up its moves in the interval, except that
each `z ∈ A ⊆ K` keeps its first interval move (its *arrival*, at step `α z`, into its state at
time `t₂`).  Tokens of `K \ A` are *parked*: they are at the same state at `t₁` and `t₂`.  The other
tokens are split into `S` and the rest `R`.  The new run is
* the prefix up to `t₁`,
* the `S`-moves of the interval (everybody else as at time `t₁`),
* the arrivals, in their original order,
* the `R`-moves of the interval (`S` and `K` as at time `t₂`),
* the suffix from `t₂`.

`mtb_shortcut`: under the position conditions `hC1`–`hC3` this is a cheaper run as soon as one move
of `K` in the interval is not an arrival.  `two_block_shortcut` (`MXSep`) is the case `K = A = {X}`.
-/

namespace MX

variable {k m : ℕ}

/-- A token without moves in `[a, b)` keeps its state. -/
lemma conf_frozen {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {z : Fin k} {a b : ℕ} (hb : b ≤ L)
    (hno : ∀ t, a ≤ t → t < b → ∀ s, o t ≠ some (z, s)) (hab : a ≤ b) :
    conf b z = conf a z := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [run_other h (by omega) (hno b hab (by omega)), ih (by omega) (fun t h1 h2 s => hno t h1 (by omega) s)]

open Classical in
/-- The moves of a stretch split among `S`, `K` and the rest. -/
lemma nMoves_partition3 (o : ℕ → Option (Fin k × Fin m)) (S K : Finset (Fin k))
    (hSK : Disjoint S K) (a n : ℕ) :
    nMoves (fun t => o (a + t)) n =
      nMoves (fstep S a o) n + nMoves (fstep K a o) n +
        nMoves (fstep (Finset.univ \ (S ∪ K)) a o) n := by
  rw [nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold fstep
  cases o (a + t) with
  | none => simp
  | some st =>
    obtain ⟨i, s⟩ := st
    simp only
    by_cases hiS : i ∈ S
    · have hiK : i ∉ K := Finset.disjoint_left.1 hSK hiS
      simp [hiS, hiK]
    · by_cases hiK : i ∈ K
      · simp [hiS, hiK]
      · simp [hiS, hiK]

section Arrivals

variable (A : Finset (Fin k)) (α : Fin k → ℕ) (conf : ℕ → Conf k m) (base : Conf k m)
  (t₁ t₂ : ℕ)

open Classical in
/-- Positions in the arrival block: an arrival token is on its old state before its arrival step and
on its time-`t₂` state afterwards; the others stay at `base`. -/
noncomputable def aconf (t : ℕ) : Conf k m := fun j =>
  if j ∈ A then (if α j < t₁ + t then conf t₂ j else conf t₁ j) else base j

open Classical in
/-- Steps of the arrival block: only the arrival moves are kept. -/
noncomputable def astep (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : Option (Fin k × Fin m) :=
  match o (t₁ + t) with
  | none => none
  | some (i, s) => if i ∈ A ∧ α i = t₁ + t then some (i, s) else none

end Arrivals

/-- **Multi-token two-block shortcut.** -/
theorem mtb_shortcut {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (S K A : Finset (Fin k)) (α : Fin k → ℕ)
    (hSK : Disjoint S K) (hAK : A ⊆ K) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L)
    -- parked tokens
    (hpark : ∀ z ∈ K, z ∉ A → conf t₁ z = conf t₂ z)
    -- arrivals: the first interval move, into the state at time `t₂`
    (harr : ∀ z ∈ A, t₁ ≤ α z ∧ α z < t₂ ∧ o (α z) = some (z, conf t₂ z) ∧
      ∀ t, t₁ ≤ t → t < α z → ∀ s, o t ≠ some (z, s))
    -- `S`-moves avoid the twins of the time-`t₁` states of all other tokens
    (hC1 : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∈ S →
      ∀ j, j ∉ S → j ≠ i → I.twin s ≠ some (conf t₁ j))
    -- the remaining moves avoid the twins of the time-`t₂` states of `S` and `K`
    (hC2 : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∉ S → i ∉ K →
      ∀ j, (j ∈ S ∨ j ∈ K) → I.twin s ≠ some (conf t₂ j))
    -- arrivals avoid the twins of the current positions in the new run
    (hC3 : ∀ z ∈ A, ∀ j, j ≠ z →
      I.twin (conf t₂ z) ≠ some (if j ∈ S then conf t₂ j else
        if j ∈ A ∧ α j < α z then conf t₂ j else conf t₁ j))
    -- something is deleted
    (hdel : ∃ t, t₁ ≤ t ∧ t < t₂ ∧ ∃ z ∈ K, ∃ s, o t = some (z, s) ∧ (z ∉ A ∨ α z ≠ t)) :
    ∃ N, Reach I (conf 0) (conf L) N ∧ N < nMoves o L := by
  classical
  set n := t₂ - t₁ with hn
  set R : Finset (Fin k) := Finset.univ \ (S ∪ K) with hR
  have memR : ∀ j, j ∈ R ↔ j ∉ S ∧ j ∉ K := by intro j; simp [hR]
  have hAS : ∀ j ∈ A, j ∉ S := fun j hj hjS => Finset.disjoint_left.1 hSK hjS (hAK hj)
  -- piece B: the `S`-moves
  have hB := filter_run h S (conf t₁) (a := t₁) (n := n) (by omega) (by
    intro t ht i s hot hiS j hjS hji
    exact hC1 (t₁ + t) (by omega) (by omega) i s hot hiS j hjS hji)
  set cB : Conf k m := fconf S conf (conf t₁) t₁ n with hcB
  have hB0 : fconf S conf (conf t₁) t₁ 0 = conf t₁ := by
    funext j; unfold fconf
    split_ifs <;> simp
  have hcBS : ∀ j ∈ S, cB j = conf t₂ j := by
    intro j hj; rw [hcB]; unfold fconf
    rw [ite_eq_left_iff.2 (fun hn => absurd hj hn), show t₁ + n = t₂ by omega]
  have hcBn : ∀ j, j ∉ S → cB j = conf t₁ j := by
    intro j hj; rw [hcB]; unfold fconf; rw [ite_eq_right_iff.2 (fun hc => absurd hc hj)]
  have reachB : Reach I (conf t₁) cB (nMoves (fstep S t₁ o) n) := ⟨_, _, n, hB, hB0, rfl, rfl⟩
  -- piece C: the arrivals
  have hfirst : ∀ z ∈ A, conf (α z) z = conf t₁ z := by
    intro z hz
    obtain ⟨h1, h2, _, h4⟩ := harr z hz
    exact conf_frozen h (by omega) h4 h1
  have hαinj : ∀ z ∈ A, ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∈ A → α i = t →
      i = z ∨ α z ≠ t := by
    intro z hz t _ _ i s hot hiA hαi
    by_cases hiz : i = z
    · exact Or.inl hiz
    · right; intro hαz
      have := (harr z hz).2.2.1; rw [hαz, hot] at this
      exact hiz (Prod.mk.inj (Option.some.inj this)).1
  set cC : Conf k m := fun j => if j ∈ A then conf t₂ j else cB j with hcC
  have hC0 : aconf A α conf cB t₁ t₂ 0 = cB := by
    funext j; unfold aconf
    split_ifs with hjA hlt
    · have := (harr j hjA).1; omega
    · exact (hcBn j (hAS j hjA)).symm
    · rfl
  have hCn : aconf A α conf cB t₁ t₂ n = cC := by
    funext j; unfold aconf; simp only [hcC]
    split_ifs with hjA hlt
    · rfl
    · have := (harr j hjA).2.1; omega
    · rfl
  have hne_of : ∀ j ∈ A, ∀ t, (∀ s, o (t₁ + t) ≠ some (j, s)) → α j ≠ t₁ + t := by
    intro j hjA t hno he
    exact hno _ (he ▸ (harr j hjA).2.2.1)
  have hCrun : IsRun I (aconf A α conf cB t₁ t₂) (astep A α t₁ o) n := by
    intro t ht
    unfold astep
    have hs := h (t₁ + t) (by omega)
    have e1 : t₁ + (t + 1) = t₁ + t + 1 := by omega
    cases hot : o (t₁ + t) with
    | none =>
      simp only
      funext j; unfold aconf
      by_cases hjA : j ∈ A
      · have hne : α j ≠ t₁ + t := hne_of j hjA t (by intro s hs'; rw [hot] at hs'; exact absurd hs' (by simp))
        simp only [hjA, ↓reduceIte, e1]
        split_ifs <;> first | rfl | omega
      · simp only [hjA, ↓reduceIte]
    | some st =>
      obtain ⟨i, s⟩ := st
      simp only
      rw [hot] at hs
      by_cases harrv : i ∈ A ∧ α i = t₁ + t
      · rw [ite_eq_left_iff.2 (fun hn => absurd harrv hn)]
        obtain ⟨hiA, hαi⟩ := harrv
        have hsi : s = conf t₂ i := by
          have := (harr i hiA).2.2.1; rw [hαi, hot] at this
          exact (Prod.mk.inj (Option.some.inj this)).2
        refine ⟨⟨?_, hs.1.2.1, ?_⟩, ?_⟩
        · unfold aconf
          simp only [hiA, ↓reduceIte, show ¬ (α i < t₁ + t) by omega]
          rw [← hfirst i hiA, hαi]; exact hs.1.1
        · intro j hji htw
          rw [hsi] at htw
          apply hC3 i hiA j hji
          rw [htw]; congr 1
          unfold aconf
          by_cases hjA : j ∈ A
          · have hjS := hAS j hjA
            simp only [hjA, hjS, ↓reduceIte, true_and, hαi]
          · by_cases hjS : j ∈ S
            · simp only [hjA, hjS, ↓reduceIte]; exact hcBS j hjS
            · simp only [hjA, hjS, ↓reduceIte, false_and]; exact hcBn j hjS
        · funext j; unfold aconf
          by_cases hji : j = i
          · rw [hji, Function.update_self]
            simp only [hiA, ↓reduceIte, show α i < t₁ + (t + 1) by omega, hsi]
          · rw [Function.update_of_ne hji]
            by_cases hjA : j ∈ A
            · have hne : α j ≠ t₁ + t := by
                intro he
                have := (harr j hjA).2.2.1; rw [he, hot] at this
                exact hji (Prod.mk.inj (Option.some.inj this)).1.symm
              simp only [hjA, ↓reduceIte, e1]
              split_ifs <;> first | rfl | omega
            · simp only [hjA, ↓reduceIte]
      · rw [ite_eq_right_iff.2 (fun hc => absurd hc harrv)]
        funext j; unfold aconf
        by_cases hjA : j ∈ A
        · have hne : α j ≠ t₁ + t := by
            intro he
            have := (harr j hjA).2.2.1; rw [he, hot] at this
            have hij := (Prod.mk.inj (Option.some.inj this)).1
            exact harrv ⟨hij ▸ hjA, hij ▸ he⟩
          simp only [hjA, ↓reduceIte, e1]
          split_ifs <;> first | rfl | omega
        · simp only [hjA, ↓reduceIte]
  have reachC : Reach I cB cC (nMoves (astep A α t₁ o) n) := ⟨_, _, n, hCrun, hC0, hCn, rfl⟩
  -- piece D: the remaining moves
  have hD := filter_run h R cC (a := t₁) (n := n) (by omega) (by
    intro t ht i s hot hiR j hjR hji htw
    rw [memR] at hiR hjR
    have hj : j ∈ S ∨ j ∈ K := by
      by_cases hjS : j ∈ S
      · exact Or.inl hjS
      · exact Or.inr (by by_contra hjK; exact hjR ⟨hjS, hjK⟩)
    have hcj : cC j = conf t₂ j := by
      simp only [hcC]
      by_cases hjA : j ∈ A
      · simp only [hjA, ↓reduceIte]
      · simp only [hjA, ↓reduceIte]
        rcases hj with hjS | hjK
        · exact hcBS j hjS
        · rw [hcBn j (fun hjS => Finset.disjoint_left.1 hSK hjS hjK)]; exact hpark j hjK hjA
    rw [hcj] at htw
    exact hC2 (t₁ + t) (by omega) (by omega) i s hot hiR.1 hiR.2 j hj htw)
  have hD0 : fconf R conf cC t₁ 0 = cC := by
    funext j; unfold fconf
    by_cases hjR : j ∈ R
    · have hj := (memR j).1 hjR
      have hjA : j ∉ A := fun hjA => hj.2 (hAK hjA)
      simp only [hjR, ↓reduceIte, Nat.add_zero, hcC, hjA]
      rw [hcBn j hj.1]
    · simp only [hjR, ↓reduceIte]
  have hDn : fconf R conf cC t₁ n = conf t₂ := by
    funext j; unfold fconf
    by_cases hjR : j ∈ R
    · simp only [hjR, ↓reduceIte, show t₁ + n = t₂ by omega]
    · simp only [hjR, ↓reduceIte, hcC]
      by_cases hjA : j ∈ A
      · simp only [hjA, ↓reduceIte]
      · simp only [hjA, ↓reduceIte]
        by_cases hjS : j ∈ S
        · exact hcBS j hjS
        · have hjK : j ∈ K := by by_contra hjK; exact hjR ((memR j).2 ⟨hjS, hjK⟩)
          rw [hcBn j hjS]; exact hpark j hjK hjA
  have reachD : Reach I cC (conf t₂) (nMoves (fstep R t₁ o) n) := ⟨_, _, n, hD, hD0, hDn, rfl⟩
  have reachA := reach_prefix h (a := t₁) (by omega)
  have reachE := reach_suffix h (a := t₂) h2L
  have hall := reach_trans (reach_trans (reach_trans (reach_trans reachA reachB) reachC) reachD)
    reachE
  refine ⟨_, hall, ?_⟩
  -- counting
  have c1 : nMoves o L = nMoves o t₁ + nMoves (fun t => o (t₁ + t)) (L - t₁) := by
    have := nMoves_split o t₁ (L - t₁); rwa [show t₁ + (L - t₁) = L by omega] at this
  have c2 : nMoves (fun t => o (t₁ + t)) (L - t₁) =
      nMoves (fun t => o (t₁ + t)) n + nMoves (fun t => o (t₂ + t)) (L - t₂) := by
    have := nMoves_split (fun t => o (t₁ + t)) n (L - t₂)
    rw [show n + (L - t₂) = L - t₁ by omega] at this
    simp only [show ∀ t, t₁ + (n + t) = t₂ + t from fun t => by omega] at this
    exact this
  have hpart := nMoves_partition3 o S K hSK t₁ n
  rw [← hR] at hpart
  -- the arrival block keeps strictly fewer moves than `K` makes
  have hlt : nMoves (astep A α t₁ o) n < nMoves (fstep K t₁ o) n := by
    unfold nMoves
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨t, ht1, ht2, z, hz, s, hot, hz'⟩ := hdel
      refine ⟨t - t₁, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        unfold fstep; rw [show t₁ + (t - t₁) = t by omega, hot]; simp [hz]
      · rw [Finset.mem_filter, Finset.mem_range]
        intro ⟨_, hne⟩
        apply hne
        unfold astep; rw [show t₁ + (t - t₁) = t by omega, hot]
        simp only
        rw [ite_eq_right_iff.2]
        rintro ⟨hzA, hαz⟩
        rcases hz' with h1 | h1
        · exact absurd hzA h1
        · exact absurd hαz h1
    · intro t
      simp only [Finset.mem_filter, Finset.mem_range]
      intro ⟨ht, hne⟩
      refine ⟨ht, ?_⟩
      unfold astep at hne; unfold fstep
      cases hot : o (t₁ + t) with
      | none => rw [hot] at hne; exact absurd rfl hne
      | some st =>
        obtain ⟨i, s⟩ := st
        rw [hot] at hne; simp only at hne ⊢
        by_cases hc : i ∈ A ∧ α i = t₁ + t
        · simp [hAK hc.1]
        · rw [ite_eq_right_iff.2 (fun h' => absurd h' hc)] at hne; exact absurd rfl hne
  omega

/-- In a cheapest run every multi-token two-block shortcut is blocked. -/
theorem mtb_blocked {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (S K A : Finset (Fin k)) (α : Fin k → ℕ)
    (hSK : Disjoint S K) (hAK : A ⊆ K) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L)
    (hpark : ∀ z ∈ K, z ∉ A → conf t₁ z = conf t₂ z)
    (harr : ∀ z ∈ A, t₁ ≤ α z ∧ α z < t₂ ∧ o (α z) = some (z, conf t₂ z) ∧
      ∀ t, t₁ ≤ t → t < α z → ∀ s, o t ≠ some (z, s))
    (hC1 : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∈ S →
      ∀ j, j ∉ S → j ≠ i → I.twin s ≠ some (conf t₁ j))
    (hC2 : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∉ S → i ∉ K →
      ∀ j, (j ∈ S ∨ j ∈ K) → I.twin s ≠ some (conf t₂ j))
    (hC3 : ∀ z ∈ A, ∀ j, j ≠ z →
      I.twin (conf t₂ z) ≠ some (if j ∈ S then conf t₂ j else
        if j ∈ A ∧ α j < α z then conf t₂ j else conf t₁ j))
    (hdel : ∃ t, t₁ ≤ t ∧ t < t₂ ∧ ∃ z ∈ K, ∃ s, o t = some (z, s) ∧ (z ∉ A ∨ α z ≠ t)) :
    False := by
  obtain ⟨N, hN, hlt⟩ := mtb_shortcut h.1 S K A α hSK hAK h12 h2L hpark harr hC1 hC2 hC3 hdel
  have := h.2 N hN
  omega

end MX

namespace MX

variable {k m : ℕ}

/-- Two tokens are adjacent when one owns a state whose twin the other owns. -/
def Adjacent (I : Inst k m) (i j : Fin k) : Prop :=
  ∃ s s', I.owner s = i ∧ I.owner s' = j ∧ I.twin s = some s'

/-- **Active-path lemma.**  In a cheapest run let `X` enter `hs` at step `a₁` (from `g`) and again
at step `r`.  Then no token set `S` separates the owner of `twin hs` from the owner of `twin g`
while being closed under adjacency to tokens that move during the steps `a₁ + 1, …, r`.  In other
words, the two partners are joined in the token graph through tokens that are active during the
lap (and avoid `X`). -/
theorem active_path {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (S : Finset (Fin k)) (X : Fin k) (hX : X ∉ S)
    {a₁ r : ℕ} (har : a₁ < r) (hrL : r < L) {hs : Fin m}
    (ha₁ : o a₁ = some (X, hs)) (hr : o r = some (X, hs))
    (hseed : ∀ s', I.twin hs = some s' → I.owner s' ∈ S)
    (hsepg : ∀ s', I.twin (conf a₁ X) = some s' → I.owner s' ∉ S)
    (hclosed : ∀ i ∈ S, ∀ j, j ≠ X → Adjacent I i j →
      (∃ t, a₁ < t ∧ t ≤ r ∧ ∃ s, o t = some (j, s)) → j ∈ S) : False := by
  have howt := owner_conf h.1 hown
  refine two_block_blocked h S X hX har hrL ha₁ hr ?_ ?_
  · intro t h1 h2 i s hot hiS j hjS hji htw
    have hst := h.1 t (by omega); rw [hot] at hst
    have hos : I.owner s = i := hst.1.2.1
    by_cases hjX : j = X
    · subst hjX
      exact hsepg s (hsym _ _ htw) (hos ▸ hiS)
    · by_cases hjm : ∃ t', a₁ < t' ∧ t' ≤ r ∧ ∃ s', o t' = some (j, s')
      · exact hjS (hclosed i hiS j hjX ⟨s, conf a₁ j, hos, howt a₁ (by omega) j, htw⟩ hjm)
      · -- `j` does not move between `a₁` and `t`, so the original move was blocked
        push Not at hjm
        have hfz : conf t j = conf a₁ j := by
          apply conf_frozen h.1 (by omega) _ (by omega)
          intro t' h1' h2' s' hot'
          by_cases ht'a : t' = a₁
          · subst ht'a; rw [ha₁] at hot'; exact hjX (Prod.mk.inj (Option.some.inj hot')).1.symm
          · exact hjm t' (by omega) (by omega) s' hot'
        exact hst.1.2.2 j hji (hfz ▸ htw)
  · intro t h1 h2 i s hot hiS hiX
    have hst := h.1 t (by omega); rw [hot] at hst
    have hos : I.owner s = i := hst.1.2.1
    refine ⟨fun j hjS htw => ?_, fun htw => ?_⟩
    · exact hiS (hclosed j hjS i hiX
        ⟨conf (r + 1) j, s, howt (r + 1) (by omega) j, hos, hsym _ _ htw⟩ ⟨t, h1, h2, s, hot⟩)
    · exact hiS (hos ▸ hseed s (hsym _ _ htw))

end MX
