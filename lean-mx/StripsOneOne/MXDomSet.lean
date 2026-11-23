import StripsOneOne.MXTopCycle
import Mathlib.Tactic.Linarith

/-!
# Dominating sets and the top relation (PLAN.md WP2)

Not every token has a single state on all its cycles.  Give every token `X` a *dominating set*
`D X` instead: a feedback vertex set of its digraph (`OnAllCyclesSet`: a rank increases along every
arc of `X` that avoids `D X`).

* **`nEnt_le_domset`**: between two entries of `X` into a state outside `D X` there is an entry into
  `D X`, so every state is entered at most once more than `D X` in total.
* The *top relation* sends `X` to the owners of the twins of the states of `D X`.  With
  `cnt X = ∑_{d ∈ D X} (entries into d)`, **`cnt_le_sum`**: `cnt X ≤ ∑_{d ∈ D X} (cnt (f_d X) + 2)`,
  where `f_d X` is the owner of `twin d` (an untwinned `d` contributes `1`).
* **`cnt_le_pow`**: if a rank decreases along the top relation outside a set `Top` whose tokens
  have `cnt ≤ N`, and every dominating set has at most `Δ` states, then
  `cnt X ≤ (N + 2) · (Δ + 1)^(r X + 1)`.  So the counts are bounded by *sums over paths* of the top
  relation.  This is polynomial when `Δ = 1` (single dominating states, `MXDom.lean`) or when the
  rank is `O(log n)`, but in general it allows doubling at every token whose dominating set has two
  states.  WP2's outcome: **the counts reduce to the SCCs of the top relation (`Top`) plus path
  sums, and fan-in `Δ ≥ 2` along long paths is a second source of growth besides the top cycles.**
-/

namespace MX

variable {k m : ℕ}

/-- `D` meets every cycle of token `X`'s digraph: the rank `ρ` increases along every arc of `X`
between states outside `D`. -/
def OnAllCyclesSet (I : Inst k m) (X : Fin k) (D : Finset (Fin m)) (ρ : Fin m → ℕ) : Prop :=
  ∀ s s', I.owner s = X → I.edge s s' → s ∉ D → s' ∉ D → ρ s < ρ s'

/-- While `X` avoids `D`, its rank does not decrease. -/
lemma rank_mono_set {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j) {X : Fin k}
    {D : Finset (Fin m)} {ρ : Fin m → ℕ} (hcyc : OnAllCyclesSet I X D ρ) {a b : ℕ} (hb : b ≤ L)
    (hd : conf a X ∉ D) (hno : ∀ t, a ≤ t → t < b → ∀ d ∈ D, o t ≠ some (X, d)) :
    ∀ u, a ≤ u → u ≤ b → ρ (conf a X) ≤ ρ (conf u X) ∧ conf u X ∉ D := by
  have howt := owner_conf h hown
  intro u hau
  induction u, hau using Nat.le_induction with
  | base => intro _; exact ⟨le_rfl, hd⟩
  | succ u hau ih =>
    intro hub
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hst := h u (by omega)
    cases hot : o u with
    | none => rw [hot] at hst; rw [show conf (u + 1) = conf u from hst]; exact ⟨ih1, ih2⟩
    | some p =>
      obtain ⟨j, s⟩ := p
      rw [hot] at hst
      by_cases hjX : j = X
      · subst hjX
        have hsd : s ∉ D := fun e => hno u hau (by omega) s e (by rw [hot])
        rw [hst.2, Function.update_self]
        exact ⟨le_trans ih1 (le_of_lt (hcyc _ _ (howt u (by omega) j) hst.1.1 ih2 hsd)), hsd⟩
      · rw [hst.2, Function.update_of_ne (Ne.symm hjX)]; exact ⟨ih1, ih2⟩

/-- **Every state is entered at most once more than the dominating set.** -/
theorem nEnt_le_domset {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j) {X : Fin k}
    {D : Finset (Fin m)} {ρ : Fin m → ℕ} (hcyc : OnAllCyclesSet I X D ρ) {s : Fin m} (hsD : s ∉ D)
    {a b : ℕ} (hb : b ≤ L) : nEnt o X s a b ≤ ∑ d ∈ D, nEnt o X d a b + 1 := by
  classical
  have howt := owner_conf h hown
  have hcard : (D.biUnion (fun d => entSet o X d a b)).card ≤ ∑ d ∈ D, nEnt o X d a b :=
    Finset.card_biUnion_le
  refine le_trans (card_le_of_between _ (D.biUnion (fun d => entSet o X d a b)) ?_) (by omega)
  intro t ht t' ht' htt
  obtain ⟨ht1, hot⟩ := Finset.mem_filter.1 ht
  obtain ⟨ht1', hot'⟩ := Finset.mem_filter.1 ht'
  rw [Finset.mem_Ico] at ht1 ht1'
  by_contra hno
  push Not at hno
  have hno' : ∀ u, t + 1 ≤ u → u < t' → ∀ d ∈ D, o u ≠ some (X, d) := by
    intro u h1 h2 d hd hu
    have := hno u (Finset.mem_biUnion.2 ⟨d, hd, Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hu⟩⟩) (by omega)
    omega
  have hs1 : conf (t + 1) X = s := by
    have := h t (by omega); rw [hot] at this; rw [this.2, Function.update_self]
  obtain ⟨hr1, hr2⟩ := rank_mono_set h hown hcyc (a := t + 1) (b := t') (by omega)
    (by rw [hs1]; exact hsD) hno' t' (by omega) le_rfl
  have hst := h t' (by omega)
  rw [hot'] at hst
  have hlt := hcyc _ _ (howt t' (by omega) X) hst.1.1 hr2 hsD
  rw [hs1] at hr1
  omega

/-- The total number of entries of `X` into its dominating set. -/
noncomputable def cnt (o : ℕ → Option (Fin k × Fin m)) (D : Fin k → Finset (Fin m)) (L : ℕ)
    (X : Fin k) : ℕ :=
  ∑ d ∈ D X, nEnt o X d 0 L

/-- Entries into any state of `Y` are bounded by `cnt Y + 1`. -/
lemma nEnt_le_cnt {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j)
    (D : Fin k → Finset (Fin m)) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCyclesSet I X (D X) (ρ X)) (Y : Fin k) (s : Fin m) :
    nEnt o Y s 0 L ≤ cnt o D L Y + 1 := by
  classical
  by_cases hs : s ∈ D Y
  · have := Finset.single_le_sum (f := fun d => nEnt o Y d 0 L) (fun _ _ => Nat.zero_le _) hs
    unfold cnt; omega
  · exact nEnt_le_domset h hown (hcyc Y) hs le_rfl

/-- **The top relation.**  `cnt X ≤ ∑_{d ∈ D X} (cnt (owner (twin d)) + 2)`, with `1` for an
untwinned `d` (or a twin owned by `X` itself, which never blocks). -/
theorem cnt_le_sum {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (hnoself : ∀ s s', I.twin s = some s' →
      I.owner s' ≠ I.owner s)
    (D : Fin k → Finset (Fin m)) (hdown : ∀ X, ∀ d ∈ D X, I.owner d = X)
    (ρ : Fin k → Fin m → ℕ) (hcyc : ∀ X, OnAllCyclesSet I X (D X) (ρ X)) (X : Fin k) :
    cnt o D L X ≤ ∑ d ∈ D X, (match I.twin d with
      | none => 1
      | some s => cnt o D L (I.owner s) + 2) := by
  unfold cnt
  apply Finset.sum_le_sum
  intro d hd
  cases htw : I.twin d with
  | none => exact nEnt_untwinned hI h htw le_rfl
  | some s =>
    have hne : X ≠ I.owner s := by
      have := hnoself _ _ htw; rw [hdown X d hd] at this; exact Ne.symm this
    have h1 := nEnt_twin_le hI (z := I.owner s) (u := X) h (s := s) (s' := d) htw rfl
      (Ne.symm hne) 0 L le_rfl
    have h2 := nEnt_le_cnt h.1 hown D ρ hcyc (I.owner s) s
    unfold cnt at h2
    simp only
    omega

/-- **Counts are bounded by path sums of the top relation.**  If a rank decreases along the top
relation outside `Top`, the tokens of `Top` have `cnt ≤ N`, and every dominating set has at most
`Δ` states, then `cnt X ≤ (N + 2) · (Δ + 1)^(r X + 1)`. -/
theorem cnt_le_pow {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (hnoself : ∀ s s', I.twin s = some s' →
      I.owner s' ≠ I.owner s)
    (D : Fin k → Finset (Fin m)) (hdown : ∀ X, ∀ d ∈ D X, I.owner d = X)
    (ρ : Fin k → Fin m → ℕ) (hcyc : ∀ X, OnAllCyclesSet I X (D X) (ρ X)) (Δ : ℕ)
    (hΔ : ∀ X, (D X).card ≤ Δ) (Top : Finset (Fin k)) (N : ℕ)
    (hTop : ∀ X ∈ Top, cnt o D L X ≤ N) (r : Fin k → ℕ)
    (hr : ∀ X ∉ Top, ∀ d ∈ D X, ∀ s, I.twin d = some s → r (I.owner s) < r X) :
    ∀ X, cnt o D L X ≤ (N + 2) * (Δ + 1) ^ (r X + 1) := by
  intro X
  induction hX : r X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  have hq : 1 ≤ (Δ + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  by_cases hT : X ∈ Top
  · have := hTop X hT
    rw [pow_succ]
    have h1 : 1 * 1 ≤ (Δ + 1) ^ n * (Δ + 1) := Nat.mul_le_mul hq (by omega)
    calc cnt o D L X ≤ (N + 2) * 1 := by omega
      _ ≤ (N + 2) * ((Δ + 1) ^ n * (Δ + 1)) := Nat.mul_le_mul_left _ (by simpa using h1)
  · have hs := cnt_le_sum hI h hown hnoself D hdown ρ hcyc X
    have hcard := hΔ X
    -- each summand is at most `T`
    set T : ℕ := if n = 0 then 1 else (N + 2) * (Δ + 1) ^ n + 2 with hTdef
    have hterm : ∀ d ∈ D X, (match I.twin d with
        | none => 1
        | some s => cnt o D L (I.owner s) + 2) ≤ T := by
      intro d hd
      cases htw : I.twin d with
      | none =>
        simp only [hTdef]; split_ifs <;> omega
      | some s =>
        simp only
        have hlt := hr X hT d hd s htw
        have hc := ih (r (I.owner s)) (by omega) (I.owner s) rfl
        have hmono : (Δ + 1) ^ (r (I.owner s) + 1) ≤ (Δ + 1) ^ n :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hn : n ≠ 0 := by omega
        simp only [hTdef, hn, ↓reduceIte]
        have := Nat.mul_le_mul_left (N + 2) hmono
        omega
    have hsum := le_trans hs (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, smul_eq_mul] at hsum
    have h1 : cnt o D L X ≤ Δ * T := le_trans hsum (Nat.mul_le_mul_right _ hcard)
    refine le_trans h1 ?_
    rw [pow_succ]
    by_cases hn : n = 0
    · simp only [hTdef, hn, ↓reduceIte, pow_zero, mul_one, one_mul]
      nlinarith
    · simp only [hTdef, hn, ↓reduceIte]
      have hge : Δ + 1 ≤ (Δ + 1) ^ n := by
        calc Δ + 1 = (Δ + 1) ^ 1 := (pow_one _).symm
          _ ≤ (Δ + 1) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith

end MX
