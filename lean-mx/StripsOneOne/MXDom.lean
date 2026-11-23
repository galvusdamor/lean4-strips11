import StripsOneOne.MXFreeze
import StripsOneOne.MXCount

/-!
# Dominating states and the top map (HANDOFF.md §38)

Give every token `X` a *dominating state* `d X`: a state on every cycle of `X`'s digraph
(`OnAllCycles`: a rank increases along every arc of `X` that avoids `d X`).  Stars (the hub),
cycles (any state), figure-eights (a state of the shared path) and acyclic tokens have one.

* `nEnt_le_dom`: between two entries of `X` into any state there is an entry into `d X`, so every
  state is entered at most once more than `d X`.
* `nEnt_dom_untwinned`: an untwinned dominating state is entered at most once (Return lemma).
* Hence, with `f X` = the owner of the twin of `d X` (the *top map*), in a cheapest run
  `nEnt X (d X) ≤ nEnt (f X) (d (f X)) + 2`: **counts can only grow towards the top**, by at most
  two per step.
* **`dom_bound`**: if a rank `r` decreases along the top map outside a set `Top`, and the tokens
  of `Top` enter their dominating states at most `N` times, a cheapest run has at most
  `m · (N + 2R + 3)` moves (`R` bounds `r`).  With `Top = ∅` (the top map is acyclic and ends in
  untwinned dominating states): at most `m · (2R + 3)` moves.

So long runs need cycles of the top map, and all counts are controlled by the counts on those
cycles.  For the doubling chains and ladders of HANDOFF §32–§36 the top map leads level by level
to the top, and its only cycle is the mutual top `X₀.p ~ Y₀.p`.
-/

namespace MX

variable {k m : ℕ}

/-- `d` lies on every cycle of token `X`'s digraph: the rank `ρ` increases along every arc of `X`
that avoids `d`. -/
def OnAllCycles (I : Inst k m) (X : Fin k) (d : Fin m) (ρ : Fin m → ℕ) : Prop :=
  ∀ s s', I.owner s = X → I.edge s s' → s ≠ d → s' ≠ d → ρ s < ρ s'

/-- While `X` avoids `d`, its rank does not decrease. -/
lemma rank_mono {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j) {X : Fin k} {d : Fin m}
    {ρ : Fin m → ℕ} (hcyc : OnAllCycles I X d ρ) {a b : ℕ} (hb : b ≤ L) (hd : conf a X ≠ d)
    (hno : ∀ t, a ≤ t → t < b → o t ≠ some (X, d)) :
    ∀ u, a ≤ u → u ≤ b → ρ (conf a X) ≤ ρ (conf u X) ∧ conf u X ≠ d := by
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
        have hsd : s ≠ d := fun e => hno u hau (by omega) (by rw [hot, e])
        rw [hst.2, Function.update_self]
        exact ⟨le_trans ih1 (le_of_lt (hcyc _ _ (howt u (by omega) j) hst.1.1 ih2 hsd)), hsd⟩
      · rw [hst.2, Function.update_of_ne (Ne.symm hjX)]; exact ⟨ih1, ih2⟩

/-- **Every state is entered at most once more than the dominating state.** -/
theorem nEnt_le_dom {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j) {X : Fin k} {d : Fin m}
    {ρ : Fin m → ℕ} (hcyc : OnAllCycles I X d ρ) {s : Fin m} (hsd : s ≠ d) {a b : ℕ}
    (hb : b ≤ L) : nEnt o X s a b ≤ nEnt o X d a b + 1 := by
  classical
  have howt := owner_conf h hown
  apply card_le_of_between
  intro t ht t' ht' htt
  obtain ⟨ht1, hot⟩ := Finset.mem_filter.1 ht
  obtain ⟨ht1', hot'⟩ := Finset.mem_filter.1 ht'
  rw [Finset.mem_Ico] at ht1 ht1'
  by_contra hno
  push Not at hno
  have hno' : ∀ u, t + 1 ≤ u → u < t' → o u ≠ some (X, d) := by
    intro u h1 h2 hu
    have := hno u (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hu⟩) (by omega)
    omega
  have hs1 : conf (t + 1) X = s := by
    have := h t (by omega); rw [hot] at this; rw [this.2, Function.update_self]
  obtain ⟨hr1, hr2⟩ := rank_mono h hown hcyc (a := t + 1) (b := t') (by omega) (by rw [hs1]; exact hsd)
    hno' t' (by omega) le_rfl
  have hst := h t' (by omega)
  rw [hot'] at hst
  have hlt := hcyc _ _ (howt t' (by omega) X) hst.1.1 hr2 hsd
  rw [hs1] at hr1
  omega

/-- **An untwinned state is entered at most once** in a cheapest run. -/
theorem nEnt_untwinned {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {X : Fin k} {d : Fin m}
    (hd : I.twin d = none) {a b : ℕ} (hb : b ≤ L) : nEnt o X d a b ≤ 1 := by
  classical
  have := card_le_of_between (entSet o X d a b) ∅ (by
    intro t ht t' ht' htt
    obtain ⟨ht1, hot⟩ := Finset.mem_filter.1 ht
    obtain ⟨ht1', hot'⟩ := Finset.mem_filter.1 ht'
    rw [Finset.mem_Ico] at ht1 ht1'
    have hc : ∀ u, u < L → o u = some (X, d) → conf (u + 1) X = d := by
      intro u hu hou; have := h.1 u hu; rw [hou] at this; rw [this.2, Function.update_self]
    obtain ⟨u, _, _, i, s, _, htw⟩ := return_lemma h (z := X) (T := t + 1) (R := t' + 1)
      (by omega) (by rw [hc t' (by omega) hot', hc t (by omega) hot]) (t₀ := t') (by omega)
      (by omega) hot'
    rw [hc t (by omega) hot] at htw
    rw [hI _ _ htw] at hd
    exact absurd hd (by simp))
  simpa [nEnt] using this

/-- **The top-map step**: `X` enters `d X` at most twice more than `f X` enters `d (f X)`. -/
theorem nEnt_dom_step {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (d : Fin k → Fin m) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCycles I X (d X) (ρ X)) {X : Fin k} {s : Fin m}
    (htw : I.twin (d X) = some s) (hne : I.owner s ≠ X) :
    nEnt o X (d X) 0 L ≤ nEnt o (I.owner s) (d (I.owner s)) 0 L + 2 := by
  have h1 := nEnt_twin_le hI h htw rfl hne 0 L le_rfl
  by_cases hsd : s = d (I.owner s)
  · rw [← hsd]; omega
  · have h2 := nEnt_le_dom h.1 hown (hcyc (I.owner s)) hsd (a := 0) le_rfl
    omega

/-- Moves are entries: the number of moves is the sum of the entries over the target states. -/
theorem nMoves_eq_sum_nEnt {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) :
    nMoves o L = ∑ s, nEnt o (I.owner s) s 0 L := by
  classical
  have h1 : nMoves o L = ((Finset.range L).filter (fun t => o t ≠ none)).card := by
    unfold nMoves; congr 1
  have h2 : (Finset.range L).filter (fun t => o t ≠ none) =
      Finset.univ.biUnion (fun s => entSet o (I.owner s) s 0 L) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and,
      entSet, Finset.mem_Ico, Nat.zero_le]
    constructor
    · rintro ⟨htL, hne⟩
      obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 hne
      have := h t htL; rw [hp] at this
      exact ⟨s, htL, by rw [hp, this.1.2.1]⟩
    · rintro ⟨s, htL, hp⟩
      exact ⟨htL, by rw [hp]; simp⟩
  rw [h1, h2, Finset.card_biUnion]
  · rfl
  · intro s _ s' _ hss'
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    have e1 := (Finset.mem_filter.1 ht).2
    have e2 := (Finset.mem_filter.1 ht').2
    rw [e1] at e2
    exact hss' (Prod.mk.inj (Option.some.inj e2)).2

/-- **Counts are controlled by the top.**  Let a rank `r` decrease along the top map outside a set
`Top` (or the dominating state be untwinned), and let the tokens of `Top` enter their dominating
states at most `N` times.  Then every token enters its dominating state at most `N + 2 r X + 1`
times. -/
theorem nEnt_dom_le {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (hnoself : ∀ s s', I.twin s = some s' →
      I.owner s' ≠ I.owner s)
    (d : Fin k → Fin m) (hdown : ∀ X, I.owner (d X) = X) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCycles I X (d X) (ρ X)) (Top : Finset (Fin k)) (N : ℕ)
    (hTop : ∀ X ∈ Top, nEnt o X (d X) 0 L ≤ N) (r : Fin k → ℕ)
    (hr : ∀ X ∉ Top, ∀ s, I.twin (d X) = some s → r (I.owner s) < r X) :
    ∀ n X, r X = n → nEnt o X (d X) 0 L ≤ N + 2 * n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hrX
  by_cases hX : X ∈ Top
  · have := hTop X hX; omega
  · cases htw : I.twin (d X) with
    | none => have := nEnt_untwinned hI h (X := X) htw (a := 0) le_rfl; omega
    | some s =>
      have hne : I.owner s ≠ X := by
        have := hnoself _ _ htw; rw [hdown X] at this; exact this
      have hstep := nEnt_dom_step hI h hown d ρ hcyc htw hne
      have hlt := hr X hX s htw
      have := ih (r (I.owner s)) (by omega) (I.owner s) rfl
      omega

/-- **Dominating-state bound.**  Under the hypotheses of `nEnt_dom_le`, with `r X ≤ R` for all
tokens, a cheapest run has at most `m · (N + 2R + 3)` moves.  With `Top = ∅` (`N = 0`): if the top
map is acyclic and ends in untwinned dominating states, at most `m · (2R + 3)` moves. -/
theorem dom_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (hnoself : ∀ s s', I.twin s = some s' →
      I.owner s' ≠ I.owner s)
    (d : Fin k → Fin m) (hdown : ∀ X, I.owner (d X) = X) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCycles I X (d X) (ρ X)) (Top : Finset (Fin k)) (N : ℕ)
    (hTop : ∀ X ∈ Top, nEnt o X (d X) 0 L ≤ N) (r : Fin k → ℕ)
    (hr : ∀ X ∉ Top, ∀ s, I.twin (d X) = some s → r (I.owner s) < r X) (R : ℕ)
    (hR : ∀ X, r X ≤ R) :
    nMoves o L ≤ m * (N + 2 * R + 3) := by
  rw [nMoves_eq_sum_nEnt h.1]
  have hle : ∀ s, nEnt o (I.owner s) s 0 L ≤ N + 2 * R + 3 := by
    intro s
    have hd := nEnt_dom_le hI h hown hnoself d hdown ρ hcyc Top N hTop r hr _ (I.owner s) rfl
    have hRs := hR (I.owner s)
    by_cases hsd : s = d (I.owner s)
    · rw [← hsd] at hd; omega
    · have := nEnt_le_dom h.1 hown (hcyc (I.owner s)) hsd (a := 0) le_rfl
      omega
  calc ∑ s, nEnt o (I.owner s) s 0 L ≤ ∑ _s : Fin m, (N + 2 * R + 3) :=
        Finset.sum_le_sum (fun s _ => hle s)
    _ = m * (N + 2 * R + 3) := by simp

end MX
