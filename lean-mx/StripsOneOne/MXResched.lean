import StripsOneOne.MXSep

/-!
# Rescheduling: deletion of closed sub-walks plus re-timing (HANDOFF.md §42)

Every shortcut used so far keeps or deletes moves and changes their order in a special way:
`window_delete` (delete, same order), `run_between` (re-linearise a downset first),
`sep_shortcut` (move one region's moves forward).  This file proves one lemma that contains all
of them and the rescheduled lap deletions of §34.

Data: a run `(conf, o)` of length `L`, a set `S` of **kept** steps, and a **new time** `r t` for
every kept step.  The rescheduled run performs step `t ∈ S` at time `r t` (`rstep`); its
configuration at time `τ` is the position after the kept steps scheduled before `τ` (`rconf`).
Conditions:
* `hpos` (closed deletions): when a kept move of `i` happens, `i` stands where its earlier kept
  moves left it (the deleted moves in between form a closed walk);
* `hdep`: `r` respects the dependency order `Dep` among kept steps (in particular each token's
  order);
* `hfree` (merged stays): if a kept move enters the twin of the position of `j` in the run with
  deletions (where `j` is parked across its deleted loop), then `r` places a kept move of `j` on
  the other side of it, so that `j` is not there at the new time.

**`resched_run`**: under these conditions the rescheduled sequence is a run.
**`resched_cost`**: in a cheapest run, the kept moves are at least as many as the moves of the
run, provided every token ends where its kept moves leave it.  So a cheapest run admits no
rescheduling that deletes a move (`resched_no_delete`).
**`exists_order`** numbers the kept steps along any acyclic relation, so the conditions on `r`
become conditions on a graph: **`resched_acyclic`** (a relation containing `Dep`, resolving
every merged-stay conflict, and acyclic on the kept steps).
**`resched_postpone`** (the postponement lemma of §34 in general form): resolve the merged-stay
conflicts by extra order edges; it suffices that no kept `Dep`-path leads from a target of an extra
edge back to a source of one (`acyclic_of_no_back`).
-/

namespace MX

variable {k m : ℕ}

lemma posAfter_congr {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {A B : Finset ℕ}
    {z : Fin k} (h : movesIn o A z = movesIn o B z) :
    posAfter conf o A z = posAfter conf o B z := by
  unfold posAfter; simp only [h]

lemma movesIn_insert_other {o : ℕ → Option (Fin k × Fin m)} {T : Finset ℕ} {t : ℕ} {z z' : Fin k}
    {s : Fin m} (hot : o t = some (z, s)) (hne : z' ≠ z) :
    movesIn o (insert t T) z' = movesIn o T z' := by
  classical
  unfold movesIn
  have hn : ¬ ∃ s', o t = some (z', s') := by
    rintro ⟨s', hs'⟩; rw [hot] at hs'
    exact hne (Prod.ext_iff.1 (Option.some_inj.1 hs')).1.symm
  rw [Finset.filter_insert, ite_eq_right_iff.2 (fun h => absurd h hn)]

/-- After adding a last move of `z`, `z` sits on its target. -/
lemma posAfter_insert_last {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {T : Finset ℕ} {t : ℕ} (ht : t < L) {z : Fin k} {s : Fin m}
    (hot : o t = some (z, s)) (hlt : ∀ u ∈ movesIn o T z, u < t) :
    posAfter conf o (insert t T) z = s := by
  classical
  have hne : (movesIn o (insert t T) z).Nonempty := ⟨t, by simp [movesIn, hot]⟩
  have hmax : (movesIn o (insert t T) z).max' hne = t := by
    apply le_antisymm
    · apply Finset.max'_le
      intro u hu
      simp only [movesIn, Finset.mem_filter, Finset.mem_insert] at hu
      obtain ⟨hu1, s', hu'⟩ := hu
      rcases hu1 with rfl | hu1
      · exact le_rfl
      · exact (hlt u (by simp only [movesIn, Finset.mem_filter]; exact ⟨hu1, s', hu'⟩)).le
    · exact (movesIn o (insert t T) z).le_max' t (by simp [movesIn, hot])
  unfold posAfter
  rw [dite_eq_left_of_eq_true (eq_true hne), hmax]
  have := h t ht; rw [hot] at this; rw [this.2, Function.update_self]

section Resched

variable (S : Finset ℕ) (r : ℕ → ℕ)

open Classical in
/-- The rescheduled steps: the kept step `t` is performed at time `r t`. -/
noncomputable def rstep (o : ℕ → Option (Fin k × Fin m)) (τ : ℕ) : Option (Fin k × Fin m) :=
  if h : ∃ t ∈ S, r t = τ then o h.choose else none

open Classical in
/-- The rescheduled configurations: the position after the kept steps scheduled before `τ`. -/
noncomputable def rconf (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (τ : ℕ) :
    Conf k m :=
  posAfter conf o (S.filter (fun t => r t < τ))

end Resched

lemma rstep_eq {S : Finset ℕ} {r : ℕ → ℕ} (hinj : ∀ t ∈ S, ∀ t' ∈ S, r t = r t' → t = t')
    (o : ℕ → Option (Fin k × Fin m)) {t : ℕ} (htS : t ∈ S) : rstep S r o (r t) = o t := by
  classical
  have hex : ∃ t' ∈ S, r t' = r t := ⟨t, htS, rfl⟩
  unfold rstep
  rw [dite_eq_left hex]
  have hs := hex.choose_spec
  rw [hinj _ hs.1 _ htS hs.2]

lemma rstep_none {S : Finset ℕ} {r : ℕ → ℕ} (o : ℕ → Option (Fin k × Fin m)) {τ : ℕ}
    (hτ : ¬ ∃ t ∈ S, r t = τ) : rstep S r o τ = none := by
  classical
  unfold rstep; rw [dite_eq_right hτ]

/-- **The rescheduling lemma.**  See the module docstring. -/
theorem resched_run {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {S : Finset ℕ} (hS : ∀ t ∈ S, t < L) {r : ℕ → ℕ}
    (hinj : ∀ t ∈ S, ∀ t' ∈ S, r t = r t' → t = t')
    (hpos : ∀ t ∈ S, ∀ i s, o t = some (i, s) →
      conf t i = posAfter conf o (S.filter (· < t)) i)
    (hdep : ∀ t ∈ S, ∀ t' ∈ S, Dep I conf o t t' → r t < r t')
    (hfree : ∀ t ∈ S, ∀ i s, o t = some (i, s) → ∀ j, j ≠ i →
      I.twin s = some (posAfter conf o (S.filter (· < t)) j) →
      (∃ t' ∈ S, t' < t ∧ (∃ s', o t' = some (j, s')) ∧ r t < r t') ∨
      (∃ t' ∈ S, t < t' ∧ (∃ s', o t' = some (j, s')) ∧ r t' < r t))
    (L' : ℕ) : IsRun I (rconf S r conf o) (rstep S r o) L' := by
  classical
  intro τ _
  have hR : ∀ τ', rconf S r conf o τ' = posAfter conf o (S.filter (fun t => r t < τ')) :=
    fun _ => rfl
  rw [hR, hR]
  set T := S.filter (fun t => r t < τ) with hT
  by_cases hex : ∃ t ∈ S, r t = τ
  · obtain ⟨t, htS, hrt⟩ := hex
    have hstep : rstep S r o τ = o t := by rw [← hrt]; exact rstep_eq hinj o htS
    have hT1 : S.filter (fun t' => r t' < τ + 1) = insert t T := by
      ext u; simp only [hT, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨huS, hu⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
        · exact Or.inr ⟨huS, hu⟩
        · exact Or.inl (hinj _ huS _ htS (by rw [hu, hrt]))
      · rintro (rfl | ⟨huS, hu⟩)
        · exact ⟨htS, by omega⟩
        · exact ⟨huS, by omega⟩
    rw [hstep, hT1]
    cases hot : o t with
    | none => exact posAfter_insert_none hot
    | some p =>
      obtain ⟨i, s⟩ := p
      have hmv := h t (hS t htS)
      rw [hot] at hmv
      -- the kept moves of `i` before the new time are those before `t`
      have hL1 : movesIn o T i = movesIn o (S.filter (· < t)) i := by
        ext u
        simp only [movesIn, Finset.mem_filter, hT]
        constructor
        · rintro ⟨⟨huS, hur⟩, s', hu'⟩
          refine ⟨⟨huS, ?_⟩, s', hu'⟩
          by_contra hge
          rcases Nat.eq_or_lt_of_le (not_lt.1 hge) with e | e
          · subst e; omega
          · have := hdep t htS u huS ⟨e, i, s, i, s', hot, hu', Or.inl rfl⟩; omega
        · rintro ⟨⟨huS, hut⟩, s', hu'⟩
          exact ⟨⟨huS, by have := hdep u huS t htS ⟨hut, i, s', i, s, hu', hot, Or.inl rfl⟩; omega⟩,
            s', hu'⟩
      have hposi : posAfter conf o T i = conf t i := by
        rw [posAfter_congr hL1]; exact (hpos t htS i s hot).symm
      refine ⟨⟨by rw [hposi]; exact hmv.1.1, hmv.1.2.1, ?_⟩, ?_⟩
      · intro j hji htw
        have hjt : ∀ u, (∃ s', o u = some (j, s')) → u ≠ t := by
          rintro u ⟨s', hu'⟩ rfl; rw [hot] at hu'
          exact hji (Prod.ext_iff.1 (Option.some_inj.1 hu')).1.symm
        by_cases hA : ∃ u ∈ movesIn o T j, t < u
        · -- `j` was placed after a later move of its own: that move depends on `t`
          have hne : (movesIn o T j).Nonempty := by obtain ⟨u, hu, _⟩ := hA; exact ⟨u, hu⟩
          set u := (movesIn o T j).max' hne with hu
          have huM := (movesIn o T j).max'_mem hne
          rw [← hu] at huM
          have htu : t < u := by
            obtain ⟨v, hv, htv⟩ := hA
            exact lt_of_lt_of_le htv (hu ▸ (movesIn o T j).le_max' v hv)
          simp only [movesIn, Finset.mem_filter, hT] at huM
          obtain ⟨⟨huS, hur⟩, s', hu'⟩ := huM
          have hpj : posAfter conf o T j = s' := by
            unfold posAfter; rw [dite_eq_left_of_eq_true (eq_true hne), ← hu]
            have := h u (hS u huS); rw [hu'] at this; rw [this.2, Function.update_self]
          rw [hpj] at htw
          have := hdep t htS u huS ⟨htu, i, s, j, s', hot, hu', Or.inr (Or.inr htw)⟩
          omega
        · push Not at hA
          have hA' : ∀ u ∈ movesIn o T j, u < t := by
            intro u hu
            have hu2 := hu
            simp only [movesIn, Finset.mem_filter] at hu2
            exact lt_of_le_of_ne (hA u hu) (hjt u hu2.2)
          have hsub : movesIn o T j ⊆ movesIn o (S.filter (· < t)) j := by
            intro u hu
            have hlt := hA' u hu
            simp only [movesIn, Finset.mem_filter, hT] at hu ⊢
            exact ⟨⟨hu.1.1, hlt⟩, hu.2⟩
          by_cases hB : movesIn o (S.filter (· < t)) j ⊆ movesIn o T j
          · -- the same kept moves: `hfree` applies
            have heq := Finset.Subset.antisymm hsub hB
            rcases hfree t htS i s hot j hji (by rw [← posAfter_congr heq]; exact htw) with
              ⟨t', ht'S, ht't, ⟨s', ho'⟩, hrr⟩ | ⟨t', ht'S, htt', ⟨s', ho'⟩, hrr⟩
            · have hm : t' ∈ movesIn o T j := hB (by
                simp only [movesIn, Finset.mem_filter]; exact ⟨⟨ht'S, ht't⟩, s', ho'⟩)
              simp only [movesIn, Finset.mem_filter, hT] at hm
              omega
            · have hm : t' ∈ movesIn o T j := by
                simp only [movesIn, Finset.mem_filter, hT]; exact ⟨⟨ht'S, by omega⟩, s', ho'⟩
              have := hA' t' hm; omega
          · -- a kept move of `j` before `t` was placed after `t`: `t` depends on it
            have hDne : (movesIn o (S.filter (· < t)) j \ movesIn o T j).Nonempty := by
              rw [Finset.sdiff_nonempty]; exact hB
            set u := (movesIn o (S.filter (· < t)) j \ movesIn o T j).min' hDne with hu
            have huD := (movesIn o (S.filter (· < t)) j \ movesIn o T j).min'_mem hDne
            rw [← hu] at huD
            obtain ⟨huMS, huMT⟩ := Finset.mem_sdiff.1 huD
            have huMS' := huMS
            simp only [movesIn, Finset.mem_filter] at huMS'
            obtain ⟨⟨huS, hut⟩, su, hou⟩ := huMS'
            have hnotT : ¬ r u < τ := by
              intro hlt; apply huMT
              simp only [movesIn, Finset.mem_filter, hT]; exact ⟨⟨huS, hlt⟩, su, hou⟩
            have hcong : movesIn o (S.filter (· < u)) j = movesIn o T j := by
              ext v
              simp only [movesIn, Finset.mem_filter, hT]
              constructor
              · rintro ⟨⟨hvS, hvu⟩, sv, hov⟩
                by_contra hvT
                have hvD : v ∈ movesIn o (S.filter (· < t)) j \ movesIn o T j := by
                  refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
                  · simp only [movesIn, Finset.mem_filter]; exact ⟨⟨hvS, by omega⟩, sv, hov⟩
                  · simp only [movesIn, Finset.mem_filter, hT]; exact hvT
                have := (movesIn o (S.filter (· < t)) j \ movesIn o T j).min'_le v hvD
                rw [← hu] at this; omega
              · rintro ⟨⟨hvS, hvr⟩, sv, hov⟩
                refine ⟨⟨hvS, ?_⟩, sv, hov⟩
                by_contra hge
                rcases Nat.eq_or_lt_of_le (not_lt.1 hge) with e | e
                · subst e; exact hnotT hvr
                · have := hdep u huS v hvS ⟨e, j, su, j, sv, hou, hov, Or.inl rfl⟩; omega
            have hcu : conf u j = posAfter conf o T j := by
              rw [hpos u huS j su hou, posAfter_congr hcong]
            rw [← hcu] at htw
            have := hdep u huS t htS ⟨hut, j, su, i, s, hou, hot, Or.inr (Or.inl htw)⟩
            omega
      · funext z
        by_cases hzi : z = i
        · subst hzi
          rw [Function.update_self]
          exact posAfter_insert_last h (hS t htS) hot (fun u hu => by
            rw [hL1] at hu; simp only [movesIn, Finset.mem_filter] at hu; exact hu.1.2)
        · rw [Function.update_of_ne hzi]
          exact posAfter_congr (movesIn_insert_other hot hzi)
  · rw [rstep_none o hex]
    congr 1
    ext u; simp only [hT, Finset.mem_filter]
    constructor
    · rintro ⟨huS, hu⟩
      refine ⟨huS, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · exact hu
      · exact absurd ⟨u, huS, hu⟩ hex
    · rintro ⟨huS, hu⟩; exact ⟨huS, by omega⟩

lemma rconf_zero (S : Finset ℕ) (r : ℕ → ℕ) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) : rconf S r conf o 0 = conf 0 := by
  unfold rconf
  rw [show S.filter (fun t => r t < 0) = ∅ by ext; simp]
  exact posAfter_empty conf o

lemma rconf_end {S : Finset ℕ} {r : ℕ → ℕ} {L' : ℕ} (hr : ∀ t ∈ S, r t < L')
    (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) :
    rconf S r conf o L' = posAfter conf o S := by
  unfold rconf
  congr 1
  ext t; simp only [Finset.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, hr t h⟩⟩

lemma nMoves_rstep {S : Finset ℕ} {r : ℕ → ℕ} (hinj : ∀ t ∈ S, ∀ t' ∈ S, r t = r t' → t = t')
    {L' : ℕ} (hr : ∀ t ∈ S, r t < L') (o : ℕ → Option (Fin k × Fin m)) :
    nMoves (rstep S r o) L' = (S.filter (fun t => o t ≠ none)).card := by
  classical
  unfold nMoves
  have himg : (Finset.range L').filter (fun τ => rstep S r o τ ≠ none) =
      (S.filter (fun t => o t ≠ none)).image r := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, hne⟩
      by_cases hex : ∃ t ∈ S, r t = τ
      · obtain ⟨t, htS, hrt⟩ := hex
        rw [← hrt, rstep_eq hinj o htS] at hne
        exact ⟨t, ⟨htS, hne⟩, hrt⟩
      · exact absurd (rstep_none o hex) hne
    · rintro ⟨t, ⟨htS, hne⟩, rfl⟩
      exact ⟨hr t htS, by rw [rstep_eq hinj o htS]; exact hne⟩
  rw [himg, Finset.card_image_of_injOn]
  intro t ht t' ht' e
  exact hinj t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 e

/-- **Cost of a rescheduling.**  In a cheapest run, a rescheduling that ends where the run ends keeps
at least as many moves as the run has. -/
theorem resched_cost {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {S : Finset ℕ} (hS : ∀ t ∈ S, t < L) {r : ℕ → ℕ}
    (hinj : ∀ t ∈ S, ∀ t' ∈ S, r t = r t' → t = t')
    (hpos : ∀ t ∈ S, ∀ i s, o t = some (i, s) →
      conf t i = posAfter conf o (S.filter (· < t)) i)
    (hdep : ∀ t ∈ S, ∀ t' ∈ S, Dep I conf o t t' → r t < r t')
    (hfree : ∀ t ∈ S, ∀ i s, o t = some (i, s) → ∀ j, j ≠ i →
      I.twin s = some (posAfter conf o (S.filter (· < t)) j) →
      (∃ t' ∈ S, t' < t ∧ (∃ s', o t' = some (j, s')) ∧ r t < r t') ∨
      (∃ t' ∈ S, t < t' ∧ (∃ s', o t' = some (j, s')) ∧ r t' < r t))
    {L' : ℕ} (hr : ∀ t ∈ S, r t < L') (hend : posAfter conf o S = conf L) :
    nMoves o L ≤ (S.filter (fun t => o t ≠ none)).card := by
  have hrun := resched_run h.1 hS hinj hpos hdep hfree L'
  have := h.2 _ ⟨_, _, L', hrun, rconf_zero S r conf o, by rw [rconf_end hr, hend], rfl⟩
  rwa [nMoves_rstep hinj hr] at this

/-- **No rescheduling deletes a move of a cheapest run.** -/
theorem resched_no_delete {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {S : Finset ℕ} (hS : ∀ t ∈ S, t < L) {r : ℕ → ℕ}
    (hinj : ∀ t ∈ S, ∀ t' ∈ S, r t = r t' → t = t')
    (hpos : ∀ t ∈ S, ∀ i s, o t = some (i, s) →
      conf t i = posAfter conf o (S.filter (· < t)) i)
    (hdep : ∀ t ∈ S, ∀ t' ∈ S, Dep I conf o t t' → r t < r t')
    (hfree : ∀ t ∈ S, ∀ i s, o t = some (i, s) → ∀ j, j ≠ i →
      I.twin s = some (posAfter conf o (S.filter (· < t)) j) →
      (∃ t' ∈ S, t' < t ∧ (∃ s', o t' = some (j, s')) ∧ r t < r t') ∨
      (∃ t' ∈ S, t < t' ∧ (∃ s', o t' = some (j, s')) ∧ r t' < r t))
    {L' : ℕ} (hr : ∀ t ∈ S, r t < L') (hend : posAfter conf o S = conf L)
    {t₀ : ℕ} (ht₀ : t₀ < L) (ht₀S : t₀ ∉ S) (hmv : o t₀ ≠ none) : False := by
  classical
  have hc := resched_cost h hS hinj hpos hdep hfree hr hend
  have hsub : (S.filter (fun t => o t ≠ none)) ⊂ (Finset.range L).filter (fun t => o t ≠ none) := by
    refine Finset.ssubset_iff_of_subset (fun t ht => ?_) |>.2 ⟨t₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; exact ⟨hS t ht.1, ht.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨ht₀, hmv⟩
    · simp only [Finset.mem_filter, not_and]; exact fun h => absurd h ht₀S
  have := Finset.card_lt_card hsub
  unfold nMoves at hc
  omega

/-! ### Orders from acyclic relations -/

/-- **Topological numbering.**  An acyclic relation on a finite set of steps has an injective
numbering that increases along the relation: `r t = (#strict predecessors of t) · N + t`. -/
lemma exists_order (S : Finset ℕ) (R : ℕ → ℕ → Prop)
    (hacyc : ∀ t, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) t t) :
    ∃ r : ℕ → ℕ, ∃ L', (∀ t ∈ S, r t < L') ∧ (∀ t ∈ S, ∀ t' ∈ S, r t = r t' → t = t') ∧
      (∀ t ∈ S, ∀ t' ∈ S, R t t' → r t < r t') := by
  classical
  set R' : ℕ → ℕ → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ R a b with hR'
  set N := S.sup id + 1 with hN
  have hlt : ∀ t ∈ S, t < N := fun t ht => Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
  set pre : ℕ → Finset ℕ := fun t => S.filter (fun a => Relation.TransGen R' a t) with hpre
  have hmono : ∀ t ∈ S, ∀ t' ∈ S, R t t' → (pre t).card < (pre t').card := by
    intro t ht t' ht' hR
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.2 ⟨t, ?_, ?_⟩
    · simp only [hpre, Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, Relation.TransGen.tail ha.2 ⟨ht, ht', hR⟩⟩
    · simp only [hpre, Finset.mem_filter]; exact ⟨ht, Relation.TransGen.single ⟨ht, ht', hR⟩⟩
    · simp only [hpre, Finset.mem_filter, not_and]; exact fun _ => hacyc t
  refine ⟨fun t => (pre t).card * N + t, (S.card + 1) * N, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : (pre t).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := hlt t ht
    have : (pre t).card * N ≤ S.card * N := Nat.mul_le_mul_right _ h1
    show (pre t).card * N + t < (S.card + 1) * N
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt this h2
  · intro t ht t' ht' e
    simp only at e
    have h1 := hlt t ht
    have h2 := hlt t' ht'
    have e1 : ((pre t).card * N + t) % N = ((pre t').card * N + t') % N := by rw [e]
    rw [Nat.mul_comm (pre t).card, Nat.mul_comm (pre t').card, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e1
    exact e1
  · intro t ht t' ht' hR
    have h1 := hmono t ht t' ht' hR
    have h2 := hlt t ht
    have : ((pre t).card + 1) * N ≤ (pre t').card * N := Nat.mul_le_mul_right _ h1
    show (pre t).card * N + t < (pre t').card * N + t'
    calc (pre t).card * N + t < (pre t).card * N + N := Nat.add_lt_add_left h2 _
      _ = ((pre t).card + 1) * N := (Nat.succ_mul _ _).symm
      _ ≤ (pre t').card * N := this
      _ ≤ (pre t').card * N + t' := Nat.le_add_right _ _

/-- **Rescheduling along an acyclic relation.**  Let `R` be a relation on the kept steps that
contains `Dep`, that resolves every merged-stay conflict (by an edge to a kept move of the parked
token on the other side), and that is acyclic.  Then, in a cheapest run, no move was deleted. -/
theorem resched_acyclic {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {S : Finset ℕ} (hS : ∀ t ∈ S, t < L) (R : ℕ → ℕ → Prop)
    (hacyc : ∀ t, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) t t)
    (hpos : ∀ t ∈ S, ∀ i s, o t = some (i, s) →
      conf t i = posAfter conf o (S.filter (· < t)) i)
    (hdep : ∀ t ∈ S, ∀ t' ∈ S, Dep I conf o t t' → R t t')
    (hfree : ∀ t ∈ S, ∀ i s, o t = some (i, s) → ∀ j, j ≠ i →
      I.twin s = some (posAfter conf o (S.filter (· < t)) j) →
      (∃ t' ∈ S, t' < t ∧ (∃ s', o t' = some (j, s')) ∧ R t t') ∨
      (∃ t' ∈ S, t < t' ∧ (∃ s', o t' = some (j, s')) ∧ R t' t))
    (hend : posAfter conf o S = conf L)
    {t₀ : ℕ} (ht₀ : t₀ < L) (ht₀S : t₀ ∉ S) (hmv : o t₀ ≠ none) : False := by
  obtain ⟨r, L', hr, hinj, hR⟩ := exists_order S R hacyc
  refine resched_no_delete h hS hinj hpos (fun t ht t' ht' hd => hR t ht t' ht' (hdep t ht t' ht' hd))
    (fun t ht i s hot j hji htw => ?_) hr hend ht₀ ht₀S hmv
  rcases hfree t ht i s hot j hji htw with ⟨t', h1, h2, h3, h4⟩ | ⟨t', h1, h2, h3, h4⟩
  · exact Or.inl ⟨t', h1, h2, h3, hR t ht t' h1 h4⟩
  · exact Or.inr ⟨t', h1, h2, h3, hR t' h1 t ht h4⟩

/-! ### Postponement -/

/-- **Adding edges without back paths keeps a forward relation acyclic.**  Let `D` increase time on
the steps of `S`, and let `E` be extra edges such that no `D`-path inside `S` leads from a target
of an `E`-edge back to a source of an `E`-edge.  Then `D ∪ E` is acyclic on `S`.  (Potential: the
steps reachable from `E`-targets are shifted by `L`.) -/
lemma acyclic_of_no_back (S : Finset ℕ) {L : ℕ} (hS : ∀ t ∈ S, t < L) (D E : ℕ → ℕ → Prop)
    (hD : ∀ a b, D a b → a < b)
    (hE : ∀ c t, E c t → ∀ c' t', E c' t' →
      ¬ Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D a b) t c') :
    ∀ t, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ (D a b ∨ E a b)) t t := by
  classical
  set D' : ℕ → ℕ → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ D a b with hD'
  set Z : ℕ → Prop := fun e => ∃ c t, E c t ∧ Relation.ReflTransGen D' t e with hZ
  set φ : ℕ → ℕ := fun e => if Z e then e + L else e with hφ
  have hstep : ∀ a b, (a ∈ S ∧ b ∈ S ∧ (D a b ∨ E a b)) → φ a < φ b := by
    rintro a b ⟨ha, hb, hab | hab⟩
    · have hlt := hD a b hab
      by_cases hza : Z a
      · have hzb : Z b := by
          obtain ⟨c, t, hct, hrt⟩ := hza
          exact ⟨c, t, hct, hrt.tail ⟨ha, hb, hab⟩⟩
        simp only [hφ, hza, hzb, ite_true]; omega
      · simp only [hφ, hza, ite_false]
        split_ifs <;> omega
    · have hzb : Z b := ⟨a, b, hab, Relation.ReflTransGen.refl⟩
      have hza : ¬ Z a := by
        rintro ⟨c, t, hct, hrt⟩
        exact hE c t hct a b hab hrt
      simp only [hφ, hza, hzb, ite_true, ite_false]
      have := hS a ha; omega
  intro t hcyc
  have key : ∀ a b, Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ (D a b ∨ E a b)) a b →
      φ a < φ b := by
    intro a b hab
    induction hab with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact lt_trans ih (hstep _ _ h)
  exact lt_irrefl _ (key t t hcyc)

/-- **The postponement lemma.**  In a cheapest run, delete closed sub-walks (`hpos`, `hend`) and
resolve every merged-stay conflict by an extra order edge `E` to a kept move of the parked token on
the other side.  If no kept `Dep`-path leads from a target of an extra edge back to a source of one,
the rescheduling is valid; so no move can have been deleted. -/
theorem resched_postpone {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {S : Finset ℕ} (hS : ∀ t ∈ S, t < L) (E : ℕ → ℕ → Prop)
    (hE : ∀ c t, E c t → ∀ c' t', E c' t' →
      ¬ Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Dep I conf o a b) t c')
    (hpos : ∀ t ∈ S, ∀ i s, o t = some (i, s) →
      conf t i = posAfter conf o (S.filter (· < t)) i)
    (hfree : ∀ t ∈ S, ∀ i s, o t = some (i, s) → ∀ j, j ≠ i →
      I.twin s = some (posAfter conf o (S.filter (· < t)) j) →
      (∃ t' ∈ S, t' < t ∧ (∃ s', o t' = some (j, s')) ∧ E t t') ∨
      (∃ t' ∈ S, t < t' ∧ (∃ s', o t' = some (j, s')) ∧ E t' t))
    (hend : posAfter conf o S = conf L)
    {t₀ : ℕ} (ht₀ : t₀ < L) (ht₀S : t₀ ∉ S) (hmv : o t₀ ≠ none) : False := by
  refine resched_acyclic h hS (fun a b => Dep I conf o a b ∨ E a b)
    (acyclic_of_no_back S hS (Dep I conf o) E (fun a b hd => hd.1) hE) hpos
    (fun t _ t' _ hd => Or.inl hd) (fun t ht i s hot j hji htw => ?_) hend ht₀ ht₀S hmv
  rcases hfree t ht i s hot j hji htw with ⟨t', h1, h2, h3, h4⟩ | ⟨t', h1, h2, h3, h4⟩
  · exact Or.inl ⟨t', h1, h2, h3, Or.inr h4⟩
  · exact Or.inr ⟨t', h1, h2, h3, Or.inr h4⟩

end MX
