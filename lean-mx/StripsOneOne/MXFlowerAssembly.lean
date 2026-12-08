import StripsOneOne.MXFlowerFinal

/-!
# Pairing mismatches of the flower fold (HANDOFF.md §46, the second kind of irregular event)

`MXFlowerTheorem.lean` treated a deviation by a repeated lobe.  The other irregular hub event is
a *pairing mismatch*: a flower enters its hub through copy `c` while the hub-orbit token `h₀`
points to a different copy (`lnext h₀ ≠ x^c`), and then continues regularly.

* `MDev`: the setting (entry at `A` through `x^c`, stay, regular departure at `t`).
* `MDev.cnt_cp`, `MDev.cnt_head`: on `[A, t + 1)` the only hub transitions are the entry through
  `x^c` and the start of lobe `c`.
* **`MDev.mdev_eq`**: the fold marking at `t + 1` (transported lock places, hub-orbit token on
  `x^c`) is `M_A + C·cnt[A, t + 1)` with the hub-orbit token moved from the place of `h₀` to the
  place of `q = lnext⁻¹ (x^c)`.
* `MDev.tok_mdev`: a circuit gains one token per pass through the orbit place of `q` and loses
  one per pass through that of `h₀`.  **`MDev.kills`**: a circuit live at `A` and dead at `t + 1`
  passes through the orbit place of `h₀`, whose output transition is the expected entry
  `lnext h₀`.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section MDevC

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}


/-- The hypotheses of a *pairing mismatch of flower `b`*: it enters its hub at `A` through copy
`c` although the hub-orbit token `h₀` points elsewhere, stays until `t`, and leaves at `t`
regularly, for the head of lobe `c`. -/
structure MDev (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (b c : Bool) (A t : ℕ) (h₀ : Pos m) : Prop where
  ent : o A = some (D.tk b, D.hub b)
  copy : decide (conf A (D.tk b) = D.last b) = c
  lt : A < t
  tL : t < L
  stay : ∀ r, A < r → r ≤ t → conf r (D.tk b) = D.hub b
  dep : o t = some (D.tk b, D.head b c)
  mis : D.lnext tw h₀ ≠ D.cp b c
  hub0 : D.Hub h₀

variable {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}

lemma MDev.partner_off (hd : D.MDev tw conf o L b c A t h₀) (h : IsRun I conf o L) :
    ∀ r, A ≤ r → r ≤ t + 1 → conf r (D.tk (!b)) ≠ D.hub (!b) := by
  intro r hAr hrt
  induction r, hAr using Nat.le_induction with
  | base => exact D.ent_other_off h (by have := hd.lt; have := hd.tL; omega) hd.ent
  | succ r hAr ih =>
    have ih := ih (by omega)
    by_cases hm : ∃ s', o r = some (D.tk (!b), s')
    · obtain ⟨s', hs'⟩ := hm
      rw [conf_entry h (by have := hd.tL; omega) hs']
      intro e
      rw [e] at hs'
      have := D.ent_other_off h (by have := hd.tL; omega) hs'
      rw [Bool.not_not] at this
      by_cases hrA : r = A
      · subst hrA
        rw [hd.ent] at hs'
        exact D.tk_not b (Prod.mk.inj (Option.some_inj.1 hs')).1.symm
      · exact this (hd.stay r (by omega) (by omega))
    · push Not at hm
      rw [run_other h (by have := hd.tL; omega) hm]
      exact ih

lemma MDev.cnt_cp (hd : D.MDev tw conf o L b c A t h₀) (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (q : Pos m) (hq : D.Hub q) :
    D.cnt conf o A (t + 1) q = if q = D.cp b c then 1 else 0 := by
  obtain ⟨b', a, rfl⟩ := D.cp_of_hub hq
  apply D.cnt_single (r₀ := A) le_rfl (by have := hd.lt; omega)
  intro r h1 h2
  rw [D.fires_cp_iff h hown (by have := hd.tL; omega), D.cp_eq_iff]
  constructor
  · rintro ⟨he, hcp⟩
    rcases bool_cases b' b with rfl | rfl
    · have hrA : r = A := by
        by_contra hne
        exact D.ent_off h hown (by have := hd.tL; omega) he (hd.stay r (by omega) (by omega))
      subst hrA
      exact ⟨rfl, rfl, by rw [← hcp, hd.copy]⟩
    · exfalso
      have := D.ent_other_off h (by have := hd.tL; omega) he
      rw [Bool.not_not] at this
      by_cases hrA : r = A
      · subst hrA
        rw [hd.ent] at he
        exact D.tk_not b (Prod.mk.inj (Option.some_inj.1 he)).1.symm
      · exact this (hd.stay r (by omega) (by omega))
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hd.ent, hd.copy⟩

lemma MDev.cnt_head (hd : D.MDev tw conf o L b c A t h₀) (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (b' a : Bool) :
    D.cnt conf o A (t + 1) (.inl (D.head b' a)) = if D.cp b' a = D.cp b c then 1 else 0 := by
  apply D.cnt_single (r₀ := t) (by have := hd.lt; omega) (by omega)
  intro r h1 h2
  rw [D.fires_head_iff, D.cp_eq_iff]
  constructor
  · rintro ⟨hc, ho⟩
    rcases bool_cases b' b with rfl | rfl
    · have hrt : r = t := by
        by_contra hne
        by_cases hrA : r = A
        · subst hrA
          exact D.ent_off h hown (by have := hd.tL; omega) hd.ent hc
        · have := hd.stay (r + 1) (by omega) (by omega)
          rw [conf_entry h (by have := hd.tL; omega) ho] at this
          exact D.head_ne_hub _ _ _ this
      subst hrt
      rw [hd.dep] at ho
      have := D.head_eq_iff.1 (congrArg Sum.inl (Prod.mk.inj (Option.some_inj.1 ho)).2)
      exact ⟨rfl, rfl, this.2.symm⟩
    · exact absurd hc (MDev.partner_off D hd h r h1 (by omega))
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hd.stay r (by have := hd.lt; omega) le_rfl, hd.dep⟩

open Classical in
/-- **The pairing-mismatch step** (state equation).  After `b` enters through `x^c` against the
hub-orbit token `h₀` and leaves regularly, the fold marking at `t + 1` (transported lock places,
hub-orbit token on `x^c`) is `M_A + C·cnt[A, t + 1)` with the hub-orbit token moved from the
orbit place of `h₀` to that of `q = lnext⁻¹ (x^c)`. -/
theorem MDev.mdev_eq (hd : D.MDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (hq : D.Hub ((D.lnext tw).symm (D.cp b c))) (p : (D.fold tw).Pl) :
    D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b c) p +
        D.cnt conf o A (t + 1) ((D.fold tw).net.outT p) +
        (if p = .inr ⟨h₀, D.locked_hub tw hd.hub0⟩ then 1 else 0) =
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A (t + 1) ((D.fold tw).net.inT p) +
        (if p = .inr ⟨(D.lnext tw).symm (D.cp b c), D.locked_hub tw hq⟩ then 1 else 0) := by
  have hAt := hd.lt
  have htL := hd.tL
  rcases p with i | ⟨i, hi⟩
  · rw [ite_eq_right (fun e => by cases e), ite_eq_right (fun e => by cases e)]
    change _ + D.cnt conf o A (t + 1) (D.nextP i) + 0 = _ + D.cnt conf o A (t + 1) i + 0
    by_cases hh : D.Hub i
    · obtain ⟨b', a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inl_hub, D.mark_inl_hub, D.nextP_cp_head, MDev.cnt_head D hd h.1 hown,
        MDev.cnt_cp D hd h.1 hown _ hh]
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      rw [D.mark_inl_nonhub _ _ _ _ hs, D.mark_inl_nonhub _ _ _ _ hs]
      have := nEnt_flow h.1 (I.owner s) s (show A ≤ t + 1 by omega) (show t + 1 ≤ L by omega)
      rw [← D.cnt_inl h.1 hown (show t + 1 ≤ L by omega) hs,
        ← D.cnt_next h.1 hown (show t + 1 ≤ L by omega) hs] at this
      split_ifs at this ⊢ <;> omega
  · change _ + D.cnt conf o A (t + 1) (D.lnext tw i) + _ =
      _ + D.cnt conf o A (t + 1) (D.nextP i) + _
    by_cases hh : D.Hub i
    · obtain ⟨b', a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inr_hub, D.mark_inr_hub, D.nextP_cp_head, MDev.cnt_head D hd h.1 hown,
        MDev.cnt_cp D hd h.1 hown _ ((D.hub_lnext_iff tw _).2 hh)]
      have key : D.lnext tw (D.cp b' a) = D.cp b c ↔ D.cp b' a = (D.lnext tw).symm (D.cp b c) :=
        (Equiv.eq_symm_apply _).symm
      simp only [key, Sum.inr.injEq, Subtype.mk.injEq]
      split_ifs <;> omega
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      have hn : ∀ (j : Pos m) (hj : D.Hub j) (hl : (D.fold tw).Locked j),
          ((.inr ⟨.inl s, hi⟩) : (D.fold tw).Pl) ≠ .inr ⟨j, hl⟩ := by
        intro j hj hl e
        apply hh
        have := congrArg Subtype.val (Sum.inr.inj e)
        simp only at this
        rw [this]; exact hj
      rw [ite_eq_right (hn _ hd.hub0 _), ite_eq_right (hn _ hq _)]
      obtain ⟨s', hj'⟩ : ∃ s', I.twin s = some s' := by
        obtain ⟨j', hj'⟩ := hi
        exact ⟨_, hj'⟩
      rw [D.mark_inr_nonhub tw _ _ _ hs, D.mark_inr_nonhub tw _ _ _ hs, lnext_apply,
        D.lnextF_inl hs, Inst.lnS_of_twin hj']
      have hv := D.trans_lock tw h hown (A' := t + 1) (by omega) lk hnext h₀ hs hj'
      have hp := (D.lkT_spec tw h hown (A' := t + 1) (by omega) (by omega) hvalA lk hlk hnext
        h₀).1 s s' hs hj'
      have e : D.lkT tw conf o A (t + 1) lk h₀ s ↔
          D.trans tw conf o A (t + 1) lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 1 :=
        ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
      by_cases hv1 : D.trans tw conf o A (t + 1) lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 1
      · rw [ite_eq_left (e.2 hv1)]
        split_ifs at hv ⊢ <;> omega
      · rw [ite_eq_right (fun e' => hv1 (e.1 e'))]
        split_ifs at hv hp ⊢ <;> omega

open Classical in
/-- **Circuit counts across a pairing mismatch.** -/
theorem MDev.tok_mdev (hd : D.MDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (hq : D.Hub ((D.lnext tw).symm (D.cp b c)))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc) :
    MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b c)) cc +
        ∑ i, (if cc i = .inr ⟨h₀, D.locked_hub tw hd.hub0⟩ then 1 else 0) =
      MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc +
        ∑ i, (if cc i = .inr ⟨(D.lnext tw).symm (D.cp b c), D.locked_hub tw hq⟩ then 1 else 0) := by
  have hshift : ∑ i, D.cnt conf o A (t + 1) ((D.fold tw).net.outT (cc i)) =
      ∑ i, D.cnt conf o A (t + 1) ((D.fold tw).net.inT (cc i)) := by
    simp only [show ∀ i, (D.fold tw).net.outT (cc i) = (D.fold tw).net.inT (cc (i + 1)) from hc]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
      (fun j => D.cnt conf o A (t + 1) ((D.fold tw).net.inT (cc j)))
  have key := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ Finset.univ) => MDev.mdev_eq D hd h hown hvalA lk hlk hnext hq (cc i))
  simp only [Finset.sum_add_distrib] at key
  rw [hshift] at key
  unfold MarkedGraph.Net.tok
  omega

/-- **A pairing mismatch that kills a circuit** passes through the hub-orbit place of `h₀`,
whose output transition is the expected hub entry `lnext h₀`. -/
theorem MDev.kills (hd : D.MDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (hq : D.Hub ((D.lnext tw).symm (D.cp b c)))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc)
    (hdead : MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b c)) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc) :
    ∃ i, cc i = .inr ⟨h₀, D.locked_hub tw hd.hub0⟩ := by
  classical
  have := MDev.tok_mdev D hd h hown hvalA lk hlk hnext hq hc
  by_contra hno
  push Not at hno
  rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (hno i))] at this
  omega

/-- The side hypothesis `hq` of `mdev_eq` always holds. -/
lemma hub_lnext_symm (tw b c : Bool) : D.Hub ((D.lnext tw).symm (D.cp b c)) :=
  (D.hub_lnext_iff tw _).1 (by rw [Equiv.apply_symm_apply]; exact D.hub_cp b c)

end MDevC

end FlowerFold

end MX
