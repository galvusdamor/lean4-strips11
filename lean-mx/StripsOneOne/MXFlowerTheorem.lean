import StripsOneOne.MXFlowerWalk

/-!
# Deviations of the flower fold (HANDOFF.md §46, steps 2–3 of the two-lobe theorem)

We continue `MXFlowerWalk.lean`, where the fold marking was transported along *regular* windows
and token-free circuits were shown to block (`blocked`).  Here we treat one irregular hub event: a
*deviation*, i.e. a flower that repeats the lobe it has just completed.

**Setting** (`Dev`).  Flower `b` enters its hub at time `A` through copy `c` (the hub-orbit token
`h₀` points there, so the entry is regular), stays on the hub up to `t`, and leaves at `t` for the
head of lobe `!c`: the lobe it has just completed.  `A` is an off-hub cut (just before the entry).

**Results.**
* `lkT_spec`, `trans_lock`: the transported twin-lock places need no regularity; they satisfy
  the lock invariant and the next-entry rule at every later cut.
* `Dev.cnt_cp`, `Dev.cnt_head`: on `[A, t + 1)` the only hub transitions are the entry through
  `x^c` and the start of lobe `!c` (the partner is kept off its hub, `Dev.partner_off`).
* **`Dev.dev_eq`** (deviation state equation): the fold marking at `t + 1` (transported lock
  places `lkT`, hub-orbit token on `x^{!c}`) is `M_A + C·cnt[A, t + 1) + 𝟙_{x^{!c}} − 𝟙_{x^c}`.
* `Dev.tok_dev`: so a circuit gains one token per pass through `x^{!c}` and loses one per pass
  through `x^c`.  **`Dev.kills`**: a circuit live at `A` and dead at `t + 1` passes through the
  place "`b` sits on `x^c`", whose input transition is `b`'s next regular hub entry.
* **`Dev.freeze`** (step 2 + the alternation of step 3): then, in every regular window after the
  deviation, `b` never enters its hub (the entry through `x^c` is blocked by `blocked`, the one
  through `x^{!c}` lies a lobe further, `chain_dom` + `lobe_iter`), and the partner enters its hub
  at most once (`hub_alternation`).

**Still open** (steps 2–5 of §46, see the report): bounding the moves of a frozen run by
rigidity (`walls_moves`, `nEnt_rigid_win`), the pairing-mismatch kind of irregular event, chains
of forced deviations as blocks, and the pigeonhole assembly with `far_repeat`.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section LockT

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- The transported twin-lock places, without any regularity: `M_A + C·cnt` at the lock place
of `s`. -/
lemma trans_lock (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hA'L : A' ≤ L)
    (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (h₀ : Pos m) {s s' : Fin m} (hs : ∀ b, s ≠ D.hub b) (hj' : I.twin s = some s') :
    D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) + D.cnt conf o A A' (.inl s') =
      (if lk s then 1 else 0) + D.cnt conf o A A' (D.nextP (.inl s)) := by
  have hd := D.dom_lock h hown lk hnext hA'L hs hj'
  unfold trans
  change D.mark tw (conf A) lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
    D.cnt conf o A A' (D.nextP (.inl s)) - D.cnt conf o A A' (D.lnext tw (.inl s)) + _ = _
  rw [D.mark_inr_nonhub tw _ lk h₀ hs ⟨.inl s', hj'⟩, lnext_apply, D.lnextF_inl hs,
    Inst.lnS_of_twin hj']
  omega

open Classical in
/-- **Transported lock places** (no regularity needed).  The lock pair invariant holds at `A'`,
and `lkT` satisfies the lock rule and the next-entry rule at `A'`. -/
theorem lkT_spec (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A A' : ℕ} (hAA' : A ≤ A') (hA'L : A' ≤ L)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (h₀ : Pos m) :
    (∀ s s', (∀ b, s ≠ D.hub b) → (hj' : I.twin s = some s') →
      (if conf A' (I.owner s) = s then 1 else 0) + (if conf A' (I.owner s') = s' then 1 else 0) +
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s', ⟨.inl s, D.symm _ _ hj'⟩⟩) = 1) ∧
    (∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (D.lkT tw conf o A A' lk h₀ s ↔ conf A' (I.owner s) ≠ s ∧ conf A' (I.owner s') ≠ s' ∧
        ¬ D.lkT tw conf o A A' lk h₀ s')) ∧
    (∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ D.lkT tw conf o A A' lk h₀ s →
      conf A' (I.owner s) ≠ s → conf A' (I.owner s') ≠ s' →
      ∀ a, A' ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A' ≤ t ∧ t < a ∧ o t = some (I.owner s, s)) := by
  have hpair : ∀ s s', (∀ b, s ≠ D.hub b) → (hj' : I.twin s = some s') →
      (if conf A' (I.owner s) = s then 1 else 0) + (if conf A' (I.owner s') = s' then 1 else 0) +
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) +
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s', ⟨.inl s, D.symm _ _ hj'⟩⟩) = 1 := by
    intro s s' hs hj'
    have hs' := D.not_hub_of_twin hs hj'
    have v1 := D.trans_lock tw h hown hA'L lk hnext h₀ hs hj'
    have v2 := D.trans_lock tw h hown hA'L lk hnext h₀ hs' (D.symm _ _ hj')
    have f1 := nEnt_flow h.1 (I.owner s) s hAA' hA'L
    have f2 := nEnt_flow h.1 (I.owner s') s' hAA' hA'L
    rw [← D.cnt_inl h.1 hown hA'L hs, ← D.cnt_next h.1 hown hA'L hs] at f1
    rw [← D.cnt_inl h.1 hown hA'L hs', ← D.cnt_next h.1 hown hA'L hs'] at f2
    have lp := D.lock_pair (conf A) lk hvalA hlk hs hj'
    split_ifs at f1 f2 lp v1 v2 ⊢ <;> omega
  have hlkT : ∀ s s', (∀ b, s ≠ D.hub b) → (hj' : I.twin s = some s') →
      (D.lkT tw conf o A A' lk h₀ s ↔
        D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 1) :=
    fun s s' hs hj' => ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
  refine ⟨hpair, ?_, ?_⟩
  · intro s s' hs hj'
    have hs' := D.not_hub_of_twin hs hj'
    have hp := hpair s s' hs hj'
    rw [hlkT s s' hs hj', hlkT s' s hs' (D.symm _ _ hj')]
    constructor
    · intro hv
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [ite_eq_left e] at hp; omega
      · rw [ite_eq_left e] at hp; omega
      · omega
    · rintro ⟨n1, n2, n3⟩
      rw [ite_eq_right n1, ite_eq_right n2] at hp
      omega
  · intro s s' hs hj' hn h1 h2 a ha1 ha2 hoa
    by_contra hno
    push Not at hno
    have hs' := D.not_hub_of_twin hs hj'
    have hp := hpair s s' hs hj'
    have hv := D.trans_lock tw h hown hA'L lk hnext h₀ hs hj'
    have hn' : D.trans tw conf o A A' lk h₀ (.inr ⟨.inl s, ⟨.inl s', hj'⟩⟩) = 0 := by
      rw [hlkT s s' hs hj'] at hn
      rw [ite_eq_right h1, ite_eq_right h2] at hp
      omega
    have hd := D.dom_lock h hown lk hnext (t := a + 1) (by omega) hs hj'
    rw [D.cnt_split (c := a + 1) hAA' (by omega) (.inl s'),
      D.cnt_split (c := a + 1) hAA' (by omega) (D.nextP (.inl s))] at hd
    have hE : 1 ≤ D.cnt conf o A' (a + 1) (.inl s') :=
      D.mem_cnt ha1 (by omega) (D.fires_inl_of_ent h.1 hown ha2 hs' hoa)
    have hX : 1 ≤ D.cnt conf o A' (a + 1) (D.nextP (.inl s)) := by
      split_ifs at hd hv <;> omega
    obtain ⟨r, hr1, hr2, hfr⟩ := D.exists_of_cnt hX
    have hcr : conf r (I.owner s) = s := by
      have := hfr.2
      rwa [Equiv.symm_apply_apply, D.own_st_nextP] at this
    obtain ⟨t, ht1, ht2, hot⟩ := exists_ent h.1 (a := A') (b := r) hr1 (by omega) h1 hcr
    exact hno t ht1 (by omega) hot

end LockT

/-! ### The deviation window -/

section Dev

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma cnt_single {A B r₀ : ℕ} {j : Pos m} (h1 : A ≤ r₀) (h2 : r₀ < B) (P : Prop) [Decidable P]
    (hiff : ∀ r, A ≤ r → r < B → (D.Fires conf o j r ↔ r = r₀ ∧ P)) :
    D.cnt conf o A B j = if P then 1 else 0 := by
  unfold cnt
  by_cases hP : P
  · rw [ite_eq_left hP, Finset.card_eq_one]
    refine ⟨r₀, Finset.ext fun r => ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩; exact ((hiff r a1 a2).1 a3).1
    · rintro rfl; exact ⟨⟨h1, h2⟩, (hiff _ h1 h2).2 ⟨rfl, hP⟩⟩
  · rw [ite_eq_right hP, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hf
    rw [Finset.mem_Ico] at hr
    exact hP ((hiff r hr.1 hr.2).1 hf).2

/-- The hypotheses of a *deviation of flower `b`*: it enters its hub at `A` through copy `c`
(the hub-orbit token `h₀` pointing there), stays until `t`, and leaves at `t` for the head of
lobe `!c`, the lobe it has just completed. -/
structure Dev (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (b c : Bool) (A t : ℕ) (h₀ : Pos m) : Prop where
  ent : o A = some (D.tk b, D.hub b)
  copy : decide (conf A (D.tk b) = D.last b) = c
  lt : A < t
  tL : t < L
  stay : ∀ r, A < r → r ≤ t → conf r (D.tk b) = D.hub b
  dev : o t = some (D.tk b, D.head b (!c))
  pair : D.lnext tw h₀ = D.cp b c

variable {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}

lemma Dev.partner_off (hd : D.Dev tw conf o L b c A t h₀) (h : IsRun I conf o L) :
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

lemma Dev.cnt_cp (hd : D.Dev tw conf o L b c A t h₀) (h : IsRun I conf o L)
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

lemma Dev.cnt_head (hd : D.Dev tw conf o L b c A t h₀) (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (b' a : Bool) :
    D.cnt conf o A (t + 1) (.inl (D.head b' a)) = if D.cp b' a = D.cp b (!c) then 1 else 0 := by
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
      rw [hd.dev] at ho
      have := D.head_eq_iff.1 (congrArg Sum.inl (Prod.mk.inj (Option.some_inj.1 ho)).2)
      exact ⟨rfl, rfl, this.2.symm⟩
    · exact absurd hc (Dev.partner_off D hd h r h1 (by omega))
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hd.stay r (by have := hd.lt; omega) le_rfl, hd.dev⟩

end Dev

section DevEq

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
variable {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}

open Classical in
/-- **The deviation step** (state equation).  After a deviation of `b` (enter through copy `c`,
leave for lobe `!c`), the fold marking at `t + 1`, with transported lock places and the hub-orbit
token on copy `!c` of `b`, is `M_A + C·cnt[A, t + 1)` plus one token on `x^{!c}` minus one token
on `x^c` (the hub copy the flower held, and the one it skipped). -/
theorem Dev.dev_eq (hd : D.Dev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (p : (D.fold tw).Pl) :
    D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b (!c)) p +
        D.cnt conf o A (t + 1) ((D.fold tw).net.outT p) +
        (if p = .inl (D.cp b c) then 1 else 0) =
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A (t + 1) ((D.fold tw).net.inT p) +
        (if p = .inl (D.cp b (!c)) then 1 else 0) := by
  have hAt := hd.lt
  have htL := hd.tL
  rcases p with i | ⟨i, hi⟩
  · change _ + D.cnt conf o A (t + 1) (D.nextP i) + _ = _ + D.cnt conf o A (t + 1) i + _
    by_cases hh : D.Hub i
    · obtain ⟨b', a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inl_hub, D.mark_inl_hub, D.nextP_cp_head, Dev.cnt_head D hd h.1 hown,
        Dev.cnt_cp D hd h.1 hown _ hh]
      by_cases h1 : D.cp b' a = D.cp b c <;> by_cases h2 : D.cp b' a = D.cp b (!c) <;>
        simp [h1, h2, D.cp_eq_iff]
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
      have hne : ∀ a, ((.inl (.inl s)) : (D.fold tw).Pl) ≠ .inl (D.cp b a) := by
        intro a e
        apply hh
        rw [Sum.inl.inj e]
        exact D.hub_cp b a
      rw [ite_eq_right (hne c), ite_eq_right (hne (!c)), D.mark_inl_nonhub _ _ _ _ hs,
        D.mark_inl_nonhub _ _ _ _ hs]
      have := nEnt_flow h.1 (I.owner s) s (show A ≤ t + 1 by omega) (show t + 1 ≤ L by omega)
      rw [← D.cnt_inl h.1 hown (show t + 1 ≤ L by omega) hs,
        ← D.cnt_next h.1 hown (show t + 1 ≤ L by omega) hs] at this
      split_ifs at this ⊢ <;> omega
  · have hne : ∀ a, ((.inr ⟨i, hi⟩) : (D.fold tw).Pl) ≠ .inl (D.cp b a) := fun a e => by cases e
    rw [ite_eq_right (hne c), ite_eq_right (hne (!c))]
    change _ + D.cnt conf o A (t + 1) (D.lnext tw i) + 0 =
      _ + D.cnt conf o A (t + 1) (D.nextP i) + 0
    by_cases hh : D.Hub i
    · obtain ⟨b', a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inr_hub, D.mark_inr_hub, D.nextP_cp_head, Dev.cnt_head D hd h.1 hown,
        Dev.cnt_cp D hd h.1 hown _ ((D.hub_lnext_iff tw _).2 hh), ← hd.pair]
      have key : (D.lnext tw (D.cp b' a) = D.lnext tw h₀) ↔ D.cp b' a = h₀ :=
        (D.lnext tw).injective.eq_iff
      simp only [key]
      by_cases h1 : D.cp b' a = h₀ <;> by_cases h2 : D.cp b' a = D.cp b (!c) <;>
        simp [h1, h2] <;> omega
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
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
/-- **Circuit counts across a deviation.**  A circuit gains one token for each pass through the
copy `x^{!c}` and loses one for each pass through `x^c`. -/
theorem Dev.tok_dev (hd : D.Dev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc) :
    MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b (!c))) cc +
        ∑ i, (if cc i = .inl (D.cp b c) then 1 else 0) =
      MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc +
        ∑ i, (if cc i = .inl (D.cp b (!c)) then 1 else 0) := by
  have hshift : ∑ i, D.cnt conf o A (t + 1) ((D.fold tw).net.outT (cc i)) =
      ∑ i, D.cnt conf o A (t + 1) ((D.fold tw).net.inT (cc i)) := by
    simp only [show ∀ i, (D.fold tw).net.outT (cc i) = (D.fold tw).net.inT (cc (i + 1)) from hc]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
      (fun j => D.cnt conf o A (t + 1) ((D.fold tw).net.inT (cc j)))
  have key := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ Finset.univ) => Dev.dev_eq D hd h hown hvalA lk hlk hnext (cc i))
  simp only [Finset.sum_add_distrib] at key
  rw [hshift] at key
  unfold MarkedGraph.Net.tok
  omega

/-- **A deviation that kills a circuit** passes through the hub copy `x^c` that the flower held:
the circuit contains the place "`b` sits on copy `c`", whose input transition is `b`'s next
regular hub entry. -/
theorem Dev.kills (hd : D.Dev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc)
    (hdead : MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b (!c))) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc) :
    ∃ i, cc i = .inl (D.cp b c) := by
  classical
  have := Dev.tok_dev D hd h hown hvalA lk hlk hnext hc
  by_contra hno
  push Not at hno
  rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (hno i))] at this
  omega

end DevEq

/-! ### After a killing deviation the flower is frozen -/

section Freeze

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma own_iter_nextP (i : Pos m) (j : ℕ) :
    I.owner (D.st (D.nextP^[j] i)) = I.owner (D.st i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', D.own_st_nextP, ih]

/-- The lobe after copy `c`: from `x^c` the fold reaches `x^{!c}`, through states other than the
head of lobe `!c`. -/
lemma lobe_iter (b c : Bool) : ∃ n, D.nextP^[n] (D.cp b c) = D.cp b (!c) ∧
    ∀ j < n, D.st (D.nextP^[j] (D.cp b c)) ≠ D.head b (!c) := by
  have hp := D.pos_pos b
  have hl := D.pos_lt b
  have hhead : D.head b true = D.nxt^[D.pos b + 1] (D.hub b) := by
    simp only [head, ite_true]
    rw [Function.iterate_succ_apply', D.last_eq]
  cases c
  · have e0 : D.cp b false = .inl (D.hub b) := by simp [cp]
    refine ⟨D.pos b + 1, by rw [e0, D.nextP_iter_mid]; simp [cp], fun j hj => ?_⟩
    rw [e0, D.nextP_iter_hub b (by omega), st_inl, Bool.not_false, hhead]
    intro e
    have := D.iter_inj b (by omega) (by omega) e
    omega
  · have e0 : D.cp b true = .inr b := by simp [cp]
    refine ⟨D.len b - D.pos b, ?_, fun j hj => ?_⟩
    · rw [e0, D.nextP_iter_snd b (by omega) (by omega),
        show D.pos b + (D.len b - D.pos b) = D.len b by omega, D.per]
      simp [cp]
    · rw [e0, Bool.not_true]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Function.iterate_zero, id, st_inr]
        exact fun e => D.head_ne_hub b false b e.symm
      · rw [D.nextP_iter_snd b hj0 (by omega), st_inl]
        have h1 : D.head b false = D.nxt^[1] (D.hub b) := by simp [head]
        rw [h1]
        intro e
        have := D.iter_inj b (by omega) (by omega) e
        omega

/-- **A killing deviation freezes the flower** (§46 step 2, with step 3's alternation).  Let
`b` deviate (`Dev`), and let a circuit that is live at `A` be dead in the fold marking at `t + 1`
(transported lock places, hub-orbit token on `x^{!c}`).  Then in every regular window
`[t + 1, A'')`, flower `b` never enters its hub, and the partner enters its hub at most once. -/
theorem Dev.freeze {tw b c : Bool} {A t : ℕ} {h₀ : Pos m} (hd : D.Dev tw conf o L b c A t h₀)
    (h : IsShortest I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {n : ℕ} {cc : Fin (n + 1) → (D.fold tw).Pl} (hc : (D.fold tw).net.IsCircuit cc)
    (hdead : MarkedGraph.Net.tok
        (D.mark tw (conf (t + 1)) (D.lkT tw conf o A (t + 1) lk h₀) (D.cp b (!c))) cc = 0)
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    {A'' : ℕ} (hA'' : t + 1 ≤ A'') (hA''L : A'' ≤ L)
    (hreg : D.Reg tw conf o (t + 1) A'' (D.cp b (!c))) :
    nEnt o (D.tk b) (D.hub b) (t + 1) A'' = 0 ∧
      nEnt o (D.tk (!b)) (D.hub (!b)) (t + 1) A'' ≤ 1 := by
  classical
  have htL := hd.tL
  have hAt := hd.lt
  obtain ⟨i, hi⟩ := Dev.kills D hd h hown hvalA lk hlk hnext hc hdead hlive
  have hcb : conf (t + 1) (D.tk b) = D.head b (!c) := conf_entry h.1 htL hd.dev
  have hlobe' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
    intro b''
    rcases bool_cases b'' b with rfl | rfl
    · rw [hcb]; exact D.head_ne_hub _ _ _
    · exact Dev.partner_off D hd h.1 (t + 1) (by omega) le_rfl
  have hnext' := (D.lkT_spec tw h hown (A' := t + 1) (by omega) (by omega) hvalA lk hlk hnext
    h₀).2.2
  -- the entry through copy `c` never fires
  have h1 : D.cnt conf o (t + 1) A'' (D.cp b c) = 0 := by
    have := D.blocked tw h hown hA''L hlobe' _ hnext' hreg hc hdead (i - 1)
    rwa [hc (i - 1), sub_add_cancel, hi] at this
  -- nor the entry through copy `!c`, which lies one lobe further
  have h2 : D.cnt conf o (t + 1) A'' (D.cp b (!c)) = 0 := by
    obtain ⟨N, hN, hst⟩ := D.lobe_iter b c
    have := D.chain_dom tw h hown hA''L hlobe' _ hnext' hreg hA'' le_rfl (D.cp b c) N
    rw [hN, h1, Finset.sum_eq_zero] at this
    · omega
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [mark]
      rw [ite_eq_right]
      rintro ⟨-, e⟩
      rw [D.own_iter_nextP, D.st_cp, D.own_hub, hcb] at e
      exact hst j hj e.symm
  have hX := D.nEnt_hub h.1 hown (A := t + 1) hA''L b
  have e0 : D.cnt conf o (t + 1) A'' (.inl (D.hub b)) + D.cnt conf o (t + 1) A'' (.inr b) =
      D.cnt conf o (t + 1) A'' (D.cp b c) + D.cnt conf o (t + 1) A'' (D.cp b (!c)) := by
    cases c <;> simp [cp, add_comm]
  have hY := D.hub_alternation h (!b) (t + 1) A'' hA''L
  rw [Bool.not_not] at hY
  omega

end Freeze

end FlowerFold

end MX
