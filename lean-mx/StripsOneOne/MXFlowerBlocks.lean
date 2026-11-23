import StripsOneOne.MXFlowerChain
import StripsOneOne.MXLobeCount

/-!
# Combined irregular events and lobe blocks (HANDOFF.md §46, steps (3.1) and (3.4))

`MXFlowerTheorem.lean` treated a lobe repeat after a regular hub entry (`Dev`), and
`MXFlowerAssembly.lean` a pairing mismatch followed by a regular departure (`MDev`).  The third
kind of irregular hub stay combines both: a flower enters its hub through copy `c` against the
hub-orbit token `h₀`, and then repeats the lobe it has just completed.

* `CDev`: the setting.  `CDev.toDev` reuses the hub counts of `Dev` (`Dev.cnt_cp`,
  `Dev.cnt_head`, `Dev.partner_off`), which do not depend on the hub-orbit token.
* **`CDev.cdev_eq`**: the fold marking at `t + 1` (transported lock places, hub-orbit token on
  `x^{!c}`) is `M_A + C·cnt[A, t + 1)` with the flower's token moved from `x^c` to `x^{!c}` and
  the hub-orbit token moved from the place of `h₀` to that of `q = lnext⁻¹ (x^c)`.
* `CDev.tok_cdev`, **`CDev.kills`**: a circuit live at `A` and dead at `t + 1` passes through
  `inl (x^c)` or through the orbit place of `h₀`.
* `freeze_of_zero`: in a regular window from an off-hub cut, if one hub copy of `b` is never
  entered, then `b` enters its hub at most once and the partner at most twice.
* **`CDev.freeze`**, **`CDev.frozen_tail`**: after a killing combined event, every flower enters
  its hub at most twice in every regular window, so the rest of a regular run has at most
  `m · (len X + len Y + 2δ + 6)` moves (`frozen_boundK 2`).

**Lobe blocks** (3.4).
* `lobe_param`, `lobe_flow`: along a lobe, the head and any later state are entered equally often
  up to one, on every window.
* **`lobe_block`**: if flower `b ∉ C` has a state of each lobe twinned into `C` (cycle tokens
  joined within `δ`), then on every window it starts lobe `a` at most `2δ + 5` times more often
  than lobe `!a` (`nEnt_rigid_win`).  **`lobe_block_zero`**: a window without a start of `!a` has
  at most `2δ + 5` starts of `a`.

**Classification** (3.1).
* `last_entry`, `pc_stay`, `first_dep`: the last hub entry before a departure, the pending copy
  during a hub stay, and the first departure after an entry.
* `dev_of_irregular_dep`: an irregular departure is the end of a `Dev` whose entry lies after the
  cut.  `mdev_or_cdev`: an irregular entry starts an `MDev` or a `CDev`, or the flower never
  leaves its hub again.
* **`classify`**: the first irregular hub event after an off-hub cut is one of these.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section CDevC

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The hypotheses of a *combined irregular event of flower `b`*: it enters its hub at `A`
through copy `c` although the hub-orbit token `h₀` points elsewhere, stays until `t`, and leaves
at `t` for the head of lobe `!c`, the lobe it has just completed. -/
structure CDev (tw : Bool) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (b c : Bool) (A t : ℕ) (h₀ : Pos m) : Prop where
  ent : o A = some (D.tk b, D.hub b)
  copy : decide (conf A (D.tk b) = D.last b) = c
  lt : A < t
  tL : t < L
  stay : ∀ r, A < r → r ≤ t → conf r (D.tk b) = D.hub b
  dev : o t = some (D.tk b, D.head b (!c))
  mis : D.lnext tw h₀ ≠ D.cp b c
  hub0 : D.Hub h₀

variable {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}

/-- The run data of a combined event are those of a deviation with the hub-orbit token
`lnext⁻¹ (x^c)`. -/
lemma CDev.toDev (hd : D.CDev tw conf o L b c A t h₀) :
    D.Dev tw conf o L b c A t ((D.lnext tw).symm (D.cp b c)) :=
  ⟨hd.ent, hd.copy, hd.lt, hd.tL, hd.stay, hd.dev, Equiv.apply_symm_apply _ _⟩

open Classical in
/-- **The combined step** (state equation).  After `b` enters through `x^c` against the
hub-orbit token `h₀` and repeats lobe `!c`, the fold marking at `t + 1` (transported lock places,
hub-orbit token on `x^{!c}`) is `M_A + C·cnt[A, t + 1)` plus one token on `x^{!c}` and on the
orbit place of `q = lnext⁻¹ (x^c)`, minus one token on `x^c` and on the orbit place of `h₀`. -/
theorem CDev.cdev_eq (hd : D.CDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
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
        (if p = .inl (D.cp b c) then 1 else 0) +
        (if p = .inr ⟨h₀, D.locked_hub tw hd.hub0⟩ then 1 else 0) =
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A (t + 1) ((D.fold tw).net.inT p) +
        (if p = .inl (D.cp b (!c)) then 1 else 0) +
        (if p = .inr ⟨(D.lnext tw).symm (D.cp b c), D.locked_hub tw (D.hub_lnext_symm tw b c)⟩
          then 1 else 0) := by
  have hAt := hd.lt
  have htL := hd.tL
  have hdv := CDev.toDev D hd
  rcases p with i | ⟨i, hi⟩
  · have hr : ∀ x, ((.inl i) : (D.fold tw).Pl) ≠ .inr x := fun x e => by cases e
    rw [ite_eq_right (hr _), ite_eq_right (hr _)]
    change _ + D.cnt conf o A (t + 1) (D.nextP i) + _ + 0 = _ + D.cnt conf o A (t + 1) i + _ + 0
    by_cases hh : D.Hub i
    · obtain ⟨b', a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inl_hub, D.mark_inl_hub, D.nextP_cp_head, Dev.cnt_head D hdv h.1 hown,
        Dev.cnt_cp D hdv h.1 hown _ hh]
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
    change _ + D.cnt conf o A (t + 1) (D.lnext tw i) + 0 + _ =
      _ + D.cnt conf o A (t + 1) (D.nextP i) + 0 + _
    by_cases hh : D.Hub i
    · obtain ⟨b', a, rfl⟩ := D.cp_of_hub hh
      rw [D.mark_inr_hub, D.mark_inr_hub, D.nextP_cp_head, Dev.cnt_head D hdv h.1 hown,
        Dev.cnt_cp D hdv h.1 hown _ ((D.hub_lnext_iff tw _).2 hh)]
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
      rw [ite_eq_right (hn _ hd.hub0 _), ite_eq_right (hn _ (D.hub_lnext_symm tw b c) _)]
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
/-- **Circuit counts across a combined event.** -/
theorem CDev.tok_cdev (hd : D.CDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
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
        ∑ i, (if cc i = .inl (D.cp b c) then 1 else 0) +
        ∑ i, (if cc i = .inr ⟨h₀, D.locked_hub tw hd.hub0⟩ then 1 else 0) =
      MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc +
        ∑ i, (if cc i = .inl (D.cp b (!c)) then 1 else 0) +
        ∑ i, (if cc i = .inr ⟨(D.lnext tw).symm (D.cp b c),
          D.locked_hub tw (D.hub_lnext_symm tw b c)⟩ then 1 else 0) := by
  have hshift : ∑ i, D.cnt conf o A (t + 1) ((D.fold tw).net.outT (cc i)) =
      ∑ i, D.cnt conf o A (t + 1) ((D.fold tw).net.inT (cc i)) := by
    simp only [show ∀ i, (D.fold tw).net.outT (cc i) = (D.fold tw).net.inT (cc (i + 1)) from hc]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
      (fun j => D.cnt conf o A (t + 1) ((D.fold tw).net.inT (cc j)))
  have key := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ Finset.univ) => CDev.cdev_eq D hd h hown hvalA lk hlk hnext (cc i))
  simp only [Finset.sum_add_distrib] at key
  rw [hshift] at key
  unfold MarkedGraph.Net.tok
  omega

/-- **A combined event that kills a circuit**: the circuit passes through the hub copy `x^c`
that the flower held, or through the hub-orbit place of `h₀`. -/
theorem CDev.kills (hd : D.CDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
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
    (∃ i, cc i = .inl (D.cp b c)) ∨ ∃ i, cc i = .inr ⟨h₀, D.locked_hub tw hd.hub0⟩ := by
  classical
  have := CDev.tok_cdev D hd h hown hvalA lk hlk hnext hc
  by_contra hno
  push Not at hno
  rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (hno.1 i)),
    Finset.sum_eq_zero (fun i _ => ite_eq_right (hno.2 i))] at this
  omega

end CDevC

/-! ### Freezing after a combined event -/

section CFreeze

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **One dead hub copy freezes both flowers.**  In a regular window `[T, A'')` from an off-hub
cut, if the hub copy `cp b a` is never entered, then `b` enters its hub at most once (through
`cp b (!a)`, one lobe further) and the partner at most twice (`hub_alternation`). -/
theorem freeze_of_zero (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {T A'' : ℕ} (hTA : T ≤ A'') (hA''L : A'' ≤ L)
    (hlobe : ∀ b, conf T (D.tk b) ≠ D.hub b) (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf T (I.owner s) ≠ s → conf T (I.owner s') ≠ s' →
      ∀ a, T ≤ a → a < L → o a = some (I.owner s', s') →
        ∃ t, T ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hreg : D.Reg tw conf o T A'' h₀) {b a : Bool}
    (hz : D.cnt conf o T A'' (D.cp b a) = 0) :
    nEnt o (D.tk b) (D.hub b) T A'' ≤ 1 ∧ nEnt o (D.tk (!b)) (D.hub (!b)) T A'' ≤ 2 := by
  have h2 : D.cnt conf o T A'' (D.cp b (!a)) ≤ 1 := by
    obtain ⟨N, hN, e, he, hinj⟩ := D.lobe_iter2 b a
    have := D.chain_dom tw h hown hA''L hlobe lk hnext hreg hTA le_rfl (D.cp b a) N
    rw [hN, hz] at this
    have := D.sum_marks_le tw (conf T) lk h₀ b a he hinj
    omega
  have hX := D.nEnt_hub h.1 hown (A := T) hA''L b
  have e0 : D.cnt conf o T A'' (.inl (D.hub b)) + D.cnt conf o T A'' (.inr b) =
      D.cnt conf o T A'' (D.cp b a) + D.cnt conf o T A'' (D.cp b (!a)) := by
    cases a <;> simp [cp, add_comm]
  have hY := D.hub_alternation h (!b) T A'' hA''L
  rw [Bool.not_not] at hY
  omega

variable {tw b c : Bool} {A t : ℕ} {h₀ : Pos m}

/-- **A killing combined event freezes the fold**: in every regular window after it, each
flower enters its hub at most twice. -/
theorem CDev.freeze (hd : D.CDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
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
    (hlive : 1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) cc)
    {A'' : ℕ} (hA'' : t + 1 ≤ A'') (hA''L : A'' ≤ L)
    (hreg : D.Reg tw conf o (t + 1) A'' (D.cp b (!c))) :
    ∀ b', nEnt o (D.tk b') (D.hub b') (t + 1) A'' ≤ 2 := by
  classical
  have htL := hd.tL
  have hAt := hd.lt
  have hcb : conf (t + 1) (D.tk b) = D.head b (!c) := conf_entry h.1 htL hd.dev
  have hlobe' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
    intro b''
    rcases bool_cases b'' b with rfl | rfl
    · rw [hcb]; exact D.head_ne_hub _ _ _
    · exact Dev.partner_off D (CDev.toDev D hd) h.1 (t + 1) (by omega) le_rfl
  have hnext' := (D.lkT_spec tw h hown (A' := t + 1) (by omega) (by omega) hvalA lk hlk hnext
    h₀).2.2
  obtain ⟨b₁, a₁, hz⟩ : ∃ b₁ a₁, D.cnt conf o (t + 1) A'' (D.cp b₁ a₁) = 0 := by
    rcases CDev.kills D hd h hown hvalA lk hlk hnext hc hdead hlive with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨b, c, ?_⟩
      have := D.blocked tw h hown hA''L hlobe' _ hnext' hreg hc hdead (i - 1)
      rwa [hc (i - 1), sub_add_cancel, hi] at this
    · obtain ⟨b₁, a₁, e⟩ := D.cp_of_hub ((D.hub_lnext_iff tw h₀).2 hd.hub0)
      refine ⟨b₁, a₁, ?_⟩
      have := D.blocked tw h hown hA''L hlobe' _ hnext' hreg hc hdead i
      rw [hi] at this
      change D.cnt conf o (t + 1) A'' (D.lnext tw h₀) = 0 at this
      rwa [e] at this
  have := D.freeze_of_zero tw h hown hA'' hA''L hlobe' _ hnext' hreg hz
  intro b'
  rcases bool_cases b' b₁ with rfl | rfl
  · omega
  · omega

/-- **After a killing combined event**, either a later hub event is irregular, or the run makes
at most `m · (len X + len Y + 2δ + 6)` more moves. -/
theorem CDev.frozen_tail (hd : D.CDev tw conf o L b c A t h₀) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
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
    (hreg : D.Reg tw conf o (t + 1) L (D.cp b (!c)))
    (hcyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b))
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C)
    {b₀ : Bool} {ℓ ℓ' : Fin m} (hℓ : I.twin ℓ = some ℓ') (hℓo : I.owner ℓ = D.tk b₀)
    (hℓC : I.owner ℓ' ∈ C) :
    nMoves o L ≤ nMoves o (t + 1) + m * (D.len false + D.len true + 2 * δ + 6) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have htL := hd.tL
  have hcb : conf (t + 1) (D.tk b) = D.head b (!c) := conf_entry h.1 htL hd.dev
  have hlobe' : ∀ b'', conf (t + 1) (D.tk b'') ≠ D.hub b'' := by
    intro b''
    rcases bool_cases b'' b with rfl | rfl
    · rw [hcb]; exact D.head_ne_hub _ _ _
    · exact Dev.partner_off D (CDev.toDev D hd) h.1 (t + 1) (by have := hd.lt; omega) le_rfl
  have hnext' := (D.lkT_spec tw h hown' (A' := t + 1) (by have := hd.lt; omega) (by omega)
    hvalA lk hlk hnext h₀).2.2
  have hhub := CDev.freeze D hd h hown' hvalA lk hlk hnext hc hdead hlive (by omega) le_rfl hreg
  exact D.frozen_boundK 2 tw h hown (by omega) hlobe' _ hnext' hreg hhub hcyc hS hconn hC hℓ hℓo hℓC

end CFreeze

/-! ### Lobe blocks are short (3.4) -/

/-- A state `nxt^[j] (hub b)` with `0 < j < len b` lies on the lobe after copy
`decide (pos b < j)`, at fold distance `i` from that copy, with the states up to it indexed
injectively along the hub cycle. -/
lemma lobe_param (b a : Bool) {j : ℕ} (h0 : 0 < j) (hj : j < D.len b)
    (ha : decide (D.pos b < j) = a) :
    ∃ i, 1 ≤ i ∧ D.nextP^[i] (D.cp b a) = .inl (D.nxt^[j] (D.hub b)) ∧
      ∃ e : ℕ → ℕ, (∀ j' < i + 1, e j' < D.len b ∧
          D.st (D.nextP^[j'] (D.cp b a)) = D.nxt^[e j'] (D.hub b)) ∧
        ∀ i₁ i₂, i₁ < i + 1 → i₂ < i + 1 → e i₁ = e i₂ → i₁ = i₂ := by
  have hp := D.pos_pos b
  have hl := D.pos_lt b
  subst ha
  by_cases hpj : D.pos b < j
  · rw [decide_eq_true hpj]
    have e0 : D.cp b true = .inr b := by simp [cp]
    refine ⟨j - D.pos b, by omega, ?_, fun j' => if j' = 0 then 0 else D.pos b + j',
      fun j' hj' => ⟨by simp only; split_ifs <;> omega, ?_⟩, fun i₁ i₂ _ _ e => ?_⟩
    · rw [e0, D.nextP_iter_snd b (by omega) (by omega), show D.pos b + (j - D.pos b) = j by omega]
    · rw [e0]
      rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · simp
      · rw [D.nextP_iter_snd b hj0 (by omega), st_inl]
        simp only [show j' ≠ 0 by omega, ite_false]
    · simp only at e
      split_ifs at e <;> omega
  · rw [decide_eq_false hpj]
    have e0 : D.cp b false = .inl (D.hub b) := by simp [cp]
    refine ⟨j, h0, by rw [e0, D.nextP_iter_hub b (by omega)], id,
      fun j' hj' => ⟨by simp; omega, ?_⟩, fun _ _ _ _ e => e⟩
    rw [e0, D.nextP_iter_hub b (by omega), st_inl]; rfl

section Block

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Lobe flow on windows.**  Along a lobe, the count of the head and the count of any later
position differ by at most one on every window (the flower sits on at most one lobe position at
each end of the window). -/
lemma lobe_flow (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b a : Bool) {i : ℕ} (hi : 1 ≤ i) {e : ℕ → ℕ}
    (he : ∀ j < i + 1, e j < D.len b ∧ D.st (D.nextP^[j] (D.cp b a)) = D.nxt^[e j] (D.hub b))
    (hinj : ∀ i₁ i₂, i₁ < i + 1 → i₂ < i + 1 → e i₁ = e i₂ → i₁ = i₂) :
    D.cnt conf o T B (D.nextP (D.cp b a)) ≤ D.cnt conf o T B (D.nextP^[i] (D.cp b a)) + 1 ∧
      D.cnt conf o T B (D.nextP^[i] (D.cp b a)) ≤ D.cnt conf o T B (D.nextP (D.cp b a)) + 1 := by
  classical
  have he0 : e 0 = 0 := by
    have h1 := (he 0 (by omega)).2
    rw [Function.iterate_zero, id, D.st_cp] at h1
    exact D.iter_inj b (he 0 (by omega)).1 (by have := D.pos_lt b; omega) (by rw [← h1]; rfl)
  have hnh : ∀ j, 1 ≤ j → j ≤ i → ¬ D.Hub (D.nextP^[j] (D.cp b a)) := by
    intro j h1 h2 ⟨b', hb'⟩
    have hej : e j ≠ 0 := fun e' => by
      have := hinj j 0 (by omega) (by omega) (by rw [e', he0]); omega
    rw [(he j (by omega)).2] at hb'
    exact D.iter_ne_hub b b' (by omega) (he j (by omega)).1 hb'
  let M : Conf k m → ℕ → ℕ := fun c j =>
    D.mark false c (fun _ => False) (D.cp b a) (.inl (D.nextP^[j] (D.cp b a)))
  have tele : ∀ n, 1 ≤ n → n ≤ i →
      D.cnt conf o T B (D.nextP (D.cp b a)) + ∑ j ∈ Finset.range n, M (conf T) j =
        D.cnt conf o T B (D.nextP^[n] (D.cp b a)) + ∑ j ∈ Finset.range n, M (conf B) j := by
    intro n h1 h2
    induction n, h1 using Nat.le_induction with
    | base =>
      simp only [M, Finset.sum_range_one, Function.iterate_zero, id, D.mark_inl_hub,
        Function.iterate_one]
    | succ n hn ih =>
      have ih := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Function.iterate_succ_apply']
      obtain ⟨s, hs1, hs⟩ := D.exists_inl_of_not_hub (hnh n hn (by omega))
      have fl := nEnt_flow h (I.owner s) s hTB hBL
      rw [← D.cnt_inl h hown hBL hs, ← D.cnt_next h hown hBL hs] at fl
      simp only [M] at ih ⊢
      rw [hs1, D.mark_inl_nonhub _ _ _ _ hs, D.mark_inl_nonhub _ _ _ _ hs]
      rw [hs1] at ih
      omega
  have bound : ∀ c, ∑ j ∈ Finset.range i, M c j ≤ 1 := by
    intro c
    have := D.sum_marks_le false c (fun _ => False) (D.cp b a) b a he hinj
    rw [Finset.sum_range_succ] at this
    simp only [M]
    omega
  have := tele i hi le_rfl
  have := bound (conf T)
  have := bound (conf B)
  constructor <;> omega

/-- **Lobe blocks are short** (3.4).  Let `s₁` be a state of the lobe after copy `a` of flower
`b` and `s₂` one of the lobe after copy `!a`, both twinned into a set `C` of cycle tokens joined
within `δ`, with `b ∉ C`.  Then on every window, `b` starts lobe `a` at most `2δ + 5` times more
often than lobe `!a`. -/
theorem lobe_block (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (b a : Bool) (hbC : D.tk b ∉ C)
    {j₁ j₂ : ℕ} (h01 : 0 < j₁) (hj1 : j₁ < D.len b) (ha1 : decide (D.pos b < j₁) = a)
    (h02 : 0 < j₂) (hj2 : j₂ < D.len b) (ha2 : decide (D.pos b < j₂) = !a)
    {s₁' s₂' : Fin m} (ht1 : I.twin (D.nxt^[j₁] (D.hub b)) = some s₁') (h1C : I.owner s₁' ∈ C)
    (ht2 : I.twin (D.nxt^[j₂] (D.hub b)) = some s₂') (h2C : I.owner s₂' ∈ C)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) :
    nEnt o (D.tk b) (D.head b a) T B ≤ nEnt o (D.tk b) (D.head b (!a)) T B + (2 * δ + 5) := by
  have hown' : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z := fun t _ z => hown t z
  have hhead : ∀ a', nEnt o (D.tk b) (D.head b a') T B = D.cnt conf o T B (D.nextP (D.cp b a')) := by
    intro a'
    rw [D.nextP_cp_head, D.cnt_inl h.1 hown' hBL (D.head_ne_hub b a'), D.own_head]
  have hst : ∀ {j : ℕ}, 0 < j → j < D.len b →
      nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) T B = D.cnt conf o T B (.inl (D.nxt^[j] (D.hub b))) := by
    intro j h0 hj
    rw [D.cnt_inl h.1 hown' hBL (fun b' => D.iter_ne_hub b b' h0 hj), D.own_iter, D.own_hub]
  obtain ⟨i₁, hi₁, hp₁, e₁, he₁, hinj₁⟩ := D.lobe_param b a h01 hj1 ha1
  obtain ⟨i₂, hi₂, hp₂, e₂, he₂, hinj₂⟩ := D.lobe_param b (!a) h02 hj2 ha2
  have f1 := (D.lobe_flow h.1 hown' hTB hBL b a hi₁ he₁ hinj₁).1
  have f2 := (D.lobe_flow h.1 hown' hTB hBL b (!a) hi₂ he₂ hinj₂).2
  rw [hp₁] at f1
  rw [hp₂] at f2
  have r := nEnt_rigid_win D.symm h hown hS hconn (O₁ := D.tk b) hbC
    (by rw [D.own_iter, D.own_hub]) hbC ht1 h1C ht2 h2C (a := T) hBL
  rw [hst h01 hj1, hst h02 hj2] at r
  rw [hhead, hhead]
  omega

/-- **Blocks** (3.4): in a window where `b` never starts lobe `!a`, it starts lobe `a` at most
`2δ + 5` times. -/
theorem lobe_block_zero (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxtC z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (b a : Bool) (hbC : D.tk b ∉ C)
    {j₁ j₂ : ℕ} (h01 : 0 < j₁) (hj1 : j₁ < D.len b) (ha1 : decide (D.pos b < j₁) = a)
    (h02 : 0 < j₂) (hj2 : j₂ < D.len b) (ha2 : decide (D.pos b < j₂) = !a)
    {s₁' s₂' : Fin m} (ht1 : I.twin (D.nxt^[j₁] (D.hub b)) = some s₁') (h1C : I.owner s₁' ∈ C)
    (ht2 : I.twin (D.nxt^[j₂] (D.hub b)) = some s₂') (h2C : I.owner s₂' ∈ C)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L)
    (hzero : nEnt o (D.tk b) (D.head b (!a)) T B = 0) :
    nEnt o (D.tk b) (D.head b a) T B ≤ 2 * δ + 5 := by
  have := D.lobe_block h hown hS hconn b a hbC h01 hj1 ha1 h02 hj2 ha2 ht1 h1C ht2 h2C hTB hBL
  omega

end Block

/-! ### Classification of the first irregular event (3.1) -/

section Classify

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The last hub entry.**  If `b` is off its hub at `A₀` and on it at `r`, it entered its hub
at some `A ∈ [A₀, r)` and stayed there up to `r`. -/
lemma last_entry (h : IsRun I conf o L) {A₀ : ℕ} (b : Bool) (h0 : conf A₀ (D.tk b) ≠ D.hub b) :
    ∀ r, A₀ ≤ r → r ≤ L → conf r (D.tk b) = D.hub b →
      ∃ A, A₀ ≤ A ∧ A < r ∧ o A = some (D.tk b, D.hub b) ∧
        ∀ r', A < r' → r' ≤ r → conf r' (D.tk b) = D.hub b := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => intro _ e; exact absurd e h0
  | succ r hr ih =>
    intro hrL hc
    by_cases hc' : conf r (D.tk b) = D.hub b
    · obtain ⟨A, h1, h2, h3, h4⟩ := ih (by omega) hc'
      refine ⟨A, h1, by omega, h3, fun r' a1 a2 => ?_⟩
      rcases Nat.lt_or_ge r' (r + 1) with a3 | a3
      · exact h4 r' a1 (by omega)
      · rw [show r' = r + 1 by omega]; exact hc
    · refine ⟨r, hr, by omega, ?_, fun r' a1 a2 => by rw [show r' = r + 1 by omega]; exact hc⟩
      by_cases hm : ∃ s', o r = some (D.tk b, s')
      · obtain ⟨s', hs'⟩ := hm
        rw [conf_entry h (by omega) hs'] at hc
        rw [hs', hc]
      · push Not at hm
        rw [run_other h (by omega) hm] at hc
        exact absurd hc hc'

/-- While `b` stays on its hub after entering through copy `c`, its pending copy is `c`. -/
lemma pc_stay (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A₀ A r : ℕ} {b : Bool} (hA₀ : A₀ ≤ A) (hAr : A < r) (hrL : r ≤ L)
    (he : o A = some (D.tk b, D.hub b))
    (hstay : ∀ r', A < r' → r' ≤ r → conf r' (D.tk b) = D.hub b) :
    D.pc conf o A₀ b r = some (decide (conf A (D.tk b) = D.last b)) := by
  induction r, (show A + 1 ≤ r by omega) using Nat.le_induction with
  | base => exact D.pc_ent hA₀ he
  | succ r hr ih =>
    have ih := ih (by omega) (by omega) (fun r' a1 a2 => hstay r' a1 (by omega))
    have hcr := hstay r (by omega) (by omega)
    have hne : o r ≠ some (D.tk b, D.hub b) := fun e =>
      D.ent_off h hown (by omega) e hcr
    rw [D.pc_other (by omega) hne, ih]
    rintro ⟨-, s', hs'⟩
    have := hstay (r + 1) (by omega) le_rfl
    rw [conf_entry h (by omega) hs'] at this
    rw [this] at hs'
    exact hne hs'

/-- **An irregular departure is a deviation** (`Dev`): if the first irregular hub event after the
off-hub cut `A₀` is a departure of `b` at `r`, then `b` entered its hub regularly at some
`A ∈ [A₀, r)` and leaves at `r` for the lobe it has just completed. -/
theorem dev_of_irregular_dep (tw : Bool) (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A₀ r : ℕ} (hA₀r : A₀ ≤ r) (hrL : r < L)
    (hlobe : ∀ b, conf A₀ (D.tk b) ≠ D.hub b) {h₀ : Pos m} (hreg : D.Reg tw conf o A₀ r h₀)
    {b : Bool} (hc : conf r (D.tk b) = D.hub b) {s' : Fin m} (ho : o r = some (D.tk b, s'))
    (hirr : D.pc conf o A₀ b r ≠ some (decide (s' = D.head b true))) :
    ∃ A c, A₀ ≤ A ∧ A < r ∧ D.Dev tw conf o L b c A r (D.orb conf o A₀ h₀ A) := by
  obtain ⟨A, h1, h2, h3, h4⟩ := D.last_entry h b (hlobe b) r hA₀r hrL.le hc
  have hpc := D.pc_stay h hown h1 h2 hrL.le h3 h4
  refine ⟨A, decide (conf A (D.tk b) = D.last b), h1, h2, ⟨h3, rfl, h2, hrL, h4, ?_, ?_⟩⟩
  · rcases D.dep_to h hrL hc ho with e | e <;> subst e <;> rw [D.decide_head, hpc] at hirr <;>
      rw [ho] <;> revert hirr <;> cases decide (conf A (D.tk b) = D.last b) <;> simp
  · exact (hreg b A h1 h2).2 h3

/-- **The first departure after a hub entry**: either `b` stays on its hub to the end of the run,
or it leaves at some `t > r`, having stayed on the hub on `(r, t]`. -/
lemma first_dep (h : IsRun I conf o L) {r : ℕ} (hrL : r < L) {b : Bool}
    (he : o r = some (D.tk b, D.hub b)) :
    (∀ r', r < r' → r' ≤ L → conf r' (D.tk b) = D.hub b) ∨
      ∃ t s', r < t ∧ t < L ∧ (∀ r', r < r' → r' ≤ t → conf r' (D.tk b) = D.hub b) ∧
        o t = some (D.tk b, s') := by
  classical
  by_cases hex : ∃ t, r < t ∧ t < L ∧ ∃ s', o t = some (D.tk b, s')
  · right
    let t := Nat.find hex
    obtain ⟨ht1, ht2, s', hs'⟩ := Nat.find_spec hex
    have hmin : ∀ u, r < u → u < t → ∀ s, o u ≠ some (D.tk b, s) := by
      intro u h1 h2 s e
      exact Nat.find_min hex h2 ⟨h1, by omega, s, e⟩
    refine ⟨t, s', ht1, ht2, fun r' a1 a2 => ?_, hs'⟩
    induction r', a1 using Nat.le_induction with
    | base => exact conf_entry h hrL he
    | succ u hu ih =>
      rw [run_other h (by omega) (hmin u (by omega) (by omega))]
      exact ih (by omega)
  · left
    push Not at hex
    intro r' a1 a2
    induction r', a1 using Nat.le_induction with
    | base => exact conf_entry h hrL he
    | succ u hu ih =>
      rw [run_other h (by omega) (fun s e => hex u (by omega) (by omega) s e)]
      exact ih (by omega)

/-- **An irregular entry starts a pairing mismatch or a combined event**: if `b` enters its hub
at `r` against the hub-orbit token, then either it never leaves again, or it leaves at some
`t > r`, regularly (`MDev`) or for the lobe it has just completed (`CDev`). -/
theorem mdev_or_cdev (tw : Bool) (h : IsRun I conf o L) {A₀ r : ℕ} (hrL : r < L)
    {h₀ : Pos m} (hh₀ : D.Hub h₀) {b : Bool} (he : o r = some (D.tk b, D.hub b))
    (hirr : D.lnext tw (D.orb conf o A₀ h₀ r) ≠
      D.cp b (decide (conf r (D.tk b) = D.last b))) :
    (∀ r', r < r' → r' ≤ L → conf r' (D.tk b) = D.hub b) ∨
      ∃ c t, D.MDev tw conf o L b c r t (D.orb conf o A₀ h₀ r) ∨
        D.CDev tw conf o L b c r t (D.orb conf o A₀ h₀ r) := by
  rcases D.first_dep h hrL he with hst | ⟨t, s', h1, h2, h3, h4⟩
  · exact Or.inl hst
  right
  have hub0 := D.orb_hub (conf := conf) (o := o) (A := A₀) hh₀ r
  have hirr' : ∀ c, decide (conf r (D.tk b) = D.last b) = c →
      D.lnext tw (D.orb conf o A₀ h₀ r) ≠ D.cp b c := fun c hc => by rw [← hc]; exact hirr
  refine ⟨decide (conf r (D.tk b) = D.last b), t, ?_⟩
  rcases D.dep_to h h2 (h3 t h1 le_rfl) h4 with e | e <;> rw [e] at h4
  · cases hcc : decide (conf r (D.tk b) = D.last b)
    · left; exact ⟨he, hcc, h1, h2, h3, by rw [h4], hirr' _ hcc, hub0⟩
    · right; exact ⟨he, hcc, h1, h2, h3, by rw [h4]; rfl, hirr' _ hcc, hub0⟩
  · cases hcc : decide (conf r (D.tk b) = D.last b)
    · right; exact ⟨he, hcc, h1, h2, h3, by rw [h4]; rfl, hirr' _ hcc, hub0⟩
    · left; exact ⟨he, hcc, h1, h2, h3, by rw [h4], hirr' _ hcc, hub0⟩

/-- **Classification of the first irregular hub event** (3.1).  Let `A₀` be an off-hub cut,
`[A₀, r)` regular and `[A₀, r + 1)` not.  Then the event at `r` belongs to one flower `b`, and
* it is the departure of a deviation (`Dev`) whose regular entry lies in `[A₀, r)`; or
* it is the entry of a pairing mismatch (`MDev`) or of a combined event (`CDev`); or
* it is an irregular entry after which `b` stays on its hub to the end of the run. -/
theorem classify (tw : Bool) (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A₀ r : ℕ} (hA₀r : A₀ ≤ r) (hrL : r < L)
    (hlobe : ∀ b, conf A₀ (D.tk b) ≠ D.hub b) {h₀ : Pos m} (hh₀ : D.Hub h₀)
    (hreg : D.Reg tw conf o A₀ r h₀) (hirr : ¬ D.Reg tw conf o A₀ (r + 1) h₀) :
    ∃ b, (∃ A c, A₀ ≤ A ∧ A < r ∧ D.Dev tw conf o L b c A r (D.orb conf o A₀ h₀ A)) ∨
      (∃ c t, D.MDev tw conf o L b c r t (D.orb conf o A₀ h₀ r) ∨
        D.CDev tw conf o L b c r t (D.orb conf o A₀ h₀ r)) ∨
      (o r = some (D.tk b, D.hub b) ∧ ∀ r', r < r' → r' ≤ L → conf r' (D.tk b) = D.hub b) := by
  obtain ⟨b, hx⟩ : ∃ b, ¬ ((conf r (D.tk b) = D.hub b → ∀ s', o r = some (D.tk b, s') →
      D.pc conf o A₀ b r = some (decide (s' = D.head b true))) ∧
      (o r = some (D.tk b, D.hub b) →
        D.lnext tw (D.orb conf o A₀ h₀ r) = D.cp b (decide (conf r (D.tk b) = D.last b)))) := by
    by_contra hno
    apply hirr
    intro b t h1 h2
    rcases (show t < r ∨ t = r by omega) with h3 | rfl
    · exact hreg b t h1 h3
    · by_contra hx
      exact hno ⟨b, hx⟩
  refine ⟨b, ?_⟩
  by_cases hdep : conf r (D.tk b) = D.hub b → ∀ s', o r = some (D.tk b, s') →
      D.pc conf o A₀ b r = some (decide (s' = D.head b true))
  · have hent : ¬ (o r = some (D.tk b, D.hub b) →
        D.lnext tw (D.orb conf o A₀ h₀ r) = D.cp b (decide (conf r (D.tk b) = D.last b))) :=
      fun h' => hx ⟨hdep, h'⟩
    rw [not_imp] at hent
    obtain ⟨he, hmis⟩ := hent
    rcases D.mdev_or_cdev tw h hrL hh₀ he hmis with hst | hmc
    · exact Or.inr (Or.inr ⟨he, hst⟩)
    · exact Or.inr (Or.inl hmc)
  · simp only [not_imp, not_forall] at hdep
    obtain ⟨hc, s', ho, hbad⟩ := hdep
    exact Or.inl (D.dev_of_irregular_dep tw h hown hA₀r hrL hlobe hreg hc ho hbad)

end Classify

end FlowerFold

end MX
