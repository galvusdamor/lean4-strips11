import StripsOneOne.MXRetime
import Mathlib.Data.Finset.Sort

/-!
# Trains, the general lap principle, the hold graph, closed pins, greedy cut (§47, UB round 21)

Round 20 (`MXRetime`) proved that holds of 2-state and triangle drivers are instantaneous and that
stacks of bare hub gears with such relays are impossible (`cover`), leaving three escapes: (a)
self-locking from below, (b) an upper gear pinned with a member on a downward tooth, (c) path
drivers.  This file makes the lap principle general, turns covering into a hold-graph theorem, and
finds a much simpler obstruction for the whole switch/hub-gear family: its pins are closed.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins, any cheapest run, stutters allowed; re-timed runs may be longer by stutters).
* *Trains.*  `StepOK`, `strip`, `trO/trC`, **`train_run`**, `exists_inj_of_card`, `dMoves`,
  **`train_nMoves_le`**, **`train_shortest`**, `trC_old`, `trO_other`: strip all moves of `d` from a
  window `[a, b)` and play an arbitrary arc sequence `C 0 = conf a d, …, C r = conf b d` of `d` as a
  TRAIN at one slot `p ∈ [a, b]`.  Legal iff the twins of `C 1, …, C r` are free AT `p` (only then —
  the intermediate states are occupied for one step), no non-`d` move of `[a, p)` enters the twin of
  `d`'s old state and none of `[p, b)` the twin of its new one; cheapest if `r` is at most the number
  of stripped moves.  `adv/del/pair` of `MXRetime` are the cases `r ≤ 2`.
* *The lap principle (task (i)).*  `walk_iter`, `CycDriver`, `Free`, **`cyc_off`** (cyclic drivers,
  laps of any length); `walk_seq`, **`exc_off`** (ANY token, ANY excursion `R → … → R`, hubs
  included): if at `τ` no other token sits on the twin of a state of the excursion, another cheapest
  run with the same ends passes through `update (conf τ) d R`, in which every other token makes the
  same moves from the same states.  (Rest of the excursion trained at `τ` if `twin R` was already
  entered — `twin_entry_once` — else the prefix is stripped and trained at `τ`.)
* *The hold graph (task (ii)).*  `Holds`, `restAll`, `ElimOrder`, `restAll_mem`,
  `cycDriver_transfer`, **`elim_rest`** (an elimination order re-times all drivers to rest at once),
  **`elim_cover`**, `greedy_elim`, **`hold_cycle`**: if the drivers are never all at rest at
  `Q`-moments in any cheapest run, then at every `Q`-moment some driver is held by a NON-driver or
  there is a HOLD CYCLE among the drivers.
* *Closed fixed points.*  **`mutual_once`**: a token holding another (on the twin of one of its
  states) while being pinned by it (the other on the twin of one of its states) is a closed pair —
  this configuration occurs at most once.  **`hub_pin_once`**: every pin of the switch/hub gear
  (`z` on one leaf, the tooth token `u` on the OTHER tooth) is such a pair, so these gears cannot
  repeat their period, whatever drives or holds `u, t, t'`; **`selflock_once`** (escape (a) with the
  evictee as holder).
* *Assembly.*  `prefix_isShortest`, **`remade_of_not_fun`** (a non-functional walk contains a
  re-made choice), `remT`, `remade_shift`, **`remade_reduce`**: every cheapest run has at most
  `(R + 1)·m·(2k + 3)` moves, `R` = number of re-made-choice times (greedy cut + `fun_shortest`).

**Paper (ro/sec47/paths.md, UB-42..UB-44).**  The literal task (ii) ("a lower group cannot both hold
its own driver and be pinned by it") is false (`u` and `z` in the gear), but such mutual
hold-and-pin moments cannot RECUR; in general every recurring configuration of a moving token set
must be exposed (its partner chain leaves the set) and each recurrence is paid by an outside entry
into the twin of an exposed state (`group_visit_card`).  Surviving pattern: split teeth (each tooth
owned by its own relay, the other relay at rest on an upward-twinned state at each pin); with
2-state split relays the lower period count equals the laps of the upper token through its
downward tooth (factor 1 per level), so any gain must be internal to the upper level — the stack
recursion of HD-32.  No unconditional polynomial bound: the final MX theorem still needs a bound
on `R` (`remade_reduce` closes the rest).
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Trains: playing a block of moves of one token at one moment -/

section Train

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- One step of a run, as a predicate on the configurations before and after. -/
def StepOK (I : Inst k m) (c c' : Conf k m) : Option (Fin k × Fin m) → Prop
  | none => c' = c
  | some (i, s) => I.CanMove c i s ∧ c' = Function.update c i s

lemma isRun_of_stepOK {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : ∀ t < L, StepOK I (conf t) (conf (t + 1)) (o t)) : IsRun I conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p => obtain ⟨i, s⟩ := p; rw [hot] at this; exact this

lemma stepOK_of_isRun (h : IsRun I conf o L) {t : ℕ} (ht : t < L) :
    StepOK I (conf t) (conf (t + 1)) (o t) := by
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p => obtain ⟨i, s⟩ := p; rw [hot] at this; exact this

/-- A step with `d`'s moves turned into stutters. -/
def strip (d : Fin k) : Option (Fin k × Fin m) → Option (Fin k × Fin m)
  | none => none
  | some (i, s) => if i = d then none else some (i, s)

lemma strip_ne_none {d : Fin k} {x : Option (Fin k × Fin m)} (hx : strip d x ≠ none) :
    ∃ i s, x = some (i, s) ∧ i ≠ d ∧ strip d x = some (i, s) := by
  cases x with
  | none => exact absurd rfl hx
  | some p =>
    obtain ⟨i, s⟩ := p
    by_cases hid : i = d
    · simp [strip, hid] at hx
    · exact ⟨i, s, rfl, hid, by simp [strip, hid]⟩

/-- **A stripped step with `d` parked on `Z`.**  If the old step is legal and no non-`d` move of it
enters `twin Z`, then the step with `d`'s move stripped is legal with `d` sitting on `Z`. -/
lemma strip_step (h : IsRun I conf o L) {c : ℕ} (hc : c < L) {d : Fin k} {Z : Fin m}
    (hZ : ∀ i s, o c = some (i, s) → i ≠ d → I.twin s ≠ some Z) :
    StepOK I (Function.update (conf c) d Z) (Function.update (conf (c + 1)) d Z)
      (strip d (o c)) := by
  have hstep := h c hc
  cases hoc : o c with
  | none =>
    rw [hoc] at hstep
    show _ = _
    rw [hstep]
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hoc] at hstep
    obtain ⟨⟨he, ho, hfr⟩, hnext⟩ := hstep
    by_cases hid : i = d
    · subst hid
      simp only [strip, ite_true]
      show _ = _
      rw [hnext, Function.update_idem]
    · simp only [strip, hid, ite_false]
      refine ⟨⟨by rw [Function.update_of_ne hid]; exact he, ho, ?_⟩, ?_⟩
      · intro j hji
        by_cases hjd : j = d
        · subst hjd; rw [Function.update_self]; exact hZ i s hoc hid
        · rw [Function.update_of_ne hjd]; exact hfr j hji
      · rw [hnext, Function.update_comm hid]

/-- The steps of the train run: `d`'s moves in the window `[a, b)` are stripped, and `r` moves of
`d` (into `C 1, …, C r`) are inserted at slot `p ∈ [a, b]`; the rest slides `r` later. -/
def trO (o : ℕ → Option (Fin k × Fin m)) (d : Fin k) (C : ℕ → Fin m) (a p b r : ℕ) :
    ℕ → Option (Fin k × Fin m) := fun n =>
  if n < a then o n
  else if n < p then strip d (o n)
  else if n < p + r then some (d, C (n - p + 1))
  else if n < b + r then strip d (o (n - r))
  else o (n - r)

/-- The configurations of the train run: `d` parked on its old state `conf a d` during `[a, p]`,
running through `C 0, …, C r` at `p`, parked on `conf b d` afterwards until `b + r`. -/
def trC (conf : ℕ → Conf k m) (d : Fin k) (C : ℕ → Fin m) (a p b r : ℕ) : ℕ → Conf k m :=
  fun n =>
  if n < a then conf n
  else if n ≤ p then Function.update (conf n) d (conf a d)
  else if n ≤ p + r then Function.update (conf p) d (C (n - p))
  else if n ≤ b + r then Function.update (conf (n - r)) d (conf b d)
  else conf (n - r)

variable {d : Fin k} {C : ℕ → Fin m} {a p b r : ℕ}

lemma trC_pre (hap : a ≤ p) {n : ℕ} (hn : n ≤ a) : trC conf d C a p b r n = conf n := by
  rcases Nat.lt_or_ge n a with h | h
  · simp [trC, h]
  · have hna : n = a := by omega
    subst hna
    simp [trC, hap]

lemma trC_A {n : ℕ} (h1 : a ≤ n) (h2 : n ≤ p) :
    trC conf d C a p b r n = Function.update (conf n) d (conf a d) := by
  simp [trC, show ¬ n < a by omega, h2]

lemma trC_B (hap : a ≤ p) (hC0 : C 0 = conf a d) {n : ℕ} (h1 : p ≤ n) (h2 : n ≤ p + r) :
    trC conf d C a p b r n = Function.update (conf p) d (C (n - p)) := by
  by_cases hnp : n ≤ p
  · have hn : n = p := by omega
    subst hn
    simp [trC, show ¬ n < a by omega, hC0]
  · simp [trC, show ¬ n < a by omega, hnp, h2]

lemma trC_P (hap : a ≤ p) (hC0 : C 0 = conf a d) (hCr : C r = conf b d) {n : ℕ}
    (h1 : p + r ≤ n) (h2 : n ≤ b + r) :
    trC conf d C a p b r n = Function.update (conf (n - r)) d (conf b d) := by
  by_cases hnpr : n ≤ p + r
  · have hn : n = p + r := by omega
    subst hn
    rw [trC_B hap hC0 (by omega) le_rfl, show p + r - p = r by omega, hCr,
      show p + r - r = p by omega]
  · simp [trC, show ¬ n < a by omega, show ¬ n ≤ p by omega, hnpr, h2]

lemma trC_post (hap : a ≤ p) (hpb : p ≤ b) (hC0 : C 0 = conf a d) (hCr : C r = conf b d)
    {n : ℕ} (h1 : b + r ≤ n) : trC conf d C a p b r n = conf (n - r) := by
  by_cases hn : n ≤ b + r
  · have hn' : n = b + r := by omega
    subst hn'
    rw [trC_P hap hC0 hCr (by omega) le_rfl, show b + r - r = b by omega,
      Function.update_eq_self]
  · simp [trC, show ¬ n < a by omega, show ¬ n ≤ p by omega, show ¬ n ≤ p + r by omega, hn]

/-- **The train run.**  Let `a ≤ p ≤ b ≤ L`, and let `C 0 = conf a d`, `C r = conf b d`, with arcs
`C j → C (j+1)` of `d` whose twins are free AT `p` (no other token sits on them in `conf p`).  If no
non-`d` move of `[a, p)` enters `twin (conf a d)` and no non-`d` move of `[p, b)` enters
`twin (conf b d)`, then stripping `d`'s moves from `[a, b)` and playing `C 1, …, C r` as a train at
`p` gives a run of length `L + r`.  The intermediate states `C 1, …, C (r-1)` are occupied for one
step only: visits to their twins at any time other than `p` do not block. -/
theorem train_run (h : IsRun I conf o L) (hap : a ≤ p) (hpb : p ≤ b) (hbL : b ≤ L)
    (hC0 : C 0 = conf a d) (hCr : C r = conf b d)
    (hCe : ∀ j < r, I.edge (C j) (C (j + 1)) ∧ I.owner (C (j + 1)) = d ∧
      ∀ i, i ≠ d → I.twin (C (j + 1)) ≠ some (conf p i))
    (hpre : ∀ c, a ≤ c → c < p → ∀ i s, o c = some (i, s) → i ≠ d → I.twin s ≠ some (conf a d))
    (hpost : ∀ c, p ≤ c → c < b → ∀ i s, o c = some (i, s) → i ≠ d →
      I.twin s ≠ some (conf b d)) :
    IsRun I (trC conf d C a p b r) (trO o d C a p b r) (L + r) := by
  refine isRun_of_stepOK (fun t ht => ?_)
  by_cases h1 : t < a
  · have e1 : trO o d C a p b r t = o t := by simp [trO, h1]
    rw [e1, trC_pre hap h1.le, trC_pre hap (show t + 1 ≤ a by omega)]
    exact stepOK_of_isRun h (by omega)
  by_cases h2 : t < p
  · have e1 : trO o d C a p b r t = strip d (o t) := by simp [trO, h1, h2]
    rw [e1, trC_A (by omega) h2.le, trC_A (by omega) (show t + 1 ≤ p by omega)]
    exact strip_step h (by omega) (hpre t (by omega) h2)
  by_cases h3 : t < p + r
  · have e1 : trO o d C a p b r t = some (d, C (t - p + 1)) := by simp [trO, h1, h2, h3]
    rw [e1, trC_B hap hC0 (by omega) h3.le, trC_B hap hC0 (by omega) (show t + 1 ≤ p + r by omega),
      show t + 1 - p = t - p + 1 by omega]
    obtain ⟨he, ho, hfr⟩ := hCe (t - p) (by omega)
    refine ⟨⟨by rw [Function.update_self]; exact he, ho, fun i hi => ?_⟩, by
      rw [Function.update_idem]⟩
    rw [Function.update_of_ne hi]; exact hfr i hi
  by_cases h4 : t < b + r
  · have e1 : trO o d C a p b r t = strip d (o (t - r)) := by simp [trO, h1, h2, h3, h4]
    rw [e1, trC_P hap hC0 hCr (by omega) h4.le, trC_P hap hC0 hCr (by omega) (by omega),
      show t + 1 - r = t - r + 1 by omega]
    exact strip_step h (by omega) (hpost (t - r) (by omega) (by omega))
  · have e1 : trO o d C a p b r t = o (t - r) := by simp [trO, h1, h2, h3, h4]
    rw [e1, trC_post hap hpb hC0 hCr (by omega), trC_post hap hpb hC0 hCr (by omega),
      show t + 1 - r = t - r + 1 by omega]
    exact stepOK_of_isRun h (by omega)

/-- An injection of `[0, r)` into a finite set of size at least `r`. -/
lemma exists_inj_of_card {D : Finset ℕ} {r : ℕ} (hr : r ≤ D.card) :
    ∃ ι : ℕ → ℕ, (∀ j < r, ι j ∈ D) ∧ ∀ j₁ < r, ∀ j₂ < r, ι j₁ = ι j₂ → j₁ = j₂ := by
  obtain ⟨T, hTD, hT⟩ := Finset.exists_subset_card_eq hr
  refine ⟨fun j => if hj : j < r then T.orderEmbOfFin hT ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro j hj
    simp only [hj, dite_true]
    exact hTD (Finset.orderEmbOfFin_mem T hT _)
  · intro j₁ hj₁ j₂ hj₂ he
    simp only [hj₁, hj₂, dite_true] at he
    have := (T.orderEmbOfFin hT).injective he
    simpa using this

open Classical in
/-- The moves of `d` in `[a, b)`. -/
noncomputable def dMoves (o : ℕ → Option (Fin k × Fin m)) (d : Fin k) (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun c => ∃ s, o c = some (d, s))

/-- The train run makes no more moves than the old run, as long as the train is no longer than the
stripped moves. -/
theorem train_nMoves_le (hap : a ≤ p) (hpb : p ≤ b) (hbL : b ≤ L) (hr : r ≤ (dMoves o d a b).card) :
    nMoves (trO o d C a p b r) (L + r) ≤ nMoves o L := by
  classical
  obtain ⟨ι, hιD, hιinj⟩ := exists_inj_of_card hr
  unfold nMoves
  refine Finset.card_le_card_of_injOn
    (fun n => if p ≤ n ∧ n < p + r then ι (n - p) else if n < p then n else n - r) ?_ ?_
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨hnL, hne⟩ := hn
    by_cases hb : p ≤ n ∧ n < p + r
    · simp only [hb, and_self, ite_true]
      have := hιD (n - p) (by omega)
      simp only [dMoves, Finset.mem_filter, Finset.mem_Ico] at this
      obtain ⟨⟨-, h2⟩, s, hs⟩ := this
      exact ⟨by omega, by rw [hs]; simp⟩
    · simp only [hb, ite_false]
      by_cases hnp : n < p
      · simp only [hnp, ite_true]
        by_cases hna : n < a
        · have e1 : trO o d C a p b r n = o n := by simp [trO, hna]
          exact ⟨by omega, by rwa [e1] at hne⟩
        · have e1 : trO o d C a p b r n = strip d (o n) := by simp [trO, hna, hnp]
          rw [e1] at hne
          obtain ⟨i, s, hs, -, -⟩ := strip_ne_none hne
          exact ⟨by omega, by rw [hs]; simp⟩
      · simp only [hnp, ite_false]
        by_cases hnb : n < b + r
        · have e1 : trO o d C a p b r n = strip d (o (n - r)) := by
            simp [trO, show ¬ n < a by omega, hnp, show ¬ n < p + r by omega, hnb]
          rw [e1] at hne
          obtain ⟨i, s, hs, -, -⟩ := strip_ne_none hne
          exact ⟨by omega, by rw [hs]; simp⟩
        · have e1 : trO o d C a p b r n = o (n - r) := by
            simp [trO, show ¬ n < a by omega, hnp, show ¬ n < p + r by omega, hnb]
          exact ⟨by omega, by rwa [e1] at hne⟩
  · intro n₁ hn₁ n₂ hn₂ he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn₁ hn₂
    -- a slot outside the train that maps into `[a, b)` carries a non-`d` move there
    have hnd : ∀ n, n < L + r → trO o d C a p b r n ≠ none → ¬ (p ≤ n ∧ n < p + r) →
        ∀ c, c = (if n < p then n else n - r) → a ≤ c → c < b → ∀ s, o c ≠ some (d, s) := by
      intro n hnL hne hb c hc h1 h2 s hs
      by_cases hnp : n < p
      · simp only [hnp, ite_true] at hc
        rw [hc] at h1 h2 hs
        have e1 : trO o d C a p b r n = strip d (o n) := by simp [trO, show ¬ n < a by omega, hnp]
        rw [e1] at hne
        obtain ⟨i, s', hs', hid, -⟩ := strip_ne_none hne
        rw [hs] at hs'
        exact hid (Prod.mk.inj (Option.some.inj hs')).1.symm
      · simp only [hnp, ite_false] at hc
        rw [hc] at h1 h2 hs
        have e1 : trO o d C a p b r n = strip d (o (n - r)) := by
          simp [trO, show ¬ n < a by omega, hnp, show ¬ n < p + r by omega,
            show n < b + r by omega]
        rw [e1] at hne
        obtain ⟨i, s', hs', hid, -⟩ := strip_ne_none hne
        rw [hs] at hs'
        exact hid (Prod.mk.inj (Option.some.inj hs')).1.symm
    have hιm : ∀ j < r, a ≤ ι j ∧ ι j < b ∧ ∃ s, o (ι j) = some (d, s) := by
      intro j hj
      have := hιD j hj
      simp only [dMoves, Finset.mem_filter, Finset.mem_Ico] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    by_cases hb₁ : p ≤ n₁ ∧ n₁ < p + r
    · by_cases hb₂ : p ≤ n₂ ∧ n₂ < p + r
      · simp only [hb₁, hb₂, and_self, ite_true] at he
        have := hιinj _ (by omega) _ (by omega) he
        omega
      · simp only [hb₁, hb₂, and_self, ite_true, ite_false] at he
        obtain ⟨h1, h2, s, hs⟩ := hιm (n₁ - p) (by omega)
        exfalso
        exact hnd n₂ hn₂.1 hn₂.2 hb₂ _ rfl (by rw [← he]; exact h1) (by rw [← he]; exact h2) s
          (by rw [← he]; exact hs)
    · by_cases hb₂ : p ≤ n₂ ∧ n₂ < p + r
      · simp only [hb₁, hb₂, and_self, ite_true, ite_false] at he
        obtain ⟨h1, h2, s, hs⟩ := hιm (n₂ - p) (by omega)
        exfalso
        exact hnd n₁ hn₁.1 hn₁.2 hb₁ _ rfl (by rw [he]; exact h1) (by rw [he]; exact h2) s
          (by rw [he]; exact hs)
      · simp only [hb₁, hb₂, ite_false] at he
        split_ifs at he <;> omega

/-- **Trains in a cheapest run.**  Under the conditions of `train_run`, with a train no longer
than the stripped moves, the train run is again a cheapest run with the same ends. -/
theorem train_shortest (hsh : IsShortest I conf o L) (hap : a ≤ p) (hpb : p ≤ b) (hbL : b ≤ L)
    (hC0 : C 0 = conf a d) (hCr : C r = conf b d)
    (hCe : ∀ j < r, I.edge (C j) (C (j + 1)) ∧ I.owner (C (j + 1)) = d ∧
      ∀ i, i ≠ d → I.twin (C (j + 1)) ≠ some (conf p i))
    (hpre : ∀ c, a ≤ c → c < p → ∀ i s, o c = some (i, s) → i ≠ d → I.twin s ≠ some (conf a d))
    (hpost : ∀ c, p ≤ c → c < b → ∀ i s, o c = some (i, s) → i ≠ d →
      I.twin s ≠ some (conf b d))
    (hr : r ≤ (dMoves o d a b).card) :
    IsShortest I (trC conf d C a p b r) (trO o d C a p b r) (L + r) ∧
      trC conf d C a p b r 0 = conf 0 ∧ trC conf d C a p b r (L + r) = conf L := by
  have h0 : trC conf d C a p b r 0 = conf 0 := trC_pre hap (Nat.zero_le _)
  have hL : trC conf d C a p b r (L + r) = conf L := by
    rw [trC_post hap hpb hC0 hCr (by omega), Nat.add_sub_cancel]
  refine ⟨⟨train_run hsh.1 hap hpb hbL hC0 hCr hCe hpre hpost, fun N hN => ?_⟩, h0, hL⟩
  rw [h0, hL] at hN
  exact (train_nMoves_le hap hpb hbL hr).trans (hsh.2 N hN)

/-- In the train run the other tokens only pass through old configurations. -/
lemma trC_old (hap : a ≤ p) (hpb : p ≤ b) (hC0 : C 0 = conf a d) (hCr : C r = conf b d)
    {n : ℕ} (hn : n ≤ L + r) (hbL : b ≤ L) :
    ∃ c, c ≤ L ∧ ∀ j, j ≠ d → trC conf d C a p b r n j = conf c j := by
  by_cases h1 : n ≤ a
  · exact ⟨n, by omega, fun j _ => by rw [trC_pre hap h1]⟩
  by_cases h2 : n ≤ p
  · exact ⟨n, by omega, fun j hj => by rw [trC_A (by omega) h2, Function.update_of_ne hj]⟩
  by_cases h3 : n ≤ p + r
  · exact ⟨p, by omega, fun j hj => by rw [trC_B hap hC0 (by omega) h3, Function.update_of_ne hj]⟩
  by_cases h4 : n ≤ b + r
  · exact ⟨n - r, by omega, fun j hj => by
      rw [trC_P hap hC0 hCr (by omega) h4, Function.update_of_ne hj]⟩
  · exact ⟨n - r, by omega, fun j _ => by rw [trC_post hap hpb hC0 hCr (by omega)]⟩

/-- In the train run every move of another token is an old move of it, made from the same state. -/
lemma trO_other (hap : a ≤ p) (hpb : p ≤ b) (hbL : b ≤ L) (hC0 : C 0 = conf a d)
    (hCr : C r = conf b d) {n : ℕ} (hn : n < L + r) {j : Fin k} {s : Fin m} (hjd : j ≠ d)
    (hon : trO o d C a p b r n = some (j, s)) :
    ∃ c, c < L ∧ o c = some (j, s) ∧ trC conf d C a p b r n j = conf c j := by
  have hstrip : ∀ x : Option (Fin k × Fin m), strip d x = some (j, s) → x = some (j, s) := by
    intro x hx
    obtain ⟨i, s', hx', -, hx''⟩ := strip_ne_none (x := x) (d := d) (by rw [hx]; simp)
    rw [hx'']  at hx
    rw [hx', hx]
  by_cases h1 : n < a
  · have e1 : trO o d C a p b r n = o n := by simp [trO, h1]
    rw [e1] at hon
    exact ⟨n, by omega, hon, by rw [trC_pre hap h1.le]⟩
  by_cases h2 : n < p
  · have e1 : trO o d C a p b r n = strip d (o n) := by simp [trO, h1, h2]
    rw [e1] at hon
    exact ⟨n, by omega, hstrip _ hon, by rw [trC_A (by omega) h2.le, Function.update_of_ne hjd]⟩
  by_cases h3 : n < p + r
  · have e1 : trO o d C a p b r n = some (d, C (n - p + 1)) := by simp [trO, h1, h2, h3]
    rw [e1] at hon
    exact absurd (Prod.mk.inj (Option.some.inj hon)).1 (Ne.symm hjd)
  by_cases h4 : n < b + r
  · have e1 : trO o d C a p b r n = strip d (o (n - r)) := by simp [trO, h1, h2, h3, h4]
    rw [e1] at hon
    exact ⟨n - r, by omega, hstrip _ hon, by
      rw [trC_P hap hC0 hCr (by omega) h4.le, Function.update_of_ne hjd]⟩
  · have e1 : trO o d C a p b r n = o (n - r) := by simp [trO, h1, h2, h3, h4]
    rw [e1] at hon
    exact ⟨n - r, by omega, hon, by rw [trC_post hap hpb hC0 hCr (by omega)]⟩

end Train

/-! ### The lap principle for cyclic drivers -/

section Lap

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
lemma dMoves_card_succ {d : Fin k} {a c : ℕ} (hac : a ≤ c) :
    (dMoves o d a (c + 1)).card =
      (dMoves o d a c).card + (if ∃ s, o c = some (d, s) then 1 else 0) := by
  unfold dMoves
  rw [← Nat.succ_eq_add_one, Nat.Ico_succ_right_eq_insert_Ico hac, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/-- **A functional walk iterates its successor map.**  If every move of `d` goes to `succ` of its
current state, then after `n` moves from `a` the token sits on `succ^[n]` of its state at `a`. -/
theorem walk_iter (h : IsRun I conf o L) {d : Fin k} {succ : Fin m → Fin m}
    (hwalk : ∀ t < L, ∀ s, o t = some (d, s) → s = succ (conf t d)) {a c : ℕ} (hac : a ≤ c)
    (hcL : c ≤ L) : conf c d = succ^[(dMoves o d a c).card] (conf a d) := by
  classical
  induction c, hac using Nat.le_induction with
  | base => simp [dMoves]
  | succ c hac ih =>
    rw [dMoves_card_succ hac]
    by_cases hc : ∃ s, o c = some (d, s)
    · obtain ⟨s, hs⟩ := hc
      have e1 : (if ∃ s, o c = some (d, s) then 1 else 0) = 1 := by simp [hs]
      rw [e1, Function.iterate_succ_apply', ← ih (by omega), conf_after_move h (by omega) hs]
      exact hwalk c (by omega) s hs
    · have e1 : (if ∃ s, o c = some (d, s) then 1 else 0) = 0 := by simp only [hc]; rfl
      push Not at hc
      rw [e1, Nat.add_zero, run_other h (by omega) hc]
      exact ih (by omega)

/-- A cyclic driver: every move of `d` goes to `succ d` of its current state, the cycle through
`R d` consists of arcs of `d`, and `d` is at rest (`R d`) at both ends of the run. -/
structure CycDriver (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (succ : Fin k → Fin m → Fin m) (R : Fin k → Fin m) (d : Fin k) : Prop where
  walk : ∀ t < L, ∀ s, o t = some (d, s) → s = succ d (conf t d)
  cyc : ∀ j, I.edge ((succ d)^[j] (R d)) ((succ d)^[j + 1] (R d)) ∧
    I.owner ((succ d)^[j + 1] (R d)) = d
  start : conf 0 d = R d
  stop : conf L d = R d

/-- Nobody but `d` sits, in `c`, on the twin of a state of `d`'s cycle. -/
def Free (I : Inst k m) (succ : Fin k → Fin m → Fin m) (R : Fin k → Fin m) (c : Conf k m)
    (d : Fin k) : Prop :=
  ∀ j i, i ≠ d → I.twin ((succ d)^[j] (R d)) ≠ some (c i)

/-- **The lap principle (general laps, formal).**  Let `d` be a cyclic driver (any directed-cycle
lap through its rest state `R`, any length) in a cheapest run, and let `τ ≤ L`.  If at `τ` no other
token sits on the twin of a state of `d`'s cycle, then another cheapest run with the same ends passes
through `update (conf τ) d R` — every other token as at `τ`, `d` at rest.  Proof: let `d` be in the
lap `[e, b)` around `τ`.  If the owner of `twin R` has already entered it during the lap, the REST of
the lap is played as a train at `τ` (by the return property that owner does not come back before
`d` does); otherwise the PREFIX of the lap is stripped (`d` waits on `R`) and played as a train at
`τ`.  In the new run the other tokens make the same moves from the same states and pass only through
old configurations. -/
theorem cyc_off (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {succ : Fin k → Fin m → Fin m}
    {R : Fin k → Fin m} {d : Fin k} (hd : CycDriver I conf o L succ R d) {τ : ℕ} (hτL : τ ≤ L)
    (hfree : Free I succ R (conf τ) d) :
    ∃ conf' o' L' τ', IsShortest I conf' o' L' ∧ conf' 0 = conf 0 ∧ conf' L' = conf L ∧
      τ' ≤ L' ∧ conf' τ' = Function.update (conf τ) d (R d) ∧
      (∀ n, n ≤ L' → ∃ c, c ≤ L ∧ ∀ j, j ≠ d → conf' n j = conf c j) ∧
      (∀ n, n < L' → ∀ j s, j ≠ d → o' n = some (j, s) →
        ∃ c, c < L ∧ o c = some (j, s) ∧ conf' n j = conf c j) := by
  classical
  obtain ⟨hwalk, hcyc, h0, hL⟩ := hd
  set f := succ d with hf
  -- the last rest before `τ`
  have hexE : ∃ n, n ≤ τ ∧ conf (τ - n) d = R d := ⟨τ, le_rfl, by rw [Nat.sub_self, h0]⟩
  set n₀ := Nat.find hexE with hn₀
  obtain ⟨hn₀τ, hn₀R⟩ := Nat.find_spec hexE
  set e := τ - n₀ with he
  have heτ : e ≤ τ := by omega
  have hE : ∀ c, e < c → c ≤ τ → conf c d ≠ R d := by
    intro c h1 h2 hc
    have := Nat.find_min hexE (show τ - c < n₀ by omega)
    exact this ⟨by omega, by rw [show τ - (τ - c) = c by omega]; exact hc⟩
  -- the first rest after `τ`
  have hexB : ∃ n, τ + n ≤ L ∧ conf (τ + n) d = R d :=
    ⟨L - τ, by omega, by rw [show τ + (L - τ) = L by omega, hL]⟩
  set n₁ := Nat.find hexB with hn₁
  obtain ⟨hn₁L, hn₁R⟩ := Nat.find_spec hexB
  set b := τ + n₁ with hb
  have hB : ∀ c, τ ≤ c → c < b → conf c d ≠ R d := by
    intro c h1 h2 hc
    have := Nat.find_min hexB (show c - τ < n₁ by omega)
    exact this ⟨by omega, by rw [show τ + (c - τ) = c by omega]; exact hc⟩
  -- `d`'s state at `τ` lies on the cycle
  obtain ⟨q, hq⟩ : ∃ q, conf τ d = f^[q] (R d) :=
    ⟨_, by rw [walk_iter hsh.1 hwalk (Nat.zero_le τ) hτL, h0]⟩
  by_cases hev : ∃ c, e ≤ c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ i ≠ d ∧ I.twin s = some (R d)
  · -- the eviction has happened: play the rest of the lap at `τ`
    obtain ⟨c₀, hc0, hc0τ, i₀, s₀, ho0, hi0, ht0⟩ := hev
    have hτR : conf τ d ≠ R d := hE τ (by omega) le_rfl
    have hbτ : τ < b := by
      rcases Nat.lt_or_ge τ b with h | h
      · exact h
      · exfalso; apply hτR; have : b = τ := by omega
        rw [← this]; exact hn₁R
    have hob : o (b - 1) = some (d, R d) := by
      have hne : conf (b - 1 + 1) d ≠ conf (b - 1) d := by
        rw [show b - 1 + 1 = b by omega, hn₁R]
        exact fun h' => hB (b - 1) (by omega) (by omega) h'.symm
      have := step_change hsh.1 (by omega) hne
      rwa [show b - 1 + 1 = b by omega, hn₁R] at this
    have hown : I.owner (R d) = d := owner_mover hsh.1 (by omega) hob
    have hoe : ∃ s, o e = some (d, s) := by
      have hne : conf (e + 1) d ≠ conf e d := by
        rw [hn₀R]; exact hE (e + 1) (by omega) (by omega)
      exact ⟨_, step_change hsh.1 (by omega) hne⟩
    have hc0e : e < c₀ := by
      rcases Nat.eq_or_lt_of_le hc0 with h | h
      · exfalso
        obtain ⟨s, hs⟩ := hoe
        rw [← h, hs] at ho0
        exact hi0 (Prod.mk.inj (Option.some.inj ho0)).1.symm
      · exact h
    set r := (dMoves o d τ b).card with hr
    set C : ℕ → Fin m := fun j => f^[j] (conf τ d) with hC
    have hC0 : C 0 = conf τ d := rfl
    have hCr : C r = conf b d := (walk_iter hsh.1 hwalk (le_of_lt hbτ) hn₁L).symm
    have hCj : ∀ j, C j = f^[j + q] (R d) := by
      intro j; simp only [hC, hq, Function.iterate_add_apply]
    obtain ⟨hsh', h0', hL'⟩ := train_shortest (C := C) (a := τ) (p := τ) (b := b) (r := r) hsh
      le_rfl hbτ.le hn₁L hC0 hCr
      (by
        intro j _
        rw [hCj, hCj, show j + 1 + q = j + q + 1 by omega]
        obtain ⟨he', ho'⟩ := hcyc (j + q)
        exact ⟨he', ho', fun i hi => hfree (j + q + 1) i hi⟩)
      (fun c h1 h2 => absurd h2 (by omega))
      (by
        intro c h1 h2 i s hos hid hts
        rw [hn₁R] at hts
        have hcb : c < b - 1 := by
          rcases Nat.lt_or_ge c (b - 1) with h | h
          · exact h
          · exfalso
            have : c = b - 1 := by omega
            rw [this, hob] at hos
            exact hid (Prod.mk.inj (Option.some.inj hos)).1.symm
        exact twin_entry_once hI hsh (e := e) (l := b - 1) (by omega) hown
          (fun c' h1' h2' hc' => by
            have hcR := conf_after_move hsh.1 (show c' < L by omega) hc'
            by_cases hc'τ : c' + 1 ≤ τ
            · exact hE (c' + 1) (by omega) hc'τ hcR
            · exact hB (c' + 1) (by omega) (by omega) hcR)
          hc0e (show c₀ < c by omega) hcb ho0 hos ht0 hts)
      le_rfl
    refine ⟨_, _, L + r, τ + r, hsh', h0', hL', by omega, ?_,
      fun n hn => trC_old le_rfl hbτ.le hC0 hCr hn hn₁L,
      fun n hn j s hj hon => trO_other le_rfl hbτ.le hn₁L hC0 hCr hn hj hon⟩
    rw [trC_B le_rfl hC0 (n := τ + r) (by omega) le_rfl, show τ + r - τ = r by omega, hCr, hn₁R]
  · -- no eviction yet: let `d` wait on `R` and play the prefix of the lap at `τ`
    push Not at hev
    set r := (dMoves o d e τ).card with hr
    set C : ℕ → Fin m := fun j => f^[j] (R d) with hC
    have hC0 : C 0 = conf e d := by rw [hn₀R]; rfl
    have hCr : C r = conf τ d := by
      rw [walk_iter hsh.1 hwalk heτ hτL, hn₀R]
    obtain ⟨hsh', h0', hL'⟩ := train_shortest (C := C) (a := e) (p := τ) (b := τ) (r := r) hsh
      heτ le_rfl hτL hC0 hCr
      (by
        intro j _
        obtain ⟨he', ho'⟩ := hcyc j
        exact ⟨he', ho', fun i hi => hfree (j + 1) i hi⟩)
      (by
        intro c h1 h2 i s hos hid
        rw [hn₀R]
        exact hev c h1 h2 i s hos hid)
      (fun c h1 h2 => absurd h2 (by omega))
      le_rfl
    refine ⟨_, _, L + r, τ, hsh', h0', hL', by omega, ?_,
      fun n hn => trC_old heτ le_rfl hC0 hCr hn hτL,
      fun n hn j s hj hon => trO_other heτ le_rfl hτL hC0 hCr hn hj hon⟩
    rw [trC_A heτ le_rfl, hn₀R]

/-- **The walk of a token in a window, as a sequence.**  For any token `d` and window `[a, b]`
there is a sequence `C 0 = conf a d, …, C r = conf b d` (`r` = number of `d`-moves in `[a, b)`) of
arcs of `d`, each `C j` (`j ≥ 1`) the target of a `d`-move of `[a, b)`. -/
theorem walk_seq (h : IsRun I conf o L) (d : Fin k) {a : ℕ} :
    ∀ b, a ≤ b → b ≤ L → ∃ C : ℕ → Fin m, C 0 = conf a d ∧ C (dMoves o d a b).card = conf b d ∧
      (∀ j < (dMoves o d a b).card, I.edge (C j) (C (j + 1)) ∧ I.owner (C (j + 1)) = d) ∧
      ∀ j, 1 ≤ j → j ≤ (dMoves o d a b).card → ∃ c, a ≤ c ∧ c < b ∧ o c = some (d, C j) := by
  classical
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact fun _ => ⟨fun _ => conf a d, rfl, by simp, fun j hj => by
      simp [dMoves] at hj, fun j h1 h2 => by simp [dMoves] at h2; omega⟩
  | succ b hab ih =>
    intro hbL
    obtain ⟨C, hC0, hCr, hCe, hCt⟩ := ih (by omega)
    rw [dMoves_card_succ hab]
    by_cases hmv : ∃ s, o b = some (d, s)
    · obtain ⟨s, hs⟩ := hmv
      have e1 : (if ∃ s, o b = some (d, s) then 1 else 0) = 1 := by simp [hs]
      rw [e1]
      set r := (dMoves o d a b).card
      have hstep : I.edge (conf b d) s ∧ I.owner s = d := by
        have := h b (by omega)
        rw [hs] at this
        exact ⟨this.1.1, this.1.2.1⟩
      refine ⟨fun j => if j ≤ r then C j else s, by simp [hC0], ?_, ?_, ?_⟩
      · simp only [show ¬ r + 1 ≤ r by omega, ite_false]
        exact (conf_after_move h (by omega) hs).symm
      · intro j hj
        by_cases hjr : j + 1 ≤ r
        · simp only [hjr, show j ≤ r by omega, ite_true]; exact hCe j (by omega)
        · have hj' : j = r := by omega
          subst hj'
          simp only [le_refl, ite_true, hjr, ite_false]
          rw [hCr]
          exact ⟨hstep.1, hstep.2⟩
      · intro j h1 h2
        by_cases hjr : j ≤ r
        · obtain ⟨c, hc1, hc2, hc⟩ := hCt j h1 hjr
          exact ⟨c, hc1, by omega, by simp only [hjr, ite_true]; exact hc⟩
        · exact ⟨b, hab, by omega, by simp only [hjr, ite_false]; exact hs⟩
    · have e1 : (if ∃ s, o b = some (d, s) then 1 else 0) = 0 := by simp only [hmv]; rfl
      rw [e1, Nat.add_zero]
      push Not at hmv
      refine ⟨C, hC0, by rw [hCr, run_other h (by omega) hmv], hCe, fun j h1 h2 => ?_⟩
      obtain ⟨c, hc1, hc2, hc⟩ := hCt j h1 h2
      exact ⟨c, hc1, by omega, hc⟩

/-- **The lap principle for ANY token and ANY excursion (task (i), general form).**  In a cheapest
run let `d` sit on `R` at `e` and at `b`, and not in between (an excursion from `R`; `d` may be a
hub, its walk need not be functional), and let `e ≤ τ ≤ b`.  If at `τ` no other token sits on the
twin of a state that `d` enters during `[e, b)`, then another cheapest run with the same ends passes
through `update (conf τ) d R`, and in it every other token makes the same moves from the same
states.  So every token, in every excursion, is held at a moment only by a token sitting AT THAT
MOMENT on the twin of a state of that excursion (rest of it if `twin R` was already entered during
the excursion, prefix of it otherwise). -/
theorem exc_off (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R : Fin m}
    {e b τ : ℕ} (heτ : e ≤ τ) (hτb : τ ≤ b) (hbL : b ≤ L) (he : conf e d = R) (hb : conf b d = R)
    (hexc : ∀ c, e < c → c < b → conf c d ≠ R)
    (hfree : ∀ c, e ≤ c → c < b → ∀ s, o c = some (d, s) → ∀ i, i ≠ d →
      I.twin s ≠ some (conf τ i)) :
    ∃ conf' o' L' τ', IsShortest I conf' o' L' ∧ conf' 0 = conf 0 ∧ conf' L' = conf L ∧
      τ' ≤ L' ∧ conf' τ' = Function.update (conf τ) d R ∧
      (∀ n, n ≤ L' → ∃ c, c ≤ L ∧ ∀ j, j ≠ d → conf' n j = conf c j) ∧
      (∀ n, n < L' → ∀ j s, j ≠ d → o' n = some (j, s) →
        ∃ c, c < L ∧ o c = some (j, s) ∧ conf' n j = conf c j) := by
  classical
  by_cases hev : ∃ c, e ≤ c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ i ≠ d ∧ I.twin s = some R
  · -- the eviction has happened: play the rest of the excursion at `τ`
    obtain ⟨c₀, hc0, hc0τ, i₀, s₀, ho0, hi0, ht0⟩ := hev
    obtain ⟨C, hC0, hCr, hCe, hCt⟩ := walk_seq hsh.1 d b hτb hbL
    obtain ⟨hsh', h0', hL'⟩ := train_shortest (C := C) (a := τ) (p := τ) (b := b)
      (r := (dMoves o d τ b).card) hsh le_rfl hτb hbL hC0 hCr
      (by
        intro j hj
        obtain ⟨he', ho'⟩ := hCe j hj
        obtain ⟨c, hc1, hc2, hc⟩ := hCt (j + 1) (by omega) (by omega)
        exact ⟨he', ho', fun i hi => hfree c (by omega) hc2 _ hc i hi⟩)
      (fun c h1 h2 => absurd h2 (by omega))
      (by
        intro c h1 h2 i s hos hid hts
        rw [hb] at hts
        have hb2 : e + 2 ≤ b := by omega
        have hob : o (b - 1) = some (d, R) := by
          have hne : conf (b - 1 + 1) d ≠ conf (b - 1) d := by
            rw [show b - 1 + 1 = b by omega, hb]
            exact fun h' => hexc (b - 1) (by omega) (by omega) h'.symm
          have := step_change hsh.1 (by omega) hne
          rwa [show b - 1 + 1 = b by omega, hb] at this
        have hown : I.owner R = d := owner_mover hsh.1 (by omega) hob
        have hoe : ∃ s, o e = some (d, s) := by
          have hne : conf (e + 1) d ≠ conf e d := by
            rw [he]; exact hexc (e + 1) (by omega) (by omega)
          exact ⟨_, step_change hsh.1 (by omega) hne⟩
        have hc0e : e < c₀ := by
          rcases Nat.eq_or_lt_of_le hc0 with h | h
          · exfalso
            obtain ⟨s, hs⟩ := hoe
            rw [← h, hs] at ho0
            exact hi0 (Prod.mk.inj (Option.some.inj ho0)).1.symm
          · exact h
        have hcb : c < b - 1 := by
          rcases Nat.lt_or_ge c (b - 1) with h | h
          · exact h
          · exfalso
            have : c = b - 1 := by omega
            rw [this, hob] at hos
            exact hid (Prod.mk.inj (Option.some.inj hos)).1.symm
        exact twin_entry_once hI hsh (e := e) (l := b - 1) (by omega) hown
          (fun c' h1' h2' hc' => hexc (c' + 1) (by omega) (by omega)
            (conf_after_move hsh.1 (show c' < L by omega) hc'))
          hc0e (show c₀ < c by omega) hcb ho0 hos ht0 hts)
      le_rfl
    refine ⟨_, _, L + (dMoves o d τ b).card, τ + (dMoves o d τ b).card, hsh', h0', hL', by omega,
      ?_, fun n hn => trC_old le_rfl hτb hC0 hCr hn hbL,
      fun n hn j s hj hon => trO_other le_rfl hτb hbL hC0 hCr hn hj hon⟩
    rw [trC_B le_rfl hC0 (n := τ + (dMoves o d τ b).card) (by omega) le_rfl,
      show τ + (dMoves o d τ b).card - τ = (dMoves o d τ b).card by omega, hCr, hb]
  · -- no eviction yet: let `d` wait on `R` and play the prefix of the excursion at `τ`
    push Not at hev
    obtain ⟨C, hC0, hCr, hCe, hCt⟩ := walk_seq hsh.1 d τ heτ (by omega)
    obtain ⟨hsh', h0', hL'⟩ := train_shortest (C := C) (a := e) (p := τ) (b := τ)
      (r := (dMoves o d e τ).card) hsh heτ le_rfl (by omega) hC0 hCr
      (by
        intro j hj
        obtain ⟨he', ho'⟩ := hCe j hj
        obtain ⟨c, hc1, hc2, hc⟩ := hCt (j + 1) (by omega) (by omega)
        exact ⟨he', ho', fun i hi => hfree c hc1 (by omega) _ hc i hi⟩)
      (by
        intro c h1 h2 i s hos hid
        rw [he]
        exact hev c h1 h2 i s hos hid)
      (fun c h1 h2 => absurd h2 (by omega))
      le_rfl
    refine ⟨_, _, L + (dMoves o d e τ).card, τ, hsh', h0', hL', by omega, ?_,
      fun n hn => trC_old heτ le_rfl hC0 hCr hn (by omega),
      fun n hn j s hj hon => trO_other heτ le_rfl (by omega) hC0 hCr hn hj hon⟩
    rw [trC_A heτ le_rfl, he]

end Lap

/-! ### The hold graph of several cyclic drivers -/

section HoldGraph

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {succ : Fin k → Fin m → Fin m} {R : Fin k → Fin m}

/-- Token `x` holds driver `d` in `c`: it sits on the twin of a state of `d`'s cycle. -/
def Holds (I : Inst k m) (succ : Fin k → Fin m → Fin m) (R : Fin k → Fin m) (c : Conf k m)
    (x d : Fin k) : Prop :=
  ∃ j, I.twin ((succ d)^[j] (R d)) = some (c x)

/-- The configuration `c` with the drivers of `Ds` put to rest, in order. -/
def restAll (R : Fin k → Fin m) : Conf k m → List (Fin k) → Conf k m
  | c, [] => c
  | c, d :: Ds => restAll R (Function.update c d (R d)) Ds

/-- An elimination order at `c`: each driver is free once the earlier ones are at rest. -/
def ElimOrder (I : Inst k m) (succ : Fin k → Fin m → Fin m) (R : Fin k → Fin m) :
    Conf k m → List (Fin k) → Prop
  | _, [] => True
  | c, d :: Ds => Free I succ R c d ∧ ElimOrder I succ R (Function.update c d (R d)) Ds

lemma restAll_not_mem {x : Fin k} : ∀ (Ds : List (Fin k)) (c : Conf k m), x ∉ Ds →
    restAll R c Ds x = c x
  | [], _, _ => rfl
  | d :: Ds, c, hx => by
    simp only [List.mem_cons, not_or] at hx
    rw [restAll, restAll_not_mem Ds _ hx.2, Function.update_of_ne hx.1]

lemma restAll_mem {x : Fin k} : ∀ (Ds : List (Fin k)) (c : Conf k m), x ∈ Ds →
    restAll R c Ds x = R x
  | [], _, hx => absurd hx (List.not_mem_nil)
  | d :: Ds, c, hx => by
    rw [restAll]
    by_cases hxD : x ∈ Ds
    · exact restAll_mem Ds _ hxD
    · rw [restAll_not_mem Ds _ hxD]
      rcases List.mem_cons.1 hx with h | h
      · subst h; rw [Function.update_self]
      · exact absurd h hxD

/-- A cyclic driver stays a cyclic driver in a run with the same ends in which its moves are old
moves made from the same states. -/
lemma cycDriver_transfer {e d : Fin k} (hd : CycDriver I conf o L succ R e) (hed : e ≠ d)
    {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ}
    (h0 : conf' 0 = conf 0) (hL : conf' L' = conf L)
    (hmv : ∀ n, n < L' → ∀ j s, j ≠ d → o' n = some (j, s) →
      ∃ c, c < L ∧ o c = some (j, s) ∧ conf' n j = conf c j) :
    CycDriver I conf' o' L' succ R e := by
  refine ⟨fun n hn s hs => ?_, hd.cyc, by rw [h0]; exact hd.start, by rw [hL]; exact hd.stop⟩
  obtain ⟨c, hc, hoc, hce⟩ := hmv n hn e s hed hs
  rw [hce]; exact hd.walk c hc s hoc

/-- **Elimination orders re-time all drivers at once.**  If the drivers of a duplicate-free list
`Ds` admit, at `τ`, an elimination order (each is free once the earlier ones are at rest), then
another cheapest run with the same ends passes through the configuration of `τ` with ALL drivers of
`Ds` at rest. -/
theorem elim_rest (hI : I.SymmTwin) : ∀ (Ds : List (Fin k)) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L τ : ℕ}, Ds.Nodup → IsShortest I conf o L → τ ≤ L →
    (∀ d ∈ Ds, CycDriver I conf o L succ R d) → ElimOrder I succ R (conf τ) Ds →
    ∃ conf' o' L' τ', IsShortest I conf' o' L' ∧ conf' 0 = conf 0 ∧ conf' L' = conf L ∧
      τ' ≤ L' ∧ conf' τ' = restAll R (conf τ) Ds
  | [], conf, o, L, τ, _, hsh, hτL, _, _ => ⟨conf, o, L, τ, hsh, rfl, rfl, hτL, rfl⟩
  | d :: Ds, conf, o, L, τ, hnd, hsh, hτL, hDs, hel => by
    obtain ⟨hdD, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hfree, hel'⟩ := hel
    obtain ⟨c₁, o₁, L₁, τ₁, hsh₁, h0₁, hL₁, hτ₁, hc₁, -, hmv₁⟩ :=
      cyc_off hI hsh (hDs d List.mem_cons_self) hτL hfree
    obtain ⟨c₂, o₂, L₂, τ₂, hsh₂, h0₂, hL₂, hτ₂, hc₂⟩ :=
      elim_rest hI Ds hnd' hsh₁ hτ₁
        (fun e he => cycDriver_transfer (hDs e (List.mem_cons_of_mem d he))
          (fun h' => hdD (by rw [← h']; exact he)) h0₁ hL₁ hmv₁)
        (by rw [hc₁]; exact hel')
    exact ⟨c₂, o₂, L₂, τ₂, hsh₂, by rw [h0₂, h0₁], by rw [hL₂, hL₁], hτ₂, by rw [hc₂, hc₁]; rfl⟩

/-- **Hold-graph cover.**  If in EVERY cheapest run with the same ends the drivers of `Ds` are never
all at rest at a moment of class `Q` (blind to them), then at every `Q`-moment of the run NO order
of `Ds` is an elimination order. -/
theorem elim_cover (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {Ds : List (Fin k)}
    (hnd : Ds.Nodup) (hDs : ∀ d ∈ Ds, CycDriver I conf o L succ R d) (Q : Conf k m → Prop)
    (hQ : ∀ c, Q c → Q (restAll R c Ds))
    (hcert : ∀ conf' o' L', IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf L →
      ∀ c, c ≤ L' → Q (conf' c) → ∃ d ∈ Ds, conf' c d ≠ R d)
    {τ : ℕ} (hτL : τ ≤ L) (hQτ : Q (conf τ)) : ¬ ElimOrder I succ R (conf τ) Ds := by
  intro hel
  obtain ⟨conf', o', L', τ', hsh', h0, hL, hτ', hc⟩ := elim_rest hI Ds hnd hsh hτL hDs hel
  obtain ⟨d, hd, hne⟩ := hcert conf' o' L' hsh' h0 hL τ' hτ' (by rw [hc]; exact hQ _ hQτ)
  rw [hc, restAll_mem Ds _ hd] at hne
  exact hne rfl

/-- Greedy elimination: if no driver of the set `Ds` is held by a non-driver at `τ`, no driver's
rest state is twinned to another driver's cycle, and no nonempty subset of drivers is closed under
holds (every member held by another member), then `S` (with the drivers outside `S` at rest) has an
elimination order. -/
lemma greedy_elim {Ds : Finset (Fin k)} {c₀ : Conf k m}
    (hout : ∀ d ∈ Ds, ∀ x, x ∉ Ds → ¬ Holds I succ R c₀ x d)
    (hRR : ∀ d ∈ Ds, ∀ d' ∈ Ds, d ≠ d' → ∀ j, I.twin ((succ d)^[j] (R d)) ≠ some (R d'))
    (hcyc : ∀ S ⊆ Ds, S.Nonempty → ∃ d ∈ S, ∀ x ∈ S, x ≠ d → ¬ Holds I succ R c₀ x d) :
    ∀ (n : ℕ) (S : Finset (Fin k)), S.card = n → S ⊆ Ds → ∀ c : Conf k m,
      (∀ x, (x ∈ S ∨ x ∉ Ds) → c x = c₀ x) → (∀ x ∈ Ds, x ∉ S → c x = R x) →
      ∃ l : List (Fin k), l.Nodup ∧ (∀ d ∈ l, d ∈ S) ∧ ElimOrder I succ R c l ∧
        ∀ d ∈ Ds, restAll R c l d = R d := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS hSD c _ hrest
    have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
    refine ⟨[], List.nodup_nil, fun d hd => absurd hd List.not_mem_nil, trivial, fun d hd => ?_⟩
    exact hrest d hd (by rw [hS0]; exact Finset.notMem_empty d)
  | succ n ih =>
    intro S hS hSD c hsame hrest
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨d, hdS, hd⟩ := hcyc S hSD hne
    have hfree : Free I succ R c d := by
      intro j i hid htw
      by_cases hiS : i ∈ S
      · exact hd i hiS hid ⟨j, by rw [htw, hsame i (Or.inl hiS)]⟩
      · by_cases hiD : i ∈ Ds
        · exact hRR d (hSD hdS) i hiD (Ne.symm hid) j (by rw [htw, hrest i hiD hiS])
        · exact hout d (hSD hdS) i hiD ⟨j, by rw [htw, hsame i (Or.inr hiD)]⟩
    obtain ⟨l, hlnd, hlS, hel, hall⟩ := ih (S.erase d) (by rw [Finset.card_erase_of_mem hdS]; omega)
      ((Finset.erase_subset d S).trans hSD) (Function.update c d (R d))
      (by
        intro x hx
        have hxd : x ≠ d := by
          rcases hx with hx | hx
          · exact Finset.ne_of_mem_erase hx
          · exact fun h => hx (h ▸ hSD hdS)
        rw [Function.update_of_ne hxd]
        exact hsame x (by
          rcases hx with hx | hx
          · exact Or.inl (Finset.mem_of_mem_erase hx)
          · exact Or.inr hx))
      (by
        intro x hxD hxS
        by_cases hxd : x = d
        · subst hxd; rw [Function.update_self]
        · rw [Function.update_of_ne hxd]
          exact hrest x hxD (fun h => hxS (Finset.mem_erase.2 ⟨hxd, h⟩)))
    refine ⟨d :: l, List.nodup_cons.2 ⟨fun h => ?_, hlnd⟩, fun x hx => ?_, ⟨hfree, hel⟩, hall⟩
    · exact (Finset.notMem_erase d S) (hlS d h)
    · rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact hdS
      · exact Finset.mem_of_mem_erase (hlS x h)

/-- **The hold graph at a moment (task (ii), general form).**  Let `Ds` be a set of cyclic drivers
whose rest states are never twinned to another driver's cycle, and suppose that in every cheapest run
with the same ends the drivers are never all at rest at a moment of class `Q` (blind to them).  Then
at every `Q`-moment `τ` of the run, either some driver is held by a NON-driver (a token outside `Ds`
sits on the twin of a state of its cycle), or there is a HOLD CYCLE: a nonempty set of drivers each
of which is held by another member.  (Holds are instantaneous: everything is evaluated at `τ`.) -/
theorem hold_cycle (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {Ds : Finset (Fin k)}
    (hDs : ∀ d ∈ Ds, CycDriver I conf o L succ R d)
    (hRR : ∀ d ∈ Ds, ∀ d' ∈ Ds, d ≠ d' → ∀ j, I.twin ((succ d)^[j] (R d)) ≠ some (R d'))
    (Q : Conf k m → Prop) (hQ : ∀ c c', Q c → (∀ x, x ∉ Ds → c' x = c x) → Q c')
    (hcert : ∀ conf' o' L', IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf L →
      ∀ c, c ≤ L' → Q (conf' c) → ∃ d ∈ Ds, conf' c d ≠ R d)
    {τ : ℕ} (hτL : τ ≤ L) (hQτ : Q (conf τ)) :
    (∃ d ∈ Ds, ∃ x, x ∉ Ds ∧ Holds I succ R (conf τ) x d) ∨
      (∃ S ⊆ Ds, S.Nonempty ∧ ∀ d ∈ S, ∃ x ∈ S, x ≠ d ∧ Holds I succ R (conf τ) x d) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hout, hcyc⟩ := hno
  obtain ⟨l, hlnd, hlD, hel, hall⟩ := greedy_elim (c₀ := conf τ) hout hRR
    (fun S hS hne => by
      by_contra h
      push Not at h
      obtain ⟨d, hd, hnh⟩ := hcyc S hS hne
      obtain ⟨x, hx, hxd, hh⟩ := h d hd
      exact hnh x hx hxd hh)
    Ds.card Ds rfl le_rfl (conf τ) (fun _ _ => rfl) (fun x hx hx' => absurd hx hx')
  obtain ⟨conf', o', L', τ', hsh', h0, hL, hτ', hc⟩ :=
    elim_rest hI l hlnd hsh hτL (fun d hd => hDs d (hlD d hd)) hel
  obtain ⟨d, hd, hne⟩ := hcert conf' o' L' hsh' h0 hL τ' hτ' (by
    rw [hc]
    exact hQ _ _ hQτ (fun x hx => restAll_not_mem l _ (fun h => hx (hlD x h))))
  rw [hc, hall d hd] at hne
  exact hne rfl

end HoldGraph

/-! ### Hold-and-pin fixed points do not recur -/

section Fixed

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A mutual hold-and-pin does not recur (task (ii), formal).**  Let `g` sit on `a` and `d` on
`b`, where the twin of `a` is owned by `d` (`g` HOLDS `d`: it occupies the twin of a state of `d`)
and the twin of `b` is owned by `g` (`d` PINS `g`).  In a cheapest run this pair configuration
occurs at most once: between two occurrences neither token moves (the pair is closed; delete the
window, `closed_no_repeat`).  So a lower token cannot hold its own driver while being pinned by it
at a RECURRING moment. -/
theorem mutual_once (hsh : IsShortest I conf o L) (hI : I.SymmTwin) {g d : Fin k} {a b a' b' : Fin m}
    (hta : I.twin a = some a') (hoa : I.owner a' = d) (htb : I.twin b = some b')
    (hob : I.owner b' = g) {T₀ T₁ : ℕ} (hT₁ : T₁ ≤ L) (hg₀ : conf T₀ g = a) (hd₀ : conf T₀ d = b)
    (hg₁ : conf T₁ g = a) (hd₁ : conf T₁ d = b) {t₀ : ℕ} (h₁ : T₀ ≤ t₀) (h₂ : t₀ < T₁)
    {i₀ : Fin k} {s₀ : Fin m} (hot : o t₀ = some (i₀, s₀)) (hi₀ : i₀ = g ∨ i₀ = d) : False := by
  classical
  refine closed_no_repeat hsh {g, d} hT₁ (fun z hz => ?_) (fun z hz s hs => ?_) h₁ h₂ hot
    (by rcases hi₀ with h | h <;> simp [h])
  · rcases Finset.mem_insert.1 hz with h | h
    · rw [h, hg₀, hg₁]
    · rw [Finset.mem_singleton.1 h, hd₀, hd₁]
  · rcases Finset.mem_insert.1 hz with h | h
    · rw [h, hg₀] at hs
      have := hI _ _ hs
      rw [hta] at this
      rw [← Option.some.inj this, hoa]; simp
    · rw [Finset.mem_singleton.1 h, hd₀] at hs
      have := hI _ _ hs
      rw [htb] at this
      rw [← Option.some.inj this, hob]; simp

/-- **The hub/switch gear is not periodic.**  With the tooth locks `y₁ ~ Y₁`, `y₂ ~ Y₂` (owners `z`
and the tooth token `u`), the moment of the pin `(P', y₂, X)` has `z` on `y₂` (holding `u`, whose lap
continues to `Y₂`) and `u` on `Y₁` (pinning `z` off `y₁`).  This pair configuration occurs at most
once in a cheapest run: the gear of UB-37/38/39 cannot repeat its period, whatever drives `t, t'`,
`u`, and whatever holds them (relays, triangles, self-locking from below). -/
theorem hub_pin_once (hsh : IsShortest I conf o L) (hI : I.SymmTwin) {z u : Fin k}
    {y₁ y₂ Y₁ Y₂ : Fin m} (tY₁ : I.twin Y₁ = some y₁) (oy₁ : I.owner y₁ = z)
    (ty₂ : I.twin y₂ = some Y₂) (oY₂ : I.owner Y₂ = u) {T₀ T₁ : ℕ} (hT₁ : T₁ ≤ L)
    (h₀ : conf T₀ z = y₂ ∧ conf T₀ u = Y₁) (h₁ : conf T₁ z = y₂ ∧ conf T₁ u = Y₁)
    {t₀ : ℕ} (ht₁ : T₀ ≤ t₀) (ht₂ : t₀ < T₁) {i₀ : Fin k} {s₀ : Fin m}
    (hot : o t₀ = some (i₀, s₀)) (hi₀ : i₀ = z ∨ i₀ = u) : False :=
  mutual_once hsh hI ty₂ oY₂ tY₁ oy₁ hT₁ h₀.1 h₀.2 h₁.1 h₁.2 ht₁ ht₂ hot hi₀

/-- **Self-locking from below at a recurring moment (escape (a), evictee = holder).**  An evictor
`t` on its tooth `T̄` (twin owned by `v`) held by `v` on a self-lock state `Ŝ` (twin owned by `t`) is
a mutual hold-and-pin: this configuration occurs at most once in a cheapest run. -/
theorem selflock_once (hsh : IsShortest I conf o L) (hI : I.SymmTwin) {t v : Fin k}
    {T Xb S Sh : Fin m} (tT : I.twin T = some Xb) (oXb : I.owner Xb = v)
    (tSh : I.twin Sh = some S) (oS : I.owner S = t) {T₀ T₁ : ℕ} (hT₁ : T₁ ≤ L)
    (h₀ : conf T₀ v = Sh ∧ conf T₀ t = T) (h₁ : conf T₁ v = Sh ∧ conf T₁ t = T)
    {t₀ : ℕ} (ht₁ : T₀ ≤ t₀) (ht₂ : t₀ < T₁) {i₀ : Fin k} {s₀ : Fin m}
    (hot : o t₀ = some (i₀, s₀)) (hi₀ : i₀ = v ∨ i₀ = t) : False :=
  mutual_once hsh hI tSh oS tT oXb hT₁ h₀.1 h₀.2 h₁.1 h₁.2 ht₁ ht₂ hot hi₀

end Fixed

/-! ### Assembly: re-made choices bound the length -/

section Assembly


variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A prefix of a cheapest run is a cheapest run. -/
lemma prefix_isShortest (hsh : IsShortest I conf o L) {n : ℕ} (hn : n ≤ L) :
    IsShortest I conf o n := by
  have h := shift_isShortest hsh (p := 0) (n := n) (by omega)
  have e1 : shC conf 0 = conf := funext fun t => by simp [shC]
  have e2 : shO o 0 = o := funext fun t => by simp [shO]
  rwa [e1, e2] at h

/-- **A non-functional walk contains a re-made choice.**  In a cheapest run, if some token's walk is
not functional (it left a state it had entered twice towards two different states), then it makes
a re-made choice `Remade z p d' d` with `d < L`. -/
theorem remade_of_not_fun (hsh : IsShortest I conf o L) {z : Fin k}
    (hnf : ¬ FunList (walkOf o L z)) : ∃ p d' d, d < L ∧ Gain.Remade conf o z p d' d := by
  classical
  unfold FunList at hnf
  push Not at hnf
  obtain ⟨i₀, j₀, hi₀, hj₀, heq₀, hne₀⟩ := hnf
  -- order the two indices
  obtain ⟨i, j, hij, hi, hj, heq, hne⟩ : ∃ i j, i < j ∧ i + 1 < (walkOf o L z).length ∧
      j + 1 < (walkOf o L z).length ∧ (walkOf o L z)[i]? = (walkOf o L z)[j]? ∧
      (walkOf o L z)[i + 1]? ≠ (walkOf o L z)[j + 1]? := by
    rcases lt_trichotomy i₀ j₀ with h | h | h
    · exact ⟨i₀, j₀, h, hi₀, hj₀, heq₀, hne₀⟩
    · subst h; exact absurd rfl hne₀
    · exact ⟨j₀, i₀, h, hj₀, hi₀, heq₀.symm, Ne.symm hne₀⟩
  set l := walkOf o L z with hl
  obtain ⟨t₁, ht₁, hlen₁, a, hoa, hla⟩ := walkOf_time o z L (i + 1) hi
  obtain ⟨t₂, ht₂, hlen₂, s, hos, hls⟩ := walkOf_time o z L (j + 1) hj
  -- the state of `z` at the time of the `(i+1)`-th move is the `i`-th target
  have hstate : ∀ t q, t < L → (walkOf o t z).length = q + 1 →
      l[q]? = some (conf t z) := by
    intro t q htL hq
    have hrun : IsRun I conf o t := fun t' ht' => hsh.1 t' (by omega)
    have hlast := walkOf_last hrun (z := z) (by omega)
    rw [hq, Nat.add_sub_cancel] at hlast
    obtain ⟨rest, hr⟩ := walkOf_prefix o z (show t ≤ L by omega)
    rw [hl, ← hr, List.getElem?_append_left (by omega)]
    exact hlast
  have hp₁ := hstate t₁ i ht₁ hlen₁
  have hp₂ := hstate t₂ j ht₂ hlen₂
  have hpp : conf t₂ z = conf t₁ z := by
    rw [heq, hp₂] at hp₁; exact Option.some.inj hp₁
  set p := conf t₁ z with hp
  have h12 : t₁ < t₂ := by
    by_contra hc
    have := walkOf_len_mono o z (show t₂ ≤ t₁ by omega)
    omega
  have has : a ≠ s := by
    intro h'
    apply hne
    rw [hla, hls, h']
  have hd₁ : Gain.Dep conf o z p t₁ a :=
    ⟨rfl, hoa, fun h' => no_self_move hsh ht₁ hoa (by rw [h'])⟩
  have hd₂ : Gain.Dep conf o z p t₂ s :=
    ⟨hpp, hos, fun h' => no_self_move hsh ht₂ hos (by rw [hpp, h'])⟩
  -- the first departure after `t₁` to a target other than `a`
  have hex : ∃ d, t₁ < d ∧ ∃ y, Gain.Dep conf o z p d y ∧ y ≠ a := ⟨t₂, h12, s, hd₂, Ne.symm has⟩
  set d := Nat.find hex with hd
  obtain ⟨hd1, y, hdy, hya⟩ := Nat.find_spec hex
  have hdt₂ : d ≤ t₂ := Nat.find_min' hex ⟨h12, s, hd₂, Ne.symm has⟩
  obtain ⟨d', hd'd, hnd, y', hdy'⟩ := Gain.prev_dep (conf := conf) (o := o) (w := z) (p := p) (τ := d)
    ⟨t₁, hd1, a, hd₁⟩
  have hd't₁ : t₁ ≤ d' := by
    by_contra hc
    exact hnd t₁ (by omega) hd1 a hd₁
  have hy' : y' = a := by
    rcases Nat.eq_or_lt_of_le hd't₁ with h | h
    · rw [← h] at hdy'
      have := hdy'.2.1
      rw [hoa] at this
      exact (Prod.mk.inj (Option.some.inj this)).2.symm
    · by_contra hc
      exact Nat.find_min hex hd'd ⟨h, y', hdy', hc⟩
  refine ⟨p, d', d, by omega, hd'd, hnd, y', y, hdy', hdy, ?_⟩
  rw [hy']; exact Ne.symm hya

open Classical in
/-- The times of re-made choices (of any token at any state) among the first `L` steps. -/
noncomputable def remT (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Finset ℕ :=
  (Finset.range L).filter (fun d => ∃ z p d', Gain.Remade conf o z p d' d)

/-- Re-made choices of a shifted run are re-made choices of the run. -/
lemma remade_shift {p : ℕ} {z : Fin k} {q : Fin m} {d' d : ℕ}
    (h : Gain.Remade (shC conf p) (shO o p) z q d' d) : Gain.Remade conf o z q (p + d') (p + d) := by
  obtain ⟨hlt, hnd, a, s, ha, hs, has⟩ := h
  refine ⟨by omega, fun t h1 h2 y hy => ?_, a, s, ha, hs, has⟩
  exact hnd (t - p) (by omega) (by omega) y (by
    obtain ⟨e1, e2, e3⟩ := hy
    refine ⟨?_, ?_, e3⟩
    · show conf (p + (t - p)) z = q; rw [show p + (t - p) = t by omega]; exact e1
    · show o (p + (t - p)) = some (z, y); rw [show p + (t - p) = t by omega]; exact e2)

/-- **Greedy cut (formal form of UB-27's reduction).**  Any cheapest run of any MX instance with
symmetric twins has at most `(R + 1)·m·(2k + 3)` moves, where `R` is the number of times at which
some token re-makes a choice.  Cut after the last re-made choice: the tail is functional
(`fun_shortest`), the prefix has one re-made choice less. -/
theorem remade_reduce (hI : I.SymmTwin) : ∀ (n : ℕ) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}, IsShortest I conf o L → (remT conf o L).card ≤ n →
    nMoves o L ≤ (n + 1) * (m * (2 * k + 3)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro conf o L hsh hc
    have hf : ∀ z, FunList (walkOf o L z) := by
      intro z
      by_contra hnf
      obtain ⟨p, d', d, hdL, hr⟩ := remade_of_not_fun hsh hnf
      have : d ∈ remT conf o L := by
        simp only [remT, Finset.mem_filter, Finset.mem_range]; exact ⟨hdL, z, p, d', hr⟩
      have := Finset.card_pos.2 ⟨d, this⟩
      omega
    have := fun_shortest hI hsh hf
    omega
  | succ n ih =>
    intro conf o L hsh hc
    by_cases hcn : (remT conf o L).card ≤ n
    · have := ih hsh hcn
      calc nMoves o L ≤ (n + 1) * (m * (2 * k + 3)) := this
        _ ≤ (n + 1 + 1) * (m * (2 * k + 3)) := Nat.mul_le_mul_right _ (by omega)
    · have hne : (remT conf o L).Nonempty := Finset.card_pos.1 (by omega)
      set D := (remT conf o L).max' hne with hD
      have hDmem : D ∈ remT conf o L := Finset.max'_mem _ hne
      have hDL : D < L := by
        simp only [remT, Finset.mem_filter, Finset.mem_range] at hDmem; exact hDmem.1
      -- the prefix up to the last re-made choice
      have hpre : (remT conf o D).card ≤ n := by
        have hsub : remT conf o D ⊆ (remT conf o L).erase D := by
          intro t ht
          simp only [remT, Finset.mem_filter, Finset.mem_range] at ht
          refine Finset.mem_erase.2 ⟨by omega, ?_⟩
          simp only [remT, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ht.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hDmem] at this
        omega
      have h1 := ih (prefix_isShortest hsh hDL.le) hpre
      -- the tail after it is functional
      have hshT := shift_isShortest hsh (p := D) (n := L - D) (by omega)
      have hf : ∀ z, FunList (walkOf (shO o D) (L - D) z) := by
        intro z
        by_contra hnf
        obtain ⟨q, d', d, hdL, hr⟩ := remade_of_not_fun hshT hnf
        have hr' := remade_shift hr
        have hdpos : 0 < d := by have := hr.1; omega
        have hmem : D + d ∈ remT conf o L := by
          simp only [remT, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, z, q, D + d', hr'⟩
        have := Finset.le_max' _ _ hmem
        omega
      have h2 := fun_shortest hI hshT hf
      have e := nMoves_shift o D (L - D)
      rw [show D + (L - D) = L by omega] at e
      rw [e, Nat.succ_mul]
      omega

end Assembly

end ZeroPlayer
end MX
