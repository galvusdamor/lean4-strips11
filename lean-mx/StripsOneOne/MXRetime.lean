import StripsOneOne.MXSwitchGear

/-!
# Re-timing drivers: instantaneous holds and covering (§47, UB round 20)

Round 19 (`MXSwitchGear`) exhausted every exchange that keeps the drivers' timing fixed: the hub
gear passes all of them (gain 1 per group cycle, 2 per lock), and stacking it would need the drivers
of one level to be held, across the pins of the level below, by the level above.  This file supplies
the missing exchange — moving a driver's moves in time, jointly with everything else — and its
exact obstruction.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins, any cheapest run; stutters allowed).
* *Re-timing primitives.*  `advO/advC`, **`adv_run`**, `adv_nMoves_le`, **`adv_shortest`**: a move
  of `d` into `R` at `b` can be advanced to any slot `a ≤ b` if no step of `[a, b)` is a move of `d`
  or a departure from `twin R`; `delO/delC`, **`del_run`**, `del_nMoves_le`, **`del_shortest`**: a
  move of `d` out of `R` at `a` can be delayed to any `b` if no step of `(a, b]` is a move of `d` or
  an entry into `twin R`; `pairO/pairC`, **`pair_run`**, `pair_nMoves_le`, **`pair_shortest`**: two
  consecutive moves (into `C`, then into `A`) advanced to adjacent slots — `twin C` need only be free
  at the new slot.  Cost and ends are kept, so cheapest runs stay cheapest; `advC_old`, `delC_old`:
  the other tokens only pass through old configurations.  `still_on`, `change_point`,
  `no_self_move`, `step_change`.
* *Stays and mirrors.*  **`stay_entry_once`**, **`twin_entry_once`** (while `d` does not re-enter
  `R`, `twin R` is entered at most once), **`mirror_window`** (during a 2-state stay of `d` on a tooth,
  `R → T → R`, the owner `U` of `twin R` sits on `twin R` during exactly one interval `(f, g]` inside
  the stay).
* *Instantaneous holds (task 1).*  **`retime_off`**: at any moment `τ` of a 2-state stay at which no
  token sits on `twin R`, another cheapest run passes through `update (conf τ) d R` (entry delayed
  past `τ`, or departure advanced to `τ`); **`retime_group`** (the same as a joint exchange: in the
  re-timed run every lower group is again a cheapest time-path, `jresched_ge`); **`retime_gen`**
  (general stays `R → T → R'`: held only by an eviction already made AND a departure from
  `twin R'` still to come), `adv2_shortest`, `lap_retime` (deferred holds for paths);
  **`lap3_off`**: for a directed-triangle lap `A → B → C → A` the hold is instantaneous again — `d`
  can be re-timed to `A` at any `τ` at which nobody sits on `twin A` or `twin C`.
* *Relay and covering.*  **`cert_transfer`**: a certificate "in every cheapest run, `d` is on `T`
  whenever the others are in class `Q`" transfers to "a token sits on `twin R`" at those moments —
  a 2-state driver relays its hold windows one level up unchanged.  `stay_of`, `retime_rest`,
  **`both_rest`** (two 2-state drivers re-timed to rest at once), **`cover`**: if in every cheapest
  run two 2-state drivers are never both at rest (the evictor pattern `t, t'` of the hub gear, whose
  stays overlap alternately because every tooth entry is a pin), then at EVERY moment some token
  sits on `twin R_t` or on `twin R_t'`.
* *Hub pins.*  **`hub_pin`**: in a valid configuration with `t` on `T̄`, `t'` on `T̄'`, `u` on `Y₁`
  the hub gear is at `(P', y₂, X)`.

**Paper (ro/sec47/paths.md, UB-40, UB-41).**  (1) Overlap lengths are not a potential: relays copy
hold windows exactly (`cert_transfer`), so nothing shrinks across levels.  (2) What does constrain
stacks is that holds of lap drivers are INSTANTANEOUS (`retime_off`, `lap3_off`; for longer laps
`A → B → C₁ → … → A` the same proof with the whole remaining lap played as a train at `τ`, paper):
a driver is held at a moment only by a token sitting AT THAT MOMENT on the twin of a state of its
remaining lap.  (3) Stack obstruction: by `cover`, the hub gear's evictors need their upper twins
covered at every moment; at a pin of a bare upper hub gear every upper token sits on a state twinned
inside the upper gear, so no upper token covers — a stack of bare hub gears with 2-state (or
triangle) evictors driven from above is impossible.  The only escapes: (a) evictors held FROM
BELOW (a state of the evictor's lap twinned to a state of the lower group that is occupied at the
upper pins — self-locking, as `u` is held by `z` in the gear), (b) an upper gear whose pinned
configuration puts a member on a downward tooth, (c) non-lap (path) drivers, which move at most `m`
times.  No unconditional polynomial bound follows yet.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Moving one move across a block of other moves -/

section Slide

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A token that does not move on `[a, b)` keeps its state. -/
lemma still_on (h : IsRun I conf o L) {d : Fin k} {a b : ℕ} (hbL : b ≤ L)
    (hno : ∀ c, a ≤ c → c < b → ∀ s, o c ≠ some (d, s)) :
    ∀ c, a ≤ c → c ≤ b → conf c d = conf a d := by
  intro c h1 h2
  induction c, h1 using Nat.le_induction with
  | base => rfl
  | succ c hc ih =>
    rw [run_other h (by omega) (fun s hs => hno c hc (by omega) s hs)]
    exact ih (by omega)

/-- The steps with the move at `b` advanced to slot `a`; the steps of `[a, b)` slide one later. -/
def advO (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) : ℕ → Option (Fin k × Fin m) := fun c =>
  if c = a then o b else if a < c ∧ c ≤ b then o (c - 1) else o c

/-- The configurations of the advanced run: inside `(a, b]` the others are one step behind and the
moved token `d` is already on its new state `R`. -/
def advC (conf : ℕ → Conf k m) (d : Fin k) (R : Fin m) (a b : ℕ) : ℕ → Conf k m := fun c =>
  if a < c ∧ c ≤ b then Function.update (conf (c - 1)) d R else conf c

lemma advC_out {conf : ℕ → Conf k m} {d : Fin k} {R : Fin m} {a b c : ℕ} (hc : c ≤ a ∨ b < c) :
    advC conf d R a b c = conf c := by
  have : ¬ (a < c ∧ c ≤ b) := by omega
  simp [advC, this]

lemma advC_succ (h : IsRun I conf o L) {d : Fin k} {R : Fin m} {a b c : ℕ} (hbL : b < L)
    (hob : o b = some (d, R)) (h1 : a ≤ c) (h2 : c ≤ b) :
    advC conf d R a b (c + 1) = Function.update (conf c) d R := by
  by_cases hcb : c < b
  · have : a < c + 1 ∧ c + 1 ≤ b := ⟨by omega, by omega⟩
    simp [advC, this]
  · have hc : c = b := by omega
    subst hc
    rw [advC_out (Or.inr (by omega))]
    have hstep := h c hbL
    rw [hob] at hstep
    exact hstep.2

/-- While `d` waits to move into `R` at `b`, no token that does not leave `twin R` in `[a, b)` can sit
on `twin R` during `[a, b]`. -/
lemma adv_twin_free (h : IsRun I conf o L) {d : Fin k} {R : Fin m} {a b : ℕ} (hbL : b < L)
    (hob : o b = some (d, R))
    (hblk : ∀ c, a ≤ c → c < b → ∀ i s, o c = some (i, s) → I.twin R ≠ some (conf c i)) :
    ∀ c, a ≤ c → c ≤ b → ∀ j, j ≠ d → I.twin R ≠ some (conf c j) := by
  intro c h1 h2 j hj htw
  have hkeep : ∀ c', c ≤ c' → c' ≤ b → conf c' j = conf c j := by
    intro c' h3 h4
    induction c', h3 using Nat.le_induction with
    | base => rfl
    | succ c' hc' ih =>
      have ih' := ih (by omega)
      have hstep := h c' (by omega)
      cases hoc : o c' with
      | none => rw [hoc] at hstep; rw [hstep]; exact ih'
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hoc] at hstep
        by_cases hij : i = j
        · subst hij
          exact absurd (by rw [ih']; exact htw) (hblk c' (by omega) (by omega) i s hoc)
        · rw [hstep.2, Function.update_of_ne (Ne.symm hij)]; exact ih'
  have hstep := h b hbL
  rw [hob] at hstep
  exact hstep.1.2.2 j hj (by rw [hkeep b h2 le_rfl]; exact htw)

/-- **Advancing a move.**  Let `d` move into `R` at `b`, and let no step of `[a, b)` be a move of `d`
or a departure from `twin R`.  Moving `d`'s move to slot `a` (and sliding `[a, b)` one later) gives a
run. -/
theorem adv_run (hI : I.SymmTwin) (h : IsRun I conf o L) {d : Fin k} {R : Fin m} {a b : ℕ}
    (hab : a ≤ b) (hbL : b < L) (hob : o b = some (d, R))
    (hblk : ∀ c, a ≤ c → c < b → ∀ i s, o c = some (i, s) → i ≠ d ∧ I.twin R ≠ some (conf c i)) :
    IsRun I (advC conf d R a b) (advO o a b) L := by
  have hstill : ∀ c, a ≤ c → c ≤ b → conf c d = conf a d :=
    still_on h hbL.le (fun c h1 h2 s hs => (hblk c h1 h2 d s hs).1 rfl)
  have hfree := adv_twin_free h hbL hob (fun c h1 h2 i s hs => (hblk c h1 h2 i s hs).2)
  have hstepb := h b hbL
  rw [hob] at hstepb
  obtain ⟨⟨heb, hownb, -⟩, -⟩ := hstepb
  intro t ht
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · have e1 : advO o a b t = o t := by
      simp [advO, show t ≠ a by omega, show ¬ a < t by omega]
    rw [e1, advC_out (Or.inl hlt.le), advC_out (Or.inl (by omega))]
    exact h t ht
  · have e1 : advO o t b t = some (d, R) := by simp [advO, hob]
    rw [e1, advC_out (Or.inl le_rfl), advC_succ h hbL hob le_rfl hab]
    refine ⟨⟨?_, hownb, fun j hj => hfree t le_rfl hab j hj⟩, rfl⟩
    rw [← hstill b hab le_rfl]; exact heb
  · by_cases htb : t ≤ b
    · have e1 : advO o a b t = o (t - 1) := by
        simp [advO, show t ≠ a by omega, hgt, htb]
      have e2 : advC conf d R a b t = Function.update (conf (t - 1)) d R := by
        simp [advC, hgt, htb]
      have e3 := advC_succ h hbL hob (a := a) (c := t) (by omega) htb
      have hstep := h (t - 1) (by omega)
      have ht1 : t - 1 + 1 = t := by omega
      rw [e1, e2, e3]
      cases hot : o (t - 1) with
      | none =>
        rw [hot, ht1] at hstep
        rw [hstep]
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot, ht1] at hstep
        obtain ⟨⟨he, ho, hfr⟩, hnext⟩ := hstep
        have hid := (hblk (t - 1) (by omega) (by omega) i s hot).1
        refine ⟨⟨by rw [Function.update_of_ne hid]; exact he, ho, ?_⟩, ?_⟩
        · intro j hji
          by_cases hjd : j = d
          · subst hjd
            rw [Function.update_self]
            intro hs
            have hRs : I.twin R = some s := hI _ _ hs
            have hst : conf t i = s := by rw [hnext, Function.update_self]
            exact hfree t (by omega) htb i hid (by rw [hst]; exact hRs)
          · rw [Function.update_of_ne hjd]; exact hfr j hji
        · rw [hnext, Function.update_comm hid]
    · have e1 : advO o a b t = o t := by
        simp [advO, show t ≠ a by omega, htb]
      rw [e1, advC_out (Or.inr (by omega)), advC_out (Or.inr (by omega))]
      exact h t ht

/-- Advancing a move does not add moves. -/
theorem adv_nMoves_le {a b : ℕ} (hab : a ≤ b) (hbL : b < L) {d : Fin k} {R : Fin m}
    (hob : o b = some (d, R)) : nMoves (advO o a b) L ≤ nMoves o L := by
  classical
  unfold nMoves
  refine Finset.card_le_card_of_injOn
    (fun c => if c = a then b else if a < c ∧ c ≤ b then c - 1 else c) ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨hcL, hne⟩ := hc
    by_cases hca : c = a
    · simp only [hca, ite_true]; exact ⟨hbL, by rw [hob]; simp⟩
    · by_cases hin : a < c ∧ c ≤ b
      · simp only [hca, hin, ite_false, ite_true, and_self]
        refine ⟨by omega, ?_⟩
        simpa [advO, hca, hin] using hne
      · simp only [hca, hin, ite_false]
        refine ⟨hcL, ?_⟩
        simpa [advO, hca, hin] using hne
  · intro c₁ _ c₂ _ heq
    simp only at heq
    split_ifs at heq <;> omega

/-- **Advancing a move in a cheapest run** gives a cheapest run with the same ends. -/
theorem adv_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R : Fin m}
    {a b : ℕ} (hab : a ≤ b) (hbL : b < L) (hob : o b = some (d, R))
    (hblk : ∀ c, a ≤ c → c < b → ∀ i s, o c = some (i, s) → i ≠ d ∧ I.twin R ≠ some (conf c i)) :
    IsShortest I (advC conf d R a b) (advO o a b) L ∧ advC conf d R a b 0 = conf 0 ∧
      advC conf d R a b L = conf L := by
  have h0 : advC conf d R a b 0 = conf 0 := advC_out (Or.inl (Nat.zero_le _))
  have hL : advC conf d R a b L = conf L := advC_out (Or.inr hbL)
  refine ⟨⟨adv_run hI hsh.1 hab hbL hob hblk, fun N hN => ?_⟩, h0, hL⟩
  rw [h0, hL] at hN
  exact (adv_nMoves_le hab hbL hob).trans (hsh.2 N hN)

/-- The steps with the move at `a` delayed to slot `b`; the steps of `(a, b]` slide one earlier. -/
def delO (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) : ℕ → Option (Fin k × Fin m) := fun c =>
  if a ≤ c ∧ c < b then o (c + 1) else if c = b then o a else o c

/-- The configurations of the delayed run: inside `(a, b]` the others are one step ahead and the
moved token `d` is still on its old state `R`. -/
def delC (conf : ℕ → Conf k m) (d : Fin k) (R : Fin m) (a b : ℕ) : ℕ → Conf k m := fun c =>
  if a < c ∧ c ≤ b then Function.update (conf (c + 1)) d R else conf c

lemma delC_out {conf : ℕ → Conf k m} {d : Fin k} {R : Fin m} {a b c : ℕ} (hc : c ≤ a ∨ b < c) :
    delC conf d R a b c = conf c := by
  have : ¬ (a < c ∧ c ≤ b) := by omega
  simp [delC, this]

lemma delC_at (h : IsRun I conf o L) {d : Fin k} {T : Fin m} {a b c : ℕ} (haL : a < L)
    (hoa : o a = some (d, T)) (h1 : a ≤ c) (h2 : c ≤ b) :
    delC conf d (conf a d) a b c = Function.update (conf (c + 1)) d (conf a d) := by
  rcases Nat.lt_or_ge a c with hac | hac
  · simp [delC, hac, h2]
  · have hc : c = a := by omega
    subst hc
    rw [delC_out (Or.inl le_rfl)]
    have hstep := h c haL
    rw [hoa] at hstep
    rw [hstep.2, Function.update_idem, Function.update_eq_self]

/-- **Delaying a move.**  Let `d` leave `R = conf a d` at `a`, and let no step of `(a, b]` be a move of
`d` or an entry into `twin R`.  Moving `d`'s move to slot `b` (and sliding `(a, b]` one earlier)
gives a run. -/
theorem del_run (hI : I.SymmTwin) (h : IsRun I conf o L) {d : Fin k} {T : Fin m} {a b : ℕ}
    (hab : a ≤ b) (hbL : b < L) (hoa : o a = some (d, T))
    (hblk : ∀ c, a < c → c ≤ b → ∀ i s, o c = some (i, s) → i ≠ d ∧ I.twin s ≠ some (conf a d)) :
    IsRun I (delC conf d (conf a d) a b) (delO o a b) L := by
  set R := conf a d with hR
  have hstepa := h a (by omega)
  rw [hoa] at hstepa
  obtain ⟨⟨hea, howna, -⟩, hnexta⟩ := hstepa
  have hT : conf (a + 1) d = T := by rw [hnexta, Function.update_self]
  have hstill : ∀ c, a + 1 ≤ c → c ≤ b + 1 → conf c d = T := by
    intro c h1 h2
    rw [still_on h (a := a + 1) (b := b + 1) (by omega)
      (fun c h1 h2 s hs => (hblk c (by omega) (by omega) d s hs).1 rfl) c h1 h2, hT]
  intro t ht
  rcases Nat.lt_or_ge t a with hlt | hge
  · have e1 : delO o a b t = o t := by
      simp [delO, show ¬ a ≤ t by omega, show t ≠ b by omega]
    rw [e1, delC_out (Or.inl hlt.le), delC_out (Or.inl (by omega))]
    exact h t ht
  · by_cases htb : t < b
    · have e1 : delO o a b t = o (t + 1) := by simp [delO, hge, htb]
      rw [e1, delC_at h (by omega) hoa hge htb.le, delC_at h (by omega) hoa (by omega) htb]
      have hstep := h (t + 1) (by omega)
      cases hot : o (t + 1) with
      | none =>
        rw [hot] at hstep
        rw [hstep]
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hstep
        obtain ⟨⟨he, ho, hfr⟩, hnext⟩ := hstep
        obtain ⟨hid, hts⟩ := hblk (t + 1) (by omega) (by omega) i s hot
        refine ⟨⟨by rw [Function.update_of_ne hid]; exact he, ho, ?_⟩, ?_⟩
        · intro j hji
          by_cases hjd : j = d
          · subst hjd; rw [Function.update_self]; exact hts
          · rw [Function.update_of_ne hjd]; exact hfr j hji
        · rw [hnext, Function.update_comm hid]
    · by_cases htb' : t = b
      · subst htb'
        have e1 : delO o a t t = some (d, T) := by simp [delO, hoa]
        rw [e1, delC_at h (by omega) hoa hge le_rfl, delC_out (Or.inr (by omega))]
        refine ⟨⟨by rw [Function.update_self]; exact hea, howna, ?_⟩, ?_⟩
        · intro j hj
          rw [Function.update_of_ne hj]
          exact excl_stay hI h hj (a := a + 1) (b := t + 1) (by omega) (by omega)
            (fun c h1 h2 => hstill c h1 h2)
            (by
              have hs := h a (by omega)
              rw [hoa] at hs
              rw [hnexta, Function.update_of_ne hj]
              exact hs.1.2.2 j hj)
        · rw [Function.update_idem, Function.update_eq_self_iff.2 (hstill (t + 1) (by omega) le_rfl).symm]
      · have e1 : delO o a b t = o t := by
          simp [delO, show ¬ t < b by omega, htb']
        rw [e1, delC_out (Or.inr (by omega)), delC_out (Or.inr (by omega))]
        exact h t ht

/-- Delaying a move does not add moves. -/
theorem del_nMoves_le {a b : ℕ} (hab : a ≤ b) (hbL : b < L) {d : Fin k} {T : Fin m}
    (hoa : o a = some (d, T)) : nMoves (delO o a b) L ≤ nMoves o L := by
  classical
  unfold nMoves
  refine Finset.card_le_card_of_injOn
    (fun c => if c = b then a else if a ≤ c ∧ c < b then c + 1 else c) ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨hcL, hne⟩ := hc
    by_cases hcb : c = b
    · simp only [hcb, ite_true]; exact ⟨by omega, by rw [hoa]; simp⟩
    · by_cases hin : a ≤ c ∧ c < b
      · simp only [hcb, hin, ite_false, ite_true, and_self]
        refine ⟨by omega, ?_⟩
        simpa [delO, hcb, hin] using hne
      · simp only [hcb, hin, ite_false]
        refine ⟨hcL, ?_⟩
        simpa [delO, hcb, hin] using hne
  · intro c₁ _ c₂ _ heq
    simp only at heq
    split_ifs at heq <;> omega

/-- **Delaying a move in a cheapest run** gives a cheapest run with the same ends. -/
theorem del_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {T : Fin m}
    {a b : ℕ} (hab : a ≤ b) (hbL : b < L) (hoa : o a = some (d, T))
    (hblk : ∀ c, a < c → c ≤ b → ∀ i s, o c = some (i, s) → i ≠ d ∧ I.twin s ≠ some (conf a d)) :
    IsShortest I (delC conf d (conf a d) a b) (delO o a b) L ∧
      delC conf d (conf a d) a b 0 = conf 0 ∧ delC conf d (conf a d) a b L = conf L := by
  have h0 : delC conf d (conf a d) a b 0 = conf 0 := delC_out (Or.inl (Nat.zero_le _))
  have hL : delC conf d (conf a d) a b L = conf L := delC_out (Or.inr hbL)
  refine ⟨⟨del_run hI hsh.1 hab hbL hoa hblk, fun N hN => ?_⟩, h0, hL⟩
  rw [h0, hL] at hN
  exact (del_nMoves_le hab hbL hoa).trans (hsh.2 N hN)

/-- In the advanced run, the other tokens are always in an old configuration. -/
lemma advC_old {conf : ℕ → Conf k m} {d : Fin k} {R : Fin m} {a b L : ℕ} {c : ℕ} (hc : c ≤ L) :
    ∃ c', c' ≤ L ∧ ∀ j, j ≠ d → advC conf d R a b c j = conf c' j := by
  by_cases hin : a < c ∧ c ≤ b
  · exact ⟨c - 1, by omega, fun j hj => by simp [advC, hin, hj]⟩
  · exact ⟨c, hc, fun j _ => by simp [advC, hin]⟩

/-- In the delayed run, the other tokens are always in an old configuration. -/
lemma delC_old {conf : ℕ → Conf k m} {d : Fin k} {R : Fin m} {a b L : ℕ} (hbL : b < L) {c : ℕ}
    (hc : c ≤ L) : ∃ c', c' ≤ L ∧ ∀ j, j ≠ d → delC conf d R a b c j = conf c' j := by
  by_cases hin : a < c ∧ c ≤ b
  · exact ⟨c + 1, by omega, fun j hj => by simp [delC, hin, hj]⟩
  · exact ⟨c, hc, fun j _ => by simp [delC, hin]⟩

/-- The steps with two consecutive moves of `d` (at `l` and `b`) advanced to the slots `a, a + 1`;
the other steps of `[a, l)` slide two later and those of `(l, b)` one later. -/
def pairO (o : ℕ → Option (Fin k × Fin m)) (a l b : ℕ) : ℕ → Option (Fin k × Fin m) := fun c =>
  if c = a then o l else if c = a + 1 then o b
  else if a + 1 < c ∧ c ≤ l + 1 then o (c - 2)
  else if l + 1 < c ∧ c ≤ b then o (c - 1) else o c

/-- The configurations of the run with two consecutive moves of `d` (into `C`, then into `A`)
advanced to `a, a + 1`. -/
def pairC (conf : ℕ → Conf k m) (d : Fin k) (C A : Fin m) (a l b : ℕ) : ℕ → Conf k m := fun c =>
  if c = a + 1 then Function.update (conf a) d C
  else if a + 1 < c ∧ c ≤ l + 1 then Function.update (conf (c - 2)) d A
  else if l + 1 < c ∧ c ≤ b then Function.update (conf (c - 1)) d A else conf c

lemma pairC_out {conf : ℕ → Conf k m} {d : Fin k} {C A : Fin m} {a l b c : ℕ} (hal : a ≤ l)
    (hlb : l < b) (hc : c ≤ a ∨ b < c) : pairC conf d C A a l b c = conf c := by
  have h1 : c ≠ a + 1 := by omega
  have h2 : ¬ (a + 1 < c ∧ c ≤ l + 1) := by omega
  have h3 : ¬ (l + 1 < c ∧ c ≤ b) := by omega
  simp [pairC, h1, h2, h3]

/-- In the middle of the window the advanced token sits on `A` and the others are as at the
matching old time `p` (`c - 2` before the old slot of the first move, `c - 1` after it). -/
lemma pairC_mid (h : IsRun I conf o L) {d : Fin k} {C A : Fin m} {a l b : ℕ} (hal : a ≤ l)
    (hlb : l < b) (hbL : b < L) (hob : o b = some (d, A)) {c : ℕ}
    (h1 : a + 2 ≤ c) (h2 : c ≤ b + 1) :
    pairC conf d C A a l b c =
      Function.update (conf (if c ≤ l + 1 then c - 2 else c - 1)) d A := by
  by_cases hcl : c ≤ l + 1
  · have : a + 1 < c ∧ c ≤ l + 1 := ⟨by omega, hcl⟩
    simp [pairC, show c ≠ a + 1 by omega, this]
  · by_cases hcb : c ≤ b
    · have h3 : ¬ (a + 1 < c ∧ c ≤ l + 1) := by omega
      have h4 : l + 1 < c ∧ c ≤ b := ⟨by omega, hcb⟩
      simp [pairC, show c ≠ a + 1 by omega, h4, hcl]
    · have hc : c = b + 1 := by omega
      subst hc
      rw [pairC_out hal hlb (Or.inr (by omega))]
      have hstep := h b hbL
      rw [hob] at hstep
      simp only [hcl, ite_false, show b + 1 - 1 = b by omega]
      exact hstep.2

/-- **Advancing two consecutive moves to adjacent slots.**  Let `d` move into `C` at `l` and from
there into `A` at `b > l`, with no other move of `d` in `[a, b)`.  If at `a` no other token sits on
`twin C` or on `twin A`, and no step of `[a, b)` (other than `d`'s) enters `twin A`, then playing both
moves at `a, a + 1` (sliding the rest) gives a run.  Unlike two single advances, `d` passes `C` only
for one step: visits to `twin C` after `a` do not block. -/
theorem pair_run (h : IsRun I conf o L) {d : Fin k} {C A : Fin m} {a l b : ℕ}
    (hal : a ≤ l) (hlb : l < b) (hbL : b < L) (hol : o l = some (d, C)) (hob : o b = some (d, A))
    (hnod : ∀ c, a ≤ c → c < b → c ≠ l → ∀ s, o c ≠ some (d, s))
    (hC : ∀ j, j ≠ d → I.twin C ≠ some (conf a j)) (hA : ∀ j, j ≠ d → I.twin A ≠ some (conf a j))
    (hent : ∀ c, a ≤ c → c < b → c ≠ l → ∀ i s, o c = some (i, s) → I.twin s ≠ some A) :
    IsRun I (pairC conf d C A a l b) (pairO o a l b) L := by
  have hstill1 : ∀ c, a ≤ c → c ≤ l → conf c d = conf a d :=
    still_on h (by omega) (fun c h1 h2 s hs => hnod c h1 (by omega) (by omega) s hs)
  have hstepl := h l (by omega)
  rw [hol] at hstepl
  obtain ⟨⟨hel, hownl, -⟩, hnextl⟩ := hstepl
  have hCl : conf (l + 1) d = C := by rw [hnextl, Function.update_self]
  have hstill2 : ∀ c, l + 1 ≤ c → c ≤ b → conf c d = C := by
    intro c h1 h2
    rw [still_on h (a := l + 1) (by omega)
      (fun c h1 h2 s hs => hnod c (by omega) (by omega) (by omega) s hs) c h1 h2, hCl]
  have hstepb := h b hbL
  rw [hob] at hstepb
  obtain ⟨⟨heb, hownb, -⟩, hnextb⟩ := hstepb
  intro t ht
  rcases Nat.lt_or_ge t a with hlt | hge
  · have e1 : pairO o a l b t = o t := by
      simp [pairO, show t ≠ a by omega, show t ≠ a + 1 by omega, show ¬ a + 1 < t by omega,
        show ¬ l + 1 < t by omega]
    rw [e1, pairC_out hal hlb (Or.inl hlt.le), pairC_out hal hlb (Or.inl (by omega))]
    exact h t ht
  · by_cases hta : t = a
    · subst hta
      have e1 : pairO o t l b t = some (d, C) := by simp [pairO, hol]
      have e2 : pairC conf d C A t l b (t + 1) = Function.update (conf t) d C := by simp [pairC]
      rw [e1, pairC_out hal hlb (Or.inl le_rfl), e2]
      refine ⟨⟨?_, hownl, hC⟩, rfl⟩
      rw [← hstill1 l hal le_rfl]; exact hel
    · by_cases hta1 : t = a + 1
      · subst hta1
        have e1 : pairO o a l b (a + 1) = some (d, A) := by simp [pairO, hob]
        have e2 : pairC conf d C A a l b (a + 1) = Function.update (conf a) d C := by simp [pairC]
        have e3 : pairC conf d C A a l b (a + 1 + 1) = Function.update (conf a) d A := by
          rw [pairC_mid h hal hlb hbL hob (C := C) (by omega) (by omega)]
          by_cases hal' : a + 1 + 1 ≤ l + 1
          · simp [hal']
          · have hla : l = a := by omega
            simp only [hal', ite_false, show a + 1 + 1 - 1 = a + 1 by omega]
            rw [← hla, hnextl, Function.update_idem]
        rw [e1, e2, e3]
        refine ⟨⟨?_, hownb, fun j hj => ?_⟩, by rw [Function.update_idem]⟩
        · rw [Function.update_self, ← hstill2 b (by omega) le_rfl]; exact heb
        · rw [Function.update_of_ne hj]; exact hA j hj
      · by_cases htb : t ≤ b
        · obtain ⟨p, hp1, hp2, hpl, hpO, hpC, hpC1⟩ : ∃ p, a ≤ p ∧ p < b ∧ p ≠ l ∧
              pairO o a l b t = o p ∧ pairC conf d C A a l b t = Function.update (conf p) d A ∧
              pairC conf d C A a l b (t + 1) = Function.update (conf (p + 1)) d A := by
            have hm := pairC_mid h hal hlb hbL hob (C := C) (c := t) (by omega) (by omega)
            have hm1 := pairC_mid h hal hlb hbL hob (C := C) (c := t + 1) (by omega) (by omega)
            by_cases htl : t ≤ l + 1
            · refine ⟨t - 2, by omega, by omega, by omega, ?_, by simpa [htl] using hm, ?_⟩
              · have : a + 1 < t ∧ t ≤ l + 1 := ⟨by omega, htl⟩
                simp [pairO, hta, hta1, this]
              · by_cases htl' : t + 1 ≤ l + 1
                · rw [hm1]; simp only [htl', ite_true, show t + 1 - 2 = t - 2 + 1 by omega]
                · have htl1 : t = l + 1 := by omega
                  rw [hm1]
                  simp only [htl', ite_false, show t + 1 - 1 = l + 1 by omega,
                    show t - 2 + 1 = l by omega]
                  rw [hnextl, Function.update_idem]
            · refine ⟨t - 1, by omega, by omega, by omega, ?_, by simpa [htl] using hm, ?_⟩
              · have h3 : ¬ (a + 1 < t ∧ t ≤ l + 1) := by omega
                have h4 : l + 1 < t ∧ t ≤ b := ⟨by omega, htb⟩
                simp [pairO, hta, hta1, h3, h4]
              · rw [hm1]
                simp only [show ¬ t + 1 ≤ l + 1 by omega, ite_false, show t + 1 - 1 = t - 1 + 1 by omega]
          rw [hpO, hpC, hpC1]
          have hstep := h p (by omega)
          cases hop : o p with
          | none =>
            rw [hop] at hstep
            rw [hstep]
          | some q =>
            obtain ⟨i, s⟩ := q
            rw [hop] at hstep
            obtain ⟨⟨he, ho, hfr⟩, hnext⟩ := hstep
            have hid : i ≠ d := fun hid => hnod p hp1 hp2 hpl s (hid ▸ hop)
            refine ⟨⟨by rw [Function.update_of_ne hid]; exact he, ho, ?_⟩, ?_⟩
            · intro j hji
              by_cases hjd : j = d
              · subst hjd; rw [Function.update_self]; exact hent p hp1 hp2 hpl i s hop
              · rw [Function.update_of_ne hjd]; exact hfr j hji
            · rw [hnext, Function.update_comm hid]
        · have e1 : pairO o a l b t = o t := by
            simp [pairO, hta, hta1, show ¬ t ≤ l + 1 by omega, htb]
          rw [e1, pairC_out hal hlb (Or.inr (by omega)), pairC_out hal hlb (Or.inr (by omega))]
          exact h t ht

/-- Advancing two moves does not add moves. -/
theorem pair_nMoves_le {a l b : ℕ} (hal : a ≤ l) (hlb : l < b) (hbL : b < L) {d : Fin k}
    {C A : Fin m} (hol : o l = some (d, C)) (hob : o b = some (d, A)) :
    nMoves (pairO o a l b) L ≤ nMoves o L := by
  classical
  unfold nMoves
  refine Finset.card_le_card_of_injOn
    (fun c => if c = a then l else if c = a + 1 then b
      else if a + 1 < c ∧ c ≤ l + 1 then c - 2
      else if l + 1 < c ∧ c ≤ b then c - 1 else c) ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨hcL, hne⟩ := hc
    by_cases h1 : c = a
    · simp only [h1, ite_true]; exact ⟨by omega, by rw [hol]; simp⟩
    · by_cases h2 : c = a + 1
      · have : a + 1 ≠ a := by omega
        simp only [h2, this, ite_true, ite_false]; exact ⟨hbL, by rw [hob]; simp⟩
      · by_cases h3 : a + 1 < c ∧ c ≤ l + 1
        · simp only [h1, h2, h3, ite_true, ite_false, and_self]
          exact ⟨by omega, by simpa [pairO, h1, h2, h3] using hne⟩
        · by_cases h4 : l + 1 < c ∧ c ≤ b
          · simp only [h1, h2, h3, h4, ite_true, ite_false, and_self]
            exact ⟨by omega, by simpa [pairO, h1, h2, h3, h4] using hne⟩
          · simp only [h1, h2, h3, h4, ite_false]
            exact ⟨hcL, by simpa [pairO, h1, h2, h3, h4] using hne⟩
  · intro c₁ _ c₂ _ heq
    simp only at heq
    split_ifs at heq <;> omega

/-- **Advancing two consecutive moves in a cheapest run** gives a cheapest run with the same ends
(conditions of `pair_run`). -/
theorem pair_shortest (hsh : IsShortest I conf o L) {d : Fin k} {C A : Fin m} {a l b : ℕ}
    (hal : a ≤ l) (hlb : l < b) (hbL : b < L) (hol : o l = some (d, C)) (hob : o b = some (d, A))
    (hnod : ∀ c, a ≤ c → c < b → c ≠ l → ∀ s, o c ≠ some (d, s))
    (hC : ∀ j, j ≠ d → I.twin C ≠ some (conf a j)) (hA : ∀ j, j ≠ d → I.twin A ≠ some (conf a j))
    (hent : ∀ c, a ≤ c → c < b → c ≠ l → ∀ i s, o c = some (i, s) → I.twin s ≠ some A) :
    IsShortest I (pairC conf d C A a l b) (pairO o a l b) L ∧ pairC conf d C A a l b 0 = conf 0 ∧
      pairC conf d C A a l b L = conf L := by
  have h0 : pairC conf d C A a l b 0 = conf 0 := pairC_out hal hlb (Or.inl (Nat.zero_le _))
  have hL : pairC conf d C A a l b L = conf L := pairC_out hal hlb (Or.inr hbL)
  refine ⟨⟨pair_run hsh.1 hal hlb hbL hol hob hnod hC hA hent, fun N hN => ?_⟩, h0, hL⟩
  rw [h0, hL] at hN
  exact (pair_nMoves_le hal hlb hbL hol hob).trans (hsh.2 N hN)

end Slide

/-! ### Stays of a driver: the mirror principle and the instantaneous hold -/

section Mirror

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A property that holds at `a` and fails at `b ≥ a` changes at some step. -/
lemma change_point {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ r, a ≤ r ∧ r < b ∧ P r ∧ ¬ P (r + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ b hab ih =>
    by_cases hPb : P b
    · exact ⟨b, hab, by omega, hPb, hb⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih hPb
      exact ⟨r, h1, by omega, h3, h4⟩

/-- **One upper entry per stay.**  In a cheapest run let `d` make no move in `(e, l)` and move into
`R` at `l`.  Then at most one step of `(e, l)` enters `twin R`: two entries (necessarily by the owner
`U` of `twin R`) would need, by the return property of `U`, an entry into `R` — a move of `d` —
between them. -/
theorem stay_entry_once (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R : Fin m}
    {e l : ℕ} (hlL : l < L) (hol : o l = some (d, R))
    (hstay : ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s))
    {c₀ c₁ : ℕ} {i₀ i₁ : Fin k} {s₀ s₁ : Fin m} (h0 : e < c₀) (h01 : c₀ < c₁) (h1 : c₁ < l)
    (ho0 : o c₀ = some (i₀, s₀)) (ho1 : o c₁ = some (i₁, s₁))
    (ht0 : I.twin s₀ = some R) (ht1 : I.twin s₁ = some R) : False := by
  have hR0 : I.twin R = some s₀ := hI _ _ ht0
  have hR1 : I.twin R = some s₁ := hI _ _ ht1
  have hs : s₁ = s₀ := by rw [hR0] at hR1; exact (Option.some.inj hR1).symm
  rw [hs] at ho1
  have hown0 : I.owner s₀ = i₀ := owner_mover hsh.1 (by omega) ho0
  have hown1 : I.owner s₀ = i₁ := owner_mover hsh.1 (by omega) ho1
  have hi : i₁ = i₀ := hown1.symm.trans hown0
  rw [hi] at ho1
  have a0 : conf (c₀ + 1) i₀ = s₀ := conf_after_move hsh.1 (by omega) ho0
  have a1 : conf (c₁ + 1) i₀ = s₀ := conf_after_move hsh.1 (by omega) ho1
  obtain ⟨t, ht1, ht2, i, s, hot, -, hts⟩ := hsh.retProp i₀ (c₀ + 1) (c₁ + 1) (by omega)
    (by rw [a0, a1]) c₁ (by omega) (by omega) s₀ ho1
  rw [a0] at hts
  have hsR : s = R := by
    have := hI _ _ hts
    rw [ht0] at this
    exact (Option.some.inj this).symm
  rw [hsR] at hot
  have hownR : I.owner R = d := owner_mover hsh.1 hlL hol
  have hownR' : I.owner R = i := owner_mover hsh.1 (by omega) hot
  have hid : i = d := hownR'.symm.trans hownR
  rw [hid] at hot
  exact hstay t (by omega) (by omega) R hot

/-- **Mirror window.**  In a cheapest run let `d` leave `R` for `T` at `e`, make no move in `(e, l)`
and return to `R` at `l` (a stay on a tooth, `d` a 2-state driver there).  Then `R` is twinned,
`R̂ = twin R`, and its owner `U ≠ d` enters `R̂` at exactly one step `f` of `(e, l)`: `U` sits on `R̂`
exactly during `(f, g]` for some `f < g < l`, and no other step of `(e, l)` enters `R̂`.  The upper
token's occupation of `R̂` is a single interval strictly inside the driver's stay. -/
theorem mirror_window (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R T : Fin m}
    {e l : ℕ} (hel : e < l) (hlL : l < L) (he : conf e d = R) (hoe : o e = some (d, T))
    (hol : o l = some (d, R)) (hstay : ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s)) :
    ∃ R' U f g, I.twin R = some R' ∧ U ≠ d ∧ e < f ∧ f < g ∧ g < l ∧ o f = some (U, R') ∧
      (∀ c, e < c → c ≤ l → (conf c U = R' ↔ f < c ∧ c ≤ g)) ∧
      (∀ c, e < c → c < l → c ≠ f → ∀ i s, o c = some (i, s) → I.twin s ≠ some R) := by
  have hl1 : conf (l + 1) d = R := conf_after_move hsh.1 hlL hol
  obtain ⟨f, hf1, hf2, U, R', hof, hUd, htw⟩ := hsh.retProp d e (l + 1) (by omega)
    (by rw [hl1, he]) e le_rfl (by omega) T hoe
  rw [he] at htw
  have hfe : f ≠ e := by
    rintro rfl; rw [hoe] at hof; exact hUd (Prod.mk.inj (Option.some.inj hof)).1.symm
  have hfl : f ≠ l := by
    rintro rfl; rw [hol] at hof; exact hUd (Prod.mk.inj (Option.some.inj hof)).1.symm
  have hRR : I.twin R = some R' := hI _ _ htw
  have hon : conf (f + 1) U = R' := conf_after_move hsh.1 (by omega) hof
  have hoffl : conf l U ≠ R' := by
    intro hc
    have hstep := hsh.1 l hlL
    rw [hol] at hstep
    exact hstep.1.2.2 U hUd (by rw [hc]; exact hRR)
  obtain ⟨g, hg1, hg2, hgon, hgoff⟩ := change_point (P := fun c => conf c U = R')
    (show f + 1 ≤ l by omega) hon hoffl
  have honce : ∀ c, e < c → c < l → c ≠ f → ∀ i s, o c = some (i, s) → I.twin s ≠ some R := by
    intro c h1 h2 hcf i s hos hts
    rcases Nat.lt_or_ge c f with hlt | hge
    · exact stay_entry_once hI hsh hlL hol hstay h1 hlt (by omega) hos hof hts htw
    · exact stay_entry_once hI hsh hlL hol hstay (by omega) (show f < c by omega) h2 hof hos htw hts
  refine ⟨R', U, f, g, hRR, hUd, by omega, by omega, by omega, hof, ?_, honce⟩
  intro c h1 h2
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · by_contra hcf
      push Not at hcf
      obtain ⟨t, ht1, ht2, i, s, hot, -, hts⟩ := hsh.retProp U c (f + 1) (by omega)
        (by rw [hon, hc]) f hcf (by omega) R' hof
      rw [hc] at hts
      have hsR : s = R := by
        have := hI _ _ hts
        rw [htw] at this
        exact (Option.some.inj this).symm
      rw [hsR] at hot
      have hid : i = d :=
        (owner_mover hsh.1 (by omega) hot).symm.trans (owner_mover hsh.1 hlL hol)
      rw [hid] at hot
      exact hstay t (by omega) (by omega) R hot
    · by_contra hcg
      push Not at hcg
      obtain ⟨r, hr1, hr2, hor⟩ := exists_entry hsh.1 (show g + 1 ≤ c by omega) (by omega) hgoff hc
      exact honce r (by omega) (by omega) (by omega) U R' hor htw
  · rintro ⟨hfc, hcg⟩
    by_contra hc
    obtain ⟨r, hr1, hr2, hor⟩ := exists_entry hsh.1 hcg (by omega) hc hgon
    exact honce r (by omega) (by omega) (by omega) U R' hor htw

/-- **Re-timing a driver off its tooth (the instantaneous hold).**  In a cheapest run let `d` leave
`R` for `T` at `e`, make no move in `(e, l)` and return to `R` at `l`, and let `τ ∈ (e, l]`.  If no
other token sits on `twin R` at `τ`, there is another cheapest run with the same ends and length
that passes through `update (conf τ) d R` — every other token as at `τ`, `d` at rest:
* either `d`'s entry is delayed to slot `τ - 1` (when the upper token has not yet entered `twin R`
  by `τ`; the run agrees with the old one from `τ` on),
* or `d`'s departure is advanced to slot `τ` (when the upper token has already left `twin R`; the
  run agrees with the old one up to `τ`).
So a driver is held at a moment only if its upper token sits on the twin of its rest state AT THAT
MOMENT; holds are instantaneous and cannot be stored in the driver. -/
theorem retime_off (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R T : Fin m}
    {e l τ : ℕ} (hlL : l < L) (he : conf e d = R) (hoe : o e = some (d, T))
    (hol : o l = some (d, R)) (hstay : ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s))
    (hτ1 : e < τ) (hτ2 : τ ≤ l) (hfree : ∀ j, j ≠ d → I.twin R ≠ some (conf τ j)) :
    ∃ conf' o', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧
      (∀ c, c ≤ L → ∃ c', c' ≤ L ∧ ∀ j, j ≠ d → conf' c j = conf c' j) ∧
      ((o' (τ - 1) = some (d, T) ∧ conf' (τ - 1) = Function.update (conf τ) d R ∧
          ∀ c, τ ≤ c → conf' c = conf c) ∨
        (o' τ = some (d, R) ∧ conf' (τ + 1) = Function.update (conf τ) d R ∧
          ∀ c, c ≤ τ → conf' c = conf c)) := by
  by_cases hent : ∃ c, e < c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ I.twin s = some R
  · obtain ⟨c₀, hc0, hc0τ, i₀, s₀, ho0, ht0⟩ := hent
    have hRs : I.twin R = some s₀ := hI _ _ ht0
    obtain ⟨hsh', h0, hL⟩ := adv_shortest hI hsh (a := τ) (b := l) hτ2 hlL hol (by
      intro c h1 h2 i s hos
      have hid : i ≠ d := fun hid => hstay c (by omega) h2 s (hid ▸ hos)
      refine ⟨hid, fun htw => ?_⟩
      have hci : conf c i = s₀ := by rw [hRs] at htw; exact (Option.some.inj htw).symm
      have hτi : conf τ i ≠ s₀ := fun h' => hfree i hid (by rw [h']; exact hRs)
      obtain ⟨r, hr1, hr2, hor⟩ := exists_entry hsh.1 h1 (by omega) hτi hci
      exact stay_entry_once hI hsh hlL hol hstay hc0 (show c₀ < r by omega) (by omega) ho0 hor
        ht0 ht0)
    refine ⟨_, _, hsh', h0, hL, fun c hc => advC_old hc, Or.inr ⟨?_, advC_succ hsh.1 hlL hol le_rfl hτ2,
      fun c hc => advC_out (Or.inl hc)⟩⟩
    simp [advO, hol]
  · push Not at hent
    obtain ⟨hsh', h0, hL⟩ := del_shortest hI hsh (a := e) (b := τ - 1) (by omega) (by omega) hoe (by
      intro c h1 h2 i s hos
      refine ⟨fun hid => hstay c h1 (by omega) s (hid ▸ hos), ?_⟩
      rw [he]; exact hent c h1 (by omega) i s hos)
    refine ⟨_, _, hsh', h0, hL, fun c hc => delC_old (by omega) hc,
      Or.inl ⟨?_, ?_, fun c hc => delC_out (Or.inr (by omega))⟩⟩
    · simp [delO, hoe]
    · rw [delC_at hsh.1 (by omega) hoe (by omega) le_rfl, he, show τ - 1 + 1 = τ by omega]

/-- **Certificate transfer (relay).**  Suppose that in EVERY cheapest run with the same ends and
length, `d` sits on `T` whenever the configuration lies in a class `Q` that does not look at `d`.
Then in every such run, at every moment `τ` of a stay of `d` on `T` (left from `R ≠ T`, back to `R`)
with `Q (conf τ)`, another token sits on `twin R`.  A 2-state driver therefore copies its required
hold windows one level up unchanged: holds are relayed, never shortened. -/
theorem cert_transfer (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R T : Fin m}
    {e l τ : ℕ} (hlL : l < L) (he : conf e d = R) (hoe : o e = some (d, T))
    (hol : o l = some (d, R)) (hstay : ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s))
    (hτ1 : e < τ) (hτ2 : τ ≤ l) (hRT : R ≠ T) (Q : Conf k m → Prop)
    (hQ : ∀ c x, Q c → Q (Function.update c d x))
    (hcert : ∀ conf' o', IsShortest I conf' o' L → conf' 0 = conf 0 → conf' L = conf L →
      ∀ t, t ≤ L → Q (conf' t) → conf' t d = T)
    (hQτ : Q (conf τ)) : ∃ j, j ≠ d ∧ I.twin R = some (conf τ j) := by
  by_contra hno
  push Not at hno
  obtain ⟨conf', o', hsh', h0, hL, -, hcase⟩ :=
    retime_off hI hsh hlL he hoe hol hstay hτ1 hτ2 hno
  rcases hcase with ⟨-, hc, -⟩ | ⟨-, hc, -⟩
  · have := hcert conf' o' hsh' h0 hL (τ - 1) (by omega) (by rw [hc]; exact hQ _ _ hQτ)
    rw [hc, Function.update_self] at this
    exact hRT this
  · have := hcert conf' o' hsh' h0 hL (τ + 1) (by omega) (by rw [hc]; exact hQ _ _ hQτ)
    rw [hc, Function.update_self] at this
    exact hRT this

/-- **Driver re-timing as a joint exchange (task form).**  At any moment `τ` of a 2-state stay of
`d`, either `d` is pinned at `τ` (a token sits on `twin R`), or there is a cheapest run with the same
ends passing through `update (conf τ) d R` in which every group `K` (the lower group in particular)
is a cheapest time-path of `K` against the rest (`jresched_ge`): the lower group may be rescheduled
against the re-timed driver, and no such rescheduling is cheaper. -/
theorem retime_group (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R T : Fin m}
    {e l τ : ℕ} (hlL : l < L) (he : conf e d = R) (hoe : o e = some (d, T))
    (hol : o l = some (d, R)) (hstay : ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s))
    (hτ1 : e < τ) (hτ2 : τ ≤ l) :
    (∃ j, j ≠ d ∧ I.twin R = some (conf τ j)) ∨
      ∃ conf' o' τ', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧ τ' ≤ L ∧
        conf' τ' = Function.update (conf τ) d R ∧
        ∀ (K : Finset (Fin k)) t₀ t₂ (C : ℕ → Conf k m), t₂ ≤ L → JResched I conf' o' K t₀ t₂ C →
          (kMv o' K t₀ t₂ L).card ≤ (jchg K C t₀ t₂ L).card := by
  by_cases hp : ∃ j, j ≠ d ∧ I.twin R = some (conf τ j)
  · exact Or.inl hp
  · push Not at hp
    obtain ⟨conf', o', hsh', h0, hL, -, hcase⟩ := retime_off hI hsh hlL he hoe hol hstay hτ1 hτ2 hp
    have hge : ∀ (K : Finset (Fin k)) t₀ t₂ (C : ℕ → Conf k m), t₂ ≤ L →
        JResched I conf' o' K t₀ t₂ C → (kMv o' K t₀ t₂ L).card ≤ (jchg K C t₀ t₂ L).card :=
      fun K t₀ t₂ C ht₂ hr => jresched_ge hI hsh' ht₂ hr
    rcases hcase with ⟨-, hc, -⟩ | ⟨-, hc, -⟩
    · exact Or.inr ⟨conf', o', τ - 1, hsh', h0, hL, by omega, hc, hge⟩
    · exact Or.inr ⟨conf', o', τ + 1, hsh', h0, hL, by omega, hc, hge⟩

/-- **Re-timing a driver, general stays.**  In a cheapest run let `d` leave `R` for `T` at `e`, make
no move in `(e, l)` and move from `T` to `R'` at `l` (`R'` may differ from `R`: hub centres, directed
cycles), and let `τ ∈ (e, l]`.  Then `d` is held at `τ` only by BOTH an eviction already made and a
blocker still to come: some step of `(e, τ)` enters `twin R`, AND some step of `[τ, l)` is a departure
from `twin R'` (a token sitting on `twin R'` at a time `≥ τ` leaves it before `l`).  Otherwise another
cheapest run with the same ends passes through `update (conf τ) d R` or `update (conf τ) d R'`.  For
`R' = R` the blocker is instantaneous (`retime_off`); for `R' ≠ R` it may lie in the future
("deferred hold"). -/
theorem retime_gen (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R T R' : Fin m}
    {e l τ : ℕ} (hlL : l < L) (he : conf e d = R) (hoe : o e = some (d, T))
    (hol : o l = some (d, R')) (hstay : ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s))
    (hτ1 : e < τ) (hτ2 : τ ≤ l) :
    ((∃ c, e < c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ I.twin s = some R) ∧
        (∃ c, τ ≤ c ∧ c < l ∧ ∃ i s, o c = some (i, s) ∧ I.twin R' = some (conf c i))) ∨
      ∃ conf' o' τ', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧ τ' ≤ L ∧
        (conf' τ' = Function.update (conf τ) d R ∨ conf' τ' = Function.update (conf τ) d R') := by
  by_cases hent : ∃ c, e < c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ I.twin s = some R
  · by_cases hdep : ∃ c, τ ≤ c ∧ c < l ∧ ∃ i s, o c = some (i, s) ∧ I.twin R' = some (conf c i)
    · exact Or.inl ⟨hent, hdep⟩
    · push Not at hdep
      obtain ⟨hsh', h0, hL⟩ := adv_shortest hI hsh (a := τ) (b := l) hτ2 hlL hol (by
        intro c h1 h2 i s hos
        exact ⟨fun hid => hstay c (by omega) h2 s (hid ▸ hos), hdep c h1 h2 i s hos⟩)
      exact Or.inr ⟨_, _, τ + 1, hsh', h0, hL, by omega,
        Or.inr (advC_succ hsh.1 hlL hol le_rfl hτ2)⟩
  · push Not at hent
    obtain ⟨hsh', h0, hL⟩ := del_shortest hI hsh (a := e) (b := τ - 1) (by omega) (by omega) hoe (by
      intro c h1 h2 i s hos
      refine ⟨fun hid => hstay c h1 (by omega) s (hid ▸ hos), ?_⟩
      rw [he]; exact hent c h1 (by omega) i s hos)
    refine Or.inr ⟨_, _, τ - 1, hsh', h0, hL, by omega, Or.inl ?_⟩
    rw [delC_at hsh.1 (by omega) hoe (by omega) le_rfl, he, show τ - 1 + 1 = τ by omega]

/-- **Advancing two consecutive moves.**  In a cheapest run let `d` move into `C` at `l` and from
`C` into `A` at `l₂ > l`, with no other move of `d` in `[τ, l₂)`.  If no step of `[τ, l)` is a
departure from `twin C` and no step of `[τ, l₂)` other than `l` is a departure from `twin A`, then
both moves can be advanced to the slots `τ, τ + 1`: another cheapest run with the same ends passes
through `update (conf τ) d A` (all other tokens as at `τ`). -/
theorem adv2_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {C A : Fin m}
    {τ l l₂ : ℕ} (hτl : τ ≤ l) (hll : l < l₂) (hl₂L : l₂ < L) (hol : o l = some (d, C))
    (hol₂ : o l₂ = some (d, A))
    (hblk : ∀ c, τ ≤ c → c < l₂ → c ≠ l → ∀ i s, o c = some (i, s) → i ≠ d ∧
      I.twin A ≠ some (conf c i) ∧ (c < l → I.twin C ≠ some (conf c i))) :
    ∃ conf' o', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧
      conf' (τ + 2) = Function.update (conf τ) d A := by
  obtain ⟨hsh1, h01, hL1⟩ := adv_shortest hI hsh (a := τ) (b := l) hτl (by omega) hol (by
    intro c h1 h2 i s hos
    obtain ⟨hid, -, hC⟩ := hblk c h1 (by omega) (by omega) i s hos
    exact ⟨hid, hC h2⟩)
  have ho2 : advO o τ l l₂ = some (d, A) := by
    simp [advO, show l₂ ≠ τ by omega, show ¬ l₂ ≤ l by omega, hol₂]
  obtain ⟨hsh2, h02, hL2⟩ := adv_shortest hI hsh1 (a := τ + 1) (b := l₂) (by omega) hl₂L ho2 (by
    intro c h1 h2 i s hos
    by_cases hcl : c ≤ l
    · have e1 : advO o τ l c = o (c - 1) := by
        simp [advO, show c ≠ τ by omega, show τ < c by omega, hcl]
      rw [e1] at hos
      obtain ⟨hid, hA, -⟩ := hblk (c - 1) (by omega) (by omega) (by omega) i s hos
      refine ⟨hid, ?_⟩
      have e2 : advC conf d C τ l c = Function.update (conf (c - 1)) d C := by
        simp [advC, show τ < c by omega, hcl]
      rw [e2, Function.update_of_ne hid]; exact hA
    · have e1 : advO o τ l c = o c := by
        simp [advO, show c ≠ τ by omega, hcl]
      rw [e1] at hos
      obtain ⟨hid, hA, -⟩ := hblk c (by omega) h2 (by omega) i s hos
      exact ⟨hid, by rw [advC_out (Or.inr (by omega))]; exact hA⟩)
  refine ⟨_, _, hsh2, by rw [h02, h01], by rw [hL2, hL1], ?_⟩
  rw [advC_succ hsh1.1 hl₂L ho2 (c := τ + 1) le_rfl (by omega),
    advC_succ hsh.1 (by omega) hol (c := τ) le_rfl hτl, Function.update_idem]

/-- **Deferred holds of a lap relay.**  In a cheapest run let `d` leave `R` for `B` at `e`, stay on
`B` during `(e, l]`, move `B → C` at `l` and `C → A` at `l₂` (e.g. a directed triangle
`A → B → C → A` with `R = A`), and let `τ ∈ (e, l]`.  Then either `d` can be re-timed off `B` at `τ`
(another cheapest run passes through `update (conf τ) d R` or `update (conf τ) d A`, all other
tokens as at `τ`), or `d` is held at `τ` by an eviction already made (an entry into `twin R` in
`(e, τ)`) together with a PENDING visit: a departure from `twin C` in `[τ, l)` or from `twin A` in
`[τ, l₂)`.  This is the right statement for PATHS (`A ≠ R`, the driver does not come back); for a
lap returning to `R = A` the pending visit to `twin C` does not hold (`lap3_off`). -/
theorem lap_retime (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R B C A : Fin m}
    {e l l₂ τ : ℕ} (hll : l < l₂) (hl₂L : l₂ < L) (he : conf e d = R) (hoe : o e = some (d, B))
    (hol : o l = some (d, C)) (hol₂ : o l₂ = some (d, A))
    (hstay : ∀ c, e < c → c < l₂ → c ≠ l → ∀ s, o c ≠ some (d, s)) (hτ1 : e < τ) (hτ2 : τ ≤ l) :
    (∃ conf' o' τ', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧ τ' ≤ L ∧
        (conf' τ' = Function.update (conf τ) d R ∨ conf' τ' = Function.update (conf τ) d A)) ∨
      ((∃ c, e < c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ I.twin s = some R) ∧
        ((∃ c, τ ≤ c ∧ c < l ∧ ∃ i s, o c = some (i, s) ∧ I.twin C = some (conf c i)) ∨
          (∃ c, τ ≤ c ∧ c < l₂ ∧ c ≠ l ∧ ∃ i s, o c = some (i, s) ∧
            I.twin A = some (conf c i)))) := by
  by_cases hent : ∃ c, e < c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ I.twin s = some R
  · by_cases hdep : (∃ c, τ ≤ c ∧ c < l ∧ ∃ i s, o c = some (i, s) ∧ I.twin C = some (conf c i)) ∨
        (∃ c, τ ≤ c ∧ c < l₂ ∧ c ≠ l ∧ ∃ i s, o c = some (i, s) ∧ I.twin A = some (conf c i))
    · exact Or.inr ⟨hent, hdep⟩
    · push Not at hdep
      obtain ⟨hC, hA⟩ := hdep
      obtain ⟨conf', o', hsh', h0, hL, hc⟩ := adv2_shortest hI hsh hτ2 hll hl₂L hol hol₂ (by
        intro c h1 h2 hcl i s hos
        refine ⟨fun hid => hstay c (by omega) h2 hcl s (hid ▸ hos), hA c h1 h2 hcl i s hos,
          fun hc => hC c h1 hc i s hos⟩)
      exact Or.inl ⟨conf', o', τ + 2, hsh', h0, hL, by omega, Or.inr hc⟩
  · push Not at hent
    obtain ⟨hsh', h0, hL⟩ := del_shortest hI hsh (a := e) (b := τ - 1) (by omega) (by omega) hoe (by
      intro c h1 h2 i s hos
      refine ⟨fun hid => hstay c h1 (by omega) (by omega) s (hid ▸ hos), ?_⟩
      rw [he]; exact hent c h1 (by omega) i s hos)
    refine Or.inl ⟨_, _, τ - 1, hsh', h0, hL, by omega, Or.inl ?_⟩
    rw [delC_at hsh.1 (by omega) hoe (by omega) le_rfl, he, show τ - 1 + 1 = τ by omega]

/-- At most one entry into `twin R` while its owner's partner `d` does not re-enter `R`
(general form of `stay_entry_once`: `d` may move, but not into `R`). -/
theorem twin_entry_once (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R : Fin m}
    {e l : ℕ} (hlL : l ≤ L) (hown : I.owner R = d) (hnoR : ∀ c, e < c → c < l → o c ≠ some (d, R))
    {c₀ c₁ : ℕ} {i₀ i₁ : Fin k} {s₀ s₁ : Fin m} (h0 : e < c₀) (h01 : c₀ < c₁) (h1 : c₁ < l)
    (ho0 : o c₀ = some (i₀, s₀)) (ho1 : o c₁ = some (i₁, s₁))
    (ht0 : I.twin s₀ = some R) (ht1 : I.twin s₁ = some R) : False := by
  have hR0 : I.twin R = some s₀ := hI _ _ ht0
  have hR1 : I.twin R = some s₁ := hI _ _ ht1
  have hs : s₁ = s₀ := by rw [hR0] at hR1; exact (Option.some.inj hR1).symm
  rw [hs] at ho1
  have hi : i₁ = i₀ :=
    (owner_mover hsh.1 (by omega) ho1).symm.trans (owner_mover hsh.1 (by omega) ho0)
  rw [hi] at ho1
  have a0 : conf (c₀ + 1) i₀ = s₀ := conf_after_move hsh.1 (by omega) ho0
  have a1 : conf (c₁ + 1) i₀ = s₀ := conf_after_move hsh.1 (by omega) ho1
  obtain ⟨t, ht1, ht2, i, s, hot, -, hts⟩ := hsh.retProp i₀ (c₀ + 1) (c₁ + 1) (by omega)
    (by rw [a0, a1]) c₁ (by omega) (by omega) s₀ ho1
  rw [a0] at hts
  have hsR : s = R := by
    have := hI _ _ hts
    rw [ht0] at this
    exact (Option.some.inj this).symm
  rw [hsR] at hot
  have hid : i = d := (owner_mover hsh.1 (by omega) hot).symm.trans hown
  rw [hid] at hot
  exact hnoR t (by omega) (by omega) hot

/-- **Lap relays are held instantaneously, too.**  In a cheapest run let `d` run a directed
triangle lap from `A`: `A → B` at `e`, `B → C` at `l`, `C → A` at `b` (`C ≠ A`), with no other move
of `d` in `(e, b)`, and let `τ ∈ (e, l]` (`d` on the tooth `B`).  If at `τ` no other token sits on
`twin A` or on `twin C`, another cheapest run with the same ends and length passes through
`update (conf τ) d A`: either the departure from `A` is delayed past `τ` (the eviction from `A` has
not happened yet), or the rest of the lap `B → C → A` is played at `τ, τ + 1` (it has happened, and
by the return property the owner of `twin A` does not come back before `d` does; a PENDING visit to
`twin C` does not block, because `d` passes `C` for one step only).  So the deferred holds of
`lap_retime` are not real for laps: a lap relay is held at `τ` only by a token sitting, at `τ`, on
the twin of a state of the rest of its lap. -/
theorem lap3_off (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {A B C : Fin m}
    {e l b τ : ℕ} (hlb : l < b) (hbL : b < L) (hCA : C ≠ A) (he : conf e d = A)
    (hoe : o e = some (d, B)) (hol : o l = some (d, C)) (hob : o b = some (d, A))
    (hnod : ∀ c, e < c → c < b → c ≠ l → ∀ s, o c ≠ some (d, s)) (hτ1 : e < τ) (hτ2 : τ ≤ l)
    (hfA : ∀ j, j ≠ d → I.twin A ≠ some (conf τ j))
    (hfC : ∀ j, j ≠ d → I.twin C ≠ some (conf τ j)) :
    ∃ conf' o' τ', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧ τ' ≤ L ∧
      conf' τ' = Function.update (conf τ) d A := by
  by_cases hent : ∃ c, e < c ∧ c < τ ∧ ∃ i s, o c = some (i, s) ∧ I.twin s = some A
  · obtain ⟨c₀, hc0, hc0τ, i₀, s₀, ho0, ht0⟩ := hent
    have hown : I.owner A = d := owner_mover hsh.1 hbL hob
    have hnoA : ∀ c, e < c → c < b → o c ≠ some (d, A) := by
      intro c h1 h2 hc
      by_cases hcl : c = l
      · rw [hcl, hol] at hc
        exact hCA (Prod.mk.inj (Option.some.inj hc)).2
      · exact hnod c h1 h2 hcl A hc
    obtain ⟨hsh', h0, hL⟩ := pair_shortest hsh hτ2 hlb hbL hol hob
      (fun c h1 h2 hcl s hs => hnod c (by omega) h2 hcl s hs) hfC hfA (by
        intro c h1 h2 hcl i s hos hts
        exact twin_entry_once hI hsh hbL.le hown hnoA hc0 (show c₀ < c by omega) h2 ho0 hos ht0 hts)
    refine ⟨_, _, τ + 2, hsh', h0, hL, by omega, ?_⟩
    rw [pairC_mid hsh.1 hτ2 hlb hbL hob (C := C) (c := τ + 2) (by omega) (by omega)]
    by_cases hτl : τ + 2 ≤ l + 1
    · simp [hτl]
    · have hlt : l = τ := by omega
      have hstep := hsh.1 l (by omega)
      rw [hol] at hstep
      simp only [hτl, ite_false, show τ + 2 - 1 = τ + 1 by omega]
      rw [← hlt, hstep.2, Function.update_idem]
  · push Not at hent
    obtain ⟨hsh', h0, hL⟩ := del_shortest hI hsh (a := e) (b := τ - 1) (by omega) (by omega) hoe (by
      intro c h1 h2 i s hos
      refine ⟨fun hid => hnod c h1 (by omega) (by omega) s (hid ▸ hos), ?_⟩
      rw [he]; exact hent c h1 (by omega) i s hos)
    refine ⟨_, _, τ - 1, hsh', h0, hL, by omega, ?_⟩
    rw [delC_at hsh.1 (by omega) hoe (by omega) le_rfl, he, show τ - 1 + 1 = τ by omega]

end Mirror

/-! ### Two 2-state drivers: covering -/

section Cover

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A cheapest run makes no move onto the state the mover already occupies. -/
theorem no_self_move (hsh : IsShortest I conf o L) {c : ℕ} (hc : c < L) {d : Fin k} {s : Fin m}
    (hoc : o c = some (d, s)) : conf c d ≠ s := by
  classical
  intro hcs
  have hrun : IsRun I conf (Function.update o c none) L := by
    intro t ht
    by_cases htc : t = c
    · subst htc
      have hstep := hsh.1 t ht
      rw [hoc] at hstep
      simp only [Function.update_self]
      rw [hstep.2, Function.update_eq_self_iff.2 hcs.symm]
    · rw [Function.update_of_ne htc]; exact hsh.1 t ht
  have hle := hsh.2 _ ⟨conf, _, L, hrun, rfl, rfl, rfl⟩
  have hlt : nMoves (Function.update o c none) L < nMoves o L := by
    unfold nMoves
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c, ?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨hu.1, fun hn => hu.2 ?_⟩
      by_cases huc : u = c
      · subst huc; simp
      · rw [Function.update_of_ne huc]; exact hn
    · simp [hc, hoc]
    · simp
  omega

/-- A change of `d`'s state at step `c` is a move of `d` to its new state. -/
lemma step_change (h : IsRun I conf o L) {c : ℕ} (hc : c < L) {d : Fin k}
    (hne : conf (c + 1) d ≠ conf c d) : o c = some (d, conf (c + 1) d) := by
  have hstep := h c hc
  cases hoc : o c with
  | none => rw [hoc] at hstep; rw [hstep] at hne; exact absurd rfl hne
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hoc] at hstep
    by_cases hid : i = d
    · subst hid; rw [hstep.2, Function.update_self]
    · rw [hstep.2, Function.update_of_ne (Ne.symm hid)] at hne; exact absurd rfl hne

/-- **Stays of a 2-state driver.**  If `d` only ever sits on `R` or `T`, starts and ends on `R`, and
sits on `T` at `τ`, then `τ` lies in a stay: `d` moves `R → T` at some `e < τ`, `T → R` at some
`l ≥ τ`, and does not move in between (cheapest runs make no self-moves). -/
theorem stay_of (hsh : IsShortest I conf o L) {d : Fin k} {R T : Fin m} (hRT : R ≠ T)
    (h2s : ∀ c, c ≤ L → conf c d = R ∨ conf c d = T) (h0 : conf 0 d = R) (hL : conf L d = R)
    {τ : ℕ} (hτL : τ ≤ L) (hτ : conf τ d = T) :
    ∃ e l, e < τ ∧ τ ≤ l ∧ l < L ∧ conf e d = R ∧ o e = some (d, T) ∧ o l = some (d, R) ∧
      ∀ c, e < c → c < l → ∀ s, o c ≠ some (d, s) := by
  classical
  have hτ0 : 0 < τ := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; rw [h0] at hτ; exact absurd hτ hRT
    · exact h
  have hτL' : τ < L := by
    rcases Nat.lt_or_ge τ L with h | h
    · exact h
    · have : τ = L := by omega
      subst this; rw [hL] at hτ; exact absurd hτ hRT
  set S := (Finset.range τ).filter (fun c => conf c d = R) with hSdef
  have hS : S.Nonempty := ⟨0, by simp [hSdef, hτ0, h0]⟩
  set e := S.max' hS with hedef
  have heS : e ∈ S := S.max'_mem hS
  simp only [hSdef, Finset.mem_filter, Finset.mem_range] at heS
  have hT1 : ∀ c, e < c → c ≤ τ → conf c d = T := by
    intro c h1 h2
    rcases Nat.lt_or_ge c τ with hcτ | hcτ
    · rcases h2s c (by omega) with hR | hT
      · have : c ∈ S := by simp [hSdef, hcτ, hR]
        have := S.le_max' c this
        omega
      · exact hT
    · have : c = τ := by omega
      rw [this]; exact hτ
  have hex : ∃ n, τ + n < L ∧ conf (τ + n + 1) d = R :=
    ⟨L - τ - 1, by omega, by rw [show τ + (L - τ - 1) + 1 = L by omega]; exact hL⟩
  set n₀ := Nat.find hex with hn₀
  obtain ⟨hn₀L, hn₀R⟩ := Nat.find_spec hex
  have hT2 : ∀ c, τ ≤ c → c ≤ τ + n₀ → conf c d = T := by
    intro c h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]; exact hτ
    · have hmin := Nat.find_min hex (show c - 1 - τ < n₀ by omega)
      rcases h2s c (by omega) with hR | hT
      · exact absurd ⟨by omega, by rw [show τ + (c - 1 - τ) + 1 = c by omega]; exact hR⟩ hmin
      · exact hT
  have hTall : ∀ c, e < c → c ≤ τ + n₀ → conf c d = T := by
    intro c h1 h2
    rcases Nat.lt_or_ge c τ with h | h
    · exact hT1 c h1 h.le
    · exact hT2 c h h2
  refine ⟨e, τ + n₀, heS.1, by omega, hn₀L, heS.2, ?_, ?_, ?_⟩
  · have hne : conf (e + 1) d ≠ conf e d := by
      rw [hTall (e + 1) (by omega) (by omega), heS.2]; exact Ne.symm hRT
    have := step_change hsh.1 (by omega) hne
    rwa [hTall (e + 1) (by omega) (by omega)] at this
  · have hne : conf (τ + n₀ + 1) d ≠ conf (τ + n₀) d := by
      rw [hn₀R, hTall (τ + n₀) (by omega) le_rfl]; exact hRT
    have := step_change hsh.1 hn₀L hne
    rwa [hn₀R] at this
  · intro c h1 h2 s hos
    have hc1 : conf (c + 1) d = s := conf_after_move hsh.1 (by omega) hos
    rw [hTall (c + 1) (by omega) (by omega)] at hc1
    exact no_self_move hsh (by omega) hos (by rw [hTall c h1 (by omega), hc1])

/-- **Re-timing a 2-state driver to rest.**  If `d` only ever sits on `R` or `T`, starts and ends on
`R`, and no other token sits on `twin R` at `τ`, then another cheapest run with the same ends and
length passes through `update (conf τ) d R`, and in it the other tokens are always in old
configurations. -/
theorem retime_rest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {d : Fin k} {R T : Fin m}
    (hRT : R ≠ T) (h2s : ∀ c, c ≤ L → conf c d = R ∨ conf c d = T) (h0 : conf 0 d = R)
    (hL : conf L d = R) {τ : ℕ} (hτL : τ ≤ L) (hfree : ∀ j, j ≠ d → I.twin R ≠ some (conf τ j)) :
    ∃ conf' o' τ', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧ τ' ≤ L ∧
      conf' τ' = Function.update (conf τ) d R ∧
      ∀ c, c ≤ L → ∃ c', c' ≤ L ∧ ∀ j, j ≠ d → conf' c j = conf c' j := by
  rcases h2s τ hτL with hR | hT
  · exact ⟨conf, o, τ, hsh, rfl, rfl, hτL, (Function.update_eq_self_iff.2 hR.symm).symm,
      fun c hc => ⟨c, hc, fun _ _ => rfl⟩⟩
  · obtain ⟨e, l, h1, h2, hlL, he, hoe, hol, hstay⟩ := stay_of hsh hRT h2s h0 hL hτL hT
    obtain ⟨conf', o', hsh', h0', hL', hold, hcase⟩ :=
      retime_off hI hsh hlL he hoe hol hstay h1 h2 hfree
    rcases hcase with ⟨-, hc, -⟩ | ⟨-, hc, -⟩
    · exact ⟨conf', o', τ - 1, hsh', h0', hL', by omega, hc, hold⟩
    · exact ⟨conf', o', τ + 1, hsh', h0', hL', by omega, hc, hold⟩

/-- **Two 2-state drivers to rest at once.**  Let `t₁ ≠ t₂` be 2-state drivers (`R₁ ↔ T₁`,
`R₂ ↔ T₂`), both at rest at the start and the end, with `R₁, R₂` not twinned to each other.  If at `τ`
no other token sits on `twin R₁` and none on `twin R₂`, another cheapest run with the same ends and
length passes through the configuration of `τ` with BOTH drivers at rest. -/
theorem both_rest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {t₁ t₂ : Fin k} (h12 : t₁ ≠ t₂)
    {R₁ T₁ R₂ T₂ : Fin m} (hRT₁ : R₁ ≠ T₁) (hRT₂ : R₂ ≠ T₂)
    (h2s₁ : ∀ c, c ≤ L → conf c t₁ = R₁ ∨ conf c t₁ = T₁)
    (h2s₂ : ∀ c, c ≤ L → conf c t₂ = R₂ ∨ conf c t₂ = T₂)
    (h0₁ : conf 0 t₁ = R₁) (hL₁ : conf L t₁ = R₁) (h0₂ : conf 0 t₂ = R₂) (hL₂ : conf L t₂ = R₂)
    (hRR : I.twin R₂ ≠ some R₁) {τ : ℕ} (hτL : τ ≤ L)
    (hfree₁ : ∀ j, j ≠ t₁ → I.twin R₁ ≠ some (conf τ j))
    (hfree₂ : ∀ j, j ≠ t₂ → I.twin R₂ ≠ some (conf τ j)) :
    ∃ conf' o' τ', IsShortest I conf' o' L ∧ conf' 0 = conf 0 ∧ conf' L = conf L ∧ τ' ≤ L ∧
      conf' τ' = Function.update (Function.update (conf τ) t₁ R₁) t₂ R₂ := by
  obtain ⟨c₁, o₁, τ₁, hsh₁, h0', hL', hτ₁, hc₁, hold₁⟩ :=
    retime_rest hI hsh hRT₁ h2s₁ h0₁ hL₁ hτL hfree₁
  have h2s₂' : ∀ c, c ≤ L → c₁ c t₂ = R₂ ∨ c₁ c t₂ = T₂ := by
    intro c hc
    obtain ⟨c', hc', hj⟩ := hold₁ c hc
    rw [hj t₂ (Ne.symm h12)]; exact h2s₂ c' hc'
  obtain ⟨c₂, o₂, τ₂, hsh₂, h0'', hL'', hτ₂, hc₂, -⟩ :=
    retime_rest hI hsh₁ hRT₂ h2s₂' (by rw [h0']; exact h0₂) (by rw [hL']; exact hL₂) hτ₁ (by
      intro j hj
      rw [hc₁]
      by_cases hj1 : j = t₁
      · subst hj1; rw [Function.update_self]; exact hRR
      · rw [Function.update_of_ne hj1]; exact hfree₂ j hj)
  exact ⟨c₂, o₂, τ₂, hsh₂, by rw [h0'', h0'], by rw [hL'', hL'], hτ₂, by rw [hc₂, hc₁]⟩

/-- **Covering (stack obstruction for 2-state drivers).**  Suppose that in EVERY cheapest run with
the same ends and length, the two 2-state drivers `t₁, t₂` are never at rest simultaneously while
the configuration is in a class `Q` that does not look at them — the hold pattern of the hub gear's
evictors, whose stays overlap alternately because every tooth entry is a pin.  Then in every such
run, at every moment `τ` with `Q (conf τ)`, some token sits on `twin R₁` or on `twin R₂`: the
uppers' teeth `twin R₁`, `twin R₂` are COVERED at all times.  In particular, at a moment where every
upper token sits on a state twinned inside its own gear (a pin of a bare upper gear), the hold
pattern is impossible. -/
theorem cover (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {t₁ t₂ : Fin k} (h12 : t₁ ≠ t₂)
    {R₁ T₁ R₂ T₂ : Fin m} (hRT₁ : R₁ ≠ T₁) (hRT₂ : R₂ ≠ T₂)
    (h2s₁ : ∀ c, c ≤ L → conf c t₁ = R₁ ∨ conf c t₁ = T₁)
    (h2s₂ : ∀ c, c ≤ L → conf c t₂ = R₂ ∨ conf c t₂ = T₂)
    (h0₁ : conf 0 t₁ = R₁) (hL₁ : conf L t₁ = R₁) (h0₂ : conf 0 t₂ = R₂) (hL₂ : conf L t₂ = R₂)
    (hRR : I.twin R₂ ≠ some R₁) (Q : Conf k m → Prop)
    (hQ : ∀ c x y, Q c → Q (Function.update (Function.update c t₁ x) t₂ y))
    (hcert : ∀ conf' o', IsShortest I conf' o' L → conf' 0 = conf 0 → conf' L = conf L →
      ∀ c, c ≤ L → Q (conf' c) → ¬ (conf' c t₁ = R₁ ∧ conf' c t₂ = R₂))
    {τ : ℕ} (hτL : τ ≤ L) (hQτ : Q (conf τ)) :
    (∃ j, j ≠ t₁ ∧ I.twin R₁ = some (conf τ j)) ∨ (∃ j, j ≠ t₂ ∧ I.twin R₂ = some (conf τ j)) := by
  by_contra hno
  push Not at hno
  obtain ⟨hf₁, hf₂⟩ := hno
  obtain ⟨conf', o', τ', hsh', h0, hL, hτ', hc⟩ := both_rest hI hsh h12 hRT₁ hRT₂ h2s₁ h2s₂ h0₁
    hL₁ h0₂ hL₂ hRR hτL hf₁ hf₂
  apply hcert conf' o' hsh' h0 hL τ' hτ' (by rw [hc]; exact hQ _ _ _ hQτ)
  rw [hc]
  exact ⟨by rw [Function.update_of_ne h12, Function.update_self], by rw [Function.update_self]⟩

end Cover

/-! ### Pins of the hub gear -/

section HubPin

variable {I : Inst k m}

/-- **Pin of the hub gear.**  In a valid configuration of the hub gear (`w ∈ {P', x}`,
`z ∈ {y₁, P, y₂}`, `v ∈ {X̄, X, X̄'}`; locks `P ~ P'`, `x ~ X`, `X̄ ~ T̄`, `X̄' ~ T̄'`, `y₁ ~ Y₁`) in which
`t` sits on `T̄`, `t'` on `T̄'` and `u` on `Y₁`, the group is pinned at `(P', y₂, X)`.  (With `Y₂` for
`Y₁` and the roles of `y₁, y₂` swapped this is the other pin.) -/
theorem hub_pin {c : Conf k m} (hv : Valid I c) {w z v t t' u : Fin k}
    {P P' x X y₁ y₂ Y₁ Xb Xb' Tb Tb' : Fin m} (hwz : w ≠ z) (hwv : w ≠ v) (hvt : v ≠ t)
    (hvt' : v ≠ t') (hzu : z ≠ u) (tT : I.twin Tb = some Xb) (tT' : I.twin Tb' = some Xb')
    (tY : I.twin Y₁ = some y₁) (tX : I.twin X = some x) (tP' : I.twin P' = some P)
    (hw : c w = P' ∨ c w = x) (hz : c z = y₁ ∨ c z = P ∨ c z = y₂)
    (hvv : c v = Xb ∨ c v = X ∨ c v = Xb') (ht : c t = Tb) (ht' : c t' = Tb') (hu : c u = Y₁) :
    c v = X ∧ c w = P' ∧ c z = y₂ := by
  have h1 : c v ≠ Xb := fun h => hv t v (Ne.symm hvt) (by rw [ht, tT, h])
  have h2 : c v ≠ Xb' := fun h => hv t' v (Ne.symm hvt') (by rw [ht', tT', h])
  have hvX : c v = X := by tauto
  have h3 : c w ≠ x := fun h => hv v w (Ne.symm hwv) (by rw [hvX, tX, h])
  have hwP : c w = P' := by tauto
  have h4 : c z ≠ P := fun h => hv w z hwz (by rw [hwP, tP', h])
  have h5 : c z ≠ y₁ := fun h => hv u z (Ne.symm hzu) (by rw [hu, tY, h])
  exact ⟨hvX, hwP, by tauto⟩

end HubPin

end ZeroPlayer
end MX
