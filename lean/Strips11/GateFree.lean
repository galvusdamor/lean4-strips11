/-
  `M2Delta` WITHOUT `NoGate`: THE GATE CHARGE IS ZERO.

  Main result (`minLen_le_sq_add_cycle_writes_noGate`), compare with
  `M2Delta.minLen_le_sq_add_cycle_writes`:

      SrcMap T g  ->  NoSelf T  ->  T.Solves pi  ->  pi.length = minLen T  ->  (B : Nat)
        ->  (forall v, IsCyclePoint g v -> wcnt pi v <= B)
        ->  minLen T <= n * n + n * B

  `NoGate` is dropped, no charge per gate pair is needed, and `NoIdle` is not used.
  One hypothesis is ADDED: `T.Solves pi` (see `ledger_gap` for the machine-checked reason
  that `Valid + NoIdle + length = minLen` does not imply it).

  THE MECHANISM.  `M2Delta` derives the per-position re-feed law
  `wcnt v <= wcnt (g v) + 1` by making the second of two consecutive writes of `v` IDLE
  (`between_writes_pre_eq` + `between_writes_idle`), which is the only use of `NoGate`.
  The idleness is not needed: the earlier write is DELETABLE.  Two consecutive writes of `v`
  with no READ of `v` between them are a "bad pair"; deleting the earlier one keeps every
  step of the gap applicable (they read and write positions other than `v`), keeps the later
  write applicable (`b.pre.var = g v != v` by `NoSelf`) and leaves the SAME final state, so
  a shortest plan of a solvable task cannot contain one.  Hence

      wcnt v <= (#reads of v) + 1 = 1 + sum over {w : g w = v} of wcnt w,

  for EVERY position, gate or not.  (`SrcMap` is used only for the second equality.)

  THE TELESCOPING.  Write `d v` for the distance from `v` to the `g`-cycle.  Weighting the
  per-position law by `d` and summing over the transient positions gives
  `A <= D + Y`, and the fibre sum plus the pointwise identity
  `(if g w transient then d (g w) else 0) * mu w + mu w = d w * mu w`
  (the depth drops by one, or the position has depth one and contributes `mu` on the left)
  gives `Y + M = A`; so `M <= D <= |transient| * (n-1) <= n * n`.  Cycle positions cost
  `<= n * B`.  Total: `minLen <= n * n + n * B`.

  WHERE THE CONTENT IS.  `minLen_le_mul_add_of_injective`: for an INJECTIVE `g` every
  position is on a cycle and `minLen <= n * B` with no hypothesis on the task at all.
  So everything is in a non-injective `g`, i.e. in the transient positions.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.

  Companion: `RESULT.md` in this directory (proof map, hypothesis ledger, computations).
-/

import Strips11.M2Delta

namespace Strips11

open Strips11.Witness
open Strips11.M2Delta

namespace M5Gate

variable {n : ℕ}

/-! ### The read count and the bad pair -/

/-- Number of steps of `π` that READ the variable `v`. -/
def rcnt (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  (π.filter (fun a => a.pre.var = v)).length

theorem rcnt_nil (v : Fin n) : rcnt ([] : List (Action (Fin n))) v = 0 := rfl

theorem wcnt_nil' (v : Fin n) : wcnt ([] : List (Action (Fin n))) v = 0 := M2Delta.wcnt_nil v

theorem rcnt_cons' (a : Action (Fin n)) (t : List (Action (Fin n))) (v : Fin n) :
    rcnt (a :: t) v = rcnt t v + (if a.pre.var = v then 1 else 0) := by
  simp only [rcnt, List.filter_cons]
  by_cases h : a.pre.var = v <;> simp [h]

theorem wcnt_cons'' (a : Action (Fin n)) (t : List (Action (Fin n))) (v : Fin n) :
    wcnt (a :: t) v = (if a.eff.var = v then 1 else 0) + wcnt t v := by
  rw [M2Delta.wcnt_cons' a t v]; omega

/-- **A bad pair**: two consecutive writes of `v` with no read of `v` between them. -/
def BadPair (v : Fin n) (π : List (Action (Fin n))) : Prop :=
  ∃ (α : List (Action (Fin n))) (a : Action (Fin n)) (β : List (Action (Fin n)))
    (b : Action (Fin n)) (γ : List (Action (Fin n))),
    π = α ++ (a :: (β ++ (b :: γ))) ∧ a.eff.var = v ∧ b.eff.var = v ∧
      (∀ z ∈ β, z.eff.var ≠ v) ∧ (∀ z ∈ β, z.pre.var ≠ v)

/-- A bad pair survives the addition of a prefix. -/
theorem BadPair.append_left {v : Fin n} {π : List (Action (Fin n))}
    (h : BadPair v π) (ρ : List (Action (Fin n))) : BadPair v (ρ ++ π) := by
  obtain ⟨α, a, β, b, γ, heq, h1, h2, h3, h4⟩ := h
  exact ⟨ρ ++ α, a, β, b, γ, by rw [heq]; simp [List.append_assoc], h1, h2, h3, h4⟩

/-! ### The counting lemma: writes are matched by reads -/

/-- **The counting lemma, simultaneous form.**  (I) With no bad pair, the writes of `v` are
matched injectively to reads of `v`, except for the first one.  (II) If a write of `v` is
pending (no read of `v` since), then EVERY write of `v` in the remainder is paid for by a read
of `v` in the remainder. -/
theorem wcnt_rcnt_aux (v : Fin n) :
    ∀ (π : List (Action (Fin n))),
      (¬ BadPair v π → wcnt π v ≤ rcnt π v + 1) ∧
      (∀ (ρ : List (Action (Fin n))) (a : Action (Fin n)),
        a.eff.var = v → (∀ z ∈ ρ, z.eff.var ≠ v ∧ z.pre.var ≠ v) →
        ¬ BadPair v (a :: ρ ++ π) → wcnt π v ≤ rcnt π v) := by
  intro π
  induction π with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro _; simp [rcnt, M2Delta.wcnt_nil]
      · intro ρ a _ _ _; simp [rcnt, M2Delta.wcnt_nil]
  | cons b t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨?_, ?_⟩
      · intro hnb
        have hnb' : ¬ BadPair v t := fun h => hnb (h.append_left [b])
        by_cases hbv : b.eff.var = v
        · have hp : wcnt t v ≤ rcnt t v :=
            ih2 [] b hbv (by simp) (by simpa using hnb)
          rw [wcnt_cons'', rcnt_cons']
          have h1 : (if b.eff.var = v then 1 else 0) = 1 := if_pos hbv
          rw [h1]
          omega
        · have h1' : wcnt t v ≤ rcnt t v + 1 := ih1 hnb'
          rw [wcnt_cons'', rcnt_cons']
          have h1 : (if b.eff.var = v then 1 else 0) = 0 := if_neg hbv
          rw [h1]
          omega
      · intro ρ a ha hρ hnb
        have hnb_t' : ¬ BadPair v t := by
          refine fun h => hnb ?_
          have he : (a :: ρ ++ [b]) ++ t = a :: ρ ++ b :: t := by
            simp [List.append_assoc]
          rw [← he]
          exact h.append_left (a :: ρ ++ [b])
        by_cases hbv : b.eff.var = v
        · exfalso
          exact hnb ⟨[], a, ρ ++ [], b, t, by simp, ha, hbv,
            (fun z hz => (hρ z (by simpa using hz)).1),
            (fun z hz => (hρ z (by simpa using hz)).2)⟩
        · by_cases hbr : b.pre.var = v
          · have h1' : wcnt t v ≤ rcnt t v + 1 := ih1 hnb_t'
            rw [wcnt_cons'', rcnt_cons']
            have h1 : (if b.eff.var = v then 1 else 0) = 0 := if_neg hbv
            have h2 : (if b.pre.var = v then 1 else 0) = 1 := if_pos hbr
            rw [h1, h2]
            omega
          · have h2' : wcnt t v ≤ rcnt t v := by
              refine ih2 (ρ ++ [b]) a ha ?_ ?_
              · intro z hz
                rcases List.mem_append.mp hz with hz | hz
                · exact hρ z hz
                · rw [List.mem_singleton.mp hz]; exact ⟨hbv, hbr⟩
              · have he : a :: (ρ ++ [b]) ++ t = a :: ρ ++ b :: t := by
                  simp [List.append_assoc]
                rw [he]
                exact hnb
            rw [wcnt_cons'', rcnt_cons']
            have h1 : (if b.eff.var = v then 1 else 0) = 0 := if_neg hbv
            have h2 : (if b.pre.var = v then 1 else 0) = 0 := if_neg hbr
            rw [h1, h2]
            omega

/-- **The counting lemma.**  In a bad-pair-free plan, a position is written at most once more
often than it is read. -/
theorem wcnt_le_rcnt {v : Fin n} {π : List (Action (Fin n))} (h : ¬ BadPair v π) :
    wcnt π v ≤ rcnt π v + 1 :=
  (wcnt_rcnt_aux v π).1 h


/-! ### States that agree off one variable -/

/-- Two states agree off the variable `v`. -/
def AgreeOff (v : Fin n) (s t : State (Fin n)) : Prop := ∀ x, x ≠ v → s x = t x

/-- A step whose effect is not `v` preserves agreement off `v`. -/
theorem agreeOff_step {v : Fin n} {s t : State (Fin n)} {a : Action (Fin n)}
    (h : AgreeOff v s t) (he : a.eff.var ≠ v) : AgreeOff v (step s a) (step t a) := by
  intro x hx
  by_cases hx' : x = a.eff.var
  · rw [step, step, hx', State.set_same, State.set_same]
  · rw [step, step, State.set_other _ _ hx', State.set_other _ _ hx']
    exact h x hx

/-- **Independence.**  A list in which no step reads or writes `v` behaves identically from
any two states that agree off `v`. -/
theorem trunc {T : Task (Fin n)} {v : Fin n} :
    ∀ (β : List (Action (Fin n))), (∀ z ∈ β, z.eff.var ≠ v) → (∀ z ∈ β, z.pre.var ≠ v) →
      ∀ (s t : State (Fin n)), AgreeOff v s t →
        (T.Valid s β ↔ T.Valid t β) ∧ AgreeOff v (run s β) (run t β) := by
  intro β
  induction β with
  | nil => intro _ _ s t h; exact ⟨⟨fun _ => trivial, fun _ => trivial⟩, h⟩
  | cons c β' ih =>
      intro he hp s t hag
      have he' : ∀ z ∈ β', z.eff.var ≠ v := fun z hz => he z (by simp [hz])
      have hp' : ∀ z ∈ β', z.pre.var ≠ v := fun z hz => hp z (by simp [hz])
      have hec : c.eff.var ≠ v := he c (by simp)
      have hpc : c.pre.var ≠ v := hp c (by simp)
      have hsatt : s.Sat c.pre ↔ t.Sat c.pre := by
        show s c.pre.var = c.pre.val ↔ t c.pre.var = c.pre.val
        rw [hag c.pre.var hpc]
      have hrec := ih he' hp' (step s c) (step t c) (agreeOff_step hag hec)
      exact ⟨⟨fun hV => ⟨hV.1, hsatt.mp hV.2.1, hrec.1.mp hV.2.2⟩,
              fun hV => ⟨hV.1, hsatt.mpr hV.2.1, hrec.1.mpr hV.2.2⟩⟩, hrec.2⟩

/-- **Skipping a write.**  An action writing `v` followed by a list that neither reads nor
writes `v` can be dropped: the plan stays valid and the state changes only at `v`. -/
theorem skip {T : Task (Fin n)} {v : Fin n} {a : Action (Fin n)} (hav : a.eff.var = v)
    {β : List (Action (Fin n))} (he : ∀ z ∈ β, z.eff.var ≠ v)
    (hp : ∀ z ∈ β, z.pre.var ≠ v) {s : State (Fin n)} (hV : T.Valid s (a :: β)) :
    T.Valid s β ∧ AgreeOff v (run s (a :: β)) (run s β) := by
  have hβ : T.Valid (step s a) β := hV.2.2
  have hag : AgreeOff v (step s a) s := by
    intro x hx
    exact State.set_other s a.eff (by rw [hav]; exact hx)
  have hrec := trunc (T := T) β he hp (step s a) s hag
  exact ⟨hrec.1.mp hβ, hrec.2⟩

/-- Splitting a run at a middle action. -/
theorem run_mid (s : State (Fin n)) (b : Action (Fin n)) (β γ : List (Action (Fin n))) :
    run s (β ++ (b :: γ)) = run (step (run s β) b) γ := by
  rw [Bounds.run_append]; rfl

/-- Splitting a run at two middle actions. -/
theorem run_mid_cons (s : State (Fin n)) (a b : Action (Fin n))
    (β γ : List (Action (Fin n))) :
    run s (a :: (β ++ (b :: γ))) = run (step (run s (a :: β)) b) γ := by
  show run (step s a) (β ++ (b :: γ)) = run (step (run (step s a) β) b) γ
  rw [run_mid]

/-- **DELETION.**  A bad pair means the plan was not shortest: the earlier write of `v` can be
deleted, for the later one restores `v` anyway. -/
theorem exists_shorter_plan {T : Task (Fin n)} {v : Fin n} {π : List (Action (Fin n))}
    (hself : NoSelf T) (hsol : T.Solves π) (h : BadPair v π) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length := by
  obtain ⟨α, a, β, b, γ, heq, hav, hbv, hβe, hβp⟩ := h
  subst heq
  obtain ⟨hα, h2⟩ :=
    (Bounds.valid_append T T.init α (a :: (β ++ (b :: γ)))).1 hsol.1
  have haT : a ∈ T.acts := h2.1
  have hsat_a : (run T.init α).Sat a.pre := h2.2.1
  have h2' := h2.2.2
  have hsplit := (Bounds.valid_append T (step (run T.init α) a) β (b :: γ)).1 h2'
  have hβV' : T.Valid (step (run T.init α) a) β := hsplit.1
  have h3 : T.Valid (run (run T.init α) (a :: β)) (b :: γ) := hsplit.2
  have haV : T.Valid (run T.init α) (a :: β) := ⟨haT, hsat_a, hβV'⟩
  obtain ⟨hβV, hagree⟩ := skip (T := T) hav hβe hβp haV
  have hbT : b ∈ T.acts := h3.1
  have hbne : b.pre.var ≠ v := by
    intro hcon
    exact hself b hbT (by rw [hcon, hbv])
  have hsatb : (run (run T.init α) β).Sat b.pre := by
    have h1 : (run (run T.init α) (a :: β)).Sat b.pre := h3.2.1
    show (run (run T.init α) β) b.pre.var = b.pre.val
    rw [← hagree b.pre.var hbne]
    exact h1
  have hstepEq : step (run (run T.init α) β) b
      = step (run (run T.init α) (a :: β)) b := by
    funext x
    by_cases hx : x = v
    · subst hx
      rw [step, step, ← hbv, State.set_same, State.set_same]
    · rw [step, step, State.set_other _ _ (by rw [hbv]; exact hx),
        State.set_other _ _ (by rw [hbv]; exact hx)]
      exact (hagree x hx).symm
  have htail : T.Valid (step (run (run T.init α) β) b) γ := by
    rw [hstepEq]
    exact h3.2.2
  have hvalidNew : T.Valid (run T.init α) (β ++ (b :: γ)) :=
    (Bounds.valid_append T (run T.init α) β (b :: γ)).2 ⟨hβV, hbT, hsatb, htail⟩
  have hvalidAll : T.Valid T.init (α ++ (β ++ (b :: γ))) :=
    (Bounds.valid_append T T.init α (β ++ (b :: γ))).2 ⟨hα, hvalidNew⟩
  have e1 : run T.init (α ++ (a :: (β ++ (b :: γ))))
      = run (step (run (run T.init α) (a :: β)) b) γ := by
    rw [Bounds.run_append]
    exact run_mid_cons (run T.init α) a b β γ
  have e2 : run T.init (α ++ (β ++ (b :: γ)))
      = run (step (run (run T.init α) β) b) γ := by
    rw [Bounds.run_append]
    exact run_mid (run T.init α) b β γ
  have hrunEq : run T.init (α ++ (a :: (β ++ (b :: γ))))
      = run T.init (α ++ (β ++ (b :: γ))) := by
    rw [e1, e2, hstepEq]
  refine ⟨α ++ (β ++ (b :: γ)), ⟨hvalidAll, ?_⟩, ?_⟩
  · intro l hl
    have h1 := hsol.2 l hl
    rwa [hrunEq] at h1
  · simp only [List.length_append, List.length_cons]
    omega

/-- **A plan of length `minLen` has no bad pair.** -/
theorem noBadPair_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hself : NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T) (v : Fin n) :
    ¬ BadPair v π := by
  intro h
  obtain ⟨π', hsol', hlt⟩ := exists_shorter_plan hself hsol h
  have h1 : minLen T ≤ π'.length := minLen_le hsol'
  omega


/-! ### The per-position law: writes are bounded by the writes of the preimages -/

theorem mem_acts_of_valid {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → ∀ a ∈ π, a ∈ T.acts
  | s, [], _, a, ha => by simp at ha
  | s, b :: t, h, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact mem_acts_of_valid h.2.2 a ha

/-- Under `SrcMap`, the readers of `v` are exactly the steps that write a preimage of `v`. -/
theorem rcnt_eq_sum {g : Fin n → Fin n} (π : List (Action (Fin n)))
    (h : ∀ a ∈ π, a.pre.var = g a.eff.var) (v : Fin n) :
    rcnt π v = ∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w := by
  induction π with
  | nil => simp [rcnt, M2Delta.wcnt_nil]
  | cons a t ih =>
      have hpre : a.pre.var = g a.eff.var := h a (by simp)
      have ht : ∀ b ∈ t, b.pre.var = g b.eff.var := fun b hb => h b (by simp [hb])
      rw [rcnt_cons', ih ht]
      rw [Finset.sum_congr rfl
        (fun w (_ : w ∈ Finset.univ.filter (fun w => g w = v)) => wcnt_cons'' a t w)]
      rw [Finset.sum_add_distrib]
      have h2 : (∑ w ∈ Finset.univ.filter (fun w => g w = v),
            (if a.eff.var = w then 1 else 0)) = (if a.pre.var = v then 1 else 0) := by
        rw [Finset.sum_ite_eq]
        simp [hpre]
      rw [h2]
      omega

/-- **THE PER-POSITION LAW.**  `NoGate` is not needed: a position is written at most once more
often than the total number of writes of its preimages under `g`. -/
theorem wcnt_le_succ_sum_fiber {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    {π : List (Action (Fin n))} (hmem : ∀ a ∈ π, a ∈ T.acts) {v : Fin n}
    (hnb : ¬ BadPair v π) :
    wcnt π v ≤ 1 + ∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w := by
  have h1 : wcnt π v ≤ rcnt π v + 1 := wcnt_le_rcnt hnb
  have h2 : rcnt π v = ∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w :=
    rcnt_eq_sum π (fun a ha => hsrc a (hmem a ha)) v
  omega

/-! ### The distance to the `g`-cycle -/

/-- Distance from `v` to the cycle of `g`: the least `k` with `g^[k] v` a cycle point. -/
noncomputable def gdep (g : Fin n → Fin n) (v : Fin n) : ℕ :=
  sInf {k : ℕ | IsCyclePoint g (g^[k] v)}

theorem gdep_nonempty (g : Fin n → Fin n) (v : Fin n) :
    ({k : ℕ | IsCyclePoint g (g^[k] v)}).Nonempty := by
  obtain ⟨k, -, hk⟩ := exists_cycle_iterate g v
  exact ⟨k, hk⟩

theorem gdep_spec (g : Fin n → Fin n) (v : Fin n) :
    IsCyclePoint g (g^[gdep g v] v) :=
  Nat.sInf_mem (gdep_nonempty g v)

theorem gdep_le_of (g : Fin n → Fin n) (v : Fin n) {k : ℕ}
    (h : IsCyclePoint g (g^[k] v)) : gdep g v ≤ k :=
  Nat.sInf_le h

/-- The depth is at most `n - 1`. -/
theorem gdep_le (g : Fin n → Fin n) (v : Fin n) : gdep g v ≤ n - 1 := by
  obtain ⟨k, hk, hspec⟩ := exists_cycle_iterate g v
  exact le_trans (gdep_le_of g v hspec) hk

theorem gdep_min (g : Fin n → Fin n) (v : Fin n) :
    ∀ j < gdep g v, ¬ IsCyclePoint g (g^[j] v) := by
  intro j hj hc
  have h1 : gdep g v ≤ j := gdep_le_of g v hc
  omega

theorem gdep_eq_zero {g : Fin n → Fin n} {v : Fin n} (h : IsCyclePoint g v) :
    gdep g v = 0 := by
  have h0 : gdep g v ≤ 0 := by
    refine gdep_le_of g v ?_
    simpa using h
  omega

theorem gdep_pos {g : Fin n → Fin n} {v : Fin n} (h : ¬ IsCyclePoint g v) :
    0 < gdep g v := by
  rcases Nat.eq_zero_or_pos (gdep g v) with h0 | hpos
  · exfalso
    apply h
    have hspec := gdep_spec g v
    rw [h0] at hspec
    simpa using hspec
  · exact hpos

/-- A cycle point is followed by a cycle point. -/
theorem isCyclePoint_step {g : Fin n → Fin n} {w : Fin n} (h : IsCyclePoint g w) :
    IsCyclePoint g (g w) := by
  obtain ⟨j, hj, hw⟩ := h
  refine ⟨j, hj, ?_⟩
  calc g^[j] (g w) = g^[j.succ] w := (Function.iterate_succ_apply (f := g) j w).symm
    _ = g (g^[j] w) := Function.iterate_succ_apply' (f := g) j w
    _ = g w := by rw [hw]

/-- Transience propagates backwards along `g`. -/
theorem not_isCyclePoint_of_step {g : Fin n → Fin n} {w : Fin n}
    (h : ¬ IsCyclePoint g (g w)) : ¬ IsCyclePoint g w :=
  fun hc => h (isCyclePoint_step hc)

/-- **The depth recursion.**  A transient position is one step farther from the cycle than its
image. -/
theorem gdep_step {g : Fin n → Fin n} {w : Fin n} (h : ¬ IsCyclePoint g w) :
    gdep g (g w) + 1 = gdep g w := by
  have hpos : 0 < gdep g w := gdep_pos h
  have hub : gdep g (g w) ≤ gdep g w - 1 := by
    refine gdep_le_of g (g w) ?_
    have he : g^[gdep g w - 1] (g w) = g^[gdep g w] w := by
      rw [← Function.iterate_succ_apply (f := g) (gdep g w - 1) w]
      congr 1
      omega
    rw [he]
    exact gdep_spec g w
  have hlb : gdep g w ≤ gdep g (g w) + 1 := by
    refine gdep_le_of g w ?_
    have he : g^[gdep g (g w) + 1] w = g^[gdep g (g w)] (g w) :=
      Function.iterate_succ_apply (f := g) (gdep g (g w)) w
    rw [he]
    exact gdep_spec g (g w)
  omega

/-! ### The fiber-sum identity -/

/-- Summing over the fibers of `g`. -/
theorem fiber_sum {g : Fin n → Fin n} (s : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ v ∈ s, ∑ w ∈ Finset.univ.filter (fun w => g w = v), f w)
      = ∑ w ∈ Finset.univ.filter (fun w => g w ∈ s), f w := by
  classical
  have h1 : ∀ v : Fin n, (∑ w ∈ Finset.univ.filter (fun w => g w = v), f w)
      = ∑ w : Fin n, if g w = v then f w else 0 := by
    intro v
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ s) => h1 v)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) =>
    Finset.sum_ite_eq s (g y) (fun _ => f y))]
  rw [← Finset.sum_filter]


/-! ### The transient part: weighted telescoping -/

/-- The transient positions (off the `g`-cycle). -/
noncomputable def Tr (g : Fin n → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ¬ IsCyclePoint g v)

theorem mem_Tr {g : Fin n → Fin n} {v : Fin n} : v ∈ Tr g ↔ ¬ IsCyclePoint g v := by
  classical
  simp [Tr]

/-- A preimage of a transient position is transient. -/
theorem step_mem_Tr {g : Fin n → Fin n} {w : Fin n} (h : g w ∈ Tr g) : w ∈ Tr g :=
  mem_Tr.mpr (not_isCyclePoint_of_step (mem_Tr.mp h))

/-- **The fiber sum over the preimages, with the weight taken at the image.** -/
theorem fiber_sum_apply {g : Fin n → Fin n} (s : Finset (Fin n)) :
    (∑ v ∈ s, ∑ w ∈ Finset.univ.filter (fun w => g w = v),
        gdep g (g w) * wcnt π w)
      = ∑ w ∈ Finset.univ.filter (fun w => g w ∈ s), gdep g (g w) * wcnt π w :=
  fiber_sum s (fun w => gdep g (g w) * wcnt π w)

/-- **THE TRANSIENT BOUND.**  In a bad-pair-free valid plan, the total number of writes at
positions OFF the `g`-cycle is at most `n * n`. -/
theorem sum_transient_le {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    {π : List (Action (Fin n))} (hmem : ∀ a ∈ π, a ∈ T.acts)
    (hnb : ∀ v : Fin n, ¬ BadPair v π) :
    (∑ v ∈ Tr g, wcnt π v) ≤ n * n := by
  classical
  set A : ℕ := ∑ v ∈ Tr g, gdep g v * wcnt π v with hA
  set D : ℕ := ∑ v ∈ Tr g, gdep g v with hD
  set Y : ℕ := ∑ v ∈ Tr g, gdep g v *
    (∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w) with hY
  set M : ℕ := ∑ v ∈ Tr g, wcnt π v with hM
  have hstep : ∀ v ∈ Tr g, gdep g v * wcnt π v ≤
      gdep g v + gdep g v * (∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w) := by
    intro v _
    have h1 : wcnt π v ≤ 1 + ∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w :=
      wcnt_le_succ_sum_fiber hsrc hmem (hnb v)
    calc gdep g v * wcnt π v
        ≤ gdep g v * (1 + ∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w) :=
          Nat.mul_le_mul_left _ h1
      _ = gdep g v + gdep g v *
            (∑ w ∈ Finset.univ.filter (fun w => g w = v), wcnt π w) := by ring
  have hA_le : A ≤ D + Y := by
    rw [hA, hD, hY, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep
  have hY' : Y = ∑ v ∈ Tr g, ∑ w ∈ Finset.univ.filter (fun w => g w = v),
      gdep g (g w) * wcnt π w := by
    rw [hY]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [(Finset.mem_filter.mp hw).2]
  have hpt : ∀ w ∈ Tr g, (if g w ∈ Tr g then gdep g (g w) else 0) * wcnt π w + wcnt π w
      = gdep g w * wcnt π w := by
    intro w hw
    have hw' : ¬ IsCyclePoint g w := mem_Tr.mp hw
    have hrec : gdep g (g w) + 1 = gdep g w := gdep_step hw'
    by_cases hgw : g w ∈ Tr g
    · rw [if_pos hgw]
      calc gdep g (g w) * wcnt π w + wcnt π w
          = (gdep g (g w) + 1) * wcnt π w := by ring
        _ = gdep g w * wcnt π w := by rw [hrec]
    · have hcyc : IsCyclePoint g (g w) := by
        by_contra hcon
        exact hgw (mem_Tr.mpr hcon)
      have h0 : gdep g (g w) = 0 := gdep_eq_zero hcyc
      have h1 : gdep g w = 1 := by omega
      rw [if_neg hgw, h1]
      ring
  have hsub : (∑ w ∈ Finset.univ, (if g w ∈ Tr g then gdep g (g w) * wcnt π w else 0))
      = ∑ w ∈ Tr g, (if g w ∈ Tr g then gdep g (g w) * wcnt π w else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ (Tr g)) ?_).symm
    intro x _ hx
    have hx' : g x ∉ Tr g := fun h => hx (mem_Tr.mpr (not_isCyclePoint_of_step (mem_Tr.mp h)))
    simp [hx']
  have hYform : Y = ∑ w ∈ Tr g, (if g w ∈ Tr g then gdep g (g w) else 0) * wcnt π w := by
    rw [hY', fiber_sum_apply (π := π) (Tr g), Finset.sum_filter, hsub]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h : g w ∈ Tr g <;> simp [h]
  have hY_M : Y + M = A := by
    rw [hYform, hM, hA, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w hw => hpt w hw)
  have hMD : M ≤ D := by omega
  have hDn : D ≤ n * n := by
    rw [hD]
    have h1 : (∑ v ∈ Tr g, gdep g v) ≤ ∑ v ∈ Tr g, (n - 1) :=
      Finset.sum_le_sum (fun v _ => gdep_le g v)
    have h2 : (∑ _v ∈ Tr g, (n - 1)) = (Tr g).card * (n - 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    have h3 : (Tr g).card ≤ n := by
      simpa using Finset.card_le_univ (Tr g)
    calc (∑ v ∈ Tr g, gdep g v) ≤ (Tr g).card * (n - 1) := by rw [← h2]; exact h1
      _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ h3
      _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
  calc (∑ v ∈ Tr g, wcnt π v) = M := by rw [hM]
    _ ≤ D := hMD
    _ ≤ n * n := hDn

/-! ### The cycle part -/

/-- The positions on the `g`-cycle. -/
noncomputable def Cyc (g : Fin n → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => IsCyclePoint g v)

theorem mem_Cyc {g : Fin n → Fin n} {v : Fin n} : v ∈ Cyc g ↔ IsCyclePoint g v := by
  classical
  simp [Cyc]

/-- Cycle writes are bounded by `n * B`. -/
theorem sum_cycle_le {g : Fin n → Fin n} {π : List (Action (Fin n))} {B : ℕ}
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    (∑ v ∈ Cyc g, wcnt π v) ≤ n * B := by
  classical
  have h1 : (∑ v ∈ Cyc g, wcnt π v) ≤ ∑ v ∈ Cyc g, B := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    exact hB v (mem_Cyc.mp hv)
  have h2 : (∑ _v ∈ Cyc g, B) = (Cyc g).card * B := by
    rw [Finset.sum_const, smul_eq_mul]
  have h3 : (Cyc g).card ≤ n := by
    simpa using Finset.card_le_univ (Cyc g)
  calc (∑ v ∈ Cyc g, wcnt π v) ≤ (Cyc g).card * B := by rw [← h2]; exact h1
    _ ≤ n * B := Nat.mul_le_mul_right _ h3

/-! ### The main theorem: `M2Delta` without `NoGate` -/

/-- **`M2Delta.minLen_le_sq_add_cycle_writes` WITHOUT `NoGate`, with no charge per gate pair.**

For a task with one source per position (`SrcMap`) and no self-read action (`NoSelf`), a
shortest plan that solves the task is at most `n * n + n * B`, where `B` bounds the number of
writes of the positions lying ON a `g`-cycle.  Nothing is charged for the gate pair of
`ringT`: the re-feed argument of `M2Delta` is replaced by the deletion (readers) argument.

Hypotheses compared with `M2Delta.minLen_le_sq_add_cycle_writes`: `NoGate` is dropped and the
plan is required to SOLVE the task (`hsol`); `NoIdle` is not used (kept for comparability). -/
theorem minLen_le_sq_add_cycle_writes_noGate {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hself : NoSelf T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hno : NoIdle T.init π) (hlen : π.length = minLen T) (B : ℕ)
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * n + n * B := by
  classical
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => mem_acts_of_valid hsol.1 a ha
  have hnb : ∀ v : Fin n, ¬ BadPair v π := fun v => noBadPair_of_minLen hself hsol hlen v
  have h1 : (∑ v ∈ Tr g, wcnt π v) ≤ n * n := sum_transient_le hsrc hmem hnb
  have h2 : (∑ v ∈ Cyc g, wcnt π v) ≤ n * B := sum_cycle_le hB
  have hsplit : (∑ v : Fin n, wcnt π v)
      = (∑ v ∈ Cyc g, wcnt π v) + ∑ v ∈ Tr g, wcnt π v := by
    classical
    rw [Cyc, Tr]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ)
      (fun v : Fin n => IsCyclePoint g v) (fun v => wcnt π v)).symm
  have hlen' : (∑ v : Fin n, wcnt π v) = π.length := sum_wcnt π
  omega


/-! ### Where the content is: an injective `g` needs no hypotheses at all -/

/-- A self-map of a finite type with an injective map has every point periodic. -/
theorem isCyclePoint_of_injective {g : Fin n → Fin n} (hg : Function.Injective g) (v : Fin n) :
    IsCyclePoint g v := by
  by_contra h
  have hinj : Function.Injective (fun i : Fin (n + 1) => g^[i.val] v) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h2 : g^[i.val] (g^[j.val - i.val] v) = g^[i.val] v := by
        rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val from by omega]
        exact hij.symm
      exact h ⟨j.val - i.val, by omega, (hg.iterate i.val) h2⟩
    · have h2 : g^[j.val] (g^[i.val - j.val] v) = g^[j.val] v := by
        rw [← Function.iterate_add_apply, show j.val + (i.val - j.val) = i.val from by omega]
        exact hij
      exact h ⟨i.val - j.val, by omega, (hg.iterate j.val) h2⟩
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

/-- **For injective `g` the target holds with no hypothesis on the task**: every position is a
cycle point, so `B` alone bounds every write.  All the content of the question is in a
non-injective `g` (`SrcMap` forces non-injectivity on a task that writes every position). -/
theorem minLen_le_mul_add_of_injective {T : Task (Fin n)} {g : Fin n → Fin n}
    (hg : Function.Injective g) {π : List (Action (Fin n))} (hlen : π.length = minLen T)
    (B : ℕ) (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * B + n * n := by
  classical
  have h1 : (∑ v ∈ Cyc g, wcnt π v) ≤ n * B := sum_cycle_le hB
  have hCyc : Cyc g = Finset.univ := by
    ext v
    simp [mem_Cyc, isCyclePoint_of_injective hg v]
  have hall : (∑ v ∈ Cyc g, wcnt π v) = π.length := by
    rw [hCyc]
    simp [sum_wcnt π]
  omega

#print axioms Strips11.M5Gate.isCyclePoint_of_injective
#print axioms Strips11.M5Gate.minLen_le_mul_add_of_injective

#print axioms Strips11.M5Gate.wcnt_le_rcnt
#print axioms Strips11.M5Gate.noBadPair_of_minLen
#print axioms Strips11.M5Gate.wcnt_le_succ_sum_fiber
#print axioms Strips11.M5Gate.sum_transient_le
#print axioms Strips11.M5Gate.sum_cycle_le
#print axioms Strips11.M5Gate.minLen_le_sq_add_cycle_writes_noGate


/-! ### The hypothesis ledger: `Valid + NoIdle + length = minLen` does not force solvability -/

/-- The position `0` of `Fin 2`. -/
def x0 : Fin 2 := ⟨0, by decide⟩
/-- The position `1` of `Fin 2`. -/
def x1 : Fin 2 := ⟨1, by decide⟩

def A1 : Action (Fin 2) := ⟨⟨x1, true⟩, ⟨x0, true⟩⟩
def A2 : Action (Fin 2) := ⟨⟨x1, true⟩, ⟨x0, false⟩⟩
def A3 : Action (Fin 2) := ⟨⟨x1, false⟩, ⟨x0, false⟩⟩
def B1 : Action (Fin 2) := ⟨⟨x0, true⟩, ⟨x1, true⟩⟩
def B2 : Action (Fin 2) := ⟨⟨x0, true⟩, ⟨x1, false⟩⟩
def B3 : Action (Fin 2) := ⟨⟨x0, false⟩, ⟨x1, false⟩⟩

def gapActs : Finset (Action (Fin 2)) := {A1, A2, A3, B1, B2, B3}

/-- The source map: `0` is read from `1` and `1` from `0` (a 2-cycle). -/
def gGap : Fin 2 → Fin 2 := fun i => if i = x0 then x1 else x0

def gapT : Task (Fin 2) where
  init := fun i => i == x1
  goal := {⟨x0, true⟩, ⟨x1, false⟩}
  acts := gapActs

theorem mem_gapActs {a : Action (Fin 2)} (ha : a ∈ gapActs) :
    a = A1 ∨ a = A2 ∨ a = A3 ∨ a = B1 ∨ a = B2 ∨ a = B3 := by
  simp only [gapActs, Finset.mem_insert, Finset.mem_singleton] at ha
  tauto

theorem gapT_srcMap : SrcMap gapT gGap := by
  intro a ha
  rcases mem_gapActs ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem gapT_noSelf : NoSelf gapT := by
  intro a ha
  rcases mem_gapActs ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A valid, no-idle plan of length `minLen` that does NOT solve the task. -/
def piGap : List (Action (Fin 2)) := [A1, A2]

/-- A solving plan of the same length. -/
def sigmaGap : List (Action (Fin 2)) := [A1, B2]

theorem piGap_valid : gapT.Valid gapT.init piGap := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · decide
  · decide
  · decide
  · decide

theorem piGap_noIdle : NoIdle gapT.init piGap := by
  refine ⟨?_, ?_, trivial⟩
  · decide
  · decide

theorem piGap_not_solves : ¬ gapT.Solves piGap := by
  intro h
  have h1 : (run gapT.init piGap).Sat (⟨x0, true⟩ : Lit (Fin 2)) :=
    h.2 _ (by decide)
  revert h1
  decide

theorem sigmaGap_solves : gapT.Solves sigmaGap := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · decide
    · decide
    · decide
    · decide
  · intro l hl
    revert hl
    revert l
    decide

theorem piGap_length : piGap.length = minLen gapT := by
  have hub : minLen gapT ≤ 2 := by
    have h := minLen_le sigmaGap_solves
    simpa [sigmaGap] using h
  have hlb : 2 ≤ minLen gapT := by
    obtain ⟨σ, hσ, hlen⟩ := minLen_spec ⟨sigmaGap, sigmaGap_solves⟩
    have h0 : ¬ (∀ l ∈ gapT.goal, gapT.init.Sat l) := by
      intro hcon
      have h1 : gapT.init.Sat (⟨x1, false⟩ : Lit (Fin 2)) := hcon _ (by decide)
      revert h1
      decide
    have h1 : ∀ a : Action (Fin 2), a ∈ gapT.acts →
        ¬ (gapT.init.Sat a.pre ∧ ∀ l ∈ gapT.goal, (step gapT.init a).Sat l) := by
      intro a ha
      rcases mem_gapActs ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro hcon; revert hcon; decide)
    match σ, hlen with
    | [], hlen => exact absurd hσ.2 h0
    | [a], hlen =>
        exact absurd ⟨hσ.1.2.1, hσ.2⟩ (h1 a hσ.1.1)
    | _ :: _ :: _, hlen =>
        simp only [List.length_cons] at hlen
        omega
  show 2 = minLen gapT
  omega

theorem piGap_badPair : BadPair x0 piGap :=
  ⟨[], A1, [], A2, [], by simp [piGap], rfl, rfl, by simp, by simp⟩

/-- **THE LEDGER GAP, machine-checked.**  On a 2-position task, `SrcMap` and `NoSelf` hold, and
there is a plan that is valid from `init`, has NO idle step, has length exactly `minLen`, does
NOT solve the task, and CONTAINS a bad pair.  Hence `Valid + NoIdle + length = minLen` does not
force the plan to be solvable, and the deletion argument needs `T.Solves π`. -/
theorem ledger_gap :
    SrcMap gapT gGap ∧ NoSelf gapT ∧ gapT.Valid gapT.init piGap ∧ NoIdle gapT.init piGap ∧
      piGap.length = minLen gapT ∧ ¬ gapT.Solves piGap ∧ BadPair x0 piGap :=
  ⟨gapT_srcMap, gapT_noSelf, piGap_valid, piGap_noIdle, piGap_length, piGap_not_solves,
    piGap_badPair⟩

#print axioms Strips11.M5Gate.piGap_length
#print axioms Strips11.M5Gate.ledger_gap

end M5Gate
end Strips11

/-! ### The statement, printed for the record -/

#check @Strips11.M5Gate.minLen_le_sq_add_cycle_writes_noGate
#check @Strips11.M5Gate.sum_transient_le
#check @Strips11.M5Gate.wcnt_le_succ_sum_fiber
#check @Strips11.M5Gate.ledger_gap
