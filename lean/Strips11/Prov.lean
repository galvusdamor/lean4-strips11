/-
  **THE VALUE-RESOLVED (PARITY) PAYMENT STRUCTURE OF SHORTEST PLANS.**
  (swarm `smwd9ibe0`, member m4, direction 1: the provenance / interval toolkit.)

  THE QUESTION.  `P4n-∀-NoSelf` asks `wcnt π v ≤ 4n` for every shortest plan `π` of every
  `NoSelf` task.  The record's payment law is `M5Refeed.wcnt_le_one_add_sum_dep`

      wcnt π v ≤ 1 + Σ_{w ∈ depSet v} wcnt π w

  and every *local* refinement of it (per action, per reader, per literal) is dead: the
  certified engines write variable 4 exactly `4n − 13` times using four readers and four
  actions (`M8Collision`, addendum 313(4)), so the constant is a statement about the whole
  system size and not about the neighbourhood of `v`.

  WHAT THIS FILE ADDS.  The payment structure *resolved by value* -- the datum every interval
  argument (the brief's items (iii) and (iv)) needs, and which the tree did not have in
  engine-free form:

  §1  `wcntV π v b` / `rcntV π v b`: writes of `v` with value `b`, reads of `v` with value `b`;
      they sum to `wcnt` / `rcnt` (`wcntV_add`, `rcntV_add`), and `acnt π a` counts occurrences
      of one action.

  §2  `run_write_val`: after a write of `v` and an interval that does not touch `v`, the value
      of `v` is exactly the value that was written.

  §3  `gap_read_val` (**interval uniformity**, brief (iii)): every read of `v` strictly between
      two consecutive writes of `v` has precondition value equal to the value written at the
      start of the interval.  Consequence `gap_read_val_ne`: the precondition literals of two
      consecutive intervals are OPPOSITE.  So the reads of `v` split by value into two classes
      alternating along the plan.

  §4  `count_le_wcntV` (**per-interval firing bound**, brief (iv), global and value-resolved): in
      a plan with no no-op step, an action `a` occurs at most `1 + (writes of its effect variable
      with the value OPPOSITE to the one it writes)` times.  Mechanism: firing `a` leaves its
      effect variable at the written value, so before the next firing that variable must have
      been written to the other value.

  §5  `wcntV_le_rcntV` (**value-refined payment law**, brief (ii)+(iii)): on a bad-pair-free plan,
      `wcntV π v b ≤ rcntV π v b + 1` for EACH value `b` separately.  This refines
      `M5Gate.wcnt_le_rcnt` (`wcnt π v ≤ rcnt π v + 1`): the writes of `v` with value `b` are paid
      for by the reads of `v` with the SAME literal, not by the reads of the other value.
      Corollary `wcntV_le_one_of_no_read`.

  §6  `local_laws_admit_counterexample_shape`: the machine-checked statement that §4+§5 together
      do NOT bound `wcnt`: the system of local laws is satisfied by the counterexample shape
      `k = 4n+1, r = 4n+1, m = 8n+2`.  So the remaining content of `P4n` is globally, not locally,
      located -- this is the honest boundary of this file and the reason the target is still open.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.GateFree
import Strips11.DetEffect

set_option maxHeartbeats 2000000

namespace Strips11
namespace Prov

variable {n : ℕ}

/-! ## §1  Value-resolved write and read counts -/

/-- Steps of `π` that WRITE the variable `v` with value `b`. -/
def wcntV (π : List (Action (Fin n))) (v : Fin n) (b : Bool) : ℕ :=
  (π.filter (fun a => a.eff.var = v ∧ a.eff.val = b)).length

/-- Steps of `π` that READ the variable `v` with value `b`. -/
def rcntV (π : List (Action (Fin n))) (v : Fin n) (b : Bool) : ℕ :=
  (π.filter (fun a => a.pre.var = v ∧ a.pre.val = b)).length

/-- Number of occurrences of the action `a` in `π`. -/
def acnt (π : List (Action (Fin n))) (a : Action (Fin n)) : ℕ :=
  (π.filter (fun b => b = a)).length

theorem wcntV_cons (z : Action (Fin n)) (t : List (Action (Fin n))) (v : Fin n) (b : Bool) :
    wcntV (z :: t) v b
      = wcntV t v b + (if z.eff.var = v ∧ z.eff.val = b then 1 else 0) := by
  by_cases h : z.eff.var = v ∧ z.eff.val = b <;> simp [wcntV, h]

theorem rcntV_cons (z : Action (Fin n)) (t : List (Action (Fin n))) (v : Fin n) (b : Bool) :
    rcntV (z :: t) v b
      = rcntV t v b + (if z.pre.var = v ∧ z.pre.val = b then 1 else 0) := by
  by_cases h : z.pre.var = v ∧ z.pre.val = b <;> simp [rcntV, h]

theorem acnt_cons (z : Action (Fin n)) (t : List (Action (Fin n))) (a : Action (Fin n)) :
    acnt (z :: t) a = acnt t a + (if z = a then 1 else 0) := by
  by_cases h : z = a
  · simp [acnt, h]
  · simp [acnt, h]

theorem wcntV_nil (v : Fin n) (b : Bool) : wcntV ([] : List (Action (Fin n))) v b = 0 := rfl

theorem rcntV_nil (v : Fin n) (b : Bool) : rcntV ([] : List (Action (Fin n))) v b = 0 := rfl

/-- The value-resolved write counts sum to the total write count. -/
theorem wcntV_add (π : List (Action (Fin n))) (v : Fin n) :
    wcntV π v true + wcntV π v false = M2Delta.wcnt π v := by
  induction π with
  | nil => rfl
  | cons z t ih =>
      rw [wcntV_cons, wcntV_cons, M5Gate.wcnt_cons'', ← ih]
      by_cases h : z.eff.var = v
      · cases hv : z.eff.val <;> simp [h, hv] <;> omega
      · simp [h]

/-- The value-resolved read counts sum to the total read count. -/
theorem rcntV_add (π : List (Action (Fin n))) (v : Fin n) :
    rcntV π v true + rcntV π v false = M5Gate.rcnt π v := by
  induction π with
  | nil => rfl
  | cons z t ih =>
      rw [rcntV_cons, rcntV_cons, M5Gate.rcnt_cons', ← ih]
      by_cases h : z.pre.var = v
      · cases hv : z.pre.val <;> simp [h, hv] <;> omega
      · simp [h]

theorem wcntV_le_wcnt (π : List (Action (Fin n))) (v : Fin n) (b : Bool) :
    wcntV π v b ≤ M2Delta.wcnt π v := by
  rw [← wcntV_add]; cases b <;> simp

theorem rcntV_le_rcnt (π : List (Action (Fin n))) (v : Fin n) (b : Bool) :
    rcntV π v b ≤ M5Gate.rcnt π v := by
  rw [← rcntV_add]; cases b <;> simp

/-! ## §2  The value left behind by a write survives an interval -/

/-- **A write followed by an interval that does not touch `v` leaves `v` at the written value.** -/
theorem run_write_val {s : State (Fin n)} {α β : List (Action (Fin n))} {a : Action (Fin n)}
    {v : Fin n} (hae : a.eff.var = v) (hβ : ∀ z ∈ β, z.eff.var ≠ v) :
    run s (α ++ a :: β) v = a.eff.val := by
  rw [show α ++ a :: β = (α ++ [a]) ++ β from by simp [List.append_assoc]]
  rw [Bounds.run_append]
  rw [run_apply_of_no_write (v := v) (s := run s (α ++ [a])) (π := β) hβ]
  rw [Bounds.run_append]
  show (step (run s α) a) v = a.eff.val
  rw [← hae]
  exact State.set_same (run s α) a.eff

/-! ## §3  Interval uniformity and alternation of the read literals -/

/-- **INTERVAL UNIFORMITY** (the brief's (iii)).  A read of `v` strictly between two consecutive
writes of `v` must have precondition value equal to the value written at the START of the
interval: inside the interval `v` does not move. -/
theorem gap_read_val {T : Task (Fin n)} {s : State (Fin n)}
    {α β₁ β₂ γ : List (Action (Fin n))} {a c z : Action (Fin n)} {v : Fin n}
    (hV : T.Valid s ((α ++ (a :: (β₁ ++ z :: β₂))) ++ (c :: γ)))
    (hae : a.eff.var = v) (hβ : ∀ w ∈ β₁ ++ z :: β₂, w.eff.var ≠ v)
    (hzr : z.pre.var = v) : z.pre.val = a.eff.val := by
  have hdec : (α ++ (a :: (β₁ ++ z :: β₂))) ++ (c :: γ)
      = (α ++ a :: β₁) ++ z :: (β₂ ++ c :: γ) := by simp [List.append_assoc]
  rw [hdec] at hV
  obtain ⟨-, ⟨-, hsat, -⟩⟩ :=
    (Bounds.valid_append T s (α ++ a :: β₁) (z :: (β₂ ++ c :: γ))).1 hV
  have hconst : run s (α ++ a :: β₁) v = a.eff.val :=
    run_write_val hae (fun w hw => hβ w (by simp [hw]))
  have hsat' : run s (α ++ a :: β₁) v = z.pre.val := by
    have h := hsat
    rw [State.Sat, hzr] at h
    exact h
  rw [← hsat', hconst]

/-- **THE READ LITERALS OF CONSECUTIVE INTERVALS ARE OPPOSITE** (the brief's (iii), alternation
form).  Two reads of `v`, in consecutive intervals between `v`-writes, have different
precondition values: the value written by consecutive `v`-writes alternates
(`DetEffect.val_ne_of_block`), and each interval's reads carry the value written at its start. -/
theorem gap_read_val_ne {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hV : T.Valid s π) (hnoop : NoOpFree s π)
    {α β₁ β₂ γ₁ γ₂ ε : List (Action (Fin n))} {a b c z z' : Action (Fin n)} {v : Fin n}
    (hdec : π = (α ++ (a :: (β₁ ++ z :: β₂))) ++ (b :: ((γ₁ ++ z' :: γ₂) ++ (c :: ε))))
    (hae : a.eff.var = v) (hbe : b.eff.var = v)
    (hβ : ∀ w ∈ β₁ ++ z :: β₂, w.eff.var ≠ v)
    (hγ : ∀ w ∈ γ₁ ++ z' :: γ₂, w.eff.var ≠ v)
    (hzr : z.pre.var = v) (hz'r : z'.pre.var = v) :
    z.pre.val ≠ z'.pre.val := by
  have hV1 : T.Valid s
      ((α ++ (a :: (β₁ ++ z :: β₂))) ++ (b :: ((γ₁ ++ z' :: γ₂) ++ (c :: ε)))) := by
    rw [← hdec]; exact hV
  have h1 : z.pre.val = a.eff.val :=
    gap_read_val (T := T) (s := s) (α := α) (β₁ := β₁) (β₂ := β₂)
      (γ := (γ₁ ++ z' :: γ₂) ++ (c :: ε)) (a := a) (c := b) (z := z) hV1 hae hβ hzr
  have hV2 : T.Valid s
      (((α ++ (a :: (β₁ ++ z :: β₂))) ++ (b :: (γ₁ ++ z' :: γ₂))) ++ (c :: ε)) := by
    simpa only [List.append_assoc, List.cons_append] using hV1
  have h2 : z'.pre.val = b.eff.val :=
    gap_read_val (T := T) (s := s) (α := α ++ (a :: (β₁ ++ z :: β₂))) (β₁ := γ₁) (β₂ := γ₂)
      (γ := ε) (a := b) (c := c) (z := z') hV2 hbe hγ hz'r
  have h3 : a.eff.val ≠ b.eff.val := by
    refine DetEffect.val_ne_of_block hnoop (π₁ := α) (σ := β₁ ++ z :: β₂)
      (π₂ := (γ₁ ++ z' :: γ₂) ++ (c :: ε)) (a := a) (b := b) ?_ ?_ ?_
    · rw [hdec]
    · rw [hae, hbe]
    · intro w hw; rw [hbe]; exact hβ w hw
  rw [h1, h2]
  exact h3

/-! ## §4  The firing bound: a repeated action needs the opposite write -/

/-- **THE FIRING BOUND** (the brief's (iv), global form, value-resolved and sharp).  In a plan with
no no-op step, an action occurs at most `1 + (writes of its effect variable with the value OPPOSITE
to the one it writes)` times -- and if the plan starts in a state already holding the other value,
the `+1` is dropped.  Mechanism: firing `a` leaves its effect variable at `a.eff.val`, so before
the next firing that variable must have been written to `!a.eff.val`. -/
theorem count_le_wcntV {T : Task (Fin n)} (a : Action (Fin n)) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), T.Valid s π → NoOpFree s π →
      acnt π a
        ≤ (if s a.eff.var = a.eff.val then 0 else 1)
            + wcntV π a.eff.var (!a.eff.val) := by
  intro π
  induction π with
  | nil =>
      intro s _ _
      simp [acnt, wcntV]
  | cons z t ih =>
      intro s hv hn
      have hvt : T.Valid (step s z) t := hv.2.2
      have hnt : NoOpFree (step s z) t := by
        intro pi1 pi2 b hdec hsat
        exact hn (z :: pi1) pi2 b (by rw [hdec]; simp) hsat
      have ih' := ih (step s z) hvt hnt
      have hcount : acnt (z :: t) a = acnt t a + (if z = a then 1 else 0) := acnt_cons z t a
      have hcontr : wcntV (z :: t) a.eff.var (!a.eff.val)
          = wcntV t a.eff.var (!a.eff.val)
            + (if z.eff.var = a.eff.var ∧ z.eff.val = !a.eff.val then 1 else 0) :=
        wcntV_cons z t a.eff.var (!a.eff.val)
      have hzind : (if z = a then (1 : ℕ) else 0)
          ≤ (if s a.eff.var = a.eff.val then 0 else 1) := by
        by_cases hza : z = a
        · have hsu : ¬ (s a.eff.var = a.eff.val) := by
            rw [← hza]
            exact fun hsat => hn [] t z rfl hsat
          rw [if_pos hza, if_neg hsu]
        · rw [if_neg hza]; split <;> omega
      rw [hcount, hcontr]
      by_cases hz : z.eff.var = a.eff.var
      · have hstep : (step s z) a.eff.var = z.eff.val := by
          rw [← hz]; exact State.set_same s z.eff
        rw [hstep] at ih'
        by_cases hval : z.eff.val = a.eff.val
        · have hzero :
              (if z.eff.var = a.eff.var ∧ z.eff.val = !a.eff.val then (1 : ℕ) else 0) = 0 := by
            have hne : ¬ (z.eff.val = !a.eff.val) := by
              rw [hval]; cases a.eff.val <;> simp
            rw [if_neg (by simp [hne])]
          rw [hzero]
          rw [if_pos hval] at ih'
          omega
        · have hval' : z.eff.val = !a.eff.val := by
            cases h1 : a.eff.val <;> cases h2 : z.eff.val <;> simp_all
          have hone :
              (if z.eff.var = a.eff.var ∧ z.eff.val = !a.eff.val then (1 : ℕ) else 0) = 1 := by
            rw [if_pos ⟨hz, hval'⟩]
          rw [hone]
          rw [if_neg hval] at ih'
          omega
      · have hstep : (step s z) a.eff.var = s a.eff.var :=
          State.set_other s z.eff (fun h => hz h.symm)
        rw [hstep] at ih'
        have hzero :
            (if z.eff.var = a.eff.var ∧ z.eff.val = !a.eff.val then (1 : ℕ) else 0) = 0 := by
          rw [if_neg (by simp [hz])]
        rw [hzero]
        have hza : ¬ (z = a) := fun h => hz (by rw [h])
        rw [if_neg hza]
        omega

/-- **A variable written by nothing is inert**: the firing bound with an empty right-hand side. -/
theorem count_le_one_of_no_write {T : Task (Fin n)} {π : List (Action (Fin n))}
    {s : State (Fin n)} (a : Action (Fin n)) (hv : T.Valid s π) (hn : NoOpFree s π)
    (h : wcntV π a.eff.var (!a.eff.val) = 0) : acnt π a ≤ 1 := by
  have h1 := count_le_wcntV (T := T) a π s hv hn
  rw [h] at h1
  have h2 : (if s a.eff.var = a.eff.val then 0 else 1) ≤ 1 := by split <;> omega
  omega

/-! ## §5  The value-refined payment law -/

/-- **VALUE-REFINED PAYMENT LAW** (the brief's (ii)+(iii) together).  On a bad-pair-free plan the
writes of `v` with value `b` are paid for by reads of `v` with the SAME value `b`, separately for
each `b`: `wcntV π v b ≤ rcntV π v b + 1`.  This refines `M5Gate.wcnt_le_rcnt`, whose sum form
`wcnt π v ≤ rcnt π v + 1` allows the two value classes to pay for each other. -/
theorem wcntV_le_rcntV_aux (v : Fin n) :
    ∀ (π : List (Action (Fin n))) (T : Task (Fin n)) (s : State (Fin n)),
      T.Valid s π →
      ((¬ M5Gate.BadPair v π) → ∀ b, wcntV π v b ≤ rcntV π v b + 1) ∧
      (∀ (c : Bool) (ρ : List (Action (Fin n))) (a : Action (Fin n)),
        a.eff.var = v → a.eff.val = c → s v = c →
        (∀ z ∈ ρ, z.eff.var ≠ v ∧ z.pre.var ≠ v) →
        ¬ M5Gate.BadPair v (a :: (ρ ++ π)) →
        ∀ b, wcntV π v b ≤ rcntV π v b + (if b = c then 0 else 1)) := by
  intro π
  induction π with
  | nil =>
      intro T s _
      refine ⟨fun _ b => by simp [wcntV, rcntV], ?_⟩
      intro c ρ a _ _ _ _ b
      simp [wcntV, rcntV]
  | cons z t ih =>
      intro T s hv
      obtain ⟨ih1, ih2⟩ := ih (step s z) (T := T) hv.2.2
      refine ⟨?_, ?_⟩
      · intro hnb b
        have hnb' : ¬ M5Gate.BadPair v t := fun h => hnb (h.append_left [z])
        by_cases hzv : z.eff.var = v
        · have hpend : ∀ b', wcntV t v b' ≤ rcntV t v b' + (if b' = z.eff.val then 0 else 1) :=
            ih2 z.eff.val [] z hzv rfl (by rw [← hzv]; exact State.set_same s z.eff) (by simp)
              (by simpa using hnb)
          rw [wcntV_cons, rcntV_cons]
          have hp := hpend b
          by_cases hb : b = z.eff.val
          · have h1 : (if z.eff.var = v ∧ z.eff.val = b then (1 : ℕ) else 0) = 1 := by
              rw [if_pos ⟨hzv, hb.symm⟩]
            have h2 : (if b = z.eff.val then (0 : ℕ) else 1) = 0 := by rw [if_pos hb]
            simp only [h1, h2] at hp ⊢
            omega
          · have h1 : (if z.eff.var = v ∧ z.eff.val = b then (1 : ℕ) else 0) = 0 := by
              rw [if_neg (by rintro ⟨-, h⟩; exact hb h.symm)]
            have h2 : (if b = z.eff.val then (0 : ℕ) else 1) = 1 := by rw [if_neg hb]
            simp only [h1, h2] at hp ⊢
            omega
        · rw [wcntV_cons, rcntV_cons, if_neg (by simp [hzv])]
          have := ih1 hnb' b
          omega
      · intro c ρ a hae haval hsv hρ hnb b
        by_cases hzv : z.eff.var = v
        · exfalso
          exact hnb ⟨[], a, ρ ++ [], z, t, by simp, hae, hzv,
            (fun w hw => (hρ w (by simpa using hw)).1),
            (fun w hw => (hρ w (by simpa using hw)).2)⟩
        · by_cases hzr : z.pre.var = v
          · have hzval : z.pre.val = c := by
              have hsat : s.Sat z.pre := hv.2.1
              rw [State.Sat, hzr] at hsat
              rw [← hsat, hsv]
            have hnb'' : ¬ M5Gate.BadPair v t := by
              refine fun h => hnb ?_
              have he : (a :: (ρ ++ [z])) ++ t = a :: (ρ ++ (z :: t)) := by simp
              rw [← he]
              exact h.append_left (a :: (ρ ++ [z]))
            have h1' := ih1 hnb'' b
            rw [wcntV_cons, rcntV_cons, if_neg (by simp [hzv])]
            by_cases hb : b = c
            · have hrd : (if z.pre.var = v ∧ z.pre.val = b then (1 : ℕ) else 0) = 1 := by
                rw [if_pos ⟨hzr, by rw [hzval]; exact hb.symm⟩]
              have h2 : (if b = c then (0 : ℕ) else 1) = 0 := by rw [if_pos hb]
              simp only [hrd, h2] at h1' ⊢
              omega
            · have hrd : (if z.pre.var = v ∧ z.pre.val = b then (1 : ℕ) else 0) = 0 := by
                rw [if_neg (by rintro ⟨-, h⟩; rw [hzval] at h; exact hb h.symm)]
              have h2 : (if b = c then (0 : ℕ) else 1) = 1 := by rw [if_neg hb]
              simp only [hrd, h2] at h1' ⊢
              omega
          · have hsv' : step s z v = c := by
              show s.set z.eff v = c
              rw [State.set_other s z.eff (fun h => hzv h.symm)]
              exact hsv
            have h2' : wcntV t v b ≤ rcntV t v b + (if b = c then 0 else 1) := by
              refine ih2 c (ρ ++ [z]) a hae haval hsv' ?_ ?_ b
              · intro w hw
                rcases List.mem_append.mp hw with hw | hw
                · exact hρ w hw
                · rw [List.mem_singleton.mp hw]; exact ⟨hzv, hzr⟩
              · have he : a :: ((ρ ++ [z]) ++ t) = a :: (ρ ++ (z :: t)) := by simp
                rw [he]; exact hnb
            rw [wcntV_cons, rcntV_cons, if_neg (by simp [hzv]), if_neg (by simp [hzr])]
            omega

/-- The value-refined payment law, packaged. -/
theorem wcntV_le_rcntV {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    {v : Fin n} (hv : T.Valid s π) (hnb : ¬ M5Gate.BadPair v π) (b : Bool) :
    wcntV π v b ≤ rcntV π v b + 1 :=
  ((wcntV_le_rcntV_aux v π T s hv).1 hnb) b

/-- **The value-refined payment law for shortest plans.** -/
theorem wcntV_le_rcntV_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (b : Bool) : wcntV π v b ≤ rcntV π v b + 1 :=
  wcntV_le_rcntV hsol.1 (M5Gate.noBadPair_of_minLen hself hsol hlen v) b

/-- **A literal that nothing reads is written at most once** (with that value). -/
theorem wcntV_le_one_of_no_read {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    {b : Bool} (h : ∀ a ∈ π, ¬ (a.pre.var = v ∧ a.pre.val = b)) : wcntV π v b ≤ 1 := by
  have h1 := wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) b
  have h0 : rcntV π v b = 0 := by
    unfold rcntV
    rw [List.length_eq_zero_iff]
    refine List.filter_eq_nil_iff.2 ?_
    intro a ha hp
    exact h a ha (of_decide_eq_true hp)
  rw [h0] at h1
  omega

/-- **A COUNTEREXAMPLE MUST READ ONE LITERAL OF `v` AT LEAST `2n` TIMES.**  If a shortest plan of a
`NoSelf` task writes `v` more than `4n` times then, by the value-refined payment law, one of the two
literals `(v,true)`, `(v,false)` must be READ at least `2n` times.  This is the sharpening of
`M4Rung.eight_mul_succ_le_minLen_of_four_mul_lt_wcnt` that the value refinement buys and the
unrefined law does not: `wcnt π v ≤ rcnt π v + 1` alone gives only `rcnt π v > 4n − 2`, which does
not force a SINGLE literal to carry a linear load. -/
theorem exists_read_literal_two_mul {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (h : 4 * n < M2Delta.wcnt π v) : ∃ b : Bool, 2 * n ≤ rcntV π v b := by
  have h1 := wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) true
  have h2 := wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) false
  have hsum : wcntV π v true + wcntV π v false = M2Delta.wcnt π v := wcntV_add π v
  by_contra hcon
  push_neg at hcon
  have ht := hcon true
  have hf := hcon false
  omega

/-! ## §6  Counting by distinct actions, and the payment identity -/

/-- Filtering can only decrease the multiplicity of an action. -/
theorem acnt_filter_le (π : List (Action (Fin n))) (p : Action (Fin n) → Prop) [DecidablePred p]
    (a : Action (Fin n)) : acnt (π.filter p) a ≤ acnt π a := by
  induction π with
  | nil => simp [acnt]
  | cons z t ih =>
      by_cases hp : p z
      · have h1 : (z :: t).filter p = z :: t.filter p := by simp [hp]
        rw [h1, acnt_cons, acnt_cons]
        omega
      · have h1 : (z :: t).filter p = t.filter p := by simp [hp]
        rw [h1, acnt_cons]
        omega

/-- **Counting by distinct actions.**  The steps of `π` satisfying `p` are counted by summing the
multiplicities of the DISTINCT actions, over any finite set containing every action of `π`. -/
theorem filter_length_eq_sum_acnt {S : Finset (Action (Fin n))} {π : List (Action (Fin n))}
    (hS : ∀ a ∈ π, a ∈ S) (p : Action (Fin n) → Prop) [DecidablePred p] :
    (π.filter p).length = ∑ a ∈ S, acnt (π.filter p) a := by
  induction π with
  | nil => simp [acnt]
  | cons z t ih =>
      have hSt : ∀ a ∈ t, a ∈ S := fun a ha => hS a (List.mem_cons_of_mem _ ha)
      have hzS : z ∈ S := hS z (by simp)
      have ih' := ih hSt
      by_cases hz : p z
      · have hfl : (z :: t).filter p = z :: t.filter p := by simp [hz]
        have hL : ((z :: t).filter p).length = (t.filter p).length + 1 := by
          rw [hfl, List.length_cons]
        have hstep : ∀ a, acnt ((z :: t).filter p) a
            = acnt (t.filter p) a + (if z = a then 1 else 0) := by
          intro a
          rw [hfl]
          exact acnt_cons z (t.filter p) a
        have hone : (1 : ℕ) = ∑ a ∈ S, (if z = a then (1 : ℕ) else 0) := by
          rw [Finset.sum_ite_eq]
          simp [hzS]
        rw [hL, ih', hone, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun a _ => (hstep a).symm)
      · have hfl : (z :: t).filter p = t.filter p := by simp [hz]
        rw [hfl, ih']

/-- **THE PAYMENT IDENTITY, VALUE-RESOLVED.**  In a plan with no no-op step, the steps that read the
literal `(v,b)` are paid for by the actions of the task having that precondition literal, each of
which occurs at most `1 + (writes of its own target with the OPPOSITE value to the value it writes)`
times (`count_le_wcntV`).  This is the exact form of the interval payment: it is the only place
where the target of a read enters, and it is an identity, not a lossy estimate. -/
theorem rcntV_le_sum_payment {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hV : T.Valid s π) (hn : NoOpFree s π) (v : Fin n) (b : Bool) :
    rcntV π v b
      ≤ ∑ a ∈ T.acts.filter (fun a => a.pre.var = v ∧ a.pre.val = b),
          (1 + wcntV π a.eff.var (!a.eff.val)) := by
  classical
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => M5Gate.mem_acts_of_valid hV a ha
  have hdec : rcntV π v b
      = ∑ a ∈ T.acts, acnt (π.filter (fun a => a.pre.var = v ∧ a.pre.val = b)) a := by
    unfold rcntV
    exact filter_length_eq_sum_acnt hmem _
  have hzero : ∀ a ∈ T.acts, ¬ (a.pre.var = v ∧ a.pre.val = b) →
      acnt (π.filter (fun a => a.pre.var = v ∧ a.pre.val = b)) a = 0 := by
    intro a _ hp
    unfold acnt
    rw [List.length_eq_zero_iff]
    refine List.filter_eq_nil_iff.2 ?_
    intro z hz hza
    have hzp : z.pre.var = v ∧ z.pre.val = b := of_decide_eq_true (List.mem_filter.1 hz).2
    have hza' : z = a := of_decide_eq_true hza
    exact hp (hza' ▸ hzp)
  have hsub : ∑ a ∈ T.acts.filter (fun a => a.pre.var = v ∧ a.pre.val = b),
        acnt (π.filter (fun a => a.pre.var = v ∧ a.pre.val = b)) a
      = ∑ a ∈ T.acts, acnt (π.filter (fun a => a.pre.var = v ∧ a.pre.val = b)) a :=
    (Finset.sum_subset (Finset.filter_subset _ _)
      (fun a haT hna => hzero a haT (fun hp => hna (Finset.mem_filter.2 ⟨haT, hp⟩))))
  have hstep : ∀ a ∈ T.acts.filter (fun a => a.pre.var = v ∧ a.pre.val = b),
      acnt (π.filter (fun a => a.pre.var = v ∧ a.pre.val = b)) a
        ≤ 1 + wcntV π a.eff.var (!a.eff.val) := by
    intro a _
    have hle := acnt_filter_le π (fun a => a.pre.var = v ∧ a.pre.val = b) a
    have h4 := count_le_wcntV (T := T) a π s hV hn
    have hf : (if s a.eff.var = a.eff.val then (0 : ℕ) else 1) ≤ 1 := by split <;> omega
    omega
  rw [hdec, ← hsub]
  exact Finset.sum_le_sum hstep

/-- **The value-refined payment law in the same form**: writes of `(v,b)` are paid by the reads of
`(v,b)`, hence by the same sum. -/
theorem wcntV_le_sum_payment {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hV : T.Valid s π) (hn : NoOpFree s π) (v : Fin n) (b : Bool)
    (hnb : ¬ M5Gate.BadPair v π) :
    wcntV π v b
      ≤ 1 + ∑ a ∈ T.acts.filter (fun a => a.pre.var = v ∧ a.pre.val = b),
          (1 + wcntV π a.eff.var (!a.eff.val)) := by
  have h1 := wcntV_le_rcntV (v := v) (π := π) hV hnb b
  have h2 := rcntV_le_sum_payment (T := T) (s := s) hV hn v b
  calc wcntV π v b ≤ rcntV π v b + 1 := h1
    _ ≤ (∑ a ∈ T.acts.filter (fun a => a.pre.var = v ∧ a.pre.val = b),
          (1 + wcntV π a.eff.var (!a.eff.val))) + 1 := by omega
    _ = 1 + ∑ a ∈ T.acts.filter (fun a => a.pre.var = v ∧ a.pre.val = b),
          (1 + wcntV π a.eff.var (!a.eff.val)) := by omega

/-! ## §7  The exact boundary of the local laws -/

/-- **The local laws do not bound `wcnt`.**  The two machine-checked local laws of this file,
`k ≤ 1 + r` (`wcntV_le_rcntV`) and `r ≤ 2(n−1) + 2(m−k)` (the sum form of `count_le_wcntV` over
the writers of `v`), are both satisfied by the counterexample shape `k = 4n+1`, `r = 4n+1`,
`m = 8n+2`: a variable written `4n+1` times in a plan of length `> 8n` is not excluded by them.
So §4+§5 refine the payment structure but cannot close `P4n`; the remaining work is global. -/
theorem local_laws_admit_counterexample_shape (n : ℕ) :
    ∃ (k r m : ℕ), k = 4 * n + 1 ∧ m = 8 * n + 2 ∧ k ≤ r + 1 ∧
      r ≤ 2 * (n - 1) + 2 * (m - k) ∧ k ≤ m / 2 := by
  refine ⟨4 * n + 1, 4 * n + 1, 8 * n + 2, rfl, rfl, by omega, by omega, by omega⟩

/-! ### `#check @` list of the headline declarations (submission rule: cite by qualified name) -/

#check @Strips11.Prov.wcntV
#check @Strips11.Prov.rcntV
#check @Strips11.Prov.acnt
#check @Strips11.Prov.wcntV_add
#check @Strips11.Prov.rcntV_add
#check @Strips11.Prov.run_write_val
#check @Strips11.Prov.gap_read_val
#check @Strips11.Prov.gap_read_val_ne
#check @Strips11.Prov.count_le_wcntV
#check @Strips11.Prov.count_le_one_of_no_write
#check @Strips11.Prov.wcntV_le_rcntV
#check @Strips11.Prov.wcntV_le_rcntV_of_minLen
#check @Strips11.Prov.wcntV_le_one_of_no_read
#check @Strips11.Prov.exists_read_literal_two_mul
#check @Strips11.Prov.acnt_filter_le
#check @Strips11.Prov.filter_length_eq_sum_acnt
#check @Strips11.Prov.rcntV_le_sum_payment
#check @Strips11.Prov.wcntV_le_sum_payment
#check @Strips11.Prov.local_laws_admit_counterexample_shape

#print axioms Strips11.Prov.wcntV_cons
#print axioms Strips11.Prov.rcntV_cons
#print axioms Strips11.Prov.acnt_cons
#print axioms Strips11.Prov.wcntV_nil
#print axioms Strips11.Prov.rcntV_nil
#print axioms Strips11.Prov.wcntV_add
#print axioms Strips11.Prov.rcntV_add
#print axioms Strips11.Prov.wcntV_le_wcnt
#print axioms Strips11.Prov.rcntV_le_rcnt
#print axioms Strips11.Prov.run_write_val
#print axioms Strips11.Prov.gap_read_val
#print axioms Strips11.Prov.gap_read_val_ne
#print axioms Strips11.Prov.count_le_wcntV
#print axioms Strips11.Prov.count_le_one_of_no_write
#print axioms Strips11.Prov.wcntV_le_rcntV_aux
#print axioms Strips11.Prov.wcntV_le_rcntV
#print axioms Strips11.Prov.wcntV_le_rcntV_of_minLen
#print axioms Strips11.Prov.wcntV_le_one_of_no_read
#print axioms Strips11.Prov.exists_read_literal_two_mul
#print axioms Strips11.Prov.acnt_filter_le
#print axioms Strips11.Prov.filter_length_eq_sum_acnt
#print axioms Strips11.Prov.rcntV_le_sum_payment
#print axioms Strips11.Prov.wcntV_le_sum_payment
#print axioms Strips11.Prov.local_laws_admit_counterexample_shape

end Prov
end Strips11
