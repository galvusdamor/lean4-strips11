/-
The relocation calculus for STRIPS-1-1 (write-count calculus, machine-checked).

This file makes precise, and proves, the accounting that the notes state on paper and use as the
sharpest per-variable inequality on record (HANDOFF §48 addenda 3, 10, 13, 16):

* **No-op-free normal form.**  A step whose effect already holds leaves the state unchanged, so
  deleting it keeps the plan valid.  Hence every solvable task has a *shortest* plan in which
  every action changes the state.

* **Writes alternate.**  In such a plan, two consecutive writes to a variable set opposite values.

* **Relocation calculus.**  Call a step a *relocation* if its precondition variable differs from
  its effect variable (a self-flip is not a relocation).  Then for a shortest plan

      |π|  ≤  2·(number of relocations)  +  n .

  The proof is an injection: every write of a variable to a value it does not keep (a *break*)
  must be followed, before the next write of that variable, by a step that reads that variable --
  otherwise the break and its partner write can both be deleted, shortening the plan.  A step
  reads one variable, so the witness map is injective on breaks.

* **Consequence: the open question is exactly a bound on relocations.**  Hence

      PolyPlans  ↔  (some polynomial bounds the number of relocations of a solving plan),

  i.e. the small-solution hypothesis is precisely the statement that relocations can be made
  polynomial.  Machine-checked here as `polyPlans_iff_polyReloc`.

* **A new unconditional polynomial class**: a task all of whose actions are self-flips
  (`pre.var = eff.var`) has `minLen ≤ n` (`minLen_le_card_of_selfFlip`).
-/
import Strips11.Residual

namespace Strips11

open Classical

variable {n : ℕ}

/-! ### The list API for plans -/

theorem valid_cons (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n))
    (t : List (Action (Fin n))) :
    T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t := Iff.rfl

theorem run_append (s : State (Fin n)) (π₁ π₂ : List (Action (Fin n))) :
    run s (π₁ ++ π₂) = run (run s π₁) π₂ := by
  induction π₁ generalizing s with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, run, ih]

theorem valid_append (T : Task (Fin n)) (s : State (Fin n)) (π₁ π₂ : List (Action (Fin n))) :
    T.Valid s (π₁ ++ π₂) ↔ T.Valid s π₁ ∧ T.Valid (run s π₁) π₂ := by
  induction π₁ generalizing s with
  | nil => simp only [List.nil_append, run]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a t ih =>
    rw [List.cons_append, valid_cons T s a (t ++ π₂), ih (step s a), valid_cons T s a t]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
           fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem valid_append_singleton (T : Task (Fin n)) (s : State (Fin n))
    (π : List (Action (Fin n))) (a : Action (Fin n)) :
    T.Valid s (π ++ [a]) ↔ T.Valid s π ∧ a ∈ T.acts ∧ (run s π).Sat a.pre := by
  rw [valid_append]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3, trivial⟩

theorem run_append_singleton (s : State (Fin n)) (π : List (Action (Fin n)))
    (a : Action (Fin n)) : run s (π ++ [a]) = step (run s π) a := by
  rw [run_append]; rfl

theorem solves_of_append_singleton {T : Task (Fin n)} {π : List (Action (Fin n))}
    {a : Action (Fin n)} (hvalid : T.Valid T.init (π ++ [a]))
    (hgoal : ∀ l ∈ T.goal, (run T.init (π ++ [a])).Sat l) : T.Solves (π ++ [a]) :=
  ⟨hvalid, hgoal⟩

/-! ### No-op steps are deletable -/

theorem step_eq_self_of_sat {s : State (Fin n)} {a : Action (Fin n)} (h : s.Sat a.eff) :
    step s a = s := State.set_eq_self h

theorem valid_erase_noop {T : Task (Fin n)} {s : State (Fin n)}
    {π₁ π₂ : List (Action (Fin n))} {a : Action (Fin n)}
    (hv : T.Valid s (π₁ ++ a :: π₂)) (h : (run s π₁).Sat a.eff) :
    T.Valid s (π₁ ++ π₂) := by
  rw [valid_append] at hv ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨h1, ?_⟩
  rw [← step_eq_self_of_sat h]
  exact h4

theorem run_erase_noop {s : State (Fin n)} {π₁ π₂ : List (Action (Fin n))}
    {a : Action (Fin n)} (h : (run s π₁).Sat a.eff) :
    run s (π₁ ++ π₂) = run s (π₁ ++ a :: π₂) := by
  rw [run_append, run_append]
  rw [show run (run s π₁) (a :: π₂) = run (step (run s π₁) a) π₂ from rfl,
    step_eq_self_of_sat h]

/-- `π` is free of no-op steps when started from `s`: no action's effect already holds at the
state in which the action is applied. -/
def NoOpFree (s : State (Fin n)) (π : List (Action (Fin n))) : Prop :=
  ∀ (π₁ π₂ : List (Action (Fin n))) (a : Action (Fin n)),
    π = π₁ ++ a :: π₂ → ¬ (run s π₁).Sat a.eff

theorem noOpFree_iff {s : State (Fin n)} {π : List (Action (Fin n))} :
    NoOpFree s π ↔ ∀ (π₁ π₂ : List (Action (Fin n))) (a : Action (Fin n)),
      π = π₁ ++ a :: π₂ → ¬ (run s π₁).Sat a.eff := Iff.rfl

/-! ### Relocations -/

/-- Boolean indicator: the step is a relocation, i.e. its precondition variable differs from its
effect variable.  A self-flip (`pre.var = eff.var`) is not a relocation. -/
def isRelocB (a : Action (Fin n)) : Bool := a.pre.var != a.eff.var

theorem isRelocB_eq (a : Action (Fin n)) : (isRelocB a = true) ↔ a.pre.var ≠ a.eff.var := by
  unfold isRelocB; exact bne_iff_ne

/-- The number of relocation steps of a plan. -/
def relocCount (π : List (Action (Fin n))) : ℕ := π.countP isRelocB

theorem relocCount_append (π₁ π₂ : List (Action (Fin n))) :
    relocCount (π₁ ++ π₂) = relocCount π₁ + relocCount π₂ := by
  simp [relocCount, List.countP_append]

theorem relocCount_le_length (π : List (Action (Fin n))) : relocCount π ≤ π.length :=
  List.countP_le_length

theorem relocCount_cons_le (a : Action (Fin n)) (t : List (Action (Fin n))) :
    relocCount (a :: t) ≤ relocCount t + 1 := by
  unfold relocCount
  rw [List.countP_cons]
  split <;> omega

/-- Deleting two steps does not increase the number of relocations. -/
theorem relocCount_erase_two (π₁ σ π₂ : List (Action (Fin n)))
    (a b : Action (Fin n)) :
    relocCount (π₁ ++ σ ++ π₂) ≤ relocCount (π₁ ++ a :: σ ++ b :: π₂) := by
  unfold relocCount
  rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append]
  rw [List.countP_cons, List.countP_cons]
  split <;> split <;> omega

/-- A shortest plan with a bounded number of relocations, which moreover is free of no-op steps. -/
theorem exists_min_noOpFree (T : Task (Fin n)) (R : ℕ)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ R) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ R ∧
      (∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R →
        π.length ≤ π'.length) ∧ NoOpFree T.init π := by
  classical
  have hex : ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ R ∧
      π.length = m := by
    obtain ⟨π, h1, h2⟩ := h
    exact ⟨π.length, π, h1, h2, rfl⟩
  obtain ⟨π, hsol, hR, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R →
      π.length ≤ π'.length := by
    intro π' h1 h2
    rw [hlen]
    exact Nat.find_min' hex ⟨π', h1, h2, rfl⟩
  refine ⟨π, hsol, hR, hmin, ?_⟩
  intro π₁ π₂ a hdec hsateff
  have hshort : (π₁ ++ π₂).length < π.length := by rw [hdec]; simp
  have hsol' : T.Solves (π₁ ++ π₂) := by
    obtain ⟨hval, hgoal⟩ := hsol
    rw [hdec] at hval hgoal
    refine ⟨valid_erase_noop (s := T.init) (π₁ := π₁) (π₂ := π₂) (a := a) hval hsateff, ?_⟩
    intro l hl
    rw [run_erase_noop (s := T.init) (π₁ := π₁) (π₂ := π₂) (a := a) hsateff]
    exact hgoal l hl
  have hR' : relocCount (π₁ ++ π₂) ≤ R := by
    rw [hdec] at hR
    unfold relocCount at hR ⊢
    rw [List.countP_append] at hR
    rw [List.countP_cons] at hR
    rw [List.countP_append]
    split at hR <;> omega
  have := hmin (π₁ ++ π₂) hsol' hR'
  omega

/-! ### States that agree off one variable -/

/-- Two states agree off the variable `v`. -/
def AgreeOff (v : Fin n) (s t : State (Fin n)) : Prop := ∀ w, w ≠ v → s w = t w

theorem agreeOff_symm {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t) :
    AgreeOff v t s := fun w hw => (h w hw).symm

theorem agreeOff_step {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t)
    {a : Action (Fin n)} (_ha : a.eff.var ≠ v) : AgreeOff v (step s a) (step t a) := by
  intro w hw
  show (s.set a.eff) w = (t.set a.eff) w
  by_cases hw' : w = a.eff.var
  · rw [hw', State.set_same, State.set_same]
  · rw [State.set_other _ _ hw', State.set_other _ _ hw']
    exact h w hw

/-- A single step only changes its effect variable. -/
theorem agreeOff_self_step (v : Fin n) (s : State (Fin n)) {a : Action (Fin n)}
    (ha : a.eff.var = v) : AgreeOff v s (step s a) := by
  intro w hw
  have hw' : w ≠ a.eff.var := by
    intro hh
    exact hw (hh.trans ha)
  show s w = (s.set a.eff) w
  rw [State.set_other s a.eff hw']

theorem run_agreeOff {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t)
    {π : List (Action (Fin n))} (hW : ∀ a ∈ π, a.eff.var ≠ v) :
    AgreeOff v (run s π) (run t π) := by
  induction π generalizing s t with
  | nil => exact h
  | cons a u ih =>
    show AgreeOff v (run (step s a) u) (run (step t a) u)
    exact ih (agreeOff_step h (hW a (by simp))) (fun c hc => hW c (List.mem_cons_of_mem _ hc))

/-- A variable that is never written keeps its value. -/
theorem run_apply_of_no_write {v : Fin n} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hW : ∀ a ∈ π, a.eff.var ≠ v) : (run s π) v = s v := by
  induction π generalizing s with
  | nil => rfl
  | cons a u ih =>
    show run (step s a) u v = s v
    rw [ih (fun c hc => hW c (List.mem_cons_of_mem _ hc))]
    show (s.set a.eff) v = s v
    exact State.set_other s a.eff (Ne.symm (hW a (by simp)))

/-- Applicability transfers between states that agree off a variable that the plan does not touch. -/
theorem valid_congr {T : Task (Fin n)} {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t)
    {π : List (Action (Fin n))} (hR : ∀ a ∈ π, a.pre.var ≠ v) (hW : ∀ a ∈ π, a.eff.var ≠ v) :
    (T.Valid s π ↔ T.Valid t π) := by
  induction π generalizing s t with
  | nil => exact Iff.rfl
  | cons a u ih =>
    rw [valid_cons T s a u, valid_cons T t a u]
    have hpre : s.Sat a.pre ↔ t.Sat a.pre := by
      show s a.pre.var = a.pre.val ↔ t a.pre.var = a.pre.val
      rw [h a.pre.var (hR a (by simp))]
    rw [hpre]
    have hstep := ih (agreeOff_step h (hW a (by simp)))
      (fun c hc => hR c (List.mem_cons_of_mem _ hc))
      (fun c hc => hW c (List.mem_cons_of_mem _ hc))
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hstep.mp h3⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hstep.mpr h3⟩⟩

theorem valid_of_state_eq {T : Task (Fin n)} {s t : State (Fin n)} (h : s = t)
    {π : List (Action (Fin n))} : (T.Valid s π ↔ T.Valid t π) := by rw [h]


/-! ### Block deletion -/

theorem run_append_assoc (s : State (Fin n)) (π₁ σ π₂ : List (Action (Fin n))) :
    run s ((π₁ ++ σ) ++ π₂) = run (run (run s π₁) σ) π₂ := by
  rw [run_append, run_append]

theorem prefix_run (s : State (Fin n)) (π₁ σ : List (Action (Fin n))) (a : Action (Fin n)) :
    run s (π₁ ++ a :: σ) = run (step (run s π₁) a) σ := by
  rw [run_append]
  rfl

theorem Bool.eq_of_ne_of_ne {c x y : Bool} (hx : x ≠ c) (hy : y ≠ c) : x = y := by
  cases c <;> cases x <;> cases y <;> simp_all

/-- **Block deletion.**  In a plan that is shortest among those with at most `R` relocations and
free of no-op steps, two steps `a` and `b` writing the same variable `v`, separated by a stretch `σ`
that neither reads nor writes `v`, cannot occur: deleting `a` and `b` yields a shorter plan with at
most `R` relocations and the same final state. -/
theorem no_irrelevant_block {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π)
    {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)} {v : Fin n}
    (hdec : π = π₁ ++ a :: σ ++ b :: π₂)
    (haW : a.eff.var = v) (hbW : b.eff.var = v)
    (hσW : ∀ c ∈ σ, c.eff.var ≠ v) (hσR : ∀ c ∈ σ, c.pre.var ≠ v) : False := by
  classical
  -- no-op facts
  have hnoopA : ¬ (run T.init π₁).Sat a.eff := by
    refine hnoop π₁ (σ ++ b :: π₂) a ?_
    rw [hdec]
    exact List.append_assoc π₁ (a :: σ) (b :: π₂)
  have hnoopB : ¬ (run T.init (π₁ ++ a :: σ)).Sat b.eff :=
    hnoop (π₁ ++ a :: σ) π₂ b hdec
  -- validity decomposition
  have hval := hsol.1
  rw [hdec] at hval
  rw [valid_append] at hval
  obtain ⟨hval1, hval2⟩ := hval
  rw [valid_cons] at hval2
  obtain ⟨hbmem, hbpre, hval5⟩ := hval2
  rw [valid_append] at hval1
  obtain ⟨hval1a, hval1b⟩ := hval1
  rw [valid_cons] at hval1b
  obtain ⟨hamem, hapre, hvalσ⟩ := hval1b
  -- the prefix run
  have hU : run T.init (π₁ ++ a :: σ) = run (step (run T.init π₁) a) σ := prefix_run _ _ _ _
  -- agreement facts
  have hA : AgreeOff v (step (run T.init π₁) a) (run T.init π₁) :=
    agreeOff_symm (agreeOff_self_step v (run T.init π₁) haW)
  have hAgree : AgreeOff v (run (step (run T.init π₁) a) σ) (run (run T.init π₁) σ) :=
    run_agreeOff hA hσW
  have hva : (run (step (run T.init π₁) a) σ) v = a.eff.val := by
    rw [run_apply_of_no_write (s := step (run T.init π₁) a) hσW]
    show ((run T.init π₁).set a.eff) v = a.eff.val
    rw [← haW]
    exact State.set_same _ _
  have hvb : (run (run T.init π₁) σ) v = (run T.init π₁) v :=
    run_apply_of_no_write hσW
  have hbval : b.eff.val = (run T.init π₁) v := by
    have h1 : b.eff.val ≠ a.eff.val := by
      intro hh
      apply hnoopB
      rw [hU]
      show (run (step (run T.init π₁) a) σ) b.eff.var = b.eff.val
      rw [hbW, hva, hh]
    have h2 : (run T.init π₁) v ≠ a.eff.val := by
      intro hh
      apply hnoopA
      show (run T.init π₁) a.eff.var = a.eff.val
      rw [haW, hh]
    exact Bool.eq_of_ne_of_ne h1 h2
  -- the state after `b` equals the state without `a` and `b`
  have hstate : step (run (step (run T.init π₁) a) σ) b = run (run T.init π₁) σ := by
    funext w
    by_cases hw : w = v
    · have h1 : ((run (step (run T.init π₁) a) σ).set b.eff) w = b.eff.val := by
        rw [hw, ← hbW]
        exact State.set_same _ _
      have h2 : b.eff.val = (run (run T.init π₁) σ) w := by
        rw [hw, hvb]
        exact hbval
      show ((run (step (run T.init π₁) a) σ).set b.eff) w = (run (run T.init π₁) σ) w
      rw [h1, h2]
    · have hwv : w ≠ b.eff.var := by rw [hbW]; exact hw
      have h1 : ((run (step (run T.init π₁) a) σ).set b.eff) w
          = (run (step (run T.init π₁) a) σ) w := State.set_other _ _ hwv
      show ((run (step (run T.init π₁) a) σ).set b.eff) w = (run (run T.init π₁) σ) w
      rw [h1, hAgree w hw]
  -- the shortened plan is valid
  have hvalidσ' : T.Valid (run T.init π₁) σ :=
    (valid_congr (agreeOff_symm hA) hσR hσW).mpr hvalσ
  have hvalid5' : T.Valid (run (run T.init π₁) σ) π₂ := by
    rw [hU, hstate] at hval5
    exact hval5
  have hvalAll : T.Valid T.init ((π₁ ++ σ) ++ π₂) := by
    rw [valid_append]
    refine ⟨?_, ?_⟩
    · rw [valid_append]
      exact ⟨hval1a, hvalidσ'⟩
    · rw [run_append]
      exact hvalid5'
  -- it solves, when the original did
  have h2 : run T.init ((π₁ ++ a :: σ) ++ b :: π₂)
      = run (step (run (step (run T.init π₁) a) σ) b) π₂ := by
    rw [run_append]
    show run (run T.init (π₁ ++ a :: σ)) (b :: π₂) = _
    rw [hU]
    rfl
  have hfinal : run T.init ((π₁ ++ σ) ++ π₂) = run T.init ((π₁ ++ a :: σ) ++ b :: π₂) := by
    rw [run_append_assoc, h2, hstate]
  have hsol' : T.Solves ((π₁ ++ σ) ++ π₂) := by
    refine ⟨hvalAll, ?_⟩
    intro l hl
    rw [hfinal, ← hdec]
    exact hsol.2 l hl
  have hlen : ((π₁ ++ σ) ++ π₂).length < π.length := by
    rw [hdec]; simp
  have hR' : relocCount ((π₁ ++ σ) ++ π₂) ≤ R := by
    refine le_trans (relocCount_erase_two π₁ σ π₂ a b) ?_
    rw [← hdec]; exact hR
  have := hmin ((π₁ ++ σ) ++ π₂) hsol' hR'
  omega

/-! ### Counting writes against reading relocations -/

/-- Boolean test: the step writes the variable `v`. -/
def writesB (v : Fin n) (a : Action (Fin n)) : Bool := a.eff.var == v

/-- Boolean test: the step reads or writes the variable `v`. -/
def vRelB (v : Fin n) (a : Action (Fin n)) : Bool := writesB v a || (a.pre.var == v)

/-- Boolean test: the step reads `v` and writes another variable. -/
def relocReadB (v : Fin n) (a : Action (Fin n)) : Bool := (a.pre.var == v) && (a.eff.var != v)

theorem writesB_eq {v : Fin n} {a : Action (Fin n)} : (writesB v a = true) ↔ a.eff.var = v := by
  unfold writesB; exact beq_iff_eq

theorem vRelB_eq {v : Fin n} {a : Action (Fin n)} :
    (vRelB v a = true) ↔ (a.eff.var = v ∨ a.pre.var = v) := by
  unfold vRelB
  rw [Bool.or_eq_true, writesB_eq, beq_iff_eq]

theorem relocReadB_eq {v : Fin n} {a : Action (Fin n)} :
    (relocReadB v a = true) ↔ (a.pre.var = v ∧ a.eff.var ≠ v) := by
  unfold relocReadB
  rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

/-- Splitting a filtered list at an element splits the list there. -/
theorem filter_eq_append_cons {π : List (Action (Fin n))} {p : Action (Fin n) → Bool}
    {L₁ : List (Action (Fin n))} {b : Action (Fin n)} {L₂ : List (Action (Fin n))}
    (h : π.filter p = L₁ ++ b :: L₂) :
    ∃ π₁ π₂, π = π₁ ++ b :: π₂ ∧ π₁.filter p = L₁ ∧ π₂.filter p = L₂ := by
  induction π generalizing L₁ with
  | nil =>
    have h' : L₁ ++ b :: L₂ = [] := by rw [← h]; rfl
    cases L₁ with
    | nil => simp at h'
    | cons c L₁' => simp at h'
  | cons a t ih =>
    rw [List.filter_cons] at h
    by_cases hpa : p a = true
    · rw [if_pos hpa] at h
      cases L₁ with
      | nil =>
        rw [List.nil_append] at h
        injection h with hab ht
        subst hab
        exact ⟨[], t, rfl, rfl, ht⟩
      | cons c L₁' =>
        injection h with hab ht
        subst hab
        obtain ⟨π₁, π₂, ht', h1, h2⟩ := ih ht
        exact ⟨a :: π₁, π₂, by rw [ht']; rfl, by rw [List.filter_cons, if_pos hpa, h1], h2⟩
    · rw [if_neg hpa] at h
      obtain ⟨π₁, π₂, ht', h1, h2⟩ := ih h
      exact ⟨a :: π₁, π₂, by rw [ht']; rfl, by rw [List.filter_cons, if_neg hpa]; exact h1, h2⟩

/-- In a shortest plan, two consecutive steps of the `v`-relevant list cannot both write `v`. -/
theorem no_pair_of_filter {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π) {v : Fin n}
    {L₁ : List (Action (Fin n))} {a b : Action (Fin n)} {L₂ : List (Action (Fin n))}
    (hf : π.filter (vRelB v) = L₁ ++ a :: b :: L₂)
    (ha : writesB v a = true) (hb : writesB v b = true) : False := by
  obtain ⟨π₁, ρ, hπ, _h1f, h2f⟩ := filter_eq_append_cons hf
  obtain ⟨σ, π₂, hρ, h3f, _h4f⟩ := filter_eq_append_cons (L₁ := []) h2f
  have hσnil := List.filter_eq_nil_iff.mp h3f
  have hσW : ∀ c ∈ σ, c.eff.var ≠ v := by
    intro c hc hcv
    exact hσnil c hc (by rw [vRelB_eq]; exact Or.inl hcv)
  have hσR : ∀ c ∈ σ, c.pre.var ≠ v := by
    intro c hc hcv
    exact hσnil c hc (by rw [vRelB_eq]; exact Or.inr hcv)
  have hdec : π = (π₁ ++ a :: σ) ++ b :: π₂ := by
    rw [hπ, hρ]
    exact (List.append_assoc π₁ (a :: σ) (b :: π₂)).symm
  exact no_irrelevant_block hsol hR hmin hnoop hdec
    (writesB_eq.mp ha) (writesB_eq.mp hb) hσW hσR

/-- The writes of `v` inside the `v`-relevant list are the writes of `v` in the plan. -/
theorem filter_writes_vRelB {v : Fin n} (l : List (Action (Fin n))) :
    ((l.filter (vRelB v)).filter (writesB v)).length = (l.filter (writesB v)).length := by
  have hfun : (fun a => writesB v a && vRelB v a) = (writesB v) := by
    funext a
    cases h : writesB v a <;> simp [vRelB, h]
  rw [List.filter_filter, hfun]

/-- The non-writes inside the `v`-relevant list are the relocations reading `v`. -/
theorem filter_notWrites_vRelB {v : Fin n} (l : List (Action (Fin n))) :
    ((l.filter (vRelB v)).filter (fun a => !(writesB v a))).length
      = (l.filter (relocReadB v)).length := by
  have hfun : (fun a => !(writesB v a) && vRelB v a) = relocReadB v := by
    funext a
    unfold relocReadB vRelB writesB
    cases h1 : (a.eff.var == v) <;> cases h2 : (a.pre.var == v) <;> cases h3 : (a.eff.var != v) <;>
      simp_all [beq_iff_eq, bne_iff_ne]
  rw [List.filter_filter, hfun]

/-- **Adjacent-write counting.**  A list with no two adjacent elements writing the same variable
has at most one more write than non-writes. -/
theorem filter_writes_le {v : Fin n} : ∀ (V : List (Action (Fin n))),
    (∀ (L₁ : List (Action (Fin n))) (a b : Action (Fin n)) (L₂ : List (Action (Fin n))),
      V = L₁ ++ a :: b :: L₂ → ¬ (writesB v a = true ∧ writesB v b = true)) →
    (V.filter (writesB v)).length ≤ (V.filter (fun a => !(writesB v a))).length + 1
  | [], _ => by simp
  | [x], _ => by
      rw [List.filter_cons, List.filter_cons]
      cases hx : writesB v x <;> simp [hx]
  | x :: y :: ys, h => by
      have hsub : ∀ (L₁ : List (Action (Fin n))) (a b : Action (Fin n)) (L₂ : List (Action (Fin n))),
          (y :: ys) = L₁ ++ a :: b :: L₂ → ¬ (writesB v a = true ∧ writesB v b = true) := by
        intro L₁ a b L₂ hh
        exact h (x :: L₁) a b L₂ (by rw [hh]; rfl)
      have hsub2 : ∀ (L₁ : List (Action (Fin n))) (a b : Action (Fin n)) (L₂ : List (Action (Fin n))),
          ys = L₁ ++ a :: b :: L₂ → ¬ (writesB v a = true ∧ writesB v b = true) := by
        intro L₁ a b L₂ hh
        exact h (x :: y :: L₁) a b L₂ (by rw [hh]; rfl)
      cases hx : writesB v x
      · have e1 : (x :: y :: ys).filter (writesB v) = (y :: ys).filter (writesB v) := by
          rw [List.filter_cons, if_neg (by rw [hx]; exact Bool.false_ne_true)]
        have e2 : (x :: y :: ys).filter (fun a => !(writesB v a))
            = x :: (y :: ys).filter (fun a => !(writesB v a)) := by
          rw [List.filter_cons, if_pos (by rw [hx]; rfl)]
        have ih1 := filter_writes_le (v := v) (y :: ys) hsub
        rw [e1, e2, List.length_cons]
        omega
      · cases hy : writesB v y
        · have e1 : (x :: y :: ys).filter (writesB v) = x :: ys.filter (writesB v) := by
            rw [List.filter_cons, if_pos hx, List.filter_cons,
              if_neg (by rw [hy]; exact Bool.false_ne_true)]
          have e2 : (x :: y :: ys).filter (fun a => !(writesB v a))
              = y :: ys.filter (fun a => !(writesB v a)) := by
            rw [List.filter_cons, if_neg (by rw [hx]; exact Bool.false_ne_true),
              List.filter_cons, if_pos (by rw [hy]; rfl)]
          have ih2 := filter_writes_le (v := v) ys hsub2
          rw [e1, e2, List.length_cons, List.length_cons]
          omega
        · exact absurd ⟨hx, hy⟩ (h [] x y ys rfl)

/-- Per-variable write/relocation balance in a shortest plan. -/
theorem writes_le_reloc_read {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π) (v : Fin n) :
    (π.filter (writesB v)).length ≤ (π.filter (relocReadB v)).length + 1 := by
  have h := filter_writes_le (v := v) (π.filter (vRelB v)) (fun L₁ a b L₂ hh hw =>
    no_pair_of_filter hsol hR hmin hnoop hh hw.1 hw.2)
  rwa [filter_writes_vRelB, filter_notWrites_vRelB] at h

/-- **Between two consecutive writes of a variable some step is `v`-relevant.**
This is the structural content of block deletion, in the form used for counting. -/
theorem exists_vRel_between {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π)
    {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)} {v : Fin n}
    (hdec : π = π₁ ++ a :: σ ++ b :: π₂)
    (ha : a.eff.var = v) (hb : b.eff.var = v) :
    ∃ c ∈ σ, vRelB v c = true := by
  by_contra hcon
  push_neg at hcon
  have hvac : ∀ c ∈ σ, vRelB v c = false := by
    intro c hc
    rcases hb' : vRelB v c with _ | _
    · rfl
    · exact absurd hb' (hcon c hc)
  have hσW : ∀ c ∈ σ, c.eff.var ≠ v := by
    intro c hc hcv
    have : vRelB v c = true := by rw [vRelB_eq]; exact Or.inl hcv
    rw [hvac c hc] at this
    exact absurd this (by simp)
  have hσR : ∀ c ∈ σ, c.pre.var ≠ v := by
    intro c hc hcv
    have : vRelB v c = true := by rw [vRelB_eq]; exact Or.inr hcv
    rw [hvac c hc] at this
    exact absurd this (by simp)
  exact no_irrelevant_block hsol hR hmin hnoop hdec ha hb hσW hσR

end Strips11
