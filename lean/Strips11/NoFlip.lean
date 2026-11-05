/-
Normal form: self-reading actions can be eliminated at the price of one extra variable.

An action is *self-reading* (a "flip") when `a.pre.var = a.eff.var`.  Every task `T` on `n`
variables is transported to a task `extTask T` on `n + 1` variables in which

* one extra variable `extVar n` carries permanent permission (`false`),
* a self-reading action `(v,b') → (v,b)` (with `b' ≠ b`) becomes the copy action
  `(extVar n, false) → (v,b)`,
* a trivial action `(v,b) → (v,b)` becomes the copy action `(v,b) → (extVar n, false)`, which is
  applicable exactly when the trivial action is and changes nothing,
* every other action is transported verbatim;

and `minLen (extTask T) = minLen T`, `T.Solvable ↔ (extTask T).Solvable`.  Consequently a
polynomial plan-length bound for **self-reading-free** tasks implies `PolyPlans`.

For the open question this pins the extremal regime: there every action reads a variable
different from the one it writes, so every step is a relocation, and the surviving conjecture
`relocCount π ≤ n |G|` is exactly a length bound.
-/
import Strips11.Reloc

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### The one-variable extension -/

/-- The extra variable of `Fin (n+1)`. -/
abbrev extVar (n : ℕ) : Fin (n + 1) := Fin.last n

/-- The original variables inside `Fin (n+1)`. -/
abbrev origVar {n : ℕ} (v : Fin n) : Fin (n + 1) := Fin.castSucc v

/-- The transport of a literal to the original variables. -/
def extLit (l : Lit (Fin n)) : Lit (Fin (n + 1)) := ⟨origVar l.var, l.val⟩

@[simp] theorem extLit_var (l : Lit (Fin n)) : (extLit l).var = origVar l.var := rfl

@[simp] theorem extLit_val (l : Lit (Fin n)) : (extLit l).val = l.val := rfl

theorem extLit_inj {l l' : Lit (Fin n)} (h : extLit l = extLit l') : l = l' := by
  have h1 : l.var = l'.var := by
    have := congrArg Lit.var h
    simpa [extLit] using this
  have h2 : l.val = l'.val := by
    have := congrArg Lit.val h
    simpa [extLit] using this
  obtain ⟨v, b⟩ := l
  obtain ⟨v', b'⟩ := l'
  simp only at h1 h2
  subst h1; subst h2; rfl

/-- A state extended by `false` at the extra variable. -/
def extState (s : State (Fin n)) : State (Fin (n + 1)) := Fin.lastCases false s

@[simp] theorem extState_orig (s : State (Fin n)) (v : Fin n) :
    extState s (origVar v) = s v := by
  simp [extState, origVar]

@[simp] theorem extState_ext (s : State (Fin n)) : extState s (extVar n) = false := by
  simp [extState, extVar]

/-- The transported action. -/
def extAction (a : Action (Fin n)) : Action (Fin (n + 1)) :=
  if a.pre = a.eff then
    ⟨extLit a.pre, ⟨extVar n, false⟩⟩
  else if a.pre.var = a.eff.var then
    ⟨⟨extVar n, false⟩, extLit a.eff⟩
  else
    ⟨extLit a.pre, extLit a.eff⟩

/-! ### The three cases of the transport -/

theorem extAction_pre_triv {a : Action (Fin n)} (h : a.pre = a.eff) :
    (extAction a).pre = extLit a.pre := by
  simp [extAction, h]

theorem extAction_eff_triv {a : Action (Fin n)} (h : a.pre = a.eff) :
    (extAction a).eff = (⟨extVar n, false⟩ : Lit (Fin (n + 1))) := by
  simp [extAction, h]

theorem extAction_pre_flip {a : Action (Fin n)} (h1 : a.pre ≠ a.eff)
    (h2 : a.pre.var = a.eff.var) :
    (extAction a).pre = (⟨extVar n, false⟩ : Lit (Fin (n + 1))) := by
  simp [extAction, h1, h2]

theorem extAction_eff_flip {a : Action (Fin n)} (h1 : a.pre ≠ a.eff)
    (h2 : a.pre.var = a.eff.var) :
    (extAction a).eff = extLit a.eff := by
  simp [extAction, h1, h2]

theorem extAction_pre_copy {a : Action (Fin n)} (h : a.pre.var ≠ a.eff.var) :
    (extAction a).pre = extLit a.pre := by
  have h1 : a.pre ≠ a.eff := fun hh => h (by rw [hh])
  simp [extAction, h1, h]

theorem extAction_eff_copy {a : Action (Fin n)} (h : a.pre.var ≠ a.eff.var) :
    (extAction a).eff = extLit a.eff := by
  have h1 : a.pre ≠ a.eff := fun hh => h (by rw [hh])
  simp [extAction, h1, h]

/-- **The transported action never reads the variable it writes.** -/
theorem extAction_not_self (a : Action (Fin n)) :
    (extAction a).pre.var ≠ (extAction a).eff.var := by
  rcases eq_or_ne a.pre a.eff with h | h
  · rw [extAction_pre_triv h, extAction_eff_triv h]
    exact fun hh => Fin.castSucc_ne_last a.pre.var hh
  · rcases eq_or_ne a.pre.var a.eff.var with h2 | h2
    · rw [extAction_pre_flip h h2, extAction_eff_flip h h2]
      exact fun hh => Fin.castSucc_ne_last a.eff.var hh.symm
    · rw [extAction_pre_copy h2, extAction_eff_copy h2]
      exact fun hh => h2 (Fin.castSucc_inj.mp hh)

/-! ### Setting a coordinate commutes with the state transport -/

theorem extState_set (s : State (Fin n)) (l : Lit (Fin n)) :
    (extState s).set (extLit l) = extState (s.set l) := by
  funext w
  rcases Fin.eq_castSucc_or_eq_last w with ⟨u, rfl⟩ | rfl
  · simp only [State.set, extState_orig, extLit_var, extLit_val]
    by_cases hu : u = l.var
    · simp [hu]
    · have h2 : (Fin.castSucc u : Fin (n + 1)) ≠ Fin.castSucc l.var :=
        fun hh => hu (Fin.castSucc_inj.mp hh)
      simp [hu, h2]
  · simp only [State.set, extState_ext, extLit_var, extLit_val]
    have h2 : (Fin.last n : Fin (n + 1)) ≠ Fin.castSucc l.var :=
      fun hh => Fin.castSucc_ne_last l.var hh.symm
    simp [h2]

/-- **One transported step is one step of the original task.** -/
theorem step_ext_of_sat (s : State (Fin n)) (a : Action (Fin n)) (hs : s.Sat a.pre) :
    step (extState s) (extAction a) = extState (step s a) := by
  rcases eq_or_ne a.pre a.eff with h | h
  · have hs' : s.Sat a.eff := by rw [← h]; exact hs
    have hset : step s a = s := State.set_eq_self hs'
    rw [hset]
    show (extState s).set (extAction a).eff = extState s
    rw [extAction_eff_triv h]
    exact State.set_eq_self (extState_ext s)
  · rcases eq_or_ne a.pre.var a.eff.var with h2 | h2
    · show (extState s).set (extAction a).eff = extState (step s a)
      rw [extAction_eff_flip h h2]
      show (extState s).set (extLit a.eff) = extState (s.set a.eff)
      rw [extState_set]
    · show (extState s).set (extAction a).eff = extState (step s a)
      rw [extAction_eff_copy h2]
      show (extState s).set (extLit a.eff) = extState (s.set a.eff)
      rw [extState_set]

/-- **A transported flip applied where its precondition fails is a no-op.** -/
theorem step_ext_noop (s : State (Fin n)) (a : Action (Fin n))
    (h1 : a.pre ≠ a.eff) (h2 : a.pre.var = a.eff.var) (hs : ¬ s.Sat a.pre) :
    step (extState s) (extAction a) = extState s := by
  rcases a with ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩
  simp only at h1 h2 hs
  have hpe : pb ≠ eb := fun h => h1 (by rw [h2, h])
  have hval : pb = !eb := by
    cases hb : eb
    · cases hp : pb
      · exact absurd (hp.trans hb.symm) hpe
      · simp [hb]
    · cases hp : pb
      · simp [hb]
      · exact absurd (hp.trans hb.symm) hpe
  have heff : s ev = eb := by
    have hs1 : ¬ (s ev = pb) := by rwa [h2] at hs
    rw [hval] at hs1
    revert hs1
    cases hx : s ev <;> cases hb : eb <;> simp
  rw [show extAction ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩
        = ⟨(⟨extVar n, false⟩ : Lit (Fin (n + 1))), extLit ⟨ev, eb⟩⟩ from by
    simp only [extAction]
    rw [if_neg h1, if_pos h2]]
  exact State.set_eq_self (by
    show extState s (origVar ev) = eb
    rw [extState_orig]
    exact heff)

/-! ### Satisfying the transported precondition -/

theorem ext_sat_pre_triv {a : Action (Fin n)} (h : a.pre = a.eff) (s : State (Fin n)) :
    (extState s).Sat (extAction a).pre ↔ s.Sat a.pre := by
  rw [extAction_pre_triv h]
  show extState s (origVar a.pre.var) = a.pre.val ↔ s a.pre.var = a.pre.val
  rw [extState_orig]

theorem ext_sat_pre_copy {a : Action (Fin n)} (h : a.pre.var ≠ a.eff.var) (s : State (Fin n)) :
    (extState s).Sat (extAction a).pre ↔ s.Sat a.pre := by
  rw [extAction_pre_copy h]
  show extState s (origVar a.pre.var) = a.pre.val ↔ s a.pre.var = a.pre.val
  rw [extState_orig]

theorem ext_sat_pre_of_sat {a : Action (Fin n)} {s : State (Fin n)} (hs : s.Sat a.pre) :
    (extState s).Sat (extAction a).pre := by
  rcases eq_or_ne a.pre a.eff with h | h
  · exact (ext_sat_pre_triv h s).mpr hs
  · rcases eq_or_ne a.pre.var a.eff.var with h2 | h2
    · rw [extAction_pre_flip h h2]
      exact extState_ext s
    · exact (ext_sat_pre_copy h2 s).mpr hs

/-! ### The transported task -/

/-- The transported task. -/
def extTask (T : Task (Fin n)) : Task (Fin (n + 1)) :=
  { init := extState T.init
    goal := T.goal.image extLit
    acts := T.acts.image extAction }

theorem extTask_noFlip (T : Task (Fin n)) :
    ∀ a ∈ (extTask T).acts, a.pre.var ≠ a.eff.var := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
  exact extAction_not_self b

/-! ### Forward transfer -/

theorem valid_ext (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      (extTask T).Valid (extState s) (π.map extAction) := by
  intro s π
  induction π generalizing s with
  | nil => intro _; exact trivial
  | cons a t ih =>
      intro h
      obtain ⟨ha, hs, hrest⟩ := h
      refine ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ext_sat_pre_of_sat hs, ?_⟩
      rw [step_ext_of_sat s a hs]
      exact ih (step s a) hrest

theorem run_ext (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      run (extState s) (π.map extAction) = extState (run s π) := by
  intro s π
  induction π generalizing s with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      obtain ⟨ha, hs, hrest⟩ := h
      show run (step (extState s) (extAction a)) (t.map extAction) = extState (run (step s a) t)
      rw [step_ext_of_sat s a hs]
      exact ih (step s a) hrest

theorem valid_mem_acts (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π → ∀ a ∈ π, a ∈ T.acts := by
  intro s π
  induction π generalizing s with
  | nil => intro _ a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro h a ha
      obtain ⟨hb, _, hrest⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hb
      · exact ih (step s b) hrest a ha'

theorem solves_ext {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) :
    (extTask T).Solves (π.map extAction) := by
  obtain ⟨hv, hg⟩ := h
  refine ⟨valid_ext T T.init π hv, ?_⟩
  intro l' hl'
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
  show run (extState T.init) (π.map extAction) (extLit l).var = (extLit l).val
  rw [run_ext T T.init π hv]
  rw [extLit_var, extLit_val, extState_orig]
  exact hg l hl

/-! ### Backward transfer -/

/-- Any valid plan of the transported task is read back as a plan of `T`, no longer. -/
theorem exists_plan_of_ext_valid (T : Task (Fin n)) :
    ∀ (σ : List (Action (Fin (n + 1)))) (s : State (Fin n)),
      (∀ a ∈ σ, a ∈ (extTask T).acts) → (extTask T).Valid (extState s) σ →
      ∃ π' : List (Action (Fin n)), T.Valid s π' ∧ π'.length ≤ σ.length ∧
        run (extState s) σ = extState (run s π') := by
  intro σ
  induction σ with
  | nil => intro s _ _; exact ⟨[], trivial, le_rfl, rfl⟩
  | cons a' t ih =>
      intro s hmem hval
      obtain ⟨ha', hs', hrest⟩ := hval
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hmem a' (by simp))
      have hmem' : ∀ b ∈ t, b ∈ (extTask T).acts := fun b hb => hmem b (by simp [hb])
      rcases eq_or_ne a.pre a.eff with h1 | h1
      · have hs : s.Sat a.pre := (ext_sat_pre_triv h1 s).mp hs'
        obtain ⟨π', hπ', hlen, hrun⟩ :=
          ih (step s a) hmem' (by rwa [step_ext_of_sat s a hs] at hrest)
        refine ⟨a :: π', ⟨ha, hs, hπ'⟩, by simp only [List.length_cons]; omega, ?_⟩
        show run (step (extState s) (extAction a)) t = extState (run (step s a) π')
        rw [step_ext_of_sat s a hs]
        exact hrun
      · rcases eq_or_ne a.pre.var a.eff.var with h2 | h2
        · by_cases hs : s.Sat a.pre
          · obtain ⟨π', hπ', hlen, hrun⟩ :=
              ih (step s a) hmem' (by rwa [step_ext_of_sat s a hs] at hrest)
            refine ⟨a :: π', ⟨ha, hs, hπ'⟩, by simp only [List.length_cons]; omega, ?_⟩
            show run (step (extState s) (extAction a)) t = extState (run (step s a) π')
            rw [step_ext_of_sat s a hs]
            exact hrun
          · have hnoop := step_ext_noop s a h1 h2 hs
            obtain ⟨π', hπ', hlen, hrun⟩ :=
              ih s hmem' (by rwa [hnoop] at hrest)
            refine ⟨π', hπ', by simp only [List.length_cons]; omega, ?_⟩
            show run (step (extState s) (extAction a)) t = extState (run s π')
            rw [hnoop]
            exact hrun
        · have hs : s.Sat a.pre := (ext_sat_pre_copy h2 s).mp hs'
          obtain ⟨π', hπ', hlen, hrun⟩ :=
            ih (step s a) hmem' (by rwa [step_ext_of_sat s a hs] at hrest)
          refine ⟨a :: π', ⟨ha, hs, hπ'⟩, by simp only [List.length_cons]; omega, ?_⟩
          show run (step (extState s) (extAction a)) t = extState (run (step s a) π')
          rw [step_ext_of_sat s a hs]
          exact hrun

theorem solvable_iff_ext (T : Task (Fin n)) : T.Solvable ↔ (extTask T).Solvable := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π.map extAction, solves_ext hπ⟩
  · rintro ⟨σ, hv, hg⟩
    obtain ⟨π', hπ'v, -, hrun⟩ :=
      exists_plan_of_ext_valid T σ T.init (valid_mem_acts _ _ σ hv) hv
    refine ⟨π', hπ'v, fun l hl => ?_⟩
    have hgl : (extState (run T.init π')).Sat (extLit l) := by
      rw [← hrun]
      exact hg (extLit l) (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
    simp only [State.Sat, extLit, extState_orig] at hgl
    exact hgl

/-- **The shortest plan length is preserved by the transport.** -/
theorem minLen_ext (T : Task (Fin n)) : minLen (extTask T) = minLen T := by
  by_cases hT : T.Solvable
  · refine le_antisymm ?_ ?_
    · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
      have h := minLen_le (T := extTask T) (solves_ext hπ)
      rw [List.length_map, hlen] at h
      exact h
    · obtain ⟨σ, hσ⟩ := ((solvable_iff_ext T).mp hT)
      obtain ⟨ρ, hρ, hρlen⟩ := minLen_spec (T := extTask T) ⟨σ, hσ⟩
      obtain ⟨π', hπ'v, hlen, hrun⟩ :=
        exists_plan_of_ext_valid T ρ T.init (valid_mem_acts _ _ ρ hρ.1) hρ.1
      have h1 : minLen T ≤ π'.length :=
        minLen_le ⟨hπ'v, fun l hl => by
          have hgl : (extState (run T.init π')).Sat (extLit l) := by
            rw [← hrun]
            exact hρ.2 (extLit l) (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
          simp only [State.Sat, extLit, extState_orig] at hgl
          exact hgl⟩
      omega
  · have h2 : ¬ (extTask T).Solvable := fun hh => hT ((solvable_iff_ext T).mpr hh)
    rw [minLen_eq_zero_of_not_solvable hT, minLen_eq_zero_of_not_solvable h2]

/-! ### The normal form -/

/-- **In a self-reading-free task every step is a relocation.** -/
theorem relocCount_eq_length_of_noFlip (π : List (Action (Fin n)))
    (h : ∀ a ∈ π, a.pre.var ≠ a.eff.var) : relocCount π = π.length := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      have ha : a.pre.var ≠ a.eff.var := h a (by simp)
      have ht : ∀ b ∈ t, b.pre.var ≠ b.eff.var := fun b hb => h b (by simp [hb])
      have hb : isRelocB a = true := (isRelocB_eq a).2 ha
      have hmap : t.countP isRelocB = t.length := ih ht
      show (a :: t).countP isRelocB = (a :: t).length
      rw [List.countP_cons, hb, hmap]
      simp

/-- **The relocation conjecture lives in the self-reading-free regime.**  A bound on the number
of relocations of a solving plan, for self-reading-free tasks, bounds every plan length. -/
theorem minLen_le_of_noFlipReloc {q : ℕ → ℕ}
    (hq : ∀ (m : ℕ) (T : Task (Fin m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.Solvable →
      ∃ π : List (Action (Fin m)), T.Solves π ∧ relocCount π ≤ q m)
    (T : Task (Fin n)) (hT : T.Solvable) : minLen T ≤ q (n + 1) := by
  have hsol : (extTask T).Solvable := (solvable_iff_ext T).mp hT
  obtain ⟨π, hπ, hrel⟩ := hq (n + 1) (extTask T) (extTask_noFlip T) hsol
  have hlen : π.length = relocCount π := by
    rw [relocCount_eq_length_of_noFlip π (fun a ha => extTask_noFlip T a (valid_mem_acts _ _ π hπ.1 a ha))]
  have h1 : minLen (extTask T) ≤ π.length := minLen_le hπ
  have h2 : minLen T = minLen (extTask T) := (minLen_ext T).symm
  omega

/-- A bound on self-reading-free tasks bounds every task, at the price of one variable. -/
theorem minLen_le_of_noFlip {p : ℕ → ℕ}
    (hp : ∀ (m : ℕ) (T : Task (Fin m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.Solvable →
      minLen T ≤ p m)
    (T : Task (Fin n)) (hT : T.Solvable) : minLen T ≤ p (n + 1) := by
  rw [← minLen_ext T]
  exact hp (n + 1) (extTask T) (extTask_noFlip T) ((solvable_iff_ext T).mp hT)

/-- **`PolyPlans` follows from its self-reading-free case.** -/
theorem polyPlans_of_noFlip (p : ℕ → ℕ) (hpoly : IsPoly p)
    (hp : ∀ (m : ℕ) (T : Task (Fin m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.Solvable →
      minLen T ≤ p m) : PolyPlans := by
  obtain ⟨C, k, hC⟩ := hpoly
  refine ⟨fun m => p (m + 1), ⟨C * 2 ^ k, k, fun m => ?_⟩, ?_⟩
  · have h1 : p (m + 1) ≤ C * (m + 1 + 1) ^ k := hC (m + 1)
    have h2 : (m + 1 + 1) ^ k ≤ (2 * (m + 1)) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    have h3 : (2 * (m + 1)) ^ k = 2 ^ k * (m + 1) ^ k := Nat.mul_pow 2 (m + 1) k
    have h4 : C * (m + 1 + 1) ^ k ≤ C * (2 * (m + 1)) ^ k := Nat.mul_le_mul_left C h2
    rw [h3] at h4
    calc p (m + 1) ≤ C * (m + 1 + 1) ^ k := h1
      _ ≤ C * (2 ^ k * (m + 1) ^ k) := h4
      _ = C * 2 ^ k * (m + 1) ^ k := by ring
  · intro m T hT
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    exact ⟨π, hπ, le_trans (le_of_eq hlen) (minLen_le_of_noFlip hp T hT)⟩

end Witness

end Strips11
