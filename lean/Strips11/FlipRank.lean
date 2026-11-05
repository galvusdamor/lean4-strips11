/-
A polynomial class strictly containing the ranked class (`Acyclic.lean`) and the self-flip class
(`minLen_le_card_of_selfFlip`): tasks whose literal digraph has **no cycle through a copy action**
- equivalently, tasks for which some rank `rk` satisfies

    every action `a` with `a.pre.var ≠ a.eff.var` has  rk a.eff < rk a.pre`

(flip actions, which read and write the same variable, are unrestricted).

The potential `pot` of `Acyclic.lean` decreases by at least 1 at every step except a flip, where it
can increase by at most `B`; a flip-free-of-charge count via `Reloc`/`RelocSum`
(`length_le_relocCount_add`: a shortest-relocation plan has at most `n` non-relocation steps, and
non-relocation steps are exactly the flips) supplies the missing bound.  Result:

    minLen T ≤ n * B + B * n      (≤ 4 n²  for B = 2n).
-/
import Strips11.Acyclic
import Strips11.Peel
import Strips11.RelocSum

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### Counting flips -/

/-- The action reads the variable it writes. -/
def isFlipB (a : Action (Fin n)) : Bool := a.pre.var == a.eff.var

theorem isFlipB_eq {a : Action (Fin n)} : isFlipB a = true ↔ a.pre.var = a.eff.var := by
  simp only [isFlipB]
  exact beq_iff_eq

theorem flip_reloc_compl {a : Action (Fin n)} :
    (isFlipB a = true ∧ isRelocB a = false) ∨ (isFlipB a = false ∧ isRelocB a = true) := by
  by_cases hp : a.pre.var = a.eff.var
  · refine Or.inl ⟨isFlipB_eq.2 hp, ?_⟩
    cases hr : isRelocB a
    · rfl
    · exact absurd hp (isRelocB_eq a |>.1 hr)
  · refine Or.inr ⟨?_, isRelocB_eq a |>.2 hp⟩
    cases hf : isFlipB a
    · rfl
    · exact absurd (isFlipB_eq.1 hf) hp

theorem countP_flip_add_reloc (π : List (Action (Fin n))) :
    π.countP isFlipB + π.countP isRelocB = π.length := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      rcases flip_reloc_compl (a := a) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        simp
        omega
      · rw [h1, h2]
        simp
        omega

theorem countP_add_countP_not {α : Type*} :
    ∀ (l : List α) (p : α → Bool), l.countP p + l.countP (fun a => !p a) = l.length
  | [], _ => rfl
  | a :: t, p => by
      have ih := countP_add_countP_not t p
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      cases hp : p a <;> simp <;> omega

/-- **A flip count from the relocation calculus.**  A plan that is shortest among those with at
most `R` relocations and free of no-ops reads-and-writes the same variable at most `n` times. -/
theorem flips_le_of_plan (T : Task (Fin n)) {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π) :
    π.countP isFlipB ≤ n := by
  have h1 : π.length ≤ relocCount π + n := length_le_relocCount_add T hsol hR hmin hnoop
  have h2 : π.countP isFlipB = π.length - relocCount π := by
    have h3 := countP_flip_add_reloc π
    unfold relocCount
    omega
  omega

/-- Regressing a configuration through a plan never creates flips: the flip actions of the
token-game run are among those of the plan. -/
theorem regressAll_countP_flip (Pg : Cfg (Fin n)) :
    ∀ (π : List (Action (Fin n))),
      (regressAll Pg π).2.countP isFlipB ≤ π.countP isFlipB
  | [] => by simp [regressAll]
  | a :: t => by
      have ih := regressAll_countP_flip Pg t
      by_cases h : (regressAll Pg t).1.holds a.eff
      · rw [regressAll_cons_of_holds h, List.countP_cons, List.countP_cons]
        by_cases hf : isFlipB a = true <;> simp [hf] <;> omega
      · rw [regressAll_cons_of_not_holds h, List.countP_cons]
        by_cases hf : isFlipB a = true <;> simp [hf] <;> omega

/-! ### The potential at a flip -/

/-- A flip increases the potential by at most `B - 1`. -/
theorem pot_move_same_le (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (p e : Lit (Fin n))
    (hp : P p.var = some p.val) (hsame : p.var = e.var) (hB : rk e < B) :
    pot rk B ((P.clear p.var).set e) + 1 ≤ pot rk B P + B := by
  have hfun : (P.clear p.var).set e = P.set e := by
    funext w
    by_cases hw : w = e.var
    · rw [hw, Cfg.set_apply_same, Cfg.set_apply_same]
    · have hw' : w ≠ p.var := by rw [hsame]; exact hw
      rw [Cfg.set_apply_of_ne _ _ hw, Cfg.set_apply_of_ne _ _ hw, Cfg.clear_apply_of_ne _ hw']
  rw [hfun]
  change pot rk B (fun v : Fin n => if v = e.var then some e.val else P v) + 1 ≤ pot rk B P + B
  have hu := pot_update rk B P e.var (some e.val)
  have hsome : P e.var = some p.val := by rw [← hsame]; exact hp
  have hv : (⟨e.var, p.val⟩ : Lit (Fin n)) = p := by rw [← hsame]
  have hval : (⟨e.var, e.val⟩ : Lit (Fin n)) = e := by cases e with | mk v b => rfl
  simp only [hsome, hv, hval] at hu
  omega

/-! ### The run bound -/

/-- Every token-game step either decreases the potential by at least one, or is a flip, and then
it increases it by at most `B`. -/
theorem pot_tgStep_flip (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) :
    ∀ {P P' : Cfg (Fin n)} {a : Action (Fin n)}, TGStep T P a P' →
      pot rk B P' + 1 ≤ pot rk B P + (if a.pre.var = a.eff.var then B else 0) := by
  intro P P' a hstep
  cases hstep with
  | move ha hp hfree hP' =>
      rw [hP']
      rcases hfree with hsame | hfree
      · rw [if_pos hsame]
        exact pot_move_same_le rk B P a.pre a.eff hp hsame (hB a.eff)
      · have hne : a.pre.var ≠ a.eff.var := by
          intro h
          have h1 : P a.eff.var = some a.pre.val := by rw [← h]; exact hp
          rw [hfree] at h1
          exact absurd h1 (by simp)
        rw [if_neg hne]
        exact pot_move_free rk B P a.pre a.eff hp hne hfree (hrank a ha hne)
  | split ha hp hfree hP' =>
      rw [hP']
      have hne : a.pre.var ≠ a.eff.var := by
        intro h
        have h1 : P a.eff.var = some a.pre.val := by rw [← h]; exact hp
        rw [hfree] at h1
        exact absurd h1 (by simp)
      rw [if_neg hne, Nat.add_zero]
      exact pot_set_le rk B P a.eff hfree (hB a.eff)

/-- **A run costs at most its start potential plus `B` per flip.** -/
theorem tgRun_length_le_pot_flip (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) :
    ∀ {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))}, TGRun T P π Pf →
      π.length + pot rk B Pf ≤ pot rk B P + B * π.countP isFlipB := by
  intro P Pf π hrun
  induction hrun with
  | nil P => simp
  | @cons P P' Pf a π hstep hrest ih =>
      have hstep' := pot_tgStep_flip T rk B hrank hB hstep
      have hif : (if a.pre.var = a.eff.var then B else 0)
          = B * (if isFlipB a then 1 else 0) := by
        by_cases hh : a.pre.var = a.eff.var
        · rw [if_pos hh, if_pos (isFlipB_eq.2 hh), Nat.mul_one]
        · rw [if_neg hh, if_neg (fun h => hh (isFlipB_eq.1 h)), Nat.mul_zero]
      have hcnt : (a :: π).countP isFlipB = π.countP isFlipB + (if isFlipB a then 1 else 0) := by
        rw [List.countP_cons]
      rw [hif] at hstep'
      rw [List.length_cons, hcnt]
      have hdist : B * (π.countP isFlipB + (if isFlipB a then 1 else 0))
          = B * π.countP isFlipB + B * (if isFlipB a then 1 else 0) := by ring
      rw [hdist]
      omega

/-- **The class theorem.**  If no cycle of the literal digraph passes through a copy action, and
`s B` bounds the rank, plans are at most `n * B + B * n`. -/
theorem exists_plan_length_le_of_copyRank (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ n * B + B * n := by
  obtain ⟨π₀, hπ₀, -⟩ := minLen_spec hT
  obtain ⟨π, hπ, hR, hmin, hnoop⟩ :=
    exists_min_noOpFree T (relocCount π₀) ⟨π₀, hπ₀, le_rfl⟩
  have hflipπ : π.countP isFlipB ≤ n := flips_le_of_plan T hπ hR hmin hnoop
  have hPg : (goalCfg T).agrees (run T.init π) := goalCfg_agrees hπ.2
  obtain ⟨hrun, hagree⟩ := tgRun_regressAll T π T.init (goalCfg T) hπ.1 hPg
  have hflipπ' : (regressAll (goalCfg T) π).2.countP isFlipB ≤ π.countP isFlipB :=
    regressAll_countP_flip (goalCfg T) π
  have hpot := tgRun_length_le_pot_flip T rk B hrank hB hrun
  have hstart : pot rk B (regressAll (goalCfg T) π).1 ≤ n * B :=
    pot_le rk B (fun l => le_of_lt (hB l)) _
  have hflipB : B * (regressAll (goalCfg T) π).2.countP isFlipB ≤ B * n :=
    Nat.mul_le_mul_left B (le_trans hflipπ' hflipπ)
  refine ⟨(regressAll (goalCfg T) π).2,
    solves_of_tgRun hagree hrun (isGoal_goalCfg T (Task.goal_consistent hπ.2)), ?_⟩
  omega

/-- **Corollary with the canonical bound `B = 2n`.** -/
theorem exists_plan_length_le_four_n_sq (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ)
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < 2 * n) (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 4 * n ^ 2 := by
  obtain ⟨π, hπ, hlen⟩ := exists_plan_length_le_of_copyRank T rk (2 * n) hrank hB hT
  exact ⟨π, hπ, by nlinarith [hlen]⟩

/-! ### The class contains the ranked and the self-flip classes -/

/-- The ranked class of `Acyclic.lean` satisfies the weaker copy condition. -/
theorem copyRank_of_isRank {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : IsRank T rk) :
    ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre :=
  fun a ha _ => h a ha

/-- A task all of whose actions are flips satisfies the copy condition vacuously. -/
theorem copyRank_of_selfFlip {T : Task (Fin n)} (h : ∀ a ∈ T.acts, a.pre.var = a.eff.var)
    (rk : Lit (Fin n) → ℕ) :
    ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre := by
  intro a ha hne
  exact absurd (h a ha) hne

/-- A task with a flip in both directions at its only variable. -/
def flipPairTask : Task (Fin 1) :=
  { init := fun _ => false
    goal := {(⟨0, true⟩ : Lit (Fin 1))}
    acts := [(⟨⟨0, true⟩, ⟨0, false⟩⟩ : Action (Fin 1)),
             ⟨⟨0, false⟩, ⟨0, true⟩⟩].toFinset }

theorem flipPairTask_not_rankable (rk : Lit (Fin 1) → ℕ) : ¬ IsRank flipPairTask rk := by
  intro h
  have h1 : rk (⟨0, false⟩ : Lit (Fin 1)) < rk ⟨0, true⟩ :=
    h ⟨⟨0, true⟩, ⟨0, false⟩⟩ (by simp [flipPairTask])
  have h2 : rk (⟨0, true⟩ : Lit (Fin 1)) < rk ⟨0, false⟩ :=
    h ⟨⟨0, false⟩, ⟨0, true⟩⟩ (by simp [flipPairTask])
  omega

theorem flipPairTask_solves : flipPairTask.Solves [⟨⟨0, false⟩, ⟨0, true⟩⟩] := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · simp [flipPairTask]
    · simp [flipPairTask, State.Sat]
  · intro l hl
    simp only [flipPairTask, Finset.mem_singleton] at hl
    rw [hl]
    simp [run, step, State.set, State.Sat]

/-- **Strictly larger than the ranked class**: a task with a flip in both directions at its only
variable is in the copy-ranked class but admits no rank. -/
theorem flipPairTask_copyRank (rk : Lit (Fin 1) → ℕ) (B : ℕ) (hB : ∀ l, rk l < B) :
    ∃ π : List (Action (Fin 1)), flipPairTask.Solves π ∧ π.length ≤ 1 * B + B * 1 := by
  have hcop : ∀ a ∈ flipPairTask.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre := by
    intro a ha hne
    simp [flipPairTask] at ha
    rcases ha with rfl | rfl <;> simp at hne
  exact exists_plan_length_le_of_copyRank flipPairTask rk B hcop hB ⟨_, flipPairTask_solves⟩

end Witness

end Strips11
