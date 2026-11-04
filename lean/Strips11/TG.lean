/-
The token game (TG) and its equivalence with STRIPS-1-1 (Theorem A of the notes).

A token-game configuration is a *partial* assignment: one token on a literal for every
assigned variable.  A step uses an action `(p, e)` whose precondition is on the board and
either

* **moves** the token from `p` to `e` (the variable of `e` must be unassigned afterwards),
  or
* **splits**: a new token appears on `e` (the variable of `e` must be unassigned).

Reading a plan backwards (regression) produces such a run, and every such run is a plan
with the same action list; both directions are proved below, together with the fact that
the *shortest* lengths coincide.  This is the reduction on which the witness question for
STRIPS-1-1 rests: plan length = shortest token-game run length.
-/
import Strips11.Basic

namespace Strips11

universe u

/-- A token-game configuration: a partial assignment, i.e. one token per assigned variable. -/
abbrev Cfg (V : Type u) := V → Option Bool

namespace Cfg

variable {V : Type u} [DecidableEq V]

/-- The configuration has a token on the literal `l`. -/
abbrev holds (P : Cfg V) (l : Lit V) : Prop := P l.var = some l.val

/-- The variable carries no token. -/
abbrev free (P : Cfg V) (v : V) : Prop := P v = none

/-- Put a token on `l` (replacing whatever the variable carried). -/
def set (P : Cfg V) (l : Lit V) : Cfg V := fun v => if v = l.var then some l.val else P v

/-- Remove the token of the variable `v`. -/
def clear (P : Cfg V) (v : V) : Cfg V := fun w => if w = v then none else P w

/-- Every literal of `P` is true in the state `s`. -/
def agrees (P : Cfg V) (s : State V) : Prop := ∀ v b, P v = some b → s v = b

@[simp] theorem set_apply_same (P : Cfg V) (l : Lit V) : P.set l l.var = some l.val := by
  simp [set]

theorem set_apply_of_ne (P : Cfg V) (l : Lit V) {v : V} (h : v ≠ l.var) : P.set l v = P v := by
  simp [set, h]

@[simp] theorem clear_apply_same (P : Cfg V) (v : V) : P.clear v v = none := by
  simp [clear]

theorem clear_apply_of_ne (P : Cfg V) {v w : V} (h : w ≠ v) : P.clear v w = P w := by
  simp [clear, h]

theorem holds_set (P : Cfg V) (l : Lit V) : (P.set l).holds l := by
  exact set_apply_same P l

theorem not_holds_twin {P : Cfg V} {l : Lit V} (h : P.holds l) : ¬ P.holds (Lit.twin l) := by
  intro h2
  simp only [holds, Lit.twin] at h h2
  rw [h] at h2
  simp at h2

theorem agrees_set (P : Cfg V) (s : State V) (l : Lit V) (h : P.agrees s) :
    (P.set l).agrees (s.set l) := by
  intro v b hv
  by_cases hvl : v = l.var
  · have hv' := hv
    rw [hvl, set_apply_same] at hv'
    have hb : l.val = b := Option.some.inj hv'
    rw [hvl, State.set_same, hb]
  · rw [set_apply_of_ne _ _ hvl] at hv
    have h2 := h v b hv
    rw [State.set_other s l hvl]
    exact h2

theorem agrees_clear_set (P : Cfg V) (s : State V) (a : Action V) (h : P.agrees s) :
    ((P.clear a.pre.var).set a.eff).agrees (s.set a.eff) := by
  intro v b hv
  by_cases hve : v = a.eff.var
  · have hv' := hv
    rw [hve, set_apply_same] at hv'
    have hb : a.eff.val = b := Option.some.inj hv'
    rw [hve, ← hb]
    exact State.set_same s a.eff
  · rw [set_apply_of_ne _ _ hve] at hv
    by_cases hvp : v = a.pre.var
    · rw [hvp, clear_apply_same] at hv
      exact absurd hv (by simp)
    · rw [clear_apply_of_ne _ hvp] at hv
      have h2 := h v b hv
      rw [State.set_other s a.eff hve]
      exact h2

/-- Agreement is preserved when stepping backwards over an action whose effect is not in
the configuration. -/
theorem agrees_of_agrees_step {R : Cfg V} {s : State V} {a : Action V}
    (h : R.agrees (step s a)) (he : ¬ R.holds a.eff) : R.agrees s := by
  intro v b hv
  by_cases hv' : v = a.eff.var
  · have h2 := h v b hv
    rw [step, hv', State.set_same] at h2
    rw [hv', ← h2] at hv
    exact absurd hv he
  · have h2 := h v b hv
    rw [step, State.set_other s a.eff hv'] at h2
    exact h2

end Cfg

open Cfg

variable {V : Type u} [DecidableEq V]

/-! ### The regression of a configuration through an action -/

/-- The regression of `P` through `a`: if `P` holds the effect, drop it and require the
precondition instead; otherwise `P` is unchanged (the action is irrelevant for `P`). -/
def regress (P : Cfg V) (a : Action V) : Cfg V :=
  if P a.eff.var = some a.eff.val then (P.clear a.eff.var).set a.pre else P

theorem regress_of_holds {P : Cfg V} {a : Action V} (h : P.holds a.eff) :
    regress P a = (P.clear a.eff.var).set a.pre := by
  simp [regress, h]

theorem regress_of_not_holds {P : Cfg V} {a : Action V} (h : ¬ P.holds a.eff) :
    regress P a = P := by
  simp [regress, h]

theorem regress_holds_pre {P : Cfg V} {a : Action V} (h : P.holds a.eff) :
    (regress P a).holds a.pre := by
  show (regress P a) a.pre.var = some a.pre.val
  rw [regress_of_holds h]
  exact Cfg.set_apply_same _ _

theorem regress_eff_free {P : Cfg V} {a : Action V} (h : P.holds a.eff)
    (hne : a.pre.var ≠ a.eff.var) : (regress P a) a.eff.var = none := by
  rw [regress_of_holds h, Cfg.set_apply_of_ne _ _ hne.symm, Cfg.clear_apply_same]

/-- Regression is inverse to a move when the precondition is on the same variable. -/
theorem move_back_same (P : Cfg V) (a : Action V) (he : P.holds a.eff)
    (hsame : a.pre.var = a.eff.var) :
    (((regress P a).clear a.pre.var).set a.eff) = P := by
  rw [regress_of_holds he]
  funext v
  by_cases hve : v = a.eff.var
  · subst hve
    rw [Cfg.set_apply_same]
    exact he.symm
  · have hvp : v ≠ a.pre.var := by rw [hsame]; exact hve
    rw [Cfg.set_apply_of_ne _ _ hve, Cfg.clear_apply_of_ne _ hvp, Cfg.set_apply_of_ne _ _ hvp,
      Cfg.clear_apply_of_ne _ hve]

/-- Regression is inverse to a move when the precondition's variable is unassigned. -/
theorem move_back_free (P : Cfg V) (a : Action V) (he : P.holds a.eff)
    (hn : P a.pre.var = none) :
    (((regress P a).clear a.pre.var).set a.eff) = P := by
  rw [regress_of_holds he]
  funext v
  by_cases hve : v = a.eff.var
  · subst hve
    rw [Cfg.set_apply_same]
    exact he.symm
  · by_cases hvp : v = a.pre.var
    · subst hvp
      rw [Cfg.set_apply_of_ne _ _ hve, Cfg.clear_apply_same]
      exact hn.symm
    · rw [Cfg.set_apply_of_ne _ _ hve, Cfg.clear_apply_of_ne _ hvp, Cfg.set_apply_of_ne _ _ hvp,
        Cfg.clear_apply_of_ne _ hve]

/-- Regression is inverse to a split when the precondition is on the board. -/
theorem split_back (P : Cfg V) (a : Action V) (he : P.holds a.eff) (hne : a.pre.var ≠ a.eff.var)
    (hp : P.holds a.pre) : ((regress P a).set a.eff) = P := by
  rw [regress_of_holds he]
  funext v
  by_cases hve : v = a.eff.var
  · subst hve
    rw [Cfg.set_apply_same]
    exact he.symm
  · by_cases hvp : v = a.pre.var
    · subst hvp
      rw [Cfg.set_apply_of_ne _ _ hve, Cfg.set_apply_same]
      exact hp.symm
    · rw [Cfg.set_apply_of_ne _ _ hve, Cfg.set_apply_of_ne _ _ hvp, Cfg.clear_apply_of_ne _ hve]

/-- The agreement lemma for regression: if `P` agrees with the state after the action and
the action is applicable, its regression agrees with the state before the action. -/
theorem agrees_regress {P : Cfg V} {s : State V} {a : Action V}
    (hP : P.agrees (step s a)) (hp : s.Sat a.pre) : (regress P a).agrees s := by
  intro v b hv
  by_cases he : P.holds a.eff
  · rw [regress_of_holds he] at hv
    by_cases hvp : v = a.pre.var
    · have hv' := hv
      rw [hvp, Cfg.set_apply_same] at hv'
      have hb : a.pre.val = b := Option.some.inj hv'
      rw [hvp, ← hb]
      exact hp
    · rw [Cfg.set_apply_of_ne _ _ hvp] at hv
      by_cases hve : v = a.eff.var
      · rw [hve, Cfg.clear_apply_same] at hv
        exact absurd hv (by simp)
      · rw [Cfg.clear_apply_of_ne _ hve] at hv
        have h2 := hP v b hv
        rw [step, State.set_other s a.eff hve] at h2
        exact h2
  · rw [regress_of_not_holds he] at hv
    by_cases hve : v = a.eff.var
    · have h2 := hP v b hv
      rw [step, hve, State.set_same] at h2
      rw [hve, ← h2] at hv
      exact absurd hv he
    · have h2 := hP v b hv
      rw [step, State.set_other s a.eff hve] at h2
      exact h2

/-! ### Steps and runs -/

/-- One token-game step with an explicit action.  The end configuration is an explicit
argument together with the equation saying what it is, so that steps can be transported
along equalities without pain. -/
inductive TGStep (T : Task V) : Cfg V → Action V → Cfg V → Prop
  | move {P P' : Cfg V} {a : Action V} (ha : a ∈ T.acts) (hp : P.holds a.pre)
      (hfree : a.pre.var = a.eff.var ∨ P a.eff.var = none)
      (hP' : P' = (P.clear a.pre.var).set a.eff) : TGStep T P a P'
  | split {P P' : Cfg V} {a : Action V} (ha : a ∈ T.acts) (hp : P.holds a.pre)
      (hfree : P a.eff.var = none) (hP' : P' = P.set a.eff) : TGStep T P a P'

/-- A token-game run: a sequence of steps. -/
inductive TGRun (T : Task V) : Cfg V → List (Action V) → Cfg V → Prop
  | nil (P : Cfg V) : TGRun T P [] P
  | cons {P P' Pf : Cfg V} {a : Action V} {π : List (Action V)}
      (h : TGStep T P a P') (r : TGRun T P' π Pf) : TGRun T P (a :: π) Pf

/-- The step exists whenever the later configuration holds the effect: the action is then
either a move (precondition's variable free, or a flip) or a split. -/
theorem tgStep_regress {T : Task V} {R : Cfg V} {a : Action V} {s : State V}
    (ha : a ∈ T.acts) (he : R.holds a.eff) (hagree : R.agrees (step s a)) (hp : s.Sat a.pre) :
    TGStep T (regress R a) a R := by
  have hpre : (regress R a).holds a.pre := regress_holds_pre he
  by_cases hsame : a.pre.var = a.eff.var
  · exact TGStep.move ha hpre (Or.inl hsame) (move_back_same R a he hsame).symm
  · cases hR : R a.pre.var with
    | none =>
        exact TGStep.move ha hpre (Or.inr (regress_eff_free he hsame))
          (move_back_free R a he hR).symm
    | some b =>
        have hb : b = a.pre.val := by
          have h2 := hagree a.pre.var b hR
          rw [step, State.set_other s a.eff hsame, hp] at h2
          exact h2.symm
        have hRp : R.holds a.pre := by
          show R a.pre.var = some a.pre.val
          rw [hR, hb]
        exact TGStep.split ha hpre (regress_eff_free he hsame) (split_back R a he hsame hRp).symm

/-- Regress a whole action list through a configuration.  The first component is the
regressed configuration, the second the list of actions that are *relevant* (their effect
is in the configuration at that point). -/
def regressAll (Pg : Cfg V) : List (Action V) → Cfg V × List (Action V)
  | [] => (Pg, [])
  | a :: t =>
    if (regressAll Pg t).1 a.eff.var = some a.eff.val then
      (regress (regressAll Pg t).1 a, a :: (regressAll Pg t).2)
    else regressAll Pg t

theorem regressAll_nil (Pg : Cfg V) : regressAll Pg [] = (Pg, []) := rfl

theorem regressAll_cons_of_holds {Pg : Cfg V} {a : Action V} {t : List (Action V)}
    (h : (regressAll Pg t).1.holds a.eff) :
    regressAll Pg (a :: t)
      = (regress (regressAll Pg t).1 a, a :: (regressAll Pg t).2) := by
  rw [regressAll]
  rw [if_pos h]

theorem regressAll_cons_of_not_holds {Pg : Cfg V} {a : Action V} {t : List (Action V)}
    (h : ¬ (regressAll Pg t).1.holds a.eff) :
    regressAll Pg (a :: t) = regressAll Pg t := by
  rw [regressAll]
  rw [if_neg h]

theorem regressAll_snd_length (Pg : Cfg V) (π : List (Action V)) :
    (regressAll Pg π).2.length ≤ π.length := by
  induction π with
  | nil => simp [regressAll]
  | cons a t ih =>
      by_cases h : (regressAll Pg t).1.holds a.eff
      · rw [regressAll_cons_of_holds h]
        simp only [List.length_cons]
        omega
      · rw [regressAll_cons_of_not_holds h]
        simp only [List.length_cons]
        omega

/-- **Theorem A, run form.**  Regressing the goal configuration through a valid plan
produces a token-game run with the goal configuration as end configuration, starting from
a configuration that agrees with the initial state.  The run uses a subsequence of the
plan's actions, so it is no longer than the plan. -/
theorem tgRun_regressAll (T : Task V) :
    ∀ (π : List (Action V)) (s : State V) (Pg : Cfg V), T.Valid s π →
      Pg.agrees (run s π) →
      TGRun T (regressAll Pg π).1 (regressAll Pg π).2 Pg ∧ (regressAll Pg π).1.agrees s := by
  intro π
  induction π with
  | nil =>
      intro s Pg hv hPg
      refine ⟨?_, ?_⟩
      · rw [regressAll_nil]; exact TGRun.nil Pg
      · rw [regressAll_nil]; exact hPg
  | cons a t ih =>
      intro s Pg hv hPg
      obtain ⟨ha, hp, hvt⟩ := hv
      have hrun : run s (a :: t) = run (step s a) t := rfl
      rw [hrun] at hPg
      obtain ⟨hrun', hagree'⟩ := ih (step s a) Pg hvt hPg
      by_cases he : (regressAll Pg t).1.holds a.eff
      · have hstep : TGStep T (regress (regressAll Pg t).1 a) a (regressAll Pg t).1 :=
          tgStep_regress ha he hagree' hp
        have hagree'' : (regress (regressAll Pg t).1 a).agrees s := agrees_regress hagree' hp
        rw [regressAll_cons_of_holds he]
        exact ⟨TGRun.cons hstep hrun', hagree''⟩
      · rw [regressAll_cons_of_not_holds he]
        exact ⟨hrun', Cfg.agrees_of_agrees_step hagree' he⟩

/-! ### The goal configuration -/

/-- The configuration that assigns every goal literal and nothing else. -/
def goalCfg (T : Task V) : Cfg V := fun v =>
  if (⟨v, true⟩ : Lit V) ∈ T.goal then some true
  else if (⟨v, false⟩ : Lit V) ∈ T.goal then some false else none

/-- A consistent goal is read off by `goalCfg`. -/
theorem goalCfg_spec (T : Task V)
    (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b')
    (v : V) (b : Bool) : goalCfg T v = some b ↔ (⟨v, b⟩ : Lit V) ∈ T.goal := by
  unfold goalCfg
  by_cases h1 : (⟨v, true⟩ : Lit V) ∈ T.goal
  · rw [if_pos h1]
    constructor
    · intro hb
      have hb' : b = true := (Option.some.inj hb).symm
      rw [hb']
      exact h1
    · intro hb
      rw [hc v b true hb h1]
  · rw [if_neg h1]
    by_cases h2 : (⟨v, false⟩ : Lit V) ∈ T.goal
    · rw [if_pos h2]
      constructor
      · intro hb
        have hb' : b = false := (Option.some.inj hb).symm
        rw [hb']
        exact h2
      · intro hb
        rw [hc v b false hb h2]
    · rw [if_neg h2]
      constructor
      · intro h; exact absurd h (by simp)
      · intro hb
        cases b
        · exact absurd hb h2
        · exact absurd hb h1

/-- The goal configuration agrees with any state satisfying the goal. -/
theorem goalCfg_agrees {T : Task V} {s : State V}
    (hs : ∀ l ∈ T.goal, s.Sat l) : (goalCfg T).agrees s := by
  intro v b hv
  exact hs _ ((goalCfg_spec T (Task.goal_consistent hs) v b).1 hv)

/-- A configuration is the goal configuration. -/
def IsGoal (T : Task V) (P : Cfg V) : Prop :=
  ∀ (v : V) (b : Bool), P v = some b ↔ (⟨v, b⟩ : Lit V) ∈ T.goal

theorem isGoal_goalCfg (T : Task V)
    (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal → (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b') :
    IsGoal T (goalCfg T) := goalCfg_spec T hc

/-! ### Theorem A -/

/-- **Theorem A, plan to run.**  Every plan yields a token-game run from a configuration
agreeing with the initial state to the goal configuration, no longer than the plan. -/
theorem exists_tgRun_of_solves {T : Task V} {π : List (Action V)} (h : T.Solves π) :
    ∃ (π' : List (Action V)) (P₀ : Cfg V),
      P₀.agrees T.init ∧ TGRun T P₀ π' (goalCfg T) ∧ π'.length ≤ π.length := by
  obtain ⟨hv, hgoal⟩ := h
  have hPg : (goalCfg T).agrees (run T.init π) := goalCfg_agrees hgoal
  obtain ⟨hrun, hagree⟩ := tgRun_regressAll T π T.init (goalCfg T) hv hPg
  exact ⟨(regressAll (goalCfg T) π).2, (regressAll (goalCfg T) π).1, hagree, hrun,
    regressAll_snd_length _ _⟩

/-- **Theorem A, run to plan.**  Every token-game run whose start agrees with the initial
state and whose end is the goal configuration is a plan with the same action list. -/
theorem solves_of_tgRun {T : Task V} {P₀ Pf : Cfg V} {π : List (Action V)}
    (hstart : P₀.agrees T.init) (hrun : TGRun T P₀ π Pf) (hgoal : IsGoal T Pf) :
    T.Solves π := by
  have main : ∀ {P Pf : Cfg V} {π : List (Action V)}, TGRun T P π Pf →
      ∀ {s : State V}, P.agrees s → T.Valid s π ∧ Pf.agrees (run s π) := by
    intro P Pf π hrun'
    induction hrun' with
    | nil P =>
        intro s hs
        exact ⟨trivial, by simpa [run] using hs⟩
    | @cons P P' Pf a π hstep hrest ih =>
        intro s hs
        cases hstep with
        | move ha hp hfree hP' =>
            have hpre : s.Sat a.pre := hs _ _ hp
            have hag : Cfg.agrees P' (s.set a.eff) := by
              rw [hP']
              exact Cfg.agrees_clear_set P s a hs
            obtain ⟨hv, hag'⟩ := ih (s := step s a) hag
            exact ⟨⟨ha, hpre, hv⟩, by simpa [run] using hag'⟩
        | split ha hp hfree hP' =>
            have hpre : s.Sat a.pre := hs _ _ hp
            have hag : Cfg.agrees P' (s.set a.eff) := by
              rw [hP']
              exact Cfg.agrees_set P s a.eff hs
            obtain ⟨hv, hag'⟩ := ih (s := step s a) hag
            exact ⟨⟨ha, hpre, hv⟩, by simpa [run] using hag'⟩
  obtain ⟨hv, hag⟩ := main hrun hstart
  refine ⟨hv, ?_⟩
  intro l hl
  exact hag l.var l.val ((hgoal l.var l.val).2 hl)

/-- **Theorem A.**  Solvability transfers between plans and token-game runs. -/
theorem solvable_iff_tgRun (T : Task V) :
    T.Solvable ↔ ∃ (π : List (Action V)) (P₀ Pf : Cfg V),
      P₀.agrees T.init ∧ TGRun T P₀ π Pf ∧ IsGoal T Pf := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨hv, hgoal⟩ := hπ
    obtain ⟨π', P₀, hag, hrun, _⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
    exact ⟨π', P₀, goalCfg T, hag, hrun, isGoal_goalCfg T (Task.goal_consistent hgoal)⟩
  · rintro ⟨π, P₀, Pf, hag, hrun, hgoal⟩
    exact ⟨π, solves_of_tgRun hag hrun hgoal⟩

/-- **Theorem A, quantitative form.**  For every length bound `m`, some plan of length at
most `m` exists if and only if some token-game run of length at most `m` exists.  Hence the
shortest plan length equals the shortest run length. -/
theorem exists_plan_le_iff_exists_run_le (T : Task V) (m : ℕ) :
    (∃ π : List (Action V), T.Solves π ∧ π.length ≤ m) ↔
      ∃ (π : List (Action V)) (P₀ Pf : Cfg V),
        P₀.agrees T.init ∧ TGRun T P₀ π Pf ∧ IsGoal T Pf ∧ π.length ≤ m := by
  constructor
  · rintro ⟨π, hπ, hlen⟩
    obtain ⟨hv, hgoal⟩ := hπ
    obtain ⟨π', P₀, hag, hrun, hlen'⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
    exact ⟨π', P₀, goalCfg T, hag, hrun, isGoal_goalCfg T (Task.goal_consistent hgoal),
      le_trans hlen' hlen⟩
  · rintro ⟨π, P₀, Pf, hag, hrun, hgoal, hlen⟩
    exact ⟨π, solves_of_tgRun hag hrun hgoal, hlen⟩

end Strips11
