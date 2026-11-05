/-
  The forcing vocabulary for "locks" (swarm smw3vy0hl, member m3).

  `countC_le_countW_add` (HYPOTHESIS-FREE, every literal, every legal run):
      destructions(l) + [l holds at the end] <= creations(l) + [l holds at the start]
  -- a literal can only be read as often as it is written, plus its initial stock.  Corollaries
  `countC_lt_countW`, `countC_le_countP`.

  `Frozen T l` (no action READS l) gives `frozen_no_consumption` and `frozen_one_writer`: a frozen
  literal can never be consumed, so it cannot be "rebuilt" either.  This corrects the picture in
  HANDOFF addendum 101: the engine's two source literals are NOT frozen (each is the precondition of
  its own emission).  What forces the rebuild is UNIQUENESS:

  `consumption_forces_rebuild : UniqueProducer T l b -> countC l L s <= countA b s` -- every
  destruction of `l` needs a prior creation and only `b` creates `l`.  Certified on the engine at
  n = 6 by `decide` (`engine1_rebuild_plus`, `engine1_rebuild_minus`): (h0,1) is produced only by
  ~h1 -> h0 and consumed only by h0=1 -> c1=1; (h3,0) only by ~h1 -> ~h3 and h3=0 -> c1=0.

  What is still missing: the law forces the re-CREATION of the literal, not a re-ENTRY of a token into
  the variable, and `excess = returns - k0` counts re-entries.  A self-flip re-creates a literal at no
  cost in the returns currency, so the gap is real.

  `pinned_run` (no action moves a token off v => the same token stays forever) and
  `full_only_flips` (**a total configuration admits only self-flips**) -- the one-line reason why the
  token game's start configurations must be partial.
-/
import Strips11.Laps
import Strips11.ExcessLocal

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace Strips11
namespace M3Lock

open Strips11 M4Laps

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### 0. Literal extensionality and the value of a step -/

theorem lit_eq_of {l m : Lit V} (h1 : l.var = m.var) (h2 : l.val = m.val) : l = m := by
  cases l
  cases m
  simp only [Lit.mk.injEq]
  exact ⟨h1, h2⟩

/-- What a MOVE does to the underlying partial assignment. -/
theorem nxt_false_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (x : V) :
    (LConf.nxt L a false).val x =
      if x = a.eff.var then some a.eff.val
      else if x = a.pre.var then none else L.val x := by
  rw [LConf.nxt_false, nxtMove_val hb]
  unfold Cfg.set Cfg.clear
  rfl

/-- What a SPLIT does to the underlying partial assignment. -/
theorem nxt_true_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (x : V) :
    (LConf.nxt L a true).val x =
      if x = a.eff.var then some a.eff.val else L.val x := by
  rw [LConf.nxt_true, nxtSplit_val hb]
  unfold Cfg.set
  rfl

/-! ### 1. Which steps can change a literal -/

/-- The value a labelling holds at a variable determines the literal: two literals that both
hold at the same labelling and share their variable are equal. -/
theorem pre_eq_of_holds {L : LConf V} {a : Action V} {l : Lit V}
    (hp : L.holds a.pre) (hh : L.holds l) (hv : a.pre.var = l.var) : a.pre = l := by
  have h1 : L.val l.var = some l.val := hh
  have h2 : L.val l.var = some a.pre.val := by rw [← hv]; exact hp
  have hval : a.pre.val = l.val := Option.some.inj (by rw [← h2, h1])
  exact lit_eq_of hv hval

/-- **A literal can only be created by an action whose effect it is.** -/
theorem established_only_by_own_eff {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    {l : Lit V} (h : StepOk T L a sp) (hnew : (LConf.nxt L a sp).holds l)
    (hold : ¬ L.holds l) : a.eff = l := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  have hnew' : (LConf.nxt L a sp).val l.var = some l.val := hnew
  cases sp with
  | false =>
      rw [nxt_false_val hb] at hnew'
      by_cases hvv : l.var = a.eff.var
      · rw [if_pos hvv] at hnew'
        exact lit_eq_of hvv.symm (Option.some.inj hnew')
      · rw [if_neg hvv] at hnew'
        by_cases hpp : l.var = a.pre.var
        · rw [if_pos hpp] at hnew'
          exact absurd hnew' (by simp)
        · rw [if_neg hpp] at hnew'
          exact absurd hnew' hold
  | true =>
      rw [nxt_true_val hb] at hnew'
      by_cases hvv : l.var = a.eff.var
      · rw [if_pos hvv] at hnew'
        exact lit_eq_of hvv.symm (Option.some.inj hnew')
      · rw [if_neg hvv] at hnew'
        exact absurd hnew' hold

/-- **A literal can only be destroyed by an action whose precondition it is.** -/
theorem broken_only_by_own_pre {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    {l : Lit V} (h : StepOk T L a sp) (hholds : L.holds l)
    (hgone : ¬ (LConf.nxt L a sp).holds l) : a.pre = l := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  have hval : L.val l.var = some l.val := hholds
  have hgone' : ¬ ((LConf.nxt L a sp).val l.var = some l.val) := hgone
  cases sp with
  | true =>
      exfalso
      rw [nxt_true_val hb] at hgone'
      by_cases hvv : l.var = a.eff.var
      · rw [if_pos hvv] at hgone'
        have hnone : L.val l.var = none := by rw [hvv]; exact hsplit rfl
        rw [hnone] at hval
        exact absurd hval (by simp)
      · rw [if_neg hvv] at hgone'
        exact hgone' hholds
  | false =>
      rw [nxt_false_val hb] at hgone'
      by_cases hvv : l.var = a.eff.var
      · have hne : a.pre.var = l.var := by
          by_contra hc
          have hocc : L.val a.eff.var ≠ none := by rw [← hvv]; rw [hval]; simp
          rcases hmove rfl with h2 | h2
          · exact hc (h2.trans hvv.symm)
          · exact hocc h2
        exact pre_eq_of_holds hp hholds hne
      · rw [if_neg hvv] at hgone'
        by_cases hpp : l.var = a.pre.var
        · exact pre_eq_of_holds hp hholds hpp.symm
        · rw [if_neg hpp] at hgone'
          exact absurd hholds hgone'

/-! ### 2. Frozen literals

A literal that no action of the task reads can never be moved: once a token stands on it, the
variable keeps the same value **and the same token** for the rest of the run.  So a frozen
literal has no consumptions at all -- the "consumed frozen source" of the swarm's picture does
not exist. -/

/-- A literal that is the precondition of no action of the task. -/
def Frozen (T : Task V) (l : Lit V) : Prop := ∀ a ∈ T.acts, a.pre ≠ l

/-- A legal step preserves a frozen literal that holds. -/
theorem frozen_step {T : Task V} {l : Lit V} (hf : Frozen T l) {L : LConf V} {a : Action V}
    {sp : Bool} (hh : L.holds l) (h : StepOk T L a sp) : (LConf.nxt L a sp).holds l := by
  by_contra hgone
  exact hf a h.1 (broken_only_by_own_pre h hh hgone)

/-- A legal step leaves the occupant of a frozen literal's variable untouched: the label, and
with it the token identity, is preserved. -/
theorem frozen_step_label {T : Task V} {l : Lit V} (hf : Frozen T l) {L : LConf V}
    {a : Action V} {sp : Bool} (hh : L.holds l) (h : StepOk T L a sp) :
    LConf.nxt L a sp l.var = L l.var := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  have hval : L.val l.var = some l.val := hh
  cases sp with
  | true =>
      rw [LConf.nxt_true, LConf.nxtSplit_apply hb]
      by_cases hvv : l.var = a.eff.var
      · exfalso
        have hnone : L.val l.var = none := by rw [hvv]; exact hsplit rfl
        rw [hval] at hnone
        exact absurd hnone (by simp)
      · rw [if_neg hvv]
  | false =>
      rw [LConf.nxt_false, LConf.nxtMove_apply hb]
      by_cases hvv : l.var = a.eff.var
      · -- the effect would write an occupied variable: the move must read the same variable,
        -- which the frozen hypothesis forbids
        exfalso
        have hne : a.pre.var = l.var := by
          by_contra hc
          have hocc : L.val a.eff.var ≠ none := by rw [← hvv]; rw [hval]; simp
          rcases hmove rfl with h2 | h2
          · exact hc (h2.trans hvv.symm)
          · exact hocc h2
        exact hf a ha (pre_eq_of_holds hp hh hne)
      · rw [if_neg hvv]
        by_cases hpp : l.var = a.pre.var
        · exfalso
          exact hf a ha (pre_eq_of_holds hp hh hpp.symm)
        · rw [if_neg hpp]

/-- A frozen literal, once held, is held at the end of every legal continuation. -/
theorem frozen_run {T : Task V} {l : Lit V} (hf : Frozen T l) :
    ∀ (s : Script V) (L : LConf V), L.holds l → RunOk T L s → (lfinal L s).holds l := by
  intro s
  induction s with
  | nil => intro L hh _; exact hh
  | cons hd rest ih =>
      intro L hh hok
      obtain ⟨a, sp⟩ := hd
      exact ih (LConf.nxt L a sp) (frozen_step hf hh hok.1) hok.2

/-- Along a legal run the occupant of a frozen literal's variable never changes. -/
theorem frozen_run_label {T : Task V} {l : Lit V} (hf : Frozen T l) :
    ∀ (s : Script V) (L : LConf V), L.holds l → RunOk T L s → lfinal L s l.var = L l.var := by
  intro s
  induction s with
  | nil => intro L _ _; rfl
  | cons hd rest ih =>
      intro L hh hok
      obtain ⟨a, sp⟩ := hd
      have h1 : LConf.nxt L a sp l.var = L l.var := frozen_step_label hf hh hok.1
      have h2 := ih (LConf.nxt L a sp) (frozen_step hf hh hok.1) hok.2
      simp only [lfinal]
      rw [h2, h1]

/-- **No consumptions.**  Along a legal run no action with the frozen literal as precondition is
applied: the "consumed frozen source" cannot occur. -/
theorem frozen_no_consumption {T : Task V} {l : Lit V} (hf : Frozen T l) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → ∀ q ∈ s, q.1.pre ≠ l := by
  intro s
  induction s with
  | nil => intro L _ q hq; exact absurd hq (by simp)
  | cons hd rest ih =>
      intro L hok q hq
      obtain ⟨a, sp⟩ := hd
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hf a hok.1.1
      · exact ih (LConf.nxt L a sp) hok.2 q hq'

/-- Under a frozen literal, no legal step has that literal as its effect: an occupied variable
can only be rewritten by a move that reads it. -/
theorem frozen_no_writer {T : Task V} {l : Lit V} (hf : Frozen T l) {L : LConf V}
    {a : Action V} {sp : Bool} (hh : L.holds l) (h : StepOk T L a sp) : a.eff ≠ l := by
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  intro he
  have hval : L.val l.var = some l.val := hh
  cases sp with
  | true =>
      have hnone : L.val a.eff.var = none := hsplit rfl
      rw [he] at hnone
      rw [hval] at hnone
      exact absurd hnone (by simp)
  | false =>
      have hne : a.pre.var = l.var := by
        by_contra hc
        have hocc : L.val a.eff.var ≠ none := by rw [he]; rw [hval]; simp
        rcases hmove rfl with h2 | h2
        · exact hc (h2.trans (by rw [he]))
        · exact hocc h2
      exact hf a ha (pre_eq_of_holds hp hh hne)

/-- A legal step establishes its own effect. -/
theorem holds_nxt_eff {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) : (LConf.nxt L a sp).holds a.eff := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  have : (LConf.nxt L a sp).val a.eff.var = some a.eff.val := by
    cases sp with
    | false => rw [nxt_false_val hb, if_pos rfl]
    | true => rw [nxt_true_val hb, if_pos rfl]
  exact this

/-! ### 3. The alternation count: every consumption needs a writer

`countC` counts the steps that destroy `l`, `countW` the steps whose effect is `l`, `countP` the
steps whose precondition is `l`.  The potential `[l holds]` changes only in those steps, which
is the whole proof. -/

/-- The number of steps whose effect is `l`. -/
noncomputable def countW (l : Lit V) : Script V → ℕ
  | [] => 0
  | (a, _) :: rest => (if a.eff = l then 1 else 0) + countW l rest

/-- The number of steps whose precondition is `l`. -/
noncomputable def countP (l : Lit V) : Script V → ℕ
  | [] => 0
  | (a, _) :: rest => (if a.pre = l then 1 else 0) + countP l rest

/-- The number of steps that destroy `l`: `l` holds before the step and not after. -/
noncomputable def countC (l : Lit V) : LConf V → Script V → ℕ
  | _, [] => 0
  | L, (a, sp) :: rest =>
      (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0)
        + countC l (LConf.nxt L a sp) rest

/-- The number of steps applying the action `b`. -/
noncomputable def countA (b : Action V) : Script V → ℕ
  | [] => 0
  | (a, _) :: rest => (if a = b then 1 else 0) + countA b rest

/-- **The one-step potential inequality.**  The change of the truth value of `l` across a legal
step is paid for either by that step's effect being `l` (false to true) or by nothing (true to
false, which is free on this side of the inequality). -/
theorem step_potential {T : Task V} {l : Lit V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) :
    (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0)
        + (if (LConf.nxt L a sp).holds l then 1 else 0)
      ≤ (if a.eff = l then 1 else 0) + (if L.holds l then 1 else 0) := by
  by_cases hP : L.holds l
  · by_cases hQ : (LConf.nxt L a sp).holds l
    · rw [if_neg (by tauto), if_pos hQ, if_pos hP]
      by_cases he : a.eff = l
      · rw [if_pos he] <;> omega
      · rw [if_neg he] <;> omega
    · rw [if_pos ⟨hP, hQ⟩, if_neg hQ, if_pos hP]
      by_cases he : a.eff = l
      · rw [if_pos he] <;> omega
      · rw [if_neg he] <;> omega
  · by_cases hQ : (LConf.nxt L a sp).holds l
    · have he : a.eff = l := established_only_by_own_eff h hQ hP
      rw [if_neg (by tauto), if_pos hQ, if_pos he, if_neg hP]
      try omega
    · rw [if_neg (by tauto), if_neg hQ, if_neg hP]
      try omega

/-- A step that destroys `l` has `l` as its precondition. -/
theorem step_pre_of_destroy {T : Task V} {l : Lit V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) :
    (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0)
      ≤ (if a.pre = l then 1 else 0) := by
  by_cases hP : L.holds l
  · by_cases hQ : (LConf.nxt L a sp).holds l
    · rw [if_neg (by tauto)]
      try omega
    · have hp : a.pre = l := broken_only_by_own_pre h hP hQ
      rw [if_pos ⟨hP, hQ⟩, if_pos hp]
      try omega
  · rw [if_neg (by tauto)]
    try omega

/-- **The alternation inequality.**  Along a legal run, the number of steps that destroy `l` is
at most the number that create it, plus one if `l` holds at the start. -/
theorem countC_le_countW_add {T : Task V} (l : Lit V) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s →
      countC l L s + (if (lfinal L s).holds l then 1 else 0)
        ≤ countW l s + (if L.holds l then 1 else 0) := by
  intro s
  induction s with
  | nil => intro L _; simp only [countC, countW, lfinal]; exact Nat.le_refl _
  | cons hd rest ih =>
      intro L hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have hkey := step_potential (T := T) (l := l) hstep
      have hIH := ih (LConf.nxt L a sp) hrest
      have h1 : countC l L ((a, sp) :: rest)
          = (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0)
              + countC l (LConf.nxt L a sp) rest := rfl
      have h2 : countW l ((a, sp) :: rest)
          = (if a.eff = l then 1 else 0) + countW l rest := rfl
      have h3 : lfinal L ((a, sp) :: rest) = lfinal (LConf.nxt L a sp) rest := rfl
      rw [h1, h2, h3]
      try omega

/-- **Every consumption needs a writer.**  If `l` does not hold at the start of a legal run,
there are at least as many steps creating `l` as steps destroying it. -/
theorem countC_le_countW {T : Task V} {l : Lit V} {s : Script V} {L : LConf V}
    (hok : RunOk T L s) (hstart : ¬ L.holds l) : countC l L s ≤ countW l s := by
  have h := countC_le_countW_add (T := T) l s L hok
  rw [if_neg hstart] at h
  by_cases hf : (lfinal L s).holds l
  · rw [if_pos hf] at h; omega
  · rw [if_neg hf] at h; omega

/-- The strict form: a legal run that creates `l` has strictly more writers than destroyers. -/
theorem countC_lt_countW {T : Task V} {l : Lit V} {s : Script V} {L : LConf V}
    (hok : RunOk T L s) (hstart : ¬ L.holds l) (hend : (lfinal L s).holds l) :
    countC l L s < countW l s := by
  have h := countC_le_countW_add (T := T) l s L hok
  rw [if_neg hstart, if_pos hend] at h
  try omega

/-- Destructions are precondition steps. -/
theorem countC_le_countP {T : Task V} (l : Lit V) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → countC l L s ≤ countP l s := by
  intro s
  induction s with
  | nil => intro L _; simp only [countC, countP]; exact Nat.le_refl _
  | cons hd rest ih =>
      intro L hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have hkey := step_pre_of_destroy (T := T) (l := l) hstep
      have hIH := ih (LConf.nxt L a sp) hrest
      have h1 : countC l L ((a, sp) :: rest)
          = (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0)
              + countC l (LConf.nxt L a sp) rest := rfl
      have h2 : countP l ((a, sp) :: rest)
          = (if a.pre = l then 1 else 0) + countP l rest := rfl
      rw [h1, h2]
      try omega

/-! ### 4. Consequences of frozenness for the count -/

/-- A frozen literal is never destroyed. -/
theorem frozen_countC {T : Task V} {l : Lit V} (hf : Frozen T l) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → countC l L s = 0 := by
  intro s
  induction s with
  | nil => intro L _; rfl
  | cons hd rest ih =>
      intro L hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have hnot : ¬ (L.holds l ∧ ¬ (LConf.nxt L a sp).holds l) := by
        rintro ⟨h1, h2⟩
        exact h2 (frozen_step hf h1 hstep)
      have h1 : countC l L ((a, sp) :: rest)
          = (if L.holds l ∧ ¬ (LConf.nxt L a sp).holds l then 1 else 0)
              + countC l (LConf.nxt L a sp) rest := rfl
      rw [h1, if_neg hnot, Nat.zero_add]
      exact ih (LConf.nxt L a sp) hrest

/-- While a frozen literal holds, no step writes it. -/
theorem frozen_countW_zero {T : Task V} {l : Lit V} (hf : Frozen T l) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → L.holds l → countW l s = 0 := by
  intro s
  induction s with
  | nil => intro L _ _; rfl
  | cons hd rest ih =>
      intro L hok hh
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have hne : a.eff ≠ l := frozen_no_writer hf hh hstep
      have h1 : countW l ((a, sp) :: rest)
          = (if a.eff = l then 1 else 0) + countW l rest := rfl
      rw [h1, if_neg hne, Nat.zero_add]
      exact ih (LConf.nxt L a sp) hrest (frozen_step hf hh hstep)

/-- A frozen literal is written at most once in any legal run. -/
theorem frozen_countW_le_one {T : Task V} {l : Lit V} (hf : Frozen T l) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → countW l s ≤ 1 := by
  intro s
  induction s with
  | nil => intro L _; simp only [countW]; exact Nat.zero_le _
  | cons hd rest ih =>
      intro L hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have h1 : countW l ((a, sp) :: rest)
          = (if a.eff = l then 1 else 0) + countW l rest := rfl
      by_cases hh : L.holds l
      · rw [frozen_countW_zero hf ((a, sp) :: rest) L ⟨hstep, hrest⟩ hh]; omega
      · by_cases he : a.eff = l
        · rw [h1, if_pos he]
          have hQ : (LConf.nxt L a sp).holds l := he ▸ holds_nxt_eff hstep
          have hzero : countW l rest = 0 :=
            frozen_countW_zero hf rest (LConf.nxt L a sp) hrest hQ
          rw [hzero]
          try omega
        · rw [h1, if_neg he, Nat.zero_add]
          by_cases hh' : (LConf.nxt L a sp).holds l
          · rw [frozen_countW_zero hf rest (LConf.nxt L a sp) hrest hh']; omega
          · exact ih (LConf.nxt L a sp) hrest

/-- **The frozen literal costs exactly one step.**  If a frozen goal literal is established in a
legal run, exactly one step writes it, and no step ever reads it. -/
theorem frozen_one_writer {T : Task V} {l : Lit V} (hf : Frozen T l) {s : Script V}
    {L : LConf V} (hok : RunOk T L s) (hstart : ¬ L.holds l)
    (hend : (lfinal L s).holds l) : countW l s = 1 := by
  have h1 : countW l s ≤ 1 := frozen_countW_le_one hf s L hok
  have h2 := countC_le_countW_add (T := T) l s L hok
  have h3 : countC l L s = 0 := frozen_countC hf s L hok
  rw [h3, if_neg hstart, if_pos hend] at h2
  try omega

/-! ### 5. Pinned variables and space pressure

The other half of the lock picture: a variable that no action moves a token OFF is occupied by
the same token forever.  And a TOTALLY assigned configuration has no room to do anything but
flip a variable in place -- no move, no split. -/

/-- No action moves a token off the variable `v`. -/
def PinnedVar (T : Task V) (v : V) : Prop := ∀ a ∈ T.acts, a.pre.var = v → a.eff.var = v

/-- **The occupant of a pinned variable is permanent.**  Once `v` carries the token `t`, every
legal continuation carries the token `t` at `v` (the value may flip). -/
theorem pinned_label {T : Task V} {v : V} (hpin : PinnedVar T v) {L : LConf V}
    {a : Action V} {sp : Bool} {b : Bool} {t : ℕ} (hL : L v = some (b, t))
    (h : StepOk T L a sp) : ∃ b', (LConf.nxt L a sp) v = some (b', t) := by
  obtain ⟨b₀, t₀, hb⟩ := has_some_of_holds h.2.1
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  have hval : L.val v = some b := by rw [LConf.val, hL]; rfl
  cases sp with
  | true =>
      rw [LConf.nxt_true, LConf.nxtSplit_apply hb]
      by_cases hvv : v = a.eff.var
      · exfalso
        have hnone : L.val v = none := by rw [hvv]; exact hsplit rfl
        rw [hval] at hnone
        exact absurd hnone (by simp)
      · rw [if_neg hvv]
        exact ⟨b, hL⟩
  | false =>
      rw [LConf.nxt_false, LConf.nxtMove_apply hb]
      by_cases hvv : v = a.eff.var
      · -- the move reads `var v` (it writes an occupied variable), so the token is the same
        rw [if_pos hvv]
        have hprev : a.pre.var = v := by
          by_contra hc
          rcases hmove rfl with h2 | h2
          · exact hc (h2.trans hvv.symm)
          · rw [hvv] at hval
            rw [h2] at hval
            exact absurd hval (by simp)
        have hlabeq : t₀ = t := by
          have h2 : L v = some (b₀, t₀) := by rw [← hprev]; exact hb
          rw [hL] at h2
          exact (Prod.mk.inj (Option.some.inj h2)).2.symm
        exact ⟨a.eff.val, by rw [hlabeq]⟩
      · rw [if_neg hvv]
        by_cases hpp : v = a.pre.var
        · exfalso
          exact hvv (hpin a ha hpp.symm).symm
        · rw [if_neg hpp]
          exact ⟨b, hL⟩

/-- A pinned variable keeps its token along a whole legal run. -/
theorem pinned_run {T : Task V} {v : V} (hpin : PinnedVar T v) :
    ∀ (s : Script V) (L : LConf V) {b : Bool} {t : ℕ}, L v = some (b, t) → RunOk T L s →
      ∃ b', lfinal L s v = some (b', t) := by
  intro s
  induction s with
  | nil => intro L b t hL _; exact ⟨b, hL⟩
  | cons hd rest ih =>
      intro L b t hL hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨b', hb'⟩ := pinned_label hpin hL hok.1
      exact ih (LConf.nxt L a sp) hb' hok.2

/-- **Space pressure.**  From a totally assigned configuration every legal step is a move that
reads and writes the same variable: there is no room to move a token, and none to split. -/
theorem full_only_flips {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (hfull : ∀ v : V, L.val v ≠ none) (h : StepOk T L a sp) :
    sp = false ∧ a.pre.var = a.eff.var := by
  obtain ⟨-, -, hmove, hsplit⟩ := h
  cases sp with
  | true => exact absurd (hsplit rfl) (hfull a.eff.var)
  | false =>
      refine ⟨rfl, ?_⟩
      rcases hmove rfl with h2 | h2
      · exact h2
      · exact absurd h2 (hfull a.eff.var)

/-- A total configuration stays total along every legal run. -/
theorem full_preserved {T : Task V} :
    ∀ (s : Script V) (L : LConf V), (∀ v : V, L.val v ≠ none) → RunOk T L s →
      ∀ v : V, (lfinal L s).val v ≠ none := by
  intro s
  induction s with
  | nil => intro L hfull _; exact hfull
  | cons hd rest ih =>
      intro L hfull hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hsp, hveq⟩ := full_only_flips hfull hok.1
      have hnext : ∀ v : V, (LConf.nxt L a sp).val v ≠ none := by
        intro v
        obtain ⟨b, t, hb⟩ := has_some_of_holds hok.1.2.1
        rw [hsp, nxt_false_val hb]
        by_cases hv : v = a.eff.var
        · rw [if_pos hv]; simp
        · rw [if_neg hv]
          have hv2 : ¬ (v = a.pre.var) := by rw [hveq]; exact hv
          rw [if_neg hv2]
          exact hfull v
      exact ih (LConf.nxt L a sp) hnext hok.2

/-! ### 6. The engine's lock: a unique producer and a unique consumer

A literal with a UNIQUE producer is written only by one action, so `countW` counts that action's
applications.  Combined with the alternation inequality, every destruction of the literal forces
an application of the producer -- the "both sources must be rebuilt" step of the engine
analysis, in a form that is a theorem about any task. -/

/-- The action `b` is the only action of `T` whose effect is `l`. -/
def UniqueProducer (T : Task V) (l : Lit V) (b : Action V) : Prop :=
  b ∈ T.acts ∧ b.eff = l ∧ ∀ a ∈ T.acts, a.eff = l → a = b

/-- The action `e` is the only action of `T` whose precondition is `l`. -/
def UniqueConsumer (T : Task V) (l : Lit V) (e : Action V) : Prop :=
  e ∈ T.acts ∧ e.pre = l ∧ ∀ a ∈ T.acts, a.pre = l → a = e

/-- A `Finset`-computable form of `UniqueProducer`, for certification by `decide`. -/
theorem uniqueProducer_of_filter {T : Task V} {l : Lit V} {b : Action V}
    (hb : b ∈ T.acts) (heff : b.eff = l)
    (hf : T.acts.filter (fun a => a.eff = l) = {b}) : UniqueProducer T l b := by
  refine ⟨hb, heff, ?_⟩
  intro a ha haeff
  have hmem : a ∈ T.acts.filter (fun a => a.eff = l) := Finset.mem_filter.2 ⟨ha, haeff⟩
  rw [hf] at hmem
  simpa using hmem

/-- A `Finset`-computable form of `UniqueConsumer`, for certification by `decide`. -/
theorem uniqueConsumer_of_filter {T : Task V} {l : Lit V} {e : Action V}
    (he : e ∈ T.acts) (hpre : e.pre = l)
    (hf : T.acts.filter (fun a => a.pre = l) = {e}) : UniqueConsumer T l e := by
  refine ⟨he, hpre, ?_⟩
  intro a ha hpre
  have hmem : a ∈ T.acts.filter (fun a => a.pre = l) := Finset.mem_filter.2 ⟨ha, hpre⟩
  rw [hf] at hmem
  simpa using hmem

/-- With a unique producer, the steps that write `l` are exactly the applications of it. -/
theorem countW_eq_countA_of_uniqueProducer {T : Task V} {l : Lit V} {b : Action V}
    (hu : UniqueProducer T l b) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → countW l s = countA b s := by
  intro s
  induction s with
  | nil => intro L _; rfl
  | cons hd rest ih =>
      intro L hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have h1 : countW l ((a, sp) :: rest)
          = (if a.eff = l then 1 else 0) + countW l rest := rfl
      have h2 : countA b ((a, sp) :: rest)
          = (if a = b then 1 else 0) + countA b rest := rfl
      rw [h1, h2, ih (LConf.nxt L a sp) hrest]
      congr 1
      by_cases he : a = b
      · rw [if_pos he, if_pos (by rw [he]; exact hu.2.1)]
      · by_cases heff : a.eff = l
        · exact absurd (hu.2.2 a hstep.1 heff) he
        · rw [if_neg heff, if_neg he]

/-- **Each destruction forces a rebuild.**  If `l` has a unique producer and does not hold at the
start of a legal run, then the run applies the producer at least once per destruction of `l`. -/
theorem consumption_forces_rebuild {T : Task V} {l : Lit V} {b : Action V}
    (hu : UniqueProducer T l b) {s : Script V} {L : LConf V} (hok : RunOk T L s)
    (hstart : ¬ L.holds l) : countC l L s ≤ countA b s := by
  rw [← countW_eq_countA_of_uniqueProducer hu s L hok]
  exact countC_le_countW hok hstart

/-- With a unique consumer, the steps that read `l` are exactly the applications of it. -/
theorem countP_le_countA_of_uniqueConsumer {T : Task V} {l : Lit V} {e : Action V}
    (hu : UniqueConsumer T l e) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → countP l s ≤ countA e s := by
  intro s
  induction s with
  | nil => intro L _; exact Nat.zero_le _
  | cons hd rest ih =>
      intro L hok
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      have h2 : countP l ((a, sp) :: rest)
          = (if a.pre = l then 1 else 0) + countP l rest := rfl
      have h3 : countA e ((a, sp) :: rest)
          = (if a = e then 1 else 0) + countA e rest := rfl
      rw [h2, h3]
      have hrec : countP l rest ≤ countA e rest := ih (LConf.nxt L a sp) hrest
      have hstep' : (if a.pre = l then 1 else 0) ≤ (if a = e then 1 else 0) := by
        by_cases he : a = e
        · rw [if_pos he, if_pos (by rw [he]; exact hu.2.1)]
        · by_cases hpre : a.pre = l
          · exact absurd (hu.2.2 a hstep.1 hpre) he
          · rw [if_neg hpre, if_neg he]
      omega

/-- **Each destruction also forces a consumer application.**  With a unique consumer, the
destructions of `l` number at most the applications of it. -/
theorem consumption_le_consumer {T : Task V} {l : Lit V} {e : Action V}
    (hu : UniqueConsumer T l e) {s : Script V} {L : LConf V} (hok : RunOk T L s) :
    countC l L s ≤ countA e s :=
  le_trans (countC_le_countP l s L hok) (countP_le_countA_of_uniqueConsumer hu s L hok)

/-! ### 7. The engine's two sources, certified

`engine.py`'s hub has exactly two emission sources, and BOTH are `UniqueProducer` +
`UniqueConsumer` instances -- which is the machine-checked form of "each emission consumes a
source and the source must be rebuilt".  The consumer of a source is its emission action, the
producer is `~h1 -> ...`: a source that holds can only leave the hub onto the (one-way) track,
and the only way to put it back is that one action.  No frozen literal is involved: both
sources have consumers, so in the sense of `Frozen` they are not locks at all.

The task below is `engine.py` with `L = 1` (`n = 6`): five hub variables `h0..h4 = 0..4`, the
track variable `c1 = 5`, total goal. -/

/-- The literal `(v, b)` on `Fin 6`. -/
def lit6 (v : Fin 6) (b : Bool) : Lit (Fin 6) := ⟨v, b⟩

/-- `engine.py` with a one-variable track (`n = 6`). -/
def engine1 : Task (Fin 6) where
  init := fun _ => false
  goal := {lit6 0 true, lit6 1 true, lit6 2 true, lit6 3 true, lit6 4 true, lit6 5 true}
  acts := { ⟨lit6 2 true, lit6 0 false⟩, ⟨lit6 1 true, lit6 4 true⟩,
            ⟨lit6 4 true, lit6 2 false⟩, ⟨lit6 3 true, lit6 4 false⟩,
            ⟨lit6 4 true, lit6 1 true⟩, ⟨lit6 0 false, lit6 4 false⟩,
            ⟨lit6 4 false, lit6 1 false⟩, ⟨lit6 2 false, lit6 4 true⟩,
            ⟨lit6 4 false, lit6 2 true⟩, ⟨lit6 2 true, lit6 3 true⟩,
            ⟨lit6 1 false, lit6 0 true⟩, ⟨lit6 1 false, lit6 3 false⟩,
            ⟨lit6 0 true, lit6 5 true⟩, ⟨lit6 3 false, lit6 5 false⟩ }

/-- `h0 = 1` has exactly one producer, `~h1 -> h0`. -/
theorem engine1_producer_plus :
    UniqueProducer engine1 (lit6 0 true) ⟨lit6 1 false, lit6 0 true⟩ :=
  uniqueProducer_of_filter (by decide) (by decide) (by decide)

/-- `h0 = 1` has exactly one consumer, its emission `h0 = 1 -> c1 = 1`. -/
theorem engine1_consumer_plus :
    UniqueConsumer engine1 (lit6 0 true) ⟨lit6 0 true, lit6 5 true⟩ :=
  uniqueConsumer_of_filter (by decide) (by decide) (by decide)

/-- `h3 = 0` has exactly one producer, `~h1 -> ~h3`. -/
theorem engine1_producer_minus :
    UniqueProducer engine1 (lit6 3 false) ⟨lit6 1 false, lit6 3 false⟩ :=
  uniqueProducer_of_filter (by decide) (by decide) (by decide)

/-- `h3 = 0` has exactly one consumer, its emission `h3 = 0 -> c1 = 0`. -/
theorem engine1_consumer_minus :
    UniqueConsumer engine1 (lit6 3 false) ⟨lit6 3 false, lit6 5 false⟩ :=
  uniqueConsumer_of_filter (by decide) (by decide) (by decide)

/-- **The engine's rebuild obligation, machine-checked.**  In every legal run of the engine hub
that does not start with `h0 = 1` in place, the number of steps destroying `h0 = 1` (each of
them an emission onto the track) is at most the number of applications of the single action
`~h1 -> h0` -- so every emitted `+` has to be rebuilt through `h1 = 0`. -/
theorem engine1_rebuild_plus {s : Script (Fin 6)} {L : LConf (Fin 6)} (hok : RunOk engine1 L s)
    (hstart : ¬ L.holds (lit6 0 true)) :
    countC (lit6 0 true) L s ≤ countA ⟨lit6 1 false, lit6 0 true⟩ s :=
  consumption_forces_rebuild engine1_producer_plus hok hstart

/-- The same for the `-` source `h3 = 0`: every emitted `-` is rebuilt through `h1 = 0`. -/
theorem engine1_rebuild_minus {s : Script (Fin 6)} {L : LConf (Fin 6)} (hok : RunOk engine1 L s)
    (hstart : ¬ L.holds (lit6 3 false)) :
    countC (lit6 3 false) L s ≤ countA ⟨lit6 1 false, lit6 3 false⟩ s :=
  consumption_forces_rebuild engine1_producer_minus hok hstart


/-! ### Audit -/

#print axioms M3Lock.established_only_by_own_eff
#print axioms M3Lock.broken_only_by_own_pre
#print axioms M3Lock.frozen_run
#print axioms M3Lock.frozen_step_label
#print axioms M3Lock.frozen_no_consumption
#print axioms M3Lock.frozen_one_writer
#print axioms M3Lock.countC_le_countW
#print axioms M3Lock.countC_lt_countW
#print axioms M3Lock.pinned_run
#print axioms M3Lock.full_only_flips
#print axioms M3Lock.consumption_forces_rebuild
#print axioms M3Lock.consumption_le_consumer
#print axioms M3Lock.engine1_rebuild_plus
#print axioms M3Lock.engine1_rebuild_minus

end M3Lock
end Strips11
