/-
The reverse (peel) form of the token game.

A token-game run is read *backwards*: from the goal configuration towards a configuration that
the initial state satisfies.  Read backwards a forward step becomes one of two moves:

* a **relocation** (reverse of a `MOVE`): the token on the action's effect literal is carried
  back along the action to its precondition literal -- the effect variable is vacated and the
  precondition literal occupied;
* a **deletion** (reverse of a `SPLIT`): the token on the effect literal is dropped, leaving the
  effect variable free (a hole) -- legal only when the action's precondition is still held.

The reversal is *exact*: `TGStep` and `RevStep` are interderivable with the two configurations
swapped, so runs reverse (`TGRun T P pi Pf` iff `RevRun T Pf pi.reverse P`) and the shortest
lengths agree.  The peel is therefore a second presentation of the same question: a plan of
length `m` exists iff a peel sequence of length `m` leads from the goal configuration down to a
configuration that the initial state satisfies.
-/
import Strips11.Residual

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Reverse

variable {V : Type u} [DecidableEq V]

/-! ### Elementary facts about `Cfg.set` and `Cfg.clear` -/

/-- Setting a literal that already holds changes nothing. -/
theorem Cfg.set_eq_self {P : Cfg V} {l : Lit V} (h : P.holds l) : P.set l = P := by
  funext v
  by_cases hv : v = l.var
  · subst hv
    rw [Cfg.set_apply_same]
    exact h.symm
  · rw [Cfg.set_apply_of_ne _ _ hv]

/-- Clearing a free variable changes nothing. -/
theorem Cfg.clear_eq_self {P : Cfg V} {v : V} (h : P v = none) : P.clear v = P := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Cfg.clear_apply_same]
    exact h.symm
  · rw [Cfg.clear_apply_of_ne _ hw]

/-- Clearing a variable after setting it leaves the value cleared. -/
theorem Cfg.clear_set_same (P : Cfg V) (l : Lit V) : (P.set l).clear l.var = P.clear l.var := by
  funext w
  by_cases hw : w = l.var
  · subst hw
    rw [Cfg.clear_apply_same, Cfg.clear_apply_same]
  · rw [Cfg.clear_apply_of_ne _ hw, Cfg.set_apply_of_ne _ _ hw, Cfg.clear_apply_of_ne _ hw]

/-- Clearing then re-setting the same literal is the identity. -/
theorem Cfg.clear_set_self {P : Cfg V} {l : Lit V} (h : P.holds l) : (P.clear l.var).set l = P := by
  funext w
  by_cases hw : w = l.var
  · subst hw
    rw [Cfg.set_apply_same]
    exact h.symm
  · rw [Cfg.set_apply_of_ne _ _ hw, Cfg.clear_apply_of_ne _ hw]

/-- The hop that inverts a forward `MOVE`: from the configuration *after* a move, clear the
effect variable and re-set the precondition literal, and the configuration *before* the move
returns. -/
theorem hop_back {P : Cfg V} {a : Action V} (hp : P.holds a.pre)
    (hfree : a.pre.var = a.eff.var ∨ P a.eff.var = none) :
    P = (((P.clear a.pre.var).set a.eff).clear a.eff.var).set a.pre := by
  funext w
  by_cases h1 : w = a.pre.var
  · subst h1
    simp [Cfg.set, hp]
  · by_cases h2 : w = a.eff.var
    · subst h2
      have hPn : P a.eff.var = none := by
        rcases hfree with h | h
        · exact absurd h.symm h1
        · exact h
      simp [Cfg.set, Cfg.clear, hPn, h1]
    · simp [Cfg.set, Cfg.clear, h1, h2]

/-- The hop the other way: from the configuration *before* a move, clear the effect variable and
re-set the precondition literal, and the configuration after the move returns.  This is the hop
that inverts a relocation. -/
theorem hop_fwd {Q : Cfg V} {a : Action V} (he : Q.holds a.eff)
    (hfree : a.pre.var = a.eff.var ∨ Q a.pre.var = none) :
    (((Q.clear a.eff.var).set a.pre).clear a.pre.var).set a.eff = Q := by
  funext w
  by_cases h1 : w = a.eff.var
  · subst h1
    simp [Cfg.set, he]
  · by_cases h2 : w = a.pre.var
    · subst h2
      have hQn : Q a.pre.var = none := by
        rcases hfree with h | h
        · exact absurd h h1
        · exact h
      simp [Cfg.set, Cfg.clear, hQn, h1]
    · simp [Cfg.set, Cfg.clear, h1, h2]

/-! ### Relocation, deletion, and the reverse step -/

/-- One reverse token-game step: from `Q` back to `P` using the action `a`.

* `relocate`: the token on `a.eff` walks back to `a.pre` (reverse of a `MOVE`).  The forward
  move's slot condition reappears as `a.pre.var = a.eff.var ∨ Q a.pre.var = none`: when the
  forward step changed variable, the precondition's variable was vacated and is free in `Q`.
* `delete`: the token on `a.eff` is dropped (reverse of a `SPLIT`).  This is the only step that
  lowers the token count, and it needs the action's precondition to be held. -/
inductive RevStep (T : Task V) : Cfg V → Action V → Cfg V → Prop
  | relocate {P Q : Cfg V} {a : Action V} (ha : a ∈ T.acts) (he : Q.holds a.eff)
      (hfree : a.pre.var = a.eff.var ∨ Q a.pre.var = none)
      (hP : P = (Q.clear a.eff.var).set a.pre) : RevStep T Q a P
  | delete {P Q : Cfg V} {a : Action V} (ha : a ∈ T.acts) (he : Q.holds a.eff)
      (hne : a.pre.var ≠ a.eff.var) (hp : Q.holds a.pre)
      (hP : P = Q.clear a.eff.var) : RevStep T Q a P

/-- **The reverse step is the forward step read backwards.** -/
theorem tgStep_iff_revStep {T : Task V} {P Q : Cfg V} {a : Action V} :
    TGStep T P a Q ↔ RevStep T Q a P := by
  constructor
  · intro h
    cases h with
    | move ha hp hfree hQ =>
        have heff : Q.holds a.eff := by
          rw [hQ]
          exact Cfg.holds_set _ _
        refine RevStep.relocate ha heff ?_ ?_
        rcases hfree with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          have hne : a.pre.var ≠ a.eff.var := by
            intro hh
            have h1 : P a.pre.var = some a.pre.val := hp
            rw [hh] at h1
            rw [h] at h1
            exact absurd h1 (by simp)
          rw [hQ, Cfg.set_apply_of_ne _ _ hne, Cfg.clear_apply_same]
        · rw [hQ]
          exact hop_back hp hfree
    | split ha hp hfree hQ =>
        have heff : Q.holds a.eff := by
          rw [hQ]
          exact Cfg.holds_set _ _
        have hne : a.pre.var ≠ a.eff.var := by
          intro h
          have h1 : P a.pre.var = some a.pre.val := hp
          rw [h] at h1
          rw [hfree] at h1
          exact absurd h1 (by simp)
        have hpre : Q.holds a.pre := by
          show Q a.pre.var = some a.pre.val
          rw [hQ, Cfg.set_apply_of_ne _ _ hne]
          exact hp
        refine RevStep.delete ha heff hne hpre ?_
        rw [hQ, Cfg.clear_set_same, Cfg.clear_eq_self hfree]
  · intro h
    cases h with
    | relocate ha he hfree hP =>
        have hpre : P.holds a.pre := by
          show P a.pre.var = some a.pre.val
          rw [hP]
          exact Cfg.set_apply_same _ _
        refine TGStep.move ha hpre ?_ ?_
        · rcases hfree with h | h
          · exact Or.inl h
          · refine Or.inr ?_
            have hne : a.pre.var ≠ a.eff.var := by
              intro hh
              have h1 : Q a.pre.var = some a.eff.val := by
                rw [hh]
                exact he
              rw [h1] at h
              exact absurd h (by simp)
            rw [hP, Cfg.set_apply_of_ne _ _ (Ne.symm hne), Cfg.clear_apply_same]
        · rw [hP]
          exact (hop_fwd he hfree).symm
    | delete ha he hne hp hP =>
        have hpre : P.holds a.pre := by
          show P a.pre.var = some a.pre.val
          rw [hP, Cfg.clear_apply_of_ne _ hne]
          exact hp
        have hfree : P a.eff.var = none := by
          rw [hP]
          exact Cfg.clear_apply_same _ _
        refine TGStep.split ha hpre hfree ?_
        rw [hP, Cfg.clear_set_self he]

/-! ### Reversed runs -/

/-- A reverse run: a peel sequence. -/
inductive RevRun (T : Task V) : Cfg V → List (Action V) → Cfg V → Prop
  | nil (P : Cfg V) : RevRun T P [] P
  | cons {P Q R : Cfg V} {a : Action V} {π : List (Action V)}
      (h : RevStep T P a Q) (r : RevRun T Q π R) : RevRun T P (a :: π) R

/-- Peels compose. -/
theorem revRun_append {T : Task V} {P Q R : Cfg V} {π σ : List (Action V)}
    (h₁ : RevRun T P π Q) (h₂ : RevRun T Q σ R) : RevRun T P (π ++ σ) R := by
  induction h₁ with
  | nil _ => exact h₂
  | cons h _ ih => exact RevRun.cons h (ih h₂)

/-- A forward run extended by one step at the end. -/
theorem tgRun_snoc {T : Task V} :
    ∀ {P Pf : Cfg V} {π : List (Action V)}, TGRun T P π Pf →
      ∀ {a : Action V} {R : Cfg V}, TGStep T Pf a R → TGRun T P (π ++ [a]) R := by
  intro P Pf π h
  induction h with
  | nil P =>
      intro a R hs
      exact TGRun.cons hs (TGRun.nil R)
  | cons hstep hrest ih =>
      intro a R hs
      exact TGRun.cons hstep (ih hs)

/-- **Runs reverse.**  A token-game run from `P` to `Pf` over `π` is a peel from `Pf` to `P`
over the reversed action list. -/
theorem revRun_reverse {T : Task V} :
    ∀ {P Pf : Cfg V} {π : List (Action V)}, TGRun T P π Pf → RevRun T Pf π.reverse P := by
  intro P Pf π h
  induction h with
  | nil P => exact RevRun.nil P
  | @cons P Q Pf a π hstep hrest ih =>
      rw [List.reverse_cons]
      exact revRun_append ih (RevRun.cons ((tgStep_iff_revStep).1 hstep) (RevRun.nil P))

/-- **Peels un-reverse.** -/
theorem tgRun_reverse {T : Task V} :
    ∀ {P Pf : Cfg V} {π : List (Action V)}, RevRun T P π Pf → TGRun T Pf π.reverse P := by
  intro P Pf π h
  induction h with
  | nil P => exact TGRun.nil P
  | @cons P Q R a π hstep hrest ih =>
      rw [List.reverse_cons]
      exact tgRun_snoc ih ((tgStep_iff_revStep).2 hstep)

/-! ### Token counts

The peel starts at the goal configuration, so the token count along a peel is bounded by
`|goal|`: every deletion opens one hole and nothing ever closes one. -/

section Count

variable [Fintype V]

/-- The variables that carry a token. -/
def tokens (P : Cfg V) : Finset V := Finset.univ.filter (fun v => P v ≠ none)

theorem mem_tokens {P : Cfg V} {v : V} : v ∈ tokens P ↔ P v ≠ none := by
  simp [tokens]

theorem tokens_set (P : Cfg V) (l : Lit V) : tokens (P.set l) = insert l.var (tokens P) := by
  ext w
  rw [mem_tokens, Finset.mem_insert, mem_tokens]
  by_cases hw : w = l.var
  · subst hw
    simp [Cfg.set_apply_same]
  · rw [Cfg.set_apply_of_ne _ _ hw]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd h hw
      · exact h

theorem tokens_clear (P : Cfg V) (v : V) : tokens (P.clear v) = (tokens P).erase v := by
  ext w
  rw [mem_tokens, Finset.mem_erase, mem_tokens]
  by_cases hw : w = v
  · subst hw
    simp [Cfg.clear_apply_same]
  · rw [Cfg.clear_apply_of_ne _ hw]
    simp [hw]

/-- A move keeps the token count. -/
theorem tokens_move_card {P : Cfg V} {a : Action V} (hp : P.holds a.pre)
    (hfree : a.pre.var = a.eff.var ∨ P a.eff.var = none) :
    (tokens ((P.clear a.pre.var).set a.eff)).card = (tokens P).card := by
  have hmem : a.pre.var ∈ tokens P := by
    rw [mem_tokens, show P a.pre.var = some a.pre.val from hp]
    simp
  rw [tokens_set, tokens_clear]
  rcases hfree with hsame | hfree
  · rw [← hsame, Finset.insert_erase hmem]
  · have hnotmem : a.eff.var ∉ tokens P := by
      rw [mem_tokens, hfree]
      simp
    have hnotmem' : a.eff.var ∉ (tokens P).erase a.pre.var :=
      fun h => hnotmem (Finset.mem_of_mem_erase h)
    have hpos : 0 < (tokens P).card := Finset.card_pos.2 ⟨a.pre.var, hmem⟩
    rw [Finset.card_insert_of_notMem hnotmem', Finset.card_erase_of_mem hmem]
    omega

/-- A split adds exactly one token. -/
theorem tokens_split_card {P : Cfg V} {a : Action V} (hfree : P a.eff.var = none) :
    (tokens (P.set a.eff)).card = (tokens P).card + 1 := by
  rw [tokens_set]
  have hnotmem : a.eff.var ∉ tokens P := by
    rw [mem_tokens, hfree]
    simp
  rw [Finset.card_insert_of_notMem hnotmem]

/-- The token count never decreases along a token-game step. -/
theorem tokens_card_tgStep {T : Task V} {P Q : Cfg V} {a : Action V} (h : TGStep T P a Q) :
    (tokens P).card ≤ (tokens Q).card := by
  cases h with
  | move ha hp hfree hQ => rw [hQ, tokens_move_card hp hfree]
  | split ha hp hfree hQ => rw [hQ, tokens_split_card hfree]; omega

/-- A step adds at most one token. -/
theorem tokens_card_tgStep_succ {T : Task V} {P Q : Cfg V} {a : Action V}
    (h : TGStep T P a Q) : (tokens Q).card ≤ (tokens P).card + 1 := by
  cases h with
  | move ha hp hfree hQ => rw [hQ, tokens_move_card hp hfree]; omega
  | split ha hp hfree hQ => rw [hQ, tokens_split_card hfree]

theorem tokens_card_run_mono {T : Task V} :
    ∀ {P Q : Cfg V} {π : List (Action V)}, TGRun T P π Q → (tokens P).card ≤ (tokens Q).card := by
  intro P Q π h
  induction h with
  | nil P => exact le_rfl
  | cons hstep hrest ih => exact le_trans (tokens_card_tgStep hstep) ih

theorem tokens_card_run_le {T : Task V} :
    ∀ {P Q : Cfg V} {π : List (Action V)}, TGRun T P π Q →
      (tokens Q).card ≤ (tokens P).card + π.length := by
  intro P Q π h
  induction h with
  | nil P => simp
  | cons hstep hrest ih =>
      have h1 := tokens_card_tgStep_succ hstep
      simp only [List.length_cons]
      omega

/-- Along a peel the token count is non-increasing. -/
theorem tokens_card_revRun_le {T : Task V} {P Q : Cfg V} {π : List (Action V)}
    (h : RevRun T P π Q) : (tokens Q).card ≤ (tokens P).card := by
  have := tokens_card_run_mono (tgRun_reverse h)
  simpa using this

/-- The goal configuration carries exactly the goal variables. -/
theorem tokens_goalCfg (T : Task (Fin n)) :
    tokens (goalCfg T) = T.goal.image Lit.var := by
  ext v
  rw [mem_tokens, Finset.mem_image]
  constructor
  · intro h
    by_cases h1 : (⟨v, true⟩ : Lit (Fin n)) ∈ T.goal
    · exact ⟨⟨v, true⟩, h1, rfl⟩
    · by_cases h2 : (⟨v, false⟩ : Lit (Fin n)) ∈ T.goal
      · exact ⟨⟨v, false⟩, h2, rfl⟩
      · exfalso
        apply h
        simp only [goalCfg, if_neg h1, if_neg h2]
  · rintro ⟨l, hl, hlv⟩
    subst hlv
    obtain ⟨w, b⟩ := l
    cases b
    · simp only [goalCfg]
      by_cases h : (⟨w, true⟩ : Lit (Fin n)) ∈ T.goal
      · simp [h]
      · simp [h, hl]
    · simp only [goalCfg]
      by_cases h : (⟨w, true⟩ : Lit (Fin n)) ∈ T.goal
      · simp [h]
      · exact absurd hl h

/-- A consistent goal set gives a goal configuration with `|goal|` tokens. -/
theorem tokens_card_goalCfg {T : Task (Fin n)}
    (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') :
    (tokens (goalCfg T)).card = T.goal.card := by
  rw [tokens_goalCfg]
  exact Finset.card_image_of_injOn (fun x hx y hy h => hc x hx y hy h)

end Count

/-! ### The peel form of plan length -/

variable {n : ℕ}

/-- The per-literal form of goal consistency as `goalCfg` needs it. -/
theorem goal_consistent_of_lit {T : Task (Fin n)}
    (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') :
    ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b' := by
  intro v b b' h1 h2
  exact congrArg Lit.val (hc ⟨v, b⟩ h1 ⟨v, b'⟩ h2 rfl)

/-- Two configurations that both realise a consistent goal set are equal. -/
theorem eq_of_isGoal {T : Task (Fin n)}
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b')
    {Pf : Cfg (Fin n)} (h : IsGoal T Pf) : Pf = goalCfg T := by
  funext v
  cases hb : Pf v with
  | none =>
      cases hg : goalCfg T v with
      | none => rfl
      | some b =>
          have hmem : (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal := (goalCfg_spec T hc v b).1 hg
          have hcontra : Pf v = some b := (h v b).2 hmem
          rw [hb] at hcontra
          exact absurd hcontra (by simp)
  | some b =>
      have hmem : (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal := (h v b).1 hb
      exact ((goalCfg_spec T hc v b).2 hmem).symm

/-- **The peel form.**  A plan of length at most `m` exists iff a peel sequence of length at
most `m` leads from *some* configuration realising the goal down to a configuration that the
initial state agrees with. -/
theorem exists_plan_le_iff_exists_peel_le (T : Task (Fin n)) (m : ℕ) :
    (∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ m) ↔
      ∃ (π : List (Action (Fin n))) (P₀ Pf : Cfg (Fin n)),
        P₀.agrees T.init ∧ RevRun T Pf π P₀ ∧ IsGoal T Pf ∧ π.length ≤ m := by
  rw [exists_plan_le_iff_exists_run_le T m]
  constructor
  · rintro ⟨π, P₀, Pf, hag, hrun, hgoal, hlen⟩
    exact ⟨π.reverse, P₀, Pf, hag, revRun_reverse hrun, hgoal, by simpa using hlen⟩
  · rintro ⟨π, P₀, Pf, hag, hrev, hgoal, hlen⟩
    exact ⟨π.reverse, P₀, Pf, hag, tgRun_reverse hrev, hgoal, by simpa using hlen⟩

/-- **The peel from the goal configuration.**  A plan of length at most `m` exists iff a peel of
length at most `m` starts at the goal configuration, ends at a configuration below the initial
state, and along it at most `|goal|` variables ever carry a token. -/
theorem exists_plan_le_iff_exists_peel_from_goal (T : Task (Fin n))
    (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') (m : ℕ) :
    (∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ m) ↔
      ∃ (π : List (Action (Fin n))) (P₀ : Cfg (Fin n)),
        P₀.agrees T.init ∧ RevRun T (goalCfg T) π P₀ ∧
          (tokens P₀).card ≤ T.goal.card ∧ π.length ≤ m := by
  constructor
  · rintro ⟨π, hπ, hlen⟩
    obtain ⟨σ, P₀, Pf, hag, hrev, hgoal, hlen'⟩ :=
      (exists_plan_le_iff_exists_peel_le T m).1 ⟨π, hπ, hlen⟩
    have hPf : Pf = goalCfg T := eq_of_isGoal (goal_consistent_of_lit hc) hgoal
    subst hPf
    refine ⟨σ, P₀, hag, hrev, ?_, hlen'⟩
    calc (tokens P₀).card ≤ (tokens (goalCfg T)).card := tokens_card_revRun_le hrev
      _ = T.goal.card := tokens_card_goalCfg hc
  · rintro ⟨π, P₀, hag, hrev, _hcard, hlen⟩
    exact (exists_plan_le_iff_exists_peel_le T m).2
      ⟨π, P₀, goalCfg T, hag, hrev, isGoal_goalCfg T (goal_consistent_of_lit hc), hlen⟩

/-- A shortest plan is a shortest peel from the goal configuration. -/
theorem exists_peel_of_minLen {T : Task (Fin n)} (hT : T.Solvable) :
    ∃ (π : List (Action (Fin n))) (P₀ : Cfg (Fin n)),
      RevRun T (goalCfg T) π P₀ ∧ P₀.agrees T.init ∧ π.length = Witness.minLen T := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
  obtain ⟨hv, hgoal⟩ := hπ
  obtain ⟨σ, P₀, hag, hrun, hle⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
  have hgoalCfg : IsGoal T (goalCfg T) := isGoal_goalCfg T (Task.goal_consistent hgoal)
  have hplan : Witness.minLen T ≤ σ.length :=
    Witness.minLen_le (solves_of_tgRun hag hrun hgoalCfg)
  refine ⟨σ.reverse, P₀, revRun_reverse hrun, hag, ?_⟩
  simp only [List.length_reverse]
  omega

/-! ### The open question in peel form -/

open Witness in
/-- **The peel hypothesis.**  Some quadratic bound holds for peels that start at the goal
configuration: every solvable task is peeled down to the initial state in at most `C * n^2`
steps, never holding more than `|goal|` tokens.  This is the peel-vocabulary form of the
small-solution hypothesis. -/
def PeelBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ (π : List (Action (Fin n))) (P₀ : Cfg (Fin n)),
      P₀.agrees T.init ∧ RevRun T (goalCfg T) π P₀ ∧
        (tokens P₀).card ≤ T.goal.card ∧ π.length ≤ C * n ^ 2

open Witness in
/-- A quadratic bound on peels from the goal configuration bounds plan length. -/
theorem polyPlans_of_peelBound {C : ℕ} (h : PeelBound C) : Witness.PolyPlans := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · intro n T hT
    obtain ⟨π, P₀, hag, hrev, _hcard, hlen⟩ := h n T hT
    obtain ⟨ρ, hρ⟩ := hT
    have hcons : ∀ (v : Fin n) (b b' : Bool),
        (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b' :=
      Task.goal_consistent hρ.2
    obtain ⟨σ, hσ, hσlen⟩ := (exists_plan_le_iff_exists_peel_le T (C * n ^ 2)).2
      ⟨π, P₀, goalCfg T, hag, hrev, isGoal_goalCfg T hcons, hlen⟩
    refine ⟨σ, hσ, ?_⟩
    have h1 : C * n * n = C * n ^ 2 := by ring
    show σ.length ≤ C * n * n
    rw [h1]
    exact hσlen

open Witness in
/-- **The peel form of the residual implies NP membership.** -/
theorem inNP_of_peelBound {C : ℕ} (h : PeelBound C) :
    Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  Witness.inNP_of_polyPlans (polyPlans_of_peelBound h)

/-! ### Axiom check -/

#print axioms tgStep_iff_revStep
#print axioms revRun_reverse
#print axioms tgRun_reverse
#print axioms exists_plan_le_iff_exists_peel_le
#print axioms exists_plan_le_iff_exists_peel_from_goal
#print axioms exists_peel_of_minLen
#print axioms Reverse.polyPlans_of_peelBound
#print axioms Reverse.inNP_of_peelBound

/-! ### The first step out of a full goal

If the goal is total, the goal configuration occupies every variable, so the first peel step
(the *last* step of the plan, read backwards) cannot relocate into a free variable: it is a
deletion or a self-flip.  This is the peel form of "the last step of a full-goal run is a split
or a self-flip". -/
theorem revStep_total {T : Task V} {P Q : Cfg V} {a : Action V} (h : RevStep T Q a P)
    (hfull : ∀ v : V, Q v ≠ none) :
    a.pre.var = a.eff.var ∨ P = Q.clear a.eff.var := by
  cases h with
  | relocate ha he hfree hP =>
      rcases hfree with h | h
      · exact Or.inl h
      · exact absurd h (hfull a.pre.var)
  | delete ha he hne hp hP => exact Or.inr hP

section TokensReloc

variable [Fintype V]

/-- A relocation keeps the token count: in the reverse direction the token on the effect
literal is put back on the precondition literal, and the precondition's variable is free. -/
theorem tokens_reloc_card {G : Cfg V} {a : Action V} (he : G.holds a.eff)
    (hfree : a.pre.var = a.eff.var ∨ G a.pre.var = none) :
    (tokens ((G.clear a.eff.var).set a.pre)).card = (tokens G).card := by
  have hpre : ((G.clear a.eff.var).set a.pre).holds a.pre := Cfg.holds_set _ _
  have hfree' : a.pre.var = a.eff.var ∨ ((G.clear a.eff.var).set a.pre) a.eff.var = none := by
    rcases hfree with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hne : a.pre.var ≠ a.eff.var := by
        intro hh
        have h1 : G a.eff.var = some a.eff.val := he
        rw [← hh] at h1
        rw [h] at h1
        exact absurd h1 (by simp)
      rw [Cfg.set_apply_of_ne _ _ (Ne.symm hne), Cfg.clear_apply_same]
  have h := tokens_move_card (P := (G.clear a.eff.var).set a.pre) (a := a) hpre hfree'
  rw [hop_fwd he hfree] at h
  exact h.symm

end TokensReloc

/-! ### Peels as data: deletions versus relocations

To count step kinds a peel has to be data rather than a proposition.  The two constructors
below are the two reverse steps; the token count drops by one at a `del` and is preserved at a
`reloc`.  Hence a peel starting at the goal configuration satisfies

    length = deletions + relocations,      deletions = |goal| - #tokens(end),

so the only part of the length not already bounded by `|goal|` is the relocation count. -/

/-- A peel sequence, as data.  It starts at the goal side (`G`) and walks down to the initial
side; `del` is a reverse split, `reloc` a reverse move. -/
inductive Peel (T : Task V) : Cfg V → List (Action V) → Cfg V → Type u
  | nil (G : Cfg V) : Peel T G [] G
  | del (G M R : Cfg V) (a : Action V) (π : List (Action V))
      (ha : a ∈ T.acts) (he : G.holds a.eff) (hne : a.pre.var ≠ a.eff.var)
      (hp : G.holds a.pre) (hM : M = G.clear a.eff.var) (r : Peel T M π R) :
      Peel T G (a :: π) R
  | reloc (G M R : Cfg V) (a : Action V) (π : List (Action V))
      (ha : a ∈ T.acts) (he : G.holds a.eff)
      (hfree : a.pre.var = a.eff.var ∨ G a.pre.var = none)
      (hM : M = (G.clear a.eff.var).set a.pre) (r : Peel T M π R) :
      Peel T G (a :: π) R

namespace Peel

/-- Forget the step kinds. -/
theorem toRevRun {T : Task V} : {G M : Cfg V} → {π : List (Action V)} → Peel T G π M → RevRun T G π M
  | _, _, _, .nil _ => RevRun.nil _
  | _, _, _, .del G _M R a π ha he hne hp hM r =>
      RevRun.cons (RevStep.delete ha he hne hp hM) r.toRevRun
  | _, _, _, .reloc G _M R a π ha he hfree hM r =>
      RevRun.cons (RevStep.relocate ha he hfree hM) r.toRevRun

/-- The number of deletions in a peel. -/
def delCount {T : Task V} : {G M : Cfg V} → {π : List (Action V)} → Peel T G π M → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .del G _M R a π ha he hne hp hM r => r.delCount + 1
  | _, _, _, .reloc G _M R a π ha he hfree hM r => r.delCount

/-- The number of relocations in a peel. -/
def relocCount {T : Task V} : {G M : Cfg V} → {π : List (Action V)} → Peel T G π M → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .del G _M R a π ha he hne hp hM r => r.relocCount
  | _, _, _, .reloc G _M R a π ha he hfree hM r => r.relocCount + 1

/-- Every step is a deletion or a relocation. -/
theorem length_eq {T : Task V} : ∀ {G M : Cfg V} {π : List (Action V)} (ρ : Peel T G π M),
    π.length = ρ.delCount + ρ.relocCount
  | _, _, _, .nil _ => rfl
  | _, _, _, .del G _M R a π ha he hne hp hM r => by
      have ih := length_eq r
      simp only [List.length_cons, delCount, relocCount]
      omega
  | _, _, _, .reloc G _M R a π ha he hfree hM r => by
      have ih := length_eq r
      simp only [List.length_cons, delCount, relocCount]
      omega

section Counts

variable [Fintype V]

/-- **Deletions are exactly the token deficit**: along a peel the token count keeps its value
at a relocation and drops by one at a deletion. -/
theorem card_add_delCount {T : Task V} :
    ∀ {G M : Cfg V} {π : List (Action V)} (ρ : Peel T G π M),
      (tokens M).card + ρ.delCount = (tokens G).card
  | _, _, _, .nil _ => by simp [delCount]
  | _, _, _, .del G M R a π ha he hne hp hM r => by
      have hr : (tokens R).card + r.delCount = (tokens M).card := card_add_delCount r
      have hMeq : (tokens M).card = (tokens (G.clear a.eff.var)).card := by rw [hM]
      have hmem : a.eff.var ∈ tokens G := by
        rw [mem_tokens, show G a.eff.var = some a.eff.val from he]
        simp
      have hclear : (tokens (G.clear a.eff.var)).card + 1 = (tokens G).card := by
        rw [tokens_clear, Finset.card_erase_of_mem hmem]
        have hpos : 0 < (tokens G).card := Finset.card_pos.2 ⟨a.eff.var, hmem⟩
        omega
      simp only [delCount]
      omega
  | _, _, _, .reloc G M R a π ha he hfree hM r => by
      have hr : (tokens R).card + r.delCount = (tokens M).card := card_add_delCount r
      have hMeq : (tokens M).card = (tokens ((G.clear a.eff.var).set a.pre)).card := by rw [hM]
      have hmove : (tokens ((G.clear a.eff.var).set a.pre)).card = (tokens G).card :=
        tokens_reloc_card he hfree
      simp only [delCount]
      omega

end Counts

end Peel

open Peel in
/-- **The accounting identity for peels.**  A peel from the goal configuration to `P₀` has
`|goal| - #tokens(P₀)` deletions and all its other steps are relocations, so

    length = (|goal| - #tokens(P₀)) + relocations. -/
theorem peel_length_eq {T : Task (Fin n)} {π : List (Action (Fin n))} {P₀ : Cfg (Fin n)}
    (ρ : Peel T (goalCfg T) π P₀)
    (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') :
    π.length = (T.goal.card - (tokens P₀).card) + ρ.relocCount := by
  have h1 : π.length = ρ.delCount + ρ.relocCount := Peel.length_eq ρ
  have h2 : (tokens P₀).card + ρ.delCount = T.goal.card := by
    have h3 := Peel.card_add_delCount ρ
    rwa [tokens_card_goalCfg hc] at h3
  omega

open Peel in
/-- A peel from the goal configuration with `M` relocations produces a plan of length at most
`n + M`. -/
theorem exists_plan_le_of_peel {T : Task (Fin n)} {π : List (Action (Fin n))} {P₀ : Cfg (Fin n)}
    (ρ : Peel T (goalCfg T) π P₀) (hag : P₀.agrees T.init)
    (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') (M : ℕ)
    (hM : ρ.relocCount ≤ M) :
    ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length ≤ n + M := by
  have hpeel : RevRun T (goalCfg T) π P₀ := Peel.toRevRun ρ
  have hlen : π.length = (T.goal.card - (tokens P₀).card) + ρ.relocCount :=
    peel_length_eq ρ hc
  have hgoal : IsGoal T (goalCfg T) := isGoal_goalCfg T (goal_consistent_of_lit hc)
  refine ⟨π.reverse, solves_of_tgRun hag (tgRun_reverse hpeel) hgoal, ?_⟩
  simp only [List.length_reverse]
  have hcard : T.goal.card ≤ n :=
    Witness.goal_card_le_of_consistent T hc
  omega

open Peel in
/-- **The relocation bound.**  Every solvable task can be peeled from its goal configuration
with at most `C * n` relocations.  By the accounting identity this is the only part of the peel
length that is not already bounded by `|goal|`. -/
def PeelRelocBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ (π : List (Action (Fin n))) (P₀ : Cfg (Fin n)) (ρ : Peel T (goalCfg T) π P₀),
      P₀.agrees T.init ∧ ρ.relocCount ≤ C * n

/-- Goal consistency in the per-literal form, from one satisfying state. -/
theorem lit_consistent_of_state {T : Task (Fin n)} {s : State (Fin n)}
    (hs : ∀ l ∈ T.goal, s.Sat l) :
    ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
  intro l hl l' hl' h
  have h1 : s l.var = l.val := hs l hl
  have h2 : s l'.var = l'.val := hs l' hl'
  rw [← h] at h2
  rw [h1] at h2
  cases l; cases l'
  simp_all

open Peel in
/-- A peel with no relocations produces a plan no longer than `|goal|`. -/
theorem plan_length_le_goal_card_of_no_reloc {T : Task (Fin n)}
    {π : List (Action (Fin n))} {P₀ : Cfg (Fin n)} (ρ : Peel T (goalCfg T) π P₀)
    (hag : P₀.agrees T.init)
    (hc : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') (h0 : ρ.relocCount = 0) :
    ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length ≤ n := by
  obtain ⟨σ, hσ, hlen⟩ := exists_plan_le_of_peel ρ hag hc 0 (by omega)
  exact ⟨σ, hσ, by omega⟩

open Peel in
/-- **A linear relocation bound gives a linear plan bound.**  The peel's deletions are bounded
by `|goal|`, so only its relocations can be numerous: `C * n` relocations give plans of length
at most `(C + 1) * n`. -/
theorem plan_bound_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) :
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length ≤ (C + 1) * n := by
  intro n T hT
  obtain ⟨π, P₀, ρ, hag, hM⟩ := h n T hT
  obtain ⟨τ, hτ⟩ := hT
  have hc := lit_consistent_of_state hτ.2
  obtain ⟨σ, hσ, hlen⟩ := exists_plan_le_of_peel ρ hag hc (C * n) hM
  refine ⟨σ, hσ, ?_⟩
  have h1 : n + C * n = (C + 1) * n := by ring
  omega

open Peel in
/-- **The relocation bound gives polynomial plans, hence NP membership.** -/
theorem polyPlans_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) : Witness.PolyPlans := by
  refine ⟨fun m => (C + 1) * (m + 1), ⟨C + 1, 1, fun m => by rw [pow_one]⟩, ?_⟩
  intro n T hT
  obtain ⟨σ, hσ, hlen⟩ := plan_bound_of_peelRelocBound h n T hT
  refine ⟨σ, hσ, ?_⟩
  have h1 : n ≤ n + 1 := Nat.le_succ n
  calc σ.length ≤ (C + 1) * n := hlen
    _ ≤ (C + 1) * (n + 1) := Nat.mul_le_mul_left (C + 1) h1

open Peel in
/-- **The relocation bound implies NP membership.** -/
theorem inNP_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) :
    Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  Witness.inNP_of_polyPlans (polyPlans_of_peelRelocBound h)

#print axioms revStep_total
#print axioms tokens_reloc_card
#print axioms Peel.length_eq
#print axioms Peel.card_add_delCount
#print axioms peel_length_eq
#print axioms exists_plan_le_of_peel
#print axioms Reverse.plan_length_le_goal_card_of_no_reloc
#print axioms Reverse.plan_bound_of_peelRelocBound
#print axioms Reverse.polyPlans_of_peelRelocBound
#print axioms Reverse.inNP_of_peelRelocBound

/-! ### From plans to peels, as data

Peels are produced from plans, not merely from token-game runs: the regression of the goal
configuration through a plan is exactly a peel, so a plan of length `L` gives a peel of length
at most `L`.  Together with the accounting identity this identifies the open question with the
relocation count. -/

section PlanPeel

/-- Validity splits over a concatenation. -/
theorem valid_append {T : Task V} {s : State V} :
    ∀ {π₁ π₂ : List (Action V)}, T.Valid s (π₁ ++ π₂) →
      T.Valid s π₁ ∧ T.Valid (run s π₁) π₂
  | [], π₂, h => ⟨trivial, h⟩
  | a :: t, π₂, h => by
      obtain ⟨ha, hp, hrest⟩ := h
      have ih := valid_append (π₁ := t) hrest
      exact ⟨⟨ha, hp, ih.1⟩, ih.2⟩

/-- `run` splits over a concatenation. -/
theorem run_append (s : State V) (π₁ π₂ : List (Action V)) :
    run s (π₁ ++ π₂) = run (run s π₁) π₂ := by
  induction π₁ generalizing s with
  | nil => rfl
  | cons a t ih => exact ih (step s a)

/-- Peels concatenate. -/
theorem Peel.append {T : Task V} {G R' : Cfg V} {π₁ π₂ : List (Action V)} {M : Cfg V}
    (h₁ : Peel T G π₁ M) (h₂ : Peel T M π₂ R') : Nonempty (Peel T G (π₁ ++ π₂) R') := by
  induction h₁ with
  | nil G => exact ⟨h₂⟩
  | del G M' R a π ha he hne hp hM r ih =>
      obtain ⟨h⟩ := ih h₂
      exact ⟨Peel.del G M' R' a (π ++ π₂) ha he hne hp hM h⟩
  | reloc G M' R a π ha he hfree hM r ih =>
      obtain ⟨h⟩ := ih h₂
      exact ⟨Peel.reloc G M' R' a (π ++ π₂) ha he hfree hM h⟩

/-- A relocation lands on a configuration that agrees with the state before the action. -/
theorem agrees_reloc {R : Cfg V} {s : State V} {a : Action V} (hR : R.agrees (step s a))
    (hp : s.Sat a.pre) (hfree : a.pre.var = a.eff.var ∨ R a.pre.var = none) :
    ((R.clear a.eff.var).set a.pre).agrees s := by
  intro v b hv
  by_cases hvp : v = a.pre.var
  · subst hvp
    have hv' := hv
    rw [Cfg.set_apply_same] at hv'
    have hb : a.pre.val = b := Option.some.inj hv'
    rw [← hb]
    exact hp
  · rw [Cfg.set_apply_of_ne _ _ hvp] at hv
    by_cases hve : v = a.eff.var
    · rw [hve, Cfg.clear_apply_same] at hv
      exact absurd hv (by simp)
    · rw [Cfg.clear_apply_of_ne _ hve] at hv
      have h2 := hR v b hv
      rw [step, State.set_other s a.eff hve] at h2
      exact h2

/-- Deleting the effect token lands on a configuration that agrees with the state before the
action. -/
theorem agrees_delete {R : Cfg V} {s : State V} {a : Action V} (hR : R.agrees (step s a)) :
    (R.clear a.eff.var).agrees s := by
  intro v b hv
  by_cases hve : v = a.eff.var
  · rw [hve, Cfg.clear_apply_same] at hv
    exact absurd hv (by simp)
  · rw [Cfg.clear_apply_of_ne _ hve] at hv
    have h2 := hR v b hv
    rw [step, State.set_other s a.eff hve] at h2
    exact h2

/-- Undoing one action: from a configuration that agrees with the state after `a` there is a
peel of at most one step to a configuration that agrees with the state before `a`. -/
theorem exists_peel_step {T : Task V} {s : State V} {R : Cfg V} {a : Action V}
    (ha : a ∈ T.acts) (hp : s.Sat a.pre) (hR : R.agrees (step s a)) :
    ∃ (π' : List (Action V)) (P : Cfg V),
      π'.length ≤ 1 ∧ Nonempty (Peel T R π' P) ∧ P.agrees s := by
  by_cases heff : R a.eff.var = some a.eff.val
  · by_cases hsame : a.pre.var = a.eff.var
    · refine ⟨[a], (R.clear a.eff.var).set a.pre, by simp, ⟨?_, ?_⟩⟩
      · exact ⟨Peel.reloc R ((R.clear a.eff.var).set a.pre) ((R.clear a.eff.var).set a.pre) a []
          ha heff (Or.inl hsame) rfl (Peel.nil _)⟩
      · exact agrees_reloc hR hp (Or.inl hsame)
    · by_cases hpre : R a.pre.var = none
      · refine ⟨[a], (R.clear a.eff.var).set a.pre, by simp, ⟨?_, ?_⟩⟩
        · exact ⟨Peel.reloc R ((R.clear a.eff.var).set a.pre) ((R.clear a.eff.var).set a.pre) a []
            ha heff (Or.inr hpre) rfl (Peel.nil _)⟩
        · exact agrees_reloc hR hp (Or.inr hpre)
      · have hpre' : R.holds a.pre := by
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hpre
          have h1 : (step s a) a.pre.var = b := hR a.pre.var b hb
          rw [step, State.set_other s a.eff hsame] at h1
          show R a.pre.var = some a.pre.val
          rw [hb, ← h1, hp]
        refine ⟨[a], R.clear a.eff.var, by simp, ⟨?_, ?_⟩⟩
        · exact ⟨Peel.del R (R.clear a.eff.var) (R.clear a.eff.var) a []
            ha heff hsame hpre' rfl (Peel.nil _)⟩
        · exact agrees_delete hR
  · refine ⟨[], R, by simp, ⟨Peel.nil R⟩, ?_⟩
    exact Cfg.agrees_of_agrees_step hR heff

/-- **A plan of length `L` gives a peel of length at most `L`.** -/
theorem exists_peel_of_plan {T : Task V} :
    ∀ (π : List (Action V)) (s : State V) (G : Cfg V), T.Valid s π →
      G.agrees (run s π) →
      ∃ (π' : List (Action V)) (M : Cfg V),
        π'.length ≤ π.length ∧ Nonempty (Peel T G π' M) ∧ M.agrees s := by
  intro π
  induction π using List.reverseRecOn with
  | nil =>
      intro s G hv hag
      exact ⟨[], G, by simp, ⟨Peel.nil G⟩, hag⟩
  | append_singleton t a ih =>
      intro s G hv hag
      rw [run_append] at hag
      obtain ⟨hvt, hva⟩ := valid_append hv
      obtain ⟨ha, hp, -⟩ := hva
      obtain ⟨π₁, M₁, hlen₁, hpeel₁, hag₁⟩ := exists_peel_step (T := T) ha hp hag
      obtain ⟨π₂, M₂, hlen₂, hpeel₂, hag₂⟩ := ih s M₁ hvt hag₁
      obtain ⟨h₁⟩ := hpeel₁
      obtain ⟨h₂⟩ := hpeel₂
      refine ⟨π₁ ++ π₂, M₂, ?_, Peel.append h₁ h₂, hag₂⟩
      simp only [List.length_append, List.length_append, List.length_cons, List.length_nil]
      omega

end PlanPeel

/-! ### The equivalent form: polynomial relocations

Since deletions in a peel are bounded by `|goal|`, the small-solution hypothesis is *equivalent*
to a polynomial bound on the number of relocations in a peel from the goal configuration. -/

/-- The hypothesis: some polynomial bounds, for every solvable task, the number of relocations
in a peel from the goal configuration down to the initial state. -/
def PeelRelocPoly : Prop :=
  ∃ p : ℕ → ℕ, Witness.IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ (π : List (Action (Fin n))) (P₀ : Cfg (Fin n)) (ρ : Peel T (goalCfg T) π P₀),
      P₀.agrees T.init ∧ ρ.relocCount ≤ p n

/-- Polynomial relocations give polynomial plans (one deletion chain plus the relocations). -/
theorem polyPlans_of_peelRelocPoly (h : PeelRelocPoly) : Witness.PolyPlans := by
  obtain ⟨p, ⟨C, k, hC⟩, hbound⟩ := h
  refine ⟨fun m => (C + 1) * (m + 1) ^ (k + 1), ⟨C + 1, k + 1, fun m => le_rfl⟩, ?_⟩
  intro n T hT
  obtain ⟨π, P₀, ρ, hag, hM⟩ := hbound n T hT
  obtain ⟨τ, hτ⟩ := hT
  have hc := lit_consistent_of_state hτ.2
  obtain ⟨σ, hσ, hlen⟩ := exists_plan_le_of_peel ρ hag hc (p n) hM
  refine ⟨σ, hσ, ?_⟩
  have hp : p n ≤ C * (n + 1) ^ k := hC n
  have h2 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n ≤ (n + 1) ^ (k + 1) := by
    have h4 : n + 1 ≤ (n + 1) ^ (k + 1) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  nlinarith [hp, h2, h3, hlen]

/-- A polynomial plan bound gives polynomial relocations: the regression of the goal
configuration through a short plan is a peel whose relocations are at most its length. -/
theorem peelRelocPoly_of_polyPlans (h : Witness.PolyPlans) : PeelRelocPoly := by
  obtain ⟨p, hp, hbound⟩ := h
  refine ⟨p, hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hbound n T hT
  obtain ⟨hv, hgoal⟩ := hπ
  have hag : (goalCfg T).agrees (run T.init π) := goalCfg_agrees hgoal
  obtain ⟨π', M, hlen', ⟨hpeel⟩, hag'⟩ := exists_peel_of_plan π T.init (goalCfg T) hv hag
  refine ⟨π', M, hpeel, hag', ?_⟩
  have hlen'' : π'.length ≤ p n := le_trans hlen' hlen
  have hrel : Peel.relocCount hpeel ≤ π'.length := by
    have h := Peel.length_eq hpeel
    omega
  omega

/-- **The open question is exactly the popular hypothesis on relocations.** -/
theorem polyPlans_iff_peelRelocPoly : Witness.PolyPlans ↔ PeelRelocPoly :=
  ⟨peelRelocPoly_of_polyPlans, polyPlans_of_peelRelocPoly⟩

#print axioms exists_peel_of_plan
#print axioms polyPlans_iff_peelRelocPoly

/-- The linear relocation hypothesis is an instance of the polynomial one. -/
theorem peelRelocPoly_of_peelRelocBound {C : ℕ} (h : PeelRelocBound C) : PeelRelocPoly := by
  refine ⟨fun m => C * m, ⟨C, 1, fun m => ?_⟩, fun n T hT => ?_⟩
  · rw [pow_one]
    exact Nat.mul_le_mul_left C (Nat.le_succ m)
  · obtain ⟨π, P₀, ρ, hag, hM⟩ := h n T hT
    exact ⟨π, P₀, ρ, hag, hM⟩

/-- **The residual in the peel's own currency implies NP membership.** -/
theorem inNP_of_peelRelocPoly (h : PeelRelocPoly) :
    Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  Witness.inNP_of_polyPlans (polyPlans_of_peelRelocPoly h)

#print axioms peelRelocPoly_of_peelRelocBound
#print axioms inNP_of_peelRelocPoly

end Reverse

end Strips11
