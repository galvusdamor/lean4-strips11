/-
Negative and sharp positive results for the STRIPS-1-1 witness question.

What this file adds to `lean/Strips11/` (all machine-checked, no `sorry`, standard axioms only):

**The token count is the only monotone quantity** (JOB 2 (i)).
* `tokenCount`, `tokenCount_update`, `tokenCount_set_of_free`, `tokenCount_set_of_some`,
  `tokenCount_clear_of_some`, `tokenCount_clear_of_free`;
* `tokenCount_move` (a MOVE preserves the count), `tokenCount_split` (a SPLIT raises it by one),
  `tokenCount_tgStep_le`, `tokenCount_le_of_tgRun` (non-decreasing along a run);
* `tokenCount_goalCfg`, `tokenCount_eq_goal_card_of_isGoal`, `tokenCount_le_goal_card`:
  a solving run never carries more than `|G|` tokens, i.e. the cloning budget is `|G|`;
* the exact split count (the sharp form `#splits = |G| - |P₀|`): the `Prop`-valued relation
  `SplitsTo` ("the run has exactly `k` SPLIT steps"), `SplitsTo.exists`,
  `SplitsTo.tokenCount_eq_add`, `Witness.splitCount`, `Witness.splitCount_spec`,
  `Witness.tokenCount_eq_add_splitCount` (count at the end = count at the start + splits),
  `Witness.splitCount_eq_goal_card_sub` (`splitCount = |G| - tokenCount P₀` at a goal
  configuration) and `Witness.splitCount_le_goal_card`;
* `occupied_set_nonincreasing`: the occupied *set* is NOT monotone -- an explicit one-action
  task (`vacateTask`) has a step that vacates variable `0`;
  `occupied_set_nonincreasing_count_preserved`: that very step preserves the token count.

**Appending one action, and the usable-producer increment** (JOB 2 (iii)).
* `run_append_singleton'`, `valid_append_singleton'` (the association blocker of HANDOFF
  addendum 42 is fixed), `sat_set_of_ne`, `valid_restrictTask_iff`;
* `minLen_le_succ_of_usable_producer`, `minLen_le_add_of_usable_producer`: a goal literal with a
  usable producer has deletion increment at most one.

**A computable exact solver** (JOB 2 (iv)).
* `Witness.succs`, `Witness.reach` (states reachable by a plan of length at most `k`),
  `Witness.reach_spec`, `Witness.goalBool`, `Witness.solvesWithin`, `Witness.solvesWithin_spec`,
  `Witness.solvesWithin_mono`, `Witness.minLen_le_iff_exists`,
  `Witness.minLen_eq_of_solvesWithin`, `Witness.minLen_eq_zero_of_solvesWithin`.
  Consequences of `T` and `T - l` of length at most `k` are decided by the kernel
  (`by decide`), so exact optima of small tasks are machine-checkable.

**Refutations** (JOB 2 (ii)).  `Witness.GR C` itself is vacuously false (the task with empty
goal is solvable and has no goal literal, so the existential over `l ∈ T.goal` fails); the
hypothesis is therefore also stated at a non-empty goal as `GRne C`, and both forms are refuted.
* `not_GR_one` : `¬ Witness.GR 1`.  Witness `grTask` (`n = 4`, 15 actions, `s0 = 0101`,
  `G = {x0, ¬x1}`): `minLen = 8` and `minLen (T - l) = 1` for BOTH goal literals, so both
  deletion increments are `7 > 1 * 4`.
* `not_GR_two` : `¬ Witness.GR 2`.  Witness `eng6Task` (`n = 6`, the `L = 1` engine block,
  `s0 = 0^6`, `G = {¬x0, ¬x2, x5}`): `minLen = 18` and the three deletion lengths are
  `2, 4, 0`, so the increments are `16, 14, 18` and even the smallest is `14 > 2 * 6`.

**The total levels are free** (the key step of HANDOFF addendum 41, previously on paper only).
* `exists_increment_le_one_of_total`: if the goal is total and nonempty, some goal literal has
  deletion increment at most one (delete the literal written by the last action of a shortest
  plan: any plan of the reduced task extends in at most one step).
  `exists_increment_le_n_of_total` is the same in the `+ 1 * n` form used by `GR`.
-/
import Strips11.Residual

set_option maxRecDepth 1000000

namespace Strips11

universe u

open Cfg

/-! ### The token count -/

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The number of tokens of a token-game configuration: the number of occupied variables. -/
def tokenCount (P : Cfg V) : ℕ := (Finset.univ.filter (fun v => P v ≠ none)).card

/-- The token count is the sum of the indicator functions of the occupied variables. -/
theorem tokenCount_eq_sum (P : Cfg V) :
    tokenCount P = ∑ v : V, (if P v = none then 0 else 1) := by
  unfold tokenCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : P v = none
  · simp [h]
  · simp [h]

/-- Changing one coordinate of a configuration changes the token count by the difference of the
two occupancy indicators. -/
theorem tokenCount_update (P : Cfg V) (i : V) (val : Option Bool) :
    tokenCount (fun v => if v = i then val else P v) + (if P i = none then 0 else 1)
      = tokenCount P + (if val = none then 0 else 1) := by
  have key : ∀ Q : Cfg V,
      (∑ v : V, (if Q v = none then 0 else 1))
        = (if Q i = none then 0 else 1)
          + ∑ v ∈ Finset.univ.erase i, (if Q v = none then 0 else 1) := by
    intro Q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsub : ∑ v ∈ Finset.univ.erase i,
      (if (if v = i then val else P v) = none then 0 else 1)
      = ∑ v ∈ Finset.univ.erase i, (if P v = none then 0 else 1) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [if_neg (Finset.ne_of_mem_erase hv)]
  rw [tokenCount_eq_sum, tokenCount_eq_sum,
    key (fun v => if v = i then val else P v), key P, hsub]
  have hi : (if (if i = i then val else P i) = none then 0 else 1)
      = (if val = none then 0 else 1) := by simp
  rw [hi]
  omega

/-- Putting a token on a free variable increases the count by one. -/
theorem tokenCount_set_of_free {P : Cfg V} {l : Lit V} (h : P l.var = none) :
    tokenCount (P.set l) = tokenCount P + 1 := by
  have hu := tokenCount_update P l.var (some l.val)
  simp [h] at hu
  change tokenCount (fun v => if v = l.var then some l.val else P v) = tokenCount P + 1
  exact hu

/-- Overwriting an occupied variable leaves the count unchanged. -/
theorem tokenCount_set_of_some {P : Cfg V} {l : Lit V} {b : Bool} (h : P l.var = some b) :
    tokenCount (P.set l) = tokenCount P := by
  have hu := tokenCount_update P l.var (some l.val)
  simp [h] at hu
  change tokenCount (fun v => if v = l.var then some l.val else P v) = tokenCount P
  exact hu

/-- Clearing an occupied variable drops the count by one. -/
theorem tokenCount_clear_of_some {P : Cfg V} {v : V} {b : Bool} (h : P v = some b) :
    tokenCount (P.clear v) + 1 = tokenCount P := by
  have hu := tokenCount_update P v none
  simp [h] at hu
  change tokenCount (fun w => if w = v then (none : Option Bool) else P w) + 1 = tokenCount P
  exact hu

/-- Clearing a free variable leaves the count unchanged. -/
theorem tokenCount_clear_of_free {P : Cfg V} {v : V} (h : P v = none) :
    tokenCount (P.clear v) = tokenCount P := by
  have hu := tokenCount_update P v none
  simp [h] at hu
  change tokenCount (fun w => if w = v then (none : Option Bool) else P w) = tokenCount P
  exact hu

/-- A MOVE preserves the token count: the actor's token leaves the precondition's variable and
arrives on the effect's variable. -/
theorem tokenCount_move {P : Cfg V} {p e : Lit V}
    (hp : P.holds p) (hfree : p.var = e.var ∨ P e.var = none) :
    tokenCount ((P.clear p.var).set e) = tokenCount P := by
  have hps : P p.var = some p.val := hp
  have h1 : tokenCount (P.clear p.var) + 1 = tokenCount P := tokenCount_clear_of_some hps
  have h2 : (P.clear p.var) e.var = none := by
    rcases hfree with hsame | hfree
    · rw [← hsame]; exact Cfg.clear_apply_same P p.var
    · by_cases h : e.var = p.var
      · rw [h]; exact Cfg.clear_apply_same P p.var
      · rw [Cfg.clear_apply_of_ne _ h]; exact hfree
  have h3 : tokenCount ((P.clear p.var).set e) = tokenCount (P.clear p.var) + 1 :=
    tokenCount_set_of_free h2
  omega

/-- A SPLIT increases the token count by one. -/
theorem tokenCount_split {P : Cfg V} {e : Lit V} (hfree : P e.var = none) :
    tokenCount (P.set e) = tokenCount P + 1 :=
  tokenCount_set_of_free hfree

/-- The count is non-decreasing along a token-game step. -/
theorem tokenCount_tgStep_le {T : Task V} {P P' : Cfg V} {a : Action V}
    (h : TGStep T P a P') : tokenCount P ≤ tokenCount P' := by
  cases h with
  | move ha hp hfree hP' =>
      rw [hP', tokenCount_move hp hfree]
  | split ha hp hfree hP' =>
      rw [hP', tokenCount_split hfree]
      omega

/-- **The token count is non-decreasing along a run.** -/
theorem tokenCount_le_of_tgRun {T : Task V} {P Pf : Cfg V} {π : List (Action V)}
    (h : TGRun T P π Pf) : tokenCount P ≤ tokenCount Pf := by
  induction h with
  | nil P => exact le_rfl
  | cons hstep _ ih => exact le_trans (tokenCount_tgStep_le hstep) ih

/-- The goal configuration has exactly `|G|` tokens (consistency is needed for the converse
inclusion). -/
theorem tokenCount_goalCfg {T : Task V}
    (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal →
      (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b') :
    tokenCount (goalCfg T) = T.goal.card := by
  have hinj : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
    rintro ⟨v, b⟩ hl ⟨v', b'⟩ hl' h
    simp only at h
    subst h
    rw [hc v b b' hl hl']
  have hset : Finset.univ.filter (fun v => goalCfg T v ≠ none) = T.goal.image Lit.var := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      cases hg : goalCfg T v with
      | none => exact absurd hg hv
      | some b => exact ⟨⟨v, b⟩, (goalCfg_spec T hc v b).1 hg, rfl⟩
    · rintro ⟨l, hl, hlv⟩
      rw [← hlv]
      have h2 := (goalCfg_spec T hc l.var l.val).2 hl
      rw [h2]
      simp
  unfold tokenCount
  rw [hset]
  exact Finset.card_image_of_injOn hinj

/-- A configuration that is the goal configuration has `|G|` tokens. -/
theorem tokenCount_eq_goal_card_of_isGoal {T : Task V} {Pf : Cfg V} (hgoal : IsGoal T Pf)
    (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal →
      (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b') :
    tokenCount Pf = T.goal.card := by
  have hPf : Pf = goalCfg T := by
    funext v
    by_cases hv : goalCfg T v = none
    · rw [hv]
      cases hP : Pf v with
      | none => rfl
      | some b =>
          have hmem : (⟨v, b⟩ : Lit V) ∈ T.goal := (hgoal v b).1 hP
          have hg : goalCfg T v = some b := (goalCfg_spec T hc v b).2 hmem
          rw [hg] at hv
          exact absurd hv (by simp)
    · cases hg : goalCfg T v with
      | none => exact absurd hg hv
      | some b =>
          have hmem : (⟨v, b⟩ : Lit V) ∈ T.goal := (goalCfg_spec T hc v b).1 hg
          exact (hgoal v b).2 hmem
  rw [hPf, tokenCount_goalCfg hc]

/-- **A solving run never carries more than `|G|` tokens.** -/
theorem tokenCount_le_goal_card {T : Task V} {P Pf : Cfg V} {π : List (Action V)}
    (h : TGRun T P π Pf) (hgoal : IsGoal T Pf)
    (hc : ∀ (v : V) (b b' : Bool), (⟨v, b⟩ : Lit V) ∈ T.goal →
      (⟨v, b'⟩ : Lit V) ∈ T.goal → b = b') :
    tokenCount P ≤ T.goal.card := by
  have hle := tokenCount_le_of_tgRun h
  rw [tokenCount_eq_goal_card_of_isGoal hgoal hc] at hle
  exact hle

/-! ### The occupied set is not monotone -/

/-- The concrete one-action task of the counterexample: variable `0` carries a token, and the
only action moves it to variable `1`. -/
def vacateTask : Task (Fin 2) :=
  { init := fun _ => false, goal := ∅, acts := {⟨⟨0, true⟩, ⟨1, true⟩⟩} }

/-- The configuration with a single token on `(0, true)`. -/
def vacateP : Cfg (Fin 2) := fun v => if v = 0 then some true else none

/-- The configuration with a single token on `(1, true)`. -/
def vacateP' : Cfg (Fin 2) := fun v => if v = 1 then some true else none

/-- The action used by the counterexample. -/
def vacateA : Action (Fin 2) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

theorem vacate_cfg : (vacateP.clear vacateA.pre.var).set vacateA.eff = vacateP' := by
  funext v
  fin_cases v <;> simp [vacateP, vacateP', vacateA, Cfg.set, Cfg.clear]

theorem vacate_step : TGStep vacateTask vacateP vacateA vacateP' := by
  refine TGStep.move (by simp [vacateTask, vacateA]) ?_ (Or.inr ?_) vacate_cfg.symm
  · show vacateP (0 : Fin 2) = some true
    simp [vacateP, vacateA]
  · show vacateP (1 : Fin 2) = none
    simp [vacateP, vacateA]

/-- **The occupied set is not monotone under token-game steps.**  The step above vacates
variable `0`. -/
theorem occupied_set_nonincreasing :
    ∃ (T : Task (Fin 2)) (P P' : Cfg (Fin 2)) (a : Action (Fin 2)),
      TGStep T P a P' ∧ ∃ v, P v ≠ none ∧ P' v = none :=
  ⟨vacateTask, vacateP, vacateP', vacateA, vacate_step, 0, by simp [vacateP],
    by simp [vacateP']⟩

/-- The count, in contrast, is preserved by that very step: the set shrinks, the count does not.
This is the sharp dichotomy -- only the count can be used monotonically. -/
theorem occupied_set_nonincreasing_count_preserved :
    ∃ (T : Task (Fin 2)) (P P' : Cfg (Fin 2)) (a : Action (Fin 2)),
      TGStep T P a P' ∧ (∃ v, P v ≠ none ∧ P' v = none) ∧ tokenCount P = tokenCount P' := by
  refine ⟨vacateTask, vacateP, vacateP', vacateA, vacate_step,
    ⟨0, by simp [vacateP], by simp [vacateP']⟩, ?_⟩
  have hpre : vacateP.holds vacateA.pre := by
    show vacateP (0 : Fin 2) = some true
    simp [vacateP, vacateA]
  have hfree : vacateP vacateA.eff.var = none := by
    show vacateP (1 : Fin 2) = none
    simp [vacateP, vacateA]
  have hcfg : (vacateP.clear vacateA.pre.var).set vacateA.eff = vacateP' := vacate_cfg
  rw [← hcfg]
  exact (tokenCount_move hpre (Or.inr hfree)).symm


/-! ### Appending one action to a plan -/

/-- Running a plan extended by one action. -/
theorem run_append_singleton' {V : Type u} [DecidableEq V] (s : State V) (π : List (Action V))
    (a : Action V) : run s (π ++ [a]) = (run s π).set a.eff := by
  induction π generalizing s with
  | nil => rfl
  | cons b t ih => exact ih (step s b)

/-- **Validity of a plan extended by one action.**  The association of `Task.Valid`'s
conjunction is kept as it comes out of the definition, so the induction closes
propositionally. -/
theorem valid_append_singleton' {V : Type u} [DecidableEq V] (T : Task V) (s : State V)
    (π : List (Action V)) (a : Action V) :
    T.Valid s (π ++ [a]) ↔ T.Valid s π ∧ a ∈ T.acts ∧ (run s π).Sat a.pre := by
  induction π generalizing s with
  | nil => simp [Task.Valid, run]
  | cons b t ih =>
      rw [show (b :: t) ++ [a] = b :: (t ++ [a]) from rfl]
      rw [show T.Valid s (b :: (t ++ [a])) ↔
        b ∈ T.acts ∧ s.Sat b.pre ∧ T.Valid (step s b) (t ++ [a]) from Iff.rfl]
      rw [ih (step s b)]
      rw [show T.Valid s (b :: t) ↔
        b ∈ T.acts ∧ s.Sat b.pre ∧ T.Valid (step s b) t from Iff.rfl]
      rw [show run s (b :: t) = run (step s b) t from rfl]
      tauto

/-- Setting a literal's variable does not disturb a literal on another variable. -/
theorem sat_set_of_ne {V : Type u} [DecidableEq V] {s : State V} {l g : Lit V}
    (h : g.var ≠ l.var) : (s.set l).Sat g ↔ s.Sat g := by
  simp [State.Sat, State.set, h]

/-- Restricting the goal does not change validity. -/
theorem valid_restrictTask_iff {n : ℕ} {T : Task (Fin n)} {l : Lit (Fin n)}
    (s : State (Fin n)) {π : List (Action (Fin n))} :
    (Witness.restrictTask T l).Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => exact Iff.rfl
  | cons a t ih =>
      show (a ∈ (Witness.restrictTask T l).acts ∧ s.Sat a.pre ∧
          (Witness.restrictTask T l).Valid (step s a) t) ↔
        (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t)
      rw [ih (step s a)]
      rfl

/-! ### A usable producer gives deletion increment one -/

/-- **The mechanical half of the trap localisation.**  If the goal literal `l` has a producer
`a = (p, l)` whose precondition `p` is a goal literal on another variable, then appending `a`
to a shortest plan of `T - l` solves `T`: `p` still holds at the end of that plan, and `a`
only writes the variable of `l`.  Hence the deletion increment of `l` is at most one. -/
theorem minLen_le_succ_of_usable_producer {n : ℕ} {T : Task (Fin n)} {l : Lit (Fin n)}
    (hl : l ∈ T.goal)
    (hcons : ∀ g ∈ T.goal, ∀ g' ∈ T.goal, g.var = g'.var → g = g')
    (a : Action (Fin n)) (ha : a ∈ T.acts) (heff : a.eff = l)
    (hpre : a.pre ∈ T.goal) (hvar : a.pre.var ≠ l.var)
    (hT' : (Witness.restrictTask T l).Solvable) :
    Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l) + 1 := by
  obtain ⟨π, hspec, hlen⟩ := Witness.minLen_spec hT'
  obtain ⟨hvalid, hgoal⟩ := hspec
  have hvalid' : T.Valid T.init π := (valid_restrictTask_iff _).1 hvalid
  have hpre' : a.pre ∈ (Witness.restrictTask T l).goal := by
    show a.pre ∈ T.goal.erase l
    exact Finset.mem_erase.mpr ⟨fun h => hvar (by rw [h]), hpre⟩
  have hval : T.Valid T.init (π ++ [a]) := by
    rw [valid_append_singleton']
    exact ⟨hvalid', ha, hgoal a.pre hpre'⟩
  have hgoal' : ∀ g ∈ T.goal, (run T.init (π ++ [a])).Sat g := by
    intro g hgmem
    rw [run_append_singleton']
    by_cases hgl : g = l
    · subst hgl
      rw [heff]
      exact State.sat_set _ _
    · have hmem : g ∈ (Witness.restrictTask T l).goal := by
        show g ∈ T.goal.erase l
        exact Finset.mem_erase.mpr ⟨hgl, hgmem⟩
      have hsat : (run T.init π).Sat g := hgoal g hmem
      have hvarg : g.var ≠ a.eff.var := by
        rw [heff]
        intro h
        exact hgl (hcons g hgmem l hl h)
      exact (sat_set_of_ne (l := a.eff) hvarg).2 hsat
  have h1 : Witness.minLen T ≤ (π ++ [a]).length :=
    Witness.minLen_le ⟨hval, hgoal'⟩
  rw [List.length_append, List.length_singleton] at h1
  omega

/-- The same, in the form in which `GR C` uses it. -/
theorem minLen_le_add_of_usable_producer {n : ℕ} {T : Task (Fin n)} {l : Lit (Fin n)}
    (hl : l ∈ T.goal)
    (hcons : ∀ g ∈ T.goal, ∀ g' ∈ T.goal, g.var = g'.var → g = g')
    (a : Action (Fin n)) (ha : a ∈ T.acts) (heff : a.eff = l)
    (hpre : a.pre ∈ T.goal) (hvar : a.pre.var ≠ l.var)
    (hT' : (Witness.restrictTask T l).Solvable) (C : ℕ) (hC : 1 ≤ C * n) :
    Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l) + C * n := by
  have h1 := minLen_le_succ_of_usable_producer hl hcons a ha heff hpre hvar hT'
  omega

/-! ### A computable exact solver: reachability on the `2^n` state graph -/

namespace Witness

variable {n : ℕ}

/-- The successors of a state by one action of the task. -/
def succs (T : Task (Fin n)) (s : State (Fin n)) : Finset (State (Fin n)) :=
  (T.acts.filter (fun a => decide (s.Sat a.pre))).image (fun a => step s a)

theorem mem_succs {T : Task (Fin n)} {s t : State (Fin n)} :
    t ∈ succs T s ↔ ∃ a ∈ T.acts, s.Sat a.pre ∧ step s a = t := by
  unfold succs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, of_decide_eq_true ha.2, rfl⟩
  · rintro ⟨a, ha, hsat, rfl⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, decide_eq_true hsat⟩, rfl⟩

/-- The states reachable from the initial state by a valid plan of length at most `k`. -/
def reach (T : Task (Fin n)) : ℕ → Finset (State (Fin n))
  | 0 => {T.init}
  | (k + 1) => reach T k ∪ (reach T k).biUnion (fun s => succs T s)

/-- Splitting off the last action of a nonempty list. -/
theorem exists_append_singleton_of_length_eq {α : Type} {π : List α} {k : ℕ}
    (h : π.length = k + 1) : ∃ (π' : List α) (a : α), π = π' ++ [a] ∧ π'.length = k := by
  have h1 : π.take k ++ π.drop k = π := List.take_append_drop k π
  have h2 : (π.drop k).length = 1 := by rw [List.length_drop]; omega
  obtain ⟨a, ha⟩ : ∃ a, π.drop k = [a] := by
    cases hd : π.drop k with
    | nil => rw [hd] at h2; simp at h2
    | cons x t =>
        cases t with
        | nil => exact ⟨x, rfl⟩
        | cons y t => rw [hd] at h2; simp at h2
  exact ⟨π.take k, a, h1.symm.trans (congrArg (fun t => π.take k ++ t) ha),
    by rw [List.length_take]; omega⟩

/-- **Exact reachability.** -/
theorem reach_spec (T : Task (Fin n)) :
    ∀ (k : ℕ) (s : State (Fin n)),
      s ∈ reach T k ↔ ∃ π : List (Action (Fin n)),
        π.length ≤ k ∧ T.Valid T.init π ∧ run T.init π = s := by
  intro k
  induction k with
  | zero =>
      intro s
      rw [reach]
      constructor
      · intro h
        rw [Finset.mem_singleton] at h
        exact ⟨[], by simp, trivial, by rw [h]; rfl⟩
      · rintro ⟨π, hlen, -, hr⟩
        have hnil : π = [] := by
          have h0 : π.length = 0 := by omega
          exact List.length_eq_zero_iff.mp h0
        rw [hnil] at hr
        rw [Finset.mem_singleton]
        exact hr.symm
  | succ k ih =>
      intro s
      rw [reach]
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨π, hlen, hv, hr⟩ := (ih s).1 h
          exact ⟨π, by omega, hv, hr⟩
        · rw [Finset.mem_biUnion] at h
          obtain ⟨s', hs', hmem⟩ := h
          obtain ⟨π', hlen, hv, hr⟩ := (ih s').1 hs'
          obtain ⟨a, ha, hsat, hstep⟩ := mem_succs.1 hmem
          refine ⟨π' ++ [a], ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton]; omega
          · rw [valid_append_singleton']
            exact ⟨hv, ha, by rw [hr]; exact hsat⟩
          · rw [run_append_singleton', hr]; exact hstep
      · rintro ⟨π, hlen, hv, hr⟩
        by_cases hk : π.length ≤ k
        · exact Finset.mem_union.mpr (Or.inl ((ih s).2 ⟨π, hk, hv, hr⟩))
        · obtain ⟨π', a, hπ, hlen'⟩ :=
            exists_append_singleton_of_length_eq (π := π) (k := k) (by omega)
          rw [hπ, valid_append_singleton'] at hv
          have hmem : run T.init (π' ++ [a]) ∈ succs T (run T.init π') := by
            refine mem_succs.2 ⟨a, hv.2.1, hv.2.2, ?_⟩
            rw [run_append_singleton']
            rfl
          rw [hπ] at hr
          refine Finset.mem_union.mpr (Or.inr ?_)
          rw [Finset.mem_biUnion]
          exact ⟨run T.init π', (ih _).2 ⟨π', by omega, hv.1, rfl⟩, by rw [← hr]; exact hmem⟩

/-- The goal test as a Boolean (computable: no finset enumeration order is needed). -/
def goalBool (T : Task (Fin n)) (s : State (Fin n)) : Bool :=
  decide (∀ l ∈ T.goal, s.Sat l)

theorem goalBool_spec (T : Task (Fin n)) (s : State (Fin n)) :
    goalBool T s = true ↔ ∀ l ∈ T.goal, s.Sat l := by
  rw [goalBool, decide_eq_true_iff]

/-- **A computable decision procedure for "some plan of length at most `k` solves `T`".** -/
def solvesWithin (T : Task (Fin n)) (k : ℕ) : Bool :=
  decide ((reach T k).filter (fun s => goalBool T s) ≠ ∅)

/-- **The solver is exact.** -/
theorem solvesWithin_spec (T : Task (Fin n)) (k : ℕ) :
    solvesWithin T k = true ↔ ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ k := by
  rw [solvesWithin, decide_eq_true_iff, ← Finset.nonempty_iff_ne_empty, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨s, hs, hg⟩
    obtain ⟨π, hlen, hv, hr⟩ := (reach_spec T k s).1 hs
    exact ⟨π, ⟨hv, by rw [hr]; exact (goalBool_spec T s).1 hg⟩, hlen⟩
  · rintro ⟨π, hv, hlen⟩
    exact ⟨run T.init π, (reach_spec T k _).2 ⟨π, hlen, hv.1, rfl⟩,
      (goalBool_spec T (run T.init π)).2 hv.2⟩

theorem solvesWithin_mono {T : Task (Fin n)} {j k : ℕ} (hjk : j ≤ k)
    (h : solvesWithin T j = true) : solvesWithin T k = true := by
  obtain ⟨π, hπ, hlen⟩ := (solvesWithin_spec T j).1 h
  exact (solvesWithin_spec T k).2 ⟨π, hπ, le_trans hlen hjk⟩

/-- The shortest plan length, read off from the solver. -/
theorem minLen_le_iff_exists {T : Task (Fin n)} (hT : T.Solvable) (k : ℕ) :
    minLen T ≤ k ↔ ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ k := by
  constructor
  · intro h
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    exact ⟨π, hπ, by omega⟩
  · rintro ⟨π, hπ, hlen⟩
    exact le_trans (minLen_le hπ) hlen

/-- If a plan of length at most `k` exists and none of length at most `k - 1` does, then the
shortest plan length is exactly `k`. -/
theorem minLen_eq_of_solvesWithin {T : Task (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (h1 : solvesWithin T k = true) (h2 : solvesWithin T (k - 1) = false) :
    minLen T = k := by
  have hsol : T.Solvable := by
    obtain ⟨π, hπ, -⟩ := (solvesWithin_spec T k).1 h1
    exact ⟨π, hπ⟩
  have hle : minLen T ≤ k := (minLen_le_iff_exists hsol k).2 ((solvesWithin_spec T k).1 h1)
  have hge : k ≤ minLen T := by
    by_contra hlt
    have hlt' : minLen T ≤ k - 1 := by omega
    have htrue : solvesWithin T (k - 1) = true :=
      solvesWithin_mono hlt'
        ((solvesWithin_spec T (minLen T)).2
          ((minLen_le_iff_exists hsol (minLen T)).1 le_rfl))
    rw [h2] at htrue
    exact Bool.false_ne_true htrue
  omega

/-- The `k = 0` case: if the empty plan already solves the task, the shortest length is zero. -/
theorem minLen_eq_zero_of_solvesWithin {T : Task (Fin n)} (h : solvesWithin T 0 = true) :
    minLen T = 0 := by
  have hsol : T.Solvable := by
    obtain ⟨π, hπ, -⟩ := (solvesWithin_spec T 0).1 h
    exact ⟨π, hπ⟩
  have hle : minLen T ≤ 0 := (minLen_le_iff_exists hsol 0).2 ((solvesWithin_spec T 0).1 h)
  omega

end Witness

/-! ### `GR 1` is false: a machine-checked `n = 4` witness -/

/-- The action set of the `GR 1` counterexample (15 actions on 4 variables). -/
def grActs : Finset (Action (Fin 4)) :=
  ([⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨0, false⟩, ⟨1, true⟩⟩,
    ⟨⟨0, true⟩, ⟨2, true⟩⟩,
    ⟨⟨1, false⟩, ⟨1, true⟩⟩,
    ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨1, false⟩, ⟨3, false⟩⟩,
    ⟨⟨1, true⟩, ⟨0, true⟩⟩,
    ⟨⟨2, false⟩, ⟨2, false⟩⟩,
    ⟨⟨2, true⟩, ⟨0, true⟩⟩,
    ⟨⟨2, true⟩, ⟨3, true⟩⟩,
    ⟨⟨3, false⟩, ⟨0, false⟩⟩,
    ⟨⟨3, false⟩, ⟨1, true⟩⟩,
    ⟨⟨3, false⟩, ⟨3, true⟩⟩,
    ⟨⟨3, true⟩, ⟨2, false⟩⟩,
    ⟨⟨3, true⟩, ⟨3, true⟩⟩] : List (Action (Fin 4))).toFinset

/-- The initial state `(0,1,0,1)`. -/
def grInit : State (Fin 4) := fun v => if v = 1 then true else if v = 3 then true else false

/-- The goal `{x0, ¬x1}`. -/
def grGoal : Finset (Lit (Fin 4)) := {⟨0, true⟩, ⟨1, false⟩}

/-- The task.  Its shortest plan has length `8`, while deleting either goal literal leaves a
task whose shortest plan has length `1`: every deletion increment is `7 > n = 4`. -/
def grTask : Task (Fin 4) := { init := grInit, goal := grGoal, acts := grActs }

/-- The shortest plan length of the witness is 8 (kernel-checked computation). -/
theorem minLen_grTask : Witness.minLen grTask = 8 :=
  Witness.minLen_eq_of_solvesWithin (k := 8) (by norm_num) (by decide) (by decide)

/-- Deleting the goal literal `x0` leaves a task with shortest plan length 1. -/
theorem minLen_grTask_del0 :
    Witness.minLen (Witness.restrictTask grTask ⟨0, true⟩) = 1 :=
  Witness.minLen_eq_of_solvesWithin (k := 1) (le_refl 1) (by decide) (by decide)

/-- Deleting the goal literal `¬x1` leaves a task with shortest plan length 1. -/
theorem minLen_grTask_del1 :
    Witness.minLen (Witness.restrictTask grTask ⟨1, false⟩) = 1 :=
  Witness.minLen_eq_of_solvesWithin (k := 1) (le_refl 1) (by decide) (by decide)

theorem grTask_solvable : grTask.Solvable := by
  obtain ⟨π, hπ, -⟩ := (Witness.solvesWithin_spec grTask 8).1 (by decide)
  exact ⟨π, hπ⟩

/-- **`GR 1` is false.**  The `n = 4` witness above has shortest plan 8, but deleting either of
its two goal literals leaves a task of shortest plan 1, an increment of `7 > 1 * 4`.  So the
residual hypothesis needs a constant strictly larger than 1 (in fact larger than 7/4 at
`n = 4`). -/
theorem not_GR_one : ¬ Witness.GR 1 := by
  intro hGR
  obtain ⟨l, hl, hle⟩ := hGR 4 grTask grTask_solvable
  rw [minLen_grTask] at hle
  simp only [grTask, grGoal, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · rw [minLen_grTask_del0] at hle
    omega
  · rw [minLen_grTask_del1] at hle
    omega


/-! ### `GR 2` is false: an `n = 6` witness from the engine action set -/

/-- The action set of the `GR 2` counterexample: the `L = 1` engine block (14 actions). -/
def eng6Acts : Finset (Action (Fin 6)) :=
  ([
    ⟨⟨2, true⟩, ⟨0, false⟩⟩,
    ⟨⟨1, true⟩, ⟨4, true⟩⟩,
    ⟨⟨4, true⟩, ⟨2, false⟩⟩,
    ⟨⟨3, true⟩, ⟨4, false⟩⟩,
    ⟨⟨4, true⟩, ⟨1, true⟩⟩,
    ⟨⟨0, false⟩, ⟨4, false⟩⟩,
    ⟨⟨4, false⟩, ⟨1, false⟩⟩,
    ⟨⟨2, false⟩, ⟨4, true⟩⟩,
    ⟨⟨4, false⟩, ⟨2, true⟩⟩,
    ⟨⟨2, true⟩, ⟨3, true⟩⟩,
    ⟨⟨1, false⟩, ⟨0, true⟩⟩,
    ⟨⟨1, false⟩, ⟨3, false⟩⟩,
    ⟨⟨0, true⟩, ⟨5, true⟩⟩,
    ⟨⟨3, false⟩, ⟨5, false⟩⟩
   ] : List (Action (Fin 6))).toFinset

/-- The initial state, all variables false. -/
def eng6Init : State (Fin 6) := fun _ => false

/-- The goal `{¬x0, ¬x2, x5}`. -/
def eng6Goal : Finset (Lit (Fin 6)) := {⟨0, false⟩, ⟨2, false⟩, ⟨5, true⟩}

/-- The `n = 6` task refuting `GR 2`: its shortest plan has length `18`, and deleting the three
goal literals leaves tasks of shortest plan length `2`, `4`, `0`, so the increments are
`16, 14, 18` and the smallest of them is `14 > 2 * 6`. -/
def eng6Task : Task (Fin 6) := { init := eng6Init, goal := eng6Goal, acts := eng6Acts }

set_option maxHeartbeats 3000000 in
theorem minLen_eng6Task : Witness.minLen eng6Task = 18 :=
  Witness.minLen_eq_of_solvesWithin (k := 18) (by norm_num) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem minLen_eng6Task_del0 :
    Witness.minLen (Witness.restrictTask eng6Task ⟨0, false⟩) = 2 :=
  Witness.minLen_eq_of_solvesWithin (k := 2) (by norm_num) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem minLen_eng6Task_del2 :
    Witness.minLen (Witness.restrictTask eng6Task ⟨2, false⟩) = 4 :=
  Witness.minLen_eq_of_solvesWithin (k := 4) (by norm_num) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
theorem minLen_eng6Task_del5 :
    Witness.minLen (Witness.restrictTask eng6Task ⟨5, true⟩) = 0 :=
  Witness.minLen_eq_zero_of_solvesWithin (by decide)

set_option maxHeartbeats 3000000 in
theorem eng6Task_solvable : eng6Task.Solvable := by
  obtain ⟨π, hπ, -⟩ := (Witness.solvesWithin_spec eng6Task 18).1 (by decide)
  exact ⟨π, hπ⟩

/-- **`GR 2` is false.**  The `n = 6` witness above has shortest plan 18, and every one of the
three goal deletions leaves a task of shortest plan length at most 4, so every increment is at
least `14 > 2 * 6`. -/
theorem not_GR_two : ¬ Witness.GR 2 := by
  intro hGR
  obtain ⟨l, hl, hle⟩ := hGR 6 eng6Task eng6Task_solvable
  rw [minLen_eng6Task] at hle
  simp only [eng6Task, eng6Goal, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · rw [minLen_eng6Task_del0] at hle; omega
  · rw [minLen_eng6Task_del2] at hle; omega
  · rw [minLen_eng6Task_del5] at hle; omega



/-- Literals are equal when their variable and value agree. -/
theorem lit_eq_of_var_eq_of_val_eq {n : ℕ} {l l' : Lit (Fin n)} (h1 : l.var = l'.var)
    (h2 : l.val = l'.val) : l = l' := by
  obtain ⟨v, b⟩ := l
  obtain ⟨v', b'⟩ := l'
  simp only at h1 h2
  rw [h1, h2]

/-- Two Booleans different from a third are equal. -/
theorem bool_eq_of_ne_of_ne {b b' x : Bool} (h : b ≠ x) (h' : b' ≠ x) : b = b' := by
  cases b <;> cases b' <;> cases x <;> simp_all

/-- **The total levels of the deletion chain are free.**  If the goal is total (one literal per
variable) and nonempty, then deleting the literal written by the last action of a shortest plan
shortens the shortest plan by at most one: any plan of the reduced task extends to a plan of the
full task in at most one step.  So the existential deletion bound `GR C` only has to be proved at
partial goals. -/
theorem exists_increment_le_one_of_total {n : ℕ} {T : Task (Fin n)}
    (htot : ∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal)
    (hne : T.goal.Nonempty) (hT : T.Solvable) :
    ∃ l ∈ T.goal, Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l) + 1 := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec hT
  obtain ⟨hvalid, hgoalsat⟩ := hsol
  cases π with
  | nil =>
      obtain ⟨l, hl⟩ := hne
      refine ⟨l, hl, ?_⟩
      have h0 : Witness.minLen T = 0 := hlen.symm
      omega
  | cons bb tt =>
      obtain ⟨π', a, hπ, hlenπ⟩ :=
        Witness.exists_append_singleton_of_length_eq (π := bb :: tt) (k := (bb :: tt).length - 1)
          (by simp)
      rw [hπ] at hvalid hgoalsat hlen
      rw [valid_append_singleton'] at hvalid
      obtain ⟨hv', ha, hpre⟩ := hvalid
      have hlen' : π'.length + 1 = Witness.minLen T := by
        rw [← hlen]; simp
      have hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
          (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b' :=
        Task.goal_consistent hgoalsat
      -- the literal written last belongs to the (total) goal
      have hmem : (⟨a.eff.var, a.eff.val⟩ : Lit (Fin n)) ∈ T.goal := by
        obtain ⟨b0, hb0⟩ := htot a.eff.var
        have h2 : (run T.init (π' ++ [a])) a.eff.var = b0 := hgoalsat ⟨a.eff.var, b0⟩ hb0
        have h3 : (run T.init (π' ++ [a])) a.eff.var = a.eff.val := by
          rw [run_append_singleton']; exact State.set_same _ _
        have hb0' : b0 = a.eff.val := by rw [← h2, h3]
        rw [← hb0']; exact hb0
      have hmem' : a.eff ∈ T.goal := hmem
      -- the prefix agrees with the final state away from `a.eff`'s variable
      have hagree : ∀ g ∈ T.goal, g.var ≠ a.eff.var → (run T.init π').Sat g := by
        intro g hg hgv
        have h1 : (run T.init (π' ++ [a])).Sat g := hgoalsat g hg
        rw [run_append_singleton'] at h1
        exact (sat_set_of_ne (l := a.eff) hgv).1 h1
      -- the prefix does not already satisfy the last literal
      have hkey : (run T.init π') a.eff.var ≠ a.eff.val := by
        intro hcontra
        have hgs : ∀ g ∈ T.goal, (run T.init π').Sat g := by
          intro g hg
          by_cases hgv : g.var = a.eff.var
          · have hmem2 : (⟨g.var, a.eff.val⟩ : Lit (Fin n)) ∈ T.goal := by
              rw [hgv]; exact hmem'
            have hvv : g.val = a.eff.val := hc g.var g.val a.eff.val hg hmem2
            exact (lit_eq_of_var_eq_of_val_eq hgv hvv).symm ▸ hcontra
          · exact hagree g hg hgv
        have h1 : Witness.minLen T ≤ π'.length := Witness.minLen_le ⟨hv', hgs⟩
        omega
      -- the reduced task is solved by the prefix
      have hT'solv : (Witness.restrictTask T a.eff).Solvable := by
        refine ⟨π', (valid_restrictTask_iff _).2 hv', ?_⟩
        intro g hg
        exact hagree g (Finset.mem_of_mem_erase hg) (by
          intro h
          have hmem2 : (⟨g.var, a.eff.val⟩ : Lit (Fin n)) ∈ T.goal := by
            rw [h]; exact hmem'
          have hvv : g.val = a.eff.val :=
            hc g.var g.val a.eff.val (Finset.mem_of_mem_erase hg) hmem2
          exact (Finset.ne_of_mem_erase hg) (lit_eq_of_var_eq_of_val_eq h hvv))
      refine ⟨a.eff, hmem', ?_⟩
      obtain ⟨σ, hσsol, hσlen⟩ := Witness.minLen_spec hT'solv
      obtain ⟨hσvalid, hσgoalsat⟩ := hσsol
      have hσvalid' : T.Valid T.init σ := (valid_restrictTask_iff _).1 hσvalid
      by_cases hlast : (run T.init σ).Sat a.eff
      · -- the reduced plan already solves the task
        have h1 : Witness.minLen T ≤ σ.length :=
          Witness.minLen_le ⟨hσvalid', fun g hg => by
            by_cases hge : g = a.eff
            · simpa [hge] using hlast
            · exact hσgoalsat g (by
                show g ∈ T.goal.erase a.eff
                exact Finset.mem_erase.mpr ⟨hge, hg⟩)⟩
        omega
      · -- otherwise the two states coincide and the last action can be appended
        have hstate : run T.init σ = run T.init π' := by
          funext v
          by_cases hv : v = a.eff.var
          · subst hv
            refine bool_eq_of_ne_of_ne hlast hkey
          · obtain ⟨b0, hb0⟩ := htot v
            have hb0ne : (⟨v, b0⟩ : Lit (Fin n)) ≠ a.eff := by
              intro h
              exact hv (by rw [← h])
            have h1 : (run T.init σ) v = b0 := hσgoalsat ⟨v, b0⟩ (by
              show (⟨v, b0⟩ : Lit (Fin n)) ∈ T.goal.erase a.eff
              exact Finset.mem_erase.mpr ⟨hb0ne, hb0⟩)
            have h2 : (run T.init π') v = b0 := hagree ⟨v, b0⟩ hb0 (by
              intro h
              exact hv h)
            rw [h1, h2]
        have hval : T.Valid T.init (σ ++ [a]) := by
          rw [valid_append_singleton']
          refine ⟨hσvalid', ha, ?_⟩
          rw [hstate]; exact hpre
        have hgs : ∀ g ∈ T.goal, (run T.init (σ ++ [a])).Sat g := by
          intro g hg
          have h1 := hgoalsat g hg
          rw [run_append_singleton', hstate]
          rw [run_append_singleton'] at h1
          exact h1
        have h1 : Witness.minLen T ≤ (σ ++ [a]).length := Witness.minLen_le ⟨hval, hgs⟩
        rw [List.length_append, List.length_singleton] at h1
        omega


/-- The same in the form `GR C` uses at a total goal: the increment is at most `1 * n`. -/
theorem exists_increment_le_n_of_total {n : ℕ} (hn : 1 ≤ n) {T : Task (Fin n)}
    (htot : ∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal)
    (hne : T.goal.Nonempty) (hT : T.Solvable) :
    ∃ l ∈ T.goal, Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l) + 1 * n := by
  obtain ⟨l, hl, hle⟩ := exists_increment_le_one_of_total htot hne hT
  exact ⟨l, hl, by omega⟩


/-! ### The exact split count: `#splits = |G| - |P₀|` -/


/-- "The run `h` has exactly `k` SPLIT steps".  The relation is indexed by the run proof because
the same action list can step from the same configuration either as a MOVE or as a SPLIT, so the
endpoints alone do not determine the count. -/
inductive SplitsTo {n : ℕ} {T : Task (Fin n)} :
    {P Pf : Cfg (Fin n)} → {π : List (Action (Fin n))} → TGRun T P π Pf → ℕ → Prop
  | nil (P : Cfg (Fin n)) : SplitsTo (TGRun.nil P) 0
  | cons_move {P P' Pf : Cfg (Fin n)} {a : Action (Fin n)} {π : List (Action (Fin n))}
      (ha : a ∈ T.acts) (hp : P.holds a.pre)
      (hfree : a.pre.var = a.eff.var ∨ P a.eff.var = none)
      (hP' : P' = (P.clear a.pre.var).set a.eff)
      {r : TGRun T P' π Pf} {k : ℕ} (hr : SplitsTo r k) :
      SplitsTo (TGRun.cons (TGStep.move ha hp hfree hP') r) k
  | cons_split {P P' Pf : Cfg (Fin n)} {a : Action (Fin n)} {π : List (Action (Fin n))}
      (ha : a ∈ T.acts) (hp : P.holds a.pre) (hfree : P a.eff.var = none)
      (hP' : P' = P.set a.eff)
      {r : TGRun T P' π Pf} {k : ℕ} (hr : SplitsTo r k) :
      SplitsTo (TGRun.cons (TGStep.split ha hp hfree hP') r) (k + 1)

/-- Every run has a number of SPLIT steps. -/
theorem SplitsTo.exists {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) : ∃ k, SplitsTo h k := by
  induction h with
  | nil P => exact ⟨0, SplitsTo.nil P⟩
  | @cons P P' Pf a π hstep hrest ih =>
      obtain ⟨k, hk⟩ := ih
      cases hstep with
      | move ha hp hfree hP' =>
          exact ⟨k, SplitsTo.cons_move ha hp hfree hP' hk⟩
      | split ha hp hfree hP' =>
          exact ⟨k + 1, SplitsTo.cons_split ha hp hfree hP' hk⟩

/-- **The exact split law.**  The token count at the end of a run is the count at the start plus
the number of SPLIT steps: every MOVE preserves the count and every SPLIT raises it by one. -/
theorem SplitsTo.tokenCount_eq_add {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} {h : TGRun T P π Pf} {k : ℕ} (hk : SplitsTo h k) :
    tokenCount Pf = tokenCount P + k := by
  induction hk with
  | nil P => simp
  | @cons_move P P' Pf a π ha hp hfree hP' r k hr ih =>
      have hc : tokenCount P' = tokenCount P := by
        rw [hP']; exact tokenCount_move hp hfree
      omega
  | @cons_split P P' Pf a π ha hp hfree hP' r k hr ih =>
      have hc : tokenCount P' = tokenCount P + 1 := by
        rw [hP']; exact tokenCount_split hfree
      omega

/-- **`#splits = |G| - |P₀|`**: a run that ends at the goal configuration has exactly
`|G| - tokenCount P` SPLIT steps.  This is the sharp form of "only the token count is
monotone": the cloning budget of a solving run is exactly `|G|`. -/
theorem exists_splits_eq_goal_card_sub {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf)
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') :
    ∃ k, SplitsTo h k ∧ k = T.goal.card - tokenCount P := by
  obtain ⟨k, hk⟩ := SplitsTo.exists h
  refine ⟨k, hk, ?_⟩
  have h1 := SplitsTo.tokenCount_eq_add hk
  rw [tokenCount_eq_goal_card_of_isGoal hgoal hc] at h1
  omega

/-- A solving run has at most `|G|` SPLIT steps, and `tokenCount P + #splits = |G|`. -/
theorem exists_splits_le_goal_card {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf)
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') :
    ∃ k, SplitsTo h k ∧ k ≤ T.goal.card ∧ tokenCount P + k = T.goal.card := by
  obtain ⟨k, hk, hk'⟩ := exists_splits_eq_goal_card_sub h hgoal hc
  refine ⟨k, hk, by omega, ?_⟩
  have h1 := SplitsTo.tokenCount_eq_add hk
  rw [tokenCount_eq_goal_card_of_isGoal hgoal hc] at h1
  omega


namespace Witness

/-- The number of SPLIT steps of a token-game run (well defined by `Nat.find` on the existence
of a `SplitsTo` derivation; no uniqueness proof is needed for the laws below). -/
noncomputable def splitCount {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) : ℕ := by
  classical
  exact Nat.find (SplitsTo.exists h)

theorem splitCount_spec {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) : SplitsTo h (splitCount h) := by
  classical
  exact Nat.find_spec (SplitsTo.exists h)

/-- **The exact split law**: the token count at the end of a run is the count at the start plus
the number of SPLIT steps. -/
theorem tokenCount_eq_add_splitCount {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) :
    tokenCount Pf = tokenCount P + splitCount h :=
  SplitsTo.tokenCount_eq_add (splitCount_spec h)

/-- **`#splits = |G| - |P₀|`**: a run that ends at the goal configuration has exactly
`|G| - tokenCount P` SPLIT steps.  This is the sharp form of "only the token count is
monotone": the cloning budget of a solving run is exactly `|G|`. -/
theorem splitCount_eq_goal_card_sub {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf)
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') :
    splitCount h = T.goal.card - tokenCount P := by
  have h1 := tokenCount_eq_add_splitCount h
  rw [tokenCount_eq_goal_card_of_isGoal hgoal hc] at h1
  omega

/-- A solving run has at most `|G|` SPLIT steps. -/
theorem splitCount_le_goal_card {n : ℕ} {T : Task (Fin n)} {P Pf : Cfg (Fin n)}
    {π : List (Action (Fin n))} (h : TGRun T P π Pf) (hgoal : IsGoal T Pf)
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') :
    splitCount h ≤ T.goal.card := by
  have h1 := splitCount_eq_goal_card_sub h hgoal hc
  omega

end Witness


/-! ### The non-empty-goal form: `GRne 1` and `GRne 2` are false -/


/-- The deletion-increment hypothesis at a **non-empty** goal: this is the repair of
`Witness.GR C`, which is vacuously false because the task with empty goal is solvable and has
no goal literal to delete. -/
def GRne (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, Witness.minLen T ≤ Witness.minLen (Witness.restrictTask T l) + C * n

theorem grGoal_nonempty : grGoal.Nonempty := by
  refine ⟨⟨0, true⟩, ?_⟩
  simp [grGoal]

theorem eng6Goal_nonempty : eng6Goal.Nonempty := by
  refine ⟨⟨0, false⟩, ?_⟩
  simp [eng6Goal]

/-- **`GRne 1` is false**: the `n = 4` witness has a non-empty goal and both its deletion
increments are `7 > 4`. -/
theorem not_GRne_one : ¬ GRne 1 := by
  intro hGR
  obtain ⟨l, hl, hle⟩ := hGR 4 grTask grTask_solvable ⟨⟨0, true⟩, by simp [grTask, grGoal]⟩
  rw [minLen_grTask] at hle
  simp only [grTask, grGoal, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · rw [minLen_grTask_del0] at hle; omega
  · rw [minLen_grTask_del1] at hle; omega

/-- **`GRne 2` is false**: the `n = 6` engine witness has a non-empty goal and every deletion
increment is at least `14 > 12`. -/
theorem not_GRne_two : ¬ GRne 2 := by
  intro hGR
  obtain ⟨l, hl, hle⟩ :=
    hGR 6 eng6Task eng6Task_solvable ⟨⟨0, false⟩, by simp [eng6Task, eng6Goal]⟩
  rw [minLen_eng6Task] at hle
  simp only [eng6Task, eng6Goal, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · rw [minLen_eng6Task_del0] at hle; omega
  · rw [minLen_eng6Task_del2] at hle; omega
  · rw [minLen_eng6Task_del5] at hle; omega


end Strips11

/-! ### Axiom check for the results of this file -/

#print axioms Strips11.tokenCount_update
#print axioms Strips11.tokenCount_le_of_tgRun
#print axioms Strips11.tokenCount_le_goal_card
#print axioms Strips11.occupied_set_nonincreasing
#print axioms Strips11.occupied_set_nonincreasing_count_preserved
#print axioms Strips11.run_append_singleton'
#print axioms Strips11.valid_append_singleton'
#print axioms Strips11.minLen_le_succ_of_usable_producer
#print axioms Strips11.Witness.reach_spec
#print axioms Strips11.Witness.solvesWithin_spec
#print axioms Strips11.Witness.minLen_eq_of_solvesWithin
#print axioms Strips11.exists_increment_le_one_of_total
#print axioms Strips11.Witness.splitCount_eq_goal_card_sub
#print axioms Strips11.Witness.tokenCount_eq_add_splitCount
#print axioms Strips11.not_GR_one
#print axioms Strips11.not_GR_two
#print axioms Strips11.not_GRne_one
#print axioms Strips11.not_GRne_two
