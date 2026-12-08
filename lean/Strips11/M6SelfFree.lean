/-
  **`NoSelf` IS WLOG: every STRIPS-1-1 task is length-equivalent to a task in which no action
  writes the variable it reads.**  (swarm smw9u7ohw, member m6, direction 8.)

  The tree uses `M2Delta.NoSelf T` (`∀ a ∈ T.acts, a.pre.var ≠ a.eff.var`) as a HYPOTHESIS in
  `SrcChain`, `M2Delta`, `M4Lip`, `GateFree`, `GatePos`, `GateScope`, `CoreRank`, `Kernel`, and
  `M2Delta`'s own comment says "self-flips are eliminable at no cost in length" — but no theorem in
  the tree states or proves that elimination.  This file does, and the elimination is total for
  `n ≥ 2`:

      exists_noSelf_minLen_eq : (2 ≤ n) → ∀ T : Task (Fin n), ∃ T',
          M2Delta.NoSelf T' ∧ T'.init = T.init ∧ T'.goal = T.goal ∧ minLen T' = minLen T

  **The dictionary reason.**  For an effect literal `e = (v,c)` the blocker is
  `B(T,e) = {S | ∀ l ∈ preLit T e, ¬ S ⊨ l}`.  A real move writing `e` starts at a state with
  `S v = ¬c`; there a preliminary `(v,c)` in `preLit T e` is *false* (irrelevant), while a
  preliminary `(v,¬c)` is *true* (so the write is enabled unconditionally, and the whole blocker is
  spent on the no-op half `{S | S v = c}`).  Hence, on the tails that matter,

  * `(v,c) ∈ preLit T e` can be deleted, and
  * `(v,¬c) ∈ preLit T e` can be replaced by a contradictory pair on some other variable `u`,
    which is satisfied at every state and reads no variable of `e`.

  Both replacements leave the real-move relation unchanged, and with them every precondition of the
  task reads a variable different from its effect.  So `NoSelf` costs nothing, and a bound of the
  form `minLen T ≤ c` or `wcnt π v ≤ p v` proved for self-free tasks holds for ALL tasks
  (`classMax_selfFree`, `profile_selfFree`, `n ≥ 2`).  What does NOT transfer is any further
  task-level hypothesis (`SrcMap`, `NoGate`, `Bip.Unipolar`, ...): `sfTask` changes the action set,
  so those stay genuine class hypotheses.

  Consequences recorded here:

      classMax_selfFree : (∀ T, Solvable → minLen T ≤ c) ↔ (∀ T, NoSelf T → Solvable → minLen T ≤ c)
      exists_noSelf_wcnt : the replacement preserves the EFFECT LIST of a shortest plan, so every
                           flip count `wcnt π v` is preserved (`P2n` may be searched self-free)
      noSelf_src_vars : in a self-free task a blocker never constrains its own effect variable, so
                        the data of a task up to real moves is a family of pairs `(src0 e, src1 e)`
                        of OTHER variables — the reduced search space for finite searches.

  A SECOND normal form, independent of the first: **the goal may be taken TOTAL** (one literal per
  variable, i.e. a single state), because adding goal literals can only lengthen a shortest plan
  (`minLen_le_of_goal_superset`, `exists_totalGoal_minLen_ge`).  So the class maximum of `minLen` is
  attained among tasks that are self-free AND have a one-state goal -- the search space that the
  tree's `ClassMax` enumerations used without a proof.

  The pivot both normal forms share is `minLen_eq_of_realTog`: `minLen` depends on a task only
  through its real-move relation, so a replacement may change the action set freely.

  A THIRD normal form: **`init = 0ⁿ` is WLOG.**  Complementing a set of variables (`cx f`) acts on
  states, literals, actions and tasks, commutes with `step` (`cx_set`) and with `run` (`cx_run`),
  preserves `Sat` (`sat_cxLit`), is an involution on tasks (`cxTask_cxTask`) and therefore preserves
  `minLen` (`minLen_cxTask`).  Composing the last two normal forms gives

      classMax_at_zero : (∀ T, Solvable → minLen T ≤ c) ↔
          ∀ (A : Finset (Action (Fin n))) (g : State (Fin n)),
            (the task with init = 0ⁿ, goal = the total goal of g, actions A) solvable →
              minLen (that task) ≤ c

  i.e. `max over (acts, init, goal) of minLen = max over (acts, g) of dist_A(0ⁿ, g)`: the exhaustive
  search for the class maximum is over ACTION SETS AND ONE GOAL STATE.  This is the statement
  HANDOFF addendum 280(5) records as a proof sketch and asks for as a theorem before the next sweep.

  SHARPNESS.  `2 ≤ n` cannot be dropped: at `n = 1` a self-free task has NO actions at all
  (`noSelf_one_acts_eq_empty`), while a one-variable task with a self-reading action has `minLen = 1`.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
-/
import Strips11.BlockDict
import Strips11.DetEffect
import Strips11.M2Delta

set_option maxHeartbeats 1000000

namespace Strips11
namespace M6SelfFree

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  Real moves, and what "enabled" costs at a tail that matters -/

/-- The write `e` is a **real move** at `S`: it is possible and it changes the state. -/
def RealTog (T : Task (Fin n)) (S : State (Fin n)) (e : Lit (Fin n)) : Prop :=
  BlockDict.Enabled T e S ∧ BlockDict.togStep S e ≠ S

theorem realTog_iff (T : Task (Fin n)) (S : State (Fin n)) (e : Lit (Fin n)) :
    RealTog T S e ↔ BlockDict.Enabled T e S ∧ ¬ S.Sat e := by
  unfold RealTog
  rw [BlockDict.togStep_def]
  have h : S.set e ≠ S ↔ ¬ S.Sat e := by
    constructor
    · intro h hs
      exact h (State.set_eq_self hs)
    · intro h heq
      apply h
      show S e.var = e.val
      rw [← heq]
      exact State.set_same S e
  rw [h]

/-- At a state that does not satisfy `e`, the twin literal holds. -/
theorem sat_twin_of_not_sat {S : State (Fin n)} {e : Lit (Fin n)} (h : ¬ S.Sat e) :
    S.Sat (Lit.twin e) := by
  obtain ⟨v, b⟩ := e
  simp only [State.Sat, Lit.twin] at h ⊢
  revert h
  cases S v <;> cases b <;> simp

/-- At a state that does not satisfy `e`, its value is the twin's. -/
theorem val_eq_not_of_not_sat {S : State (Fin n)} {e : Lit (Fin n)} (h : ¬ S.Sat e) :
    S e.var = !e.val := by
  obtain ⟨v, b⟩ := e
  simp only [State.Sat] at h ⊢
  revert h
  cases S v <;> cases b <;> simp

/-- `Enabled` of a task built from a profile. -/
theorem enabled_ofPre_iff {i : State (Fin n)} {g : Finset (Lit (Fin n))}
    {L : Lit (Fin n) → Finset (Lit (Fin n))} (e : Lit (Fin n)) (S : State (Fin n)) :
    BlockDict.Enabled (BlockDict.ofPre i g L) e S ↔ ∃ l ∈ L e, S.Sat l := by
  rw [BlockDict.Enabled, BlockDict.preLit_ofPre]

/-- A two-element set of literals on one variable always contains a satisfied literal. -/
theorem exists_sat_pair (u : Fin n) (S : State (Fin n)) :
    ∃ l ∈ ({(⟨u, false⟩ : Lit (Fin n)), ⟨u, true⟩} : Finset (Lit (Fin n))), S.Sat l := by
  by_cases h : S u = true
  · exact ⟨⟨u, true⟩, by simp, by simpa [State.Sat] using h⟩
  · have h' : S u = false := by simpa using h
    exact ⟨⟨u, false⟩, by simp, by simpa [State.Sat] using h'⟩

/-! ### §2  The self-free replacement -/

/-- A variable different from `v`, available as soon as `n ≥ 2`. -/
def alt (hn : 2 ≤ n) (v : Fin n) : Fin n :=
  if v = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem alt_ne (hn : 2 ≤ n) (v : Fin n) : alt hn v ≠ v := by
  unfold alt
  split_ifs with h
  · rw [h]
    intro hh
    have hv := congrArg Fin.val hh
    simp at hv
  · intro hh
    exact h hh.symm

/-- **The self-free precondition profile** of a task. -/
def sfPre (hn : 2 ≤ n) (T : Task (Fin n)) (e : Lit (Fin n)) : Finset (Lit (Fin n)) :=
  if Lit.twin e ∈ BlockDict.preLit T e then
    {(⟨alt hn e.var, false⟩ : Lit (Fin n)), ⟨alt hn e.var, true⟩}
  else (BlockDict.preLit T e).filter (fun l => l.var ≠ e.var)

/-- The **self-free replacement** of `T`: same init, same goal, self-free preconditions. -/
def sfTask (hn : 2 ≤ n) (T : Task (Fin n)) : Task (Fin n) :=
  BlockDict.ofPre T.init T.goal (sfPre hn T)

@[simp] theorem sfTask_init (hn : 2 ≤ n) (T : Task (Fin n)) : (sfTask hn T).init = T.init := rfl

@[simp] theorem sfTask_goal (hn : 2 ≤ n) (T : Task (Fin n)) : (sfTask hn T).goal = T.goal := rfl

theorem preLit_sfTask (hn : 2 ≤ n) (T : Task (Fin n)) (e : Lit (Fin n)) :
    BlockDict.preLit (sfTask hn T) e = sfPre hn T e :=
  BlockDict.preLit_ofPre _ _ _ e

/-- **The replacement is self-free.** -/
theorem noSelf_sfTask (hn : 2 ≤ n) (T : Task (Fin n)) : M2Delta.NoSelf (sfTask hn T) := by
  intro a ha
  have hpre : a.pre ∈ sfPre hn T a.eff := by
    rw [← preLit_sfTask hn T a.eff]
    exact (BlockDict.mem_acts_iff_preLit (sfTask hn T) a).1 ha
  by_cases hmem : Lit.twin a.eff ∈ BlockDict.preLit T a.eff
  · simp only [sfPre, hmem, if_true, Finset.mem_insert, Finset.mem_singleton] at hpre
    rcases hpre with h | h
    · rw [h]
      exact alt_ne hn a.eff.var
    · rw [h]
      exact alt_ne hn a.eff.var
  · simp only [sfPre, hmem, if_false, Finset.mem_filter] at hpre
    exact hpre.2

/-! ### §3  The real-move relation is unchanged -/

theorem enabled_sfTask_iff (hn : 2 ≤ n) (T : Task (Fin n)) (e : Lit (Fin n))
    (S : State (Fin n)) (hS : ¬ S.Sat e) :
    BlockDict.Enabled (sfTask hn T) e S ↔ BlockDict.Enabled T e S := by
  show (∃ l ∈ BlockDict.preLit (sfTask hn T) e, S.Sat l) ↔
    ∃ l ∈ BlockDict.preLit T e, S.Sat l
  rw [preLit_sfTask]
  by_cases hmem : Lit.twin e ∈ BlockDict.preLit T e
  · have hsp : sfPre hn T e = {(⟨alt hn e.var, false⟩ : Lit (Fin n)), ⟨alt hn e.var, true⟩} := by
      simp only [sfPre, hmem, if_true]
    rw [hsp]
    exact ⟨fun _ => ⟨Lit.twin e, hmem, sat_twin_of_not_sat hS⟩,
      fun _ => exists_sat_pair _ S⟩
  · have hsp : sfPre hn T e = (BlockDict.preLit T e).filter (fun l => l.var ≠ e.var) := by
      simp only [sfPre, hmem, if_false]
    rw [hsp]
    constructor
    · rintro ⟨l, hl, hs⟩
      exact ⟨l, (Finset.mem_filter.1 hl).1, hs⟩
    · rintro ⟨l, hl, hs⟩
      refine ⟨l, Finset.mem_filter.2 ⟨hl, ?_⟩, hs⟩
      intro hvar
      apply hmem
      have hlv : l.val = !e.val := by
        have h1 : S l.var = l.val := hs
        rw [hvar, val_eq_not_of_not_sat hS] at h1
        exact h1.symm
      obtain ⟨u, b⟩ := l
      simp only at hvar hlv hl
      rw [hvar, hlv] at hl
      simpa [Lit.twin] using hl

/-- **The move relation is preserved**: `sfTask` has exactly the real moves of `T`. -/
theorem realTog_sfTask_iff (hn : 2 ≤ n) (T : Task (Fin n)) (S : State (Fin n))
    (e : Lit (Fin n)) : RealTog (sfTask hn T) S e ↔ RealTog T S e := by
  rw [realTog_iff, realTog_iff]
  constructor
  · rintro ⟨hen, hns⟩
    exact ⟨(enabled_sfTask_iff hn T e S hns).1 hen, hns⟩
  · rintro ⟨hen, hns⟩
    exact ⟨(enabled_sfTask_iff hn T e S hns).2 hen, hns⟩

/-! ### §4  Plans transfer, effect list and all -/

theorem run_cons (s : State (Fin n)) (a : Action (Fin n)) (t : List (Action (Fin n))) :
    run s (a :: t) = run (step s a) t := rfl

/-- **Plan transfer.**  A no-op-free plan of `T` from `s` is a plan of any task with the same real
moves, with the same length, the same effect list, and the same final state. -/
theorem transfer {T T' : Task (Fin n)}
    (hmove : ∀ (S : State (Fin n)) (e : Lit (Fin n)), RealTog T' S e ↔ RealTog T S e) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π → NoOpFree s π →
      ∃ π' : List (Action (Fin n)), T'.Valid s π' ∧ π'.length = π.length ∧
        π'.map (fun a => a.eff) = π.map (fun a => a.eff) ∧ run s π' = run s π := by
  intro s π
  induction π generalizing s with
  | nil => intro _ _; exact ⟨[], trivial, rfl, rfl, rfl⟩
  | cons a t ih =>
      intro hval hnoop
      obtain ⟨ha, hpre, hrest⟩ := hval
      have hnotSat : ¬ s.Sat a.eff := hnoop [] t a rfl
      have hen : BlockDict.Enabled T a.eff s :=
        (BlockDict.enabled_iff_acts T a.eff s).2 ⟨a, ha, rfl, hpre⟩
      have hreal : RealTog T s a.eff := (realTog_iff T s a.eff).2 ⟨hen, hnotSat⟩
      have hen' : BlockDict.Enabled T' a.eff s := ((hmove s a.eff).2 hreal).1
      obtain ⟨a', ha', heff', hpre'⟩ := (BlockDict.enabled_iff_acts T' a.eff s).1 hen'
      have hnoopT : NoOpFree (step s a) t := by
        intro π₁ π₂ b hdec hsat
        have h' := hnoop (a :: π₁) π₂ b (by rw [hdec, List.cons_append])
        rw [run_cons] at h'
        exact h' hsat
      obtain ⟨π', hval', hlen', heffs, hrun'⟩ := ih (step s a) hrest hnoopT
      have hst : step s a' = step s a := by rw [step, step, heff']
      refine ⟨a' :: π', ⟨ha', hpre', ?_⟩, ?_, ?_, ?_⟩
      · rw [hst]; exact hval'
      · simp only [List.length_cons, hlen']
      · simp only [List.map_cons, heff', heffs]
      · simp only [run, hst, hrun']

/-- **Solvability transfers** along a real-move-preserving pair of tasks. -/
theorem solvable_of_transfer {T T' : Task (Fin n)}
    (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal)
    (hmove : ∀ (S : State (Fin n)) (e : Lit (Fin n)), RealTog T' S e ↔ RealTog T S e)
    (h : T.Solvable) : T'.Solvable := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec h
  have hnoop := DetEffect.noOpFree_of_shortest hsol hlen
  obtain ⟨π', hval', _, _, hrun'⟩ := transfer hmove T.init π hsol.1 hnoop
  refine ⟨π', ?_, ?_⟩
  · rw [hinit]; exact hval'
  · intro l hl
    have hlg : l ∈ T.goal := by rw [← hgoal]; exact hl
    have hs := hsol.2 l hlg
    rw [← hrun'] at hs
    rwa [hinit]

/-- **Length monotonicity** of a real-move-preserving replacement. -/
theorem minLen_le_of_transfer {T T' : Task (Fin n)}
    (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal)
    (hmove : ∀ (S : State (Fin n)) (e : Lit (Fin n)), RealTog T' S e ↔ RealTog T S e)
    (h : T.Solvable) : Witness.minLen T' ≤ Witness.minLen T := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec h
  have hnoop := DetEffect.noOpFree_of_shortest hsol hlen
  obtain ⟨π', hval', hlen', _, hrun'⟩ := transfer hmove T.init π hsol.1 hnoop
  have hsol' : T'.Solves π' := by
    refine ⟨?_, ?_⟩
    · rw [hinit]; exact hval'
    · intro l hl
      have hlg : l ∈ T.goal := by rw [← hgoal]; exact hl
      have hs := hsol.2 l hlg
      rw [← hrun'] at hs
      rwa [hinit]
  have hle := Witness.minLen_le hsol'
  omega

/-- **`minLen` is a function of the real-move relation** (plus init and goal): two tasks with the
same initial state, the same goal and the same real moves have the same shortest plan length. -/
theorem minLen_eq_of_realTog {T T' : Task (Fin n)}
    (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal)
    (hmove : ∀ (S : State (Fin n)) (e : Lit (Fin n)), RealTog T' S e ↔ RealTog T S e) :
    Witness.minLen T' = Witness.minLen T := by
  by_cases h : T.Solvable
  · have h1 := minLen_le_of_transfer hinit hgoal hmove h
    have h2 := minLen_le_of_transfer (T := T') (T' := T) hinit.symm hgoal.symm
      (fun S e => (hmove S e).symm) (solvable_of_transfer hinit hgoal hmove h)
    omega
  · have h' : ¬ T'.Solvable := by
      intro hs
      exact h (solvable_of_transfer (T := T') (T' := T) hinit.symm hgoal.symm
        (fun S e => (hmove S e).symm) hs)
    rw [Witness.minLen_eq_zero_of_not_solvable h,
      Witness.minLen_eq_zero_of_not_solvable h']

/-- The self-free replacement of a solvable task is solvable. -/
theorem solvable_sfTask (hn : 2 ≤ n) (T : Task (Fin n)) (h : T.Solvable) :
    (sfTask hn T).Solvable :=
  solvable_of_transfer (T := T) (T' := sfTask hn T) rfl rfl (realTog_sfTask_iff hn T) h

/-- Solvability is preserved both ways. -/
theorem solvable_sfTask_iff (hn : 2 ≤ n) (T : Task (Fin n)) :
    (sfTask hn T).Solvable ↔ T.Solvable :=
  ⟨fun h => solvable_of_transfer (T := sfTask hn T) (T' := T) rfl.symm rfl.symm
      (fun S e => (realTog_sfTask_iff hn T S e).symm) h,
    solvable_sfTask hn T⟩

/-- **THE NORMAL FORM: `NoSelf` is WLOG.**  Every task on `n ≥ 2` variables has a self-free
replacement with the same initial state, the same goal and the same shortest plan length. -/
theorem minLen_sfTask (hn : 2 ≤ n) (T : Task (Fin n)) :
    Witness.minLen (sfTask hn T) = Witness.minLen T := by
  by_cases h : T.Solvable
  · have h1 : Witness.minLen (sfTask hn T) ≤ Witness.minLen T :=
      minLen_le_of_transfer rfl rfl (realTog_sfTask_iff hn T) h
    have h2 : Witness.minLen T ≤ Witness.minLen (sfTask hn T) :=
      minLen_le_of_transfer (T := sfTask hn T) (T' := T) rfl.symm rfl.symm
        (fun S e => (realTog_sfTask_iff hn T S e).symm) (solvable_sfTask hn T h)
    omega
  · have h' : ¬ (sfTask hn T).Solvable := fun hs => h ((solvable_sfTask_iff hn T).1 hs)
    rw [Witness.minLen_eq_zero_of_not_solvable h,
      Witness.minLen_eq_zero_of_not_solvable h']

/-- **THE NORMAL FORM: `NoSelf` is WLOG.**  Every task on `n ≥ 2` variables has a self-free
replacement with the same initial state, the same goal and the same shortest plan length. -/
theorem exists_noSelf_minLen_eq (hn : 2 ≤ n) (T : Task (Fin n)) :
    ∃ T' : Task (Fin n), M2Delta.NoSelf T' ∧ T'.init = T.init ∧ T'.goal = T.goal ∧
      Witness.minLen T' = Witness.minLen T :=
  ⟨sfTask hn T, noSelf_sfTask hn T, rfl, rfl, minLen_sfTask hn T⟩

/-! ### §5  Consequences -/

/-- **The class maximum may be sought in the self-free class.** -/
theorem classMax_selfFree (hn : 2 ≤ n) (c : ℕ) :
    (∀ T : Task (Fin n), T.Solvable → Witness.minLen T ≤ c) ↔
      (∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable → Witness.minLen T ≤ c) := by
  constructor
  · intro h T _ hs; exact h T hs
  · intro h T hs
    have hs' : (sfTask hn T).Solvable := solvable_sfTask hn T hs
    have hle := h (sfTask hn T) (noSelf_sfTask hn T) hs'
    rwa [minLen_sfTask hn T] at hle

/-- **A shortest plan of the self-free replacement has the same flip counts.**  The transfer keeps
the effect list, so every `wcnt` is preserved: the profile question may be attacked self-free. -/
theorem exists_noSelf_wcnt (hn : 2 ≤ n) (T : Task (Fin n)) (h : T.Solvable) :
    ∃ π' : List (Action (Fin n)), (sfTask hn T).Solves π' ∧
      π'.length = Witness.minLen (sfTask hn T) ∧
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
        π'.map (fun a => a.eff) = π.map (fun a => a.eff) := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec h
  have hnoop := DetEffect.noOpFree_of_shortest hsol hlen
  obtain ⟨π', hval', hlen', heffs, hrun'⟩ := transfer (realTog_sfTask_iff hn T) T.init π hsol.1 hnoop
  have hsol' : (sfTask hn T).Solves π' := by
    refine ⟨by rwa [sfTask_init], ?_⟩
    intro l hl
    have hlg : l ∈ T.goal := by rwa [sfTask_goal hn T] at hl
    have hs := hsol.2 l hlg
    rwa [← hrun'] at hs
  have hmin : π'.length = Witness.minLen (sfTask hn T) := by
    rw [minLen_sfTask hn T]
    omega
  exact ⟨π', hsol', hmin, π, hsol, hlen, heffs⟩

/-- **`src0`/`src1` of a self-free task avoid the effect variable.** -/
theorem noSelf_src_vars {T : Task (Fin n)} (h : M2Delta.NoSelf T) (e : Lit (Fin n)) :
    e.var ∉ BlockDict.src0 T e ∧ e.var ∉ BlockDict.src1 T e := by
  constructor
  · intro hmem
    have hpre : (⟨e.var, false⟩ : Lit (Fin n)) ∈ BlockDict.preLit T e := BlockDict.mem_src0.1 hmem
    have hact : (⟨⟨e.var, false⟩, e⟩ : Action (Fin n)) ∈ T.acts :=
      BlockDict.exists_act_of_mem_preLit hpre
    exact h _ hact rfl
  · intro hmem
    have hpre : (⟨e.var, true⟩ : Lit (Fin n)) ∈ BlockDict.preLit T e := BlockDict.mem_src1.1 hmem
    have hact : (⟨⟨e.var, true⟩, e⟩ : Action (Fin n)) ∈ T.acts :=
      BlockDict.exists_act_of_mem_preLit hpre
    exact h _ hact rfl

/-- **Flip counts are read off the effect list**, so equal effect lists have equal profiles. -/
theorem wcnt_congr {π π' : List (Action (Fin n))}
    (h : π.map (fun a => a.eff) = π'.map (fun a => a.eff)) (v : Fin n) :
    M2Delta.wcnt π v = M2Delta.wcnt π' v := by
  have key : ∀ (l : List (Action (Fin n))) (l' : List (Lit (Fin n))),
      l.map (fun a => a.eff) = l' →
      M2Delta.wcnt l v = (l'.filter (fun e => e.var = v)).length := by
    intro l
    induction l with
    | nil =>
        intro l' h'
        cases l' with
        | nil => rfl
        | cons _ _ => simp at h'
    | cons a t ih =>
        intro l' h'
        cases l' with
        | nil => simp at h'
        | cons e es =>
            simp only [List.map_cons, List.cons.injEq] at h'
            obtain ⟨rfl, h2⟩ := h'
            simp only [M2Delta.wcnt, List.filter_cons]
            split
            · simp only [List.length_cons, Nat.succ.injEq]
              exact ih es h2
            · exact ih es h2
  rw [key π (π.map (fun a => a.eff)) rfl, key π' (π'.map (fun a => a.eff)) rfl, h]

/-- **A shortest plan of a solvable task is a shortest plan of the self-free replacement, with the
same flip counts.**  Hence `P2n` may be searched in the self-free class. -/
theorem exists_noSelf_wcnt_eq (hn : 2 ≤ n) (T : Task (Fin n))
    (π : List (Action (Fin n))) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∃ π' : List (Action (Fin n)), (sfTask hn T).Solves π' ∧
      π'.length = Witness.minLen (sfTask hn T) ∧
      π'.map (fun a => a.eff) = π.map (fun a => a.eff) ∧
      ∀ v, M2Delta.wcnt π' v = M2Delta.wcnt π v := by
  have hnoop := DetEffect.noOpFree_of_shortest hsol hlen
  obtain ⟨π', hval', hlen', heffs, hrun'⟩ :=
    transfer (realTog_sfTask_iff hn T) T.init π hsol.1 hnoop
  have hsol' : (sfTask hn T).Solves π' := by
    refine ⟨by rwa [sfTask_init], ?_⟩
    intro l hl
    have hlg : l ∈ T.goal := by rwa [sfTask_goal hn T] at hl
    have hs := hsol.2 l hlg
    rwa [← hrun'] at hs
  have hmin : π'.length = Witness.minLen (sfTask hn T) := by
    rw [minLen_sfTask hn T]
    omega
  exact ⟨π', hsol', hmin, heffs, fun v => wcnt_congr heffs v⟩

/-- **The reduced dictionary is realised self-free.**  Any family of blocking subcubes that
constrains only OTHER variables is the blocking structure of a self-free task.  With
`noSelf_src_vars` this pins the reduced search space for finite searches over tasks. -/
theorem exists_noSelf_task_blocking (init : State (Fin n)) (goal : Finset (Lit (Fin n)))
    (P : Lit (Fin n) → Finset (Lit (Fin n)))
    (hvar : ∀ (e l : Lit (Fin n)), l ∈ P e → l.var ≠ e.var) :
    ∃ T : Task (Fin n), M2Delta.NoSelf T ∧ T.init = init ∧ T.goal = goal ∧
      ∀ (e : Lit (Fin n)) (S : State (Fin n)),
        BlockDict.Blocked T e S ↔ ∀ l ∈ P e, S.Sat (Lit.twin l) := by
  classical
  refine ⟨BlockDict.ofPre init goal P, ?_, rfl, rfl, ?_⟩
  · intro a ha
    rw [BlockDict.mem_acts_iff_preLit, BlockDict.preLit_ofPre] at ha
    exact hvar a.eff a.pre ha
  · intro e S
    rw [BlockDict.blocked_iff_lits, BlockDict.blockLits, BlockDict.preLit_ofPre]
    constructor
    · intro h l hl
      exact h (Lit.twin l) (Finset.mem_image.2 ⟨l, hl, rfl⟩)
    · rintro h l hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
      exact h l' hl'

/-- **The reduced search space, in the tree's `src0`/`src1` vocabulary.**  Every family of pairs of
variable sets `(s0 e, s1 e)` avoiding `e.var` is realised, by a self-free task, as its blocking
dictionary: `src0 T e = s0 e`, `src1 T e = s1 e`.  Together with `noSelf_src_vars` this says the real
moves of self-free tasks are exactly the families of pairs of OTHER variables. -/
theorem exists_noSelf_task_src (init : State (Fin n)) (goal : Finset (Lit (Fin n)))
    (s0 s1 : Lit (Fin n) → Finset (Fin n)) (hvar : ∀ e, e.var ∉ s0 e ∪ s1 e) :
    ∃ T : Task (Fin n), M2Delta.NoSelf T ∧ T.init = init ∧ T.goal = goal ∧
      (∀ e, BlockDict.src0 T e = s0 e) ∧ (∀ e, BlockDict.src1 T e = s1 e) ∧
      ∀ (e : Lit (Fin n)) (S : State (Fin n)), BlockDict.Enabled T e S ↔
        ¬ ((∀ u ∈ s0 e, S u = true) ∧ (∀ u ∈ s1 e, S u = false)) := by
  classical
  set L : Lit (Fin n) → Finset (Lit (Fin n)) := fun e =>
    ((s0 e).image (fun u => (⟨u, false⟩ : Lit (Fin n)))) ∪
    ((s1 e).image (fun u => (⟨u, true⟩ : Lit (Fin n)))) with hL
  have hsrc0 : ∀ e, BlockDict.src0 (BlockDict.ofPre init goal L) e = s0 e := by
    intro e
    ext u
    rw [BlockDict.mem_src0, BlockDict.preLit_ofPre, hL]
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h' | h'
      · obtain ⟨u', hu', he⟩ := Finset.mem_image.1 h'
        simp only [Lit.mk.injEq] at he
        rwa [← he.1]
      · obtain ⟨u', hu', he⟩ := Finset.mem_image.1 h'
        simp only [Lit.mk.injEq] at he
        exact absurd he.2 (by simp)
    · intro h
      exact Finset.mem_union.2 (Or.inl (Finset.mem_image.2 ⟨u, h, rfl⟩))
  have hsrc1 : ∀ e, BlockDict.src1 (BlockDict.ofPre init goal L) e = s1 e := by
    intro e
    ext u
    rw [BlockDict.mem_src1, BlockDict.preLit_ofPre, hL]
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h' | h'
      · obtain ⟨u', hu', he⟩ := Finset.mem_image.1 h'
        simp only [Lit.mk.injEq] at he
        exact absurd he.2 (by simp)
      · obtain ⟨u', hu', he⟩ := Finset.mem_image.1 h'
        simp only [Lit.mk.injEq] at he
        rwa [← he.1]
    · intro h
      exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨u, h, rfl⟩))
  have hnoself : M2Delta.NoSelf (BlockDict.ofPre init goal L) := by
    intro a ha
    have hpre : a.pre ∈ L a.eff := by
      rw [← BlockDict.preLit_ofPre init goal L]
      exact (BlockDict.mem_acts_iff_preLit _ a).1 ha
    rw [hL] at hpre
    rcases Finset.mem_union.1 hpre with h | h
    · obtain ⟨u, hu, he⟩ := Finset.mem_image.1 h
      rw [← he]
      intro hcontra
      exact hvar a.eff (hcontra ▸ Finset.mem_union.2 (Or.inl hu))
    · obtain ⟨u, hu, he⟩ := Finset.mem_image.1 h
      rw [← he]
      intro hcontra
      exact hvar a.eff (hcontra ▸ Finset.mem_union.2 (Or.inr hu))
  refine ⟨BlockDict.ofPre init goal L, hnoself, rfl, rfl, hsrc0, hsrc1, ?_⟩
  intro e S
  have hiff : BlockDict.Enabled (BlockDict.ofPre init goal L) e S ↔
      ¬ BlockDict.Blocked (BlockDict.ofPre init goal L) e S := by
    constructor
    · intro h hb
      exact (BlockDict.not_enabled_iff_blocked _ e S).2 hb h
    · intro h
      exact Classical.byContradiction fun hb =>
        h ((BlockDict.not_enabled_iff_blocked _ e S).1 hb)
  rw [hiff, BlockDict.blocked_iff_vars, hsrc0 e, hsrc1 e]

/-- **Flip-profile bounds transfer out of the self-free class.**  If every self-free task has a
shortest plan writing each variable `v` at most `p v` times, then so does every task (`n ≥ 2`).
This is the `P2n`-shaped corollary of the normal form: `P2n` may be attacked self-free. -/
theorem profile_selfFree (hn : 2 ≤ n) (p : Fin n → ℕ) :
    (∀ T : Task (Fin n), M2Delta.NoSelf T → ∀ π, T.Solves π →
        π.length = Witness.minLen T → ∀ v, M2Delta.wcnt π v ≤ p v) ↔
      (∀ T : Task (Fin n), ∀ π, T.Solves π →
        π.length = Witness.minLen T → ∀ v, M2Delta.wcnt π v ≤ p v) := by
  constructor
  · intro h T π hsol hlen v
    obtain ⟨π', hsol', hmin', _, hwcnt⟩ := exists_noSelf_wcnt_eq hn T π hsol hlen
    rw [← hwcnt v]
    exact h (sfTask hn T) (noSelf_sfTask hn T) π' hsol' hmin' v
  · intro h T _ π hsol hlen v
    exact h T π hsol hlen v

/-! ### §6  Second normal form: the goal may be taken TOTAL -/

/-- Applicability does not see the goal. -/
theorem valid_iff_of_acts {T T' : Task (Fin n)} (ha : T'.acts = T.acts)
    {s : State (Fin n)} {π : List (Action (Fin n))} : T'.Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => exact Iff.rfl
  | cons a t ih => simp only [Task.Valid, ih, ha]

/-- **Adding goal literals can only lengthen the shortest plan.** -/
theorem minLen_le_of_goal_superset {T T' : Task (Fin n)} (hi : T'.init = T.init)
    (ha : T'.acts = T.acts) (hg : T.goal ⊆ T'.goal) (h : T'.Solvable) :
    Witness.minLen T ≤ Witness.minLen T' := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec h
  have hsolT : T.Solves π := by
    refine ⟨?_, ?_⟩
    · rw [← hi]
      exact (valid_iff_of_acts ha).1 hsol.1
    · intro l hl
      rw [← hi]
      exact hsol.2 l (hg hl)
  have := Witness.minLen_le hsolT
  omega

/-- **THE SECOND NORMAL FORM: the goal may be taken total.**  Every solvable task is no longer than
the task with the same init and actions whose goal is the total assignment of the final state of a
shortest plan.  So the class maximum of `minLen` is attained among tasks with a ONE-STATE goal
(`n` goal literals, one per variable). -/
theorem exists_totalGoal_minLen_ge (T : Task (Fin n)) (h : T.Solvable) :
    ∃ (T' : Task (Fin n)) (s : State (Fin n)), T'.init = T.init ∧ T'.acts = T.acts ∧
      T'.goal = Finset.univ.image (fun v => (⟨v, s v⟩ : Lit (Fin n))) ∧
      T'.Solvable ∧ Witness.minLen T ≤ Witness.minLen T' := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec h
  have hgoal : ∀ l ∈ T.goal, (⟨l.var, run T.init π l.var⟩ : Lit (Fin n)) = l := by
    intro l hl
    obtain ⟨v, b⟩ := l
    have hv : run T.init π v = b := hsol.2 _ hl
    simp only [hv]
  set g : Finset (Lit (Fin n)) :=
    Finset.univ.image (fun v => (⟨v, run T.init π v⟩ : Lit (Fin n))) with hg
  have hinit : ({ T with goal := g } : Task (Fin n)).init = T.init := rfl
  have hact : ({ T with goal := g } : Task (Fin n)).acts = T.acts := rfl
  have hsol₂ : ({ T with goal := g } : Task (Fin n)).Solves π := by
    refine ⟨?_, ?_⟩
    · exact (valid_iff_of_acts (T := T) (T' := { T with goal := g }) (s := T.init) (π := π)
        hact).2 hsol.1
    · intro l hl
      rw [hg] at hl
      obtain ⟨v, _, he⟩ := Finset.mem_image.1 hl
      rw [← he]
  have hsub : T.goal ⊆ g := by
    intro l hl
    rw [hg]
    exact Finset.mem_image.2 ⟨l.var, Finset.mem_univ _, hgoal l hl⟩
  have hle : Witness.minLen T ≤ Witness.minLen ({ T with goal := g } : Task (Fin n)) :=
    minLen_le_of_goal_superset hinit hact hsub ⟨π, hsol₂⟩
  exact ⟨{ T with goal := g }, run T.init π, hinit, hact, hg, ⟨π, hsol₂⟩, hle⟩

/-! ### §6  Third normal form: variable complementation is an isometry, so `init = 0ⁿ` is WLOG -/

/-- Complementing the variables that are `true` in `f`. -/
def cx (f s : State (Fin n)) : State (Fin n) := fun v => s v != f v

/-- The same complementation on literals. -/
def cxLit (f : State (Fin n)) (l : Lit (Fin n)) : Lit (Fin n) := ⟨l.var, l.val != f l.var⟩

/-- The same complementation on actions. -/
def cxAct (f : State (Fin n)) (a : Action (Fin n)) : Action (Fin n) :=
  ⟨cxLit f a.pre, cxLit f a.eff⟩

/-- The same complementation on a whole task. -/
def cxTask (f : State (Fin n)) (T : Task (Fin n)) : Task (Fin n) where
  init := cx f T.init
  goal := T.goal.image (cxLit f)
  acts := T.acts.image (cxAct f)

theorem cx_zero (f : State (Fin n)) : cx f f = (fun _ => false : State (Fin n)) := by
  funext v
  simp only [cx]
  cases f v <;> rfl

theorem cx_cx (f s : State (Fin n)) : cx f (cx f s) = s := by
  funext v
  simp only [cx]
  cases s v <;> cases f v <;> rfl

theorem cxLit_cxLit (f : State (Fin n)) (l : Lit (Fin n)) : cxLit f (cxLit f l) = l := by
  obtain ⟨v, b⟩ := l
  simp only [cxLit]
  cases b <;> cases f v <;> rfl

theorem cxAct_cxAct (f : State (Fin n)) (a : Action (Fin n)) : cxAct f (cxAct f a) = a := by
  obtain ⟨p, e⟩ := a
  simp only [cxAct, cxLit_cxLit]

theorem sat_cxLit (f s : State (Fin n)) (l : Lit (Fin n)) :
    (cx f s).Sat (cxLit f l) ↔ s.Sat l := by
  obtain ⟨v, b⟩ := l
  simp only [State.Sat, cxLit, cx]
  cases s v <;> cases b <;> cases f v <;> simp

theorem cx_set (f s : State (Fin n)) (l : Lit (Fin n)) :
    cx f (s.set l) = (cx f s).set (cxLit f l) := by
  funext v
  by_cases hv : v = l.var
  · subst hv
    simp only [cx, State.set, cxLit]
    cases s l.var <;> cases l.val <;> cases f l.var <;> rfl
  · have hv' : v ≠ (cxLit f l).var := by simpa only [cxLit] using hv
    simp only [cx, State.set, hv, hv', if_false]

theorem cx_run (f : State (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) :
    cx f (run s π) = run (cx f s) (π.map (cxAct f)) := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      rw [show cx f (run s (a :: t)) = cx f (run (step s a) t) from rfl, ih (step s a)]
      rw [show cx f (step s a) = step (cx f s) (cxAct f a) from cx_set f s a.eff]
      rfl

theorem mem_acts_cxTask {f : State (Fin n)} {T : Task (Fin n)} {a : Action (Fin n)} :
    a ∈ (cxTask f T).acts ↔ cxAct f a ∈ T.acts := by
  constructor
  · intro h
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 h
    rw [← hba, cxAct_cxAct]
    exact hb
  · intro h
    exact Finset.mem_image.2 ⟨cxAct f a, h, cxAct_cxAct f a⟩

theorem valid_cxTask {f : State (Fin n)} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (h : T.Valid s π) :
    (cxTask f T).Valid (cx f s) (π.map (cxAct f)) := by
  induction π generalizing s with
  | nil => trivial
  | cons a t ih =>
      obtain ⟨ha, hpre, hrest⟩ := h
      refine ⟨(mem_acts_cxTask (a := cxAct f a)).2 ?_, (sat_cxLit f s a.pre).2 hpre, ?_⟩
      · rwa [cxAct_cxAct]
      show (cxTask f T).Valid (step (cx f s) (cxAct f a)) (t.map (cxAct f))
      rw [show step (cx f s) (cxAct f a) = cx f (step s a) from (cx_set f s a.eff).symm]
      exact ih hrest

theorem solves_cxTask {f : State (Fin n)} {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : T.Solves π) : (cxTask f T).Solves (π.map (cxAct f)) := by
  refine ⟨valid_cxTask h.1, ?_⟩
  intro l hl
  obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
  show (run (cx f T.init) (π.map (cxAct f))).Sat (cxLit f l')
  rw [← cx_run f T.init π]
  exact (sat_cxLit f (run T.init π) l').2 (h.2 l' hl')

theorem cxTask_cxTask (f : State (Fin n)) (T : Task (Fin n)) : cxTask f (cxTask f T) = T := by
  obtain ⟨i, g, A⟩ := T
  show cxTask f ⟨cx f i, g.image (cxLit f), A.image (cxAct f)⟩ = ⟨i, g, A⟩
  simp only [cxTask, cx_cx, Finset.image_image]
  rw [show (cxLit f) ∘ (cxLit f) = id from funext (cxLit_cxLit f), Finset.image_id,
    show (cxAct f) ∘ (cxAct f) = id from funext (cxAct_cxAct f), Finset.image_id]

theorem solvable_cxTask_iff (f : State (Fin n)) (T : Task (Fin n)) :
    (cxTask f T).Solvable ↔ T.Solvable := by
  constructor
  · rintro ⟨π, hsol⟩
    exact ⟨π.map (cxAct f), by rw [← cxTask_cxTask f T]; exact solves_cxTask hsol⟩
  · rintro ⟨π, hsol⟩
    exact ⟨π.map (cxAct f), solves_cxTask hsol⟩

/-- **Variable complementation is an isometry**: `minLen` is unchanged. -/
theorem minLen_cxTask (f : State (Fin n)) (T : Task (Fin n)) :
    Witness.minLen (cxTask f T) = Witness.minLen T := by
  by_cases h : T.Solvable
  · have h1 : Witness.minLen (cxTask f T) ≤ Witness.minLen T := by
      obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec h
      have hle := Witness.minLen_le (solves_cxTask (f := f) hsol)
      rw [List.length_map, hlen] at hle
      exact hle
    have h2 : Witness.minLen T ≤ Witness.minLen (cxTask f T) := by
      obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec ((solvable_cxTask_iff f T).2 h)
      have hle := Witness.minLen_le (solves_cxTask (f := f) (T := cxTask f T) hsol)
      rw [cxTask_cxTask, List.length_map, hlen] at hle
      exact hle
    omega
  · have h' : ¬ (cxTask f T).Solvable := fun hs => h ((solvable_cxTask_iff f T).1 hs)
    rw [Witness.minLen_eq_zero_of_not_solvable h,
      Witness.minLen_eq_zero_of_not_solvable h']

/-- **THE THIRD NORMAL FORM.**  The class maximum of `minLen` is attained among tasks with
`init = 0ⁿ` and a total goal: the search is over action sets and one goal state. -/
theorem classMax_at_zero (c : ℕ) :
    (∀ T : Task (Fin n), T.Solvable → Witness.minLen T ≤ c) ↔
      (∀ (A : Finset (Action (Fin n))) (g : State (Fin n)),
        (⟨(fun _ => false : State (Fin n)), Finset.univ.image (fun v => (⟨v, g v⟩ : Lit (Fin n))),
          A⟩ : Task (Fin n)).Solvable →
          Witness.minLen ⟨(fun _ => false : State (Fin n)),
            Finset.univ.image (fun v => (⟨v, g v⟩ : Lit (Fin n))), A⟩ ≤ c) := by
  constructor
  · rintro h A g hs
    exact h _ hs
  · rintro h T hT
    obtain ⟨T', s, hinit, hact, hgoal, hsol', hle⟩ := exists_totalGoal_minLen_ge T hT
    obtain ⟨i, g, A⟩ := T'
    simp only at hinit hgoal hact hsol'
    subst hinit
    subst hgoal
    refine le_trans hle ?_
    rw [← minLen_cxTask T.init
      ⟨T.init, Finset.univ.image (fun v => (⟨v, s v⟩ : Lit (Fin n))), A⟩]
    have hEq : cxTask T.init
        ⟨T.init, Finset.univ.image (fun v => (⟨v, s v⟩ : Lit (Fin n))), A⟩ =
        ⟨(fun _ => false : State (Fin n)),
          Finset.univ.image (fun v => (⟨v, cx T.init s v⟩ : Lit (Fin n))),
          A.image (cxAct T.init)⟩ := by
      simp only [cxTask, cx_zero, Finset.image_image]
      rfl
    rw [hEq]
    exact h (A.image (cxAct T.init)) (cx T.init s)
      (by
        rw [← hEq]
        exact (solvable_cxTask_iff T.init
          ⟨T.init, Finset.univ.image (fun v => (⟨v, s v⟩ : Lit (Fin n))), A⟩).2 hsol')

/-! ### §6  Sharpness: `2 ≤ n` cannot be dropped -/

/-- **At `n = 1` the normal form is empty-handed**: a self-free task has no actions at all, since the
only variable is both read and written.  So the hypothesis `2 ≤ n` in the normal form is sharp
and not an artefact of the proof. -/
theorem noSelf_one_acts_eq_empty (T : Task (Fin 1)) (h : M2Delta.NoSelf T) : T.acts = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨a, ha⟩
  refine h a ha ?_
  have h1 : a.pre.var = 0 := Subsingleton.elim _ _
  have h2 : a.eff.var = 0 := Subsingleton.elim _ _
  rw [h1, h2]

/-! ### §7  Audit -/

#print axioms M6SelfFree.realTog_iff
#print axioms M6SelfFree.sat_twin_of_not_sat
#print axioms M6SelfFree.val_eq_not_of_not_sat
#print axioms M6SelfFree.enabled_ofPre_iff
#print axioms M6SelfFree.exists_sat_pair
#print axioms M6SelfFree.alt_ne
#print axioms M6SelfFree.sfTask_init
#print axioms M6SelfFree.sfTask_goal
#print axioms M6SelfFree.preLit_sfTask
#print axioms M6SelfFree.noSelf_sfTask
#print axioms M6SelfFree.enabled_sfTask_iff
#print axioms M6SelfFree.realTog_sfTask_iff
#print axioms M6SelfFree.run_cons
#print axioms M6SelfFree.transfer
#print axioms M6SelfFree.solvable_of_transfer
#print axioms M6SelfFree.minLen_le_of_transfer
#print axioms M6SelfFree.minLen_eq_of_realTog
#print axioms M6SelfFree.solvable_sfTask
#print axioms M6SelfFree.minLen_eq_of_realTog
#print axioms M6SelfFree.solvable_sfTask_iff
#print axioms M6SelfFree.minLen_sfTask
#print axioms M6SelfFree.exists_noSelf_minLen_eq
#print axioms M6SelfFree.classMax_selfFree
#print axioms M6SelfFree.exists_noSelf_wcnt
#print axioms M6SelfFree.noSelf_src_vars
#print axioms M6SelfFree.wcnt_congr
#print axioms M6SelfFree.exists_noSelf_wcnt_eq
#print axioms M6SelfFree.exists_noSelf_task_blocking
#print axioms M6SelfFree.exists_noSelf_task_src
#print axioms M6SelfFree.profile_selfFree
#print axioms M6SelfFree.valid_iff_of_acts
#print axioms M6SelfFree.minLen_le_of_goal_superset
#print axioms M6SelfFree.exists_totalGoal_minLen_ge
#print axioms M6SelfFree.cx_zero
#print axioms M6SelfFree.cx_cx
#print axioms M6SelfFree.cxLit_cxLit
#print axioms M6SelfFree.cxAct_cxAct
#print axioms M6SelfFree.sat_cxLit
#print axioms M6SelfFree.cx_set
#print axioms M6SelfFree.cx_run
#print axioms M6SelfFree.mem_acts_cxTask
#print axioms M6SelfFree.valid_cxTask
#print axioms M6SelfFree.solves_cxTask
#print axioms M6SelfFree.cxTask_cxTask
#print axioms M6SelfFree.solvable_cxTask_iff
#print axioms M6SelfFree.minLen_cxTask
#print axioms M6SelfFree.classMax_at_zero
#print axioms M6SelfFree.noSelf_one_acts_eq_empty

end M6SelfFree
end Strips11
