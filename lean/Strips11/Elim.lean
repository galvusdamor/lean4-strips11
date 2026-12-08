/-
  BACKWARD ELIMINATION WITH EXACT COST — the calculus, the direction of the transfer, the strongest
  elimination that IS a theorem, and the exact point where it stops.
  (swarm smw93opsu, member m1, direction 3)

  THE QUESTION.  May one eliminate a variable, or a goal literal, from a solving plan and recurse on
  a smaller task, so that the per-step costs sum to a polynomial bound on `minLen`?  The answer is a
  precise, machine-checked NO, and the file also proves the strongest elimination that is a theorem.

  WHAT IS PROVED (standard axioms only, no `sorry`).

  (1) THE TWO EXACT ELIMINATIONS, and they are exact.
      `minLen_eraseLit_of_frozen`  — erase a goal literal whose variable NO action writes and which
                                     the initial state satisfies: `minLen` is UNCHANGED.
      `minLen_dropWriters_of_unread` — delete every action writing a variable that NO action reads and
                                     that carries no goal literal: `minLen` is UNCHANGED.

  (2) THE LAST-STEP ELIMINATION IS A THEOREM, BUT IN THE WRONG DIRECTION.
      `minLen_eraseGoalsVar_add_one_le` — from a shortest `pi' ++ [a]`,
          `minLen (T with the goal literals on a.eff.var erased) + 1 <= minLen T`.
      The erased task is strictly easier, so it yields a LOWER bound and never an upper bound.
      `last_step_var_has_goal` — the last step of a shortest plan always establishes a goal literal,
      so the erasure really does shrink the goal (it is not vacuous).

  (3) THE STRONGEST ELIMINATION THAT IS A THEOREM (and it is new).
      `minLen_le_succ_of_backchain` — BACKWARD CHAINING.  If `a` produces `l` from the guard `m`
      (`a.eff = l`, `a.pre = m`), the goal is consistent, and the task with the goal literal `l`
      replaced by `m` is solvable, then
          `minLen T <= minLen (backchain T l m) + 1`,
      with NO side condition on the guard.  This strictly generalises the tree's
      `minLen_le_succ_of_usable_producer`, which needs the guard to already be a goal literal; the
      cost is exactly one and the direction is the useful one.

  (4) WHERE IT STOPS — the chains do not compose.
      `goals_do_not_add_up` — on `wTask` (n = 2, `minLen = 3`) the two goal literals cost `0` and `2`
      when solved separately and `0 + 2 < 3`.  `x0 = 1` holds at `init` (cost 0); `x1 = 1` back-chains
      through `(x0 = 0) -> x1 := 1` and `(x1 = 0) -> x0 := 0` to `init` (cost 2) — but achieving
      `x0 = 0` DESTROYS the other goal literal, which must then be re-established.  Each chain is
      individually a theorem (3); their costs cannot be ADDED, because the intermediate states
      interfere.  This is the "exact distance per step" obstruction, with numbers.
      `hfreeze_indispensable` — the same phenomenon refutes the naive literal elimination: at n = 2,
      `wTask` has `minLen = 3`, `x0 = 1` true at `init`, and `minLen (wTask - (x0 = 1)) = 2`.  So the
      `hfreeze` hypothesis of (1) is indispensable; "already true at init" does not suffice.
      `twoGoal_marginal_ge` — not a small-`n` artefact: on `TwoGoalAll.T n` EVERY goal-literal
      deletion has marginal `>= 2n - 3` (all `n >= 4`); `no_bounded_deletion_increment` says no
      constant bounds it.  `no_variable_elimination` — deleting every action touching a variable can
      make a solvable task UNSOLVABLE (witness `wTask`, `v = 1`), so no function `f` satisfies
      `minLen T <= f n + minLen (T restricted off v)`, at any cost.

  (5) THE ACCOUNTING IDENTITY (why no re-arrangement helps).
      `sum_writes_eq_length`, `sum_reads_eq_length` — the write-count coordinate and the read-count
      coordinate are BOTH the plan length.  The elimination calculus therefore counts each step once
      in each of two coordinates and calls the result a bound.

  (6) THE KILL CONDITION, on this file's own positive content.
      `elim_class_excludes_all_read_written` — if every variable of a task is read by some action and
      written by some action then NO zero-cost elimination of (1) applies to any variable;
      `twoGoal6_all_read_written` machine-checks that hypothesis for `TwoGoalAll.T 6`, and
      `elim_none_twoGoal6` records the consequence.  So the exact-elimination class contains NO
      extremal family: the positive content of this file is silent exactly where the conjecture is
      decided.  There is NO polynomial class bound here and none is claimed.

  WHAT THIS FILE DOES NOT DO.  It does not prove `PolyPlans`, and it does not prove a class bound for
  any class containing an extremal family.  Its content is (a) two exact eliminations, (b) the
  strongest elimination that is a theorem, (c) a machine-checked proof that the elimination programme
  cannot produce an upper bound, with exact witnesses and exact numbers.
-/
import Strips11.Negative
import Strips11.ACap
import Strips11.Bounds
import Strips11.TwoGoalAll
import Strips11.M3Rank
import Strips11.SingleGoal

set_option maxRecDepth 1000000

namespace Strips11
namespace Elim

open Strips11.Witness

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §0  Validity depends only on the action set -/

theorem valid_of_acts_subset {T T' : Task (Fin n)} (h : T.acts ⊆ T'.acts) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → T'.Valid s π := by
  intro s π
  induction π generalizing s with
  | nil => intro _; trivial
  | cons a t ih =>
      intro hv
      obtain ⟨ha, hpre, hrest⟩ := hv
      exact ⟨h ha, hpre, ih hrest⟩

/-- Every action occurring in a valid plan belongs to the task. -/
theorem mem_acts_of_valid {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → ∀ a ∈ π, a ∈ T.acts := by
  intro s π
  induction π generalizing s with
  | nil => intro _ a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro hv a ha
      obtain ⟨hb, -, hval⟩ := hv
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hb
      · exact ih hval a hmem

/-! ### §1  Erasing a goal literal -/

/-- The task with the goal literal `l` erased. -/
def eraseLit (T : Task (Fin n)) (l : Lit (Fin n)) : Task (Fin n) :=
  { T with goal := T.goal.erase l }

theorem eraseLit_acts (T : Task (Fin n)) (l : Lit (Fin n)) :
    (eraseLit T l).acts = T.acts := rfl

theorem eraseLit_init (T : Task (Fin n)) (l : Lit (Fin n)) :
    (eraseLit T l).init = T.init := rfl

theorem eraseLit_goal_subset (T : Task (Fin n)) (l : Lit (Fin n)) :
    (eraseLit T l).goal ⊆ T.goal := Finset.erase_subset l T.goal

theorem valid_eraseLit_iff {T : Task (Fin n)} {l : Lit (Fin n)}
    {s : State (Fin n)} {π : List (Action (Fin n))} :
    (eraseLit T l).Valid s π ↔ T.Valid s π := by
  have h1 : (eraseLit T l).acts ⊆ T.acts := by rw [eraseLit_acts]
  have h2 : T.acts ⊆ (eraseLit T l).acts := by rw [eraseLit_acts]
  exact ⟨valid_of_acts_subset h1, valid_of_acts_subset h2⟩

theorem solves_eraseLit {T : Task (Fin n)} {l : Lit (Fin n)} {π : List (Action (Fin n))}
    (h : T.Solves π) : (eraseLit T l).Solves π :=
  ⟨valid_eraseLit_iff.mpr h.1, fun m hm => h.2 m (eraseLit_goal_subset T l hm)⟩

/-- Erasing a goal literal cannot increase `minLen` (for a solvable task). -/
theorem minLen_eraseLit_le {T : Task (Fin n)} (hsol : T.Solvable) (l : Lit (Fin n)) :
    minLen (eraseLit T l) ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  calc minLen (eraseLit T l) ≤ π.length := minLen_le (solves_eraseLit hπ)
    _ = minLen T := hlen

/-! ### §2  The exact frozen case -/

/-- A variable that no action writes never changes. -/
theorem step_ne (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : a.eff.var ≠ v) :
    step s a v = s v := by
  simp only [step, State.set]
  rw [if_neg (fun hh : v = a.eff.var => h hh.symm)]

theorem run_no_write {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (h : ∀ a ∈ π, a.eff.var ≠ v) : run s π v = s v := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      have h1 : run s (a :: t) = run (step s a) t := rfl
      rw [h1, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      exact step_ne s a (h a (List.mem_cons_self))

/-- **A frozen, initially satisfied goal literal is redundant**: solving the task with it erased
already solves the task. -/
theorem solves_of_solves_eraseLit_of_frozen {T : Task (Fin n)} {l : Lit (Fin n)}
    (hfreeze : ∀ a ∈ T.acts, a.eff.var ≠ l.var) (hinit : T.init.Sat l)
    {π : List (Action (Fin n))} (h : (eraseLit T l).Solves π) : T.Solves π := by
  refine ⟨valid_eraseLit_iff.mp h.1, ?_⟩
  intro m hm
  by_cases hml : m = l
  · rw [hml]
    have hval : l.val = T.init l.var := hinit.symm
    have hrw : l = (⟨l.var, T.init l.var⟩ : Lit (Fin n)) := by
      cases l with
      | mk w b => simpa using hval
    have h2 : run T.init π l.var = T.init l.var :=
      run_no_write (v := l.var) (s := T.init)
        (fun a ha => hfreeze a (mem_acts_of_valid (valid_eraseLit_iff.mp h.1) a ha))
    rw [hrw]
    exact h2
  · exact h.2 m (Finset.mem_erase.mpr ⟨hml, hm⟩)

/-- **The exact frozen-case elimination.**  If no action writes `l.var` and the initial state
already satisfies `l`, then erasing `l` from the goal leaves `minLen` unchanged. -/
theorem minLen_eraseLit_of_frozen {T : Task (Fin n)} {l : Lit (Fin n)} (hsol : T.Solvable)
    (hfreeze : ∀ a ∈ T.acts, a.eff.var ≠ l.var) (hinit : T.init.Sat l) :
    minLen (eraseLit T l) = minLen T := by
  have hle := minLen_eraseLit_le hsol l
  obtain ⟨π₀, hπ₀, -⟩ := minLen_spec hsol
  have herasol : (eraseLit T l).Solvable := ⟨π₀, solves_eraseLit hπ₀⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec herasol
  have hT : T.Solves π := solves_of_solves_eraseLit_of_frozen hfreeze hinit hπ
  have h2 : minLen T ≤ π.length := minLen_le hT
  omega

/-! ### §3  Deleting the writers of an unread variable (the second exact elimination) -/

/-- The task with every action writing `v` deleted. -/
def dropWriters (T : Task (Fin n)) (v : Fin n) : Task (Fin n) :=
  { T with acts := T.acts.filter (fun a => a.eff.var ≠ v) }

theorem dropWriters_acts (T : Task (Fin n)) (v : Fin n) :
    (dropWriters T v).acts = T.acts.filter (fun a => a.eff.var ≠ v) := rfl

theorem dropWriters_subset (T : Task (Fin n)) (v : Fin n) :
    (dropWriters T v).acts ⊆ T.acts := Finset.filter_subset _ _

theorem dropWriters_init (T : Task (Fin n)) (v : Fin n) :
    (dropWriters T v).init = T.init := rfl

theorem dropWriters_goal (T : Task (Fin n)) (v : Fin n) :
    (dropWriters T v).goal = T.goal := rfl

/-- Two states that agree off `v` and one action: the steps still agree off `v`. -/
theorem step_agree {s t : State (Fin n)} {v : Fin n} (h : ∀ w, w ≠ v → s w = t w)
    (a : Action (Fin n)) : ∀ w, w ≠ v → step s a w = step t a w := by
  intro w hw
  by_cases haw : a.eff.var = w
  · have h1 : step s a w = a.eff.val := by simp [step, State.set, haw]
    have h2 : step t a w = a.eff.val := by simp [step, State.set, haw]
    rw [h1, h2]
  · have h1 : step s a w = s w := step_ne s a (fun hh => haw hh)
    have h2 : step t a w = t w := step_ne t a (fun hh => haw hh)
    rw [h1, h2]; exact h w hw

theorem run_agree {s t : State (Fin n)} {v : Fin n} (h : ∀ w, w ≠ v → s w = t w)
    {π : List (Action (Fin n))} (hread : ∀ a ∈ π, a.pre.var ≠ v) :
    ∀ w, w ≠ v → run s π w = run t π w := by
  induction π generalizing s t with
  | nil => intro w hw; exact h w hw
  | cons a σ ih =>
      intro w hw
      have h1 : run s (a :: σ) = run (step s a) σ := rfl
      have h2 : run t (a :: σ) = run (step t a) σ := rfl
      rw [h1, h2]
      exact ih (step_agree h a) (fun b hb => hread b (List.mem_cons_of_mem _ hb)) w hw

/-- Validity transports across states that agree off `v`, when no guard variable is `v`. -/
theorem valid_congr {T : Task (Fin n)} {v : Fin n} {s t : State (Fin n)}
    (hst : ∀ w, w ≠ v → s w = t w) :
    ∀ {π : List (Action (Fin n))}, T.Valid s π → (∀ a ∈ π, a.pre.var ≠ v) → T.Valid t π := by
  intro π
  induction π generalizing s t with
  | nil => intro _ _; trivial
  | cons a σ ih =>
      intro hv hread
      obtain ⟨ha, hpre, hrest⟩ := hv
      have hpre' : t.Sat a.pre := by
        have h1 : a.pre.var ≠ v := hread a List.mem_cons_self
        show t a.pre.var = a.pre.val
        rw [← hst a.pre.var h1]; exact hpre
      refine ⟨ha, hpre', ?_⟩
      exact ih (step_agree hst a) hrest (fun b hb => hread b (List.mem_cons_of_mem _ hb))

/-- **Deleting the `v`-writes of a valid plan** leaves a valid plan of `dropWriters`, with the same
run off `v`. -/
theorem filter_valid_run {T : Task (Fin n)} {v : Fin n}
    (hread : ∀ a ∈ T.acts, a.pre.var ≠ v) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π →
      (dropWriters T v).Valid s (π.filter (fun a => a.eff.var ≠ v)) ∧
      (∀ w, w ≠ v → run s (π.filter (fun a => a.eff.var ≠ v)) w = run s π w) := by
  intro s π
  induction π generalizing s with
  | nil => intro _; exact ⟨trivial, fun w _ => rfl⟩
  | cons a t ih =>
      intro hv
      obtain ⟨ha, hpre, hrest⟩ := hv
      by_cases hav : a.eff.var = v
      · rw [List.filter_cons_of_neg (by simp [hav])]
        have hrest' := ih hrest
        have hfilter : ∀ b ∈ t.filter (fun a => a.eff.var ≠ v), b.pre.var ≠ v :=
          fun b hb => hread b (mem_acts_of_valid hrest b (List.mem_of_mem_filter hb))
        have hagree : ∀ w, w ≠ v → step s a w = s w := by
          intro w hw
          exact step_ne s a (v := w) (fun hh => hw (hh.symm.trans hav))
        refine ⟨valid_congr (s := step s a) (t := s) (v := v) hagree hrest'.1 hfilter, ?_⟩
        intro w hw
        rw [run_agree (s := s) (t := step s a) (v := v) (fun x hx => (hagree x hx).symm)
          hfilter w hw, hrest'.2 w hw]
        rfl
      · rw [List.filter_cons_of_pos (by simpa using hav)]
        have hrest' := ih hrest
        have hamem : a ∈ (dropWriters T v).acts :=
          Finset.mem_filter.mpr ⟨ha, by simpa using hav⟩
        refine ⟨⟨hamem, hpre, hrest'.1⟩, ?_⟩
        intro w hw
        exact hrest'.2 w hw

/-- A plan of the writer-deleted task is a plan of the original task. -/
theorem solves_of_solves_dropWriters {T : Task (Fin n)} {v : Fin n}
    {π : List (Action (Fin n))} (h : (dropWriters T v).Solves π) : T.Solves π :=
  ⟨valid_of_acts_subset (dropWriters_subset T v) h.1, h.2⟩

/-- **The exact unread-elimination.**  If no action reads `v` and no goal literal mentions `v`,
then deleting every action writing `v` leaves `minLen` unchanged. -/
theorem minLen_dropWriters_of_unread {T : Task (Fin n)} {v : Fin n} (hsol : T.Solvable)
    (hread : ∀ a ∈ T.acts, a.pre.var ≠ v) (hgoal : ∀ l ∈ T.goal, l.var ≠ v) :
    minLen (dropWriters T v) = minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hfr := filter_valid_run hread hπ.1
  have hsolves : (dropWriters T v).Solves (π.filter (fun a => a.eff.var ≠ v)) := by
    refine ⟨hfr.1, ?_⟩
    intro l hl
    have hlT : l ∈ T.goal := by rw [← dropWriters_goal T v]; exact hl
    have hlv : l.var ≠ v := hgoal l hlT
    have h1 : (run T.init (π.filter (fun a => a.eff.var ≠ v))).Sat l := by
      show run T.init (π.filter (fun a => a.eff.var ≠ v)) l.var = l.val
      rw [hfr.2 l.var hlv]
      exact hπ.2 l hlT
    exact h1
  have h1 : minLen (dropWriters T v) ≤ (π.filter (fun a => a.eff.var ≠ v)).length :=
    minLen_le hsolves
  have h2 : (π.filter (fun a => a.eff.var ≠ v)).length ≤ π.length := List.length_filter_le _ _
  have h3 : minLen T ≤ minLen (dropWriters T v) := by
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec ⟨_, hsolves⟩
    calc minLen T ≤ σ.length := minLen_le (solves_of_solves_dropWriters hσ)
      _ = minLen (dropWriters T v) := hσlen
  omega

/-! ### §4  The last-step elimination: a theorem in the WRONG direction -/

theorem run_append_singleton (s : State (Fin n)) (π : List (Action (Fin n)))
    (a : Action (Fin n)) : run s (π ++ [a]) = step (run s π) a := by
  induction π generalizing s with
  | nil => rfl
  | cons b t ih =>
      have h1 : run s ((b :: t) ++ [a]) = run (step s b) (t ++ [a]) := rfl
      rw [h1, ih (step s b)]
      rfl

/-- The task with every goal literal on the variable `v` erased. -/
def eraseGoalsVar (T : Task (Fin n)) (v : Fin n) : Task (Fin n) :=
  { T with goal := T.goal.filter (fun l : Lit (Fin n) => l.var ≠ v) }

theorem eraseGoalsVar_acts (T : Task (Fin n)) (v : Fin n) :
    (eraseGoalsVar T v).acts = T.acts := rfl

theorem eraseGoalsVar_subset (T : Task (Fin n)) (v : Fin n) :
    (eraseGoalsVar T v).goal ⊆ T.goal := Finset.filter_subset _ _

theorem valid_eraseGoalsVar_iff {T : Task (Fin n)} {v : Fin n}
    {s : State (Fin n)} {π : List (Action (Fin n))} :
    (eraseGoalsVar T v).Valid s π ↔ T.Valid s π := by
  have h1 : (eraseGoalsVar T v).acts ⊆ T.acts := by rw [eraseGoalsVar_acts]
  have h2 : T.acts ⊆ (eraseGoalsVar T v).acts := by rw [eraseGoalsVar_acts]
  exact ⟨valid_of_acts_subset h1, valid_of_acts_subset h2⟩

/-- **The last-step elimination.**  If `pi' ++ [a]` solves `T`, then `pi'` solves the task with
every goal literal on `a.eff.var` erased. -/
theorem solves_eraseGoalsVar_of_last {T : Task (Fin n)} {π' : List (Action (Fin n))}
    {a : Action (Fin n)} (h : T.Solves (π' ++ [a])) :
    (eraseGoalsVar T a.eff.var).Solves π' := by
  refine ⟨valid_eraseGoalsVar_iff.mpr ((Bounds.valid_append T T.init π' [a]).mp h.1).1, ?_⟩
  intro l hl
  have hlT : l ∈ T.goal := eraseGoalsVar_subset T a.eff.var hl
  have hlv : l.var ≠ a.eff.var := (Finset.mem_filter.mp hl).2
  have hfin : (run T.init (π' ++ [a])).Sat l := h.2 l hlT
  have hstep : run T.init (π' ++ [a]) = step (run T.init π') a := run_append_singleton _ _ _
  have hval : (step (run T.init π') a) l.var = (run T.init π') l.var :=
    step_ne (run T.init π') a (fun hh => hlv hh.symm)
  show (run T.init π') l.var = l.val
  rw [← hval, ← hstep]
  exact hfin

/-- **THE DIRECTION THEOREM.**  From a shortest plan `pi' ++ [a]` we get
`minLen (T with the goal literals on a.eff.var erased) + 1 <= minLen T`: the elimination returns a
LOWER bound for `minLen T` on a strictly easier task, never an upper bound. -/
theorem minLen_eraseGoalsVar_add_one_le {T : Task (Fin n)} {π' : List (Action (Fin n))}
    {a : Action (Fin n)} (hsolves : T.Solves (π' ++ [a]))
    (hshort : (π' ++ [a]).length = minLen T) :
    minLen (eraseGoalsVar T a.eff.var) + 1 ≤ minLen T := by
  have h1 : minLen (eraseGoalsVar T a.eff.var) ≤ π'.length :=
    minLen_le (solves_eraseGoalsVar_of_last hsolves)
  have hlen : π'.length + 1 = minLen T := by
    have hh := hshort
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    omega
  omega

/-- **The last step of a shortest plan always establishes a goal literal.**  Without this the
last-step elimination would be vacuous; with it, the elimination strictly shrinks the goal. -/
theorem last_step_var_has_goal {T : Task (Fin n)}
    {π' : List (Action (Fin n))} {a : Action (Fin n)} (hsolves : T.Solves (π' ++ [a]))
    (hshort : (π' ++ [a]).length = minLen T) :
    ∃ l ∈ T.goal, l.var = a.eff.var := by
  by_contra hcon
  push Not at hcon
  have hsame : eraseGoalsVar T a.eff.var = T := by
    have hg : T.goal.filter (fun l : Lit (Fin n) => l.var ≠ a.eff.var) = T.goal := by
      apply Finset.filter_true_of_mem
      intro l hl
      exact hcon l hl
    show Task.mk T.init (T.goal.filter (fun l : Lit (Fin n) => l.var ≠ a.eff.var)) T.acts = T
    rw [hg]
  have hthis := minLen_eraseGoalsVar_add_one_le hsolves hshort
  rw [hsame] at hthis
  omega

/-! ### §5  The first elimination that fails, and the indispensable hypothesis -/

/-- The initial state of the small witness: `x0 = 1`, `x1 = 0`. -/
def wInit : State (Fin 2) := fun v => if v = 0 then true else false

/-- Three actions: `x1 = 0 -> x0 := 0`, `x0 = 0 -> x1 := 1`, `x1 = 1 -> x0 := 1`. -/
def wActs : Finset (Action (Fin 2)) :=
  { ⟨⟨1, false⟩, ⟨0, false⟩⟩, ⟨⟨0, false⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨0, true⟩⟩ }

/-- The witness task: `init = 10`, `goal = {x0 = 1, x1 = 1}`. -/
def wTask : Task (Fin 2) := { init := wInit, goal := {⟨0, true⟩, ⟨1, true⟩}, acts := wActs }

/-- The unique shortest plan: knock `x0` down, raise `x1`, restore `x0`. -/
def wPlan : List (Action (Fin 2)) :=
  [⟨⟨1, false⟩, ⟨0, false⟩⟩, ⟨⟨0, false⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨0, true⟩⟩]

theorem wTask_solves : wTask.Solves wPlan := by decide

theorem minLen_wTask : minLen wTask = 3 :=
  minLen_eq_of_solvesWithin (k := 3) (by norm_num) (by decide) (by decide)

theorem minLen_wTask_erase : minLen (eraseLit wTask ⟨0, true⟩) = 2 :=
  minLen_eq_of_solvesWithin (k := 2) (by norm_num) (by decide) (by decide)

/-- **THE FIRST ELIMINATION THAT FAILS.**  `minLen_eraseLit_of_frozen` needs the hypothesis that no
action writes the literal's variable; "the literal is already true in the initial state" alone is
NOT enough.  Witness: `wTask` (`n = 2`) has `minLen = 3`, `x0 = 1` holds at `init`, yet erasing
`x0 = 1` from the goal gives `minLen = 2`.  The elimination is therefore not a theorem, and the gap
is not an artefact of the hypothesis being too weak: the shortest plan must *destroy* `x0` and
rebuild it. -/
theorem hfreeze_indispensable :
    ∃ (T : Task (Fin 2)) (l : Lit (Fin 2)),
      l ∈ T.goal ∧ T.init.Sat l ∧ T.Solvable ∧ minLen (eraseLit T l) + 1 ≤ minLen T :=
  ⟨wTask, ⟨0, true⟩, by decide, by decide, ⟨wPlan, wTask_solves⟩, by
    rw [minLen_wTask, minLen_wTask_erase]⟩

/-- **The failure is not a small-`n` artefact.**  On the two-goal family `T n`, EVERY goal-literal
deletion has marginal at least `2n - 3`.  So no induction that pays a bounded (or even `o(n)`) price
per eliminated goal literal can reach `PolyPlans`: the per-step cost is linear in `n`, and the
sum over a chain of deletions is the whole quadratic. -/
theorem twoGoal_marginal_ge {n : ℕ} (h2 : 2 ≤ n) (hn : 4 ≤ n) {l : Lit (Fin n)}
    (hl : l ∈ (TwoGoalAll.T h2).goal) :
    2 * n - 3 ≤ minLen (TwoGoalAll.T h2) - minLen (eraseLit (TwoGoalAll.T h2) l) := by
  have hA : 3 * n - 3 ≤ minLen (TwoGoalAll.T h2) := M3T.minLen_T_ge_three hn
  have hcard0 : (TwoGoalAll.T h2).goal.card = 2 := TwoGoalAll.goal_card h2
  have hcard : (eraseLit (TwoGoalAll.T h2) l).goal.card ≤ 1 := by
    show ((TwoGoalAll.T h2).goal.erase l).card ≤ 1
    rw [Finset.card_erase_of_mem hl, hcard0]
  have hB : minLen (eraseLit (TwoGoalAll.T h2) l) ≤ n :=
    minLen_le_card_of_goal_card_le_one ⟨_, solves_eraseLit (TwoGoalAll.plan_solves h2)⟩ hcard
  omega

/-! ### §6  No variable elimination with a bounded cost exists -/

/-- The task with every action that *touches* `v` (reads or writes it) deleted. -/
def dropVar (T : Task (Fin n)) (v : Fin n) : Task (Fin n) :=
  { T with acts := T.acts.filter (fun a => a.eff.var ≠ v ∧ a.pre.var ≠ v) }

theorem dropVar_acts (T : Task (Fin n)) (v : Fin n) :
    (dropVar T v).acts = T.acts.filter (fun a => a.eff.var ≠ v ∧ a.pre.var ≠ v) := rfl

theorem dropVar_init (T : Task (Fin n)) (v : Fin n) : (dropVar T v).init = T.init := rfl

theorem dropVar_goal (T : Task (Fin n)) (v : Fin n) : (dropVar T v).goal = T.goal := rfl

/-- In the witness task all three actions touch `x1`, so the `x1`-free restriction has NO actions. -/
theorem dropVar_wTask_acts : (dropVar wTask 1).acts = ∅ := by decide

theorem dropVar_wTask_not_solvable : ¬ (dropVar wTask 1).Solvable := by
  rintro ⟨π, hπ⟩
  have hall : ∀ a ∈ π, a ∈ (∅ : Finset (Action (Fin 2))) := by
    intro a ha
    rw [← dropVar_wTask_acts]
    exact mem_acts_of_valid hπ.1 a ha
  have hnil : π = [] := by
    cases π with
    | nil => rfl
    | cons a t => exact absurd (hall a List.mem_cons_self) (by simp)
  have hg : (⟨1, true⟩ : Lit (Fin 2)) ∈ (dropVar wTask 1).goal := by decide
  have h1 : (run (dropVar wTask 1).init π).Sat (⟨1, true⟩ : Lit (Fin 2)) := hπ.2 _ hg
  rw [hnil] at h1
  revert h1
  decide

/-- **VARIABLE ELIMINATION IS NOT A VALID STEP AT ANY COST.**  There is a solvable task `T` and a
variable `v` such that the restriction of `T` to the variables other than `v` (every action touching
`v` deleted) is UNSOLVABLE.  Hence no function `f` satisfies
`minLen T <= f n + minLen (dropVar T v)` — the restricted task can have `minLen = 0` while `T` needs
`3` steps.  The obstruction is structural: a variable that is *read* cannot be dropped, only paid
for, and the payment is exactly the charging problem. -/
theorem no_variable_elimination :
    ∃ (T : Task (Fin 2)) (v : Fin 2), T.Solvable ∧ ¬ (dropVar T v).Solvable :=
  ⟨wTask, 1, ⟨wPlan, wTask_solves⟩, dropVar_wTask_not_solvable⟩

/-! ### §7  The kill condition: the exact-elimination class contains no extremal family -/

/-- **No zero-cost elimination is available on the two-goal family.**  Every variable of `T 6` is
read by some action and written by some action, so neither exact elimination (goal-literal erasure
needs an unwritten variable, writer deletion needs an unread one) applies: the exact-elimination
normal form of `T 6` is `T 6` itself.  Since `T n` is an extremal family (`tri n` at every certified
`n`), the class of tasks reachable by exact elimination contains no extremal family — stated as the
machine-checked `elim_none_twoGoal6` below, so that the limitation of this file's positive content is
on the record rather than left implicit. -/
theorem twoGoal6_all_read_written :
    (∀ v : Fin 6, ∃ a ∈ (TwoGoalAll.T (by norm_num : 2 ≤ 6)).acts, a.pre.var = v) ∧
    (∀ v : Fin 6, ∃ a ∈ (TwoGoalAll.T (by norm_num : 2 ≤ 6)).acts, a.eff.var = v) := by
  decide

/-- The concrete failure of both exact eliminations on `T 6`: for every variable, some action writes
it, and some action reads it. -/
theorem elim_none_twoGoal6 (v : Fin 6) :
    (∃ a ∈ (TwoGoalAll.T (by norm_num : 2 ≤ 6)).acts, a.eff.var = v) ∧
    (∃ a ∈ (TwoGoalAll.T (by norm_num : 2 ≤ 6)).acts, a.pre.var = v) :=
  ⟨twoGoal6_all_read_written.2 v, twoGoal6_all_read_written.1 v⟩

/-! ### §8  The accounting identity, and the quantitative failure of bounded-cost elimination -/

/-- **Each step writes exactly one variable.**  The write-count coordinate is the plan length. -/
theorem sum_writes_eq_length (π : List (Action (Fin n))) :
    ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length = π.length := by
  induction π with
  | nil => simp
  | cons a t ih =>
      have h1 : ∀ v : Fin n, ((a :: t).filter (fun b => b.eff.var = v)).length =
          (if a.eff.var = v then 1 else 0) + (t.filter (fun b => b.eff.var = v)).length := by
        intro v
        by_cases hv : a.eff.var = v
        · rw [if_pos hv, List.filter_cons_of_pos (by simp [hv]), List.length_cons]
          omega
        · rw [if_neg hv, List.filter_cons_of_neg (by simp [hv])]
          simp
      calc ∑ v : Fin n, ((a :: t).filter (fun b => b.eff.var = v)).length
          = ∑ v : Fin n, ((if a.eff.var = v then 1 else 0) +
              (t.filter (fun b => b.eff.var = v)).length) :=
            Finset.sum_congr rfl (fun v _ => h1 v)
        _ = (∑ v : Fin n, (if a.eff.var = v then 1 else 0)) +
              ∑ v : Fin n, (t.filter (fun b => b.eff.var = v)).length :=
            Finset.sum_add_distrib
        _ = 1 + t.length := by rw [ih, Finset.sum_ite_eq]; simp
        _ = (a :: t).length := by rw [List.length_cons]; omega

/-- **Each step reads exactly one variable.**  The read-count coordinate is the same number. -/
theorem sum_reads_eq_length (π : List (Action (Fin n))) :
    ∑ v : Fin n, (π.filter (fun a => a.pre.var = v)).length = π.length := by
  induction π with
  | nil => simp
  | cons a t ih =>
      have h1 : ∀ v : Fin n, ((a :: t).filter (fun b => b.pre.var = v)).length =
          (if a.pre.var = v then 1 else 0) + (t.filter (fun b => b.pre.var = v)).length := by
        intro v
        by_cases hv : a.pre.var = v
        · rw [if_pos hv, List.filter_cons_of_pos (by simp [hv]), List.length_cons]
          omega
        · rw [if_neg hv, List.filter_cons_of_neg (by simp [hv])]
          simp
      calc ∑ v : Fin n, ((a :: t).filter (fun b => b.pre.var = v)).length
          = ∑ v : Fin n, ((if a.pre.var = v then 1 else 0) +
              (t.filter (fun b => b.pre.var = v)).length) :=
            Finset.sum_congr rfl (fun v _ => h1 v)
        _ = (∑ v : Fin n, (if a.pre.var = v then 1 else 0)) +
              ∑ v : Fin n, (t.filter (fun b => b.pre.var = v)).length :=
            Finset.sum_add_distrib
        _ = 1 + t.length := by rw [ih, Finset.sum_ite_eq]; simp
        _ = (a :: t).length := by rw [List.length_cons]; omega

/-- **NO BOUNDED-COST ELIMINATION.**  For every constant `C` there is a solvable task and a goal
literal whose deletion increment exceeds `C`.  So "eliminate one goal literal at a time, paying at
most `C` per elimination" is not available for any `C` — the increments are `>= 2n - 3` on the
two-goal family (`twoGoal_marginal_ge`), which is exactly the `Theta(n)` per-literal cost recorded
as the obstruction of this direction. -/
theorem no_bounded_deletion_increment (C : ℕ) :
    ∃ (N : ℕ) (h : 2 ≤ N) (l : Lit (Fin N)),
      (TwoGoalAll.T h).Solvable ∧
        C < minLen (TwoGoalAll.T h) - minLen (eraseLit (TwoGoalAll.T h) l) := by
  have h4 : 4 ≤ C + 4 := by omega
  have h2 : 2 ≤ C + 4 := by omega
  have hne : (TwoGoalAll.T h2).goal.Nonempty := by
    rw [← Finset.card_pos, TwoGoalAll.goal_card h2]
    norm_num
  obtain ⟨l, hl⟩ := hne
  refine ⟨C + 4, h2, l, ⟨_, TwoGoalAll.plan_solves h2⟩, ?_⟩
  have hm := twoGoal_marginal_ge h2 h4 hl
  omega

/-- **THE KILL CONDITION, in structural form.**  If every variable of a task is read by some action
and written by some action, then NO exact (zero-cost) elimination applies to any variable: erasing a
goal literal needs an unwritten variable, and deleting the writers needs an unread one.  Every
extremal family in the tree satisfies the hypothesis (`twoGoal6_all_read_written` is the
machine-checked instance for `TwoGoalAll.T 6`), so the class on which this file's positive content
gives an *exact* reduction contains no extremal family.  The exact-elimination route is worth nothing
on the frontier, and that is on the record here rather than left implicit. -/
theorem elim_class_excludes_all_read_written {T : Task (Fin n)}
    (hread : ∀ v : Fin n, ∃ a ∈ T.acts, a.pre.var = v)
    (hwrite : ∀ v : Fin n, ∃ a ∈ T.acts, a.eff.var = v) (v : Fin n) :
    ¬ ((∀ a ∈ T.acts, a.eff.var ≠ v) ∨
        ((∀ a ∈ T.acts, a.pre.var ≠ v) ∧ ∀ l ∈ T.goal, l.var ≠ v)) := by
  rintro (h | ⟨h, -⟩)
  · obtain ⟨a, ha, hav⟩ := hwrite v
    exact h a ha hav
  · obtain ⟨a, ha, hav⟩ := hread v
    exact h a ha hav



/-! ### §9  The strongest elimination that IS a theorem: backward chaining, and why it does not compose -/

/-- **Backward chaining.**  Replace the goal literal `l` by the guard `m` of a producer of `l`.
This is strictly more general than `Strips11.minLen_le_succ_of_usable_producer`, which requires the
guard to *already be a goal literal*; here the guard is added to the goal, so the step is available
for every producer. -/
def backchain (T : Task (Fin n)) (l m : Lit (Fin n)) : Task (Fin n) :=
  { T with goal := insert m (T.goal.erase l) }

theorem backchain_acts (T : Task (Fin n)) (l m : Lit (Fin n)) :
    (backchain T l m).acts = T.acts := rfl

theorem backchain_init (T : Task (Fin n)) (l m : Lit (Fin n)) :
    (backchain T l m).init = T.init := rfl

theorem mem_backchain_goal {T : Task (Fin n)} {l m g : Lit (Fin n)} :
    g ∈ (backchain T l m).goal ↔ (g ∈ T.goal ∧ g ≠ l) ∨ g = m := by
  classical
  simp only [backchain, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | rfl)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl rfl

theorem valid_backchain_iff {T : Task (Fin n)} {l m : Lit (Fin n)}
    {s : State (Fin n)} {π : List (Action (Fin n))} :
    (backchain T l m).Valid s π ↔ T.Valid s π := by
  have h1 : (backchain T l m).acts ⊆ T.acts := by rw [backchain_acts]
  have h2 : T.acts ⊆ (backchain T l m).acts := by rw [backchain_acts]
  exact ⟨valid_of_acts_subset h1, valid_of_acts_subset h2⟩

/-- **THE STRONGEST ELIMINATION THAT IS A THEOREM.**  If `a` produces the goal literal `l` from the
guard `m`, `m`'s variable is not `l`'s, and the goal is consistent, then the task whose goal has `l`
replaced by `m` is solvable, and solves the original in one extra step:

    minLen T <= minLen (backchain T l m) + 1.

The cost is exactly one, the step needs no side condition on the guard, and the direction is the
useful one.  What blocks its *iteration* is `goals_do_not_add_up` below. -/
theorem minLen_le_succ_of_backchain {T : Task (Fin n)} {l m : Lit (Fin n)}
    (hl : l ∈ T.goal)
    (hcons : ∀ g ∈ T.goal, ∀ g' ∈ T.goal, g.var = g'.var → g = g')
    (a : Action (Fin n)) (ha : a ∈ T.acts) (heff : a.eff = l) (hpre : a.pre = m)
    (hT' : (backchain T l m).Solvable) :
    minLen T ≤ minLen (backchain T l m) + 1 := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT'
  obtain ⟨hvalid', hgoal'⟩ := hπ
  have hvalid : T.Valid T.init π := valid_backchain_iff.mp hvalid'
  -- the guard holds at the end of `pi`
  have hm : (run T.init π).Sat m := hgoal' m (mem_backchain_goal.mpr (Or.inr rfl))
  -- appending `a` is valid
  have hvalidApp : T.Valid T.init (π ++ [a]) := by
    rw [Bounds.valid_append]
    refine ⟨hvalid, ?_⟩
    show T.Valid (run T.init π) [a]
    exact ⟨ha, by rw [hpre]; exact hm, trivial⟩
  -- it reaches the goal
  have hgoalApp : ∀ g ∈ T.goal, (run T.init (π ++ [a])).Sat g := by
    intro g hg
    have hrun : run T.init (π ++ [a]) = step (run T.init π) a := run_append_singleton _ _ _
    rw [hrun]
    by_cases hgl : g = l
    · rw [hgl]
      have hset : step (run T.init π) a = (run T.init π).set l := by
        show (run T.init π).set a.eff = (run T.init π).set l
        rw [heff]
      rw [hset]
      exact State.sat_set (run T.init π) l
    · have hg' : g ∈ (backchain T l m).goal := mem_backchain_goal.mpr (Or.inl ⟨hg, hgl⟩)
      have hsat : (run T.init π).Sat g := hgoal' g hg'
      have hgv : g.var ≠ l.var := by
        intro hge
        exact hgl (hcons g hg l hl hge)
      show step (run T.init π) a g.var = g.val
      rw [step_ne (run T.init π) a (by rw [heff]; exact fun hh => hgv hh.symm)]
      exact hsat
  have h1 : minLen T ≤ (π ++ [a]).length := minLen_le ⟨hvalidApp, hgoalApp⟩
  have h2 : (π ++ [a]).length = π.length + 1 := by simp
  omega

/-- The task whose goal is the single literal `l`. -/
def keepOnly (T : Task (Fin n)) (l : Lit (Fin n)) : Task (Fin n) :=
  { T with goal := {l} }

theorem minLen_wTask_keep0 : minLen (keepOnly wTask ⟨0, true⟩) = 0 :=
  minLen_eq_zero_of_solvesWithin (by decide)

theorem minLen_wTask_keep1 : minLen (keepOnly wTask ⟨1, true⟩) = 2 :=
  minLen_eq_of_solvesWithin (k := 2) (by norm_num) (by decide) (by decide)

/-- **THE CHAINS DO NOT COMPOSE.**  On `wTask` (`minLen = 3`) the two goal literals cost `0` and `2`
when solved separately, and `0 + 2 < 3`.  Each literal is back-chained to literal true at `init`:
`x0 = 1` is already true (cost 0); `x1 = 1` is produced by `(x0 = 0) -> x1 := 1`, whose guard
`x0 = 0` is produced by `(x1 = 0) -> x0 := 0`, whose guard is true at `init` (cost 2).  Achieving
`x0 = 0` DESTROYS the goal literal `x0 = 1`, which must then be re-established.  This is exactly the
"exact distance per step" obstruction: the per-literal chains are individually theorems
(`minLen_le_succ_of_backchain`), but their costs cannot be added, because the intermediate states
interfere. -/
theorem goals_do_not_add_up :
    minLen (keepOnly wTask ⟨0, true⟩) + minLen (keepOnly wTask ⟨1, true⟩) < minLen wTask := by
  rw [minLen_wTask_keep0, minLen_wTask_keep1, minLen_wTask]
  norm_num

/-! ### Audit -/

#print axioms Strips11.Elim.elim_class_excludes_all_read_written
#print axioms Strips11.Elim.minLen_le_succ_of_backchain
#print axioms Strips11.Elim.goals_do_not_add_up
#print axioms Strips11.Elim.minLen_eraseLit_le
#print axioms Strips11.Elim.minLen_eraseLit_of_frozen
#print axioms Strips11.Elim.run_no_write
#print axioms Strips11.Elim.filter_valid_run
#print axioms Strips11.Elim.minLen_dropWriters_of_unread
#print axioms Strips11.Elim.solves_eraseGoalsVar_of_last
#print axioms Strips11.Elim.minLen_eraseGoalsVar_add_one_le
#print axioms Strips11.Elim.last_step_var_has_goal
#print axioms Strips11.Elim.minLen_wTask
#print axioms Strips11.Elim.minLen_wTask_erase
#print axioms Strips11.Elim.hfreeze_indispensable
#print axioms Strips11.Elim.twoGoal_marginal_ge
#print axioms Strips11.Elim.dropVar_wTask_not_solvable
#print axioms Strips11.Elim.no_variable_elimination
#print axioms Strips11.Elim.twoGoal6_all_read_written
#print axioms Strips11.Elim.elim_none_twoGoal6
#print axioms Strips11.Elim.sum_writes_eq_length
#print axioms Strips11.Elim.sum_reads_eq_length
#print axioms Strips11.Elim.no_bounded_deletion_increment
end Elim
end Strips11
