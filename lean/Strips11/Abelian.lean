/-
  L6 (swarm smw3svo6y, member m2): abelian networks / least action principle -- exact mapping and
  the machine-checked reason it cannot transfer.

  The line of work that proves polynomial-length theorems from an order-independent (abelian,
  monotone) production function -- Bond-Levine 2016, Dhar, Diaconis-Fulton, Bjorner-Lovasz-Shor,
  Klivans -- does not apply: STRIPS-1-1's guard is a NON-destructive test of one variable's value
  and a write destroys another action's guard, so the axioms fail on the smallest instances.  Each
  failure is a theorem below (`not_commuting`, `firing_can_disable`, `length_not_determined`,
  `dead_state_not_unique`, `odometer_fails`, `odometer_fails_total`).

  What is reusable: `sum_flips` (the write counts of a plan sum to its length), so the excess is
  `sum_v (f_v - D_v)` -- a comparison, per variable, between a plan-side count and a labelling-side
  count; and `card_unsat_le_length` (the "each unsatisfied goal literal costs a write" relaxation),
  with `path6_relaxation_gap`: at `Path6` that relaxation is 3 against `minLen = 39`, a factor 13.

  NOTE (addendum 97): the note's reading "the labelling may be optimised for a fixed plan" is
  retired -- for a fixed plan AND goal configuration the labelled run is unique.  The freedom is
  over the goal configuration.  `sum_flips` itself is unaffected and still useful.
-/
import Strips11.Path6

namespace Strips11
namespace L6

/-- The number of actions of a plan that write the variable `v` -- the candidate "odometer"
coordinate.  Pure plan data: no token labels involved. -/
def flips {n : ℕ} (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  π.countP (fun a => a.eff.var = v)

/-! ### Smallest witnesses -/

/-- `x` is variable `0`, `y` is variable `1`, and `s00` is the all-false state. -/
abbrev x2 : Lit (Fin 2) := ⟨0, false⟩
abbrev y2 : Lit (Fin 2) := ⟨1, false⟩
abbrev xT : Lit (Fin 2) := ⟨0, true⟩
abbrev yT : Lit (Fin 2) := ⟨1, true⟩

/-- The all-zero state on two variables, which is `STRIPS-1-1`'s initial state. -/
def s00 : State (Fin 2) := fun _ => false

/-- `¬x → y`. -/
def fA : Action (Fin 2) := ⟨x2, yT⟩
/-- `¬x → ¬y`. -/
def fB : Action (Fin 2) := ⟨x2, y2⟩
/-- `¬y → x`. -/
def fC : Action (Fin 2) := ⟨y2, xT⟩
/-- `y → x`. -/
def fD : Action (Fin 2) := ⟨yT, xT⟩

/-- **Commutativity fails.**  Two actions can both be applicable at a state and yet the
two orders give different states.  Every abelian-network / order-independence argument
starts from the commuting-diamond property, so this is the first hypothesis that fails. -/
theorem not_commuting :
    ∃ (s : State (Fin 2)) (a b : Action (Fin 2)),
      s.Sat a.pre ∧ s.Sat b.pre ∧ step (step s a) b ≠ step (step s b) a := by
  refine ⟨s00, fA, fB, rfl, rfl, ?_⟩
  decide

/-- In full: `s00 --(¬x→y)--> (x0,y1) --(¬x→¬y)--> s00`, but
`s00 --(¬x→¬y)--> s00 --(¬x→y)--> (x0,y1)`. -/
theorem not_commuting_witness :
    step (step s00 fA) fB = s00 ∧ step (step s00 fB) fA = fun v => if v = (1 : Fin 2) then true else false := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **Monotonicity of enabledness fails** (the STRIPS analogue of Bond-Levine Lemma 4.1).
There is a task, a state and a legal plan such that an action of the task is applicable at
the start of the plan but not at its end: firing can *destroy* another action's precondition.
An abelian network never does this: processing letters only produces more letters. -/
theorem firing_can_disable :
    ∃ (T : Task (Fin 2)) (s : State (Fin 2)) (π : List (Action (Fin 2)))
      (a : Action (Fin 2)),
      a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid s π ∧ ¬ (run s π).Sat a.pre := by
  refine ⟨⟨s00, {xT}, {fA, fC}⟩, s00, [fC], fA, by decide, rfl, ⟨by decide, rfl, trivial⟩, ?_⟩
  decide

/-! ### Two "complete legal executions" with different lengths

In an abelian network any two complete legal executions have the same odometer, hence the
same length (Bond-Levine Lemma 4.4).  Here the analogue of "complete" is "reaches the goal",
and the conclusion fails already at `n = 2`. -/

/-- A two-variable task whose goal `{x}` has solving plans of length 1 and of length 2. -/
def gapTask : Task (Fin 2) := ⟨s00, {xT}, {fA, fC, fD}⟩

theorem gapTask_short : gapTask.Solves [fC] := by
  refine ⟨⟨by decide, rfl, trivial⟩, ?_⟩
  intro l hl
  have : l = xT := by simpa [gapTask] using hl
  subst this
  decide

theorem gapTask_long : gapTask.Solves [fA, fD] := by
  refine ⟨⟨by decide, rfl, ?_⟩, ?_⟩
  · refine ⟨by decide, ?_, trivial⟩
    decide
  · intro l hl
    have : l = xT := by simpa [gapTask] using hl
    subst this
    decide

/-- **The least-action conclusion fails**: two complete legal executions (plans solving the
task) from the same initial state, of different lengths, and with different end states
`(x1,y1)` and `(x1,y0)`.  There is no odometer. -/
theorem length_not_determined :
    ∃ (T : Task (Fin 2)) (π₁ π₂ : List (Action (Fin 2))),
      T.Solves π₁ ∧ T.Solves π₂ ∧ π₁.length < π₂.length ∧
        run T.init π₁ ≠ run T.init π₂ := by
  refine ⟨gapTask, [fC], [fA, fD], gapTask_short, gapTask_long, by decide, ?_⟩
  decide

/-! ### Terminal (dead) states are not unique either

The chip-firing aim is to reach a *stable* configuration, which is unique.  In STRIPS-1-1
the analogous aim is a state no action of the task changes; already at `n = 2` the same
initial state has two such states reached by runs of different lengths. -/

/-- No action of the task changes the state (nothing left to do). -/
def Dead (T : Task (Fin 2)) (s : State (Fin 2)) : Prop :=
  ∀ a ∈ T.acts, s.Sat a.pre → step s a = s

/-- `x` is true and `y` is false. -/
def s10 : State (Fin 2) := fun v => if v = (0 : Fin 2) then true else false
/-- Both variables true. -/
def s11 : State (Fin 2) := fun _ => true

def deadTask : Task (Fin 2) := ⟨s00, ∅, {fA, fC, fD}⟩

theorem deadTask_left :
    deadTask.Valid s00 [fC] ∧ run s00 [fC] = s10 ∧ Dead deadTask s10 := by
  refine ⟨⟨by decide, rfl, trivial⟩, by decide, ?_⟩
  intro a ha
  simp only [deadTask, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> decide

theorem deadTask_right :
    deadTask.Valid s00 [fA, fD] ∧ run s00 [fA, fD] = s11 ∧ Dead deadTask s11 := by
  refine ⟨⟨by decide, rfl, ⟨by decide, ?_, trivial⟩⟩, by decide, ?_⟩
  · decide
  · intro a ha
    simp only [deadTask, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide

/-- **Dead ends are not unique, and their distance is not determined.**  Two legal runs from
`0^n` to two *dead* states (`x` alone, and `x ∧ y`) of lengths 1 and 2.  Chip-firing's
abelian property forbids exactly this. -/
theorem dead_state_not_unique :
    ∃ (T : Task (Fin 2)) (t₁ t₂ : State (Fin 2)) (π₁ π₂ : List (Action (Fin 2))),
      T.Valid T.init π₁ ∧ run T.init π₁ = t₁ ∧ Dead T t₁ ∧
      T.Valid T.init π₂ ∧ run T.init π₂ = t₂ ∧ Dead T t₂ ∧ t₁ ≠ t₂ ∧ π₁.length < π₂.length :=
  ⟨deadTask, s10, s11, [fC], [fA, fD], deadTask_left.1, deadTask_left.2.1, deadTask_left.2.2,
    deadTask_right.1, deadTask_right.2.1, deadTask_right.2.2, by decide, by decide⟩

/-! ### Odometer uniqueness fails (weak least action) -/

/-- Variables of the three-variable witness. -/
abbrev p3 : Lit (Fin 3) := ⟨0, false⟩
abbrev q3 : Lit (Fin 3) := ⟨1, false⟩
abbrev r3 : Lit (Fin 3) := ⟨2, false⟩
abbrev p3T : Lit (Fin 3) := ⟨0, true⟩

/-- `¬x → y`. -/
def g1 : Action (Fin 3) := ⟨p3, ⟨1, true⟩⟩
/-- `¬x → z`. -/
def g2 : Action (Fin 3) := ⟨p3, ⟨2, true⟩⟩
/-- `y → x`. -/
def g3 : Action (Fin 3) := ⟨⟨1, true⟩, p3T⟩
/-- `z → x`. -/
def g4 : Action (Fin 3) := ⟨⟨2, true⟩, p3T⟩

def odTask : Task (Fin 3) := ⟨fun _ => false, {p3T}, {g1, g2, g3, g4}⟩


theorem odTask_left : odTask.Solves [g1, g3] := by
  refine ⟨⟨by decide, rfl, ⟨by decide, ?_, trivial⟩⟩, ?_⟩
  · decide
  · intro l hl
    have : l = p3T := by simpa [odTask] using hl
    subst this
    decide

theorem odTask_right : odTask.Solves [g2, g4] := by
  refine ⟨⟨by decide, rfl, ⟨by decide, ?_, trivial⟩⟩, ?_⟩
  · decide
  · intro l hl
    have : l = p3T := by simpa [odTask] using hl
    subst this
    decide

/-- **The odometer is not a function of the task.**  Two plans of the *same* (shortest) length
`2` both solve the task, yet they write different variables: one flips `x` and `y`, the other
flips `x` and `z`.  So, unlike chip-firing (Bjorner-Lovasz-Shor Theorem 1.1: "the number of
times a given node is fired is the same in every legal game"), a STRIPS-1-1 task has no
odometer, not even among shortest plans.  The goal here is *partial* (`|G| = 1 = n - 2`). -/
theorem odometer_fails :
    ∃ (T : Task (Fin 3)) (π₁ π₂ : List (Action (Fin 3))),
      T.Solves π₁ ∧ T.Solves π₂ ∧ π₁.length = π₂.length ∧
        flips π₁ 1 ≠ flips π₂ 1 ∧ flips π₁ 2 ≠ flips π₂ 2 :=
  ⟨odTask, [g1, g3], [g2, g4], odTask_left, odTask_right, by decide, by decide, by decide⟩

#print axioms Strips11.L6.odometer_fails

#print axioms Strips11.L6.not_commuting
#print axioms Strips11.L6.not_commuting_witness
#print axioms Strips11.L6.firing_can_disable
#print axioms Strips11.L6.gapTask_short
#print axioms Strips11.L6.gapTask_long
#print axioms Strips11.L6.length_not_determined
#print axioms Strips11.L6.deadTask_left
#print axioms Strips11.L6.deadTask_right
#print axioms Strips11.L6.dead_state_not_unique

section Relax

variable {n : ℕ}

/-- Satisfaction after a step, in the form the induction below needs. -/
theorem sat_step_iff (s : State (Fin n)) (a : Action (Fin n)) (l : Lit (Fin n)) :
    (step s a).Sat l ↔ (a.eff = l ∨ (a.eff.var ≠ l.var ∧ s.Sat l)) := by
  obtain ⟨⟨pv, pb⟩, ⟨ev, eb⟩⟩ := a
  obtain ⟨lv, lb⟩ := l
  have hdef : (State.set s ⟨ev, eb⟩) lv = (if lv = ev then eb else s lv) := rfl
  rw [State.Sat, step, hdef]
  by_cases h : ev = lv
  · subst h
    simp
  · have h2 : ¬ (lv = ev) := fun hh => h hh.symm
    simp [h, h2]

/-- **Every goal literal that the initial state does not satisfy is the effect of an action of
the plan.**  Consequently `#(unsatisfied goal literals) <= length`, the only lower bound of
"each goal literal costs one write" type, which is what a least-action/relaxation argument
could supply. -/
theorem goal_subset_effs (T : Task (Fin n)) (π : List (Action (Fin n))) :
    ∀ s : State (Fin n),
      T.goal.filter (fun l => ¬ s.Sat l) ⊆
        (T.goal.filter (fun l => ¬ (run s π).Sat l)) ∪ (π.map Action.eff).toFinset := by
  induction π with
  | nil =>
      intro s l hl
      exact Finset.mem_union_left _ hl
  | cons a t ih =>
      intro s l hl
      have hl' : l ∈ T.goal ∧ ¬ s.Sat l := by
        simpa only [Finset.mem_filter] using hl
      obtain ⟨hgl, hsat⟩ := hl'
      by_cases heq : a.eff = l
      · refine Finset.mem_union_right _ ?_
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨a, List.mem_cons_self, heq⟩
      · have hstep : ¬ (step s a).Sat l := by
          rw [sat_step_iff]
          rintro (h | ⟨-, h⟩)
          · exact heq h
          · exact hsat h
        have key : l ∈ T.goal.filter (fun l => ¬ (step s a).Sat l) := by
          rw [Finset.mem_filter]
          exact ⟨hgl, hstep⟩
        have hres := ih (step s a) key
        rw [Finset.mem_union] at hres ⊢
        rcases hres with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rw [List.mem_toFinset, List.mem_map] at h ⊢
          obtain ⟨b, hb, hbe⟩ := h
          exact ⟨b, List.mem_cons_of_mem a hb, hbe⟩

/-- The "relaxation" lower bound: a plan is at least as long as the number of goal literals the
initial state fails to satisfy.  This is the only lower bound an order-independent /
charge-per-goal-literal argument can produce. -/
theorem card_unsat_le_length {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : T.Solves π) :
    (T.goal.filter (fun l => ¬ T.init.Sat l)).card ≤ π.length := by
  have hsub := goal_subset_effs T π T.init
  have h1 : (T.goal.filter (fun l => ¬ T.init.Sat l)).card ≤
      ((T.goal.filter (fun l => ¬ (run T.init π).Sat l)) ∪
        (π.map Action.eff).toFinset).card := Finset.card_le_card hsub
  have h2 : (T.goal.filter (fun l => ¬ (run T.init π).Sat l)) = ∅ := by
    ext l
    rw [Finset.mem_filter]
    exact ⟨fun ⟨hl, hns⟩ => absurd (h.2 l hl) hns, fun h => absurd h (by simp)⟩
  rw [h2, Finset.empty_union] at h1
  simpa using le_trans h1 (List.toFinset_card_le (π.map Action.eff))

end Relax

/-- **The relaxation gap on the machine-checked `n = 6` record.**  The task of
`Strips11/Path6.lean` has `minLen = 39` and only 3 goal literals unsatisfied at `0^n`, so the
relaxation lower bound (3) is off by a factor of 13, i.e. by `36 = 6n`.  A least action
principle, were there one, would make this relaxation exact. -/
theorem path6_relaxation_gap :
    (Path6.T.goal.filter (fun l => ¬ Path6.T.init.Sat l)).card = 3 ∧
      Witness.minLen Path6.T = 39 ∧
      13 * (Path6.T.goal.filter (fun l => ¬ Path6.T.init.Sat l)).card ≤ Witness.minLen Path6.T := by
  refine ⟨by decide, Path6.T_minLen, ?_⟩
  rw [show (Path6.T.goal.filter (fun l => ¬ Path6.T.init.Sat l)).card = 3 from by decide,
    Path6.T_minLen]

#print axioms Strips11.L6.sat_step_iff
#print axioms Strips11.L6.goal_subset_effs
#print axioms Strips11.L6.card_unsat_le_length
#print axioms Strips11.L6.path6_relaxation_gap

/-- **The write counts add up to the plan length.**  So the excess `L - sum_v D_v` of a
labelled run is `sum_v (f_v - D_v)`: the labelled accounting is a comparison, per variable,
between the number of writes of `v` and the number of distinct tokens that ever occupy `v`. -/
theorem sum_flips {n : ℕ} (π : List (Action (Fin n))) :
    ∑ v : Fin n, flips π v = π.length := by
  induction π with
  | nil => simp [flips]
  | cons a t ih =>
      have hstep : ∀ v : Fin n,
          flips (a :: t) v = flips t v + (if a.eff.var = v then 1 else 0) := by
        intro v
        simp only [flips, List.countP_cons]
        by_cases h : a.eff.var = v
        · simp [h]
        · simp [h]
      calc ∑ v : Fin n, flips (a :: t) v
          = ∑ v : Fin n, (flips t v + (if a.eff.var = v then 1 else 0)) := by
            exact Finset.sum_congr rfl fun v _ => hstep v
        _ = (∑ v : Fin n, flips t v) + ∑ v : Fin n, (if a.eff.var = v then 1 else 0) :=
            Finset.sum_add_distrib
        _ = t.length + 1 := by
            rw [ih]
            congr 1
            rw [Finset.sum_eq_single (a.eff.var)]
            · simp
            · intro b _ hb
              have hba : ¬ (a.eff.var = b) := fun h => hb h.symm
              simp [hba]
            · intro h
              exact absurd (Finset.mem_univ _) h
        _ = (a :: t).length := by simp

/-! ### Odometer uniqueness fails at a TOTAL goal, with no self-flips -/

/-- A four-variable, zero-slack task: the goal fixes all four variables. -/
def odT : Task (Fin 4) :=
  ⟨fun _ => false,
   {⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩},
   {⟨⟨1, false⟩, ⟨3, true⟩⟩, ⟨⟨3, true⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨3, false⟩⟩,
    ⟨⟨1, false⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨2, false⟩⟩}⟩

/-- `¬x1 → x3`. -/
def hP : Action (Fin 4) := ⟨⟨1, false⟩, ⟨3, true⟩⟩
/-- `x3 → x1`. -/
def hQ : Action (Fin 4) := ⟨⟨3, true⟩, ⟨1, true⟩⟩
/-- `x1 → ¬x3`. -/
def hR : Action (Fin 4) := ⟨⟨1, true⟩, ⟨3, false⟩⟩
/-- `¬x1 → x2`. -/
def hS : Action (Fin 4) := ⟨⟨1, false⟩, ⟨2, true⟩⟩
/-- `x2 → x1`. -/
def hT : Action (Fin 4) := ⟨⟨2, true⟩, ⟨1, true⟩⟩
/-- `¬x0 → ¬x2`. -/
def hU : Action (Fin 4) := ⟨⟨0, false⟩, ⟨2, false⟩⟩

theorem odT_A : odT.Solves [hP, hQ, hR] := by
  refine ⟨⟨by decide, rfl, ⟨by decide, ?_, ⟨by decide, ?_, trivial⟩⟩⟩, ?_⟩
  · decide
  · decide
  · intro l hl
    simp only [odT, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> decide

theorem odT_B : odT.Solves [hS, hT, hU] := by
  refine ⟨⟨by decide, rfl, ⟨by decide, ?_, ⟨by decide, ?_, trivial⟩⟩⟩, ?_⟩
  · decide
  · decide
  · intro l hl
    simp only [odT, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> decide

/-- **No odometer, at a total goal, with self-flips excluded.**  Two plans of the *same*
length `3` solve the zero-slack task `odT` and end in the *same* state, yet they write
different variables: one writes `x3` twice and `x2` never, the other writes `x2` twice and
`x3` never.  Bjorner-Lovasz-Shor Theorem 1.1 ("the number of times a given node is fired is
the same in every legal game") has no analogue here even after fixing length and endpoint. -/
theorem odometer_fails_total :
    ∃ (T : Task (Fin 4)) (π₁ π₂ : List (Action (Fin 4))),
      T.Solves π₁ ∧ T.Solves π₂ ∧ π₁.length = π₂.length ∧
        run T.init π₁ = run T.init π₂ ∧
        flips π₁ 3 ≠ flips π₂ 3 ∧ flips π₁ 2 ≠ flips π₂ 2 :=
  ⟨odT, [hP, hQ, hR], [hS, hT, hU], odT_A, odT_B, by decide, by decide, by decide, by decide⟩

#print axioms Strips11.L6.sum_flips
#print axioms Strips11.L6.odometer_fails_total


end L6
end Strips11
