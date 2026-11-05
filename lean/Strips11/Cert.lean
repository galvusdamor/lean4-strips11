/-
Certificates for the NEGATIVE side of the STRIPS-1-1 witness question.

`Cost.lean` verifies *plans* (a positive certificate: guess a plan, check it).  This file
studies the natural certificate format for *unsolvability*: an inductive invariant, i.e. a
set `S` of states with

* `T.init ∈ S`                     (the start is in the set),
* `S` is closed under every applicable action, and
* no state of `S` satisfies the goal.

Such an `S` refutes `T.Solvable`, and the *reachable set* is the minimal such `S`, so every
inductive invariant is at least as large as the reachable set.

**Main negative result.**  There is an explicit `n`-variable task with a *total* goal which

* is unsolvable, and whose unsolvability has a one-line invariant proof, but
* reaches every state except the goal state,

so *every* enumerated inductive-invariant certificate for it has at least `2 ^ n - 1` states:
the reachable-set format is exponentially weak.  The bound is attained by the complement of
the goal state (`closed_erase_allTrue`, `card_erase_allTrue`).

Everything is proved for all `n` — no `decide`.
-/
import Strips11.Basic

namespace Strips11
namespace Cert

variable {V : Type} [DecidableEq V]

section
/-! ### A `Fintype` instance for actions (`Basic.lean` provides only `DecidableEq`) -/

/-- Actions are pairs of literals. -/
def actionEquiv : Action V ≃ Lit V × Lit V where
  toFun a := (a.pre, a.eff)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by obtain ⟨p₁, p₂⟩ := p; rfl

-- A `local` instance: keeps the merge into the shared development free of instance clashes.
local instance instActionFintype [Fintype V] : Fintype (Action V) :=
  Fintype.ofEquiv _ actionEquiv.symm

/-! ### Reachability and the inductive-invariant certificate format -/

/-- `s` is reachable from the initial state by a valid plan. -/
def Reach (T : Task V) (s : State V) : Prop :=
  ∃ π : List (Action V), T.Valid T.init π ∧ run T.init π = s

theorem run_append (s : State V) :
    ∀ (l₁ l₂ : List (Action V)), run s (l₁ ++ l₂) = run (run s l₁) l₂
  | [], _ => rfl
  | a :: t, l₂ => run_append (step s a) t l₂

theorem valid_append (T : Task V) (s : State V) :
    ∀ (l₁ l₂ : List (Action V)),
      T.Valid s (l₁ ++ l₂) ↔ T.Valid s l₁ ∧ T.Valid (run s l₁) l₂
  | [], _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | a :: t, l₂ => by
      have h := valid_append T (step s a) t l₂
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) (t ++ l₂)) ↔
        (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t) ∧ T.Valid (run (step s a) t) l₂
      rw [h]
      tauto

theorem valid_singleton (T : Task V) (s : State V) (a : Action V) :
    T.Valid s [a] ↔ a ∈ T.acts ∧ s.Sat a.pre := by
  simp [Task.Valid]

theorem reach_init (T : Task V) : Reach T T.init := ⟨[], trivial, rfl⟩

theorem reach_step {T : Task V} {s : State V} (h : Reach T s) {a : Action V}
    (ha : a ∈ T.acts) (hp : s.Sat a.pre) : Reach T (step s a) := by
  obtain ⟨π, hv, hrun⟩ := h
  refine ⟨π ++ [a], ?_, ?_⟩
  · rw [valid_append, valid_singleton]
    exact ⟨hv, ha, by rw [hrun]; exact hp⟩
  · rw [run_append, hrun]
    rfl

/-- An inductive invariant: a set of states containing the start, closed under applicable
actions. -/
def Closed (T : Task V) (S : Finset (State V)) : Prop :=
  T.init ∈ S ∧ ∀ s ∈ S, ∀ a ∈ T.acts, s.Sat a.pre → step s a ∈ S

theorem closed_contains_run {T : Task V} {S : Finset (State V)} (hS : Closed T S) :
    ∀ (s : State V) (π : List (Action V)), s ∈ S → T.Valid s π → run s π ∈ S
  | _, [], hs, _ => hs
  | s, a :: t, hs, hv => by
      obtain ⟨ha, hp, hvt⟩ := hv
      exact closed_contains_run hS (step s a) t (hS.2 s hs a ha hp) hvt

/-- Completeness of the format: every closed set contains the reachable set. -/
theorem closed_contains_reach {T : Task V} {S : Finset (State V)} (hS : Closed T S) :
    ∀ s, Reach T s → s ∈ S := by
  rintro s ⟨π, hv, rfl⟩
  exact closed_contains_run hS T.init π hS.1 hv

/-- Soundness of the format: a closed, goal-free set refutes solvability. -/
theorem closed_sound {T : Task V} {S : Finset (State V)} (hS : Closed T S)
    (havoid : ∀ s ∈ S, ∃ l ∈ T.goal, ¬ s.Sat l) : ¬ T.Solvable := by
  rintro ⟨π, hv, hg⟩
  obtain ⟨l, hl, hnot⟩ := havoid _ (closed_contains_run hS T.init π hS.1 hv)
  exact hnot (hg l hl)

/-! ### The gadget: set `x j := 1` only while some other variable is `0` -/

/-- The all-true state. -/
def allTrue (n : ℕ) : State (Fin n) := fun _ => true

/-- The all-false state. -/
def allFalse (n : ℕ) : State (Fin n) := fun _ => false

/--
The actions `(x i = a, x j = b)` with `i ≠ j`, except those with `a = b = true`: a variable
can always be set to `0`, and can be set to `1` only while some *other* variable is `0`.
-/
def blockActs (n : ℕ) : Finset (Action (Fin n)) :=
  Finset.univ.filter fun a => a.pre.var ≠ a.eff.var ∧ (a.eff.val = false ∨ a.pre.val = false)

/-- The gadget task: start all-false, goal all-true, actions `blockActs`. -/
def blockTask (n : ℕ) : Task (Fin n) where
  init := allFalse n
  goal := Finset.univ.image fun i => (⟨i, true⟩ : Lit (Fin n))
  acts := blockActs n

theorem mem_blockActs {n : ℕ} {a : Action (Fin n)} :
    a ∈ blockActs n ↔ a.pre.var ≠ a.eff.var ∧ (a.eff.val = false ∨ a.pre.val = false) := by
  simp [blockActs]

/-- Some variable is false: the one-line certificate of unsolvability. -/
def HasFalse {n : ℕ} (s : State (Fin n)) : Prop := ∃ i, s i = false

theorem hasFalse_init {n : ℕ} (hn : 1 ≤ n) : HasFalse (allFalse n) :=
  ⟨⟨0, by omega⟩, rfl⟩

theorem hasFalse_step {n : ℕ} {s : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ blockActs n) (hp : s.Sat a.pre) (hs : HasFalse s) : HasFalse (step s a) := by
  obtain ⟨hne, heff | hpre⟩ := mem_blockActs.mp ha
  · refine ⟨a.eff.var, ?_⟩
    rw [step, State.set_same]
    exact heff
  · refine ⟨a.pre.var, ?_⟩
    rw [step, State.set_other _ _ hne]
    have hp' : s a.pre.var = a.pre.val := hp
    rw [hp', hpre]

theorem allTrue_not_hasFalse {n : ℕ} : ¬ HasFalse (allTrue n) := by
  rintro ⟨i, hi⟩
  simp [allTrue] at hi

/-! ### The gadget is unsolvable -/

theorem blockTask_unsolvable {n : ℕ} (hn : 1 ≤ n) : ¬ (blockTask n).Solvable := by
  rintro ⟨π, hv, hg⟩
  have hpres : ∀ (s : State (Fin n)) (π : List (Action (Fin n))),
      HasFalse s → (blockTask n).Valid s π → HasFalse (run s π) := by
    intro s π
    induction π generalizing s with
    | nil => intro hs _; exact hs
    | cons a t ih =>
        intro hs hv
        obtain ⟨ha, hp, hvt⟩ := hv
        exact ih (step s a) (hasFalse_step ha hp hs) hvt
  obtain ⟨i, hi⟩ := hpres (allFalse n) π (hasFalse_init hn) hv
  have hgoal : run (allFalse n) π i = true := by
    have h := hg (⟨i, true⟩ : Lit (Fin n)) (by simp [blockTask])
    simpa [State.Sat, blockTask] using h
  rw [hgoal] at hi
  simp at hi

/-! ### The gadget reaches every state except the goal -/

/-- The set of variables that are true. -/
def trueSet {n : ℕ} (s : State (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => s i = true

/-- **Length-controlled reachability.**  Any state that is zero at a prescribed variable `k`
is reachable by a plan of length exactly the number of variables that must be true: set them to
`1` one at a time, always guarded by `x k = 0`. -/
theorem reach_of_finset_len (n : ℕ) :
    ∀ (J : Finset (Fin n)) (k : Fin n), k ∉ J →
      ∃ π : List (Action (Fin n)), (blockTask n).Valid (allFalse n) π ∧
        run (allFalse n) π = (fun v => if v ∈ J then true else false) ∧ π.length = J.card := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
      intro k _
      refine ⟨[], trivial, ?_, rfl⟩
      funext v
      rfl
  | insert j J hj ih =>
      intro k hk
      have hkj : k ≠ j := by
        intro h
        apply hk
        rw [← h]
        exact Finset.mem_insert_self k J
      have hkJ : k ∉ J := fun h => hk (Finset.mem_insert_of_mem h)
      obtain ⟨π, hv, hrun, hlen⟩ := ih k hkJ
      refine ⟨π ++ [(⟨⟨k, false⟩, ⟨j, true⟩⟩ : Action (Fin n))], ?_, ?_, ?_⟩
      · rw [valid_append, valid_singleton]
        refine ⟨hv, ?_, ?_⟩
        · show (⟨⟨k, false⟩, ⟨j, true⟩⟩ : Action (Fin n)) ∈ blockActs n
          rw [mem_blockActs]
          exact ⟨hkj, Or.inr rfl⟩
        · rw [hrun]
          show (if k ∈ J then true else false) = false
          rw [if_neg hkJ]
      · rw [run_append, hrun]
        show step (fun v : Fin n => if v ∈ J then true else false)
            (⟨⟨k, false⟩, ⟨j, true⟩⟩ : Action (Fin n)) = _
        funext v
        by_cases hv' : v = j
        · subst hv'
          rw [step, State.set_same]
          simp
        · rw [step, State.set_other _ _ hv']
          have hm : (v ∈ insert j J) ↔ (v ∈ J) := by
            rw [Finset.mem_insert]
            exact ⟨fun h => h.elim (fun h' => absurd h' hv') id, fun h => Or.inr h⟩
          simp [hm]
      · rw [List.length_append, hlen, List.length_singleton, Finset.card_insert_of_notMem hj]

/-- Any state that is zero at a prescribed variable `k` is reachable. -/
theorem reach_of_finset (n : ℕ) (J : Finset (Fin n)) (k : Fin n) (hk : k ∉ J) :
    Reach (blockTask n) (fun v => if v ∈ J then true else false) := by
  obtain ⟨π, hv, hrun, -⟩ := reach_of_finset_len n J k hk
  exact ⟨π, hv, hrun⟩

/-- **Every state other than the goal state is reachable.** -/
theorem blockTask_reach {n : ℕ} {s : State (Fin n)} (hs : s ≠ allTrue n) :
    Reach (blockTask n) s := by
  have hex : ∃ k, s k = false := by
    by_contra h
    simp only [not_exists] at h
    refine hs (funext fun i => ?_)
    have h2 : s i ≠ false := h i
    cases h3 : s i
    · exact absurd h3 h2
    · rfl
  obtain ⟨k, hk⟩ := hex
  have hJk : k ∉ trueSet s := by
    simp [trueSet, hk]
  have key := reach_of_finset n (trueSet s) k hJk
  have heq : (fun v => if v ∈ trueSet s then true else false) = s := by
    funext v
    by_cases hv : v ∈ trueSet s
    · rw [if_pos hv]
      simpa [trueSet] using hv
    · rw [if_neg hv]
      have h2 : s v ≠ true := fun h => hv (by simp [trueSet, h])
      cases h3 : s v
      · rfl
      · exact absurd h3 h2
  rw [heq] at key
  exact key

/-! ### The size of every inductive invariant of the gadget -/

/-- A step from a state where the guard holds never produces the all-true state. -/
theorem step_ne_allTrue {n : ℕ} {s : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ blockActs n) (hp : s.Sat a.pre) : step s a ≠ allTrue n := by
  obtain ⟨hne, heff | hpre⟩ := mem_blockActs.mp ha
  · intro h
    have h1 : step s a a.eff.var = true := by rw [h]; rfl
    rw [step, State.set_same, heff] at h1
    simp at h1
  · intro h
    have h1 : step s a a.pre.var = true := by rw [h]; rfl
    rw [step, State.set_other _ _ hne] at h1
    have hp' : s a.pre.var = a.pre.val := hp
    rw [hp', hpre] at h1
    simp at h1

/-- The complement of the goal state is itself an inductive invariant of the gadget. -/
theorem closed_erase_allTrue {n : ℕ} (hn : 1 ≤ n) :
    Closed (blockTask n) (Finset.univ.erase (allTrue n)) := by
  constructor
  · rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have h1 := congrFun h ⟨0, by omega⟩
    simp [blockTask, allFalse, allTrue] at h1
  · intro s _ a ha hp
    rw [Finset.mem_erase]
    exact ⟨step_ne_allTrue ha hp, Finset.mem_univ _⟩

theorem card_erase_allTrue (n : ℕ) :
    (Finset.univ.erase (allTrue n)).card = 2 ^ n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [State]

/-- **Every inductive invariant of the gadget is exponentially large**: it contains the
complement of the goal state. -/
theorem blockTask_certificate_size {n : ℕ} (S : Finset (State (Fin n)))
    (hS : Closed (blockTask n) S) :
    2 ^ n - 1 ≤ S.card := by
  have hsub : Finset.univ.erase (allTrue n) ⊆ S := by
    intro s hs
    rw [Finset.mem_erase] at hs
    exact closed_contains_reach hS s (blockTask_reach hs.1)
  calc 2 ^ n - 1 = (Finset.univ.erase (allTrue n)).card := (card_erase_allTrue n).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **Main negative result.**  The gadget is unsolvable, and *every* inductive-invariant
certificate of its unsolvability has at least `2 ^ n - 1` states — although the one-line
invariant "some variable is false" proves it unsolvable. -/
theorem blockTask_no_small_certificate {n : ℕ} (S : Finset (State (Fin n)))
    (hS : Closed (blockTask n) S)
    (havoid : ∀ s ∈ S, ∃ l ∈ (blockTask n).goal, ¬ s.Sat l) :
    ¬ (blockTask n).Solvable ∧ 2 ^ n - 1 ≤ S.card :=
  ⟨closed_sound hS havoid, blockTask_certificate_size S hS⟩

/-- The gadget has a *total* goal: the goal pins every variable. -/
theorem card_goal_blockTask (n : ℕ) : (blockTask n).goal.card = n := by
  rw [blockTask]
  simp only
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ h
    simpa using h

/-! ### Consequences for the positive side -/

/-- A literals-digraph step: some action of the task produces `e` out of `p`. -/
def LitStep (T : Task V) (p e : Lit V) : Prop := ∃ a ∈ T.acts, a.pre = p ∧ a.eff = e

/-- `e` is producible from the literals true in `s` by a chain of actions. -/
def Producible (T : Task V) (s : State V) (e : Lit V) : Prop :=
  ∃ p, s.Sat p ∧ Relation.ReflTransGen (LitStep T) p e

/-- Literals are pairs. -/
def litEquiv : Lit V ≃ V × Bool where
  toFun l := (l.var, l.val)
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by obtain ⟨p₁, p₂⟩ := p; rfl

theorem card_lit_fin (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n := by
  rw [Fintype.card_congr (litEquiv (V := Fin n)), Fintype.card_prod]
  simp [Fintype.card_fin, Nat.mul_comm]

theorem card_action_fin (n : ℕ) : Fintype.card (Action (Fin n)) = 4 * n ^ 2 := by
  rw [Fintype.card_congr actionEquiv, Fintype.card_prod, card_lit_fin]
  ring

/-- **The gadget is polynomially described.**  Its action set has at most `4 n ^ 2` actions,
even though its reachable set has `2 ^ n - 1` states. -/
theorem card_blockActs_le (n : ℕ) : (blockActs n).card ≤ 4 * n ^ 2 := by
  calc (blockActs n).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (Action (Fin n)) := Finset.card_univ
    _ = 4 * n ^ 2 := card_action_fin n

theorem exists_other {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have h1 : (1 : ℕ) = i.val := congrArg Fin.val he
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro he
    have h1 : (0 : ℕ) = i.val := congrArg Fin.val he
    omega

/-- **Every goal literal of the gadget has a ready producer**: an action whose precondition
is true in the initial state.  Together with `blockTask_unsolvable` this refutes, for every
`n ≥ 2` and with no appeal to `decide`, the condition "every goal literal is producible from
the initial state, hence the task is solvable". -/
theorem producible_not_sufficient {n : ℕ} (hn : 2 ≤ n) :
    ¬ (blockTask n).Solvable ∧
      ∀ l ∈ (blockTask n).goal, Producible (blockTask n) (allFalse n) l := by
  refine ⟨blockTask_unsolvable (by omega), ?_⟩
  intro l hl
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hl
  rw [← hi]
  obtain ⟨j, hji⟩ := exists_other hn i
  refine ⟨⟨j, false⟩, rfl, Relation.ReflTransGen.single ?_⟩
  refine ⟨⟨⟨j, false⟩, ⟨i, true⟩⟩, ?_, rfl, rfl⟩
  show (⟨⟨j, false⟩, ⟨i, true⟩⟩ : Action (Fin n)) ∈ blockActs n
  rw [mem_blockActs]
  exact ⟨by simpa using hji, Or.inr rfl⟩


/-! ### The dual (barrier) format, and the exponential separation -/

/-- The dual certificate format for unsolvability: a set `F` of *forbidden* states which
contains the start, contains every goal state, and is closed *backwards* against actions
(no action leaves `F` and re-enters it). -/
def Barrier (T : Task V) (F : Finset (State V)) : Prop :=
  T.init ∉ F ∧
    (∀ s, (∀ l ∈ T.goal, s.Sat l) → s ∈ F) ∧
      (∀ s, s ∉ F → ∀ a ∈ T.acts, s.Sat a.pre → step s a ∉ F)

theorem barrier_sound {T : Task V} {F : Finset (State V)} (h : Barrier T F) :
    ¬ T.Solvable := by
  rintro ⟨π, hv, hg⟩
  have hnever : ∀ (s : State V) (π : List (Action V)), s ∉ F → T.Valid s π → run s π ∉ F := by
    intro s π
    induction π generalizing s with
    | nil => intro hs _; exact hs
    | cons a t ih =>
        intro hs hv
        obtain ⟨ha, hp, hvt⟩ := hv
        exact ih (step s a) (h.2.2 s hs a ha hp) hvt
  exact hnever T.init π h.1 hv (h.2.1 _ hg)

/-- **The barrier certificate of the gadget has one state.** -/
theorem barrier_blockTask {n : ℕ} (hn : 1 ≤ n) : Barrier (blockTask n) {allTrue n} := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_singleton]
    intro h
    have h1 := congrFun h ⟨0, by omega⟩
    simp [blockTask, allFalse, allTrue] at h1
  · intro s hs
    have hgoal : s = allTrue n := by
      funext i
      have h := hs (⟨i, true⟩ : Lit (Fin n)) (by simp [blockTask])
      simpa [allTrue, State.Sat] using h
    simp [hgoal]
  · intro s _ a ha hp
    simp only [Finset.mem_singleton]
    exact step_ne_allTrue ha hp

/-- **Exponential separation of the two certificate formats.**  For every `n ≥ 1` there is an
`n`-variable unsolvable task certified by a *single* forbidden state, while every
reachability-closure certificate of it needs at least `2 ^ n - 1` states.  Both formats are
sound and complete (`closed_sound`, `closed_contains_reach`, `barrier_sound`), so the gap is
a property of the formats, not of the tasks' difficulty. -/
theorem certificate_formats_separated {n : ℕ} (hn : 1 ≤ n) :
    Barrier (blockTask n) {allTrue n} ∧
      ({allTrue n} : Finset (State (Fin n))).card = 1 ∧
        ∀ S : Finset (State (Fin n)), Closed (blockTask n) S →
          (∀ s ∈ S, ∃ l ∈ (blockTask n).goal, ¬ s.Sat l) → 2 ^ n - 1 ≤ S.card := by
  refine ⟨barrier_blockTask hn, by simp, ?_⟩
  intro S hS havoid
  exact blockTask_certificate_size S hS

end

/-! ### The solvable sibling: a linear plan and an exponential reachable set -/

/-- The number of true variables. -/
def trueCount {n : ℕ} (s : State (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

theorem trueCount_step_le {n : ℕ} (s : State (Fin n)) (a : Action (Fin n)) :
    trueCount (step s a) ≤ trueCount s + 1 := by
  have hsub : (Finset.univ.filter fun i => step s a i = true) ⊆
      insert a.eff.var (Finset.univ.filter fun i => s i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i = a.eff.var
    · exact Or.inl h
    · refine Or.inr ?_
      rwa [step, State.set_other _ _ h] at hi
  calc trueCount (step s a)
      ≤ (insert a.eff.var (Finset.univ.filter fun i => s i = true)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun i => s i = true).card + 1 := Finset.card_insert_le _ _

theorem trueCount_run_le {n : ℕ} (π : List (Action (Fin n))) (s : State (Fin n)) :
    trueCount (run s π) ≤ trueCount s + π.length := by
  induction π generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.add_zero]
      exact Nat.le_refl _
  | cons a t ih =>
      have h1 : trueCount (run (step s a) t) ≤ trueCount (step s a) + t.length := ih (step s a)
      have h2 := trueCount_step_le s a
      show trueCount (run (step s a) t) ≤ trueCount s + (a :: t).length
      simp only [List.length_cons]
      omega

/-- `Task.Valid` depends on the action set only. -/
theorem valid_congr_acts {T T' : Task V} (h : T.acts = T'.acts) (s : State V) :
    ∀ π : List (Action V), T.Valid s π ↔ T'.Valid s π
  | [] => by simp [Task.Valid]
  | a :: t => by
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t) ↔
        (a ∈ T'.acts ∧ s.Sat a.pre ∧ T'.Valid (step s a) t)
      rw [h, valid_congr_acts h (step s a) t]

/-- The partial-goal sibling of the gadget: every variable except the first must be true. -/
def blockTaskP (n : ℕ) : Task (Fin n) where
  init := allFalse n
  goal := (Finset.univ.filter fun i => i.val ≠ 0).image fun i => (⟨i, true⟩ : Lit (Fin n))
  acts := blockActs n

theorem reach_blockTaskP_iff {n : ℕ} {s : State (Fin n)} :
    Reach (blockTaskP n) s ↔ Reach (blockTask n) s := by
  constructor
  · rintro ⟨π, hv, hrun⟩
    exact ⟨π, (valid_congr_acts (T := blockTaskP n) (T' := blockTask n) rfl (allFalse n) π).mp hv,
      hrun⟩
  · rintro ⟨π, hv, hrun⟩
    exact ⟨π, (valid_congr_acts (T := blockTaskP n) (T' := blockTask n) rfl (allFalse n) π).mpr hv,
      hrun⟩

/-- The partial-goal sibling is solvable in `n - 1` steps. -/
theorem blockTaskP_plan {n : ℕ} (hn : 1 ≤ n) :
    ∃ π : List (Action (Fin n)), (blockTaskP n).Solves π ∧ π.length = n - 1 := by
  obtain ⟨π, hv, hrun, hlen⟩ :=
    reach_of_finset_len n (Finset.univ.filter fun i : Fin n => i.val ≠ 0) ⟨0, by omega⟩ (by simp)
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · exact (valid_congr_acts (T := blockTask n) (T' := blockTaskP n) rfl (allFalse n) π).mp hv
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    show run (allFalse n) π i = true
    rw [hrun]
    exact if_pos (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi)
  · rw [hlen]
    have hJ : (Finset.univ.filter fun i : Fin n => i.val ≠ 0)
        = Finset.univ.erase (⟨0, by omega⟩ : Fin n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun he => h (by rw [he]), trivial⟩
      · rintro ⟨h1, -⟩ h0
        exact h1 (Fin.ext (by simpa using h0))
    rw [hJ, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- No plan for the partial-goal sibling is shorter than `n - 1`: each step raises the number
of true variables by at most one. -/
theorem blockTaskP_plan_length {n : ℕ} (hn : 1 ≤ n) {π : List (Action (Fin n))}
    (h : (blockTaskP n).Solves π) : n - 1 ≤ π.length := by
  obtain ⟨-, hg⟩ := h
  have hgoalall : ∀ i : Fin n, i.val ≠ 0 → run (allFalse n) π i = true := by
    intro i hi
    have hl : (⟨i, true⟩ : Lit (Fin n)) ∈ (blockTaskP n).goal := by
      simp only [blockTaskP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, rfl⟩
    exact hg _ hl
  have hsub : Finset.univ.erase (⟨0, by omega⟩ : Fin n) ⊆
      Finset.univ.filter fun i => run (allFalse n) π i = true := by
    intro i hi
    rw [Finset.mem_erase] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply hgoalall
    intro h0
    exact hi.1 (Fin.ext (by simpa using h0))
  have hcount : n - 1 ≤ trueCount (run (allFalse n) π) := by
    have h1 : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card
        ≤ trueCount (run (allFalse n) π) := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have h2 : trueCount (run (allFalse n) π) ≤ trueCount (allFalse n) + π.length :=
    trueCount_run_le π (allFalse n)
  have h3 : trueCount (allFalse n) = 0 := by simp [trueCount, allFalse]
  omega

/-- **Exact law, with the certificate-size contrast.**  For every `n ≥ 1` the partial-goal
gadget is solvable in exactly `n - 1` steps — a linear certificate — while its reachable set
(shared with the unsolvable gadget) has `2 ^ n - 1` states, so any reachability-closure
analysis of the same task must handle exponentially many states. -/
theorem plan_shorter_than_reachability {n : ℕ} (hn : 1 ≤ n) :
    (∃ π : List (Action (Fin n)), (blockTaskP n).Solves π ∧ π.length = n - 1) ∧
      (∀ π : List (Action (Fin n)), (blockTaskP n).Solves π → n - 1 ≤ π.length) ∧
        (∀ S : Finset (State (Fin n)), Closed (blockTask n) S →
          (∀ s ∈ S, ∃ l ∈ (blockTask n).goal, ¬ s.Sat l) → 2 ^ n - 1 ≤ S.card) :=
  ⟨blockTaskP_plan hn, fun _ h => blockTaskP_plan_length hn h,
    fun S hS _ => blockTask_certificate_size S hS⟩

end Cert
end Strips11

/-! ### Axiom audit -/
#print axioms Strips11.Cert.trueCount_run_le
#print axioms Strips11.Cert.blockTaskP_plan
#print axioms Strips11.Cert.blockTaskP_plan_length
#print axioms Strips11.Cert.plan_shorter_than_reachability

/-! ### Axiom audit -/
#print axioms Strips11.Cert.closed_sound
#print axioms Strips11.Cert.closed_contains_reach
#print axioms Strips11.Cert.barrier_sound
#print axioms Strips11.Cert.blockTask_unsolvable
#print axioms Strips11.Cert.blockTask_reach
#print axioms Strips11.Cert.blockTask_certificate_size
#print axioms Strips11.Cert.blockTask_no_small_certificate
#print axioms Strips11.Cert.barrier_blockTask
#print axioms Strips11.Cert.certificate_formats_separated
#print axioms Strips11.Cert.producible_not_sufficient
#print axioms Strips11.Cert.card_blockActs_le
