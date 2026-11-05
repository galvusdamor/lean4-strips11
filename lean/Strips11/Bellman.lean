/-
The Bellman recurrence for plan length, as an exact law over *tasks*.

`Witness.minLen T` is the shortest plan length of `T` (`0` if `T` is unsolvable).  This file
records the structural law that every induction on plan length uses implicitly:

* `solves_cons_iff` : `T.Solves (a :: π) ↔ a ∈ T.acts ∧ T.init.Sat a.pre ∧ (advance T a).Solves π`
  where `advance T a` is `T` with the initial state moved to `step T.init a`.
* `minLen_eq_zero_iff` : `minLen T = 0 ↔ T.Solves [] ∨ ¬ T.Solvable`.
* `minLen_le_one_add` : an applicable action whose residual task is solvable bounds the optimum
  from above, `minLen T ≤ 1 + minLen (advance T a)`.
* `exists_minLen_eq_one_add` : the bound is attained — a shortest plan of a solvable task with
  `minLen T > 0` starts with an applicable action `a` for which
  `minLen T = 1 + minLen (advance T a)`.

Together the last two are the Bellman equation `minLen T = 1 + min_a minLen (advance T a)`
(minimum attained, all candidates bounded below); `Finset.min'` is avoided by stating the two
halves separately, which is also the form the proofs want.

Consequence, `minLen_le_succ_iff`: the level sets of `minLen` satisfy the recursion

    minLen T ≤ k + 1  ↔  ¬ T.Solvable ∨ T.Solves [] ∨
                          ∃ a ∈ T.acts, T.init.Sat a.pre ∧ (advance T a).Solvable ∧
                            minLen (advance T a) ≤ k

so `minLen T ≤ k` is decidable by `k`-fold descent without ever building a reachability set.
That recursion is implemented as the computable test `bd` (`bd_iff`, `minLen_eq_of_bd`).

No `sorry`; standard axioms only.
-/
import Strips11.Residual

namespace Strips11
namespace Bellman

open Witness

variable {n : ℕ}

/-! ## Decidability of `Task.Valid`

`Task.Valid` is a recursive `Prop`, so `decide` needs a `Decidable` instance; a Boolean
recursion and its correctness lemma supply it. -/

section Decidable

variable {V : Type u} [DecidableEq V]

/-- Boolean version of `Task.Valid`. -/
def validB (T : Task V) : State V → List (Action V) → Bool
  | _, [] => true
  | s, a :: t => decide (a ∈ T.acts) && decide (s.Sat a.pre) && validB T (step s a) t

theorem validB_iff (T : Task V) : ∀ (s : State V) (π : List (Action V)),
    (validB T s π = true ↔ T.Valid s π)
  | _, [] => by simp [validB, Task.Valid]
  | s, a :: t => by
    have ih := validB_iff T (step s a) t
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, Task.Valid]
    constructor
    · rintro ⟨⟨ha, hp⟩, ht⟩
      exact ⟨ha, hp, ih.mp ht⟩
    · rintro ⟨ha, hp, ht⟩
      exact ⟨⟨ha, hp⟩, ih.mpr ht⟩

instance decidableValid (T : Task V) (s : State V) (π : List (Action V)) :
    Decidable (T.Valid s π) :=
  decidable_of_iff _ (validB_iff T s π)

instance decidableSolves (T : Task V) (π : List (Action V)) : Decidable (T.Solves π) :=
  inferInstanceAs (Decidable (T.Valid T.init π ∧ ∀ l ∈ T.goal, (run T.init π).Sat l))

end Decidable

/-! ## The residual task -/

/-- The task whose initial state is the state reached by applying `a` at `T.init`. -/
def advance (T : Task (Fin n)) (a : Action (Fin n)) : Task (Fin n) :=
  { T with init := step T.init a }

@[simp] theorem advance_init (T : Task (Fin n)) (a : Action (Fin n)) :
    (advance T a).init = step T.init a := rfl

@[simp] theorem advance_goal (T : Task (Fin n)) (a : Action (Fin n)) :
    (advance T a).goal = T.goal := rfl

@[simp] theorem advance_acts (T : Task (Fin n)) (a : Action (Fin n)) :
    (advance T a).acts = T.acts := rfl

/-- `advance` does not change the action set, so validity is the same. -/
theorem advance_valid_iff (T : Task (Fin n)) (a : Action (Fin n)) (s : State (Fin n))
    (π : List (Action (Fin n))) : (advance T a).Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => exact Iff.rfl
  | cons b t ih =>
    show b ∈ (advance T a).acts ∧ s.Sat b.pre ∧ (advance T a).Valid (step s b) t ↔
      b ∈ T.acts ∧ s.Sat b.pre ∧ T.Valid (step s b) t
    rw [advance_acts, ih]

/-- **Cons law.**  A plan is a first action, applicable at the initial state, followed by a plan
of the residual task. -/
theorem solves_cons_iff (T : Task (Fin n)) (a : Action (Fin n)) (π : List (Action (Fin n))) :
    T.Solves (a :: π) ↔ a ∈ T.acts ∧ T.init.Sat a.pre ∧ (advance T a).Solves π := by
  constructor
  · rintro ⟨⟨ha, hp, hv⟩, hg⟩
    exact ⟨ha, hp, (advance_valid_iff T a _ π).mpr hv, hg⟩
  · rintro ⟨ha, hp, hv, hg⟩
    exact ⟨⟨ha, hp, (advance_valid_iff T a _ π).mp hv⟩, hg⟩

/-- A plan of the residual task extends to a plan of the whole task. -/
theorem solves_cons_of_advance {T : Task (Fin n)} {a : Action (Fin n)}
    {π : List (Action (Fin n))} (ha : a ∈ T.acts) (hp : T.init.Sat a.pre)
    (h : (advance T a).Solves π) : T.Solves (a :: π) :=
  (solves_cons_iff T a π).mpr ⟨ha, hp, h⟩

/-- The empty plan solves `T` exactly when the goal already holds. -/
theorem solves_nil_iff (T : Task (Fin n)) :
    T.Solves [] ↔ ∀ l ∈ T.goal, T.init.Sat l := by
  constructor
  · rintro ⟨_, hg⟩
    simpa [run] using hg
  · intro h
    exact ⟨trivial, by simpa [run] using h⟩

/-! ## The level-zero law -/

theorem minLen_eq_zero_iff (T : Task (Fin n)) :
    minLen T = 0 ↔ T.Solves [] ∨ ¬ T.Solvable := by
  constructor
  · intro h
    by_cases hs : T.Solvable
    · left
      obtain ⟨π, hπ, hlen⟩ := minLen_spec hs
      rw [h] at hlen
      rcases π with _ | ⟨a, t⟩
      · exact hπ
      · simp at hlen
    · exact Or.inr hs
  · rintro (h | h)
    · have hle : minLen T ≤ 0 := by simpa using minLen_le h
      omega
    · exact minLen_eq_zero_of_not_solvable h

theorem minLen_le_zero_iff (T : Task (Fin n)) :
    minLen T ≤ 0 ↔ T.Solves [] ∨ ¬ T.Solvable := by
  rw [← minLen_eq_zero_iff]
  omega

theorem minLen_pos_iff (T : Task (Fin n)) :
    0 < minLen T ↔ T.Solvable ∧ ¬ T.Solves [] := by
  constructor
  · intro h
    have hs : T.Solvable := by
      by_contra hnn
      rw [minLen_eq_zero_of_not_solvable hnn] at h
      omega
    exact ⟨hs, fun h0 => by
      have hle : minLen T ≤ 0 := by simpa using minLen_le h0
      omega⟩
  · rintro ⟨hs, h0⟩
    rcases Nat.eq_zero_or_pos (minLen T) with h | h
    · rw [minLen_eq_zero_iff] at h
      rcases h with h | h
      · exact absurd h h0
      · exact absurd hs h
    · exact h

/-! ## The two halves of the Bellman equation -/

/-- **One-step upper bound.**  An applicable action with solvable residual task bounds the
optimum from above. -/
theorem minLen_le_one_add (T : Task (Fin n)) (a : Action (Fin n)) (ha : a ∈ T.acts)
    (hp : T.init.Sat a.pre) (hs : (advance T a).Solvable) :
    minLen T ≤ 1 + minLen (advance T a) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hs
  have h1 : T.Solves (a :: π) := solves_cons_of_advance ha hp hπ
  have h2 := minLen_le h1
  rw [List.length_cons, hlen] at h2
  omega

/-- **Attainment.**  A shortest plan of a solvable task of positive length starts with an
applicable action at which the one-step bound is attained. -/
theorem exists_minLen_eq_one_add (T : Task (Fin n)) (hT : T.Solvable) (hpos : 0 < minLen T) :
    ∃ a ∈ T.acts, T.init.Sat a.pre ∧ (advance T a).Solvable ∧
      minLen T = 1 + minLen (advance T a) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  rcases π with _ | ⟨a, t⟩
  · simp at hlen
    omega
  · obtain ⟨ha, hp, hs⟩ := (solves_cons_iff T a t).mp hπ
    refine ⟨a, ha, hp, ⟨t, hs⟩, ?_⟩
    have h2 : minLen (advance T a) ≤ t.length := minLen_le hs
    have hle1 : minLen T ≤ 1 + minLen (advance T a) := minLen_le_one_add T a ha hp ⟨t, hs⟩
    have hlen' : t.length + 1 = minLen T := hlen
    have hle2 : 1 + minLen (advance T a) ≤ minLen T := by omega
    omega

/-- **Bellman equation, thin form.**  For a solvable task of positive length, the optimum is
`1 +` the minimum over the applicable actions of the residual optimum, where "minimum" is
expressed by the two previous lemmas: every candidate is at least `minLen T - 1`
(`minLen_le_one_add`, contrapositive) and one candidate attains it. -/
theorem minLen_eq_one_add_min (T : Task (Fin n)) (hT : T.Solvable) (hpos : 0 < minLen T) :
    (∃ a ∈ T.acts, T.init.Sat a.pre ∧ (advance T a).Solvable ∧
        minLen T = 1 + minLen (advance T a)) ∧
      (∀ a ∈ T.acts, ∀ _ : T.init.Sat a.pre, ∀ _ : (advance T a).Solvable,
        1 + minLen (advance T a) ≥ minLen T) :=
  ⟨exists_minLen_eq_one_add T hT hpos,
   fun a ha hp hs => minLen_le_one_add T a ha hp hs⟩

/-! ## The level-set recursion -/

/-- **Exact recursive law for `minLen T ≤ k + 1`.**  Deciding whether the optimum is at most
`k + 1` reduces to deciding the goal in the initial state and the optimum of the residual tasks
at level `k`. -/
theorem minLen_le_succ_iff (T : Task (Fin n)) (k : ℕ) :
    minLen T ≤ k + 1 ↔
      ¬ T.Solvable ∨ T.Solves [] ∨
        ∃ a ∈ T.acts, T.init.Sat a.pre ∧ (advance T a).Solvable ∧ minLen (advance T a) ≤ k := by
  constructor
  · intro h
    by_cases hT : T.Solvable
    · by_cases h0 : minLen T = 0
      · exact Or.inr (Or.inl ((minLen_eq_zero_iff T).mp h0 |> fun h' => by
          rcases h' with h' | h'
          · exact h'
          · exact absurd hT h'))
      · right; right
        have hpos : 0 < minLen T := by omega
        obtain ⟨a, ha, hp, hs, heq⟩ := exists_minLen_eq_one_add T hT hpos
        exact ⟨a, ha, hp, hs, by omega⟩
    · exact Or.inl hT
  · rintro (h | h | ⟨a, ha, hp, hs, hk⟩)
    · rw [minLen_eq_zero_of_not_solvable h]; omega
    · have hle : minLen T ≤ 0 := by simpa using minLen_le h
      omega
    · have := minLen_le_one_add T a ha hp hs; omega

/-! ## The non-conflating optimum

`minLen` is `0` both for "the goal already holds" and for "unsolvable", which is why
`minLen_le_succ_iff` carries a solvability disjunct.  `minLenE` takes values in `WithTop ℕ`
(`⊤` = unsolvable) and satisfies a clean recursion with no side condition. -/

/-- Shortest plan length with `⊤` for unsolvable tasks. -/
noncomputable def minLenE (T : Task (Fin n)) : WithTop ℕ := by
  classical exact if h : T.Solvable then (minLen T : WithTop ℕ) else ⊤

theorem minLenE_coe_of_solvable {T : Task (Fin n)} (h : T.Solvable) :
    minLenE T = (minLen T : WithTop ℕ) := by
  classical
  rw [minLenE]
  exact dif_pos h

theorem minLenE_eq_top_iff (T : Task (Fin n)) : minLenE T = ⊤ ↔ ¬ T.Solvable := by
  classical
  by_cases h : T.Solvable
  · rw [minLenE_coe_of_solvable h]
    simp [h]
  · rw [minLenE, dif_neg h]
    simp [h]

theorem minLenE_le_coe_iff (T : Task (Fin n)) (k : ℕ) :
    minLenE T ≤ (k : WithTop ℕ) ↔ T.Solvable ∧ minLen T ≤ k := by
  classical
  by_cases h : T.Solvable
  · rw [minLenE_coe_of_solvable h]
    constructor
    · intro hle
      exact ⟨h, by simpa using hle⟩
    · rintro ⟨-, hk⟩
      simpa using hk
  · have htop : minLenE T = ⊤ := (minLenE_eq_top_iff T).mpr h
    rw [htop]
    simp [h]

/-- **Base of the recursion.** -/
theorem minLenE_le_zero_iff (T : Task (Fin n)) :
    minLenE T ≤ ((0 : ℕ) : WithTop ℕ) ↔ T.Solves [] := by
  rw [minLenE_le_coe_iff]
  constructor
  · rintro ⟨hs, hle⟩
    rcases Nat.eq_zero_or_pos (minLen T) with h | h
    · exact ((minLen_eq_zero_iff T).mp h).resolve_right (fun hh => absurd hs hh)
    · omega
  · intro h
    exact ⟨⟨[], h⟩, by have := minLen_le h; simpa using this⟩

/-- **The recursion.**  `minLenE T ≤ k + 1` iff the goal already holds or some applicable action
has a residual task of value at most `k`.  Together with `minLenE_le_zero_iff` this makes
`minLenE T ≤ k` a `k`-fold computation over the task, with no reachability set and no
solvability side condition. -/
theorem minLenE_le_succ_iff (T : Task (Fin n)) (k : ℕ) :
    minLenE T ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔
      T.Solves [] ∨ ∃ a ∈ T.acts, T.init.Sat a.pre ∧ minLenE (advance T a) ≤ (k : WithTop ℕ) := by
  classical
  rw [minLenE_le_coe_iff]
  constructor
  · rintro ⟨hs, hle⟩
    by_cases h0 : minLen T = 0
    · left
      exact ((minLen_eq_zero_iff T).mp h0).resolve_right (fun hh => absurd hs hh)
    · right
      have hpos : 0 < minLen T := by omega
      obtain ⟨a, ha, hp, hsa, heq⟩ := exists_minLen_eq_one_add T hs hpos
      exact ⟨a, ha, hp, (minLenE_le_coe_iff _ k).mpr ⟨hsa, by omega⟩⟩
  · rintro (h | ⟨a, ha, hp, hlt⟩)
    · have h0 : minLen T ≤ 0 := by simpa using minLen_le h
      exact ⟨⟨[], h⟩, by omega⟩
    · obtain ⟨hsa, hle'⟩ := (minLenE_le_coe_iff _ k).mp hlt
      refine ⟨⟨a :: Classical.choose hsa, solves_cons_of_advance ha hp (Classical.choose_spec hsa)⟩, ?_⟩
      have := minLen_le_one_add T a ha hp hsa
      omega

/-! ## A computable bounded-optimum test

The recursion above is directly computable: `bd k T` descends `k` times over the task, branching on
the applicable actions, and needs no state space.  `bd_iff` is its correctness proof, and
`minLen_eq_of_bd` turns a positive evaluation at `k` plus negative evaluations below `k` into an
exact optimum. -/

/-- `bd k T = true` iff `T` has a plan of length at most `k` (bounded search over tasks). -/
def bd : ℕ → Task (Fin n) → Bool
  | 0, T => decide (T.Solves [])
  | k + 1, T =>
      decide (T.Solves []) ||
        decide (0 < (T.acts.filter (fun a => T.init.Sat a.pre ∧ bd k (advance T a) = true)).card)

/-- **Correctness of the bounded test.** -/
theorem bd_iff (k : ℕ) (T : Task (Fin n)) :
    bd k T = true ↔ minLenE T ≤ (k : WithTop ℕ) := by
  induction k generalizing T with
  | zero =>
    show decide (T.Solves []) = true ↔ minLenE T ≤ ((0 : ℕ) : WithTop ℕ)
    rw [decide_eq_true_eq, minLenE_le_zero_iff]
  | succ k ih =>
    show (decide (T.Solves []) ||
        decide (0 < (T.acts.filter (fun a => T.init.Sat a.pre ∧
          bd k (advance T a) = true)).card)) = true ↔
      minLenE T ≤ ((k + 1 : ℕ) : WithTop ℕ)
    rw [minLenE_le_succ_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        obtain ⟨a, hamem⟩ := Finset.card_pos.mp h
        obtain ⟨ha, hp, hb⟩ := Finset.mem_filter.mp hamem
        exact ⟨a, ha, hp, (ih (advance T a)).mp hb⟩
    · rintro (h | ⟨a, ha, hp, hle⟩)
      · exact Or.inl h
      · right
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp, (ih (advance T a)).mpr hle⟩⟩

/-- The bounded test in terms of `minLen`. -/
theorem bd_iff_minLen (k : ℕ) (T : Task (Fin n)) :
    bd k T = true ↔ T.Solvable ∧ minLen T ≤ k := by
  rw [bd_iff, minLenE_le_coe_iff]

theorem bd_false_iff (k : ℕ) (T : Task (Fin n)) :
    bd k T = false ↔ ¬ (T.Solvable ∧ minLen T ≤ k) := by
  rw [← bd_iff_minLen]
  cases bd k T <;> simp

/-- **Exact optimum by bounded evaluation.**  If `T` is solvable, `bd k T = true` and `bd j T` is
`false` for every `j < k`, then `minLen T = k`. -/
theorem minLen_eq_of_bd {k : ℕ} {T : Task (Fin n)} (hsol : T.Solvable) (hk : bd k T = true)
    (hlt : ∀ j, j < k → bd j T = false) : minLen T = k := by
  have h1 : minLen T ≤ k := ((bd_iff_minLen k T).mp hk).2
  rcases Nat.lt_or_ge (minLen T) k with h2 | h2
  · have hf : bd (minLen T) T = false := hlt _ h2
    have ht : bd (minLen T) T = true := (bd_iff_minLen _ T).mpr ⟨hsol, le_refl _⟩
    rw [hf] at ht
    exact absurd ht (by simp)
  · omega


/-! ## Monotonicity in the action set

For a solvable task, adding actions cannot make it harder.  Together with the goal monotonicity of
`Strips11/Sens.lean` (`minLen_goalSet_le`) this is the monotonicity of the optimum in the task.
(The hypothesis `T.Solvable` is needed because `minLen` is `0` on unsolvable tasks: an unsolvable
task can become solvable, and then its `minLen` grows from `0`.) -/

theorem valid_mono {T T' : Task (Fin n)} (h : T.acts ⊆ T'.acts) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → T'.Valid s π
  | _, [], hv => hv
  | _, _ :: _, hv => ⟨h hv.1, hv.2.1, valid_mono h hv.2.2⟩

theorem minLen_withActs_le (T : Task (Fin n)) (A : Finset (Action (Fin n)))
    (h : T.acts ⊆ A) (hT : T.Solvable) : minLen { T with acts := A } ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  have hv : ({ T with acts := A }).Valid T.init π := valid_mono h hπ.1
  have hle := minLen_le (T := { T with acts := A }) (π := π) ⟨hv, hπ.2⟩
  rw [hlen] at hle
  exact hle

/-! ## A worked example of the bounded test

A one-variable task whose only action sets the variable to `true`: the test reports `false` at
level `0` and `true` at level `1`, and `minLen_eq_of_bd` turns that into the exact optimum. -/

/-- The one-action demo task. -/
def demoTask : Task (Fin 1) :=
  ⟨fun _ => false, {⟨0, true⟩}, {⟨⟨0, false⟩, ⟨0, true⟩⟩}⟩

#eval bd 0 demoTask
#eval bd 1 demoTask

theorem demo_solvable : demoTask.Solvable :=
  ⟨[⟨⟨0, false⟩, ⟨0, true⟩⟩], by decide, by decide⟩

/-- **The bounded test run by hand.**  `demoTask` needs exactly one step. -/
theorem demo_minLen : minLen demoTask = 1 := by
  refine minLen_eq_of_bd demo_solvable (k := 1) (by decide) (fun j hj => ?_)
  interval_cases j
  decide

#print axioms Strips11.Bellman.bd_iff
#print axioms Strips11.Bellman.minLen_eq_of_bd
#print axioms demo_minLen
#print axioms minLen_withActs_le

end Bellman
end Strips11

/-! ## Axiom check -/

#print axioms Strips11.Bellman.solves_cons_iff
#print axioms Strips11.Bellman.minLen_eq_zero_iff
#print axioms Strips11.Bellman.minLen_le_one_add
#print axioms Strips11.Bellman.exists_minLen_eq_one_add
#print axioms Strips11.Bellman.minLen_eq_one_add_min
#print axioms Strips11.Bellman.minLen_le_succ_iff
#print axioms Strips11.Bellman.minLenE_le_zero_iff
#print axioms Strips11.Bellman.minLenE_le_succ_iff
#print axioms Strips11.Bellman.bd_iff
#print axioms Strips11.Bellman.minLen_eq_of_bd
