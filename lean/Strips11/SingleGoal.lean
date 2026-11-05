/-
A sharp bound for single-literal goals: a solvable task whose goal has at most one literal
has a plan of length at most `n`.

The development's `Bounds.minLen_le_two_n_add_one` gives `2n+1` for this class (via
`(2n+1)^|G|` with `|G| ≤ 1`) and `HoleBound.minLen_le_two_n_of_goal_card_le_one` gives `2n`.

Proof.  `reachSet T s m` is the set of literals reachable from the literals true at `s` by a
chain of `m` support steps (`p` writes `l` iff some action has precondition `p` and effect
`l`), and `plan_of_reach` turns such a chain into a plan of the same length.  Two facts:

* `card (reachSet T s 0) = n`: exactly one literal per variable is true at a total state.
* the cardinality grows at every round before the sequence stabilises
  (`reachSet_card_lt_succ`), because the sequence is monotone.

So at round `k` the cardinality is at least `n + k`, while it is at most `2n`
(`reachSet_card_le`).  Hence the sequence stabilises by round `n`
(`reachSet_stabilises_card`), every reachable literal is reached within `n` rounds
(`reachSet_le_card`), and a solvable single-goal task has a plan of length at most `n`
(`minLen_le_card_of_goal_card_le_one`).

No `sorry`; standard axioms only.
-/
import Strips11.HoleBound
import Strips11.Bounds
import Strips11.Bellman

namespace Strips11

namespace Witness

open Classical

variable {n : ℕ}

/-! ### The initial level of the support closure has `n` elements -/

/-- The literals true at a total state are exactly the graph of the state: one per variable. -/
theorem reachSet_zero_eq_image (T : Task (Fin n)) (s : State (Fin n)) :
    reachSet T s 0 = Finset.univ.image (fun v : Fin n => (⟨v, s v⟩ : Lit (Fin n))) := by
  apply Finset.ext
  intro l
  rw [reachSet_zero, Finset.mem_image]
  constructor
  · intro h
    refine ⟨l.var, Finset.mem_univ _, ?_⟩
    obtain ⟨v, b⟩ := l
    simp only [State.Sat] at h
    simp only [h]
  · rintro ⟨v, -, rfl⟩
    simp [State.Sat]

/-- **The initial level of the closure has exactly `n` literals.** -/
theorem reachSet_zero_card (T : Task (Fin n)) (s : State (Fin n)) :
    (reachSet T s 0).card = n := by
  rw [reachSet_zero_eq_image, Finset.card_image_of_injective _ ?_, Finset.card_univ,
    Fintype.card_fin]
  intro a b hab
  exact congrArg Lit.var hab

/-! ### Strict growth before stabilisation -/

/-- A set that grows without being equal grows in cardinality. -/
theorem reachSet_card_lt_succ (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ}
    (h : reachSet T s m ≠ reachSet T s (m + 1)) :
    (reachSet T s m).card < (reachSet T s (m + 1)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨reachSet_mono T s m, h⟩)

/-- At round `k` the closure has at least `n + k` literals, as long as it has not stabilised
before round `k`. -/
theorem reachSet_card_ge (T : Task (Fin n)) (s : State (Fin n)) :
    ∀ k : ℕ, (∀ j, j < k → reachSet T s j ≠ reachSet T s (j + 1)) →
      n + k ≤ (reachSet T s k).card := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using le_of_eq (reachSet_zero_card T s).symm
  | succ i ih =>
    intro h
    have h1 : (reachSet T s i).card < (reachSet T s (i + 1)).card :=
      reachSet_card_lt_succ T s (h i (by omega))
    have h2 : n + i ≤ (reachSet T s i).card := ih (fun j hj => h j (by omega))
    omega

/-- Stabilisation propagates: once a round does not grow, no later round grows. -/
theorem reachSet_stable_of_eq (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ}
    (h : reachSet T s m = reachSet T s (m + 1)) :
    ∀ j, m ≤ j → reachSet T s j = reachSet T s m := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have hstep : reachSet T s (i + 1) = reachSet T s i := by
      apply Finset.ext
      intro l
      rw [reachSet_succ, ih]
      exact (reachSet_succ T s m l).symm.trans (by rw [h])
    rw [hstep, ih]

/-- **The closure stabilises by round `n`.** -/
theorem reachSet_stabilises_card (T : Task (Fin n)) (s : State (Fin n)) :
    reachSet T s n = reachSet T s (n + 1) := by
  by_contra hne
  have hstrict : ∀ j, j < n + 1 → reachSet T s j ≠ reachSet T s (j + 1) := by
    intro j hj hcontra
    apply hne
    have hprop := reachSet_stable_of_eq T s hcontra
    rw [hprop n (by omega), hprop (n + 1) (by omega)]
  have h1 : n + (n + 1) ≤ (reachSet T s (n + 1)).card :=
    reachSet_card_ge T s (n + 1) hstrict
  have h2 := reachSet_card_le T s (n + 1)
  omega

/-- **Every reachable literal is reached within `n` support steps.** -/
theorem reachSet_le_card (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} {l : Lit (Fin n)}
    (hl : l ∈ reachSet T s m) : l ∈ reachSet T s n := by
  by_cases h : m ≤ n
  · exact reachSet_mono_le T s h hl
  · have hconst := reachSet_stable_of_eq T s (reachSet_stabilises_card T s)
    rw [hconst m (by omega)] at hl
    exact hl

/-! ### The sharp single-goal bound -/

/-- **A goal with at most one literal costs at most `n` steps.**  This sharpens
`minLen_le_two_n_of_goal_card_le_one` (`2n`) and `minLen_le_two_n_add_one` (`2n+1`). -/
theorem minLen_le_card_of_goal_card_le_one {T : Task (Fin n)} (hsol : T.Solvable)
    (hgoal : T.goal.card ≤ 1) : minLen T ≤ n := by
  obtain ⟨π, hπ, -⟩ := minLen_spec hsol
  have hsub : ∀ a ∈ T.goal, ∀ b ∈ T.goal, a = b := Finset.card_le_one.1 hgoal
  rcases Finset.eq_empty_or_nonempty T.goal with hemp | ⟨l, hl⟩
  · have hz : T.Solves [] := by
      refine ⟨trivial, fun x hx => ?_⟩
      rw [hemp] at hx
      exact absurd hx (by simp)
    have h0 : minLen T ≤ 0 := by simpa using minLen_le hz
    omega
  · have hsingle : T.goal = {l} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hl, ?_⟩
      intro x hx
      exact hsub x hx l hl
    obtain ⟨m, hm⟩ := reach_of_plan T T.init π l hπ.1 (hπ.2 l hl)
    have hm' : l ∈ reachSet T T.init n := reachSet_le_card T T.init hm
    obtain ⟨π', hv', hs', hlen'⟩ := plan_of_reach T T.init n l hm'
    have hsolves : T.Solves π' := by
      refine ⟨hv', fun x hx => ?_⟩
      rw [hsingle] at hx
      rw [Finset.mem_singleton] at hx
      rwa [hx]
    have := minLen_le hsolves
    omega

#print axioms reachSet_zero_card
#print axioms reachSet_stabilises_card
#print axioms reachSet_le_card
#print axioms minLen_le_card_of_goal_card_le_one


/-! ### Attainment: the bound `n` cannot be lowered

`chainTask2` and `chainTask3` below are the chain tasks on 2 and 3 variables: all variables
start `true`, the goal is `v₀ = false`, and the actions are the chain
`v₀ = 1 → v₁ = 0`, `v₁ = 0 → v₂ = 0`, …, `vₙ₋₁ = 0 → v₀ = 0`.  Every action of the family
writes a single `false` and no action ever sets a variable `true`, so to falsify `v₀` one must
first falsify `v₁, …, vₙ₋₁` in that order: the shortest plan has length exactly `n`.
Both instances are decided by the kernel with the bounded-optimum test of `Strips11/Bellman.lean`.
-/

/-- The chain task on 2 variables. -/
def chainTask2 : Task (Fin 2) where
  init := fun _ => true
  goal := {(⟨0, false⟩ : Lit (Fin 2))}
  acts := {(⟨(⟨0, true⟩ : Lit (Fin 2)), (⟨1, false⟩ : Lit (Fin 2))⟩ : Action (Fin 2)),
           ⟨(⟨1, false⟩ : Lit (Fin 2)), (⟨0, false⟩ : Lit (Fin 2))⟩}

/-- The chain task on 3 variables. -/
def chainTask3 : Task (Fin 3) where
  init := fun _ => true
  goal := {(⟨0, false⟩ : Lit (Fin 3))}
  acts := {(⟨(⟨0, true⟩ : Lit (Fin 3)), (⟨1, false⟩ : Lit (Fin 3))⟩ : Action (Fin 3)),
           ⟨(⟨1, false⟩ : Lit (Fin 3)), (⟨2, false⟩ : Lit (Fin 3))⟩,
           ⟨(⟨2, false⟩ : Lit (Fin 3)), (⟨0, false⟩ : Lit (Fin 3))⟩}

/-- The two-step plan of `chainTask2`. -/
theorem chainTask2_solves :
    chainTask2.Solves [⟨(⟨0, true⟩ : Lit (Fin 2)), (⟨1, false⟩ : Lit (Fin 2))⟩,
                       ⟨(⟨1, false⟩ : Lit (Fin 2)), (⟨0, false⟩ : Lit (Fin 2))⟩] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, trivial⟩, ?_⟩
  intro l hl
  have h : chainTask2.goal = ({(⟨0, false⟩ : Lit (Fin 2))} : Finset (Lit (Fin 2))) := rfl
  rw [h] at hl
  have hl' : l = (⟨0, false⟩ : Lit (Fin 2)) := Finset.mem_singleton.1 hl
  subst hl'
  decide

/-- The three-step plan of `chainTask3`. -/
theorem chainTask3_solves :
    chainTask3.Solves [⟨(⟨0, true⟩ : Lit (Fin 3)), (⟨1, false⟩ : Lit (Fin 3))⟩,
                       ⟨(⟨1, false⟩ : Lit (Fin 3)), (⟨2, false⟩ : Lit (Fin 3))⟩,
                       ⟨(⟨2, false⟩ : Lit (Fin 3)), (⟨0, false⟩ : Lit (Fin 3))⟩] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩, ?_⟩
  intro l hl
  have h : chainTask3.goal = ({(⟨0, false⟩ : Lit (Fin 3))} : Finset (Lit (Fin 3))) := rfl
  rw [h] at hl
  have hl' : l = (⟨0, false⟩ : Lit (Fin 3)) := Finset.mem_singleton.1 hl
  subst hl'
  decide

/-- **The single-goal bound `n` is attained at `n = 2`**: `minLen = 2 = n`. -/
theorem chainTask2_minLen : minLen chainTask2 = 2 := by
  have hsol : chainTask2.Solvable := ⟨_, chainTask2_solves⟩
  have hle : minLen chainTask2 ≤ 2 := by
    have := minLen_le chainTask2_solves
    simpa using this
  have h2 : Bellman.bd 1 chainTask2 = false := by decide
  have hgt := (Bellman.bd_false_iff 1 chainTask2).1 h2
  have hmin : ¬ (minLen chainTask2 ≤ 1) := fun h => hgt ⟨hsol, h⟩
  omega

/-- **The single-goal bound `n` is attained at `n = 3`**: `minLen = 3 = n`. -/
theorem chainTask3_minLen : minLen chainTask3 = 3 := by
  have hsol : chainTask3.Solvable := ⟨_, chainTask3_solves⟩
  have hle : minLen chainTask3 ≤ 3 := by
    have := minLen_le chainTask3_solves
    simpa using this
  have h2 : Bellman.bd 2 chainTask3 = false := by decide
  have hgt := (Bellman.bd_false_iff 2 chainTask3).1 h2
  have hmin : ¬ (minLen chainTask3 ≤ 2) := fun h => hgt ⟨hsol, h⟩
  omega

#print axioms chainTask2_minLen
#print axioms chainTask3_minLen

end Witness

end Strips11
