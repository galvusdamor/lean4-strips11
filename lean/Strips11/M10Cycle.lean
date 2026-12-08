/-
  **THE PROFILE CAN ONLY GROW ON CYCLIC VARIABLES** (swarm `smwdmdh36`, member m10.)

  Companion of `M10LapRefute` (which refutes the constant lap bound).  The chain-based reduction
  `wcnt ≤ n * (D+1)` needs a bound on laps, and `M10LapRefute` shows laps grow like `4n` on the
  certified engines, so a chain-based route cannot give the profile bound `wcnt ≤ c * n`.  The
  honest per-variable statement — the one that survives — is this file:

      if there is NO dependency cycle through `v` (no `Dep'`-cycle `v → … → v`), then every
      justified plan writes `v` at most `n` times.

  This strictly generalises `M7Chain.wcnt_le_n_of_acyclicD'` (which needs acyclicity at EVERY
  variable) to a per-variable hypothesis, and it needs no shortness, no `NoSelf`, and no task
  hypothesis beyond validity.  Equivalently (contrapositive):

      more than `n` writes of `v` in a justified plan  ⟹  `v` lies on a `Dep'`-cycle,

  i.e. the profile problem lives entirely on the cyclic variables.

  MECHANISM.  Consecutive steps of a `justR`-chain are `Dep'` edges (`dep'_of_justR`), so `k`
  iterates of `justR` give a `Dep'`-walk (`transGen_of_rIter`); hence a repeat of `v` on one chain
  is a `Dep'`-cycle through `v`.  Without such a cycle the terminal-fibre map is injective on the
  writes of `v` (`eq_of_same_term_of_noCycle`), and there are at most `#terms ≤ n` fibres.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.M7Chain

set_option maxHeartbeats 2000000

namespace Strips11
namespace M10Cycle

open Strips11.Justify

variable {n : ℕ}

/-! ## 0  Every plan step is a task action -/

theorem acts_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ a ∈ π, a ∈ T.acts := by
  induction π generalizing s with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact ih (s := step s b) h.2.2 a ha

/-! ## 1  A `justR` link is a dependency edge -/

/-- **A `justR` link is a `Dep'` edge**: the reader at `j` is a task action (`Valid`), it reads
`wvar i` (`justR_spec`) and writes `wvar j`, and the two variables differ (`justR_wvar_ne`). -/
theorem dep'_of_justR {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i j : Fin π.length} (h : justR π i = some j) :
    SelfRank.Dep' T (wvar π i) (wvar π j) := by
  obtain ⟨h1, h2, h3⟩ := justR_spec h
  refine ⟨Ne.symm (justR_wvar_ne h), ?_⟩
  have hpre : (π[j.1]'j.2).pre.var = wvar π i := by
    have h' : preAt π j.1 = some (wvar π i) := h3
    rw [preAt_getElem j.2] at h'
    exact Option.some.inj h'
  exact ⟨π[j.1]'j.2, acts_of_valid hval _ (List.getElem_mem _), hpre, rfl⟩

/-- **`k` iterates of `justR` are a `Dep'`-walk.** -/
theorem transGen_of_rIter {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i : Fin π.length} (k : ℕ) (hk : 0 < k) {j : Fin π.length}
    (h : rIter π k i = some j) :
    Relation.TransGen (SelfRank.Dep' T) (wvar π i) (wvar π j) := by
  induction k generalizing j with
  | zero => exact absurd hk (by omega)
  | succ m ih =>
      cases m with
      | zero =>
          rw [rIter_one] at h
          exact Relation.TransGen.single (dep'_of_justR hval h)
      | succ m' =>
          rw [rIter_succ] at h
          obtain ⟨p, hp, hpj⟩ := Option.bind_eq_some_iff.mp h
          exact (ih (Nat.succ_pos m') hp).tail (dep'_of_justR hval hpj)

/-! ## 2  A repeat of `v` on a chain is a cycle through `v` -/

/-- **Writes of a non-cyclic variable on one chain coincide.**  `M7Chain.eq_of_same_term` with the
global-chain-nodup hypothesis replaced by "no `Dep'`-cycle at `v`". -/
theorem eq_of_same_term_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {v : Fin n}
    (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) v v)
    {i i' : Fin π.length} (hterm : M7Chain.termOf π i = M7Chain.termOf π i')
    (hi : wvar π i = v) (hi' : wvar π i' = v) : i' = i := by
  have hi0 : rIter π (lev π i - 1) i = some (M7Chain.termOf π i) := M7Chain.termOf_spec π i
  have hi0' : rIter π (lev π i' - 1) i' = some (M7Chain.termOf π i') := M7Chain.termOf_spec π i'
  rw [← hterm] at hi0'
  rcases M7Chain.ancestor_comparable hi0 hi0' with ⟨k, hk⟩ | ⟨k, hk⟩
  · by_cases hk0 : k = 0
    · rw [hk0, rIter_zero, Option.some.injEq] at hk
      exact hk
    · exfalso
      have hpos : 0 < k := by omega
      have hw := transGen_of_rIter hval k hpos hk
      rw [hi', hi] at hw
      exact hcyc hw
  · by_cases hk0 : k = 0
    · rw [hk0, rIter_zero, Option.some.injEq] at hk
      exact hk.symm
    · exfalso
      have hpos : 0 < k := by omega
      have hw := transGen_of_rIter hval k hpos hk
      rw [hi, hi'] at hw
      exact hcyc hw

/-! ## 3  The per-variable profile bound -/

/-- **THE PER-VARIABLE PROFILE BOUND (`c = 1`).**  In a justified plan, a variable that lies on NO
`Dep'`-cycle is written at most `n` times.  No shortness, no `NoSelf`, no task hypothesis. -/
theorem wcnt_le_n_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {v : Fin n} (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) v v) :
    M2Delta.wcnt π v ≤ n := by
  classical
  have key : (Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).card
      ≤ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
    refine Finset.card_le_card_of_injOn (M7Chain.termOf π) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact M7Chain.termOf_isTerm π i
    · intro i hi i' hi' heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact (eq_of_same_term_of_noCycle hval hcyc heq hi hi').symm
  rw [M7Chain.wcnt_eq_card]
  exact le_trans key (le_trans (card_terms_le_written π hjust) (card_written_le π))

/-- **CONTRAPOSITIVE: `n` writes of `v` force a `Dep'`-cycle through `v`.**  So in a shortest plan,
any variable written more than `n` times (which `M8Active.all_written_of_big` shows is the shape of a
`P4n` counterexample) lies on a dependency cycle. -/
theorem exists_dep_cycle_of_n_lt {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {v : Fin n} (h : n < M2Delta.wcnt π v) :
    Relation.TransGen (SelfRank.Dep' T) v v := by
  by_contra hcon
  have := wcnt_le_n_of_noCycle (v := v) hval hjust hcon
  omega

/-- **Consistency: `M7Chain.wcnt_le_n_of_acyclicD'` is the special case in which no variable lies on
a `Dep'`-cycle.** -/
theorem wcnt_le_n_of_acyclicD'_recovered {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hac : SelfRank.AcyclicD' T) (hval : T.Valid T.init π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) (v : Fin n) :
    M2Delta.wcnt π v ≤ n :=
  wcnt_le_n_of_noCycle hval hjust (hac v)

/-- **Shortest-plan form**: every solvable task with no `Dep'`-cycle at `v` has a shortest plan
writing `v` at most `n` times (the per-variable form of `exists_shortest_profile_of_acyclicD'`). -/
theorem exists_shortest_profile_at_of_noCycle (T : Task (Fin n)) (hT : T.Solvable) (v : Fin n)
    (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) v v) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      M2Delta.wcnt π v ≤ n := by
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  exact ⟨π, hsol, hlen, wcnt_le_n_of_noCycle hsol.1 hjust hcyc⟩

#print axioms Strips11.M10Cycle.acts_of_valid
#print axioms Strips11.M10Cycle.dep'_of_justR
#print axioms Strips11.M10Cycle.transGen_of_rIter
#print axioms Strips11.M10Cycle.eq_of_same_term_of_noCycle
#print axioms Strips11.M10Cycle.wcnt_le_n_of_noCycle
#print axioms Strips11.M10Cycle.exists_dep_cycle_of_n_lt
#print axioms Strips11.M10Cycle.wcnt_le_n_of_acyclicD'_recovered
#print axioms Strips11.M10Cycle.exists_shortest_profile_at_of_noCycle

