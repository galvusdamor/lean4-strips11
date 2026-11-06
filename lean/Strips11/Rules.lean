/-
  minLen-EXACT reduction rules (swarm smw52u8uw, member m1).

  `minLen_congr_of_acts` gives `minLen`-preserving action-set changes; from it:
  `minLen_filter_noopActs` (delete actions whose effect already holds under their own guard) and
  `minLen_filter_deadGuard` (delete actions whose guard can never be established).  Useful for normal-form
  work: they remove actions without changing the optimum, so a proof may assume them absent.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bipolar

namespace Strips11
namespace M1Rules

variable {n : ℕ}

/-- Applicability of a plan is monotone in the action set. -/
theorem valid_mono_acts {T T' : Task (Fin n)} (h : T'.acts ⊆ T.acts) {s : State (Fin n)} :
    ∀ {π : List (Action (Fin n))}, T'.Valid s π → T.Valid s π
  | [], _ => trivial
  | a :: t, hv => by
    rw [valid_cons] at hv ⊢
    exact ⟨h hv.1, hv.2.1, valid_mono_acts h hv.2.2⟩

/-- Applicability transfers to a task whose action set contains every action of the plan. -/
theorem valid_of_mem_acts {T T' : Task (Fin n)} {s : State (Fin n)} :
    ∀ {π : List (Action (Fin n))}, T.Valid s π → (∀ a ∈ π, a ∈ T'.acts) → T'.Valid s π
  | [], _, _ => trivial
  | a :: t, hv, hm => by
    rw [valid_cons] at hv ⊢
    exact ⟨hm a (by simp), hv.2.1,
      valid_of_mem_acts hv.2.2 (fun c hc => hm c (List.mem_cons_of_mem _ hc))⟩

/-- A plan of the smaller task is a plan of the larger one (same start, same goal). -/
theorem solves_mono_acts {T T' : Task (Fin n)} (hinit : T'.init = T.init)
    (hgoal : T'.goal = T.goal) (hsub : T'.acts ⊆ T.acts) {π : List (Action (Fin n))}
    (h : T'.Solves π) : T.Solves π := by
  refine ⟨?_, ?_⟩
  · exact hinit ▸ valid_mono_acts hsub h.1
  · intro l hl
    have hl' : l ∈ T'.goal := hgoal ▸ hl
    exact hinit ▸ h.2 l hl'

/-- **Reduction step, general form.**  If `T'` is a sub-task with the same start and the same goal,
and every *shortest* plan of `T` uses only actions of `T'`, then `minLen T' = minLen T`. -/
theorem minLen_congr_of_acts {T T' : Task (Fin n)} (hinit : T'.init = T.init)
    (hgoal : T'.goal = T.goal) (hsub : T'.acts ⊆ T.acts)
    (hcover : ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ a ∈ π, a ∈ T'.acts) :
    Witness.minLen T' = Witness.minLen T := by
  classical
  have key : ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      T'.Solves π := by
    intro π hπ hlen
    refine ⟨?_, ?_⟩
    · exact valid_of_mem_acts (hinit.symm ▸ hπ.1) (hcover π hπ hlen)
    · intro l hl
      have hl' : l ∈ T.goal := hgoal ▸ hl
      exact hinit ▸ hπ.2 l hl'
  have h1 : Witness.minLen T' ≤ Witness.minLen T := by
    by_cases hs : T.Solvable
    · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hs
      have := Witness.minLen_le (key π hπ hlen)
      omega
    · have hne : ¬ T'.Solvable := by
        rintro ⟨π, hπ⟩
        exact hs ⟨π, solves_mono_acts hinit hgoal hsub hπ⟩
      rw [Witness.minLen_eq_zero_of_not_solvable hs,
        Witness.minLen_eq_zero_of_not_solvable hne]
  have h2 : Witness.minLen T ≤ Witness.minLen T' := by
    by_cases hs : T'.Solvable
    · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hs
      have := Witness.minLen_le (solves_mono_acts hinit hgoal hsub hπ)
      omega
    · have hne : ¬ T.Solvable := by
        rintro ⟨π, hπ⟩
        obtain ⟨π', hπ', hlen'⟩ := Witness.minLen_spec ⟨π, hπ⟩
        exact hs ⟨π', key π' hπ' hlen'⟩
      rw [Witness.minLen_eq_zero_of_not_solvable hs,
        Witness.minLen_eq_zero_of_not_solvable hne]
  omega

/-! ### The two rules -/

/-- **Rule 1: no-op actions are removable.**  An action whose precondition literal *is* its effect
literal never changes the state, so no shortest plan uses one; deleting all of them from the task
preserves `minLen`. -/
theorem minLen_filter_noopActs (T : Task (Fin n)) :
    Witness.minLen { T with acts := T.acts.filter (fun a => a.pre ≠ a.eff) }
      = Witness.minLen T := by
  classical
  have hsub : ({ T with acts := T.acts.filter (fun a => a.pre ≠ a.eff) } : Task (Fin n)).acts
      ⊆ T.acts := Finset.filter_subset _ _
  refine minLen_congr_of_acts rfl rfl hsub ?_
  intro π hπ hlen a ha
  by_contra hmem
  have hAnd : ¬ (a ∈ T.acts ∧ a.pre ≠ a.eff) := fun h => hmem (Finset.mem_filter.mpr h)
  have hmemT : a ∈ T.acts := Witness.valid_imp_mem_acts hπ.1 a ha
  have heq : a.pre = a.eff := by
    by_contra hne
    exact hAnd ⟨hmemT, hne⟩
  have hnoop := DetEffect.noOpFree_of_shortest hπ hlen
  obtain ⟨π₁, π₂, hdec⟩ := List.append_of_mem ha
  have hv : T.Valid T.init (π₁ ++ a :: π₂) := hdec ▸ hπ.1
  rw [valid_append] at hv
  obtain ⟨-, hva⟩ := hv
  rw [valid_cons] at hva
  exact hnoop π₁ π₂ a hdec (heq ▸ hva.2.1)

/-- **Rule 2: dead guards are removable.**  If the literal `l` is false in the initial state and no
action of the task writes `l`'s variable, then no valid plan ever uses an action whose precondition
is `l`, so deleting those actions preserves `minLen`. -/
theorem minLen_filter_deadGuard (T : Task (Fin n)) (l : Lit (Fin n))
    (hinit : ¬ T.init.Sat l) (hnoW : ∀ a ∈ T.acts, a.eff.var ≠ l.var) :
    Witness.minLen { T with acts := T.acts.filter (fun a => a.pre ≠ l) }
      = Witness.minLen T := by
  classical
  have hsub : ({ T with acts := T.acts.filter (fun a => a.pre ≠ l) } : Task (Fin n)).acts
      ⊆ T.acts := Finset.filter_subset _ _
  refine minLen_congr_of_acts rfl rfl hsub ?_
  intro π hπ hlen a ha
  by_contra hmem
  have hAnd : ¬ (a ∈ T.acts ∧ a.pre ≠ l) := fun h => hmem (Finset.mem_filter.mpr h)
  have hmemT : a ∈ T.acts := Witness.valid_imp_mem_acts hπ.1 a ha
  have heq : a.pre = l := by
    by_contra hne
    exact hAnd ⟨hmemT, hne⟩
  obtain ⟨π₁, π₂, hdec⟩ := List.append_of_mem ha
  have hv : T.Valid T.init (π₁ ++ a :: π₂) := hdec ▸ hπ.1
  rw [valid_append] at hv
  obtain ⟨hv1, hva⟩ := hv
  rw [valid_cons] at hva
  have hsat : (run T.init π₁).Sat l := heq ▸ hva.2.1
  have hnoW' : ∀ c ∈ π₁, c.eff.var ≠ l.var := fun c hc =>
    hnoW c (Witness.valid_imp_mem_acts hv1 c hc)
  have hval := run_apply_of_no_write (s := T.init) (π := π₁) hnoW'
  refine hinit ?_
  show T.init l.var = l.val
  rw [← hval]
  exact hsat

#print axioms minLen_congr_of_acts
#print axioms minLen_filter_noopActs
#print axioms minLen_filter_deadGuard

end M1Rules
end Strips11
