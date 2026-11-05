/-
  LOCAL state counting: a segment that writes `w` variables is at most `2^w` long
  (swarm smw3zfbu4, member m9).

  `wseg pi k1 k2` = the variables written by the actions at positions `[k1,k2)`.  Variables outside it
  keep their value through the segment, so every state of the segment is determined by `|wseg|` bits,
  and a shortest plan has no repeated state (otherwise the stretch between the two equal states could be
  deleted).  Hence

      segment_bound            :  k2 - k1 <= 2 ^ |wseg pi k1 k2|
      minLen_le_two_pow_split   :  for every cut k,
                                   minLen T <= 2 ^ |wseg pi 0 k| + 2 ^ |wseg pi k |pi||
      minLen_le_two_pow_pred    :  a variable written by no action gives minLen T <= 2 ^ (n-1)

  This makes the tree's global `minLen <= 2^n` LOCAL: the plan is cheap exactly when some cut makes
  both halves write few variables.  The honest limit: first-write phases (s = k) and last-write phases
  (t = r-k+1) both give only `2^(r+1) - 2`, so no phase decomposition of the tree's kind uses this, and
  a polynomial proof would need a cut whose two parts each write `O(log n)` variables, which
  shortestness does not force.

  Two dead ends are recorded with it (addendum 116): the flip-map balance law telescopes trivially and
  carries no length information; and compressed plan-program certificates `A . B^k . C` are no weaker
  than plans, because a powered block must be a cycle at its start and cycles are deletable.
-/
import Strips11.Bounds

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Bounds

namespace M9Seg

variable {n : ℕ}

/-- The variables written by the actions at positions `k1, ..., k2-1` of the plan. -/
def wseg (π : List (Action (Fin n))) (k₁ k₂ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v =>
    ∃ j : ℕ, ∃ hj : j < π.length, k₁ ≤ j ∧ j < k₂ ∧ (π.get ⟨j, hj⟩).eff.var = v)

theorem mem_wseg {π : List (Action (Fin n))} {k₁ k₂ : ℕ} {v : Fin n} :
    v ∈ wseg π k₁ k₂ ↔
      ∃ j : ℕ, ∃ hj : j < π.length, k₁ ≤ j ∧ j < k₂ ∧ (π.get ⟨j, hj⟩).eff.var = v := by
  simp [wseg]

/-- If no action of a list writes `w`, then `w` keeps its value. -/
theorem run_var_of_forall (s : State (Fin n)) (σ : List (Action (Fin n))) (w : Fin n)
    (h : ∀ a ∈ σ, a.eff.var ≠ w) : run s σ w = s w := by
  induction σ generalizing s with
  | nil => rfl
  | cons a t ih =>
      have ha : ∀ b ∈ t, b.eff.var ≠ w := fun b hb => h b (by simp [hb])
      have hb : a.eff.var ≠ w := h a (by simp)
      rw [run, ih (step s a) ha]
      simp only [step, State.set]
      exact if_neg (fun hv => hb hv.symm)

/-- Running the first `j+1` actions is running the first `j` and then the `j`-th. -/
theorem run_take_succ (s : State (Fin n)) (σ : List (Action (Fin n))) (j : ℕ)
    (hj : j < σ.length) :
    run s (σ.take (j + 1)) = step (run s (σ.take j)) (σ.get ⟨j, hj⟩) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, Bounds.run_append]
  rfl

/-- **Invariance of an unwritten variable on a segment.** -/
theorem run_take_invariant (T : Task (Fin n)) (π : List (Action (Fin n))) (w : Fin n) :
    ∀ (d k₁ : ℕ), k₁ + d ≤ π.length →
      (∀ j : ℕ, ∀ hj : j < π.length, k₁ ≤ j → j < k₁ + d →
        (π.get ⟨j, hj⟩).eff.var ≠ w) →
      run T.init (π.take (k₁ + d)) w = run T.init (π.take k₁) w := by
  intro d
  induction d with
  | zero => intro k₁ _ _; simp
  | succ d ih =>
      intro k₁ hlen hne
      have hlt : k₁ + d < π.length := by omega
      have hd : k₁ + (d + 1) = k₁ + d + 1 := by omega
      rw [hd]
      have hstep : run T.init (π.take (k₁ + d + 1)) w
          = step (run T.init (π.take (k₁ + d))) (π.get ⟨k₁ + d, hlt⟩) w := by
        rw [run_take_succ T.init π (k₁ + d) hlt]
      rw [hstep]
      have hnot : (π.get ⟨k₁ + d, hlt⟩).eff.var ≠ w :=
        hne (k₁ + d) hlt (by omega) (by omega)
      have hval : step (run T.init (π.take (k₁ + d))) (π.get ⟨k₁ + d, hlt⟩) w
          = run T.init (π.take (k₁ + d)) w := by
        simp only [step, State.set]
        exact if_neg (fun hv => hnot hv.symm)
      rw [hval]
      exact ih k₁ (by omega) (fun j hj h1 h2 => hne j hj h1 (by omega))

/-- **The segment bound.**  A contiguous segment of a shortest solving plan that spans
`k2 - k1` steps writes at most `2 ^ |S|` of them, where `S` is the set of variables written
in the segment. -/
theorem segment_bound (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ π.length) :
    k₂ - k₁ ≤ 2 ^ (wseg π k₁ k₂).card := by
  -- the state at time `t` restricted to the segment's writable variables
  set S := wseg π k₁ k₂ with hS
  have hoff : ∀ t : ℕ, k₁ ≤ t → t ≤ k₂ → ∀ w : Fin n, w ∉ S →
      run T.init (π.take t) w = run T.init (π.take k₁) w := by
    intro t ht1 ht2 w hw
    have ht : k₁ + (t - k₁) = t := by omega
    rw [← ht]
    refine run_take_invariant T π w (t - k₁) k₁ (by omega) ?_
    intro j hj h1 h2 hcon
    exact hw (by
      rw [hS, mem_wseg]
      exact ⟨j, hj, h1, by omega, hcon⟩)
  -- distinctness of the segment's states
  have hinj : ∀ t₁ t₂ : ℕ, k₁ ≤ t₁ → t₁ < t₂ → t₂ < k₂ →
      run T.init (π.take t₁) ≠ run T.init (π.take t₂) := by
    intro t₁ t₂ h1 hlt h2 heq
    obtain ⟨σ, hσ, hσlen⟩ :=
      Bounds.exists_shorter_of_run_eq T hπ hlt (by omega) heq
    have := Witness.minLen_le hσ
    omega
  -- the injection on `Fin (k₂ - k₁)`
  have hcard : Fintype.card (Fin (k₂ - k₁)) ≤ Fintype.card (S → Bool) := by
    refine Fintype.card_le_of_injective
      (fun (t : Fin (k₂ - k₁)) (v : S) => run T.init (π.take (k₁ + (t : ℕ))) (v : Fin n)) ?_
    intro t₁ t₂ heq
    by_contra hne
    rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with h | h | h
    · have e1 : k₁ + (t₁ : ℕ) ≤ k₁ + (t₂ : ℕ) := by omega
      have e2 : k₁ + (t₂ : ℕ) < k₂ := by have := t₂.2; omega
      have hfun : run T.init (π.take (k₁ + (t₁ : ℕ)))
          = run T.init (π.take (k₁ + (t₂ : ℕ))) := by
        funext w
        by_cases hw : w ∈ S
        · have hb := congrFun heq ⟨w, hw⟩
          simpa using hb
        · exact (hoff _ (by omega) (by omega) w hw).trans
            (hoff _ (by omega) (by omega) w hw).symm
      exact hinj _ _ (by omega) (by omega) e2 hfun
    · exact hne (Fin.ext h)
    · have e1 : k₁ + (t₂ : ℕ) ≤ k₁ + (t₁ : ℕ) := by omega
      have e2 : k₁ + (t₁ : ℕ) < k₂ := by have := t₁.2; omega
      have hfun : run T.init (π.take (k₁ + (t₂ : ℕ)))
          = run T.init (π.take (k₁ + (t₁ : ℕ))) := by
        funext w
        by_cases hw : w ∈ S
        · have hb := congrFun heq.symm ⟨w, hw⟩
          simpa using hb
        · exact (hoff _ (by omega) (by omega) w hw).trans
            (hoff _ (by omega) (by omega) w hw).symm
      exact hinj _ _ (by omega) (by omega) e2 hfun
  have hfin : Fintype.card (S → Bool) = 2 ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hfin, Fintype.card_fin] at hcard
  exact hcard

/-- **Corollary: only the variables that are ever written count.** -/
theorem minLen_exists_two_pow_written (T : Task (Fin n)) (h : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ minLen T ≤ 2 ^ (wseg π 0 π.length).card := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec h
  have h := segment_bound T hπ hlen (k₁ := 0) (k₂ := π.length) (by omega) (le_refl _)
  refine ⟨π, hπ, ?_⟩
  rw [← hlen]
  simpa using h

/-- **The split bound.**  For every cut of a shortest plan, the plan length is bounded by the
two segment bounds, so a variable written on only one side of the cut is counted once. -/
theorem minLen_le_two_pow_split (T : Task (Fin n)) (h : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ ∀ k : ℕ, k ≤ π.length →
      minLen T ≤ 2 ^ (wseg π 0 k).card + 2 ^ (wseg π k π.length).card := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec h
  refine ⟨π, hπ, fun k hk => ?_⟩
  have hb1 := segment_bound T hπ hlen (k₁ := 0) (k₂ := k) (by omega) hk
  have hb2 := segment_bound T hπ hlen (k₁ := k) (k₂ := π.length) (by omega) (le_refl _)
  have hgoal : π.length ≤ 2 ^ (wseg π 0 k).card + 2 ^ (wseg π k π.length).card := by
    have h1 : k ≤ 2 ^ (wseg π 0 k).card := by simpa using hb1
    have h2 : π.length - k ≤ 2 ^ (wseg π k π.length).card := hb2
    omega
  omega

end M9Seg

end Strips11

#print axioms Strips11.M9Seg.run_var_of_forall
#print axioms Strips11.M9Seg.segment_bound
#print axioms Strips11.M9Seg.minLen_exists_two_pow_written
#print axioms Strips11.M9Seg.minLen_le_two_pow_split

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Bounds

namespace M9Seg

/-- Every action of a valid plan belongs to the task. -/
theorem mem_acts_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ a ∈ π, a ∈ T.acts := by
  induction π generalizing s with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro a ha
      obtain ⟨hb, _, hrest⟩ := h
      rcases List.mem_cons.1 ha with rfl | hmem
      · exact hb
      · exact ih hrest a hmem

/-- **A variable no action writes costs a factor two.**  If some variable is not the effect
variable of any action of the task, then every plan writes only the other `n-1` variables, so
the segment bound gives `minLen <= 2 ^ (n-1)` — half of `Bounds.minLen_le_two_pow`. -/
theorem minLen_le_two_pow_pred (T : Task (Fin n)) (h : T.Solvable) (v : Fin n)
    (hv : ∀ a ∈ T.acts, a.eff.var ≠ v) : minLen T ≤ 2 ^ (n - 1) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec h
  have hseg := segment_bound T hπ hlen (k₁ := 0) (k₂ := π.length) (by omega) (le_refl _)
  have hmem := mem_acts_of_valid hπ.1
  have hnot : v ∉ wseg π 0 π.length := by
    rw [mem_wseg]
    rintro ⟨j, hj, -, -, he⟩
    exact hv (π.get ⟨j, hj⟩) (hmem _ (List.get_mem π ⟨j, hj⟩)) he
  have hsub : wseg π 0 π.length ⊆ (Finset.univ : Finset (Fin n)).erase v := by
    intro w hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    exact hnot hw
  have hcard : (wseg π 0 π.length).card ≤ n - 1 := by
    have h1 : (wseg π 0 π.length).card ≤ ((Finset.univ : Finset (Fin n)).erase v).card :=
      Finset.card_le_card hsub
    have h2 : ((Finset.univ : Finset (Fin n)).erase v).card = n - 1 := by simp
    omega
  have hpow : 2 ^ (wseg π 0 π.length).card ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by omega) hcard
  have : π.length ≤ 2 ^ (n - 1) := le_trans (by simpa using hseg) hpow
  omega

end M9Seg

end Strips11

#print axioms Strips11.M9Seg.mem_acts_of_valid
#print axioms Strips11.M9Seg.minLen_le_two_pow_pred

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Bounds

namespace M9Seg

/-- **A balanced cut halves the exponent.**  If a shortest plan has a cut at which each side
writes at most `c` distinct variables, then `minLen T <= 2 ^ (c+1)`.  With `c = n/2` this is a
factor `2^(n/2)` below the state-space bound `2^n`. -/
theorem minLen_le_two_pow_of_cut (T : Task (Fin n)) (h : T.Solvable) (c : ℕ)
    (π : List (Action (Fin n))) (hπ : T.Solves π) (hlen : π.length = minLen T)
    (k : ℕ) (hk : k ≤ π.length)
    (h1 : (wseg π 0 k).card ≤ c) (h2 : (wseg π k π.length).card ≤ c) :
    minLen T ≤ 2 ^ (c + 1) := by
  have hb1 := segment_bound T hπ hlen (k₁ := 0) (k₂ := k) (by omega) hk
  have hb2 := segment_bound T hπ hlen (k₁ := k) (k₂ := π.length) (by omega) (le_refl _)
  have e1 : 2 ^ (wseg π 0 k).card ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) h1
  have e2 : 2 ^ (wseg π k π.length).card ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) h2
  have hp : 2 ^ c + 2 ^ c = 2 ^ (c + 1) := by rw [Nat.pow_succ]; ring
  have : π.length ≤ 2 ^ c + 2 ^ c := by omega
  omega

end M9Seg

end Strips11

#print axioms Strips11.M9Seg.minLen_le_two_pow_of_cut
