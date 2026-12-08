/-
  **THE PARITY FLOOR ON A CLOSED TRACK** (swarm smw9eov01, member m3, direction d3).

  `Strips11.ChainProfile` reduces a whole-class polynomial bound for `M8Ring.ClosedTrack` to
  "some shortest plan writes some position at most twice".  This file proves the general
  counting fact that a counterexample has to defeat, and turns it into machine-checked bounds
  for the short regime:

      length_ge_four_n_sub :  a no-op-free plan writing EVERY position at least three times has
                              length at least `4n - displaced`,
                              `displaced` = the number of positions whose value changed,

      wcnt_two_of_shortest :  a shortest plan whose length is strictly below `4n - displaced`
                              writes some position at most twice -- for EVERY shortest plan,
                              i.e. the strong (`c2`) form, not only the existential one,

      minLen_le_sq_add_of_parity_gap :  every solvable closed track whose total goal `g` has
                              `minLen < 4n - #{v : init v != g v}` satisfies `minLen <= n(n+1)`,

      minLen_le_sq_add_of_short :  the same with `4n - #{..}` replaced by `3n`.

  The mathematical input is only `ParityWaste.run_parity`: in a shortest plan every step flips
  the variable it writes, so a position written an odd number of times is displaced and a
  position written an even number of times returns.  Hence "written at least three times" means
  at least `4` at the returning positions and at least `3` at the displaced ones.

  Reading for the swarm: a counterexample to `c2` (or to the existential `C2weak`) must have
  `minLen >= 4n - |delta| >= 3n`; every closed-track task with `minLen < 3n` is settled here.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainProfile
import Strips11.ParityWaste

set_option maxHeartbeats 1000000

namespace Strips11

namespace M3Floor

open M8Ring

variable {n : ℕ}

/-- `ChainProfile.wcnt` and `ParityWaste.wcv` are the same write counter. -/
theorem wcnt_eq_wcv (π : List (Action (Fin n))) (v : Fin n) :
    M7Profile.wcnt π v = ParityWaste.wcv v π := by
  rw [M7Profile.wcnt, ParityWaste.wcv_eq_filter, ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  refine List.countP_congr ?_
  intro a _
  rw [writesB_eq]
  simp

/-- The number of positions whose value is not the same after `π` as at `s`. -/
def displaced (s : State (Fin n)) (π : List (Action (Fin n))) : ℕ :=
  ∑ v : Fin n, (if s v = run s π v then 0 else 1)

theorem displaced_le (s : State (Fin n)) (π : List (Action (Fin n))) : displaced s π ≤ n := by
  rw [displaced]
  calc ∑ v : Fin n, (if s v = run s π v then 0 else 1) ≤ ∑ _v : Fin n, 1 := by
        refine Finset.sum_le_sum ?_
        intro v _
        by_cases h : s v = run s π v <;> simp [h]
    _ = n := by simp

/-- Returning positions and displaced positions add up to `n`. -/
theorem returned_add (s : State (Fin n)) (π : List (Action (Fin n))) :
    (∑ v : Fin n, (if s v = run s π v then (1:ℕ) else 0)) + displaced s π = n := by
  rw [displaced, ← Finset.sum_add_distrib]
  have hstep : ∀ v : Fin n, ((if s v = run s π v then (1:ℕ) else 0)
      + (if s v = run s π v then 0 else 1)) = 1 := by
    intro v
    by_cases h : s v = run s π v <;> simp [h]
  calc (∑ v : Fin n, ((if s v = run s π v then (1:ℕ) else 0)
        + (if s v = run s π v then 0 else 1)))
      = ∑ _v : Fin n, (1:ℕ) := Finset.sum_congr rfl (fun v _ => hstep v)
    _ = n := by simp

/-- `displaced` is the cardinality of the set of positions not returned to `g`. -/
theorem displaced_eq_card {s g : State (Fin n)} {π : List (Action (Fin n))}
    (hg : run s π = g) :
    displaced s π = (Finset.univ.filter (fun v : Fin n => s v ≠ g v)).card := by
  rw [displaced, hg, Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro v _
  by_cases h : s v = g v <;> simp [h]

/-- **The floor.**  A no-op-free plan that writes every position at least three times has
length at least `4n - #{v : the value of v changed}`. -/
theorem length_ge_four_n_sub {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) (h3 : ∀ v : Fin n, 3 ≤ M7Profile.wcnt π v) :
    4 * n - displaced s π ≤ π.length := by
  have hsum : π.length = ∑ v : Fin n, M7Profile.wcnt π v := by
    rw [← sum_countP_writesB π]
    exact Finset.sum_congr rfl (fun u _ => by rw [M7Profile.wcnt, List.countP_eq_length_filter])
  have hterm : ∀ v : Fin n, (if s v = run s π v then 4 else 3) ≤ M7Profile.wcnt π v := by
    intro v
    by_cases hv : s v = run s π v
    · rw [if_pos hv]
      have hpar : M7Profile.wcnt π v % 2 = 0 := by
        have h := (ParityWaste.run_parity hnoop v).mp hv.symm
        rw [wcnt_eq_wcv]
        exact h
      have h3v := h3 v
      omega
    · rw [if_neg hv]
      exact h3 v
  have hsplit : (∑ v : Fin n, (if s v = run s π v then 4 else 3))
      = 3 * n + ∑ v : Fin n, (if s v = run s π v then (1:ℕ) else 0) := by
    have hstep : ∀ v : Fin n, (if s v = run s π v then (4:ℕ) else 3)
        = 3 + (if s v = run s π v then (1:ℕ) else 0) := by
      intro v
      by_cases h : s v = run s π v <;> simp [h]
    calc (∑ v : Fin n, (if s v = run s π v then 4 else 3))
        = ∑ v : Fin n, (3 + (if s v = run s π v then (1:ℕ) else 0)) :=
          Finset.sum_congr rfl (fun v _ => hstep v)
      _ = 3 * n + ∑ v : Fin n, (if s v = run s π v then (1:ℕ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          ring
  rw [hsum]
  have hret := returned_add s π
  have hd := displaced_le s π
  calc 4 * n - displaced s π
      = 3 * n + ∑ v : Fin n, (if s v = run s π v then (1:ℕ) else 0) := by omega
    _ = ∑ v : Fin n, (if s v = run s π v then 4 else 3) := hsplit.symm
    _ ≤ ∑ v : Fin n, M7Profile.wcnt π v := Finset.sum_le_sum (fun v _ => hterm v)

/-- **`c2` below the floor, strong form.**  Every shortest plan whose length is strictly below
the parity floor writes some position at most twice. -/
theorem wcnt_two_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hgt : π.length < 4 * n - displaced T.init π) :
    ∃ v : Fin n, M7Profile.wcnt π v ≤ 2 := by
  by_contra hcon
  push_neg at hcon
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hπ hlen
  have h3 : ∀ v : Fin n, 3 ≤ M7Profile.wcnt π v := by
    intro v
    have := hcon v
    omega
  have hfloor := length_ge_four_n_sub hnoop h3
  omega

/-- **The parity-gap form of the class bound**: `minLen <= n(n+1)` whenever `minLen` is below
the exact parity floor `4n - #{v : init v != g v}`. -/
theorem minLen_le_sq_add_of_parity_gap {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) {g : State (Fin n)}
    (hgt : ∀ v : Fin n, (⟨v, g v⟩ : Lit (Fin n)) ∈ T.goal)
    (hgap : Witness.minLen T <
      4 * n - (Finset.univ.filter (fun v : Fin n => T.init v ≠ g v)).card) :
    Witness.minLen T ≤ n * (2 + (n - 1)) := by
  obtain ⟨π, hsolπ, hlen, hchain⟩ := M7Profile.exists_shortest_chain hn hT hsol
  have hg : run T.init π = g := by
    funext v
    exact hsolπ.2 ⟨v, g v⟩ (hgt v)
  have hdis := displaced_eq_card hg
  have hshort : π.length < 4 * n - displaced T.init π := by
    rw [hlen, hdis]
    exact hgap
  obtain ⟨u₀, hu₀⟩ := wcnt_two_of_shortest hsolπ hlen hshort
  calc Witness.minLen T = π.length := hlen.symm
    _ ≤ n * (2 + (n - 1)) := M7Profile.length_le_of_wcnt_le hn hchain 2 u₀ hu₀

/-- **A class bound in the short regime.**  Every solvable closed track with `minLen < 3n`
satisfies `minLen <= n(n+1)`: `#{displaced} <= n` puts `minLen` below the parity floor. -/
theorem minLen_le_sq_add_of_short {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) {g : State (Fin n)}
    (hgt : ∀ v : Fin n, (⟨v, g v⟩ : Lit (Fin n)) ∈ T.goal)
    (h3n : Witness.minLen T < 3 * n) :
    Witness.minLen T ≤ n * (2 + (n - 1)) := by
  have hcard : (Finset.univ.filter (fun v : Fin n => T.init v ≠ g v)).card ≤ n := by
    calc (Finset.univ.filter (fun v : Fin n => T.init v ≠ g v)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  exact minLen_le_sq_add_of_parity_gap hn hT hsol hgt (by omega)

end M3Floor

end Strips11

#print axioms Strips11.M3Floor.wcnt_eq_wcv
#print axioms Strips11.M3Floor.length_ge_four_n_sub
#print axioms Strips11.M3Floor.wcnt_two_of_shortest
#print axioms Strips11.M3Floor.minLen_le_sq_add_of_parity_gap
#print axioms Strips11.M3Floor.minLen_le_sq_add_of_short
