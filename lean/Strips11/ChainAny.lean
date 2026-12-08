/-
  **THE CHAIN INEQUALITY HOLDS FOR EVERY SHORTEST PLAN, SO THE HYPOTHESIS OF THE
  `ChainProfile` REDUCTION IS EXISTENTIAL, NOT UNIVERSAL.**

  `Strips11.ChainProfile.exists_shortest_chain` produces ONE shortest plan (minimal in the
  (length, relocations) order) satisfying

      wcnt π u ≤ wcnt π (succ u) + 1     for every position u,

  and then `length_le_of_wcnt_le` gives `π.length ≤ n(c + n - 1)` when some position is written
  at most `c` times in that plan.  Here the same argument is run for an ARBITRARY shortest plan:
  the only inputs are `Reloc.writes_le_reloc_read` (whose minimality hypothesis is discharged by
  shortestness alone) and `Bounds.shortest_plan_no_noop`.  Consequently

      (∃ a shortest plan π, ∃ a position written ≤ c times in π)  ⟹  minLen T ≤ n(c + n − 1),

  i.e. at `c = 2` the whole-class bound `minLen T ≤ n(n+1)` follows from the EXISTENTIAL form
  "some shortest plan writes some position at most twice", which is strictly weaker than c2
  ("every shortest plan does").  A proof of c2 may therefore pick the shortest plan it likes.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainProfile
import Strips11.DetEffect

set_option maxHeartbeats 1000000

namespace Strips11

namespace M6Any

open M8Ring

variable {n : ℕ}

/-- **The per-position chain for an arbitrary shortest plan of a closed track.** -/
theorem chain_of_shortest {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1 := by
  classical
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ relocCount π →
      π.length ≤ π'.length := by
    intro π' hsol' _
    rw [hlen]
    exact Witness.minLen_le hsol'
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  intro u
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => Elim.mem_acts_of_valid hsol.1 a ha
  have hbal := writes_le_reloc_read hsol (le_refl (relocCount π)) hmin hnoop u
  have hconv : (π.filter (relocReadB u)).length = M7Profile.wcnt π (M7Profile.succ u) := by
    unfold M7Profile.wcnt
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_congr ?_
    intro a ha
    have ha' := hmem a ha
    have hiff := M7Profile.pre_eq_iff_eff_eq_succ hT ha' (u := u)
    rw [relocReadB_eq, writesB_eq]
    constructor
    · rintro ⟨h1, -⟩
      exact hiff.mp h1
    · intro h
      exact ⟨hiff.mpr h, fun hh => M7Profile.succ_ne hn u (h.symm.trans hh)⟩
  rw [hconv] at hbal
  exact hbal

/-- **The reduction with an existential hypothesis.**  If ONE shortest plan has ONE position
written at most `c` times, then `minLen T ≤ n(c + n − 1)`. -/
theorem length_le_of_shortest_cheap {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (c : ℕ) (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * (c + (n - 1)) :=
  M7Profile.length_le_of_wcnt_le hn (chain_of_shortest hn hT hsol hlen) c u₀ hu₀

/-- **Whole-class bound from an existential cheap position.** -/
theorem minLen_le_of_exists_cheap {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T) (c : ℕ)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ c) :
    Witness.minLen T ≤ n * (c + (n - 1)) := by
  obtain ⟨π, hsol, hlen, u₀, hu₀⟩ := h
  rw [← hlen]
  exact length_le_of_shortest_cheap hn hT hsol hlen c u₀ hu₀

/-- **`c = 2`, existential form: `minLen T ≤ n(n+1)`.** -/
theorem minLen_le_n_mul_succ_of_exists_two {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 2) :
    Witness.minLen T ≤ n * (n + 1) := by
  have h1 := minLen_le_of_exists_cheap hn hT 2 h
  have h2 : n * (2 + (n - 1)) = n * (n + 1) := by
    congr 1
    omega
  omega

/-- **`c = 2`, universal form (`c2`), re-derived through the existential reduction.** -/
theorem minLen_le_n_mul_succ_of_all_two {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable)
    (h : ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 2) :
    Witness.minLen T ≤ n * (n + 1) := by
  obtain ⟨π, hsolπ, hlen⟩ := Witness.minLen_spec hsol
  exact minLen_le_n_mul_succ_of_exists_two hn hT ⟨π, hsolπ, hlen, h π hsolπ hlen⟩

end M6Any

end Strips11

#print axioms Strips11.M6Any.chain_of_shortest
#print axioms Strips11.M6Any.minLen_le_n_mul_succ_of_exists_two
#print axioms Strips11.M6Any.minLen_le_n_mul_succ_of_all_two
