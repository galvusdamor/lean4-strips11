/-
  M6 (swarm smwdk3nah, d8): THE GEODESY LEMMAS in their general (arbitrary-segment) form.

  The record states "a shortest plan is a GEODESIC: every contiguous subpath is itself a
  shortest path between its endpoints" in prose, and machine-checks only
  * the ONE-STEP version  (`HamCriterion.minLen_le_of_step_plan`: one action at position `i`
    plus a plan from its target to a goal bounds `minLen`), and
  * the SAME-STATE version (`Bounds.exists_shorter_of_run_eq`: a repeated prefix state from
    which the same suffix plan runs shortens the plan).
  Neither covers a REPLACEMENT of an arbitrary segment by a different valid sequence with the
  same endpoints, which is the move every shorten-by-replacement argument makes.  This file
  supplies it, plus the counting corollaries on a segment.

  MAIN RESULTS
    valid_drop              a suffix of a valid plan is valid from the state at that position
    run_take_drop           the state of a segment prefix is a prefix state of the whole plan
    minLen_le_of_segment    π solving, σ valid from `s i` to `s j`:
                              minLen T ≤ i + |σ| + (|π| - j)
    segment_length_le       π SHORTEST:  j - i ≤ |σ|  for every such σ   (geodesy)
    prefInj_segment         prefix injectivity transfers to any segment
    segment_two_mul_wcnt_le inside any segment of a shortest plan a fixed variable is written
                            at most (segment length + 1)/2 times

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.FlipProfile
import Strips11.Bounds

set_option maxHeartbeats 1000000

namespace Strips11
namespace M6Geo

open Strips11.Bounds
open Strips11.FlipProfile

variable {n : ℕ}

/-! ### §1  Suffixes and segment prefixes -/

/-- **A suffix of a valid plan is valid from the state at that position.** -/
theorem valid_drop {T : Task (Fin n)} {s : State (Fin n)} (π : List (Action (Fin n))) (j : ℕ)
    (h : T.Valid s π) : T.Valid (run s (π.take j)) (π.drop j) := by
  have h' : T.Valid s (π.take j ++ π.drop j) := by rw [List.take_append_drop]; exact h
  exact (valid_append T s (π.take j) (π.drop j)).1 h' |>.2

/-- **The state after a segment prefix is a prefix state of the whole plan.** -/
theorem run_take_drop (s : State (Fin n)) (π : List (Action (Fin n))) (i k : ℕ) :
    run (run s (π.take i)) ((π.drop i).take k) = run s (π.take (i + k)) := by
  rw [← run_append, ← List.take_add]

/-! ### §2  Segment splicing, and geodesy -/

/-- **SEGMENT SPLICING.**  If `σ` is a valid action sequence carrying the prefix state at `i` to
the prefix state at `j`, then `π.take i ++ σ ++ π.drop j` is a solving plan, so `minLen` is at most
its length.  `π` need only SOLVE the task, not be shortest. -/
theorem minLen_le_of_segment (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ π.length) {σ : List (Action (Fin n))}
    (hσ : T.Valid (run T.init (π.take i)) σ)
    (hend : run (run T.init (π.take i)) σ = run T.init (π.take j)) :
    Witness.minLen T ≤ i + σ.length + (π.length - j) := by
  have htake : T.Valid T.init (π.take i) := by
    have h' : T.Valid T.init (π.take i ++ π.drop i) := by
      rw [List.take_append_drop]; exact hπ.1
    exact (valid_append T T.init (π.take i) (π.drop i)).1 h' |>.1
  have hdrop : T.Valid (run T.init (π.take j)) (π.drop j) := valid_drop π j hπ.1
  have hval : T.Valid T.init (π.take i ++ σ ++ π.drop j) := by
    rw [List.append_assoc]
    refine (valid_append T T.init (π.take i) (σ ++ π.drop j)).2 ⟨htake, ?_⟩
    refine (valid_append T (run T.init (π.take i)) σ (π.drop j)).2 ⟨hσ, ?_⟩
    rw [hend]; exact hdrop
  have hrun : run T.init (π.take i ++ σ ++ π.drop j) = run T.init π := by
    rw [List.append_assoc, run_append, run_append, hend, ← run_append, List.take_append_drop]
  have hsol : T.Solves (π.take i ++ σ ++ π.drop j) := ⟨hval, by rw [hrun]; exact hπ.2⟩
  have h := Witness.minLen_le hsol
  have hlen : (π.take i ++ σ ++ π.drop j).length = i + σ.length + (π.length - j) := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  omega

/-- **THE GEODESIC PROPERTY, general form.**  In a shortest solving plan, for every pair of
positions `i ≤ j` no valid action sequence from the prefix state at `i` to the prefix state at `j`
is shorter than the segment between them.  Taking `σ` to be the segment itself makes the bound an
equality, so every contiguous subpath is a shortest path between its endpoints. -/
theorem segment_length_le (T : Task (Fin n)) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ π.length) {σ : List (Action (Fin n))}
    (hσ : T.Valid (run T.init (π.take i)) σ)
    (hend : run (run T.init (π.take i)) σ = run T.init (π.take j)) :
    j - i ≤ σ.length := by
  have h := minLen_le_of_segment T hsol hij hj hσ hend
  omega

/-! ### §3  Counting inside a segment -/

/-- **Prefix injectivity transfers to any segment** of a shortest plan. -/
theorem prefInj_segment {s : State (Fin n)} {π : List (Action (Fin n))} (h : PrefInj s π)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ π.length) :
    PrefInj (run s (π.take i)) ((π.drop i).take (j - i)) := by
  intro k₁ k₂ hk₁ hk₂ heq
  have hlenτ : ((π.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left]; omega
  rw [hlenτ] at hk₁ hk₂
  have h1 : i + k₁ ≤ π.length := by omega
  have h2 : i + k₂ ≤ π.length := by omega
  have e1 : run (run s (π.take i)) (((π.drop i).take (j - i)).take k₁) = run s (π.take (i + k₁)) := by
    rw [List.take_take, Nat.min_eq_left hk₁, run_take_drop]
  have e2 : run (run s (π.take i)) (((π.drop i).take (j - i)).take k₂) = run s (π.take (i + k₂)) := by
    rw [List.take_take, Nat.min_eq_left hk₂, run_take_drop]
  rw [e1, e2] at heq
  have := h (i + k₁) (i + k₂) h1 h2 heq
  omega

/-- **CONCENTRATION INSIDE A SEGMENT.**  Inside any contiguous segment of a shortest plan, a fixed
variable is written at most half the segment's length (rounded up) — the local form of
`FlipProfile.two_mul_wcnt_le`, which the record only had for the whole plan. -/
theorem segment_two_mul_wcnt_le (T : Task (Fin n)) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ π.length) (v : Fin n) :
    2 * M2Delta.wcnt ((π.drop i).take (j - i)) v ≤ (j - i) + 1 := by
  have hp := prefInj_segment (prefInj_of_shortest hsol hlen) (i := i) (j := j) hij hj
  have h := two_mul_wcnt_le (s := run T.init (π.take i)) v hp
  have hlenτ : ((π.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    omega
  rw [hlenτ] at h
  exact h

end M6Geo
end Strips11

#print axioms Strips11.M6Geo.valid_drop
#print axioms Strips11.M6Geo.run_take_drop
#print axioms Strips11.M6Geo.minLen_le_of_segment
#print axioms Strips11.M6Geo.segment_length_le
#print axioms Strips11.M6Geo.prefInj_segment
#print axioms Strips11.M6Geo.segment_two_mul_wcnt_le
