/-
  **THE "NO-FREE-LAP" INEQUALITY IS FALSE** (swarm smw53onkt, member m5; addendum 163).

      no_free_lap_inequality_false   :  exists a shortest plan with  pi.length - lev pi i < laps pi i
      two_mul_depth_inequality_false :  exists the same with  pi.length + n < 2 * depth pi

  Counterexample: `n = 2`, `(u=0)->v:=1`, `(v=1)->u:=1`, `(u=1)->v:=0`, `init = 0^2`,
  goal `{u=1, v=0}`; the shortest plan `[a1,a2,a3]` has `wvar = [v,u,v]`, `nxt = [2,3,3]`,
  `justR = [1,2,none]`, `lev = [3,2,1]`, `laps = [1,0,0]`.  So `laps <= L - lev` reads `1 <= 0`, and
  `2*depth = 6 > L + n = 5`.

  WHY THE PROPOSED PROOF FAILS, and this is the reusable part: the injection `lap |-> nxt(ch(k_r))` was
  claimed to land strictly between `ch(k_r)` and `ch(k_{r+1})`, hence off the chain.  But
  `nxt >= ch(k_r)` only up to `ch(k_{r+1})`, and it can land ON `ch(k_{r+1})` itself (here
  `nxt(ch(0)) = 2 = ch(2)`), which is a chain step.  So the map is not into the off-chain steps.

  CONSEQUENCE: `L >= 2*depth - n` is dead with it, and no bound of the form `depth <= (L+n)/2` holds.
  Measured survivors (searched, NOT proved): the repair `2*laps <= L - 1`; and `depth` can equal the
  whole plan length (n = 4 relay, `L = depth = 7 = 2n-1`).

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Justify
import Strips11.DetEffect
import Strips11.Bellman

namespace Strips11
namespace M5NoFreeLap

open Strips11.Witness
open Strips11.Justify

/-! ## The task, its actions and the shortest plan -/

/-- `(u = 0) -> v := 1`. -/
def a1 : Action (Fin 2) := ⟨⟨1, false⟩, ⟨0, true⟩⟩

/-- `(v = 1) -> u := 1`. -/
def a2 : Action (Fin 2) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- `(u = 1) -> v := 0`. -/
def a3 : Action (Fin 2) := ⟨⟨1, true⟩, ⟨0, false⟩⟩

/-- The two-variable task: `init = 0^2`, goal `v = 0` and `u = 1`. -/
def T2 : Task (Fin 2) where
  init := fun _ => false
  goal := {(⟨0, false⟩ : Lit (Fin 2)), ⟨1, true⟩}
  acts := {a1, a2, a3}

/-- The witness plan. -/
def pi2 : List (Action (Fin 2)) := [a1, a2, a3]

theorem pi2_len : pi2.length = 3 := rfl

/-- The three positions of the witness plan. -/
def i0 : Fin pi2.length := ⟨0, by decide⟩
def i1 : Fin pi2.length := ⟨1, by decide⟩
def i2 : Fin pi2.length := ⟨2, by decide⟩

theorem i0_val : (i0 : Fin pi2.length).1 = 0 := rfl
theorem i1_val : (i1 : Fin pi2.length).1 = 1 := rfl
theorem i2_val : (i2 : Fin pi2.length).1 = 2 := rfl

theorem valid2 : T2.Valid T2.init pi2 :=
  (Bellman.validB_iff T2 T2.init pi2).mp (by decide)

theorem goal2 : ∀ l ∈ T2.goal, (run T2.init pi2).Sat l := by
  intro l hl
  simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · decide
  · decide

theorem solves2 : T2.Solves pi2 := ⟨valid2, goal2⟩

/-! ## The plan is shortest: `minLen T2 = 3` -/

theorem bd_zero : Bellman.bd 0 T2 = false := by decide
theorem bd_one : Bellman.bd 1 T2 = false := by decide
theorem bd_two : Bellman.bd 2 T2 = false := by decide
theorem bd_three : Bellman.bd 3 T2 = true := by decide

theorem solvable2 : T2.Solvable := ⟨pi2, solves2⟩

/-- **The optimum is 3.**  (`bd` is the computable bounded search of `Bellman.lean`.) -/
theorem minLen2 : minLen T2 = 3 := by
  refine Bellman.minLen_eq_of_bd solvable2 bd_three ?_
  intro j hj
  interval_cases j
  · exact bd_zero
  · exact bd_one
  · exact bd_two

theorem len2 : pi2.length = minLen T2 := by rw [minLen2]; rfl

/-- The witness plan is a shortest plan, hence no-op-free. -/
theorem noop2 : NoOpFree T2.init pi2 := DetEffect.noOpFree_of_shortest solves2 len2

/-! ## `nxt`: the next write of the variable written by a step -/

theorem nxt2_zero : nxt pi2 i0 = 2 := by
  have hle : nxt pi2 i0 ≤ 2 := nxt_le_of pi2 i0 (by decide) (by decide)
  have hgt : 0 < nxt pi2 i0 := nxt_gt pi2 i0
  have hne : nxt pi2 i0 ≠ 1 := by
    intro h
    have hspec := nxt_spec pi2 i0 (by rw [h]; decide)
    rw [h] at hspec
    exact absurd hspec (by decide)
  omega

theorem nxt2_one : nxt pi2 i1 = 3 := by
  have hle : nxt pi2 i1 ≤ pi2.length := nxt_le pi2 i1
  have hge : ¬ nxt pi2 i1 < pi2.length := by
    intro hlt
    rw [nxt_lt_iff] at hlt
    obtain ⟨j, hj1, hj2⟩ := hlt
    have hjlen : j < pi2.length := lt_length_of_effAt hj2
    rw [pi2_len] at hjlen
    rw [i1_val] at hj1
    have hj : j = 2 := by omega
    rw [hj] at hj2
    exact absurd hj2 (by decide)
  have h : nxt pi2 i1 = pi2.length := by omega
  rw [h, pi2_len]

theorem nxt2_two : nxt pi2 i2 = 3 := by
  have hle : nxt pi2 i2 ≤ pi2.length := nxt_le pi2 i2
  have hge : ¬ nxt pi2 i2 < pi2.length := by
    intro hlt
    rw [nxt_lt_iff] at hlt
    obtain ⟨j, hj1, hj2⟩ := hlt
    have hjlen : j < pi2.length := lt_length_of_effAt hj2
    rw [pi2_len] at hjlen
    rw [i2_val] at hj1
    omega
  have h : nxt pi2 i2 = pi2.length := by omega
  rw [h, pi2_len]

/-! ## `justR`: the first reader of the written variable before the next write -/

/-- Usable form of the defining property of `justR`. -/
theorem justR_eq_some_of {m : ℕ} {π : List (Action (Fin m))} {i j : Fin π.length}
    (h1 : i.1 < j.1) (h2 : j.1 < nxt π i) (h3 : preAt π j.1 = some (wvar π i))
    (h4 : ∀ k, i.1 < k → k < j.1 → preAt π k ≠ some (wvar π i)) :
    justR π i = some j := by
  have hex : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) := ⟨j.1, h1, h2, h3⟩
  rw [justR, dif_pos hex]
  congr 1
  apply Fin.ext
  rw [Nat.find_eq_iff]
  exact ⟨⟨h1, h2, h3⟩, fun k hk hcon => h4 k hcon.1 hk hcon.2.2⟩

/-- `justR` is `none` when there is no reader. -/
theorem justR_eq_none_of {m : ℕ} {π : List (Action (Fin m))} {i : Fin π.length}
    (h : ¬ ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i)) :
    justR π i = none := by
  rw [justR, dif_neg h]

theorem justR2_zero : justR pi2 i0 = some i1 := by
  refine justR_eq_some_of (i := i0) (j := i1) (by decide) ?_ (by decide) ?_
  · rw [nxt2_zero]; decide
  · intro k hk1 hk2
    have hA : (i0 : Fin pi2.length).1 = 0 := rfl
    have hB : (i1 : Fin pi2.length).1 = 1 := rfl
    omega

theorem justR2_one_some : (justR pi2 i1).isSome := by
  refine justR_isSome ⟨2, by decide, ?_, by decide⟩
  rw [nxt2_one]; decide

theorem justR2_one_ne : justR pi2 i1 ≠ none := by
  have h := justR2_one_some
  rw [Option.isSome_iff_ne_none] at h
  exact h

/-! ## The level of the first step is at least 3, so `depth ≥ 3` -/

theorem rIter2_two : rIter pi2 2 i0 = justR pi2 i1 := by
  have h := rIter_succ pi2 1 i0
  rw [rIter_one, justR2_zero] at h
  simpa using h

theorem rIter2_two_ne : rIter pi2 2 i0 ≠ none := by
  rw [rIter2_two]
  exact justR2_one_ne

/-- **The first step of the witness plan has level at least 3.** -/
theorem lev2_zero_ge : 3 ≤ lev pi2 i0 := by
  rw [lev]
  have hspec := Nat.find_spec (exists_rIter_none pi2 i0)
  by_contra hcon
  have hlt : Nat.find (exists_rIter_none pi2 i0) < 3 := by omega
  have h0 : Nat.find (exists_rIter_none pi2 i0) ≠ 0 := by
    intro h
    rw [h, rIter_zero] at hspec
    exact absurd hspec (by simp)
  have h1 : Nat.find (exists_rIter_none pi2 i0) ≠ 1 := by
    intro h
    rw [h, rIter_one, justR2_zero] at hspec
    exact absurd hspec (by simp)
  have h2 : Nat.find (exists_rIter_none pi2 i0) ≠ 2 := by
    intro h
    rw [h] at hspec
    exact absurd hspec rIter2_two_ne
  omega

/-- **The depth of the witness plan is at least 3.** -/
theorem depth2_ge : 3 ≤ depth pi2 :=
  le_trans lev2_zero_ge (lev_le_depth pi2 i0)

/-- The third chain step is terminal: `v` is never written again. -/
theorem justR2_two : justR pi2 i2 = none := by
  refine justR_eq_none_of ?_
  rintro ⟨k, hk1, hk2, hk3⟩
  have hklen : k < pi2.length := lt_length_of_preAt hk3
  rw [nxt2_two] at hk2
  rw [i2_val] at hk1
  omega

/-- **Exact levels: `lev = [3, 2, 1]`.** -/
theorem lev2_one : lev pi2 i1 = 2 := by
  have hlow : 2 ≤ lev pi2 i1 := by
    rw [lev]
    by_contra hcon
    have hlt : Nat.find (exists_rIter_none pi2 i1) < 2 := by omega
    have hspec := Nat.find_spec (exists_rIter_none pi2 i1)
    have h0 : Nat.find (exists_rIter_none pi2 i1) ≠ 0 := by
      intro h
      rw [h, rIter_zero] at hspec
      exact absurd hspec (by simp)
    have h1 : Nat.find (exists_rIter_none pi2 i1) ≠ 1 := by
      intro h
      rw [h, rIter_one] at hspec
      exact absurd hspec justR2_one_ne
    omega
  have hup : lev pi2 i1 ≤ 2 := by
    have h := lev_le_length pi2 i1
    have hl := pi2_len
    have hv := i1_val
    omega
  omega

theorem lev2_two : lev pi2 i2 = 1 := by
  have hup : lev pi2 i2 ≤ 1 := by
    have h := lev_le_length pi2 i2
    have hl := pi2_len
    have hv := i2_val
    omega
  have := lev_pos pi2 i2
  omega

theorem lev2_zero : lev pi2 i0 = 3 := by
  have h := lev_succ (π := pi2) justR2_zero
  rw [lev2_one] at h
  omega

/-- **The depth of the witness plan is exactly 3.** -/
theorem depth2 : depth pi2 = 3 := by
  refine le_antisymm ?_ depth2_ge
  calc depth pi2 ≤ pi2.length := depth_le_length pi2
    _ = 3 := rfl

/-- The witness plan satisfies the hypothesis of the depth reduction. -/
theorem hjust2 : ∀ j : Fin pi2.length, nxt pi2 j < pi2.length → justR pi2 j ≠ none := by
  intro j hj
  have hcases : j = i0 ∨ j = i1 ∨ j = i2 := by
    rcases j with ⟨k, hk⟩
    have hk3 : k < 3 := hk
    interval_cases k
    · exact Or.inl (Fin.ext rfl)
    · exact Or.inr (Or.inl (Fin.ext rfl))
    · exact Or.inr (Or.inr (Fin.ext rfl))
  rcases hcases with rfl | rfl | rfl
  · rw [justR2_zero]; exact Option.some_ne_none _
  · exact justR2_one_ne
  · rw [nxt2_two, pi2_len] at hj
    exact absurd hj (by decide)

/-! ## The violations -/

/-- **The chain through step `0` has at least one lap.**

`laps = lev - #distinct`, a chain has at most `n` distinct variables
(`dedup_chainVars_le`), and its level is at least 3. -/
theorem laps2_zero_ge : 1 ≤ laps pi2 i0 := by
  have h1 := lev_eq_distinct_add_laps pi2 i0
  have h2 : (chainVars pi2 i0).dedup.length ≤ 2 := by
    simpa using dedup_chainVars_le (π := pi2) (i := i0)
  have h3 := lev2_zero_ge
  simp only [laps] at h1 ⊢
  omega

/-- **REFUTATION 1**: addendum 156's per-chain inequality `laps ≤ L - lev` is false.

There is a solvable 2-variable task with a shortest, no-op-free plan `π` in which every
write followed by another write of the same variable has a reader in between, and yet
some justification chain has more laps than the plan has steps off the chain. -/
theorem no_free_lap_inequality_false :
    ∃ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin π.length),
      T.Solves π ∧ π.length = minLen T ∧ NoOpFree T.init π ∧
      (∀ j : Fin π.length, nxt π j < π.length → justR π j ≠ none) ∧
      π.length - lev π i < laps π i :=
  ⟨2, T2, pi2, i0, solves2, len2, noop2, hjust2, by
    have h1 : pi2.length = 3 := rfl
    have h2 := lev2_zero_ge
    have h3 := laps2_zero_ge
    omega⟩

/-- **REFUTATION 2**: addendum 156's global inequality `2 * depth ≤ L + n` is false.

The same witness: `depth ≥ lev(0) ≥ 3` while `pi.length + n = 5`. -/
theorem two_mul_depth_inequality_false :
    ∃ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))),
      T.Solves π ∧ π.length = minLen T ∧ NoOpFree T.init π ∧
      (∀ j : Fin π.length, nxt π j < π.length → justR π j ≠ none) ∧
      π.length + n < 2 * depth π :=
  ⟨2, T2, pi2, solves2, len2, noop2, hjust2, by
    have h1 : pi2.length = 3 := rfl
    have h2 := depth2_ge
    omega⟩

/-! ## The audit -/

#print axioms minLen2
#print axioms noop2
#print axioms lev2_zero_ge
#print axioms laps2_zero_ge
#print axioms lev2_zero
#print axioms depth2
#print axioms no_free_lap_inequality_false
#print axioms two_mul_depth_inequality_false

end M5NoFreeLap
end Strips11
