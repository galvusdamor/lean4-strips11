/-
  **TARGET (a) IS FALSE: THE LAP BOUND OF A SHORTEST PLAN IS LINEAR, NOT CONSTANT**
  (swarm smwdmdh36, member m14, direction "class-then-reduce".)

  The campaign's reduction `M7Chain.wcnt_le_mul_of_laps` turns a CONSTANT bound on
  `M7Chain.laps` (the number of repeated variables along a justification chain) into the profile
  bound `wcnt π v ≤ n (D+1)`.  The record asserted the engine's `4n - 13` is "exactly `D = 3` laps".
  This file machine-checks that the assertion is false, and that the quantity is in fact LINEAR:

      EngCert9.plan   (n = 9,  minLen = 65): chain level 23, writes only {1,2,4}, laps 20
      EngCert10.plan  (n = 10, minLen = 80): chain level 27, writes only {1,2,4}, laps 24
      EngCert11.plan  (n = 11, minLen = 96): chain level 31, writes only {1,2,4}, laps 28
      EngCert12.plan  (n = 12, minLen = 113): chain level 35, writes only {1,2,4}, laps 32

  i.e. `laps = lev - 3 = 4n - 16` on these four certified shortest plans (`+4` per `n`), while
  `laps = 3` is only the `n = 4` closed-track value (`ClosedChain.N4W.laps_i0`) — a small-`n`
  artefact, not a law.

  MECHANISM (machine-checked here).  The justification chain through step `0` alternates the hub
  cell `4` with the two gate cells `1`, `2` (the variable sequence is `4,1,4,2,4,1,...`), so every
  hub round adds two chain steps and one lap; the number of hub rounds grows linearly in `n`.
  `chainVars_sub` proves the chain never leaves `{1, 2, 4}`, so `lev = |{1,2,4}| + laps` and the
  whole chain length is laps.  Its length also equals `wcnt π 4` at these four sizes (`= 4n - 13`);
  note the chain carries only 12 of the 23 writes of variable `4` at `n = 9`, so the correct reading
  is "the profile of the extremal variable and the depth grow at the SAME rate", not "one chain
  carries the whole profile".

  The SUMMED lap count (the only other natural repair: `Σ_i laps π i ≤ c·n`) is not `O(n)` on the
  same family either — `.scratch/sumlaps.py` gives `232, 325, 438, 563` at `n = 9..12` (growing
  faster than linearly).  So no lap-currency statement survives on the extremal family; the profile
  bound has to be proved directly.

  CONSEQUENCES.

  * `LapBound D` (defined below, exactly target (a)) is FALSE for every `D ≤ 31`
    (`lapBound_false`, by the `n = 12` certificate; `lapBound_false_eleven` and
    `lapBound_false_nine` give `D ≤ 27` and `D ≤ 19` from the `n = 11` and `n = 9` ones).
  * The generic lemma `laps_ge_lev_sub_card` is the tool: a chain that never leaves a set `A`
    satisfies `lev ≤ |A| + laps`, so a long chain over few variables forces many laps.
  * `wcnt_le_mul_of_laps` remains SOUND: a constant lap bound would still give the profile bound.
    What is dead is its HYPOTHESIS.  Any route to `PolyPlans` must control the profile directly
    (or bound `laps` by something that is allowed to grow with `n`, which is the profile again).

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`;
  every `decide` below is over a concrete list of at most 113 actions.

  Built with `LEAN_PATH="lean:$LEAN_PATH" lean <this file>` from the repo root.
-/
import Strips11.M7Chain
import Strips11.ACSplit
import Strips11.ClosedChain
import Strips11.EngCert9
import Strips11.EngCert10
import Strips11.EngCert11
import Strips11.EngCert12

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

attribute [local instance] Fintype.decidableForallFintype

namespace Strips11
namespace M14Lap

open Strips11.Justify
open Strips11.Witness
open Strips11.M2Delta
open Strips11.ACSplit

variable {n : ℕ}

/-- Target (a), verbatim: a constant `D` bounding the laps of every justification chain of every
shortest plan of every `NoSelf` task. -/
def LapBound (D : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))),
    M2Delta.NoSelf T → T.Solves π → π.length = minLen T → ∀ i : Fin π.length, laps π i ≤ D

/-- **A chain that never leaves a set `A` pays a lap for every step beyond `|A|`.**  This is the
currency conversion used below: `lev ≤ |A| + laps`. -/
theorem laps_ge_lev_sub_card {π : List (Action (Fin n))} {i : Fin π.length}
    {A : Finset (Fin n)} (h : ∀ v ∈ chainVars π i, v ∈ A) :
    lev π i ≤ A.card + laps π i := by
  have h1 : lev π i = (chainVars π i).dedup.length + laps π i := lev_eq_distinct_add_laps π i
  have hnodup : (chainVars π i).dedup.Nodup := List.nodup_dedup _
  have hsub : (chainVars π i).dedup.toFinset ⊆ A := by
    intro v hv
    rw [List.mem_toFinset, List.mem_dedup] at hv
    exact h v hv
  have h2 : (chainVars π i).dedup.length ≤ A.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  omega

/-- **Some chain pays for the profile**: the largest lap count of a plan is at least
`wcnt π v / n - 1` for every variable `v`.  Contrapositive of `M7Chain.wcnt_le_terms_mul_succ_laps`
plus `#terminals <= n`: a *constant* lap bound therefore implies a *linear* profile, and a
superlinear profile would force unbounded laps.  In particular a constant lap bound is a STRICTLY
stronger statement than the profile conjecture, which is why the engine (profile `4n - 13`, laps
`4n - 16`) refutes it while remaining consistent with `PolyPlans`. -/
theorem exists_chain_laps_ge (π : List (Action (Fin n))) (hne : 0 < π.length)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) (v : Fin n) :
    ∃ i : Fin π.length, M2Delta.wcnt π v ≤ n * (laps π i + 1) := by
  classical
  set D : ℕ := Finset.univ.sup (fun i : Fin π.length => laps π i) with hD
  have hsup : ∀ i : Fin π.length, laps π i ≤ D := fun i => Finset.le_sup (Finset.mem_univ i)
  have h1 := M7Chain.wcnt_le_terms_mul_succ_laps π D hsup v
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    have hw := Justify.card_terms_le_written π hjust
    have hw2 := Justify.card_written_le π
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin π.length))
    ⟨⟨0, hne⟩, Finset.mem_univ _⟩ (fun i : Fin π.length => laps π i)
  refine ⟨i, ?_⟩
  have h3 : laps π i = D := by rw [hD]; exact hi.symm
  rw [h3]
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

/-! ### `EngCert9`: `n = 9`, `minLen = 65`. The justification chain through step `0` has
`23` steps and writes only the variables `{1, 2, 4}`; hence `laps = 23 - 3 = 20`.
Also `wcnt π 4 = 23`: the chain length equals the profile of the extremal variable. -/
namespace Eng9R

abbrev T : Task (Fin 9) := EngCert9.T
abbrev π : List (Action (Fin 9)) := EngCert9.plan

theorem noSelfT : NoSelf T := by unfold NoSelf; decide

theorem plan_solves : T.Solves π := EngCert9.plan_solves

theorem plan_shortest : π.length = minLen T := by
  rw [EngCert9.plan_len, EngCert9.T_minLen]

theorem wcnt_four : wcnt π 4 = 23 := by decide

/-- The positions of the chain through step `0`: each entry is the first read of the previous
entry's written variable before that variable's next write (mirror of `Justify.justR`). -/
def cp : List ℕ := [0, 1, 4, 6, 9, 11, 14, 17, 20, 22, 25, 29, 32, 34, 37, 42, 45, 47, 50, 56, 59, 61, 64]

theorem cp_lt : ∀ k : Fin 23, cp.get k < 65 := by intro k; fin_cases k <;> decide

def P (k : Fin 23) : Fin π.length := ⟨cp.get k, by
  have h := cp_lt k
  rw [show π.length = 65 from EngCert9.plan_len]
  exact h⟩

theorem mono : ∀ k : Fin 22, (P (Fin.castSucc k)).1 < (P (Fin.succ k)).1 := by
  intro k; fin_cases k <;> decide

theorem preAt_P : ∀ k : Fin 22, preAt π (P (Fin.succ k)).1 = some (wvar π (P (Fin.castSucc k))) := by
  intro k; fin_cases k <;> decide

theorem j0 : justR π (P ⟨0, by decide⟩) = some (P ⟨1, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨0, by decide⟩) (j := P ⟨1, by decide⟩)
    (mono ⟨0, by decide⟩) (preAt_P ⟨0, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 h2

theorem j1 : justR π (P ⟨1, by decide⟩) = some (P ⟨2, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨1, by decide⟩) (j := P ⟨2, by decide⟩)
    (mono ⟨1, by decide⟩) (preAt_P ⟨1, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 h2

theorem j2 : justR π (P ⟨2, by decide⟩) = some (P ⟨3, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨2, by decide⟩) (j := P ⟨3, by decide⟩)
    (mono ⟨2, by decide⟩) (preAt_P ⟨2, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 h2

theorem j3 : justR π (P ⟨3, by decide⟩) = some (P ⟨4, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨3, by decide⟩) (j := P ⟨4, by decide⟩)
    (mono ⟨3, by decide⟩) (preAt_P ⟨3, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 h2

theorem j4 : justR π (P ⟨4, by decide⟩) = some (P ⟨5, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨4, by decide⟩) (j := P ⟨5, by decide⟩)
    (mono ⟨4, by decide⟩) (preAt_P ⟨4, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 h2

theorem j5 : justR π (P ⟨5, by decide⟩) = some (P ⟨6, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨5, by decide⟩) (j := P ⟨6, by decide⟩)
    (mono ⟨5, by decide⟩) (preAt_P ⟨5, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 h2

theorem j6 : justR π (P ⟨6, by decide⟩) = some (P ⟨7, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨6, by decide⟩) (j := P ⟨7, by decide⟩)
    (mono ⟨6, by decide⟩) (preAt_P ⟨6, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 h2

theorem j7 : justR π (P ⟨7, by decide⟩) = some (P ⟨8, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨7, by decide⟩) (j := P ⟨8, by decide⟩)
    (mono ⟨7, by decide⟩) (preAt_P ⟨7, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 h2

theorem j8 : justR π (P ⟨8, by decide⟩) = some (P ⟨9, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨8, by decide⟩) (j := P ⟨9, by decide⟩)
    (mono ⟨8, by decide⟩) (preAt_P ⟨8, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 h2

theorem j9 : justR π (P ⟨9, by decide⟩) = some (P ⟨10, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨9, by decide⟩) (j := P ⟨10, by decide⟩)
    (mono ⟨9, by decide⟩) (preAt_P ⟨9, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 h2

theorem j10 : justR π (P ⟨10, by decide⟩) = some (P ⟨11, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨10, by decide⟩) (j := P ⟨11, by decide⟩)
    (mono ⟨10, by decide⟩) (preAt_P ⟨10, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 h2

theorem j11 : justR π (P ⟨11, by decide⟩) = some (P ⟨12, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨11, by decide⟩) (j := P ⟨12, by decide⟩)
    (mono ⟨11, by decide⟩) (preAt_P ⟨11, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 h2

theorem j12 : justR π (P ⟨12, by decide⟩) = some (P ⟨13, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨12, by decide⟩) (j := P ⟨13, by decide⟩)
    (mono ⟨12, by decide⟩) (preAt_P ⟨12, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 h2

theorem j13 : justR π (P ⟨13, by decide⟩) = some (P ⟨14, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨13, by decide⟩) (j := P ⟨14, by decide⟩)
    (mono ⟨13, by decide⟩) (preAt_P ⟨13, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 h2

theorem j14 : justR π (P ⟨14, by decide⟩) = some (P ⟨15, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨14, by decide⟩) (j := P ⟨15, by decide⟩)
    (mono ⟨14, by decide⟩) (preAt_P ⟨14, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 h2

theorem j15 : justR π (P ⟨15, by decide⟩) = some (P ⟨16, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨15, by decide⟩) (j := P ⟨16, by decide⟩)
    (mono ⟨15, by decide⟩) (preAt_P ⟨15, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 h2

theorem j16 : justR π (P ⟨16, by decide⟩) = some (P ⟨17, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨16, by decide⟩) (j := P ⟨17, by decide⟩)
    (mono ⟨16, by decide⟩) (preAt_P ⟨16, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 h2

theorem j17 : justR π (P ⟨17, by decide⟩) = some (P ⟨18, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨17, by decide⟩) (j := P ⟨18, by decide⟩)
    (mono ⟨17, by decide⟩) (preAt_P ⟨17, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 h2

theorem j18 : justR π (P ⟨18, by decide⟩) = some (P ⟨19, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨18, by decide⟩) (j := P ⟨19, by decide⟩)
    (mono ⟨18, by decide⟩) (preAt_P ⟨18, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 h2

theorem j19 : justR π (P ⟨19, by decide⟩) = some (P ⟨20, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨19, by decide⟩) (j := P ⟨20, by decide⟩)
    (mono ⟨19, by decide⟩) (preAt_P ⟨19, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 h2

theorem j20 : justR π (P ⟨20, by decide⟩) = some (P ⟨21, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨20, by decide⟩) (j := P ⟨21, by decide⟩)
    (mono ⟨20, by decide⟩) (preAt_P ⟨20, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 h2

theorem j21 : justR π (P ⟨21, by decide⟩) = some (P ⟨22, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨21, by decide⟩) (j := P ⟨22, by decide⟩)
    (mono ⟨21, by decide⟩) (preAt_P ⟨21, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 h2

theorem jstep : ∀ k : Fin 22, justR π (P (Fin.castSucc k)) = some (P (Fin.succ k)) := by
  intro k
  fin_cases k <;> first | exact j0 | exact j1 | exact j2 | exact j3 | exact j4 | exact j5 | exact j6 | exact j7 | exact j8 | exact j9 | exact j10 | exact j11 | exact j12 | exact j13 | exact j14 | exact j15 | exact j16 | exact j17 | exact j18 | exact j19 | exact j20 | exact j21

theorem jlast : justR π (P ⟨22, by decide⟩) = none := by
  by_contra hne
  cases hj : justR π (P ⟨22, by decide⟩) with
  | none => exact hne hj
  | some j =>
      obtain ⟨h1, h2, h3⟩ := justR_spec hj
      have hjlt := j.isLt
      have hplen : π.length = 65 := EngCert9.plan_len
      have hpos : (P ⟨22, by decide⟩).1 = 64 := rfl
      omega

theorem rIter_gen (k : ℕ) (hk : k ≤ 22) :
    rIter π k (P ⟨0, by decide⟩) = some (P ⟨k, by omega⟩) := by
  induction k with
  | zero => rw [rIter_zero]
  | succ k ih =>
      rw [rIter_succ, ih (by omega)]
      exact jstep ⟨k, by omega⟩

theorem rIt_none : rIter π 23 (P ⟨0, by decide⟩) = none := by
  show rIter π (22+1) (P ⟨0, by decide⟩) = none
  rw [rIter_succ, rIter_gen 22 (by omega)]
  exact jlast

/-- **The chain through step `0` has level `23`.** -/
theorem lev_P0 : lev π (P ⟨0, by decide⟩) = 23 := by
  refine le_antisymm (Nat.find_min' _ rIt_none) ?_
  by_contra hcon
  have hle : lev π (P ⟨0, by decide⟩) ≤ 22 := by omega
  have hspec := lev_spec π (P ⟨0, by decide⟩)
  rw [rIter_gen (lev π (P ⟨0, by decide⟩)) hle] at hspec
  exact absurd hspec (by simp)

theorem wvar_mem : ∀ j : Fin 23, wvar π (P j) ∈ ({1, 2, 4} : Finset (Fin 9)) := by
  intro j; fin_cases j <;> decide

/-- The chain entry at position `k < lev` writes the same variable as the chain position `P k`. -/
theorem chainAt_val (k : ℕ) (hk : k < 23) (hk' : k < lev π (P ⟨0, by decide⟩)) :
    wvar π (chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩) = wvar π (P ⟨k, hk⟩) := by
  have hlev := lev_P0
  have hr := rIter_gen k (by omega)
  have hca : chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩ = P ⟨k, by omega⟩ := by
    unfold ACSplit.chainAt
    exact M7Chain.Option.get_eq hr _
  rw [hca]

/-- **Every variable of the chain lies in `{1, 2, 4}`** — the chain never leaves its writer set. -/
theorem chainVars_sub : ∀ v ∈ chainVars π (P ⟨0, by decide⟩), v ∈ ({1, 2, 4} : Finset (Fin 9)) := by
  intro v hv
  rw [ACSplit.chainVars_eq, List.mem_ofFn] at hv
  obtain ⟨k, rfl⟩ := hv
  have hlev := lev_P0
  have h23 : (k : ℕ) < 23 := by have h := k.2; omega
  rw [chainAt_val k.1 h23 k.2]
  exact wvar_mem ⟨k.1, h23⟩

theorem mem_1 : (1 : Fin 9) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨1, by omega⟩, ?_⟩
  rw [chainAt_val 1 (by decide) (by omega)]
  decide

theorem mem_2 : (2 : Fin 9) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨3, by omega⟩, ?_⟩
  rw [chainAt_val 3 (by decide) (by omega)]
  decide

theorem mem_4 : (4 : Fin 9) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [chainAt_val 0 (by decide) (by omega)]
  decide

theorem dedup_ge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := by
  have hsub : ({1, 2, 4} : Finset (Fin 9)) ⊆ (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_dedup]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_1
    · exact mem_2
    · exact mem_4
  have h3 : ({1, 2, 4} : Finset (Fin 9)).card = 3 := by decide
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
  omega

/-- **`laps` at step `0` of the shortest plan is `20`.**  (For contrast the deleted
`D = 3` claim would need `laps ≤ 3`.) -/
theorem laps_P0 : laps π (P ⟨0, by decide⟩) = 20 := by
  have h1 : lev π (P ⟨0, by decide⟩) = (chainVars π (P ⟨0, by decide⟩)).dedup.length
      + laps π (P ⟨0, by decide⟩) := lev_eq_distinct_add_laps π _
  rw [lev_P0] at h1
  have hle : (chainVars π (P ⟨0, by decide⟩)).dedup.length ≤ 3 := by
    have hnodup : (chainVars π (P ⟨0, by decide⟩)).dedup.Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset ⊆ ({1, 2, 4} : Finset (Fin 9)) := by
      intro v hv
      rw [List.mem_toFinset, List.mem_dedup] at hv
      exact chainVars_sub v hv
    have h3 : ({1, 2, 4} : Finset (Fin 9)).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  have hge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := dedup_ge
  omega

/-- The laps of the chain are exactly the profile of the hub variable minus the `3` hub cells it
visits: the whole `wcnt π 4` rides on one chain. -/
theorem laps_eq_wcnt_sub : laps π (P ⟨0, by decide⟩) = wcnt π 4 - 3 := by
  rw [laps_P0, wcnt_four]

end Eng9R

/-! ### `EngCert10`: `n = 10`, `minLen = 80`. The justification chain through step `0` has
`27` steps and writes only the variables `{1, 2, 4}`; hence `laps = 27 - 3 = 24`.
Also `wcnt π 4 = 27`: the chain length equals the profile of the extremal variable. -/
namespace Eng10R

abbrev T : Task (Fin 10) := EngCert10.T
abbrev π : List (Action (Fin 10)) := EngCert10.plan

theorem noSelfT : NoSelf T := by unfold NoSelf; decide

theorem plan_solves : T.Solves π := EngCert10.plan_solves

theorem plan_shortest : π.length = minLen T := by
  rw [EngCert10.plan_len, EngCert10.T_minLen]

theorem wcnt_four : wcnt π 4 = 27 := by decide

/-- The positions of the chain through step `0`: each entry is the first read of the previous
entry's written variable before that variable's next write (mirror of `Justify.justR`). -/
def cp : List ℕ := [0, 1, 4, 6, 9, 11, 14, 17, 20, 22, 25, 29, 32, 34, 37, 42, 45, 47, 50, 56, 59, 61, 64, 71, 74, 76, 79]

theorem cp_lt : ∀ k : Fin 27, cp.get k < 80 := by intro k; fin_cases k <;> decide

def P (k : Fin 27) : Fin π.length := ⟨cp.get k, by
  have h := cp_lt k
  rw [show π.length = 80 from EngCert10.plan_len]
  exact h⟩

theorem mono : ∀ k : Fin 26, (P (Fin.castSucc k)).1 < (P (Fin.succ k)).1 := by
  intro k; fin_cases k <;> decide

theorem preAt_P : ∀ k : Fin 26, preAt π (P (Fin.succ k)).1 = some (wvar π (P (Fin.castSucc k))) := by
  intro k; fin_cases k <;> decide

theorem j0 : justR π (P ⟨0, by decide⟩) = some (P ⟨1, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨0, by decide⟩) (j := P ⟨1, by decide⟩)
    (mono ⟨0, by decide⟩) (preAt_P ⟨0, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 h2

theorem j1 : justR π (P ⟨1, by decide⟩) = some (P ⟨2, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨1, by decide⟩) (j := P ⟨2, by decide⟩)
    (mono ⟨1, by decide⟩) (preAt_P ⟨1, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 h2

theorem j2 : justR π (P ⟨2, by decide⟩) = some (P ⟨3, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨2, by decide⟩) (j := P ⟨3, by decide⟩)
    (mono ⟨2, by decide⟩) (preAt_P ⟨2, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 h2

theorem j3 : justR π (P ⟨3, by decide⟩) = some (P ⟨4, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨3, by decide⟩) (j := P ⟨4, by decide⟩)
    (mono ⟨3, by decide⟩) (preAt_P ⟨3, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 h2

theorem j4 : justR π (P ⟨4, by decide⟩) = some (P ⟨5, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨4, by decide⟩) (j := P ⟨5, by decide⟩)
    (mono ⟨4, by decide⟩) (preAt_P ⟨4, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 h2

theorem j5 : justR π (P ⟨5, by decide⟩) = some (P ⟨6, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨5, by decide⟩) (j := P ⟨6, by decide⟩)
    (mono ⟨5, by decide⟩) (preAt_P ⟨5, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 h2

theorem j6 : justR π (P ⟨6, by decide⟩) = some (P ⟨7, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨6, by decide⟩) (j := P ⟨7, by decide⟩)
    (mono ⟨6, by decide⟩) (preAt_P ⟨6, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 h2

theorem j7 : justR π (P ⟨7, by decide⟩) = some (P ⟨8, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨7, by decide⟩) (j := P ⟨8, by decide⟩)
    (mono ⟨7, by decide⟩) (preAt_P ⟨7, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 h2

theorem j8 : justR π (P ⟨8, by decide⟩) = some (P ⟨9, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨8, by decide⟩) (j := P ⟨9, by decide⟩)
    (mono ⟨8, by decide⟩) (preAt_P ⟨8, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 h2

theorem j9 : justR π (P ⟨9, by decide⟩) = some (P ⟨10, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨9, by decide⟩) (j := P ⟨10, by decide⟩)
    (mono ⟨9, by decide⟩) (preAt_P ⟨9, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 h2

theorem j10 : justR π (P ⟨10, by decide⟩) = some (P ⟨11, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨10, by decide⟩) (j := P ⟨11, by decide⟩)
    (mono ⟨10, by decide⟩) (preAt_P ⟨10, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 h2

theorem j11 : justR π (P ⟨11, by decide⟩) = some (P ⟨12, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨11, by decide⟩) (j := P ⟨12, by decide⟩)
    (mono ⟨11, by decide⟩) (preAt_P ⟨11, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 h2

theorem j12 : justR π (P ⟨12, by decide⟩) = some (P ⟨13, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨12, by decide⟩) (j := P ⟨13, by decide⟩)
    (mono ⟨12, by decide⟩) (preAt_P ⟨12, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 h2

theorem j13 : justR π (P ⟨13, by decide⟩) = some (P ⟨14, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨13, by decide⟩) (j := P ⟨14, by decide⟩)
    (mono ⟨13, by decide⟩) (preAt_P ⟨13, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 h2

theorem j14 : justR π (P ⟨14, by decide⟩) = some (P ⟨15, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨14, by decide⟩) (j := P ⟨15, by decide⟩)
    (mono ⟨14, by decide⟩) (preAt_P ⟨14, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 h2

theorem j15 : justR π (P ⟨15, by decide⟩) = some (P ⟨16, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨15, by decide⟩) (j := P ⟨16, by decide⟩)
    (mono ⟨15, by decide⟩) (preAt_P ⟨15, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 h2

theorem j16 : justR π (P ⟨16, by decide⟩) = some (P ⟨17, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨16, by decide⟩) (j := P ⟨17, by decide⟩)
    (mono ⟨16, by decide⟩) (preAt_P ⟨16, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 h2

theorem j17 : justR π (P ⟨17, by decide⟩) = some (P ⟨18, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨17, by decide⟩) (j := P ⟨18, by decide⟩)
    (mono ⟨17, by decide⟩) (preAt_P ⟨17, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 h2

theorem j18 : justR π (P ⟨18, by decide⟩) = some (P ⟨19, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨18, by decide⟩) (j := P ⟨19, by decide⟩)
    (mono ⟨18, by decide⟩) (preAt_P ⟨18, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 h2

theorem j19 : justR π (P ⟨19, by decide⟩) = some (P ⟨20, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨19, by decide⟩) (j := P ⟨20, by decide⟩)
    (mono ⟨19, by decide⟩) (preAt_P ⟨19, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 h2

theorem j20 : justR π (P ⟨20, by decide⟩) = some (P ⟨21, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨20, by decide⟩) (j := P ⟨21, by decide⟩)
    (mono ⟨20, by decide⟩) (preAt_P ⟨20, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 h2

theorem j21 : justR π (P ⟨21, by decide⟩) = some (P ⟨22, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨21, by decide⟩) (j := P ⟨22, by decide⟩)
    (mono ⟨21, by decide⟩) (preAt_P ⟨21, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 h2

theorem j22 : justR π (P ⟨22, by decide⟩) = some (P ⟨23, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨22, by decide⟩) (j := P ⟨23, by decide⟩)
    (mono ⟨22, by decide⟩) (preAt_P ⟨22, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨22, by decide⟩)
      (m := (P ⟨23, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨22, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨22, by decide⟩)
      (m := (P ⟨23, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨22, by decide⟩))) (by decide) m h1 h2

theorem j23 : justR π (P ⟨23, by decide⟩) = some (P ⟨24, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨23, by decide⟩) (j := P ⟨24, by decide⟩)
    (mono ⟨23, by decide⟩) (preAt_P ⟨23, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨23, by decide⟩)
      (m := (P ⟨24, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨23, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨23, by decide⟩)
      (m := (P ⟨24, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨23, by decide⟩))) (by decide) m h1 h2

theorem j24 : justR π (P ⟨24, by decide⟩) = some (P ⟨25, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨24, by decide⟩) (j := P ⟨25, by decide⟩)
    (mono ⟨24, by decide⟩) (preAt_P ⟨24, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨24, by decide⟩)
      (m := (P ⟨25, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨24, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨24, by decide⟩)
      (m := (P ⟨25, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨24, by decide⟩))) (by decide) m h1 h2

theorem j25 : justR π (P ⟨25, by decide⟩) = some (P ⟨26, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨25, by decide⟩) (j := P ⟨26, by decide⟩)
    (mono ⟨25, by decide⟩) (preAt_P ⟨25, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨25, by decide⟩)
      (m := (P ⟨26, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨25, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨25, by decide⟩)
      (m := (P ⟨26, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨25, by decide⟩))) (by decide) m h1 h2

theorem jstep : ∀ k : Fin 26, justR π (P (Fin.castSucc k)) = some (P (Fin.succ k)) := by
  intro k
  fin_cases k <;> first | exact j0 | exact j1 | exact j2 | exact j3 | exact j4 | exact j5 | exact j6 | exact j7 | exact j8 | exact j9 | exact j10 | exact j11 | exact j12 | exact j13 | exact j14 | exact j15 | exact j16 | exact j17 | exact j18 | exact j19 | exact j20 | exact j21 | exact j22 | exact j23 | exact j24 | exact j25

theorem jlast : justR π (P ⟨26, by decide⟩) = none := by
  by_contra hne
  cases hj : justR π (P ⟨26, by decide⟩) with
  | none => exact hne hj
  | some j =>
      obtain ⟨h1, h2, h3⟩ := justR_spec hj
      have hjlt := j.isLt
      have hplen : π.length = 80 := EngCert10.plan_len
      have hpos : (P ⟨26, by decide⟩).1 = 79 := rfl
      omega

theorem rIter_gen (k : ℕ) (hk : k ≤ 26) :
    rIter π k (P ⟨0, by decide⟩) = some (P ⟨k, by omega⟩) := by
  induction k with
  | zero => rw [rIter_zero]
  | succ k ih =>
      rw [rIter_succ, ih (by omega)]
      exact jstep ⟨k, by omega⟩

theorem rIt_none : rIter π 27 (P ⟨0, by decide⟩) = none := by
  show rIter π (26+1) (P ⟨0, by decide⟩) = none
  rw [rIter_succ, rIter_gen 26 (by omega)]
  exact jlast

/-- **The chain through step `0` has level `27`.** -/
theorem lev_P0 : lev π (P ⟨0, by decide⟩) = 27 := by
  refine le_antisymm (Nat.find_min' _ rIt_none) ?_
  by_contra hcon
  have hle : lev π (P ⟨0, by decide⟩) ≤ 26 := by omega
  have hspec := lev_spec π (P ⟨0, by decide⟩)
  rw [rIter_gen (lev π (P ⟨0, by decide⟩)) hle] at hspec
  exact absurd hspec (by simp)

theorem wvar_mem : ∀ j : Fin 27, wvar π (P j) ∈ ({1, 2, 4} : Finset (Fin 10)) := by
  intro j; fin_cases j <;> decide

/-- The chain entry at position `k < lev` writes the same variable as the chain position `P k`. -/
theorem chainAt_val (k : ℕ) (hk : k < 27) (hk' : k < lev π (P ⟨0, by decide⟩)) :
    wvar π (chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩) = wvar π (P ⟨k, hk⟩) := by
  have hlev := lev_P0
  have hr := rIter_gen k (by omega)
  have hca : chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩ = P ⟨k, by omega⟩ := by
    unfold ACSplit.chainAt
    exact M7Chain.Option.get_eq hr _
  rw [hca]

/-- **Every variable of the chain lies in `{1, 2, 4}`** — the chain never leaves its writer set. -/
theorem chainVars_sub : ∀ v ∈ chainVars π (P ⟨0, by decide⟩), v ∈ ({1, 2, 4} : Finset (Fin 10)) := by
  intro v hv
  rw [ACSplit.chainVars_eq, List.mem_ofFn] at hv
  obtain ⟨k, rfl⟩ := hv
  have hlev := lev_P0
  have h23 : (k : ℕ) < 27 := by have h := k.2; omega
  rw [chainAt_val k.1 h23 k.2]
  exact wvar_mem ⟨k.1, h23⟩

theorem mem_1 : (1 : Fin 10) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨1, by omega⟩, ?_⟩
  rw [chainAt_val 1 (by decide) (by omega)]
  decide

theorem mem_2 : (2 : Fin 10) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨3, by omega⟩, ?_⟩
  rw [chainAt_val 3 (by decide) (by omega)]
  decide

theorem mem_4 : (4 : Fin 10) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [chainAt_val 0 (by decide) (by omega)]
  decide

theorem dedup_ge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := by
  have hsub : ({1, 2, 4} : Finset (Fin 10)) ⊆ (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_dedup]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_1
    · exact mem_2
    · exact mem_4
  have h3 : ({1, 2, 4} : Finset (Fin 10)).card = 3 := by decide
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
  omega

/-- **`laps` at step `0` of the shortest plan is `24`.**  (For contrast the deleted
`D = 3` claim would need `laps ≤ 3`.) -/
theorem laps_P0 : laps π (P ⟨0, by decide⟩) = 24 := by
  have h1 : lev π (P ⟨0, by decide⟩) = (chainVars π (P ⟨0, by decide⟩)).dedup.length
      + laps π (P ⟨0, by decide⟩) := lev_eq_distinct_add_laps π _
  rw [lev_P0] at h1
  have hle : (chainVars π (P ⟨0, by decide⟩)).dedup.length ≤ 3 := by
    have hnodup : (chainVars π (P ⟨0, by decide⟩)).dedup.Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset ⊆ ({1, 2, 4} : Finset (Fin 10)) := by
      intro v hv
      rw [List.mem_toFinset, List.mem_dedup] at hv
      exact chainVars_sub v hv
    have h3 : ({1, 2, 4} : Finset (Fin 10)).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  have hge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := dedup_ge
  omega

/-- The laps of the chain are exactly the profile of the hub variable minus the `3` hub cells it
visits: the whole `wcnt π 4` rides on one chain. -/
theorem laps_eq_wcnt_sub : laps π (P ⟨0, by decide⟩) = wcnt π 4 - 3 := by
  rw [laps_P0, wcnt_four]

end Eng10R

/-! ### `EngCert11`: `n = 11`, `minLen = 96`. The justification chain through step `0` has
`31` steps and writes only the variables `{1, 2, 4}`; hence `laps = 31 - 3 = 28`.
Also `wcnt π 4 = 31`: the chain length equals the profile of the extremal variable. -/
namespace Eng11R

abbrev T : Task (Fin 11) := EngCert11.T
abbrev π : List (Action (Fin 11)) := EngCert11.plan

theorem noSelfT : NoSelf T := by unfold NoSelf; decide

theorem plan_solves : T.Solves π := EngCert11.plan_solves

theorem plan_shortest : π.length = minLen T := by
  rw [EngCert11.plan_len, EngCert11.T_minLen]

theorem wcnt_four : wcnt π 4 = 31 := by decide

/-- The positions of the chain through step `0`: each entry is the first read of the previous
entry's written variable before that variable's next write (mirror of `Justify.justR`). -/
def cp : List ℕ := [0, 1, 4, 6, 9, 11, 14, 17, 20, 22, 25, 29, 32, 34, 37, 42, 45, 47, 50, 56, 59, 61, 64, 71, 74, 76, 79, 87, 90, 92, 95]

theorem cp_lt : ∀ k : Fin 31, cp.get k < 96 := by intro k; fin_cases k <;> decide

def P (k : Fin 31) : Fin π.length := ⟨cp.get k, by
  have h := cp_lt k
  rw [show π.length = 96 from EngCert11.plan_len]
  exact h⟩

theorem mono : ∀ k : Fin 30, (P (Fin.castSucc k)).1 < (P (Fin.succ k)).1 := by
  intro k; fin_cases k <;> decide

theorem preAt_P : ∀ k : Fin 30, preAt π (P (Fin.succ k)).1 = some (wvar π (P (Fin.castSucc k))) := by
  intro k; fin_cases k <;> decide

theorem j0 : justR π (P ⟨0, by decide⟩) = some (P ⟨1, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨0, by decide⟩) (j := P ⟨1, by decide⟩)
    (mono ⟨0, by decide⟩) (preAt_P ⟨0, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 h2

theorem j1 : justR π (P ⟨1, by decide⟩) = some (P ⟨2, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨1, by decide⟩) (j := P ⟨2, by decide⟩)
    (mono ⟨1, by decide⟩) (preAt_P ⟨1, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 h2

theorem j2 : justR π (P ⟨2, by decide⟩) = some (P ⟨3, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨2, by decide⟩) (j := P ⟨3, by decide⟩)
    (mono ⟨2, by decide⟩) (preAt_P ⟨2, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 h2

theorem j3 : justR π (P ⟨3, by decide⟩) = some (P ⟨4, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨3, by decide⟩) (j := P ⟨4, by decide⟩)
    (mono ⟨3, by decide⟩) (preAt_P ⟨3, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 h2

theorem j4 : justR π (P ⟨4, by decide⟩) = some (P ⟨5, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨4, by decide⟩) (j := P ⟨5, by decide⟩)
    (mono ⟨4, by decide⟩) (preAt_P ⟨4, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 h2

theorem j5 : justR π (P ⟨5, by decide⟩) = some (P ⟨6, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨5, by decide⟩) (j := P ⟨6, by decide⟩)
    (mono ⟨5, by decide⟩) (preAt_P ⟨5, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 h2

theorem j6 : justR π (P ⟨6, by decide⟩) = some (P ⟨7, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨6, by decide⟩) (j := P ⟨7, by decide⟩)
    (mono ⟨6, by decide⟩) (preAt_P ⟨6, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 h2

theorem j7 : justR π (P ⟨7, by decide⟩) = some (P ⟨8, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨7, by decide⟩) (j := P ⟨8, by decide⟩)
    (mono ⟨7, by decide⟩) (preAt_P ⟨7, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 h2

theorem j8 : justR π (P ⟨8, by decide⟩) = some (P ⟨9, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨8, by decide⟩) (j := P ⟨9, by decide⟩)
    (mono ⟨8, by decide⟩) (preAt_P ⟨8, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 h2

theorem j9 : justR π (P ⟨9, by decide⟩) = some (P ⟨10, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨9, by decide⟩) (j := P ⟨10, by decide⟩)
    (mono ⟨9, by decide⟩) (preAt_P ⟨9, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 h2

theorem j10 : justR π (P ⟨10, by decide⟩) = some (P ⟨11, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨10, by decide⟩) (j := P ⟨11, by decide⟩)
    (mono ⟨10, by decide⟩) (preAt_P ⟨10, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 h2

theorem j11 : justR π (P ⟨11, by decide⟩) = some (P ⟨12, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨11, by decide⟩) (j := P ⟨12, by decide⟩)
    (mono ⟨11, by decide⟩) (preAt_P ⟨11, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 h2

theorem j12 : justR π (P ⟨12, by decide⟩) = some (P ⟨13, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨12, by decide⟩) (j := P ⟨13, by decide⟩)
    (mono ⟨12, by decide⟩) (preAt_P ⟨12, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 h2

theorem j13 : justR π (P ⟨13, by decide⟩) = some (P ⟨14, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨13, by decide⟩) (j := P ⟨14, by decide⟩)
    (mono ⟨13, by decide⟩) (preAt_P ⟨13, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 h2

theorem j14 : justR π (P ⟨14, by decide⟩) = some (P ⟨15, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨14, by decide⟩) (j := P ⟨15, by decide⟩)
    (mono ⟨14, by decide⟩) (preAt_P ⟨14, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 h2

theorem j15 : justR π (P ⟨15, by decide⟩) = some (P ⟨16, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨15, by decide⟩) (j := P ⟨16, by decide⟩)
    (mono ⟨15, by decide⟩) (preAt_P ⟨15, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 h2

theorem j16 : justR π (P ⟨16, by decide⟩) = some (P ⟨17, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨16, by decide⟩) (j := P ⟨17, by decide⟩)
    (mono ⟨16, by decide⟩) (preAt_P ⟨16, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 h2

theorem j17 : justR π (P ⟨17, by decide⟩) = some (P ⟨18, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨17, by decide⟩) (j := P ⟨18, by decide⟩)
    (mono ⟨17, by decide⟩) (preAt_P ⟨17, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 h2

theorem j18 : justR π (P ⟨18, by decide⟩) = some (P ⟨19, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨18, by decide⟩) (j := P ⟨19, by decide⟩)
    (mono ⟨18, by decide⟩) (preAt_P ⟨18, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 h2

theorem j19 : justR π (P ⟨19, by decide⟩) = some (P ⟨20, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨19, by decide⟩) (j := P ⟨20, by decide⟩)
    (mono ⟨19, by decide⟩) (preAt_P ⟨19, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 h2

theorem j20 : justR π (P ⟨20, by decide⟩) = some (P ⟨21, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨20, by decide⟩) (j := P ⟨21, by decide⟩)
    (mono ⟨20, by decide⟩) (preAt_P ⟨20, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 h2

theorem j21 : justR π (P ⟨21, by decide⟩) = some (P ⟨22, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨21, by decide⟩) (j := P ⟨22, by decide⟩)
    (mono ⟨21, by decide⟩) (preAt_P ⟨21, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 h2

theorem j22 : justR π (P ⟨22, by decide⟩) = some (P ⟨23, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨22, by decide⟩) (j := P ⟨23, by decide⟩)
    (mono ⟨22, by decide⟩) (preAt_P ⟨22, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨22, by decide⟩)
      (m := (P ⟨23, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨22, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨22, by decide⟩)
      (m := (P ⟨23, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨22, by decide⟩))) (by decide) m h1 h2

theorem j23 : justR π (P ⟨23, by decide⟩) = some (P ⟨24, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨23, by decide⟩) (j := P ⟨24, by decide⟩)
    (mono ⟨23, by decide⟩) (preAt_P ⟨23, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨23, by decide⟩)
      (m := (P ⟨24, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨23, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨23, by decide⟩)
      (m := (P ⟨24, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨23, by decide⟩))) (by decide) m h1 h2

theorem j24 : justR π (P ⟨24, by decide⟩) = some (P ⟨25, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨24, by decide⟩) (j := P ⟨25, by decide⟩)
    (mono ⟨24, by decide⟩) (preAt_P ⟨24, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨24, by decide⟩)
      (m := (P ⟨25, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨24, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨24, by decide⟩)
      (m := (P ⟨25, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨24, by decide⟩))) (by decide) m h1 h2

theorem j25 : justR π (P ⟨25, by decide⟩) = some (P ⟨26, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨25, by decide⟩) (j := P ⟨26, by decide⟩)
    (mono ⟨25, by decide⟩) (preAt_P ⟨25, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨25, by decide⟩)
      (m := (P ⟨26, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨25, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨25, by decide⟩)
      (m := (P ⟨26, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨25, by decide⟩))) (by decide) m h1 h2

theorem j26 : justR π (P ⟨26, by decide⟩) = some (P ⟨27, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨26, by decide⟩) (j := P ⟨27, by decide⟩)
    (mono ⟨26, by decide⟩) (preAt_P ⟨26, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨26, by decide⟩)
      (m := (P ⟨27, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨26, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨26, by decide⟩)
      (m := (P ⟨27, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨26, by decide⟩))) (by decide) m h1 h2

theorem j27 : justR π (P ⟨27, by decide⟩) = some (P ⟨28, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨27, by decide⟩) (j := P ⟨28, by decide⟩)
    (mono ⟨27, by decide⟩) (preAt_P ⟨27, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨27, by decide⟩)
      (m := (P ⟨28, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨27, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨27, by decide⟩)
      (m := (P ⟨28, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨27, by decide⟩))) (by decide) m h1 h2

theorem j28 : justR π (P ⟨28, by decide⟩) = some (P ⟨29, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨28, by decide⟩) (j := P ⟨29, by decide⟩)
    (mono ⟨28, by decide⟩) (preAt_P ⟨28, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨28, by decide⟩)
      (m := (P ⟨29, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨28, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨28, by decide⟩)
      (m := (P ⟨29, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨28, by decide⟩))) (by decide) m h1 h2

theorem j29 : justR π (P ⟨29, by decide⟩) = some (P ⟨30, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨29, by decide⟩) (j := P ⟨30, by decide⟩)
    (mono ⟨29, by decide⟩) (preAt_P ⟨29, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨29, by decide⟩)
      (m := (P ⟨30, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨29, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨29, by decide⟩)
      (m := (P ⟨30, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨29, by decide⟩))) (by decide) m h1 h2

theorem jstep : ∀ k : Fin 30, justR π (P (Fin.castSucc k)) = some (P (Fin.succ k)) := by
  intro k
  fin_cases k <;> first | exact j0 | exact j1 | exact j2 | exact j3 | exact j4 | exact j5 | exact j6 | exact j7 | exact j8 | exact j9 | exact j10 | exact j11 | exact j12 | exact j13 | exact j14 | exact j15 | exact j16 | exact j17 | exact j18 | exact j19 | exact j20 | exact j21 | exact j22 | exact j23 | exact j24 | exact j25 | exact j26 | exact j27 | exact j28 | exact j29

theorem jlast : justR π (P ⟨30, by decide⟩) = none := by
  by_contra hne
  cases hj : justR π (P ⟨30, by decide⟩) with
  | none => exact hne hj
  | some j =>
      obtain ⟨h1, h2, h3⟩ := justR_spec hj
      have hjlt := j.isLt
      have hplen : π.length = 96 := EngCert11.plan_len
      have hpos : (P ⟨30, by decide⟩).1 = 95 := rfl
      omega

theorem rIter_gen (k : ℕ) (hk : k ≤ 30) :
    rIter π k (P ⟨0, by decide⟩) = some (P ⟨k, by omega⟩) := by
  induction k with
  | zero => rw [rIter_zero]
  | succ k ih =>
      rw [rIter_succ, ih (by omega)]
      exact jstep ⟨k, by omega⟩

theorem rIt_none : rIter π 31 (P ⟨0, by decide⟩) = none := by
  show rIter π (30+1) (P ⟨0, by decide⟩) = none
  rw [rIter_succ, rIter_gen 30 (by omega)]
  exact jlast

/-- **The chain through step `0` has level `31`.** -/
theorem lev_P0 : lev π (P ⟨0, by decide⟩) = 31 := by
  refine le_antisymm (Nat.find_min' _ rIt_none) ?_
  by_contra hcon
  have hle : lev π (P ⟨0, by decide⟩) ≤ 30 := by omega
  have hspec := lev_spec π (P ⟨0, by decide⟩)
  rw [rIter_gen (lev π (P ⟨0, by decide⟩)) hle] at hspec
  exact absurd hspec (by simp)

theorem wvar_mem : ∀ j : Fin 31, wvar π (P j) ∈ ({1, 2, 4} : Finset (Fin 11)) := by
  intro j; fin_cases j <;> decide

/-- The chain entry at position `k < lev` writes the same variable as the chain position `P k`. -/
theorem chainAt_val (k : ℕ) (hk : k < 31) (hk' : k < lev π (P ⟨0, by decide⟩)) :
    wvar π (chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩) = wvar π (P ⟨k, hk⟩) := by
  have hlev := lev_P0
  have hr := rIter_gen k (by omega)
  have hca : chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩ = P ⟨k, by omega⟩ := by
    unfold ACSplit.chainAt
    exact M7Chain.Option.get_eq hr _
  rw [hca]

/-- **Every variable of the chain lies in `{1, 2, 4}`** — the chain never leaves its writer set. -/
theorem chainVars_sub : ∀ v ∈ chainVars π (P ⟨0, by decide⟩), v ∈ ({1, 2, 4} : Finset (Fin 11)) := by
  intro v hv
  rw [ACSplit.chainVars_eq, List.mem_ofFn] at hv
  obtain ⟨k, rfl⟩ := hv
  have hlev := lev_P0
  have h23 : (k : ℕ) < 31 := by have h := k.2; omega
  rw [chainAt_val k.1 h23 k.2]
  exact wvar_mem ⟨k.1, h23⟩

theorem mem_1 : (1 : Fin 11) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨1, by omega⟩, ?_⟩
  rw [chainAt_val 1 (by decide) (by omega)]
  decide

theorem mem_2 : (2 : Fin 11) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨3, by omega⟩, ?_⟩
  rw [chainAt_val 3 (by decide) (by omega)]
  decide

theorem mem_4 : (4 : Fin 11) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [chainAt_val 0 (by decide) (by omega)]
  decide

theorem dedup_ge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := by
  have hsub : ({1, 2, 4} : Finset (Fin 11)) ⊆ (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_dedup]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_1
    · exact mem_2
    · exact mem_4
  have h3 : ({1, 2, 4} : Finset (Fin 11)).card = 3 := by decide
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
  omega

/-- **`laps` at step `0` of the shortest plan is `28`.**  (For contrast the deleted
`D = 3` claim would need `laps ≤ 3`.) -/
theorem laps_P0 : laps π (P ⟨0, by decide⟩) = 28 := by
  have h1 : lev π (P ⟨0, by decide⟩) = (chainVars π (P ⟨0, by decide⟩)).dedup.length
      + laps π (P ⟨0, by decide⟩) := lev_eq_distinct_add_laps π _
  rw [lev_P0] at h1
  have hle : (chainVars π (P ⟨0, by decide⟩)).dedup.length ≤ 3 := by
    have hnodup : (chainVars π (P ⟨0, by decide⟩)).dedup.Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset ⊆ ({1, 2, 4} : Finset (Fin 11)) := by
      intro v hv
      rw [List.mem_toFinset, List.mem_dedup] at hv
      exact chainVars_sub v hv
    have h3 : ({1, 2, 4} : Finset (Fin 11)).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  have hge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := dedup_ge
  omega

/-- The laps of the chain are exactly the profile of the hub variable minus the `3` hub cells it
visits: the whole `wcnt π 4` rides on one chain. -/
theorem laps_eq_wcnt_sub : laps π (P ⟨0, by decide⟩) = wcnt π 4 - 3 := by
  rw [laps_P0, wcnt_four]

end Eng11R

/-! ### `EngCert12`: `n = 12`, `minLen = 113`. The justification chain through step `0` has
`35` steps and writes only the variables `{1, 2, 4}`; hence `laps = 35 - 3 = 32`.
Also `wcnt π 4 = 35`: the chain length equals the profile of the extremal variable. -/
namespace Eng12R

abbrev T : Task (Fin 12) := EngCert12.T
abbrev π : List (Action (Fin 12)) := EngCert12.plan

theorem noSelfT : NoSelf T := by unfold NoSelf; decide

theorem plan_solves : T.Solves π := EngCert12.plan_solves

theorem plan_shortest : π.length = minLen T := by
  rw [EngCert12.plan_len, EngCert12.T_minLen]

theorem wcnt_four : wcnt π 4 = 35 := by decide

/-- The positions of the chain through step `0`: each entry is the first read of the previous
entry's written variable before that variable's next write (mirror of `Justify.justR`). -/
def cp : List ℕ := [0, 1, 4, 6, 9, 11, 14, 17, 20, 22, 25, 29, 32, 34, 37, 42, 45, 47, 50, 56, 59, 61, 64, 71, 74, 76, 79, 87, 90, 92, 95, 104, 107, 109, 112]

theorem cp_lt : ∀ k : Fin 35, cp.get k < 113 := by intro k; fin_cases k <;> decide

def P (k : Fin 35) : Fin π.length := ⟨cp.get k, by
  have h := cp_lt k
  rw [show π.length = 113 from EngCert12.plan_len]
  exact h⟩

theorem mono : ∀ k : Fin 34, (P (Fin.castSucc k)).1 < (P (Fin.succ k)).1 := by
  intro k; fin_cases k <;> decide

theorem preAt_P : ∀ k : Fin 34, preAt π (P (Fin.succ k)).1 = some (wvar π (P (Fin.castSucc k))) := by
  intro k; fin_cases k <;> decide

theorem j0 : justR π (P ⟨0, by decide⟩) = some (P ⟨1, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨0, by decide⟩) (j := P ⟨1, by decide⟩)
    (mono ⟨0, by decide⟩) (preAt_P ⟨0, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨0, by decide⟩)
      (m := (P ⟨1, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨0, by decide⟩))) (by decide) m h1 h2

theorem j1 : justR π (P ⟨1, by decide⟩) = some (P ⟨2, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨1, by decide⟩) (j := P ⟨2, by decide⟩)
    (mono ⟨1, by decide⟩) (preAt_P ⟨1, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨1, by decide⟩)
      (m := (P ⟨2, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨1, by decide⟩))) (by decide) m h1 h2

theorem j2 : justR π (P ⟨2, by decide⟩) = some (P ⟨3, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨2, by decide⟩) (j := P ⟨3, by decide⟩)
    (mono ⟨2, by decide⟩) (preAt_P ⟨2, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨2, by decide⟩)
      (m := (P ⟨3, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨2, by decide⟩))) (by decide) m h1 h2

theorem j3 : justR π (P ⟨3, by decide⟩) = some (P ⟨4, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨3, by decide⟩) (j := P ⟨4, by decide⟩)
    (mono ⟨3, by decide⟩) (preAt_P ⟨3, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨3, by decide⟩)
      (m := (P ⟨4, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨3, by decide⟩))) (by decide) m h1 h2

theorem j4 : justR π (P ⟨4, by decide⟩) = some (P ⟨5, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨4, by decide⟩) (j := P ⟨5, by decide⟩)
    (mono ⟨4, by decide⟩) (preAt_P ⟨4, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨4, by decide⟩)
      (m := (P ⟨5, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨4, by decide⟩))) (by decide) m h1 h2

theorem j5 : justR π (P ⟨5, by decide⟩) = some (P ⟨6, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨5, by decide⟩) (j := P ⟨6, by decide⟩)
    (mono ⟨5, by decide⟩) (preAt_P ⟨5, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨5, by decide⟩)
      (m := (P ⟨6, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨5, by decide⟩))) (by decide) m h1 h2

theorem j6 : justR π (P ⟨6, by decide⟩) = some (P ⟨7, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨6, by decide⟩) (j := P ⟨7, by decide⟩)
    (mono ⟨6, by decide⟩) (preAt_P ⟨6, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨6, by decide⟩)
      (m := (P ⟨7, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨6, by decide⟩))) (by decide) m h1 h2

theorem j7 : justR π (P ⟨7, by decide⟩) = some (P ⟨8, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨7, by decide⟩) (j := P ⟨8, by decide⟩)
    (mono ⟨7, by decide⟩) (preAt_P ⟨7, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨7, by decide⟩)
      (m := (P ⟨8, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨7, by decide⟩))) (by decide) m h1 h2

theorem j8 : justR π (P ⟨8, by decide⟩) = some (P ⟨9, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨8, by decide⟩) (j := P ⟨9, by decide⟩)
    (mono ⟨8, by decide⟩) (preAt_P ⟨8, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨8, by decide⟩)
      (m := (P ⟨9, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨8, by decide⟩))) (by decide) m h1 h2

theorem j9 : justR π (P ⟨9, by decide⟩) = some (P ⟨10, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨9, by decide⟩) (j := P ⟨10, by decide⟩)
    (mono ⟨9, by decide⟩) (preAt_P ⟨9, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨9, by decide⟩)
      (m := (P ⟨10, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨9, by decide⟩))) (by decide) m h1 h2

theorem j10 : justR π (P ⟨10, by decide⟩) = some (P ⟨11, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨10, by decide⟩) (j := P ⟨11, by decide⟩)
    (mono ⟨10, by decide⟩) (preAt_P ⟨10, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨10, by decide⟩)
      (m := (P ⟨11, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨10, by decide⟩))) (by decide) m h1 h2

theorem j11 : justR π (P ⟨11, by decide⟩) = some (P ⟨12, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨11, by decide⟩) (j := P ⟨12, by decide⟩)
    (mono ⟨11, by decide⟩) (preAt_P ⟨11, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨11, by decide⟩)
      (m := (P ⟨12, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨11, by decide⟩))) (by decide) m h1 h2

theorem j12 : justR π (P ⟨12, by decide⟩) = some (P ⟨13, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨12, by decide⟩) (j := P ⟨13, by decide⟩)
    (mono ⟨12, by decide⟩) (preAt_P ⟨12, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨12, by decide⟩)
      (m := (P ⟨13, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨12, by decide⟩))) (by decide) m h1 h2

theorem j13 : justR π (P ⟨13, by decide⟩) = some (P ⟨14, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨13, by decide⟩) (j := P ⟨14, by decide⟩)
    (mono ⟨13, by decide⟩) (preAt_P ⟨13, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨13, by decide⟩)
      (m := (P ⟨14, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨13, by decide⟩))) (by decide) m h1 h2

theorem j14 : justR π (P ⟨14, by decide⟩) = some (P ⟨15, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨14, by decide⟩) (j := P ⟨15, by decide⟩)
    (mono ⟨14, by decide⟩) (preAt_P ⟨14, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨14, by decide⟩)
      (m := (P ⟨15, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨14, by decide⟩))) (by decide) m h1 h2

theorem j15 : justR π (P ⟨15, by decide⟩) = some (P ⟨16, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨15, by decide⟩) (j := P ⟨16, by decide⟩)
    (mono ⟨15, by decide⟩) (preAt_P ⟨15, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨15, by decide⟩)
      (m := (P ⟨16, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨15, by decide⟩))) (by decide) m h1 h2

theorem j16 : justR π (P ⟨16, by decide⟩) = some (P ⟨17, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨16, by decide⟩) (j := P ⟨17, by decide⟩)
    (mono ⟨16, by decide⟩) (preAt_P ⟨16, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨16, by decide⟩)
      (m := (P ⟨17, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨16, by decide⟩))) (by decide) m h1 h2

theorem j17 : justR π (P ⟨17, by decide⟩) = some (P ⟨18, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨17, by decide⟩) (j := P ⟨18, by decide⟩)
    (mono ⟨17, by decide⟩) (preAt_P ⟨17, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨17, by decide⟩)
      (m := (P ⟨18, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨17, by decide⟩))) (by decide) m h1 h2

theorem j18 : justR π (P ⟨18, by decide⟩) = some (P ⟨19, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨18, by decide⟩) (j := P ⟨19, by decide⟩)
    (mono ⟨18, by decide⟩) (preAt_P ⟨18, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨18, by decide⟩)
      (m := (P ⟨19, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨18, by decide⟩))) (by decide) m h1 h2

theorem j19 : justR π (P ⟨19, by decide⟩) = some (P ⟨20, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨19, by decide⟩) (j := P ⟨20, by decide⟩)
    (mono ⟨19, by decide⟩) (preAt_P ⟨19, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨19, by decide⟩)
      (m := (P ⟨20, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨19, by decide⟩))) (by decide) m h1 h2

theorem j20 : justR π (P ⟨20, by decide⟩) = some (P ⟨21, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨20, by decide⟩) (j := P ⟨21, by decide⟩)
    (mono ⟨20, by decide⟩) (preAt_P ⟨20, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨20, by decide⟩)
      (m := (P ⟨21, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨20, by decide⟩))) (by decide) m h1 h2

theorem j21 : justR π (P ⟨21, by decide⟩) = some (P ⟨22, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨21, by decide⟩) (j := P ⟨22, by decide⟩)
    (mono ⟨21, by decide⟩) (preAt_P ⟨21, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨21, by decide⟩)
      (m := (P ⟨22, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨21, by decide⟩))) (by decide) m h1 h2

theorem j22 : justR π (P ⟨22, by decide⟩) = some (P ⟨23, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨22, by decide⟩) (j := P ⟨23, by decide⟩)
    (mono ⟨22, by decide⟩) (preAt_P ⟨22, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨22, by decide⟩)
      (m := (P ⟨23, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨22, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨22, by decide⟩)
      (m := (P ⟨23, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨22, by decide⟩))) (by decide) m h1 h2

theorem j23 : justR π (P ⟨23, by decide⟩) = some (P ⟨24, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨23, by decide⟩) (j := P ⟨24, by decide⟩)
    (mono ⟨23, by decide⟩) (preAt_P ⟨23, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨23, by decide⟩)
      (m := (P ⟨24, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨23, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨23, by decide⟩)
      (m := (P ⟨24, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨23, by decide⟩))) (by decide) m h1 h2

theorem j24 : justR π (P ⟨24, by decide⟩) = some (P ⟨25, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨24, by decide⟩) (j := P ⟨25, by decide⟩)
    (mono ⟨24, by decide⟩) (preAt_P ⟨24, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨24, by decide⟩)
      (m := (P ⟨25, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨24, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨24, by decide⟩)
      (m := (P ⟨25, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨24, by decide⟩))) (by decide) m h1 h2

theorem j25 : justR π (P ⟨25, by decide⟩) = some (P ⟨26, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨25, by decide⟩) (j := P ⟨26, by decide⟩)
    (mono ⟨25, by decide⟩) (preAt_P ⟨25, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨25, by decide⟩)
      (m := (P ⟨26, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨25, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨25, by decide⟩)
      (m := (P ⟨26, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨25, by decide⟩))) (by decide) m h1 h2

theorem j26 : justR π (P ⟨26, by decide⟩) = some (P ⟨27, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨26, by decide⟩) (j := P ⟨27, by decide⟩)
    (mono ⟨26, by decide⟩) (preAt_P ⟨26, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨26, by decide⟩)
      (m := (P ⟨27, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨26, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨26, by decide⟩)
      (m := (P ⟨27, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨26, by decide⟩))) (by decide) m h1 h2

theorem j27 : justR π (P ⟨27, by decide⟩) = some (P ⟨28, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨27, by decide⟩) (j := P ⟨28, by decide⟩)
    (mono ⟨27, by decide⟩) (preAt_P ⟨27, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨27, by decide⟩)
      (m := (P ⟨28, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨27, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨27, by decide⟩)
      (m := (P ⟨28, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨27, by decide⟩))) (by decide) m h1 h2

theorem j28 : justR π (P ⟨28, by decide⟩) = some (P ⟨29, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨28, by decide⟩) (j := P ⟨29, by decide⟩)
    (mono ⟨28, by decide⟩) (preAt_P ⟨28, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨28, by decide⟩)
      (m := (P ⟨29, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨28, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨28, by decide⟩)
      (m := (P ⟨29, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨28, by decide⟩))) (by decide) m h1 h2

theorem j29 : justR π (P ⟨29, by decide⟩) = some (P ⟨30, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨29, by decide⟩) (j := P ⟨30, by decide⟩)
    (mono ⟨29, by decide⟩) (preAt_P ⟨29, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨29, by decide⟩)
      (m := (P ⟨30, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨29, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨29, by decide⟩)
      (m := (P ⟨30, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨29, by decide⟩))) (by decide) m h1 h2

theorem j30 : justR π (P ⟨30, by decide⟩) = some (P ⟨31, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨30, by decide⟩) (j := P ⟨31, by decide⟩)
    (mono ⟨30, by decide⟩) (preAt_P ⟨30, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨30, by decide⟩)
      (m := (P ⟨31, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨30, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨30, by decide⟩)
      (m := (P ⟨31, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨30, by decide⟩))) (by decide) m h1 h2

theorem j31 : justR π (P ⟨31, by decide⟩) = some (P ⟨32, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨31, by decide⟩) (j := P ⟨32, by decide⟩)
    (mono ⟨31, by decide⟩) (preAt_P ⟨31, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨31, by decide⟩)
      (m := (P ⟨32, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨31, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨31, by decide⟩)
      (m := (P ⟨32, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨31, by decide⟩))) (by decide) m h1 h2

theorem j32 : justR π (P ⟨32, by decide⟩) = some (P ⟨33, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨32, by decide⟩) (j := P ⟨33, by decide⟩)
    (mono ⟨32, by decide⟩) (preAt_P ⟨32, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨32, by decide⟩)
      (m := (P ⟨33, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨32, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨32, by decide⟩)
      (m := (P ⟨33, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨32, by decide⟩))) (by decide) m h1 h2

theorem j33 : justR π (P ⟨33, by decide⟩) = some (P ⟨34, by decide⟩) := by
  refine ClosedChain.justR_eq_some_of_first (i := P ⟨33, by decide⟩) (j := P ⟨34, by decide⟩)
    (mono ⟨33, by decide⟩) (preAt_P ⟨33, by decide⟩) ?_ ?_
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨33, by decide⟩)
      (m := (P ⟨34, by decide⟩).1 + 1)
      (P := fun m => effAt π m ≠ some (wvar π (P ⟨33, by decide⟩))) (by decide) m h1 (by omega)
  · intro m h1 h2
    exact ClosedChain.forall_of_range_imp_lt (π := π) (i := P ⟨33, by decide⟩)
      (m := (P ⟨34, by decide⟩).1)
      (P := fun m => preAt π m ≠ some (wvar π (P ⟨33, by decide⟩))) (by decide) m h1 h2

theorem jstep : ∀ k : Fin 34, justR π (P (Fin.castSucc k)) = some (P (Fin.succ k)) := by
  intro k
  fin_cases k <;> first | exact j0 | exact j1 | exact j2 | exact j3 | exact j4 | exact j5 | exact j6 | exact j7 | exact j8 | exact j9 | exact j10 | exact j11 | exact j12 | exact j13 | exact j14 | exact j15 | exact j16 | exact j17 | exact j18 | exact j19 | exact j20 | exact j21 | exact j22 | exact j23 | exact j24 | exact j25 | exact j26 | exact j27 | exact j28 | exact j29 | exact j30 | exact j31 | exact j32 | exact j33

theorem jlast : justR π (P ⟨34, by decide⟩) = none := by
  by_contra hne
  cases hj : justR π (P ⟨34, by decide⟩) with
  | none => exact hne hj
  | some j =>
      obtain ⟨h1, h2, h3⟩ := justR_spec hj
      have hjlt := j.isLt
      have hplen : π.length = 113 := EngCert12.plan_len
      have hpos : (P ⟨34, by decide⟩).1 = 112 := rfl
      omega

theorem rIter_gen (k : ℕ) (hk : k ≤ 34) :
    rIter π k (P ⟨0, by decide⟩) = some (P ⟨k, by omega⟩) := by
  induction k with
  | zero => rw [rIter_zero]
  | succ k ih =>
      rw [rIter_succ, ih (by omega)]
      exact jstep ⟨k, by omega⟩

theorem rIt_none : rIter π 35 (P ⟨0, by decide⟩) = none := by
  show rIter π (34+1) (P ⟨0, by decide⟩) = none
  rw [rIter_succ, rIter_gen 34 (by omega)]
  exact jlast

/-- **The chain through step `0` has level `35`.** -/
theorem lev_P0 : lev π (P ⟨0, by decide⟩) = 35 := by
  refine le_antisymm (Nat.find_min' _ rIt_none) ?_
  by_contra hcon
  have hle : lev π (P ⟨0, by decide⟩) ≤ 34 := by omega
  have hspec := lev_spec π (P ⟨0, by decide⟩)
  rw [rIter_gen (lev π (P ⟨0, by decide⟩)) hle] at hspec
  exact absurd hspec (by simp)

theorem wvar_mem : ∀ j : Fin 35, wvar π (P j) ∈ ({1, 2, 4} : Finset (Fin 12)) := by
  intro j; fin_cases j <;> decide

/-- The chain entry at position `k < lev` writes the same variable as the chain position `P k`. -/
theorem chainAt_val (k : ℕ) (hk : k < 35) (hk' : k < lev π (P ⟨0, by decide⟩)) :
    wvar π (chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩) = wvar π (P ⟨k, hk⟩) := by
  have hlev := lev_P0
  have hr := rIter_gen k (by omega)
  have hca : chainAt π (P ⟨0, by decide⟩) ⟨k, hk'⟩ = P ⟨k, by omega⟩ := by
    unfold ACSplit.chainAt
    exact M7Chain.Option.get_eq hr _
  rw [hca]

/-- **Every variable of the chain lies in `{1, 2, 4}`** — the chain never leaves its writer set. -/
theorem chainVars_sub : ∀ v ∈ chainVars π (P ⟨0, by decide⟩), v ∈ ({1, 2, 4} : Finset (Fin 12)) := by
  intro v hv
  rw [ACSplit.chainVars_eq, List.mem_ofFn] at hv
  obtain ⟨k, rfl⟩ := hv
  have hlev := lev_P0
  have h23 : (k : ℕ) < 35 := by have h := k.2; omega
  rw [chainAt_val k.1 h23 k.2]
  exact wvar_mem ⟨k.1, h23⟩

theorem mem_1 : (1 : Fin 12) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨1, by omega⟩, ?_⟩
  rw [chainAt_val 1 (by decide) (by omega)]
  decide

theorem mem_2 : (2 : Fin 12) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨3, by omega⟩, ?_⟩
  rw [chainAt_val 3 (by decide) (by omega)]
  decide

theorem mem_4 : (4 : Fin 12) ∈ chainVars π (P ⟨0, by decide⟩) := by
  have hlev := lev_P0
  rw [ACSplit.chainVars_eq, List.mem_ofFn]
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [chainAt_val 0 (by decide) (by omega)]
  decide

theorem dedup_ge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := by
  have hsub : ({1, 2, 4} : Finset (Fin 12)) ⊆ (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_dedup]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_1
    · exact mem_2
    · exact mem_4
  have h3 : ({1, 2, 4} : Finset (Fin 12)).card = 3 := by decide
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
  omega

/-- **`laps` at step `0` of the shortest plan is `32`.**  (For contrast the deleted
`D = 3` claim would need `laps ≤ 3`.) -/
theorem laps_P0 : laps π (P ⟨0, by decide⟩) = 32 := by
  have h1 : lev π (P ⟨0, by decide⟩) = (chainVars π (P ⟨0, by decide⟩)).dedup.length
      + laps π (P ⟨0, by decide⟩) := lev_eq_distinct_add_laps π _
  rw [lev_P0] at h1
  have hle : (chainVars π (P ⟨0, by decide⟩)).dedup.length ≤ 3 := by
    have hnodup : (chainVars π (P ⟨0, by decide⟩)).dedup.Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : (chainVars π (P ⟨0, by decide⟩)).dedup.toFinset ⊆ ({1, 2, 4} : Finset (Fin 12)) := by
      intro v hv
      rw [List.mem_toFinset, List.mem_dedup] at hv
      exact chainVars_sub v hv
    have h3 : ({1, 2, 4} : Finset (Fin 12)).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  have hge : 3 ≤ (chainVars π (P ⟨0, by decide⟩)).dedup.length := dedup_ge
  omega

/-- The laps of the chain are exactly the profile of the hub variable minus the `3` hub cells it
visits: the whole `wcnt π 4` rides on one chain. -/
theorem laps_eq_wcnt_sub : laps π (P ⟨0, by decide⟩) = wcnt π 4 - 3 := by
  rw [laps_P0, wcnt_four]

end Eng12R

/-! ### The packaged negative

`LapBound D` is target (a) verbatim.  The `n = 11` certificate refutes it for every `D ≤ 27`; the
three certificates together show the growth `20, 24, 28`, i.e. `4n - 16` on the engine family. -/

/-- **TARGET (a) IS FALSE FOR EVERY `D ≤ 31`.**  The certified engine at `n = 12` is a `NoSelf`
task whose shortest plan has a justification chain with `32` laps. -/
theorem lapBound_false {D : ℕ} (hD : D ≤ 31) : ¬ LapBound D := by
  intro h
  have hb := h 12 Eng12R.T Eng12R.π Eng12R.noSelfT Eng12R.plan_solves Eng12R.plan_shortest
    (Eng12R.P ⟨0, by decide⟩)
  have hl : laps Eng12R.π (Eng12R.P ⟨0, by decide⟩) = 32 := Eng12R.laps_P0
  rw [hl] at hb
  omega

/-- The same at `n = 11`: `28` laps (`4n - 16` at every `n = 9..12`). -/
theorem lapBound_false_eleven {D : ℕ} (hD : D ≤ 27) : ¬ LapBound D := by
  intro h
  have hb := h 11 Eng11R.T Eng11R.π Eng11R.noSelfT Eng11R.plan_solves Eng11R.plan_shortest
    (Eng11R.P ⟨0, by decide⟩)
  have hl : laps Eng11R.π (Eng11R.P ⟨0, by decide⟩) = 28 := Eng11R.laps_P0
  rw [hl] at hb
  omega

/-- The same statement at `n = 9` (`laps = 20`), and at `n = 10` (`laps = 24`): three consecutive
sizes of one family, differing by exactly `4` per added variable. -/
theorem lapBound_false_nine {D : ℕ} (hD : D ≤ 19) : ¬ LapBound D := by
  intro h
  have hb := h 9 Eng9R.T Eng9R.π Eng9R.noSelfT Eng9R.plan_solves Eng9R.plan_shortest
    (Eng9R.P ⟨0, by decide⟩)
  have hl : laps Eng9R.π (Eng9R.P ⟨0, by decide⟩) = 20 := Eng9R.laps_P0
  rw [hl] at hb
  omega

/-- **The shapes refuted, stated without quantifier over `n`**: a single `NoSelf` task with a
shortest plan of `28` laps.  (`LapBound D` for `D ≤ 27` is refuted by it.) -/
theorem exists_shortest_plan_with_28_laps :
    ∃ (T : Task (Fin 11)) (π : List (Action (Fin 11))) (i : Fin π.length),
      M2Delta.NoSelf T ∧ T.Solves π ∧ π.length = minLen T ∧ laps π i = 28 :=
  ⟨Eng11R.T, Eng11R.π, Eng11R.P ⟨0, by decide⟩, Eng11R.noSelfT, Eng11R.plan_solves,
    Eng11R.plan_shortest, Eng11R.laps_P0⟩

/-- And at `n = 12`: `32` laps. -/
theorem exists_shortest_plan_with_32_laps :
    ∃ (T : Task (Fin 12)) (π : List (Action (Fin 12))) (i : Fin π.length),
      M2Delta.NoSelf T ∧ T.Solves π ∧ π.length = minLen T ∧ laps π i = 32 :=
  ⟨Eng12R.T, Eng12R.π, Eng12R.P ⟨0, by decide⟩, Eng12R.noSelfT, Eng12R.plan_solves,
    Eng12R.plan_shortest, Eng12R.laps_P0⟩

/-- **MECHANISM, machine-checked at all four sizes.**  The chain through step `0` writes only the
three hub cells `{1, 2, 4}` and has exactly `wcnt π 4 = 4n - 13` steps: the depth and the profile of
the extremal variable grow at the same rate, so a long chain over three variables forces a lap per
extra step. -/
theorem chain_length_eq_profile :
    lev Eng9R.π (Eng9R.P ⟨0, by decide⟩) = wcnt Eng9R.π 4 ∧
    lev Eng10R.π (Eng10R.P ⟨0, by decide⟩) = wcnt Eng10R.π 4 ∧
    lev Eng11R.π (Eng11R.P ⟨0, by decide⟩) = wcnt Eng11R.π 4 ∧
    lev Eng12R.π (Eng12R.P ⟨0, by decide⟩) = wcnt Eng12R.π 4 :=
  ⟨Eng9R.lev_P0.trans Eng9R.wcnt_four.symm,
   Eng10R.lev_P0.trans Eng10R.wcnt_four.symm,
   Eng11R.lev_P0.trans Eng11R.wcnt_four.symm,
   Eng12R.lev_P0.trans Eng12R.wcnt_four.symm⟩

/-- Coda: the reduction the campaign wanted to feed is still sound (`M7Chain.wcnt_le_mul_of_laps`);
what fails is its hypothesis.  Stated as a `#check` citation, and the soundness restated here in
the exact form used: if every chain of a justified plan has `≤ D` laps then `wcnt ≤ n (D+1)`. -/
theorem reduction_is_sound_and_uninstantiable (D : ℕ) :
    LapBound D → ∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
      M2Delta.NoSelf T → T.Solves π → π.length = minLen T →
      (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) →
      M2Delta.wcnt π v ≤ n * (D + 1) := by
  intro h n T π v _ _ _ hjust
  exact M7Chain.wcnt_le_mul_of_laps π D (h n T π ‹_› ‹_› ‹_›) hjust v

end M14Lap

/-! ### Audit -/
#print axioms Strips11.M14Lap.laps_ge_lev_sub_card
#print axioms Strips11.M14Lap.exists_chain_laps_ge
#print axioms Strips11.M14Lap.Eng9R.laps_P0
#print axioms Strips11.M14Lap.Eng9R.lev_P0
#print axioms Strips11.M14Lap.Eng10R.laps_P0
#print axioms Strips11.M14Lap.Eng11R.laps_P0
#print axioms Strips11.M14Lap.Eng11R.lev_P0
#print axioms Strips11.M14Lap.lapBound_false
#print axioms Strips11.M14Lap.lapBound_false_eleven
#print axioms Strips11.M14Lap.exists_shortest_plan_with_32_laps
#print axioms Strips11.M14Lap.Eng12R.laps_P0
#print axioms Strips11.M14Lap.lapBound_false
#print axioms Strips11.M14Lap.lapBound_false_eleven
#print axioms Strips11.M14Lap.exists_shortest_plan_with_32_laps
#print axioms Strips11.M14Lap.exists_shortest_plan_with_28_laps
#print axioms Strips11.M14Lap.chain_length_eq_profile
#print axioms Strips11.M14Lap.reduction_is_sound_and_uninstantiable
#check @Strips11.M7Chain.wcnt_le_mul_of_laps
#check @Strips11.M7Chain.wcnt_le_terms_mul_succ_laps
#check @Strips11.ClosedChain.justR_eq_some_of_first
#check @Strips11.ClosedChain.N4W.laps_i0
#check @Strips11.ACSplit.chainVars_eq
#check @Strips11.Justify.lev_eq_distinct_add_laps
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const

end Strips11
