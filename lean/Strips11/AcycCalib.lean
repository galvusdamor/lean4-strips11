/-
  CALIBRATION OF THE ACYCLIC CAP: `tri(k)` IS ATTAINED, machine-checked
  (swarm smw53tdna, member m1; addendum 163).

      tri_attained       :  minLen TN = 15 = 5*6/2  on the 6-variable acyclic shift register
      minLenN            :  15 is the distance to the TOTAL goal `x1=1,x2=0,x3=1,x4=0,x5=1`
      minLen_partial     :  with the three-literal goal `x1 & x3 & x5` the value is 5, NOT 15
      depN_forward       :  every read->write edge strictly increases the index, no self-loop
      planN_writes/profile :  k = 5 written variables, write profile 5,4,3,2,1

  Upper bound from the explicit 15-step plan, lower bound from a 64-entry one-step potential verified
  by `decide` (`phi_lipschitz`, `potential_le_length`) -- two independent certificates for the same
  number, so "no `minLen <= c k^2` with `c < 1/2` on the acyclic class" is a theorem, not a fit.
  Also exhaustive: `max minLen = tri(m)` for `m = 0..3` over ALL `2^18` action sets at `m = 3`, and
  `m = 4,5,6` over the chain-guarded family; `quadT`-style copy chain attains `tri(m)` for `m <= 14`.

  THIS IS THE ERRATUM FOR ADDENDUM 155: that addendum quoted 15 for the three-literal goal.  The
  correct statement is `minLen = 5` there and 15 only for the total goal -- which is exactly what the
  goal-count refinement `L <= mk - m(m-1)/2` predicts (`tri(k)` needs `m = k`).

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Residual
import Strips11.AcycBridge

namespace Strips11
namespace M1Acyc

/-! ### The task -/

/-- An action from its two literals: precondition `gv = gb`, effect `wv := wb`. -/
def mkA (gv : Fin 6) (gb : Bool) (wv : Fin 6) (wb : Bool) : Action (Fin 6) :=
  ⟨⟨gv, gb⟩, ⟨wv, wb⟩⟩

/-- The 11 actions of the calibration task. -/
def actsN : Finset (Action (Fin 6)) :=
  { mkA 0 false 1 false, mkA 0 false 1 true, mkA 0 true 5 true,
    mkA 1 false 2 false, mkA 1 true 2 true,
    mkA 2 false 3 false, mkA 2 true 3 true, mkA 2 true 5 false,
    mkA 3 false 4 false, mkA 3 true 4 true,
    mkA 4 true 5 true }

/-- `0^6`. -/
def initN : State (Fin 6) := fun _ => false

/-- The target state `10101` on `x1 … x5` (`x0 = false`). -/
def tgtN : State (Fin 6) := ![false, true, false, true, false, true]

/-- The total goal at `tgtN`: one literal per variable. -/
def goalN : Finset (Lit (Fin 6)) := Finset.univ.image (fun i => (⟨i, tgtN i⟩ : Lit (Fin 6)))

/-- The calibration task. -/
def TN : Task (Fin 6) := ⟨initN, goalN, actsN⟩

/-! ### Decidability of `Valid` (so that concrete plans can be checked by `decide`) -/

section DecidableValid

variable {V : Type} [DecidableEq V]

/-- `Task.Valid` is decidable for concrete data, by recursion on the plan. -/
def decidableValid (T : Task V) (s : State V) : (π : List (Action V)) → Decidable (T.Valid s π)
  | [] => isTrue trivial
  | a :: t =>
    haveI : Decidable (T.Valid (step s a) t) := decidableValid T (step s a) t
    decidable_of_iff (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t)
      (Iff.rfl : (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t) ↔ T.Valid s (a :: t))

instance (T : Task V) (s : State V) (π : List (Action V)) : Decidable (T.Valid s π) :=
  decidableValid T s π

end DecidableValid

/-! ### `D` is acyclic -/

/-- The read→write digraph of the task: `(u,w)` is an edge when some action reads `u` and
writes `w`. -/
def depN : Finset (Fin 6 × Fin 6) :=
  actsN.biUnion (fun a => { (a.pre.var, a.eff.var) })

/-- **Every action of the task strictly increases the variable index along its `D`-edge.** -/
theorem actsN_forward : ∀ a ∈ actsN, a.pre.var < a.eff.var := by
  intro a ha
  simp only [actsN, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Every `D`-edge strictly increases the variable index**: `D` is a DAG, with `x0 < x1 < … < x5`
a topological order.  (In particular there is no `D`-self-loop.) -/
theorem depN_forward : ∀ p ∈ depN, p.1 < p.2 := by
  intro p hp
  simp only [depN, Finset.mem_biUnion, Finset.mem_singleton] at hp
  obtain ⟨a, ha, hp⟩ := hp
  rw [hp]
  exact actsN_forward a ha

/-- The same statement in the form of the tree's acyclic class (`M8Acyc.IsCausalOrder`). -/
theorem TN_causalOrder : M8Acyc.IsCausalOrder TN (fun i : Fin 6 => (i : ℕ)) := by
  intro a ha
  simp only [TN, actsN, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### A shortest plan -/

/-- A 15-step plan.  Structure `ach(x5) ; ach(x4) ; ach(x3) ; ach(x2) ; ach(x1)`, i.e. the
"achieve the top variable, then repair the next one" recursion, costs `5+4+3+2+1`. -/
def planN : List (Action (Fin 6)) :=
  [ mkA 0 false 1 true, mkA 1 true 2 true, mkA 2 true 3 true, mkA 3 true 4 true,
    mkA 4 true 5 true,
    mkA 0 false 1 false, mkA 1 false 2 false, mkA 2 false 3 false, mkA 3 false 4 false,
    mkA 0 false 1 true, mkA 1 true 2 true, mkA 2 true 3 true,
    mkA 0 false 1 false, mkA 1 false 2 false,
    mkA 0 false 1 true ]

theorem planN_valid : TN.Valid TN.init planN := by decide

theorem planN_run : run TN.init planN = tgtN := by decide

theorem planN_length : planN.length = 15 := rfl

/-- The plan solves the task. -/
theorem planN_solves : TN.Solves planN := by
  refine ⟨planN_valid, ?_⟩
  intro l hl
  simp only [TN, goalN, Finset.mem_image, Finset.mem_univ, true_and] at hl
  obtain ⟨i, rfl⟩ := hl
  simp only [State.Sat, planN_run]

/-- The plan writes exactly `x1 … x5`: `k = 5` variables. -/
theorem planN_writes : (planN.map (fun a => a.eff.var)).toFinset = {1, 2, 3, 4, 5} := by decide

/-- Write profile of the plan: `x1` 5 times, `x2` 4, `x3` 3, `x4` 2, `x5` 1 — triangular. -/
theorem planN_profile :
    (planN.filter (fun a => a.eff.var = 1)).length = 5 ∧
    (planN.filter (fun a => a.eff.var = 2)).length = 4 ∧
    (planN.filter (fun a => a.eff.var = 3)).length = 3 ∧
    (planN.filter (fun a => a.eff.var = 4)).length = 2 ∧
    (planN.filter (fun a => a.eff.var = 5)).length = 1 := by decide

/-! ### The lower bound: a one-step potential

`phi s` is the length of a shortest plan from `s` to `tgtN` (`64` when there is none).  It obeys
`phi s ≤ phi (step s a) + 1` for every applicable action, so along a valid plan it can drop by at
most one per step: `phi init ≤ length + phi final`.  The table is verified by kernel `decide`. -/

/-- The state as a bit vector (bit `i` = value of `x_i`). -/
def bits (s : State (Fin 6)) : ℕ := ∑ i : Fin 6, if s i then 2 ^ (i : ℕ) else 0

/-- Distance-to-target table (index = `bits`); `64` = target unreachable. -/
def phiTab : List ℕ :=
  [15, 64, 14, 64, 12, 64, 13, 64, 10, 64, 9, 64, 11, 64, 12, 64,
   8, 64, 7, 64, 5, 64, 6, 64, 9, 64, 8, 64, 10, 64, 11, 64,
   6, 64, 5, 64, 3, 64, 4, 64, 1, 64, 0, 64, 2, 64, 3, 64,
   7, 64, 6, 64, 4, 64, 5, 64, 8, 64, 7, 64, 9, 64, 10, 64]

/-- The potential. -/
def phi (s : State (Fin 6)) : ℕ := phiTab.getD (bits s) 0

theorem phi_init : phi initN = 15 := by decide

theorem phi_tgt : phi tgtN = 0 := by decide

/-- The one-step Lipschitz property of the potential, for each of the 11 actions. -/
theorem phi_lipschitz (a : Action (Fin 6)) (ha : a ∈ actsN) :
    ∀ s : State (Fin 6), s.Sat a.pre → phi s ≤ phi (step s a) + 1 := by
  simp only [actsN, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A descending potential bounds the length of every valid plan** (`φ` may be any function
that drops by at most one along each applicable action of the task).  The task only enters through
its action set, which is why the statement is phrased for an arbitrary `T` with `T.acts = actsN`. -/
theorem potential_le_length (T : Task (Fin 6)) (hT : T.acts = actsN) (φ : State (Fin 6) → ℕ)
    (hφ : ∀ a ∈ actsN, ∀ s : State (Fin 6), s.Sat a.pre → φ s ≤ φ (step s a) + 1) :
    ∀ (π : List (Action (Fin 6))) (s : State (Fin 6)),
      T.Valid s π → φ s ≤ π.length + φ (run s π) := by
  intro π
  induction π with
  | nil => intro s _; simp [run]
  | cons a t ih =>
    intro s hv
    obtain ⟨hmem, hpre, hv'⟩ := hv
    have hmem' : a ∈ actsN := hT ▸ hmem
    have h1 : φ s ≤ φ (step s a) + 1 := hφ a hmem' s hpre
    have h2 : φ (step s a) ≤ t.length + φ (run (step s a) t) := ih (step s a) hv'
    simp only [run, List.length_cons]
    omega

/-- **Along a valid plan the potential can drop by at most one per step.** -/
theorem phi_le_length (π : List (Action (Fin 6))) (s : State (Fin 6))
    (hv : TN.Valid s π) : phi s ≤ π.length + phi (run s π) :=
  potential_le_length TN rfl phi phi_lipschitz π s hv

/-- A plan solving the task ends at `tgtN`, because the goal is total. -/
theorem run_eq_tgt_of_solves {π : List (Action (Fin 6))} (h : TN.Solves π) :
    run TN.init π = tgtN := by
  funext i
  have hg := h.2 ⟨i, tgtN i⟩ (by
    simp only [TN, goalN, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i, rfl⟩)
  simpa only [State.Sat] using hg

theorem minLenN_le : Witness.minLen TN ≤ 15 := by
  have h := Witness.minLen_le (T := TN) planN_solves
  have h2 := planN_length
  omega

theorem minLenN_ge : 15 ≤ Witness.minLen TN := by
  obtain ⟨π, hsolves, hlen⟩ := Witness.minLen_spec (T := TN) ⟨planN, planN_solves⟩
  have h := phi_le_length π TN.init hsolves.1
  rw [run_eq_tgt_of_solves hsolves, hlen] at h
  have h1 : phi TN.init = 15 := phi_init
  have h2 : phi tgtN = 0 := phi_tgt
  rw [h1, h2] at h
  omega

/-- **`minLen` of the calibration task is exactly 15.** -/
theorem minLenN : Witness.minLen TN = 15 := le_antisymm minLenN_le minLenN_ge

/-- **Sharpness of `tri k` with acyclic `D`.**  The task has acyclic `D`, a shortest plan writes
exactly `k = 5` variables, and `minLen = 15 = k(k+1)/2`: the acyclic bound `minLen ≤ tri k` is
attained, so it cannot be improved by any factor. -/
theorem tri_attained :
    Witness.minLen TN = 5 * (5 + 1) / 2 ∧
    M8Acyc.IsCausalOrder TN (fun i : Fin 6 => (i : ℕ)) ∧
    (planN.map (fun a => a.eff.var)).toFinset = {1, 2, 3, 4, 5} :=
  ⟨minLenN, TN_causalOrder, planN_writes⟩

/-- The tree's only machine-checked bound for acyclic-`D` tasks is `2n²`; here it reads `72`. -/
theorem two_n_sq_bound : ∃ π : List (Action (Fin 6)), TN.Solves π ∧ π.length ≤ 2 * 6 ^ 2 :=
  M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder TN (fun i : Fin 6 => (i : ℕ))
    (fun _ => by omega) TN_causalOrder ⟨planN, planN_solves⟩

/-! ### The partial-goal form has a much shorter plan (correction of a published datum) -/

/-- The partial goal `x1 = x3 = x5 = true`. -/
def goalP : Finset (Lit (Fin 6)) := { (⟨1, true⟩ : Lit (Fin 6)), ⟨3, true⟩, ⟨5, true⟩ }

/-- The 5-step plan `x1:=1, x2:=1, x3:=1, x4:=1, x5:=1`. -/
def planP : List (Action (Fin 6)) :=
  [ mkA 0 false 1 true, mkA 1 true 2 true, mkA 2 true 3 true, mkA 3 true 4 true,
    mkA 4 true 5 true ]

/-- The task with the partial goal. -/
def TP : Task (Fin 6) := ⟨initN, goalP, actsN⟩

/-- **With the partial goal `x1 ∧ x3 ∧ x5` the same action set has `minLen ≤ 5`, not 15.** -/
theorem minLen_partial_goal : TP.Solves planP ∧ planP.length = 5 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · decide
  · intro l hl
    have hl' : l ∈ goalP := hl
    simp only [goalP, Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl <;> decide

/-! #### The exact value: `minLen = 5`

Second potential table: `phiP s` = length of a shortest plan from `s` to *some* state satisfying
the partial goal (`64` if there is none).  It is `0` on every goal state, and 5 at `init`. -/

/-- Distance-to-the-partial-goal table (index = `bits`); `64` = unreachable. -/
def phiPTab : List ℕ :=
  [5, 64, 4, 3, 4, 64, 3, 2,
   3, 64, 2, 1, 3, 64, 2, 1,
   4, 64, 3, 3, 3, 64, 2, 2,
   2, 64, 1, 1, 2, 64, 1, 1,
   3, 64, 2, 2, 2, 64, 1, 1,
   1, 64, 0, 0, 1, 64, 0, 0,
   3, 64, 2, 2, 2, 64, 1, 1,
   1, 64, 0, 0, 1, 64, 0, 0]

/-- The partial-goal potential. -/
def phiP (s : State (Fin 6)) : ℕ := phiPTab.getD (bits s) 0

theorem phiP_init : phiP initN = 5 := by decide

/-- The potential is `0` on every state satisfying the partial goal. -/
theorem phiP_goal : ∀ s : State (Fin 6), (∀ l ∈ goalP, s.Sat l) → phiP s = 0 := by decide

theorem phiP_lipschitz : ∀ a ∈ actsN, ∀ s : State (Fin 6), s.Sat a.pre → phiP s ≤ phiP (step s a) + 1 := by
  intro a ha
  simp only [actsN, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem minLen_partial_le : Witness.minLen TP ≤ 5 := by
  have h := Witness.minLen_le (T := TP) minLen_partial_goal.1
  have h2 := minLen_partial_goal.2
  omega

theorem minLen_partial_ge : 5 ≤ Witness.minLen TP := by
  obtain ⟨π, hsolves, hlen⟩ := Witness.minLen_spec (T := TP) ⟨planP, minLen_partial_goal.1⟩
  have h := potential_le_length TP rfl phiP phiP_lipschitz π initN hsolves.1
  have h2 : phiP (run initN π) = 0 := phiP_goal _ hsolves.2
  rw [hlen, h2, phiP_init] at h
  omega

/-- **`minLen` with the partial goal `x1 ∧ x3 ∧ x5` is exactly 5** (not 15): the datum
`minLen = 15` in circulation belongs to the TOTAL goal `10101`. -/
theorem minLen_partial : Witness.minLen TP = 5 := le_antisymm minLen_partial_le minLen_partial_ge

end M1Acyc
end Strips11

#print axioms Strips11.M1Acyc.minLenN
#print axioms Strips11.M1Acyc.tri_attained
#print axioms Strips11.M1Acyc.depN_forward
#print axioms Strips11.M1Acyc.minLen_partial
#print axioms Strips11.M1Acyc.minLen_partial_goal
