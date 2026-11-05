/-
# The relocation question in relocation currency

The swarm's surviving conjecture is `reloc <= n * |G|`: every solvable `n`-variable STRIPS-1-1 task
has a solving plan with at most `n * |G|` relocations (a step is a *relocation* when it writes a
variable other than the one it reads; `Strips11/Reloc.lean`).  The reductions of the programme
(`GRne`, `HoleBound`, `RepairBound`, `peelReloc`) are stated in **plan-length** currency, while all
the exact data are measured in **relocation** currency; the two differ by the machine-checked
inequality `|pi| <= relocCount pi + n`.

This file provides the deletion chain in relocation currency, and wires the two canonically shaped
forms of the conjecture to NP membership.

* `RelocGR C` — the residual in relocation currency: at every solvable task with nonempty goal some
  goal literal is `C * n`-cheap to delete, in the direction that is *only needed when deleting
  strictly helps*.  It implies `PolyReloc` (`polyReloc_of_relocGR`) and NP membership
  (`inNP_of_relocGR`).
* `RelocConj` (`reloc <= n * |G|`, the form fitted by the data, attained at `0.80 n^2`) implies
  `PolyReloc` (`polyReloc_of_relocConj`) and NP membership (`inNP_of_relocConj`).
* `RelocOneHole` (`|G| = n - 1` gives `reloc <= n^2`, the form in which the constant is squeezed
  into `[0.797, 1]`) implies `PolyReloc` (`polyReloc_of_oneHole`) and NP membership
  (`inNP_of_oneHole`).  The bridge from the one-hole level to total goals is
  `relocStep_of_totalGoal`: at a total goal the deletion increment is at most **one relocation**, so
  the total-goal level costs `n^2 + 1`.

Everything is proved outright (no `sorry`, standard axioms), importing only the shared tree
`lean/Strips11`.
-/
import Strips11.LastStep
import Strips11.TotalGoal
import Strips11.RelocNP
import Strips11.Hamming

set_option maxHeartbeats 1000000

namespace Strips11
namespace RelocCore

open Strips11.Witness

variable {n : ℕ}

/-! ### Relocation-currency solvability -/

/-- The task is solvable by a plan with at most `R` relocation steps. -/
def HasReloc (T : Task (Fin n)) (R : ℕ) : Prop :=
  ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ R

theorem hasReloc_mono {T : Task (Fin n)} {R R' : ℕ} (h : R ≤ R') (hh : HasReloc T R) :
    HasReloc T R' := by
  obtain ⟨π, hπ, hR⟩ := hh
  exact ⟨π, hπ, le_trans hR h⟩

/-- Restricting the goal keeps the relocation cost. -/
theorem hasReloc_restrict {T : Task (Fin n)} {l : Lit (Fin n)} {R : ℕ} (h : HasReloc T R) :
    HasReloc (restrictTask T l) R := by
  obtain ⟨π, hπ, hR⟩ := h
  exact ⟨π, restrict_solves hπ, hR⟩

theorem relocCount_singleton_le (a : Action (Fin n)) : relocCount [a] ≤ 1 := by
  unfold relocCount
  rw [List.countP_cons]
  split <;> simp

/-- Goal consistency (a goal set that some state satisfies). -/
def Cons (T : Task (Fin n)) : Prop :=
  ∀ v b b', (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b'

/-- Two goal literals on the same variable of a consistent goal are equal. -/
theorem eq_of_mem_goal {T : Task (Fin n)} (hcons : Cons T) {l l' : Lit (Fin n)}
    (h : l ∈ T.goal) (h' : l' ∈ T.goal) (hvar : l.var = l'.var) : l = l' := by
  obtain ⟨v, b⟩ := l
  obtain ⟨v', b'⟩ := l'
  have hvv : v = v' := hvar
  subst hvv
  have := hcons v b b' h h'
  subst this
  rfl

/-- **A goal literal with a usable producer is one relocation cheap to delete.**  If some action of
the task writes `l` and reads a *goal literal on another variable*, then any solving plan of `T - l`
extends to a solving plan of `T` with one more relocation (append the action: its precondition is a
goal literal of `T - l` on a variable that the action does not write). -/
theorem hasReloc_succ_of_usable (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal)
    (hprod : ∃ a ∈ T.acts, a.eff = l ∧ a.pre ∈ T.goal ∧ a.pre.var ≠ l.var) :
    ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1) := by
  obtain ⟨a, hacts, heff, hpre, hvar⟩ := hprod
  intro R hR
  obtain ⟨σ, hσ, hRσ⟩ := hR
  have hvalidσ : T.Valid T.init σ := (Bounds.valid_restrictTask_iff T l T.init σ).1 hσ.1
  have hpre' : (run T.init σ).Sat a.pre := by
    have hm : a.pre ∈ (restrictTask T l).goal := by
      rw [restrictTask, Finset.mem_erase]
      refine ⟨?_, hpre⟩
      intro hc
      exact hvar (by rw [hc])
    exact hσ.2 a.pre hm
  refine ⟨σ ++ [a], ⟨(valid_append_singleton T T.init σ a).2 ⟨hvalidσ, hacts, hpre'⟩, ?_⟩, ?_⟩
  · intro m hm
    rw [run_append_singleton]
    show step (run T.init σ) a m.var = m.val
    by_cases hml : m = l
    · subst hml
      rw [← heff]
      exact State.set_same _ a.eff
    · have hm' : m ∈ (restrictTask T l).goal := by
        rw [restrictTask, Finset.mem_erase]
        exact ⟨hml, hm⟩
      have hsat := hσ.2 m hm'
      have hne : m.var ≠ l.var := by
        intro hc
        exact hml (eq_of_mem_goal hcons hm hl hc)
      have hne2 : m.var ≠ a.eff.var := by rw [heff]; exact hne
      show (run T.init σ).set a.eff m.var = m.val
      rw [State.set_other _ _ hne2]
      exact hsat
  · rw [relocCount_append]
    have := relocCount_singleton_le a
    omega

/-! ### The residual in relocation currency -/

/-- **The relocation-currency residual.**  At every solvable task with a nonempty goal, some goal
literal `l` is `C * n`-cheap to delete.

Note the direction: the obligation is only about the case in which deleting `l` really does make the
task cheaper.  In length currency the corresponding hypothesis (`GRne`) must also cover the honest
case in which deleting `l` makes the task *more* expensive, because a length bound for `T - l` says
nothing about `T` without an extension step.  In relocation currency the honest case is free: a plan
solving `T` also solves `T - l` with the same relocations, so a counterexample needs a *literal
whose deletion strictly saves relocations*. -/
def RelocGR (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + C * n)

/-- **The deletion chain in relocation currency.**  If one goal literal is `C * n`-cheap to delete
at every solvable task with nonempty goal, then every solvable task has a solving plan with at most
`C * n * |G|` relocations. -/
theorem hasReloc_le_of_relocGR (C : ℕ) (hGR : RelocGR C) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → T.Solvable → HasReloc T (C * n * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk hsol
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have hemp : T.goal = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨[], ⟨trivial, ?_⟩, ?_⟩
      · intro l hl
        rw [hemp] at hl
        exact absurd hl (Finset.notMem_empty l)
      · simp only [relocCount, List.countP_nil, h0, Nat.mul_zero, Nat.le_zero]
    · have hne : T.goal.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨l, hl, hstep⟩ := hGR n T hsol hne
      obtain ⟨π, hπ⟩ := hsol
      have hcard : (restrictTask T l).goal.card = k - 1 := by
        rw [restrictTask, Finset.card_erase_of_mem hl, hk]
      have hsol' : (restrictTask T l).Solvable := ⟨π, restrict_solves hπ⟩
      have hih := ih (k - 1) (by omega) (restrictTask T l) hcard hsol'
      have hstep' := hstep (C * n * (k - 1)) hih
      have heq : C * n * (k - 1) + C * n = C * n * k := by
        have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hpos
        calc C * n * (k - 1) + C * n = C * n * (k - 1) + C * n * 1 := by ring
          _ = C * n * ((k - 1) + 1) := by ring
          _ = C * n * k := by rw [h1]
      rwa [heq] at hstep'

/-- **The residual in relocation currency implies polynomial relocations.** -/
theorem polyReloc_of_relocGR (C : ℕ) (hGR : RelocGR C) : PolyReloc := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · have hcard : T.goal.card ≤ n := goal_card_le_of_solvable T hT
    have hmain : HasReloc T (C * n * T.goal.card) :=
      hasReloc_le_of_relocGR C hGR T.goal.card T rfl hT
    refine hasReloc_mono ?_ hmain
    exact Nat.mul_le_mul_left (C * n) hcard

/-- **Machine-checked: the relocation residual gives NP membership.** -/
theorem inNP_of_relocGR (C : ℕ) (hGR : RelocGR C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyReloc (polyReloc_of_relocGR C hGR)

/-- **The new residual is weaker than the length-currency residual of the tree.**  If the
length-currency residual `Increment.GRne C` holds, then the relocation-currency residual
`RelocGR (C + 1)` holds: a plan of `T - l` with `R` relocations has length `≤ R + n`
(`exists_solve_length_le`), the `GRne` increment bounds `minLen T` by that plus `C * n`, and a
shortest plan of `T` has no more relocations than it has steps.  So `RelocGR` generalises the
existing chain instead of competing with it. -/
theorem relocGR_of_GRne {C : ℕ} (hGR : Increment.GRne C) : RelocGR (C + 1) := by
  intro n T hsol hne
  obtain ⟨l, hl, hstep⟩ := hGR n T hsol hne
  refine ⟨l, hl, fun R hR => ?_⟩
  obtain ⟨σ, hσ, hRσ⟩ := hR
  obtain ⟨π, hπ, hlen⟩ := exists_solve_length_le (restrictTask T l) R ⟨σ, hσ, hRσ⟩
  have hminl : minLen (restrictTask T l) ≤ π.length := minLen_le hπ
  have hb : minLen T ≤ R + n + C * n := by omega
  obtain ⟨ρ, hρ, hρlen⟩ := minLen_spec hsol
  refine ⟨ρ, hρ, ?_⟩
  calc relocCount ρ ≤ ρ.length := relocCount_le_length ρ
    _ = minLen T := hρlen
    _ ≤ R + n + C * n := hb
    _ = R + (C + 1) * n := by ring

/-- **Consequently the existing `GRne` chain implies NP membership through the relocation chain.** -/
theorem inNP_of_GRne {C : ℕ} (hGR : Increment.GRne C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_relocGR (C + 1) (relocGR_of_GRne hGR)


/-! ### The total-goal level is one relocation away from the one-hole level -/

/-- **Total goals are cheap in relocation currency.**  At a total goal `t` some goal literal is one
relocation cheap to delete.  Argument: take a shortest plan `ρ ++ [a]`; its prefix ends at `t` or at
the flip of `t` on `a.eff.var`; a plan of `T - a.eff` ends at one of the same two states, so either
it already solves `T` or the last action `a` appends to it. -/
theorem relocStep_of_totalGoal (T : Task (Fin n)) (t : State (Fin n))
    (hT : T.goal = Sens.fullGoal t) (hsol : T.Solvable) (hne : T.goal.Nonempty) :
    ∃ l ∈ T.goal, ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  rcases List.eq_nil_or_concat π with hnil | ⟨ρ, a, hπeq⟩
  · obtain ⟨l, hl⟩ := hne
    rw [hnil] at hπ
    exact ⟨l, hl, fun R _ => ⟨[], hπ, by simp [relocCount]⟩⟩
  · rw [List.concat_eq_append] at hπeq
    subst hπeq
    set w : Fin n := a.eff.var with hw
    have hπend : run T.init (ρ ++ [a]) = t := by
      refine Sens.sat_fullGoal.1 ?_
      intro m hm
      rw [← hT] at hm
      exact hπ.2 m hm
    have hstep : run T.init (ρ ++ [a]) = step (run T.init ρ) a := by rw [run_append]; rfl
    have hzend : step (run T.init ρ) a = t := by rw [← hstep]; exact hπend
    have hval : a.eff.val = t w := by
      have h1 : step (run T.init ρ) a w = a.eff.val := State.set_same _ a.eff
      rw [hzend] at h1
      exact h1.symm
    have hzoff : ∀ u : Fin n, u ≠ w → run T.init ρ u = t u := by
      intro u hu
      have h1 : step (run T.init ρ) a u = run T.init ρ u := State.set_other _ _ hu
      rw [← h1, hzend]
    have hzG : ∀ m ∈ Sens.fullGoal t, m ≠ a.eff → (run T.init ρ).Sat m := by
      intro m hm hme
      rw [Sens.mem_fullGoal] at hm
      show run T.init ρ m.var = m.val
      by_cases hvar : m.var = w
      · exfalso
        apply hme
        cases m with
        | mk u b =>
          simp only at hvar
          subst hvar
          have h1 : t w = b := hm
          have hb : b = a.eff.val := by rw [← h1, hval]
          simp [hb, hw]
      · rw [hzoff m.var hvar]
        exact hm
    have hzflip : run T.init ρ = Sens.flipState t w := by
      have h : ∀ m ∈ (Sens.fullGoal t).erase (⟨w, t w⟩ : Lit (Fin n)), (run T.init ρ).Sat m := by
        intro m hm
        rw [Finset.mem_erase] at hm
        obtain ⟨hne', hmem⟩ := hm
        refine hzG m hmem ?_
        intro hc
        apply hne'
        rw [hc, show a.eff = (⟨a.eff.var, a.eff.val⟩ : Lit (Fin n)) from rfl, ← hw, ← hval]
      rcases Sens.state_eq_or_flip h with hcase | hcase
      · exfalso
        have hv : T.Valid T.init ρ := ((valid_append T T.init ρ [a]).1 hπ.1).1
        have hsolves : T.Solves ρ := by
          refine ⟨hv, ?_⟩
          intro m hm
          rw [hT] at hm
          rw [hcase]
          exact Sens.mem_fullGoal.1 hm
        have h1 := minLen_le hsolves
        rw [← hlen] at h1
        simp only [List.length_append, List.length_singleton] at h1
        omega
      · exact hcase
    have happ : a ∈ T.acts ∧ (run T.init ρ).Sat a.pre :=
      ((valid_append_singleton T T.init ρ a).1 hπ.1).2
    refine ⟨a.eff, ?_, ?_⟩
    · rw [hT, Sens.mem_fullGoal]
      exact (hval.trans (by rw [hw])).symm
    · intro R hR
      obtain ⟨σ, hσ, hRσ⟩ := hR
      have hvalidσ : T.Valid T.init σ := (Bounds.valid_restrictTask_iff T a.eff T.init σ).1 hσ.1
      have hzσ : ∀ m ∈ Sens.fullGoal t, m ≠ a.eff → (run T.init σ).Sat m := by
        intro m hm hme
        have hm' : m ∈ (restrictTask T a.eff).goal := by
          rw [restrictTask, hT, Finset.mem_erase]
          exact ⟨hme, hm⟩
        exact hσ.2 m hm'
      have hzf : ∀ m ∈ (Sens.fullGoal t).erase (⟨w, t w⟩ : Lit (Fin n)), (run T.init σ).Sat m := by
        intro m hm
        rw [Finset.mem_erase] at hm
        obtain ⟨hne', hmem⟩ := hm
        refine hzσ m hmem ?_
        intro hc
        apply hne'
        rw [hc, show a.eff = (⟨a.eff.var, a.eff.val⟩ : Lit (Fin n)) from rfl, ← hw, ← hval]
      rcases Sens.state_eq_or_flip hzf with hcase | hcase
      · refine ⟨σ, ⟨hvalidσ, ?_⟩, by omega⟩
        intro m hm
        rw [hT] at hm
        rw [hcase]
        exact Sens.mem_fullGoal.1 hm
      · have hpreσ : (run T.init σ).Sat a.pre := by
          rw [hcase, ← hzflip]
          exact happ.2
        have hvalid' : T.Valid T.init (σ ++ [a]) :=
          (valid_append_singleton T T.init σ a).2 ⟨hvalidσ, happ.1, hpreσ⟩
        have hrun' : run T.init (σ ++ [a]) = t := by
          rw [run_append_singleton, hcase, ← hzflip]
          exact hzend
        refine ⟨σ ++ [a], ⟨hvalid', ?_⟩, ?_⟩
        · intro m hm
          rw [hrun']
          rw [hT] at hm
          exact Sens.mem_fullGoal.1 hm
        · rw [relocCount_append]
          have := relocCount_singleton_le a
          omega

/-! ### The two canonical shapes of the conjecture -/

/-- **The surviving conjecture** (`reloc <= n * |G|`), in relocation currency. -/
def RelocConj : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n * T.goal.card)

/-- The quadratic consequence `reloc <= n^2 + 1` (the `+ 1` pays for the total-goal level). -/
def RelocQuadConj : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n * n + 1)

/-- **The one-hole form**: a solvable task with `|G| = n - 1` has a plan with at most `n^2`
relocations — the form in which the constant is squeezed into `[0.797, 1]`. -/
def RelocOneHole : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n - 1 → HasReloc T (n * n)

theorem isPoly_sq_add_one : Witness.IsPoly (fun m => m * m + 1) := by
  refine ⟨2, 2, fun m => ?_⟩
  nlinarith

theorem polyReloc_of_relocQuadConj (h : RelocQuadConj) : PolyReloc := by
  refine ⟨fun m => m * m + 1, isPoly_sq_add_one, ?_⟩
  intro n T hT
  exact h n T hT

theorem relocQuadConj_of_relocConj (h : RelocConj) : RelocQuadConj := by
  intro n T hT
  have hcard : T.goal.card ≤ n := goal_card_le_of_solvable T hT
  have h1 := h n T hT
  exact hasReloc_mono (by nlinarith) h1

/-- **The surviving conjecture implies NP membership**, through the machine-checked chain
`PolyReloc => PolyPlans => InNP`. -/
theorem inNP_of_relocConj (h : RelocConj) : InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyReloc (polyReloc_of_relocQuadConj (relocQuadConj_of_relocConj h))

/-- **Goal-size saturation in relocation currency**: the one-hole bound covers every goal of size
`<= n - 1`, because `exists_sibling_of_card` provides a sibling with `n - 1` goal literals, the same
initial state and the same actions; a plan solving the sibling solves the original task. -/
theorem hasReloc_of_goalCard_le_pred (h : RelocOneHole) {T : Task (Fin n)} (hT : T.Solvable)
    (hcard : T.goal.card ≤ n - 1) : HasReloc T (n * n) := by
  obtain ⟨T', hinit, hacts, hsol', hsub, hcard', -⟩ :=
    LastStep.exists_sibling_of_card T hT (n - 1) hcard (by omega)
  obtain ⟨π, hπ, hR⟩ := h n T' hsol' hcard'
  have hvalid : T.Valid T.init π := by
    rw [← hinit]
    exact LastStep.valid_of_acts_eq (T := T') (T' := T) hacts.symm hπ.1
  have hgoal : ∀ l ∈ T.goal, (run T.init π).Sat l := by
    intro l hl
    rw [← hinit]
    exact hπ.2 l (hsub hl)
  exact ⟨π, ⟨hvalid, hgoal⟩, hR⟩

/-- **The one-hole relocation bound gives the quadratic bound for every solvable task.** -/
theorem relocQuadConj_of_oneHole (h : RelocOneHole) : RelocQuadConj := by
  intro n T hT
  by_cases htop : T.goal.card = n
  · rcases Finset.eq_empty_or_nonempty T.goal with hemp | hne
    · refine ⟨[], ⟨trivial, ?_⟩, ?_⟩
      · intro l hl
        rw [hemp] at hl
        exact absurd hl (Finset.notMem_empty l)
      · simp only [relocCount, List.countP_nil, Nat.zero_le]
    · obtain ⟨t, ht⟩ : ∃ t : State (Fin n), T.goal = Sens.fullGoal t := by
        obtain ⟨π, hπ, -⟩ := minLen_spec hT
        refine ⟨run T.init π, ?_⟩
        have hsub : T.goal ⊆ Sens.fullGoal (run T.init π) := by
          intro m hm
          rw [Sens.mem_fullGoal]
          exact hπ.2 m hm
        have hle : (Sens.fullGoal (run T.init π)).card ≤ T.goal.card := by
          rw [← padTask_goal T (run T.init π), card_padTask T, htop]
        exact Finset.eq_of_subset_of_card_le hsub hle
      obtain ⟨l, hl, hstep⟩ := relocStep_of_totalGoal T t ht hT hne
      have hcard' : (restrictTask T l).goal.card = n - 1 := by
        rw [restrictTask, Finset.card_erase_of_mem hl, htop]
      have hsol' : (restrictTask T l).Solvable := by
        obtain ⟨π, hπ, -⟩ := minLen_spec hT
        exact ⟨π, restrict_solves hπ⟩
      have h1 : HasReloc (restrictTask T l) (n * n) := h n _ hsol' hcard'
      exact hstep (n * n) h1
  · have hle : T.goal.card ≤ n - 1 := by
      have := goal_card_le_of_solvable T hT
      omega
    exact hasReloc_mono (by omega) (hasReloc_of_goalCard_le_pred h hT hle)

/-- **The one-hole relocation bound implies NP membership**: the target of the swarm, machine-checked
end to end. -/
theorem polyReloc_of_oneHole (h : RelocOneHole) : PolyReloc :=
  polyReloc_of_relocQuadConj (relocQuadConj_of_oneHole h)

theorem inNP_of_oneHole (h : RelocOneHole) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyReloc (polyReloc_of_oneHole h)

/-- The partial-goal form of the quadratic relocation bound (all `|G| <= n - 1`). -/
def RelocPartialConj : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n - 1 → HasReloc T (n * n)

/-- **The one-hole level and the partial level are the same statement** in relocation currency. -/
theorem relocPartialConj_iff_oneHole : RelocPartialConj ↔ RelocOneHole := by
  constructor
  · intro h n T hT hcard
    exact h n T hT (by omega)
  · intro h n T hT hcard
    exact hasReloc_of_goalCard_le_pred h hT hcard

/-- **The one-hole relocation bound implies the tree's length-currency hole bound** with constant 2:
`reloc <= n^2` and `|pi| <= relocCount pi + n` give `minLen <= n^2 + n <= 2 n^2`.  So the
relocation-currency target is at least as strong as the sufficient condition
`Witness.inNP_of_holeBound` already consumes. -/
theorem holeBound_two_of_oneHole (h : RelocOneHole) : HoleBound 2 := by
  refine LastStep.holeBound_of_goalCard_pred 2 ?_
  intro n T hT hcard
  obtain ⟨π, hπ, hlen⟩ := exists_solve_length_le T (n * n) (h n T hT hcard)
  have h1 : minLen T ≤ n * n + n := le_trans (minLen_le hπ) hlen
  calc minLen T ≤ n * n + n := h1
    _ ≤ 2 * n * n := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          simp
        · have h2 : n * 1 ≤ n * n := Nat.mul_le_mul_left n hpos
          rw [Nat.mul_one] at h2
          nlinarith


/-- The sharper one-hole constant `n * (n - 1)` suffices as well. -/
def RelocOneHoleSharp : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n - 1 → HasReloc T (n * (n - 1))

theorem relocOneHole_of_sharp (h : RelocOneHoleSharp) : RelocOneHole := by
  intro n T hT hcard
  have h1 := h n T hT hcard
  refine hasReloc_mono ?_ h1
  have h2 : n - 1 ≤ n := by omega
  exact Nat.mul_le_mul_left n h2

theorem inNP_of_oneHoleSharp (h : RelocOneHoleSharp) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_oneHole (relocOneHole_of_sharp h)

/-! ### Inert variables are irrelevant

The last piece of the minimal-counterexample normal form: the value of a variable that no action
reads and that carries no goal literal cannot matter, so a minimal counterexample has every variable
either read by some action or named by the goal.  (The tree's `valid_congr` cannot be used directly:
it also requires the plan not to *write* the variable, which is not needed — writing an inert
variable keeps states in agreement off it.) -/

/-- Flip one coordinate of a state. -/
def flipAt (v : Fin n) (s : State (Fin n)) : State (Fin n) := fun u => if u = v then !s u else s u

theorem agreeOff_flipAt (v : Fin n) (s : State (Fin n)) : AgreeOff v (flipAt v s) s := by
  intro u hu
  simp [flipAt, hu]

/-- A step preserves agreement off a variable — no side condition, writing the variable keeps both
sides equal on it. -/
theorem agreeOff_step_all {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t)
    (a : Action (Fin n)) : AgreeOff v (step s a) (step t a) := by
  intro u hu
  show (s.set a.eff) u = (t.set a.eff) u
  by_cases he : u = a.eff.var
  · rw [he, State.set_same, State.set_same]
  · rw [State.set_other _ _ he, State.set_other _ _ he]
    exact h u hu

theorem agreeOff_run_all {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t)
    (π : List (Action (Fin n))) : AgreeOff v (run s π) (run t π) := by
  induction π generalizing s t with
  | nil => exact h
  | cons a u ih => exact ih (agreeOff_step_all h a)

/-- Validity transfers between states that agree off a variable that no action *reads*. -/
theorem valid_congr_all {T : Task (Fin n)} {v : Fin n} {s t : State (Fin n)} (h : AgreeOff v s t)
    {π : List (Action (Fin n))} (hR : ∀ a ∈ π, a.pre.var ≠ v) : (T.Valid s π ↔ T.Valid t π) := by
  induction π generalizing s t with
  | nil => exact Iff.rfl
  | cons a u ih =>
    rw [valid_cons T s a u, valid_cons T t a u]
    have hpre : s.Sat a.pre ↔ t.Sat a.pre := by
      show s a.pre.var = a.pre.val ↔ t a.pre.var = a.pre.val
      rw [h a.pre.var (hR a (by simp))]
    rw [hpre]
    have hstep := ih (agreeOff_step_all h a) (fun c hc => hR c (List.mem_cons_of_mem _ hc))
    rw [hstep]

/-- **An inert variable is irrelevant.**  If no action of the task reads `v` and no goal literal sits
on `v`, then flipping the initial value of `v` changes neither solvability nor the relocation cost. -/
theorem hasReloc_flipAt_init (T : Task (Fin n)) (v : Fin n)
    (hread : ∀ a ∈ T.acts, a.pre.var ≠ v) (hgoal : ∀ b, (⟨v, b⟩ : Lit (Fin n)) ∉ T.goal) :
    ∀ R : ℕ, HasReloc T R → HasReloc { T with init := flipAt v T.init } R := by
  intro R hR
  obtain ⟨π, hπ, hrel⟩ := hR
  have hreadπ : ∀ a ∈ π, a.pre.var ≠ v := by
    intro a ha
    exact hread a (valid_imp_mem_acts hπ.1 a ha)
  have hvalidT : T.Valid (flipAt v T.init) π :=
    (valid_congr_all (agreeOff_flipAt v T.init) hreadπ).2 hπ.1
  have hacts : ({ T with init := flipAt v T.init } : Task (Fin n)).acts = T.acts := rfl
  have hvalid : ({ T with init := flipAt v T.init } : Task (Fin n)).Valid (flipAt v T.init) π :=
    LastStep.valid_of_acts_eq (T := T) (T' := { T with init := flipAt v T.init }) hacts hvalidT
  refine ⟨π, ⟨hvalid, ?_⟩, hrel⟩
  intro l hl
  have hv : l.var ≠ v := by
    intro hc
    exact hgoal l.val (hc ▸ hl)
  show run (flipAt v T.init) π l.var = l.val
  rw [agreeOff_run_all (agreeOff_flipAt v T.init) π l.var hv]
  exact hπ.2 l hl

/-! ### The normal form: a counterexample needs trapped literals at a partial goal -/

/-- A goal literal with a **self-flip producer**: an action that reads the literal's own twin and
writes the literal.  Such a producer needs no other token, and appending it costs no relocation. -/
theorem hasReloc_succ_of_flip (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal)
    (hprod : ∃ a ∈ T.acts, a.eff = l ∧ a.pre = Lit.twin l) :
    ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1) := by
  obtain ⟨a, hacts, heff, hpre⟩ := hprod
  intro R hR
  obtain ⟨σ, hσ, hRσ⟩ := hR
  have hvalidσ : T.Valid T.init σ := (Bounds.valid_restrictTask_iff T l T.init σ).1 hσ.1
  by_cases hsat : (run T.init σ).Sat l
  · refine ⟨σ, ⟨hvalidσ, ?_⟩, by omega⟩
    intro m hm
    by_cases hml : m = l
    · rw [hml]; exact hsat
    · have hm' : m ∈ (restrictTask T l).goal := by
        rw [restrictTask, Finset.mem_erase]
        exact ⟨hml, hm⟩
      exact hσ.2 m hm'
  · have htwin : (run T.init σ).Sat a.pre := by
      rw [hpre]
      show run T.init σ l.var = !l.val
      simp only [State.Sat] at hsat
      cases h1 : run T.init σ l.var <;> cases h2 : l.val <;> simp_all
    have hvalid' : T.Valid T.init (σ ++ [a]) :=
      (valid_append_singleton T T.init σ a).2 ⟨hvalidσ, hacts, htwin⟩
    refine ⟨σ ++ [a], ⟨hvalid', ?_⟩, ?_⟩
    · intro m hm
      rw [run_append_singleton]
      show step (run T.init σ) a m.var = m.val
      by_cases hml : m = l
      · subst hml
        rw [← heff]
        exact State.set_same _ a.eff
      · have hm' : m ∈ (restrictTask T l).goal := by
          rw [restrictTask, Finset.mem_erase]
          exact ⟨hml, hm⟩
        have hsatm := hσ.2 m hm'
        have hne : m.var ≠ l.var := by
          intro hc
          exact hml (eq_of_mem_goal hcons hm hl hc)
        have hne2 : m.var ≠ a.eff.var := by rw [heff]; exact hne
        show (run T.init σ).set a.eff m.var = m.val
        rw [State.set_other _ _ hne2]
        exact hsatm
    · rw [relocCount_append]
      have h0 : relocCount [a] = 0 := by
        unfold relocCount
        rw [List.countP_cons]
        have hb : isRelocB a = false := by
          unfold isRelocB
          rw [hpre, heff, Lit.twin_var]
          simp
        simp [hb]
      rw [h0]
      omega

/-- A goal literal with a **stable producer**: an action that writes it, whose precondition lives on a
variable that no action of the task ever writes and that holds in the initial state.  The
precondition therefore survives every step of every plan, so the action appends to any solving plan of
`T - l` at the price of one relocation. -/
theorem hasReloc_succ_of_stable (hcons : Cons T) {l : Lit (Fin n)} (hl : l ∈ T.goal)
    (hprod : ∃ a ∈ T.acts, a.eff = l ∧ a.pre.var ≠ l.var ∧ T.init.Sat a.pre ∧
      ∀ a' ∈ T.acts, a'.eff.var ≠ a.pre.var) :
    ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1) := by
  obtain ⟨a, hacts, heff, hvar, hinit, hstable⟩ := hprod
  intro R hR
  obtain ⟨σ, hσ, hRσ⟩ := hR
  have hvalidσ : T.Valid T.init σ := (Bounds.valid_restrictTask_iff T l T.init σ).1 hσ.1
  have hnowrite : ∀ a' ∈ σ, a'.eff.var ≠ a.pre.var := by
    intro a' ha'
    exact hstable a' (valid_imp_mem_acts hvalidσ a' ha')
  have hpre' : (run T.init σ).Sat a.pre := by
    show run T.init σ a.pre.var = a.pre.val
    rw [run_apply_of_no_write hnowrite]
    exact hinit
  refine ⟨σ ++ [a], ⟨(valid_append_singleton T T.init σ a).2 ⟨hvalidσ, hacts, hpre'⟩, ?_⟩, ?_⟩
  · intro m hm
    rw [run_append_singleton]
    show step (run T.init σ) a m.var = m.val
    by_cases hml : m = l
    · subst hml
      rw [← heff]
      exact State.set_same _ a.eff
    · have hm' : m ∈ (restrictTask T l).goal := by
        rw [restrictTask, Finset.mem_erase]
        exact ⟨hml, hm⟩
      have hsatm := hσ.2 m hm'
      have hne : m.var ≠ l.var := by
        intro hc
        exact hml (eq_of_mem_goal hcons hm hl hc)
      have hne2 : m.var ≠ a.eff.var := by rw [heff]; exact hne
      show (run T.init σ).set a.eff m.var = m.val
      rw [State.set_other _ _ hne2]
      exact hsatm
  · rw [relocCount_append]
    have := relocCount_singleton_le a
    omega

/-- A goal literal is **trapped** when the task offers no cheap way to produce it: no action writes
it whose precondition is its own twin (a self-flip), and no action writes it whose precondition is a
goal literal on another variable. -/
def Trapped (T : Task (Fin n)) (l : Lit (Fin n)) : Prop :=
  ¬ ∃ a ∈ T.acts, a.eff = l ∧
      ( a.pre = Lit.twin l
        ∨ (a.pre ∈ T.goal ∧ a.pre.var ≠ l.var)
        ∨ (a.pre.var ≠ l.var ∧ T.init.Sat a.pre
            ∧ ∀ a' ∈ T.acts, a'.eff.var ≠ a.pre.var) )

/-- A solvable task has a consistent goal. -/
theorem cons_of_solvable {T : Task (Fin n)} (h : T.Solvable) : Cons T := by
  obtain ⟨π, hπ⟩ := h
  intro v b b' hb hb'
  exact Task.goal_consistent (s := run T.init π) hπ.2 v b b' hb hb'

/-- **A non-trapped goal literal is one relocation cheap to delete.** -/
theorem hasReloc_succ_of_untrapped {T : Task (Fin n)} (hcons : Cons T) {l : Lit (Fin n)}
    (hl : l ∈ T.goal) (h : ¬ Trapped T l) :
    ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + 1) := by
  have hex : ∃ a ∈ T.acts, a.eff = l ∧
      ( a.pre = Lit.twin l
        ∨ (a.pre ∈ T.goal ∧ a.pre.var ≠ l.var)
        ∨ (a.pre.var ≠ l.var ∧ T.init.Sat a.pre
            ∧ ∀ a' ∈ T.acts, a'.eff.var ≠ a.pre.var) ) := by
    by_contra hc
    exact h hc
  obtain ⟨a, hacts, heff, hflip | hrest⟩ := hex
  · exact hasReloc_succ_of_flip hcons hl ⟨a, hacts, heff, hflip⟩
  · rcases hrest with huse | hstable
    · obtain ⟨hpre, hvar⟩ := huse
      exact hasReloc_succ_of_usable hcons hl ⟨a, hacts, heff, hpre, hvar⟩
    · obtain ⟨hvar, hinit, hstable'⟩ := hstable
      exact hasReloc_succ_of_stable hcons hl ⟨a, hacts, heff, hvar, hinit, hstable'⟩

/-- **The normal form of a counterexample to the relocation bound.**  If the relocation residual
holds at *partial* goals all of whose literals are trapped, then it holds everywhere: at a total goal
the deletion increment is one relocation (`relocStep_of_totalGoal`), and a non-trapped literal is one
relocation cheap (`hasReloc_succ_of_untrapped`).  Hence a counterexample to `PolyReloc` must live at a
partial goal, every literal of which is trapped. -/
theorem relocGR_of_trapped_partial (C : ℕ) (hC : 1 ≤ C)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty → T.goal.card < n →
      (∀ l ∈ T.goal, Trapped T l) →
      ∃ l ∈ T.goal, ∀ R : ℕ, HasReloc (restrictTask T l) R → HasReloc T (R + C * n)) :
    RelocGR C := by
  intro n T hsol hne
  have hcons : Cons T := cons_of_solvable hsol
  have hn : 1 ≤ n := by
    have h1 := Finset.card_pos.mpr hne
    have h2 := goal_card_le_of_solvable T hsol
    omega
  have hCn : 1 ≤ C * n := by
    have := Nat.mul_le_mul hC hn
    simpa using this
  by_cases htop : T.goal.card = n
  · obtain ⟨t, ht⟩ : ∃ t : State (Fin n), T.goal = Sens.fullGoal t := by
      obtain ⟨π, hπ, -⟩ := minLen_spec hsol
      refine ⟨run T.init π, ?_⟩
      have hsub : T.goal ⊆ Sens.fullGoal (run T.init π) := by
        intro m hm
        rw [Sens.mem_fullGoal]
        exact hπ.2 m hm
      have hle : (Sens.fullGoal (run T.init π)).card ≤ T.goal.card := by
        rw [← padTask_goal T (run T.init π), card_padTask T, htop]
      exact Finset.eq_of_subset_of_card_le hsub hle
    obtain ⟨l, hl, hstep⟩ := relocStep_of_totalGoal T t ht hsol hne
    exact ⟨l, hl, fun R hR => hasReloc_mono (by omega) (hstep R hR)⟩
  · have hpart : T.goal.card < n := by
      have := goal_card_le_of_solvable T hsol
      omega
    by_cases htr : ∀ l ∈ T.goal, Trapped T l
    · exact h n T hsol hne hpart htr
    · have hex : ∃ l ∈ T.goal, ¬ Trapped T l := by
        by_contra hc
        apply htr
        intro l hl
        by_contra hc2
        exact hc ⟨l, hl, hc2⟩
      obtain ⟨l, hl, hnot⟩ := hex
      exact ⟨l, hl, fun R hR => hasReloc_mono (by omega) (hasReloc_succ_of_untrapped hcons hl hnot R hR)⟩

/-- **The sharpest sufficient condition of the normal form.**  If no solvable task with a partial
goal has *all* its literals trapped, then the relocation residual holds with `C = 1`, i.e. every
solvable task has a solving plan with at most `n * |G|` relocations.  So an all-trapped partial goal
is the only possible counterexample shape. -/
theorem relocGR_one_of_no_allTrapped
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty → T.goal.card < n →
      ¬ (∀ l ∈ T.goal, Trapped T l)) : RelocGR 1 := by
  refine relocGR_of_trapped_partial 1 le_rfl ?_
  intro n T hsol hne hpart htr
  exact absurd htr (h n T hsol hne hpart)

theorem polyReloc_of_no_allTrapped
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty → T.goal.card < n →
      ¬ (∀ l ∈ T.goal, Trapped T l)) : PolyReloc :=
  polyReloc_of_relocGR 1 (relocGR_one_of_no_allTrapped h)

theorem inNP_of_no_allTrapped
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty → T.goal.card < n →
      ¬ (∀ l ∈ T.goal, Trapped T l)) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyReloc (polyReloc_of_no_allTrapped h)


end RelocCore
end Strips11

/-! ### Axiom check -/

#print axioms Strips11.RelocCore.relocCount_singleton_le
#print axioms Strips11.RelocCore.hasReloc_succ_of_usable
#print axioms Strips11.RelocCore.hasReloc_le_of_relocGR
#print axioms Strips11.RelocCore.polyReloc_of_relocGR
#print axioms Strips11.RelocCore.inNP_of_relocGR
#print axioms Strips11.RelocCore.relocStep_of_totalGoal
#print axioms Strips11.RelocCore.inNP_of_relocConj
#print axioms Strips11.RelocCore.hasReloc_of_goalCard_le_pred
#print axioms Strips11.RelocCore.relocQuadConj_of_oneHole
#print axioms Strips11.RelocCore.polyReloc_of_oneHole
#print axioms Strips11.RelocCore.inNP_of_oneHole
#print axioms Strips11.RelocCore.inNP_of_oneHoleSharp
#print axioms Strips11.RelocCore.relocPartialConj_iff_oneHole
#print axioms Strips11.RelocCore.holeBound_two_of_oneHole
#print axioms Strips11.RelocCore.hasReloc_flipAt_init
#print axioms Strips11.RelocCore.hasReloc_succ_of_flip
#print axioms Strips11.RelocCore.hasReloc_succ_of_stable
#print axioms Strips11.RelocCore.hasReloc_succ_of_untrapped
#print axioms Strips11.RelocCore.relocGR_of_trapped_partial
#print axioms Strips11.RelocCore.relocGR_of_GRne
#print axioms Strips11.RelocCore.inNP_of_GRne
#print axioms Strips11.RelocCore.relocGR_one_of_no_allTrapped
#print axioms Strips11.RelocCore.inNP_of_no_allTrapped
