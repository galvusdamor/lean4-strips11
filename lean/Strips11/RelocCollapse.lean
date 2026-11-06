/-
  THE RELOCATION CURRENCY COLLAPSES, AND ITS LAST NAMED BOUND IS FALSE
  (swarm smw53onkt, member m1; addendum 163).

      minLen_le_relocCount :  if no action is a non-trivial self-reading action (`pre.var = eff.var`
                              but `pre != eff`), then `minLen T <= relocCount pi` for EVERY solving
                              plan  -- every non-relocation step is a state-preserving no-op;
      hasReloc_iff        :  HasReloc T R  <->  T.Solvable and minLen T <= R;
      not_relocGoalSharp  :  `M8.RelocGoalSharp` (`reloc <= n(|G|+2)`) is FALSE, witnessed by
                              `TwoGoal8b.T` (n = 8, |G| = 2, minLen = 36 > 32);
      not_relocGoal_add   :  no `reloc <= n(|G|+c)` for `c <= 2`;
      not_relocGR         :  `RelocCore.RelocGR C` is FALSE for every `C <= 4`.

  So on the class with no non-trivial self-read the relocation currency IS the length currency, which
  is why the relocation formulations could never be separated from length; and the NP route that went
  through `RelocGoalSharp` is closed.  The frontier is `c = 3`, `C = 4`: the smallest constants no
  certified datum refutes -- and `RelocGR C` for `C >= 4` remains OPEN, not dead.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.TwoGoal8b
import Strips11.M8RelocRefute
import Strips11.Path6

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace Strips11

namespace M1Reloc

open Strips11.Witness
open Strips11.RelocCore

variable {n : ℕ}

/-! ### 1. A trivial action does not change the state -/

/-- An action whose precondition literal equals its effect literal leaves the state unchanged
(at any state satisfying the precondition). -/
theorem step_eq_self_of_pre_eq_eff {s : State (Fin n)} {a : Action (Fin n)}
    (h : a.pre = a.eff) (hs : s.Sat a.pre) : step s a = s := by
  have hv : a.pre.var = a.eff.var := congrArg Lit.var h
  have hb : a.pre.val = a.eff.val := congrArg Lit.val h
  have hsat : s.Sat a.eff := by
    show s a.eff.var = a.eff.val
    rw [← hv, ← hb]
    exact hs
  simpa [step] using State.set_eq_self (s := s) (l := a.eff) hsat

/-! ### 2. Stripping the non-relocation steps of a valid plan -/

/-- Every action of a valid plan belongs to the task. -/
theorem valid_mem_acts (T : Task (Fin n)) :
    ∀ (l : List (Action (Fin n))) (s : State (Fin n)), T.Valid s l →
      ∀ a ∈ l, a ∈ T.acts := by
  intro l
  induction l with
  | nil => intro s _ a ha; simp at ha
  | cons b t ih =>
      intro s hv a ha
      obtain ⟨hmem, _hpre, hvrest⟩ := hv
      rcases List.mem_cons.mp ha with rfl | hain
      · exact hmem
      · exact ih (step s b) hvrest a hain

/-- **Stripping lemma.**  If every non-relocation action of the plan is trivial, deleting the
non-relocation steps keeps the plan valid and the final state unchanged. -/
theorem filter_valid_run (T : Task (Fin n)) :
    ∀ (l : List (Action (Fin n))) (s : State (Fin n)),
      T.Valid s l →
      (∀ a ∈ l, isRelocB a = false → a.pre = a.eff) →
      T.Valid s (l.filter isRelocB) ∧ run s (l.filter isRelocB) = run s l := by
  intro l
  induction l with
  | nil => intro s _ _; exact ⟨trivial, rfl⟩
  | cons a t ih =>
      intro s hv htriv
      obtain ⟨hmem, hpre, hvrest⟩ := hv
      have htriv_t : ∀ b ∈ t, isRelocB b = false → b.pre = b.eff :=
        fun b hb => htriv b (List.mem_cons_of_mem a hb)
      have htriv_a : isRelocB a = false → a.pre = a.eff :=
        htriv a (by simp)
      by_cases hrel : isRelocB a = true
      · have hfilter : (a :: t).filter isRelocB = a :: t.filter isRelocB := by
          simp [hrel]
        rw [hfilter]
        obtain ⟨hv', hrun'⟩ := ih (step s a) hvrest htriv_t
        exact ⟨⟨hmem, hpre, hv'⟩, by simp only [run]; exact hrun'⟩
      · have hfalse : isRelocB a = false := by
          cases h : isRelocB a with
          | false => rfl
          | true => exact absurd h hrel
        have hae : a.pre = a.eff := htriv_a hfalse
        have hstep : step s a = s := step_eq_self_of_pre_eq_eff hae hpre
        have hfilter : (a :: t).filter isRelocB = t.filter isRelocB := by
          simp [hfalse]
        rw [hfilter]
        have hvrest' : T.Valid s t := hstep ▸ hvrest
        obtain ⟨hv', hrun'⟩ := ih s hvrest' htriv_t
        exact ⟨hv', by simp only [run]; rw [hstep]; exact hrun'⟩

/-- The stripped plan solves the task. -/
theorem solves_filter (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    (htriv : ∀ a ∈ π, isRelocB a = false → a.pre = a.eff) :
    T.Solves (π.filter isRelocB) := by
  obtain ⟨hv, hg⟩ := hπ
  obtain ⟨hv', hrun'⟩ := filter_valid_run T π T.init hv htriv
  refine ⟨hv', ?_⟩
  intro l hl
  rw [hrun']
  exact hg l hl

/-- **Collapse theorem.**  On a task with no non-trivial self-reading action, every solving plan
has at least `minLen` relocations.  So a relocation bound is a length bound. -/
theorem minLen_le_relocCount (T : Task (Fin n))
    (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff)
    {π : List (Action (Fin n))} (hπ : T.Solves π) :
    minLen T ≤ relocCount π := by
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => valid_mem_acts T π T.init hπ.1 a ha
  have htrivπ : ∀ a ∈ π, isRelocB a = false → a.pre = a.eff :=
    fun a ha => htriv a (hmem a ha)
  have hsolves := solves_filter T hπ htrivπ
  have hlen : (π.filter isRelocB).length = relocCount π := by
    rw [relocCount, List.countP_eq_length_filter]
  have h := minLen_le hsolves
  omega

/-- **A relocation bound is a length bound** (same hypothesis as the collapse theorem). -/
theorem minLen_le_of_hasReloc (T : Task (Fin n))
    (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff)
    {R : ℕ} (h : HasReloc T R) : minLen T ≤ R := by
  obtain ⟨π, hπ, hR⟩ := h
  exact le_trans (minLen_le_relocCount T htriv hπ) hR

/-- **The two currencies coincide.**  On a task none of whose non-relocation actions is a real
flip, `HasReloc T R` is literally the length statement `T.Solvable ∧ minLen T <= R`. -/
theorem hasReloc_iff (T : Task (Fin n))
    (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff) {R : ℕ} :
    HasReloc T R ↔ T.Solvable ∧ minLen T ≤ R := by
  constructor
  · intro h
    obtain ⟨π, hπ, hR⟩ := h
    exact ⟨⟨π, hπ⟩, le_trans (minLen_le_relocCount T htriv hπ) hR⟩
  · intro ⟨hT, hlen⟩
    obtain ⟨π, hπ, hplen⟩ := minLen_spec hT
    have hle := relocCount_le_length π
    exact ⟨π, hπ, by omega⟩

/-- A certified strict lower bound on `minLen` refutes every smaller relocation bound. -/
theorem not_hasReloc_of_lt_minLen (T : Task (Fin n))
    (htriv : ∀ a ∈ T.acts, isRelocB a = false → a.pre = a.eff) {R : ℕ}
    (h : R < minLen T) : ¬ HasReloc T R := by
  intro hh
  have := (hasReloc_iff T htriv).1 hh
  omega

/-! ### 3. The witness: `TwoGoal8b.T` has no non-trivial self-reading action -/

theorem twoGoal8b_triv :
    ∀ a ∈ TwoGoal8b.T.acts, isRelocB a = false → a.pre = a.eff := by
  decide

theorem twoGoal8b_minReloc {π : List (Action (Fin 8))} (hπ : TwoGoal8b.T.Solves π) :
    36 ≤ relocCount π := by
  have h1 : minLen TwoGoal8b.T ≤ relocCount π :=
    minLen_le_relocCount TwoGoal8b.T twoGoal8b_triv hπ
  rw [TwoGoal8b.T_minLen] at h1
  exact h1

/-! ### 4. The refutations -/

/-- **The tree's last surviving relocation bound is false.**  `M8.RelocGoalSharp` states
`reloc <= n * (|G| + 2)` for every solvable task; `TwoGoal8b.T` needs `36` relocations where the
bound allows `8 * (2 + 2) = 32`. -/
theorem not_relocGoalSharp : ¬ M8.RelocGoalSharp := by
  intro h
  obtain ⟨π, hπ, hR⟩ := h 8 TwoGoal8b.T TwoGoal8b.T_solvable
  rw [TwoGoal8b.T_goal_card] at hR
  have h1 := twoGoal8b_minReloc hπ
  omega

/-- No additive constant `c <= 2` survives in `reloc <= n * (|G| + c)`. -/
theorem not_relocGoal_add (c : ℕ) (hc : c ≤ 2) :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → HasReloc T (n * (T.goal.card + c))) := by
  intro h
  obtain ⟨π, hπ, hR⟩ := h 8 TwoGoal8b.T TwoGoal8b.T_solvable
  rw [TwoGoal8b.T_goal_card] at hR
  have h1 := twoGoal8b_minReloc hπ
  have h2 : 8 * (2 + c) ≤ 32 := by omega
  omega

/-- The same witness kills the length form `minLen <= n * (|G| + c)` for every `c <= 2`
(as `36 > 32 = 8 * (2 + 2)`); the largest goal-size constant a certified datum had left there
was `+2`. -/
theorem not_minLen_le_n_mul_goal_add (c : ℕ) (hc : c ≤ 2) :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ n * (T.goal.card + c)) := by
  intro h
  have h1 := h 8 TwoGoal8b.T TwoGoal8b.T_solvable
  rw [TwoGoal8b.T_minLen, TwoGoal8b.T_goal_card] at h1
  have h2 : 8 * (2 + c) ≤ 32 := by omega
  omega

/-- The two-sided statement of the refutation, with the numbers re-derived:
`TwoGoal8b.T` has `n = 8`, `|G| = 2`, needs `36` relocations in every solving plan, and
`36 > 32 = 8 * (2 + 2)`. -/
theorem twoGoal8b_datum :
    Fintype.card (Fin 8) = 8 ∧ TwoGoal8b.T.goal.card = 2 ∧
      (∀ π : List (Action (Fin 8)), TwoGoal8b.T.Solves π → 36 ≤ relocCount π) ∧
      8 * (TwoGoal8b.T.goal.card + 2) < 36 := by
  refine ⟨rfl, TwoGoal8b.T_goal_card, fun π hπ => twoGoal8b_minReloc hπ, ?_⟩
  rw [TwoGoal8b.T_goal_card]
  norm_num

/-! ### 5. The relocation programme's own residual is false for `C <= 3`

`RelocCore.RelocGR C` is the deletion-chain residual in relocation currency: at every solvable task
with nonempty goal some goal literal `l` is `C * n`-cheap to delete.  It implies `PolyReloc`
(`RelocCore.polyReloc_of_relocGR`) and NP membership (`RelocCore.inNP_of_relocGR`).  It is FALSE for
every `C <= 3`, with the same witness.

`TwoGoal8b.T` has goal `x3 = 1`, `x5 = 0`, and `minLen = 36`, hence (collapse theorem) at least `36`
relocations in every solving plan.  `x5 = 0` already holds at the initial state, so deleting that
literal asks for nothing (`R = 0`), and the residual would have to produce a solving plan with
`0 + C * 8` relocations: impossible for `C <= 4`.  Deleting the other literal (`x3 = 1`) leaves a
one-literal task solved in `5` steps (explicit plan below), so `R = 5` and `5 + C * 8 < 36` for
`C <= 3`.  Hence the residual fails for every `C <= 3`. -/

/-- A five-step solving plan of `TwoGoal8b.T` with the goal literal `x3 = 1` deleted. -/
def shortPlan : List (Action (Fin 8)) :=
  [⟨⟨3, false⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨7, true⟩⟩,
   ⟨⟨7, true⟩, ⟨5, true⟩⟩, ⟨⟨5, true⟩, ⟨3, true⟩⟩]

theorem shortPlan_solves : (restrictTask TwoGoal8b.T ⟨5, false⟩).Solves shortPlan := by
  decide

theorem shortPlan_reloc : relocCount shortPlan ≤ 5 := by
  decide

/-- Deleting `x3 = 1` leaves `x5 = 0`, which the initial state already satisfies. -/
theorem hasReloc_restrict_one : HasReloc (restrictTask TwoGoal8b.T ⟨3, true⟩) 0 := by
  refine ⟨[], Task.zero_plan_of_goal ?_, by simp [relocCount]⟩
  intro l hl
  have hmem : l = (⟨5, false⟩ : Lit (Fin 8)) := by
    simpa [TwoGoal8b.T, TwoGoal8b.goalL, restrictTask] using hl
  subst hmem
  rfl

/-- Deleting `x5 = 0` leaves `x3 = 1`, solved in five steps. -/
theorem hasReloc_restrict_two : HasReloc (restrictTask TwoGoal8b.T ⟨5, false⟩) 5 :=
  ⟨shortPlan, shortPlan_solves, shortPlan_reloc⟩

/-- No relocation budget below `36` solves `TwoGoal8b.T`. -/
theorem twoGoal8b_not_hasReloc {R : ℕ} (hR : R < 36) : ¬ HasReloc TwoGoal8b.T R := by
  refine not_hasReloc_of_lt_minLen TwoGoal8b.T twoGoal8b_triv ?_
  rw [TwoGoal8b.T_minLen]
  exact hR

/-- **The relocation residual `RelocGR C` is false for every `C <= 3`.** -/
theorem not_relocGR (C : ℕ) (hC : C ≤ 3) : ¬ RelocCore.RelocGR C := by
  intro h
  have hne : TwoGoal8b.T.goal.Nonempty :=
    ⟨⟨3, true⟩, by simp [TwoGoal8b.T, TwoGoal8b.goalL]⟩
  obtain ⟨l, hl, hstep⟩ := h 8 TwoGoal8b.T TwoGoal8b.T_solvable hne
  have hmem : l = (⟨3, true⟩ : Lit (Fin 8)) ∨ l = (⟨5, false⟩ : Lit (Fin 8)) := by
    simpa [TwoGoal8b.T, TwoGoal8b.goalL] using hl
  rcases hmem with rfl | rfl
  · have h0 := hstep 0 hasReloc_restrict_one
    exact twoGoal8b_not_hasReloc (R := 0 + C * 8) (by omega) h0
  · have h5 := hstep 5 hasReloc_restrict_two
    exact twoGoal8b_not_hasReloc (R := 5 + C * 8) (by omega) h5

/-- The refuted constants, in one statement: the relocation residual cannot be run with a
per-literal deletion increment of `3 n` or less, so `C >= 4` is needed in `RelocGR C`. -/
theorem relocGR_frontier : ∀ C : ℕ, C ≤ 3 → ¬ RelocCore.RelocGR C :=
  fun C hC => not_relocGR C hC

/-! ### 6. The records live in the collapsed class

Every certified exact-value task of the tree (Path6, Path7, Cert8b, EngCert9, Record52, TwoGoal8,
TwoGoal8b, Pn7, Grne2, Hole8) has no non-trivial self-reading action, so in each of them the
relocation currency *is* the length currency; the relocation data of the records therefore carry no
information that the length data do not.  Two instances, machine-checked: -/

theorem path6_triv : ∀ a ∈ Path6.T.acts, isRelocB a = false → a.pre = a.eff := by
  decide

/-- On the tree's flagship record, `HasReloc` is literally the length statement. -/
theorem path6_hasReloc_iff {R : ℕ} :
    HasReloc Path6.T R ↔ Path6.T.Solvable ∧ minLen Path6.T ≤ R :=
  hasReloc_iff Path6.T path6_triv

end M1Reloc

end Strips11

#print axioms Strips11.M1Reloc.step_eq_self_of_pre_eq_eff
#print axioms Strips11.M1Reloc.filter_valid_run
#print axioms Strips11.M1Reloc.minLen_le_relocCount
#print axioms Strips11.M1Reloc.minLen_le_of_hasReloc
#print axioms Strips11.M1Reloc.hasReloc_iff
#print axioms Strips11.M1Reloc.not_hasReloc_of_lt_minLen
#print axioms Strips11.M1Reloc.twoGoal8b_triv
#print axioms Strips11.M1Reloc.not_relocGoalSharp
#print axioms Strips11.M1Reloc.not_relocGoal_add
#print axioms Strips11.M1Reloc.not_minLen_le_n_mul_goal_add
#print axioms Strips11.M1Reloc.twoGoal8b_datum
#print axioms Strips11.M1Reloc.shortPlan_solves
#print axioms Strips11.M1Reloc.hasReloc_restrict_one
#print axioms Strips11.M1Reloc.hasReloc_restrict_two
#print axioms Strips11.M1Reloc.not_relocGR
#print axioms Strips11.M1Reloc.relocGR_frontier
#print axioms Strips11.M1Reloc.path6_triv
#print axioms Strips11.M1Reloc.path6_hasReloc_iff
