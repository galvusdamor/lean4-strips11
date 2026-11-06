/-
  THE COPY-CORE CLASS (swarm smw4rxx7z, member m2).

  Split the variables `S` and its complement, and suppose
    (h1) no copy action ENTERS `S`: `pre.var != eff.var` and `eff.var in S` imply `pre.var in S`;
    (h2) every FLIP writes inside `S`;
    (h3) a rank `rho < n` off `S`, strictly decreased by every copy action with both ends outside `S`.
  Then every solvable task satisfies

      minLen T + 1  <=  (2 n^2 + 1) * 2^|S| ,

  i.e. `minLen = O(n^2 * 2^|S|)`.

  WHY IT MATTERS: the ENGINE family is in the class.  Take `S` = its 5 hub variables and `rho(c_i) = L-i`:
  the 12 hub actions are copies inside `S`; the two emitters are copies FROM `S` outward, so (h1) and (h3)
  are vacuous for them (their precondition is in `S`); and the track actions strictly decrease `rho`.  So
  `minLen(engine at n) <= 32(2n^2+1) - 1` for EVERY `n` with no per-`n` computation -- the family that
  pins the excess constant 6 is inside an unconditional machine-checked polynomial class.

  The class is machine-checked INCOMPARABLE with copy-rank (`exTask_not_copyRank`), which is the tree's
  widest class and which fails on the engine (the literal cycle 6 -> 10 -> 6), so this is a new class.

  BOUNDARY: `Path6`, `Path7`, `Cert8b`, `Record52`, `SCC8` and the whole `P_n` family have FULL copy core
  (`= n`), so a counterexample must additionally be single-big-cycle with a full copy core.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bipolar
import Strips11.FlipRank

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Strips11
namespace CopyCore

open Strips11

variable {n : ℕ}

/-! ### The rank and its basic properties -/

/-- The literal rank of the class: literals of a core variable all sit at `2n`, literals of the
acyclic region at twice their variable rank. -/
def crk (S : Finset (Fin n)) (ρ : Fin n → ℕ) (l : Lit (Fin n)) : ℕ :=
  if l.var ∈ S then 2 * n else 2 * (ρ l.var)

/-- The rank never exceeds `2n`. -/
theorem crk_le {S : Finset (Fin n)} {ρ : Fin n → ℕ} (hρ : ∀ v, v ∉ S → ρ v < n)
    (l : Lit (Fin n)) : crk S ρ l ≤ 2 * n := by
  unfold crk
  by_cases h : l.var ∈ S
  · rw [if_pos h]
  · rw [if_neg h]
    have := hρ l.var h
    omega

theorem crk_core {S : Finset (Fin n)} {ρ : Fin n → ℕ} {l : Lit (Fin n)} (h : l.var ∈ S) :
    crk S ρ l = 2 * n := by
  unfold crk
  rw [if_pos h]

theorem crk_out {S : Finset (Fin n)} {ρ : Fin n → ℕ} {l : Lit (Fin n)} (h : l.var ∉ S) :
    crk S ρ l = 2 * (ρ l.var) := by
  unfold crk
  rw [if_neg h]

/-- The Bool test "this step writes outside the core". -/
def nSB (S : Finset (Fin n)) (a : Action (Fin n)) : Bool := decide (a.eff.var ∉ S)

theorem nSB_spec (S : Finset (Fin n)) (a : Action (Fin n)) :
    ((if nSB S a then 1 else 0 : ℕ)) = (if a.eff.var ∈ S then 0 else 1) := by
  unfold nSB
  by_cases h : a.eff.var ∈ S <;> simp [h]

/-! ### The potential decreases at every step -/

/-- **The step lemma.**  Every token-game step leaves the potential unchanged or decreases it, and
decreases it by at least one when the step writes outside the core. -/
theorem pot_step (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ v, v ∉ S → ρ v < n)
    (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S)
    (h2 : ∀ a ∈ T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S)
    (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S →
      ρ a.eff.var < ρ a.pre.var)
    {P P' : Cfg (Fin n)} {a : Action (Fin n)} (h : TGStep T P a P') :
    Witness.pot (crk S ρ) (2 * n) P' + (if a.eff.var ∈ S then 0 else 1)
      ≤ Witness.pot (crk S ρ) (2 * n) P := by
  cases h with
  | move ha hp hfree hP' =>
      subst hP'
      rcases hfree with hsame | hfree
      · -- a flip: it lives in the core, so the potential is unchanged
        have hcore : a.eff.var ∈ S := h2 a ha hsame
        have hpcore : a.pre.var ∈ S := by rw [hsame]; exact hcore
        have hfun : (P.clear a.pre.var).set a.eff
            = fun v => if v = a.eff.var then some a.eff.val else P v := by
          funext w
          by_cases hw : w = a.eff.var
          · rw [hw, Cfg.set_apply_same, if_pos rfl]
          · have hw' : w ≠ a.pre.var := by rw [hsame]; exact hw
            rw [Cfg.set_apply_of_ne _ _ hw, Cfg.clear_apply_of_ne _ hw', if_neg hw]
        have hu := Witness.pot_update (crk S ρ) (2 * n) P a.eff.var (some a.eff.val)
        have hpv : P a.eff.var = some a.pre.val := by rw [← hsame]; exact hp
        simp only [hpv] at hu
        have hl : (⟨a.eff.var, a.pre.val⟩ : Lit (Fin n)) = a.pre := by
          show (⟨a.eff.var, a.pre.val⟩ : Lit (Fin n)) = ⟨a.pre.var, a.pre.val⟩
          rw [hsame.symm]
        rw [hl] at hu
        rw [crk_core hpcore, crk_core hcore] at hu
        rw [hfun, if_pos hcore]
        simp only [Nat.add_zero]
        omega
      · -- a copy: the rank strictly decreases
        have hne : a.pre.var ≠ a.eff.var := by
          intro hh
          have hsome : P a.eff.var = some a.pre.val := by rw [← hh]; exact hp
          rw [hfree] at hsome
          exact absurd hsome (by simp)
        -- step 1: clearing the precondition variable
        have hu1 := Witness.pot_update (crk S ρ) (2 * n) P a.pre.var (none : Option Bool)
        simp only [hp] at hu1
        -- step 2: filling the free effect variable
        have hu2 := Witness.pot_update (crk S ρ) (2 * n) (P.clear a.pre.var) a.eff.var
          (some a.eff.val)
        have hfe : P.clear a.pre.var a.eff.var = none := by
          rw [Cfg.clear_apply_of_ne _ (Ne.symm hne)]
          exact hfree
        simp only [hfe] at hu2
        -- the two together: pot P' + crk a.pre = pot P + crk a.eff
        have hkey : Witness.pot (crk S ρ) (2 * n) ((P.clear a.pre.var).set a.eff)
            + crk S ρ a.pre
            = Witness.pot (crk S ρ) (2 * n) P + crk S ρ a.eff := by
          have e1 : Witness.pot (crk S ρ) (2 * n) (P.clear a.pre.var) + crk S ρ a.pre
              = Witness.pot (crk S ρ) (2 * n) P + 2 * n := by
            have := hu1
            rwa [show (⟨a.pre.var, a.pre.val⟩ : Lit (Fin n)) = a.pre from by cases a; rfl]
              at this
          have e2 : Witness.pot (crk S ρ) (2 * n) ((P.clear a.pre.var).set a.eff) + 2 * n
              = Witness.pot (crk S ρ) (2 * n) (P.clear a.pre.var) + crk S ρ a.eff := hu2
          omega
        by_cases hcs : a.eff.var ∈ S
        · -- writing into the core from inside it
          have hps : a.pre.var ∈ S := h1 a ha hne hcs
          rw [crk_core hps, crk_core hcs] at hkey
          rw [if_pos hcs]
          simp only [Nat.add_zero]
          omega
        · -- writing outside the core: the rank strictly drops
          have hle : crk S ρ a.eff + 1 ≤ crk S ρ a.pre := by
            by_cases hps : a.pre.var ∈ S
            · rw [crk_out hcs, crk_core hps]
              have := hρ a.eff.var hcs
              omega
            · rw [crk_out hcs, crk_out hps]
              have := h3 a ha hne hcs hps
              omega
          rw [if_neg hcs]
          omega
  | split ha hp hfree hP' =>
      subst hP'
      change Witness.pot (crk S ρ) (2 * n)
          (fun v => if v = a.eff.var then some a.eff.val else P v)
          + (if a.eff.var ∈ S then 0 else 1) ≤ Witness.pot (crk S ρ) (2 * n) P
      have hu : Witness.pot (crk S ρ) (2 * n)
            (fun v => if v = a.eff.var then some a.eff.val else P v) + 2 * n
          = Witness.pot (crk S ρ) (2 * n) P
            + crk S ρ (⟨a.eff.var, a.eff.val⟩ : Lit (Fin n)) := by
        have h := Witness.pot_update (crk S ρ) (2 * n) P a.eff.var (some a.eff.val)
        simpa only [hfree] using h
      by_cases hcs : a.eff.var ∈ S
      · rw [crk_core hcs] at hu
        rw [if_pos hcs]
        simp only [Nat.add_zero]
        omega
      · rw [crk_out hcs] at hu
        rw [if_neg hcs]
        have hb := hρ a.eff.var hcs
        omega

/-! ### The potential along a run -/

/-- **The run lemma.**  Along a run, the potential drops by at least one per step that writes
outside the core. -/
theorem tgRun_pot (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ v, v ∉ S → ρ v < n)
    (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S)
    (h2 : ∀ a ∈ T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S)
    (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S →
      ρ a.eff.var < ρ a.pre.var)
    {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))} (hrun : TGRun T P π Pf) :
    Witness.pot (crk S ρ) (2 * n) Pf + π.countP (nSB S)
      ≤ Witness.pot (crk S ρ) (2 * n) P := by
  induction hrun with
  | nil P => simp
  | @cons P P' Pf a π hstep hrest ih =>
      have hs := pot_step T S ρ hρ h1 h2 h3 hstep
      have hc : ((if nSB S a then 1 else 0 : ℕ)) = (if a.eff.var ∈ S then 0 else 1) :=
        nSB_spec S a
      rw [List.countP_cons, hc]
      omega

/-! ### Counting: how the length follows from the number of non-core writes -/

/-- Filtering with pointwise-equal Boolean predicates gives equally long lists. -/
theorem filter_len_congr {α : Type*} {p q : α → Bool} (h : ∀ a, p a = q a) :
    ∀ (l : List α), (l.filter p).length = (l.filter q).length
  | [] => rfl
  | a :: t => by
      rw [List.filter_cons, List.filter_cons, h a]
      cases q a <;> simp [filter_len_congr h t]

/-- The number of non-core writes, as a filter count. -/
theorem countP_eq_filter_length (S : Finset (Fin n)) (π : List (Action (Fin n))) :
    π.countP (nSB S) = (π.filter (fun a => a.eff.var ∉ S)).length := by
  rw [List.countP_eq_length_filter]
  exact filter_len_congr (fun a => by by_cases h : a.eff.var ∈ S <;> simp [nSB, h]) π

/-- The `univ \ S`-filter is the same list as the `∉ S`-filter. -/
theorem filter_sdiff (S : Finset (Fin n)) (π : List (Action (Fin n))) :
    π.filter (fun a => a.eff.var ∈ (Finset.univ \ S))
      = π.filter (fun a => a.eff.var ∉ S) := by
  congr 1
  funext a
  by_cases h : a.eff.var ∈ S <;> simp [h]

/-! ### The class theorem -/

/-- **THE COPY-CORE CLASS.**  If the variables split into a core `S` and an acyclic region with
(1) no copy action enters the core from outside, (2) every flip lives in the core, (3) copies
inside the region strictly decrease a rank `ρ < n`, then every solvable task has a plan of length
at most `(2 n^2 + 1) * 2 ^ |S| - 1`. -/
theorem exists_plan_length_le_of_copyCore (T : Task (Fin n)) (S : Finset (Fin n))
    (ρ : Fin n → ℕ)
    (hρ : ∀ v, v ∉ S → ρ v < n)
    (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S)
    (h2 : ∀ a ∈ T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S)
    (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S →
      ρ a.eff.var < ρ a.pre.var)
    (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length + 1 ≤ (2 * n ^ 2 + 1) * 2 ^ S.card := by
  classical
  -- a shortest plan
  obtain ⟨π₀, hπ₀, hlen₀⟩ := Witness.minLen_spec hT
  obtain ⟨hv, hgoal⟩ := hπ₀
  have hPg : (goalCfg T).agrees (run T.init π₀) := goalCfg_agrees hgoal
  obtain ⟨hrun₀, hagree₀⟩ := tgRun_regressAll T π₀ T.init (goalCfg T) hv hPg
  -- the token-game run on the regressed action list
  obtain ⟨P₀, π₁, hrun, hagree, hshort⟩ :
      ∃ P₀ π₁, TGRun T P₀ π₁ (goalCfg T) ∧ P₀.agrees T.init ∧ π₁.length ≤ π₀.length :=
    ⟨(regressAll (goalCfg T) π₀).1, (regressAll (goalCfg T) π₀).2, hrun₀, hagree₀,
      regressAll_snd_length (Pg := goalCfg T) (π := π₀)⟩
  have hsol₁ : T.Solves π₁ :=
    solves_of_tgRun hagree hrun (isGoal_goalCfg T (Task.goal_consistent hgoal))
  have hlen₁ : π₁.length = Witness.minLen T := by
    have hle := Witness.minLen_le hsol₁
    omega
  -- (i) the number of non-core writes is at most 2n^2
  have hpot := tgRun_pot T S ρ hρ h1 h2 h3 hrun
  have hP0 : Witness.pot (crk S ρ) (2 * n) P₀ ≤ n * (2 * n) :=
    Witness.pot_le _ _ (fun l => crk_le hρ l) P₀
  have hN : π₁.countP (nSB S) ≤ n * (2 * n) := by
    have hnonneg : 0 ≤ Witness.pot (crk S ρ) (2 * n) (goalCfg T) := Nat.zero_le _
    omega
  -- (ii) the counting lemma with U = V \ S, B = S
  have hinj := Bip.distinct_of_shortest hsol₁ hlen₁
  have hU : ∀ a ∈ π₁, a.eff.var ∈ (Finset.univ \ S) ∪ S := by
    intro a _
    simp
  have hcount := Bip.count_aux (Finset.univ \ S) S (π₁.countP (nSB S)) T.init π₁ hU
    (by rw [filter_sdiff, ← countP_eq_filter_length])
    hinj
  -- arithmetic
  refine ⟨π₁, hsol₁, ?_⟩
  have hmono : (π₁.countP (nSB S) + 1) * 2 ^ S.card ≤ (n * (2 * n) + 1) * 2 ^ S.card :=
    Nat.mul_le_mul_right _ (by omega)
  have hkey : n * (2 * n) + 1 = 2 * n ^ 2 + 1 := by ring
  rw [hkey] at hmono
  omega

/-- **Headline, `minLen` form.** -/
theorem minLen_le_of_copyCore (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ v, v ∉ S → ρ v < n)
    (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S)
    (h2 : ∀ a ∈ T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S)
    (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S →
      ρ a.eff.var < ρ a.pre.var)
    (hT : T.Solvable) :
    Witness.minLen T + 1 ≤ (2 * n ^ 2 + 1) * 2 ^ S.card := by
  obtain ⟨π, hπ, hlen⟩ := exists_plan_length_le_of_copyCore T S ρ hρ h1 h2 h3 hT
  have h := Witness.minLen_le hπ
  omega

/-- **Specialisation to the empty core.**  With `S = ∅` the hypotheses say that the copy actions of
the task strictly decrease a variable rank, which is the copy-rank condition on variables. -/
theorem exists_plan_length_le_of_varRank (T : Task (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ v, ρ v < n)
    (h3 : ∀ a ∈ T.acts, ρ a.eff.var < ρ a.pre.var)
    (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length + 1 ≤ 2 * n ^ 2 + 1 := by
  obtain ⟨π, hπ, hlen⟩ :=
    exists_plan_length_le_of_copyCore T ∅ ρ (fun v _ => hρ v)
      (fun a _ _ hc => absurd hc (by simp))
      (fun a ha hfl => absurd (h3 a ha) (by
        have hh : a.eff.var = a.pre.var := hfl.symm
        rw [hh]; exact lt_irrefl _))
      (fun a ha _ _ _ => h3 a ha) hT
  refine ⟨π, hπ, ?_⟩
  simpa using hlen

/-- **Degree form.**  `minLen` is quadratic whenever the copy core has size at most `log2 n`. -/
theorem minLen_le_cubic_of_core (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ v, v ∉ S → ρ v < n)
    (h1 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ S → a.pre.var ∈ S)
    (h2 : ∀ a ∈ T.acts, a.pre.var = a.eff.var → a.eff.var ∈ S)
    (h3 : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → a.eff.var ∉ S → a.pre.var ∉ S →
      ρ a.eff.var < ρ a.pre.var)
    (hcard : 2 ^ S.card ≤ n + 1) (hT : T.Solvable) :
    Witness.minLen T + 1 ≤ (2 * n ^ 2 + 1) * (n + 1) := by
  have h := minLen_le_of_copyCore T S ρ hρ h1 h2 h3 hT
  calc Witness.minLen T + 1 ≤ (2 * n ^ 2 + 1) * 2 ^ S.card := h
    _ ≤ (2 * n ^ 2 + 1) * (n + 1) := Nat.mul_le_mul_left _ hcard

#print axioms exists_plan_length_le_of_copyCore
#print axioms minLen_le_of_copyCore
#print axioms exists_plan_length_le_of_varRank
#print axioms minLen_le_cubic_of_core


/-! ### Non-vacuity and strict incomparability with the copy-rank class

  `exTask` is a three-variable task: a two-cycle of copy actions inside the core `{0,1}` and a
  one-way copy out of the core into the region variable `2`.  It is solvable, it satisfies the
  three hypotheses with `S = {0,1}` and `ρ = 0`, and it is **not** in the tree's copy-rank class
  (`FlipRank.exists_plan_length_le_of_copyRank`): the copy digraph has the literal-level cycle
  `0 → 1 → 0`, so no literal rank can decrease along both copy actions.  So the copy-core class is
  non-vacuous and not contained in the widest existing unconditional class. -/

/-- A two-cycle inside the core plus a one-way copy out of it. -/
def exTask : Task (Fin 3) where
  init := fun v => v = 0
  goal := {(⟨2, true⟩ : Lit (Fin 3))}
  acts := [(⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 3)),
           ⟨⟨1, true⟩, ⟨0, true⟩⟩,
           ⟨⟨1, true⟩, ⟨2, true⟩⟩].toFinset

theorem exTask_acts : exTask.acts
    = [(⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 3)),
       ⟨⟨1, true⟩, ⟨0, true⟩⟩,
       ⟨⟨1, true⟩, ⟨2, true⟩⟩].toFinset := rfl

/-- The explicit two-step plan `x0 → x1 → x2` solves it. -/
theorem exTask_solves :
    exTask.Solves [(⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 3)), ⟨⟨1, true⟩, ⟨2, true⟩⟩] := by
  decide

theorem exTask_solvable : exTask.Solvable := ⟨_, exTask_solves⟩

/-- The class hypotheses hold with core `{0, 1}` and the constant rank `0`. -/
theorem exTask_core : ∀ a ∈ exTask.acts, a.pre.var ≠ a.eff.var → a.eff.var ∈ ({0, 1} : Finset (Fin 3))
    → a.pre.var ∈ ({0, 1} : Finset (Fin 3)) := by decide

theorem exTask_flips : ∀ a ∈ exTask.acts, a.pre.var = a.eff.var → a.eff.var ∈ ({0, 1} : Finset (Fin 3)) := by
  decide

theorem exTask_rank : ∀ a ∈ exTask.acts, a.pre.var ≠ a.eff.var →
    a.eff.var ∉ ({0, 1} : Finset (Fin 3)) → a.pre.var ∉ ({0, 1} : Finset (Fin 3)) →
    (fun _ => 0 : Fin 3 → ℕ) a.eff.var < (fun _ => 0 : Fin 3 → ℕ) a.pre.var := by
  decide

/-- **The class applies to a task that is NOT in the copy-rank class.** -/
theorem exTask_bound :
    Witness.minLen exTask + 1
      ≤ (2 * 3 ^ 2 + 1) * 2 ^ ({0, 1} : Finset (Fin 3)).card :=
  minLen_le_of_copyCore exTask _ (fun _ => 0)
    (fun v _ => by simp)
    exTask_core exTask_flips exTask_rank exTask_solvable

/-- `exTask` is not in the copy-rank class of `FlipRank.lean`. -/
theorem exTask_not_copyRank :
    ¬ ∃ rk : Lit (Fin 3) → ℕ, ∀ a ∈ exTask.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre := by
  rintro ⟨rk, h⟩
  have h1 : rk (⟨1, true⟩ : Lit (Fin 3)) < rk ⟨0, true⟩ := by
    refine h ⟨⟨0, true⟩, ⟨1, true⟩⟩ ?_ ?_ <;> simp [exTask]
  have h2 : rk (⟨0, true⟩ : Lit (Fin 3)) < rk ⟨1, true⟩ := by
    refine h ⟨⟨1, true⟩, ⟨0, true⟩⟩ ?_ ?_ <;> simp [exTask]
  omega

#print axioms exTask_bound
#print axioms exTask_not_copyRank

end CopyCore
end Strips11
