/-
  A POLYNOMIAL BOUND FOR A CLASS WITH A CYCLIC DEPENDENCY GRAPH:
  UNIPOLAR VARIABLES OUTSIDE AN ACYCLIC CORE.

  `Dep T u v` holds when some action reads `u` and writes `v` (the read->write digraph `D`).  Fix a
  set `U` of variables.  The class is

    (i)  every `v in U` is UNIPOLAR: every action writing `v` writes the same value
         (`Bip.Unipolar T v`), so a shortest plan writes `v` at most once;
    (ii) the read->write digraph of the CORE task -- the actions whose guard and effect both lie
         outside `U` -- is acyclic (`ACap.AcyclicD`).

  `D` itself need NOT be acyclic: every cycle of `D` may pass through `U`.  The rank

    rho v = 0                              if v in U
    rho v = 1 + #(core ancestors of v)     otherwise

  strictly increases from guard to effect for every action whose EFFECT lies outside `U`, which is
  all the `ACap` chain argument needs on a stretch that writes only outside `U`.  Splitting a
  shortest plan at its (at most `|U|`) `U`-writes gives

    minLen T <= (|U| + 1) * sum_{v not in U} rho v + |U|.

  Stated first in terms of the rank sum, then bounded explicitly: `O(n^3)` in general, `O(n^2)` as
  soon as `|U| <= 1`, i.e. when every dependency cycle passes through ONE unipolar variable.  The
  `U = empty` case recovers the shape of `ACap`'s acyclic cap; for `|U| >= 1` the only previous
  bound available on this class was `Bip`'s exponential `(|U|+1) * 2^|U^c|`.

  No `sorry`; standard axioms only.
-/
import Strips11.ACap
import Strips11.Bipolar

namespace Strips11
namespace CoreRank

open Strips11.ACap

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §0  Transport of validity -/

/-- Validity only depends on the action set. -/
theorem valid_mono_acts {T T' : Task (Fin n)} (h : T'.acts ⊆ T.acts) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T'.Valid s π → T.Valid s π := by
  intro s π
  induction π generalizing s with
  | nil => intro _; trivial
  | cons a t ih =>
      intro hv
      obtain ⟨ha, hpre, hrest⟩ := hv
      exact ⟨h ha, hpre, ih hrest⟩

/-! ### §1  The B-set, the two restricted tasks, and the rank -/

/-- The variables outside `U`. -/
noncomputable def Bset (U : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ U

theorem mem_Bset {U : Finset (Fin n)} {v : Fin n} : v ∈ Bset U ↔ v ∉ U := by
  classical simp [Bset]

/-- The core task: guards and effects both outside `U`. -/
noncomputable def coreTask (T : Task (Fin n)) (U : Finset (Fin n)) : Task (Fin n) where
  init := T.init
  goal := T.goal
  acts := T.acts.filter (fun a => a.eff.var ∉ U ∧ a.pre.var ∉ U)

/-- The task with all actions whose effect lies outside `U` (these may still read `U`). -/
noncomputable def brTask (T : Task (Fin n)) (U : Finset (Fin n)) : Task (Fin n) where
  init := T.init
  goal := T.goal
  acts := T.acts.filter (fun a => a.eff.var ∉ U)

theorem mem_coreTask {T : Task (Fin n)} {U : Finset (Fin n)} {a : Action (Fin n)} :
    a ∈ (coreTask T U).acts ↔ a ∈ T.acts ∧ a.eff.var ∉ U ∧ a.pre.var ∉ U := by
  classical simp [coreTask]

theorem mem_brTask {T : Task (Fin n)} {U : Finset (Fin n)} {a : Action (Fin n)} :
    a ∈ (brTask T U).acts ↔ a ∈ T.acts ∧ a.eff.var ∉ U := by
  classical simp [brTask]

theorem brTask_acts_subset {T : Task (Fin n)} {U : Finset (Fin n)} :
    (brTask T U).acts ⊆ T.acts := by
  intro a ha
  exact (mem_brTask.mp ha).1

/-- The rank of the class: `0` on `U`, `1 + ancestor count in the core` outside. -/
noncomputable def rho (T : Task (Fin n)) (U : Finset (Fin n)) (v : Fin n) : ℕ :=
  if v ∈ U then 0 else 1 + rhoStar (coreTask T U) v

theorem rho_mem {T : Task (Fin n)} {U : Finset (Fin n)} {v : Fin n} (h : v ∈ U) :
    rho T U v = 0 := by
  classical simp [rho, h]

theorem rho_not_mem {T : Task (Fin n)} {U : Finset (Fin n)} {v : Fin n} (h : v ∉ U) :
    rho T U v = 1 + rhoStar (coreTask T U) v := by
  classical simp [rho, h]

theorem rhoStar_lt {T : Task (Fin n)} {U : Finset (Fin n)}
    (hac : AcyclicD (coreTask T U)) {a : Action (Fin n)}
    (ha : a ∈ T.acts) (heff : a.eff.var ∉ U) (hpre : a.pre.var ∉ U) :
    rhoStar (coreTask T U) a.pre.var < rhoStar (coreTask T U) a.eff.var :=
  rhoStar_ranked hac a (mem_coreTask.mpr ⟨ha, heff, hpre⟩)

/-- **The rank certificate for the `U`-free task.** -/
theorem ranked_brTask {T : Task (Fin n)} {U : Finset (Fin n)}
    (hac : AcyclicD (coreTask T U)) : Ranked (brTask T U) (rho T U) := by
  intro a ha
  rw [mem_brTask] at ha
  obtain ⟨haT, heff⟩ := ha
  by_cases hpre : a.pre.var ∈ U
  · rw [rho_mem hpre, rho_not_mem heff]
    omega
  · rw [rho_not_mem hpre, rho_not_mem heff]
    have h := rhoStar_lt hac haT heff hpre
    omega

/-- Validity transports into the `U`-free task when no step writes `U`. -/
theorem valid_brTask_of {T : Task (Fin n)} {U : Finset (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))},
      T.Valid s π → (∀ a ∈ π, a.eff.var ∉ U) → (brTask T U).Valid s π := by
  intro s π
  induction π generalizing s with
  | nil => intro _ _; trivial
  | cons a t ih =>
      intro hv hW
      obtain ⟨hact, hpre, hrest⟩ := hv
      have ha : a ∈ (brTask T U).acts := mem_brTask.mpr ⟨hact, hW a (by simp)⟩
      exact ⟨ha, hpre, ih hrest (fun b hb => hW b (by simp [hb]))⟩

/-- **The `ACap` bound for any task with the `U`-free action set.** -/
theorem minLen_le_sum_rho_acts {T' : Task (Fin n)} {T : Task (Fin n)} {U : Finset (Fin n)}
    (hacts : T'.acts = (brTask T U).acts) (hac : AcyclicD (coreTask T U))
    (hsol : T'.Solvable) :
    Witness.minLen T' ≤ ∑ v ∈ Bset U, rho T U v := by
  have hrank : Ranked T' (rho T U) := fun a ha => ranked_brTask hac a (hacts ▸ ha)
  have h1 := minLen_le_sum_rank T' hsol hrank
  refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro v hv
    rw [mem_effVars] at hv
    obtain ⟨a, ha, hav⟩ := hv
    have ha' : a ∈ (brTask T U).acts := hacts ▸ ha
    rw [mem_brTask] at ha'
    rw [mem_Bset, ← hav]
    exact ha'.2
  · intro v _ _; exact Nat.zero_le _

/-- The `U`-free bound in the `U`-write-free case. -/
theorem minLen_le_sum_rho_br {T : Task (Fin n)} {U : Finset (Fin n)}
    (hac : AcyclicD (coreTask T U)) (hsol : (brTask T U).Solvable) :
    Witness.minLen (brTask T U) ≤ ∑ v ∈ Bset U, rho T U v :=
  minLen_le_sum_rho_acts rfl hac hsol

/-! ### §2  Shifting the initial state -/

/-- The task with a shifted initial state. -/
noncomputable def shiftT (T : Task (Fin n)) (s : State (Fin n)) : Task (Fin n) := { T with init := s }

theorem shiftT_acts {T : Task (Fin n)} (s : State (Fin n)) : (shiftT T s).acts = T.acts := rfl

theorem shiftT_goal {T : Task (Fin n)} (s : State (Fin n)) : (shiftT T s).goal = T.goal := rfl

theorem shiftT_init {T : Task (Fin n)} (s : State (Fin n)) : (shiftT T s).init = s := rfl

theorem shiftT_acts_sub {T : Task (Fin n)} (s : State (Fin n)) :
    (shiftT T s).acts ⊆ T.acts := by rw [shiftT_acts]

theorem shiftT_acts_sup {T : Task (Fin n)} (s : State (Fin n)) :
    T.acts ⊆ (shiftT T s).acts := by rw [shiftT_acts]

theorem shiftT_valid {T : Task (Fin n)} {s t : State (Fin n)} {π : List (Action (Fin n))} :
    (shiftT T s).Valid t π ↔ T.Valid t π :=
  ⟨valid_mono_acts (shiftT_acts_sub s), valid_mono_acts (shiftT_acts_sup s)⟩

/-- Solving from a specified state. -/
def SolvesFrom (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) : Prop :=
  T.Valid s π ∧ ∀ l ∈ T.goal, (run s π).Sat l

theorem solvesFrom_iff {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} :
    SolvesFrom T s π ↔ (shiftT T s).Solves π := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨shiftT_valid.mpr h1, fun l hl => h2 l hl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨shiftT_valid.mp h1, fun l hl => h2 l hl⟩

/-- Every solvable task is solvable from every state for its own goal (trivially: by its plan). -/
theorem minLen_shift_mono {T T' : Task (Fin n)} (s : State (Fin n))
    (hacts : T'.acts ⊆ T.acts) (hgoal : T'.goal = T.goal)
    (hs : (shiftT T' s).Solvable) :
    Witness.minLen (shiftT T s) ≤ Witness.minLen (shiftT T' s) := by
  obtain ⟨σ, hσ, hlen⟩ := Witness.minLen_spec hs
  have hvalT' : T'.Valid s σ := shiftT_valid.mp hσ.1
  have hσ' : (shiftT T s).Solves σ := by
    refine ⟨shiftT_valid.mpr (valid_mono_acts hacts hvalT'), ?_⟩
    intro l hl
    have h1 : l ∈ T.goal := by rw [shiftT_goal] at hl; exact hl
    have h2 : l ∈ T'.goal := by rw [hgoal]; exact h1
    exact hσ.2 l (by rw [shiftT_goal]; exact h2)
  have := Witness.minLen_le hσ'
  omega

theorem shiftT_solvable_mono {T T' : Task (Fin n)} {s : State (Fin n)}
    (hacts : T'.acts ⊆ T.acts) (hgoal : T'.goal = T.goal)
    (hs : (shiftT T' s).Solvable) : (shiftT T s).Solvable := by
  obtain ⟨σ, hσ⟩ := hs
  refine ⟨σ, shiftT_valid.mpr (valid_mono_acts hacts (shiftT_valid.mp hσ.1)), ?_⟩
  intro l hl
  have h1 : l ∈ T.goal := by rw [shiftT_goal] at hl; exact hl
  have h2 : l ∈ T'.goal := by rw [hgoal]; exact h1
  exact hσ.2 l (by rw [shiftT_goal]; exact h2)

/-! ### §3  The prefix and suffix tasks -/

/-- The prefix task: reach exactly the state `t`, using the `U`-free actions. -/
noncomputable def preT (T : Task (Fin n)) (U : Finset (Fin n)) (s t : State (Fin n)) :
    Task (Fin n) :=
  { brTask T U with init := s, goal := Finset.univ.image (fun v => (⟨v, t v⟩ : Lit (Fin n))) }

theorem preT_acts {T : Task (Fin n)} {U : Finset (Fin n)} {s t : State (Fin n)} :
    (preT T U s t).acts = (brTask T U).acts := rfl

theorem preT_init {T : Task (Fin n)} {U : Finset (Fin n)} {s t : State (Fin n)} :
    (preT T U s t).init = s := rfl

theorem preT_acts_sub {T : Task (Fin n)} {U : Finset (Fin n)} {s t : State (Fin n)} :
    (preT T U s t).acts ⊆ (brTask T U).acts := by rw [preT_acts]

theorem preT_acts_sup {T : Task (Fin n)} {U : Finset (Fin n)} {s t : State (Fin n)} :
    (brTask T U).acts ⊆ (preT T U s t).acts := by rw [preT_acts]

theorem preT_valid {T : Task (Fin n)} {U : Finset (Fin n)} {s t u : State (Fin n)}
    {π : List (Action (Fin n))} : (preT T U s t).Valid u π ↔ (brTask T U).Valid u π :=
  ⟨valid_mono_acts preT_acts_sub, valid_mono_acts preT_acts_sup⟩

/-- A plan that solves the prefix task ends exactly at `t`. -/
theorem run_eq_of_preT_solves {T : Task (Fin n)} {U : Finset (Fin n)} {s t : State (Fin n)}
    {π : List (Action (Fin n))} (h : (preT T U s t).Solves π) : run s π = t := by
  funext v
  have hg : (⟨v, t v⟩ : Lit (Fin n)) ∈ (preT T U s t).goal :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have hv := h.2 _ hg
  rw [preT_init] at hv
  exact hv

/-! ### §4  The first stretch of a shortest plan is shortest for its own endpoint -/

theorem prefix_le {T : Task (Fin n)} {U : Finset (Fin n)} (hac : AcyclicD (coreTask T U))
    {s : State (Fin n)} {π₁ : List (Action (Fin n))} {c : Action (Fin n)}
    {π₂ : List (Action (Fin n))}
    (hsolves : SolvesFrom T s (π₁ ++ c :: π₂))
    (hshort : (π₁ ++ c :: π₂).length = Witness.minLen (shiftT T s))
    (hWB1 : ∀ a ∈ π₁, a.eff.var ∉ U) :
    π₁.length ≤ ∑ v ∈ Bset U, rho T U v := by
  set s1 : State (Fin n) := run s π₁ with hs1
  have hval1 : T.Valid s π₁ := ((Bounds.valid_append T s π₁ (c :: π₂)).mp hsolves.1).1
  have hbr1 : (brTask T U).Valid s π₁ := valid_brTask_of hval1 hWB1
  have hbr1' : (preT T U s s1).Valid s π₁ := preT_valid.mpr hbr1
  have hgoal1 : ∀ l ∈ (preT T U s s1).goal, (run s π₁).Sat l := by
    intro l hl
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hl
    rw [← hv]
  have hsolv : (preT T U s s1).Solvable := ⟨π₁, hbr1', hgoal1⟩
  have hub : Witness.minLen (preT T U s s1) ≤ π₁.length :=
    Witness.minLen_le ⟨hbr1', hgoal1⟩
  have hlb : π₁.length ≤ Witness.minLen (preT T U s s1) := by
    by_contra hcon
    have hlt : Witness.minLen (preT T U s s1) < π₁.length := by omega
    obtain ⟨τ, hτ, hlenτ⟩ := Witness.minLen_spec hsolv
    have hrunτ : run s τ = s1 := run_eq_of_preT_solves hτ
    have hvalτ : T.Valid s τ := valid_mono_acts brTask_acts_subset (preT_valid.mp hτ.1)
    have hvalc : T.Valid (run s π₁) (c :: π₂) :=
      ((Bounds.valid_append T s π₁ (c :: π₂)).mp hsolves.1).2
    have hval' : T.Valid s (τ ++ c :: π₂) := by
      rw [Bounds.valid_append]
      exact ⟨hvalτ, by rw [hrunτ]; rw [hs1]; exact hvalc⟩
    have hrun' : run s (τ ++ c :: π₂) = run s (π₁ ++ c :: π₂) := by
      rw [Bounds.run_append, Bounds.run_append, hrunτ, hs1]
    have hS : SolvesFrom T s (τ ++ c :: π₂) := by
      refine ⟨hval', ?_⟩
      intro l hl
      rw [hrun']
      exact hsolves.2 l hl
    have hsolves' : (shiftT T s).Solves (τ ++ c :: π₂) := solvesFrom_iff.mp hS
    have hmin := Witness.minLen_le hsolves'
    rw [← hshort] at hmin
    simp at hmin
    omega
  calc π₁.length = Witness.minLen (preT T U s s1) := le_antisymm hlb hub
    _ ≤ ∑ v ∈ Bset U, rho T U v := minLen_le_sum_rho_acts preT_acts hac hsolv

/-- **The suffix after the first `U`-write is shortest from the state just after it.** -/
theorem suffix_short {T : Task (Fin n)} {s : State (Fin n)} {π₁ : List (Action (Fin n))}
    {c : Action (Fin n)} {π₂ : List (Action (Fin n))}
    (hsolves : SolvesFrom T s (π₁ ++ c :: π₂))
    (hshort : (π₁ ++ c :: π₂).length = Witness.minLen (shiftT T s)) :
    π₂.length = Witness.minLen (shiftT T (run s (π₁ ++ [c]))) := by
  have hsplit : π₁ ++ c :: π₂ = (π₁ ++ [c]) ++ π₂ := by simp
  have hval1 : T.Valid s (π₁ ++ c :: π₂) := hsolves.1
  rw [hsplit, Bounds.valid_append] at hval1
  have hv2 : T.Valid (run s (π₁ ++ [c])) π₂ := hval1.2
  have hg2 : ∀ l ∈ T.goal, (run (run s (π₁ ++ [c])) π₂).Sat l := by
    intro l hl
    have h1 := hsolves.2 l hl
    rw [hsplit, Bounds.run_append] at h1
    exact h1
  have hS2 : SolvesFrom T (run s (π₁ ++ [c])) π₂ := ⟨hv2, hg2⟩
  have hs2solv : (shiftT T (run s (π₁ ++ [c]))).Solvable := ⟨π₂, solvesFrom_iff.mp hS2⟩
  refine le_antisymm ?_ (Witness.minLen_le (solvesFrom_iff.mp hS2))
  by_contra hcon
  have hlt : Witness.minLen (shiftT T (run s (π₁ ++ [c]))) < π₂.length := by omega
  obtain ⟨τ, hτ, hlenτ⟩ := Witness.minLen_spec hs2solv
  have hvalτ : T.Valid (run s (π₁ ++ [c])) τ := shiftT_valid.mp hτ.1
  have hval'' : T.Valid s ((π₁ ++ [c]) ++ τ) := by
    rw [Bounds.valid_append]
    exact ⟨hval1.1, hvalτ⟩
  have hS'' : SolvesFrom T s ((π₁ ++ [c]) ++ τ) := by
    refine ⟨hval'', ?_⟩
    intro l hl
    have hτg : (run (run s (π₁ ++ [c])) τ).Sat l := hτ.2 l (by rw [shiftT_goal]; exact hl)
    rw [Bounds.run_append]
    exact hτg
  have hmin := Witness.minLen_le (solvesFrom_iff.mp hS'')
  rw [← hshort] at hmin
  simp only [List.length_append, List.length_cons, List.length_nil] at hmin
  have h1 : τ.length < π₂.length := by rw [hlenτ]; omega
  omega

/-! ### §5  The main counting induction -/

theorem main_aux (T : Task (Fin n)) (U : Finset (Fin n)) (hac : AcyclicD (coreTask T U)) :
    ∀ (j : ℕ) (s : State (Fin n)) (π : List (Action (Fin n))),
      SolvesFrom T s π → π.length = Witness.minLen (shiftT T s) →
      (π.filter (fun a => a.eff.var ∈ U)).length ≤ j →
      π.length ≤ (j + 1) * (∑ v ∈ Bset U, rho T U v) + j := by
  intro j
  induction j with
  | zero =>
      intro s π hS hshort hcnt
      have hempty : π.filter (fun a => a.eff.var ∈ U) = [] := by
        rw [← List.length_eq_zero_iff]; omega
      have hWB : ∀ a ∈ π, a.eff.var ∉ U := by
        intro a ha
        have hh := (List.filter_eq_nil_iff.mp hempty) a ha
        simpa using hh
      have hbr : (brTask T U).Valid s π := valid_brTask_of hS.1 hWB
      have hsolv' : (shiftT (brTask T U) s).Solvable :=
        ⟨π, shiftT_valid.mpr hbr, fun l hl => hS.2 l hl⟩
      have h1 : Witness.minLen (shiftT T s) ≤ Witness.minLen (shiftT (brTask T U) s) :=
        minLen_shift_mono s brTask_acts_subset rfl hsolv'
      have h2 : Witness.minLen (shiftT (brTask T U) s) ≤ ∑ v ∈ Bset U, rho T U v :=
        minLen_le_sum_rho_acts (T' := shiftT (brTask T U) s) rfl hac hsolv'
      omega
  | succ j ih =>
      intro s π hS hshort hcnt
      by_cases hnil : π.filter (fun a => a.eff.var ∈ U) = []
      · have hWB : ∀ a ∈ π, a.eff.var ∉ U := by
          intro a ha
          have hh := (List.filter_eq_nil_iff.mp hnil) a ha
          simpa using hh
        have hbr : (brTask T U).Valid s π := valid_brTask_of hS.1 hWB
        have hsolv' : (shiftT (brTask T U) s).Solvable :=
          ⟨π, shiftT_valid.mpr hbr, fun l hl => hS.2 l hl⟩
        have h1 : Witness.minLen (shiftT T s) ≤ Witness.minLen (shiftT (brTask T U) s) :=
          minLen_shift_mono s brTask_acts_subset rfl hsolv'
        have h2 : Witness.minLen (shiftT (brTask T U) s) ≤ ∑ v ∈ Bset U, rho T U v :=
          minLen_le_sum_rho_acts (T' := shiftT (brTask T U) s) rfl hac hsolv'
        have hSp : π.length ≤ ∑ v ∈ Bset U, rho T U v := by omega
        have harith : (j + 1 + 1) * (∑ v ∈ Bset U, rho T U v)
            = (j + 1) * (∑ v ∈ Bset U, rho T U v) + ∑ v ∈ Bset U, rho T U v := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · obtain ⟨c, rest, hf⟩ : ∃ c rest, π.filter (fun a => a.eff.var ∈ U) = c :: rest := by
          cases hfl : π.filter (fun a => a.eff.var ∈ U) with
          | nil => exact absurd hfl hnil
          | cons c rest => exact ⟨c, rest, rfl⟩
        obtain ⟨π₁, π₂, hπ, hf1, hf2⟩ :=
          filter_eq_append_cons (π := π) (p := (fun a => a.eff.var ∈ U)) (L₁ := [])
            (b := c) (L₂ := rest) (by simp [hf])
        have hcU : c.eff.var ∈ U := by
          have hmem : c ∈ π.filter (fun a => a.eff.var ∈ U) := by rw [hf]; simp
          simpa using (List.mem_filter.mp hmem).2
        have hWB1 : ∀ a ∈ π₁, a.eff.var ∉ U := by
          intro a ha
          have hh := (List.filter_eq_nil_iff.mp hf1) a ha
          simpa using hh
        have hS' : SolvesFrom T s (π₁ ++ c :: π₂) := hπ ▸ hS
        have hshort' : (π₁ ++ c :: π₂).length = Witness.minLen (shiftT T s) := hπ ▸ hshort
        have hpre := prefix_le hac hS' hshort' hWB1
        have hv2 : T.Valid (run s (π₁ ++ [c])) π₂ := by
          have h1 : T.Valid s (π₁ ++ c :: π₂) := hS'.1
          rw [show π₁ ++ c :: π₂ = (π₁ ++ [c]) ++ π₂ from by simp,
            Bounds.valid_append] at h1
          exact h1.2
        have hg2 : ∀ l ∈ T.goal, (run (run s (π₁ ++ [c])) π₂).Sat l := by
          intro l hl
          have h1 := hS'.2 l hl
          rw [show π₁ ++ c :: π₂ = (π₁ ++ [c]) ++ π₂ from by simp, Bounds.run_append] at h1
          exact h1
        have hshort2 : π₂.length = Witness.minLen (shiftT T (run s (π₁ ++ [c]))) :=
          suffix_short hS' hshort'
        have hcnt2 : (π₂.filter (fun a => a.eff.var ∈ U)).length ≤ j := by
          have hlen : (π.filter (fun a => a.eff.var ∈ U)).length
              = (π₂.filter (fun a => a.eff.var ∈ U)).length + 1 := by
            rw [hπ, List.filter_append, hf1, List.filter_cons]
            rw [if_pos (by simpa using hcU)]
            simp
          omega
        have hih := ih (run s (π₁ ++ [c])) π₂ ⟨hv2, hg2⟩ hshort2 hcnt2
        have hlen : π.length = π₁.length + 1 + π₂.length := by
          rw [hπ]; simp only [List.length_append, List.length_cons]; omega
        have harith : (j + 1 + 1) * (∑ v ∈ Bset U, rho T U v)
            = (j + 1) * (∑ v ∈ Bset U, rho T U v) + ∑ v ∈ Bset U, rho T U v := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-! ### §6  The theorems -/

/-- **A polynomial bound for the class.**  If `U` is a set of unipolar variables whose complement's
dependency digraph is acyclic (so every dependency CYCLE passes through `U`), then

    minLen T <= (|U| + 1) * sum_{v not in U} rho v + |U|. -/
theorem minLen_le_of_unipolar_core (T : Task (Fin n)) (hT : T.Solvable) (U : Finset (Fin n))
    (hU : ∀ v ∈ U, Bip.Unipolar T v) (hac : AcyclicD (coreTask T U)) :
    Witness.minLen T ≤ (U.card + 1) * (∑ v ∈ Bset U, rho T U v) + U.card := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
  have hj : (π.filter (fun a => a.eff.var ∈ U)).length ≤ U.card := by
    refine Bip.filtered_le_card U π ?_
    intro v hv
    exact Bip.writes_le_one_of_unipolar (hU v hv) hπ.1
      (DetEffect.noOpFree_of_shortest hπ hlen)
  have hS : SolvesFrom T T.init π := ⟨hπ.1, hπ.2⟩
  have hsh : π.length = Witness.minLen (shiftT T T.init) := hlen
  have := main_aux T U hac U.card T.init π hS hsh hj
  rw [← hlen]
  exact this

/-- **The `O(n^3)` form.** -/
theorem minLen_le_cubic (T : Task (Fin n)) (hT : T.Solvable) (U : Finset (Fin n))
    (hU : ∀ v ∈ U, Bip.Unipolar T v) (hac : AcyclicD (coreTask T U)) :
    Witness.minLen T ≤ (U.card + 1) * (n * (n + 1)) + U.card := by
  have hmain := minLen_le_of_unipolar_core T hT U hU hac
  have hterm : ∀ v ∈ Bset U, rho T U v ≤ n + 1 := by
    intro v hv
    rw [rho_not_mem (mem_Bset.mp hv)]
    have h1 : rhoStar (coreTask T U) v ≤ (effVars (coreTask T U)).card := by
      rw [rhoStar_def]; exact Finset.card_filter_le _ _
    have h2 : (effVars (coreTask T U)).card ≤ n := by
      have := Finset.card_le_univ (s := effVars (coreTask T U))
      simpa using this
    omega
  have hsum : (∑ v ∈ Bset U, rho T U v) ≤ n * (n + 1) := by
    calc (∑ v ∈ Bset U, rho T U v) ≤ ∑ _v ∈ Bset U, (n + 1) := Finset.sum_le_sum hterm
      _ = (Bset U).card * (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * (n + 1) := by
          have hc : (Bset U).card ≤ n := by
            have := Finset.card_le_univ (s := Bset U); simpa using this
          exact Nat.mul_le_mul_right _ hc
  have := Nat.mul_le_mul_left (U.card + 1) hsum
  omega

/-- **The quadratic case**: every dependency cycle passes through ONE unipolar variable. -/
theorem minLen_le_of_one_unipolar (T : Task (Fin n)) (hT : T.Solvable) (u : Fin n)
    (hU : Bip.Unipolar T u) (hac : AcyclicD (coreTask T {u})) :
    Witness.minLen T ≤ 2 * (∑ v ∈ Bset {u}, rho T {u} v) + 1 := by
  have h := minLen_le_of_unipolar_core T hT {u} (fun v hv => by
    rw [Finset.mem_singleton] at hv; rw [hv]; exact hU) hac
  have hcard : ({u} : Finset (Fin n)).card = 1 := Finset.card_singleton u
  rw [hcard] at h
  simpa using h

/-- **The quadratic form, explicitly**: `minLen <= 2*n*(n+1) + 1`. -/
theorem minLen_le_quadratic_of_one_unipolar (T : Task (Fin n)) (hT : T.Solvable) (u : Fin n)
    (hU : Bip.Unipolar T u) (hac : AcyclicD (coreTask T {u})) :
    Witness.minLen T ≤ 2 * (n * (n + 1)) + 1 := by
  have h1 := minLen_le_of_one_unipolar T hT u hU hac
  have hterm : ∀ v ∈ Bset {u}, rho T {u} v ≤ n + 1 := by
    intro v hv
    rw [rho_not_mem (mem_Bset.mp hv)]
    have h2 : rhoStar (coreTask T {u}) v ≤ (effVars (coreTask T {u})).card := by
      rw [rhoStar_def]; exact Finset.card_filter_le _ _
    have h3 : (effVars (coreTask T {u})).card ≤ n := by
      have := Finset.card_le_univ (s := effVars (coreTask T {u})); simpa using this
    omega
  have hsum : (∑ v ∈ Bset {u}, rho T {u} v) ≤ n * (n + 1) := by
    calc (∑ v ∈ Bset {u}, rho T {u} v) ≤ ∑ _v ∈ Bset {u}, (n + 1) := Finset.sum_le_sum hterm
      _ = (Bset {u}).card * (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * (n + 1) := by
          have hc : (Bset {u}).card ≤ n := by
            have := Finset.card_le_univ (s := Bset {u}); simpa using this
          exact Nat.mul_le_mul_right _ hc
  have := Nat.mul_le_mul_left 2 hsum
  omega


/-! ### §7  Non-vacuity: a task whose dependency digraph IS the cyclic triangle

`x 0 -> x 1 -> x 2 -> x 0`, with `x 0` unipolar (only ever written true) and no dependency cycle
inside `{1, 2}`.  So the class is inhabited by a task with a genuinely CYCLIC `D`, which `ACap`
does not cover. -/

/-- The three actions of the example: `x0=1 -> x1:=1`, `x1=1 -> x2:=1`, `x2=1 -> x0:=1`. -/
def exA1 : Action (Fin 3) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

theorem exA1_def : exA1 = (⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 3)) := rfl

/-- Second action of the example. -/
def exA2 : Action (Fin 3) := ⟨⟨1, true⟩, ⟨2, true⟩⟩

/-- Third action of the example. -/
def exA3 : Action (Fin 3) := ⟨⟨2, true⟩, ⟨0, true⟩⟩

/-- The example task: init `x0 = 1, x1 = x2 = 0`, goal `x1 = 1` and `x2 = 1`. -/
def exT : Task (Fin 3) where
  init := fun v => decide (v = 0)
  goal := {(⟨1, true⟩ : Lit (Fin 3)), (⟨2, true⟩ : Lit (Fin 3))}
  acts := {exA1, exA2, exA3}

/-- `x 0` is unipolar in the example (only `exA3` writes it, always to `true`). -/
theorem exT_unipolar : Bip.Unipolar exT 0 := by
  unfold Bip.Unipolar
  decide

/-- The core of the example is ranked by the variable index, hence acyclic. -/
theorem exT_core_ranked : Ranked (coreTask exT {0}) (fun v : Fin 3 => v.val) := by
  unfold Ranked
  decide

/-- The core dependency digraph of the example is acyclic. -/
theorem exT_core_acyclic : AcyclicD (coreTask exT {0}) :=
  acyclicD_of_ranked exT_core_ranked

/-- **The example's full dependency digraph is CYCLIC** (`0 -> 1 -> 2 -> 0`): the acyclic cap
`ACap.minLen_le_tri_of_acyclic` does not apply to it. -/
theorem exT_cyclic : ¬ AcyclicD exT := by
  intro h
  have d1 : Dep exT 0 1 := ⟨exA1, by decide, rfl, rfl⟩
  have d2 : Dep exT 1 2 := ⟨exA2, by decide, rfl, rfl⟩
  have d3 : Dep exT 2 0 := ⟨exA3, by decide, rfl, rfl⟩
  have hc : Relation.TransGen (Dep exT) 0 0 :=
    Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single d1) d2) d3
  exact h 0 hc

/-- The example is solvable (`exA1` then `exA2`), so the bound is not vacuous. -/
theorem exT_solvable : exT.Solvable := ⟨[exA1, exA2], by decide⟩

/-- **The quadratic bound instantiated at a task with cyclic `D`.** -/
theorem exT_minLen_le : Witness.minLen exT ≤ 2 * (3 * (3 + 1)) + 1 :=
  minLen_le_quadratic_of_one_unipolar exT exT_solvable 0 exT_unipolar exT_core_acyclic

#print axioms Strips11.CoreRank.exT_unipolar
#print axioms Strips11.CoreRank.exT_core_ranked
#print axioms Strips11.CoreRank.exT_cyclic
#print axioms Strips11.CoreRank.exT_solvable
#print axioms Strips11.CoreRank.exT_minLen_le

end CoreRank
end Strips11

#print axioms Strips11.CoreRank.ranked_brTask
#print axioms Strips11.CoreRank.minLen_le_sum_rho_acts
#print axioms Strips11.CoreRank.prefix_le
#print axioms Strips11.CoreRank.suffix_short
#print axioms Strips11.CoreRank.main_aux
#print axioms Strips11.CoreRank.minLen_le_of_unipolar_core
#print axioms Strips11.CoreRank.minLen_le_cubic
#print axioms Strips11.CoreRank.minLen_le_of_one_unipolar
#print axioms Strips11.CoreRank.minLen_le_quadratic_of_one_unipolar
