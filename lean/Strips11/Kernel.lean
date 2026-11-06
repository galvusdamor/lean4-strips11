/-
  THE KERNEL CLASS: only variables that are BOTH read and bipolar cost length
  (swarm smw52u8uw, member m1).

  `kernelSet T := Bip.bipolarSet T ∩ readSet T`.  Machine-checked:

      minLen_succ_le_kernel :  minLen T + 1 <= (n - k + 1) * 2^k,   k = |kernelSet T|
      mem_kernel_of_two_le_writes :  every variable written >= 2 times by a SHORTEST plan lies in the kernel
      minLen_le_quadratic_of_few_read :  2^|readSet T| <= n  ->  minLen T <= n(n+1)
      writes_le_one_of_unread :  a variable that is no action's guard is written at most once

  So the kernel is exactly where the work happens: `k = O(log n)` gives `minLen <= n(n+1)`.  Strictly
  stronger than the tree's `Bipolar` bound (kernel ⊆ bipolar; `minLen_le_pow_bipolar_of_kernel` re-derives
  `Bip.minLen_le_pow_bipolar`), and `minLen_le_quadratic_of_few_read` is the tree's first QUADRATIC-bound
  class indexed by the READ set -- few guard variables give quadratic plans however many variables are
  writable both ways.  Incomparable with `Bipolar` (`exTask`: kernel 0, bipolar 1).

  BOUNDARY: on the five records and the engine `kernel = n`, so this is silent exactly where the conjecture
  is decided.  It sharpens the necessary condition for a counterexample to: omega(log n) variables must be
  simultaneously READ and BIPOLAR (addendum 153).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bipolar

namespace Strips11
namespace M1Kernel

variable {n : ℕ}

/-! ### Deleting an early write of a variable that is never read -/

/-- **Unread variables are written at most once.**  If no action of the task reads `v` (i.e. `v` is
not the variable of any precondition literal), then every shortest plan writes `v` at most once:
of two writes, the earlier one can be deleted, since no action between the two can observe `v`
and the last write of `v` still fixes `v`'s final value. -/
theorem writes_le_one_of_unread {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hunread : ∀ a ∈ T.acts, a.pre.var ≠ v)
    (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    (π.filter (fun a => a.eff.var = v)).length ≤ 1 := by
  by_contra hcon
  simp only [Nat.not_le] at hcon
  obtain ⟨L₁, a, b, L₂, hf⟩ := DetEffect.exists_two_cons (α := Action (Fin n))
    (l := π.filter (fun a => a.eff.var = v)) (by omega)
  obtain ⟨π₁, ρ, hπdec, _h1f, h2f⟩ := filter_eq_append_cons (p := fun a => a.eff.var = v) hf
  obtain ⟨σ, π₂, hρ, h3f, _h4f⟩ :=
    filter_eq_append_cons (p := fun a => a.eff.var = v) (L₁ := []) h2f
  have hσnil := List.filter_eq_nil_iff.mp h3f
  have hσW : ∀ c ∈ σ, c.eff.var ≠ v := by
    intro c hc hcv
    exact hσnil c hc (by simpa using hcv)
  have hdec : π = π₁ ++ a :: (σ ++ b :: π₂) := by
    rw [hπdec, hρ]
  have haπ : a ∈ π := by rw [hdec]; simp
  have hbπ : b ∈ π := by rw [hdec]; simp
  have haW : a.eff.var = v := by
    have h1 : a ∈ π.filter (fun a => a.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h1).2
  have hbW : b.eff.var = v := by
    have h1 : b ∈ π.filter (fun a => a.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h1).2
  set s := run T.init π₁ with hsdef
  -- unpack validity at the two writes
  have hv : T.Valid T.init (π₁ ++ a :: (σ ++ b :: π₂)) := hdec ▸ hπ.1
  rw [valid_append] at hv
  obtain ⟨hv1, hva⟩ := hv
  rw [valid_cons] at hva
  obtain ⟨haM, _haS, hva'⟩ := hva
  rw [valid_append] at hva'
  obtain ⟨hvσ, hvb⟩ := hva'
  rw [valid_cons] at hvb
  obtain ⟨hbM, hbS, hvb'⟩ := hvb
  -- guards are never `v`
  have hσR : ∀ c ∈ σ, c.pre.var ≠ v := fun c hc =>
    hunread c (Witness.valid_imp_mem_acts hvσ c hc)
  -- the state before `a` and after `a` agree off `v`
  have hag : AgreeOff v s (step s a) := agreeOff_self_step v s haW
  have hvσ' : T.Valid s σ := (valid_congr hag hσR hσW).mpr hvσ
  have harun : AgreeOff v (run s σ) (run (step s a) σ) := run_agreeOff hag hσW
  have hbS' : (run s σ).Sat b.pre := by
    show (run s σ) b.pre.var = b.pre.val
    rw [harun b.pre.var (hunread b hbM)]
    exact hbS
  have hstep_eq : step (run s σ) b = step (run (step s a) σ) b := by
    funext w
    show (run s σ).set b.eff w = (run (step s a) σ).set b.eff w
    by_cases hw2 : w = b.eff.var
    · rw [hw2, State.set_same, State.set_same]
    · rw [State.set_other _ _ hw2, State.set_other _ _ hw2]
      exact harun w (fun h => hw2 (h.trans hbW.symm))
  have hvb'' : T.Valid (run s σ) (b :: π₂) := by
    rw [valid_cons]
    exact ⟨hbM, hbS', hstep_eq.symm ▸ hvb'⟩
  -- the shortened plan solves the task
  have hsolves' : T.Solves ((π₁ ++ σ) ++ b :: π₂) := by
    constructor
    · rw [valid_append, run_append]
      exact ⟨by rw [valid_append]; exact ⟨hv1, hvσ'⟩, hvb''⟩
    · intro l hl
      have hL1 : run T.init (π₁ ++ σ) = run s σ := by rw [run_append, ← hsdef]
      have hL : run T.init ((π₁ ++ σ) ++ b :: π₂) = run (step (run s σ) b) π₂ := by
        rw [run_append, hL1]
        rfl
      have hR1 : run T.init π = run (step s a) (σ ++ b :: π₂) := by
        rw [hdec, run_append, ← hsdef]
        rfl
      have hR2 : run (step s a) (σ ++ b :: π₂) = run (step (run (step s a) σ) b) π₂ := by
        rw [run_append]
        rfl
      have hfin : run T.init ((π₁ ++ σ) ++ b :: π₂) = run T.init π := by
        rw [hL, hR1, hR2, hstep_eq]
      rw [hfin]
      exact hπ.2 l hl
  have hlt : ((π₁ ++ σ) ++ b :: π₂).length < π.length := by
    rw [hdec]
    simp
  have := Witness.minLen_le hsolves'
  omega

/-! ### The read set and the kernel -/

/-- The variables that some action of the task reads: the *guards* of the task. -/
noncomputable def readSet (T : Task (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ a ∈ T.acts, a.pre.var = v)

theorem mem_readSet_iff {T : Task (Fin n)} {v : Fin n} :
    v ∈ readSet T ↔ ∃ a ∈ T.acts, a.pre.var = v := by
  classical simp [readSet]

theorem not_mem_readSet_iff {T : Task (Fin n)} {v : Fin n} :
    v ∉ readSet T ↔ ∀ a ∈ T.acts, a.pre.var ≠ v := by
  classical
  rw [mem_readSet_iff]
  constructor
  · intro h a ha hav
    exact h ⟨a, ha, hav⟩
  · rintro h ⟨a, ha, hav⟩
    exact h a ha hav

/-- **The kernel of a task**: the variables that are both writable both ways (bipolar) and read as
guards.  Every other variable is written at most once by a shortest plan, so only the kernel can
cost exponential plan length. -/
noncomputable def kernelSet (T : Task (Fin n)) : Finset (Fin n) :=
  Bip.bipolarSet T ∩ readSet T

theorem kernelSet_subset_bipolar (T : Task (Fin n)) : kernelSet T ⊆ Bip.bipolarSet T :=
  Finset.inter_subset_left

theorem kernelSet_subset_read (T : Task (Fin n)) : kernelSet T ⊆ readSet T :=
  Finset.inter_subset_right

/-! ### The counting lemma with a per-variable write bound -/

/-- **Counting lemma, write-bound form.**  If every variable of `U` is written at most once by a
shortest plan, then `minLen T + 1 <= (|U| + 1) * 2 ^ |B|` for any `B ⊇ V \ U`.  This is
`Bip.minLen_succ_le_of_sets` with unipolarity replaced by the weaker conclusion it actually uses. -/
theorem minLen_succ_le_of_writeBound (T : Task (Fin n)) (hT : T.Solvable)
    {U B : Finset (Fin n)} (hcov : ∀ v, v ∈ U ∪ B)
    (hU : ∀ v ∈ U, ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      (π.filter (fun a => a.eff.var = v)).length ≤ 1) :
    Witness.minLen T + 1 ≤ (U.card + 1) * 2 ^ B.card := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
  have hinj := Bip.distinct_of_shortest hπ hlen
  have h0 : ∀ a ∈ π, a.eff.var ∈ U ∪ B := fun a _ => hcov a.eff.var
  have h1 : ∀ v ∈ U, (π.filter (fun a => a.eff.var = v)).length ≤ 1 :=
    fun v hv => hU v hv π hπ hlen
  have hj : (π.filter (fun a => a.eff.var ∈ U)).length ≤ U.card := Bip.filtered_le_card U π h1
  have hb := Bip.count_aux U B U.card T.init π h0 hj hinj
  rw [← hlen]
  exact hb

/-- **Only the kernel costs length.**  `minLen T + 1 <= (|V \ kernel| + 1) * 2 ^ |kernel|` where
`kernel = Bip(T) ∩ Read(T)`. -/
theorem minLen_succ_le_kernel (T : Task (Fin n)) (hT : T.Solvable) :
    Witness.minLen T + 1 ≤
      ((Finset.univ \ kernelSet T).card + 1) * 2 ^ (kernelSet T).card := by
  classical
  refine minLen_succ_le_of_writeBound T hT (U := Finset.univ \ kernelSet T) (B := kernelSet T)
    ?_ ?_
  · intro v
    by_cases hv : v ∈ kernelSet T
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  · intro v hv π hπ hlen
    have hvk : v ∉ kernelSet T := (Finset.mem_sdiff.mp hv).2
    have hnot : ¬ (v ∈ Bip.bipolarSet T ∧ v ∈ readSet T) := by
      intro h
      exact hvk (Finset.mem_inter.mpr h)
    by_cases hread : v ∈ readSet T
    · have hbip : v ∉ Bip.bipolarSet T := fun h => hnot ⟨h, hread⟩
      have hunip : Bip.Unipolar T v := by
        by_contra h
        exact hbip ((Bip.mem_bipolarSet_iff).mpr h)
      exact Bip.writes_le_one_of_unipolar hunip hπ.1 (DetEffect.noOpFree_of_shortest hπ hlen)
    · have hunread : ∀ a ∈ T.acts, a.pre.var ≠ v := (not_mem_readSet_iff).mp hread
      exact writes_le_one_of_unread hunread hπ hlen

/-- The kernel size is at most `n`. -/
theorem kernelSet_card_le (T : Task (Fin n)) : (kernelSet T).card ≤ n := by
  classical
  calc (kernelSet T).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- **Kernel form of the bound**: `minLen T <= (n+1) * 2^k`, `k = |Bip(T) ∩ Read(T)|`.
This implies the published bipolar bound `Bip.minLen_le_pow_bipolar` (since `kernel ⊆ bipolar`). -/
theorem minLen_le_pow_kernel (T : Task (Fin n)) (hT : T.Solvable) :
    Witness.minLen T ≤ (n + 1) * 2 ^ (kernelSet T).card := by
  classical
  have hmain := minLen_succ_le_kernel T hT
  have hcard : (Finset.univ \ kernelSet T).card ≤ n := by
    calc (Finset.univ \ kernelSet T).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.sdiff_subset)
      _ = n := by simp
  have hmono : ((Finset.univ \ kernelSet T).card + 1) * 2 ^ (kernelSet T).card
      ≤ (n + 1) * 2 ^ (kernelSet T).card :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- The kernel bound implies the tree's `Bip.minLen_le_pow_bipolar` (same right-hand side with the
larger `k = |Bip|`). -/
theorem minLen_le_pow_bipolar_of_kernel (T : Task (Fin n)) (hT : T.Solvable) :
    Witness.minLen T ≤ (n + 1) * 2 ^ (Bip.bipolarSet T).card := by
  have h := minLen_le_pow_kernel T hT
  have hcard : (kernelSet T).card ≤ (Bip.bipolarSet T).card :=
    Finset.card_le_card (kernelSet_subset_bipolar T)
  have : 2 ^ (kernelSet T).card ≤ 2 ^ (Bip.bipolarSet T).card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  exact le_trans h (Nat.mul_le_mul_left _ this)

/-- **Corollary: few guards give a quadratic plan.**  If `2 ^ |Read(T)| <= n` -- in particular if
the task has `O(log n)` guard variables, no matter how many variables it can write both ways --
then `minLen T <= n (n+1)`. -/
theorem minLen_le_quadratic_of_few_read (T : Task (Fin n)) (hT : T.Solvable)
    (h : 2 ^ (readSet T).card ≤ n) : Witness.minLen T ≤ n * (n + 1) := by
  have hk := minLen_le_pow_kernel T hT
  have hcard : (kernelSet T).card ≤ (readSet T).card :=
    Finset.card_le_card (kernelSet_subset_read T)
  have h2 : 2 ^ (kernelSet T).card ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hcard) h
  calc Witness.minLen T ≤ (n + 1) * 2 ^ (kernelSet T).card := hk
    _ ≤ (n + 1) * n := Nat.mul_le_mul_left _ h2
    _ = n * (n + 1) := by ring

/-- **The rewrite set of a shortest plan lies in the kernel.**  Every variable that a shortest plan
writes twice or more is both bipolar (the task can write it both ways) and read (some action has it
as a guard).  Equivalently: every variable outside the kernel is written at most once. -/
theorem writes_le_one_of_notMem_kernel {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hv : v ∉ kernelSet T) (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    (π.filter (fun a => a.eff.var = v)).length ≤ 1 := by
  classical
  have hnot : ¬ (v ∈ Bip.bipolarSet T ∧ v ∈ readSet T) := by
    intro h
    exact hv (Finset.mem_inter.mpr h)
  by_cases hread : v ∈ readSet T
  · have hbip : v ∉ Bip.bipolarSet T := fun h => hnot ⟨h, hread⟩
    have hunip : Bip.Unipolar T v := by
      by_contra h
      exact hbip ((Bip.mem_bipolarSet_iff).mpr h)
    exact Bip.writes_le_one_of_unipolar hunip hπ.1 (DetEffect.noOpFree_of_shortest hπ hlen)
  · have hunread : ∀ a ∈ T.acts, a.pre.var ≠ v := (not_mem_readSet_iff).mp hread
    exact writes_le_one_of_unread hunread hπ hlen

/-- Every variable written more than once by a shortest plan lies in the kernel. -/
theorem mem_kernel_of_two_le_writes {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hπ : T.Solves π) (hlen : π.length = Witness.minLen T)
    (h2 : 2 ≤ (π.filter (fun a => a.eff.var = v)).length) : v ∈ kernelSet T := by
  by_contra hv
  have := writes_le_one_of_notMem_kernel hv hπ hlen
  omega

/-! ### A witness that the kernel is strictly smaller than the bipolar set

Two variables.  Variable `1` is written both ways (bipolar) but is never read; variable `0` is read
by both actions and never written (so unipolar).  Hence `kernel = Ø` while `bipolar = {1}`: the
kernel exponent is `0` where the published bipolar exponent is `1`. -/

/-- Initial state of the witness task: variable `0` true, variable `1` false. -/
def exInit : State (Fin 2) := fun v => if v = 0 then true else false

/-- Goal of the witness task: variable `1` true. -/
def exGoal : Finset (Lit (Fin 2)) := {⟨1, true⟩}

/-- Action writing variable `1` to `true`, guarded by variable `0`. -/
def exAct0 : Action (Fin 2) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- Action writing variable `1` to `false`, guarded by variable `0`. -/
def exAct1 : Action (Fin 2) := ⟨⟨0, false⟩, ⟨1, false⟩⟩

/-- The witness task. -/
def exActs : Finset (Action (Fin 2)) := {exAct0, exAct1}

/-- The witness task. -/
def exTask : Task (Fin 2) := ⟨exInit, exGoal, exActs⟩

theorem exTask_solvable : exTask.Solvable := by
  refine ⟨[exAct0], ?_, ?_⟩
  · exact ⟨by decide, by decide, trivial⟩
  · intro l hl
    have hl' : l = (⟨1, true⟩ : Lit (Fin 2)) := by simpa [exTask, exGoal] using hl
    subst hl'
    show (run exInit [exAct0]) 1 = true
    decide

/-- Both actions read variable `0`, so the read set is `{0}`. -/
theorem exTask_readSet : readSet exTask = {0} := by
  ext v
  rw [mem_readSet_iff]
  fin_cases v
  · constructor
    · intro _
      simp
    · intro _
      exact ⟨exAct0, by decide, by decide⟩
  · simp [exTask, exActs, exAct0, exAct1]

/-- Variable `1` is written both ways; variable `0` is never written. -/
theorem exTask_bipolarSet : Bip.bipolarSet exTask = {1} := by
  ext v
  rw [Bip.mem_bipolarSet_iff]
  fin_cases v
  · simp [Bip.Unipolar, exTask, exActs, exAct0, exAct1]
  · constructor
    · intro _
      simp
    · intro _
      simp [Bip.Unipolar, exTask, exActs, exAct0, exAct1]

/-- The kernel of the witness is empty although the bipolar set is not. -/
theorem exTask_kernelSet : kernelSet exTask = ∅ := by
  rw [kernelSet, exTask_readSet, exTask_bipolarSet, Finset.singleton_inter_of_notMem]
  simp

theorem exTask_kernel_card : (kernelSet exTask).card = 0 := by
  rw [exTask_kernelSet]; simp

theorem exTask_bipolar_card : (Bip.bipolarSet exTask).card = 1 := by
  rw [exTask_bipolarSet]; simp

/-! ### Axiom audit -/

#print axioms writes_le_one_of_unread
#print axioms minLen_succ_le_of_writeBound
#print axioms minLen_succ_le_kernel
#print axioms minLen_le_pow_kernel
#print axioms minLen_le_pow_bipolar_of_kernel
#print axioms minLen_le_quadratic_of_few_read
#print axioms writes_le_one_of_notMem_kernel
#print axioms mem_kernel_of_two_le_writes
#print axioms exTask_kernel_card
#print axioms exTask_bipolar_card

end M1Kernel
end Strips11
