/-
  PADDING CONTROL (swarm smw86i6c3, member m5, direction 7).

  The record's dead end (HANDOFF addendum 195(2)) says that per-plan relations between
  per-position write counts are all false "because padding is never forbidden", so
  `minLen_ge_of_counts` must be fed by per-position bounds with no per-plan chaining.
  This file attacks that premise and answers it exactly.

  SECTION 1 (any STRIPS-1-1 task, any variable type).  A step is `Sterile s a` when its
  effect literal already holds at `s`, so that `step s a = s`; `prune s pi` deletes every
  sterile step.  Proved:
      prune_run, prune_valid :  pruning preserves validity AND the final state,
      prune_length_le        :  the pruned plan is no longer,
      sterileFree_prune      :  the pruned plan has NO sterile step,
      prune_idem             :  pruning is idempotent.
  SECTION 2. Consequently (`exists_shortest_sterileFree`) every solvable task has a
  SHORTEST solving plan with no sterile step.  So "no padding", read as a condition on
  individual steps, is free: it costs no length and forbids nothing.

  SECTION 3-5: it is nevertheless NOT padding control.  The two-goal family has an
  explicit STERILE 2-cycle at the all-ones state,
      seedDn : x(n-2) := 0     then     up(n-3) : x(n-2) := 1,
  both steps effective (each changes `x (n-2)`), returning to all-ones, and the all-ones
  state is on every solving plan of `T n` (Barrier).  Hence for every `k` there is a
  sterile-step-free solving plan of `Tail n` of length `n(n-1)/2 + 2k`
  (`pumpIter_solves`, `pumpIter_len_add`), and no-op removal does not touch the padding
  (`pumpIter_not_pruned`).  SECTION 6: at count level the pump inflates both `zeros` and
  `ones` of position `n-2` by one per iteration (`pumpIter_zeros`, `pumpIter_ones`), so
  among sterile-step-free plans the write count of a SINGLE position is unbounded.

  SECTION 7: the verdict.  Padding is irrelevant to the SUMMATION step -- `sum_counts` is
  an identity, `|pi|` is exactly the sum of the per-(variable,value) counts, so per-position
  lower bounds add with no slack whatever the padding does.  Padding bites only on the
  DERIVATION step, i.e. on chaining, and Sections 3-6 show that no plan-class condition can
  restore chaining: the pump is sterile and insertable into every plan that visits the
  all-ones state, and it inflates the counts of one position only, which is exactly the
  pattern that refutes every cross-position relation.  So padding control cannot be reached
  by restricting the plan class.  It has to be replaced, which is what per-position
  min-based bounds do.

  Build (from the project root):  LEAN_PATH="lean:$LEAN_PATH" lean <this file>
  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.TwoGoalTail

set_option maxHeartbeats 1000000

namespace Strips11
namespace M5Pad

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M9
open Strips11.M6Count

universe u

/-! ### 1. Sterile steps and the pruning reduction (any STRIPS-1-1 task) -/

section General

variable {V : Type u} [DecidableEq V]

/-- A step is **sterile** at `s` when its effect literal already holds at `s`; applying it
leaves the state unchanged. -/
def Sterile (s : State V) (a : Action V) : Prop := s.Sat a.eff

instance (s : State V) (a : Action V) : Decidable (Sterile s a) :=
  inferInstanceAs (Decidable (s a.eff.var = a.eff.val))

theorem step_eq_self_of_sterile {s : State V} {a : Action V} (h : Sterile s a) :
    step s a = s := State.set_eq_self h

/-- Delete every sterile step, recomputing sterility from the running state. -/
def prune (s : State V) : List (Action V) → List (Action V)
  | [] => []
  | a :: t => if Sterile s a then prune s t else a :: prune (step s a) t

/-- `pi` has no sterile step along the run from `s`. -/
def SterileFree (s : State V) : List (Action V) → Prop
  | [] => True
  | a :: t => ¬ Sterile s a ∧ SterileFree (step s a) t

theorem sterileFree_append : ∀ (π : List (Action V)) (s : State V) (σ : List (Action V)),
      SterileFree s (π ++ σ) ↔ SterileFree s π ∧ SterileFree (run s π) σ := by
  intro π
  induction π with
  | nil => intro s σ; simp [SterileFree, run]
  | cons a t ih =>
      intro s σ
      have hsplit : SterileFree s ((a :: t) ++ σ) ↔
          (¬ Sterile s a ∧ SterileFree (step s a) (t ++ σ)) := Iff.rfl
      rw [hsplit, ih (step s a) σ]
      constructor
      · rintro ⟨hx, hy, hz⟩; exact ⟨⟨hx, hy⟩, hz⟩
      · rintro ⟨⟨hx, hy⟩, hz⟩; exact ⟨hx, hy, hz⟩

theorem sterileFree_prune (π : List (Action V)) : ∀ s : State V, SterileFree s (prune s π) := by
  induction π with
  | nil => intro s; trivial
  | cons a t ih =>
      intro s
      rw [prune]
      by_cases h : Sterile s a
      · rw [if_pos h]
        exact ih s
      · rw [if_neg h]
        exact ⟨h, ih (step s a)⟩

theorem prune_eq_self : ∀ (π : List (Action V)) (s : State V), SterileFree s π → prune s π = π := by
  intro π
  induction π with
  | nil => intro s _; rfl
  | cons a t ih =>
      intro s h
      obtain ⟨h1, h2⟩ : ¬ Sterile s a ∧ SterileFree (step s a) t := h
      rw [prune, if_neg h1, ih (step s a) h2]

theorem prune_idem (s : State V) (π : List (Action V)) : prune s (prune s π) = prune s π :=
  prune_eq_self (prune s π) s (sterileFree_prune π s)

theorem prune_length_le : ∀ (π : List (Action V)) (s : State V), (prune s π).length ≤ π.length := by
  intro π
  induction π with
  | nil => intro s; exact Nat.le_refl 0
  | cons a t ih =>
      intro s
      rw [prune]
      by_cases h : Sterile s a
      · rw [if_pos h]
        exact Nat.le_trans (ih s) (Nat.le_succ _)
      · rw [if_neg h]
        exact Nat.succ_le_succ (ih (step s a))

theorem prune_run (T : Task V) : ∀ {s : State V} {π : List (Action V)},
    T.Valid s π → run s (prune s π) = run s π := by
  intro s π
  induction π generalizing s with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      obtain ⟨ha, hsat, hv⟩ := h
      rw [prune]
      by_cases hst : Sterile s a
      · rw [if_pos hst]
        have hstep : step s a = s := step_eq_self_of_sterile hst
        have hv' : T.Valid s t := hstep ▸ hv
        show run s (prune s t) = run (step s a) t
        rw [ih hv', hstep]
      · rw [if_neg hst]
        show run (step s a) (prune (step s a) t) = run (step s a) t
        exact ih hv

theorem prune_valid (T : Task V) : ∀ {s : State V} {π : List (Action V)},
    T.Valid s π → T.Valid s (prune s π) := by
  intro s π
  induction π generalizing s with
  | nil => intro _; trivial
  | cons a t ih =>
      intro h
      obtain ⟨ha, hsat, hv⟩ := h
      rw [prune]
      by_cases hst : Sterile s a
      · rw [if_pos hst]
        exact ih (step_eq_self_of_sterile hst ▸ hv)
      · rw [if_neg hst]
        exact ⟨ha, hsat, ih hv⟩

end General

/-! ### 2. Shortest plans can be taken sterile-step-free -/

theorem exists_shortest_sterileFree {n : ℕ} {T : Task (Fin n)} (h : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧ SterileFree T.init π := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec h
  have hv : T.Valid T.init π := hsol.1
  have hprune : T.Valid T.init (prune T.init π) := prune_valid T hv
  have hrun : run T.init (prune T.init π) = run T.init π := prune_run T hv
  have hgoal : ∀ l ∈ T.goal, (run T.init (prune T.init π)).Sat l := by
    intro l hl
    have h2 : (run T.init π) l.var = l.val := hsol.2 l hl
    show (run T.init (prune T.init π)) l.var = l.val
    rw [hrun]
    exact h2
  have hle : (prune T.init π).length ≤ π.length := prune_length_le π T.init
  have hge : minLen T ≤ (prune T.init π).length := minLen_le ⟨hprune, hgoal⟩
  exact ⟨prune T.init π, ⟨hprune, hgoal⟩, by omega, sterileFree_prune π T.init⟩

/-! ### 3. The two-goal family: an explicit sterile 2-cycle at the all-ones state -/

variable {n : ℕ}

theorem mem_upChain (a : ℕ) : ∀ (m : ℕ) (h : a + m < n) {i : ℕ} (hi : i + 1 < n),
    a ≤ i → i < a + m → up (n := n) i hi ∈ upChain a m h := by
  intro m
  induction m with
  | zero => intro h i hi hi1 hi2; rw [upChain]; simp; omega
  | succ m ih =>
      intro h i hi hi1 hi2
      rw [upChain]
      rw [List.mem_append]
      by_cases hc : i = a + m
      · right
        subst hc
        exact List.mem_singleton_self _
      · left
        exact ih (by omega) hi hi1 (by omega)

theorem up_mem_acts (hn : 2 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    up (n := n) i hi ∈ (T hn).acts := by
  refine mem_roundA0_acts hn (List.mem_cons_of_mem _ ?_)
  exact mem_upChain 0 (n - 1) (by omega) hi (by omega) (by omega)

theorem seedDn_mem_acts (hn : 2 ≤ n) :
    seedDn (n := n) (by omega) ∈ (T hn).acts := by
  refine mem_tailPlan_acts hn (List.mem_append.mpr (Or.inl ?_))
  rw [roundB0]
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3]
    exact List.mem_cons_self
  · rw [dif_neg h3]
    have hn2 : n = 2 := by omega
    subst hn2
    exact List.mem_singleton_self _

/-- The 2-cycle at the all-ones state: `seedDn` writes `x (n-2) := 0`, `up (n-3)` restores it. -/
def pumpPair (h3 : 3 ≤ n) : List (Action (Fin n)) :=
  [seedDn (n := n) (by omega), up (n := n) (n - 3) (by omega)]

theorem pumpPair_length (h3 : 3 ≤ n) : (pumpPair h3).length = 2 := rfl

theorem pumpPair_run (h3 : 3 ≤ n) :
    run (fun _ => true) (pumpPair h3) = (fun _ => true) := by
  have hSDv : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := rfl
  have hUPv : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := by
    refine Fin.ext ?_
    show n - 3 + 1 = n - 2
    omega
  have hUPb : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val) = true := rfl
  funext i
  show step (step (fun _ => true) (seedDn (n := n) (by omega)))
      (up (n := n) (n - 3) (by omega)) i = true
  by_cases hi : i = (⟨n - 2, by omega⟩ : Fin n)
  · have h1 : i = ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var) := by
      rw [hUPv]; exact hi
    rw [step_of_eq _ _ h1, hUPb]
  · have h1 : i ≠ ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var) := by
      rw [hUPv]; exact hi
    rw [step_of_ne _ _ h1]
    have h2 : i ≠ ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var) := by
      rw [hSDv]; exact hi
    rw [step_of_ne _ _ h2]

theorem pumpPair_validP (h3 : 3 ≤ n) : ValidP (fun _ => true) (pumpPair h3) := by
  have hSDv : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := rfl
  have hUPp : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).pre.var)
      = (⟨n - 3, by omega⟩ : Fin n) := rfl
  refine ⟨?_, ?_, trivial⟩
  · rfl
  · show step (fun _ => true) (seedDn (n := n) (by omega))
      ((up (n := n) (n - 3) (by omega) : Action (Fin n)).pre.var) = true
    have hne : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).pre.var)
        ≠ ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var) := by
      rw [hUPp, hSDv]
      intro hh
      have hv := congrArg Fin.val hh
      simp at hv
      omega
    rw [step_of_ne _ _ hne]

theorem pumpPair_sterileFree (h3 : 3 ≤ n) : SterileFree (fun _ => true) (pumpPair h3) := by
  have hSDb : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val) = false := rfl
  have hUPv : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := by
    refine Fin.ext ?_
    show n - 3 + 1 = n - 2
    omega
  have hSDv : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := rfl
  refine ⟨?_, ?_, trivial⟩
  · intro h
    have h' : (fun _ => true) ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var)
        = ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val) := h
    rw [hSDb] at h'
    exact Bool.noConfusion h'
  · intro h
    have h' : step (fun _ => true) (seedDn (n := n) (by omega))
        ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var)
        = ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val) := h
    rw [hUPv, step_of_eq _ _ (hSDv.symm)] at h'
    exact Bool.noConfusion h'

theorem pumpPair_mem (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∀ a ∈ pumpPair h3, a ∈ (T hn).acts := by
  intro a ha
  have h1 : a = seedDn (n := n) (by omega) ∨ a = up (n := n) (n - 3) (by omega) := by
    simpa [pumpPair] using ha
  rcases h1 with h | h
  · rw [h]; exact seedDn_mem_acts hn
  · rw [h]; exact up_mem_acts hn (i := n - 3) (by omega)

/-! ### 4. Iterating the pump -/

/-- `k` copies of the sterile 2-cycle. -/
def pumpIter (h3 : 3 ≤ n) (k : ℕ) : List (Action (Fin n)) :=
  (List.replicate k (pumpPair h3)).flatten

theorem pumpIter_zero (h3 : 3 ≤ n) : pumpIter h3 0 = [] := by simp [pumpIter]

theorem pumpIter_succ (h3 : 3 ≤ n) (k : ℕ) :
    pumpIter h3 (k + 1) = pumpPair h3 ++ pumpIter h3 k := by
  simp [pumpIter, List.replicate_succ]

theorem pumpIter_run (h3 : 3 ≤ n) : ∀ k : ℕ,
    run (fun _ => true) (pumpIter h3 k) = (fun _ => true) := by
  intro k
  induction k with
  | zero => rw [pumpIter_zero]; rfl
  | succ k ih =>
      rw [pumpIter_succ, run_append', pumpPair_run, ih]

theorem pumpIter_validP (h3 : 3 ≤ n) : ∀ k : ℕ,
    ValidP (fun _ => true) (pumpIter h3 k) := by
  intro k
  induction k with
  | zero => rw [pumpIter_zero]; trivial
  | succ k ih =>
      rw [pumpIter_succ, validP_append, pumpPair_run]
      exact ⟨pumpPair_validP h3, ih⟩

theorem pumpIter_mem (hn : 2 ≤ n) (h3 : 3 ≤ n) : ∀ (k : ℕ) (a : Action (Fin n)),
    a ∈ pumpIter h3 k → a ∈ (T hn).acts := by
  intro k
  induction k with
  | zero => intro a ha; rw [pumpIter_zero] at ha; exact absurd ha (List.not_mem_nil)
  | succ k ih =>
      intro a ha
      rw [pumpIter_succ, List.mem_append] at ha
      rcases ha with h | h
      · exact pumpPair_mem hn h3 a h
      · exact ih a h

theorem pumpIter_length (h3 : 3 ≤ n) : ∀ k : ℕ, (pumpIter h3 k).length = 2 * k := by
  intro k
  induction k with
  | zero => rw [pumpIter_zero]; rfl
  | succ k ih =>
      rw [pumpIter_succ, List.length_append, pumpPair_length, ih]
      ring

theorem pumpIter_sterileFree (h3 : 3 ≤ n) : ∀ k : ℕ,
    SterileFree (fun _ => true) (pumpIter h3 k) := by
  intro k
  induction k with
  | zero => rw [pumpIter_zero]; trivial
  | succ k ih =>
      rw [pumpIter_succ, sterileFree_append]
      refine ⟨pumpPair_sterileFree h3, ?_⟩
      rw [pumpPair_run]
      exact ih

theorem pumpIter_not_pruned (h3 : 3 ≤ n) (k : ℕ) :
    prune (fun _ => true) (pumpIter h3 k) = pumpIter h3 k :=
  prune_eq_self _ _ (pumpIter_sterileFree h3 k)

/-! ### 5. The pumped plans of `Tail n` -/

theorem pumpIter_solves (hn : 2 ≤ n) (h3 : 3 ≤ n) (k : ℕ) :
    (Tail hn).Solves (pumpIter h3 k ++ tailPlan hn) := by
  have hv : ValidP (fun _ => true) (pumpIter h3 k ++ tailPlan hn) := by
    rw [validP_append, pumpIter_run]
    exact ⟨pumpIter_validP h3 k, (tailPlan_run hn).1⟩
  refine ⟨task_valid_of_validP (fun a ha => ?_) hv, ?_⟩
  · rcases List.mem_append.mp ha with h | h
    · exact pumpIter_mem hn h3 k a h
    · exact mem_tailPlan_acts hn h
  · intro l hl
    show (run (fun _ => true) (pumpIter h3 k ++ tailPlan hn)).Sat l
    rw [run_append', pumpIter_run]
    exact (tail_solves hn).2 l hl

theorem pumpIter_len_add (hn : 2 ≤ n) (h3 : 3 ≤ n) (k : ℕ) :
    (pumpIter h3 k ++ tailPlan hn).length = n * (n - 1) / 2 + 2 * k := by
  rw [List.length_append, pumpIter_length, tail_len]
  ring

/-! ### 6. The count consequence: position `n-2` is written without bound -/

theorem zeros_append : ∀ (π σ : List (Action (Fin n))) (i : Fin n),
    zeros (π ++ σ) i = zeros π i + zeros σ i := by
  intro π
  induction π with
  | nil => intro σ i; rw [List.nil_append]; exact (Nat.zero_add (zeros σ i)).symm
  | cons a t ih =>
      intro σ i
      simp only [List.cons_append, zeros_cons, ih]
      omega

theorem ones_append : ∀ (π σ : List (Action (Fin n))) (i : Fin n),
    ones (π ++ σ) i = ones π i + ones σ i := by
  intro π
  induction π with
  | nil => intro σ i; rw [List.nil_append]; exact (Nat.zero_add (ones σ i)).symm
  | cons a t ih =>
      intro σ i
      simp only [List.cons_append, ones_cons, ih]
      omega

theorem pumpPair_zeros (h3 : 3 ≤ n) :
    zeros (pumpPair h3) (⟨n - 2, by omega⟩ : Fin n) = 1 := by
  have hSDv : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := rfl
  have hSDb : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val) = false := rfl
  have hUPv : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := by
    refine Fin.ext ?_
    show n - 3 + 1 = n - 2
    omega
  have hUPb : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val) = true := rfl
  show (if ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var
          = (⟨n - 2, by omega⟩ : Fin n))
        ∧ ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val = false) then 1 else 0)
      + ((if ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var
            = (⟨n - 2, by omega⟩ : Fin n))
        ∧ ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val = false) then 1 else 0)
        + 0) = 1
  have hneg : ¬(((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var
        = (⟨n - 2, by omega⟩ : Fin n))
      ∧ ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val = false)) := by
    rintro ⟨_, hh⟩
    rw [hUPb] at hh
    exact Bool.noConfusion hh
  rw [if_pos ⟨hSDv, hSDb⟩, if_neg hneg]

theorem pumpPair_ones (h3 : 3 ≤ n) :
    ones (pumpPair h3) (⟨n - 2, by omega⟩ : Fin n) = 1 := by
  have hSDv : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := rfl
  have hSDb : ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val) = false := rfl
  have hUPv : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var)
      = (⟨n - 2, by omega⟩ : Fin n) := by
    refine Fin.ext ?_
    show n - 3 + 1 = n - 2
    omega
  have hUPb : ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val) = true := rfl
  show (if ((seedDn (n := n) (by omega) : Action (Fin n)).eff.var
          = (⟨n - 2, by omega⟩ : Fin n))
        ∧ ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val = true) then 1 else 0)
      + ((if ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.var
            = (⟨n - 2, by omega⟩ : Fin n))
        ∧ ((up (n := n) (n - 3) (by omega) : Action (Fin n)).eff.val = true) then 1 else 0)
        + 0) = 1
  have hneg : ¬(((seedDn (n := n) (by omega) : Action (Fin n)).eff.var
        = (⟨n - 2, by omega⟩ : Fin n))
      ∧ ((seedDn (n := n) (by omega) : Action (Fin n)).eff.val = true)) := by
    rintro ⟨_, hh⟩
    rw [hSDb] at hh
    exact Bool.noConfusion hh
  rw [if_neg hneg, if_pos ⟨hUPv, hUPb⟩]

theorem pumpIter_zeros (h3 : 3 ≤ n) : ∀ k : ℕ,
    zeros (pumpIter h3 k) (⟨n - 2, by omega⟩ : Fin n) = k := by
  intro k
  induction k with
  | zero => rw [pumpIter_zero]; rfl
  | succ k ih =>
      rw [pumpIter_succ, zeros_append, ih, pumpPair_zeros]
      ring

theorem pumpIter_ones (h3 : 3 ≤ n) : ∀ k : ℕ,
    ones (pumpIter h3 k) (⟨n - 2, by omega⟩ : Fin n) = k := by
  intro k
  induction k with
  | zero => rw [pumpIter_zero]; rfl
  | succ k ih =>
      rw [pumpIter_succ, ones_append, ih, pumpPair_ones]
      ring

/-! ### 7. The verdict -/

/-- **Padding survives every plan-class reduction based on single steps.**  For every `k` there
is a solving plan of `Tail n` of length `n(n-1)/2 + 2k` whose extra `2k` steps are all
NON-sterile (`prune` does not remove them), and which writes `x (n-2)` to `0` and to `1`
exactly `k` times more often than the base plan.  So no condition on individual steps -- in
particular "no sterile step" -- forbids padding, and the per-position count of a single
position is unbounded among such plans. -/
theorem padding_survives (hn : 2 ≤ n) (h3 : 3 ≤ n) (k : ℕ) :
    (Tail hn).Solves (pumpIter h3 k ++ tailPlan hn) ∧
    (pumpIter h3 k ++ tailPlan hn).length = n * (n - 1) / 2 + 2 * k ∧
    SterileFree (fun _ => true) (pumpIter h3 k) ∧
    prune (fun _ => true) (pumpIter h3 k) = pumpIter h3 k ∧
    zeros (pumpIter h3 k ++ tailPlan hn) (⟨n - 2, by omega⟩ : Fin n)
      = k + zeros (tailPlan hn) (⟨n - 2, by omega⟩ : Fin n) ∧
    ones (pumpIter h3 k ++ tailPlan hn) (⟨n - 2, by omega⟩ : Fin n)
      = k + ones (tailPlan hn) (⟨n - 2, by omega⟩ : Fin n) := by
  refine ⟨pumpIter_solves hn h3 k, pumpIter_len_add hn h3 k, pumpIter_sterileFree h3 k,
    pumpIter_not_pruned h3 k, ?_, ?_⟩
  · rw [zeros_append, pumpIter_zeros]
  · rw [ones_append, pumpIter_ones]

#print axioms Strips11.M5Pad.prune_run
#print axioms Strips11.M5Pad.prune_valid
#print axioms Strips11.M5Pad.prune_idem
#print axioms Strips11.M5Pad.exists_shortest_sterileFree
#print axioms Strips11.M5Pad.pumpIter_solves
#print axioms Strips11.M5Pad.pumpIter_len_add
#print axioms Strips11.M5Pad.pumpIter_zeros
#print axioms Strips11.M5Pad.padding_survives

end M5Pad
end Strips11
