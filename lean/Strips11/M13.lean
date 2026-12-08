/-
  **FLIP NORMAL FORM, THE PARITY LENS, AND A NEW INTERMEDIATE TARGET:**
  a per-action MULTIPLICITY bound `acnt π a ≤ C·n` implies `Witness.PolyPlans`
  (swarm `smwf8s5kq`, member m13, direction d16).

  ### §1  The parity lens

  In a shortest plan every step flips the value of its effect variable (a non-flipping step repeats
  a prefix state), hence the state after any prefix is determined by the initial state and the
  PARITY of the write counts:

      run_eq_parity :  run s π w = if wcnt π w % 2 = 0 then s w else !(s w).

  So `no_even_window`: no nonempty window of a shortest plan has ALL write counts even, i.e. the
  prefix parity vectors of a shortest plan are pairwise distinct and the plan is a simple path in
  the parity cube.  The VALUE data of a shortest plan is redundant: the plan is determined by its
  effect-variable word together with a choice of trigger at each step.

  ### §2  THE MULTIPLICITY TARGET

  `acnt π a` = number of occurrences of the action `a`.  Machine-checked here:

      acnt_le_wcnt          : acnt π a ≤ wcnt π a.eff.var
      sum_acnt_eq_length    : |π| = Σ_{a ∈ T.acts} acnt π a            (π a valid plan)
      acts_card_le          : |T.acts| ≤ 4n²

  Hence, if in every shortest plan of every self-free task every action of the task occurs at most
  `C·n` times, then `|π| = Σ_a acnt π a ≤ |T.acts|·C·n ≤ 4C·n³`, so

      polyPlans_of_multBound (C) (hC) :  MultBound C → Witness.PolyPlans      (p n = 4C·n³ + 2)
      minLen_le_of_multBound (C)      :  minLen T ≤ 4C·n³  for every self-free solvable T.

  ### §3  WHY THIS IS NEW: the record's multiplicity dead ends were about the LINEAR target

  `Strips11.M5Mult` and `Strips11.M7Mult` state "the action-multiplicity route to `P4n` is DEAD":
  the counting bound is `wcnt π v ≤ (#writers of v)·μ` with `#writers ≤ 4n`, so reaching the sharp
  LINEAR target `wcnt ≤ 4n` forces `μ = 1`, which fails at `n = 7` (an action occurs 5 times).
  M5Mult summarises: "the route's ceiling `4n·μ` is `Ω(n²)` — the trivial bound `|π| ≤ 4n²` and
  nothing better".

  **That ceiling is a POLYNOMIAL bound, and `PolyPlans` asks exactly for a polynomial bound.**  So
  the same route, evaluated against `PolyPlans` instead of `P4n`, is alive: a linear `μ` gives a
  CUBIC length bound and closes the question.  `MultBound C` is therefore a new, strictly weaker
  sufficient target, sitting below every linear-length target of the tree:

      wcnt π v ≤ c·n   (profile, T3)                 ⟹  MultBound c
      wcntV π v b ≤ C·n  (one-sided literal)         ⟹  MultBound (C+1)   [MultBound_of_wcntV]
      π.length ≤ c·n   (sum-of-laps T1, depth T2)    ⟹  MultBound c       [MultBound_of_length]
      MultBound C                                    ⟹  PolyPlans,

  the middle implication going through the tree's `Prov.count_le_wcntV`.  The natural concrete
  target is therefore `MultBound 2` (multiplicity at most `2n` per action).

  ### §4  The rate of the target is `Θ(n)` (COMPUTATION, not machine-checked)

  Exact BFS over the `2^n` state graph with a DP over the geodesic DAG, maximising the multiplicity
  of each action over ALL shortest solving plans, on the engine family:

  (a) `engine.py` instance (hub + alternating-track goal), n = 6..17:

      n          6   7   8   9  10  11  12  13  14  15  16  17
      minLen    16  38  41  65  70  96 103 131 140 170 181 213
      max mult   2   5   5   8   8  11  11  14  14  17  17  20
      max mult/n .33 .71 .62 .89 .80 1.0 .92 1.08 1.0 1.13 1.06 1.18

  (b) the farthest-state-goal engine instance of `M5Mult`/`M7Mult` (their `mult.py`, reproduced):

      n          6   7   8   9  10  11  12
      minLen    26  38  51  65  80  96 113
      max wcnt  11  15  19  23  27  31  35      (= 4n − 13)
      max mult   4   5   7   8  10  11  13      (max mult/n → 1.08)

  Both give multiplicity `≈ 1.1–1.2 n`, verified against brute-force enumeration of ALL shortest
  plans at n = 6, 7.  So `MultBound 1` is FALSE (n = 17: 20 > 17) and `MultBound 2` holds on the
  whole computed range; `4n` is *not* the multiplicity rate.  On (b), `wcnt v = 4n − 13` is spread
  over four writers each used `≈ n` times, which is exactly the mechanism of the counting bound.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/

import Strips11.P4nRoute
import Strips11.Bounds
import Strips11.M4Rung
import Strips11.M16Fiber
import Strips11.M10Cycle
import Strips11.M2Delta
import Strips11.Prov
import Strips11.TwoGoalAll

set_option maxHeartbeats 1000000

namespace Strips11
namespace M13

open Strips11.Witness

variable {n : ℕ}

/-! ## §1  Flip normal form and the parity lens -/

/-- **A plan with distinct prefix states has no idle step.** -/
theorem step_ne_self_of_prefInj {s : State (Fin n)} {a : Action (Fin n)}
    {t : List (Action (Fin n))} (h : FlipProfile.PrefInj s (a :: t)) : step s a ≠ s := by
  intro hc
  have hh : run s ((a :: t).take 0) = run s ((a :: t).take 1) := hc.symm
  have h01 := h 0 1 (by simp) (by simp) hh
  omega

/-- **In a plan with distinct prefix states every step flips its effect variable**: the value it
writes is the negation of the value the variable had. -/
theorem eff_val_eq_not {s : State (Fin n)} {a : Action (Fin n)} (h : step s a ≠ s) :
    a.eff.val = !(s a.eff.var) := by
  have hne : a.eff.val ≠ s a.eff.var := by
    intro he
    exact h (funext fun w => by
      by_cases hw : w = a.eff.var
      · subst hw; rw [TwoGoalAll.step_eff', he]
      · rw [TwoGoalAll.step_of_ne s a hw])
  revert hne
  cases a.eff.val <;> cases s a.eff.var <;> simp

/-- **`NoIdle` from distinct prefix states.** -/
theorem noIdle_of_prefInj {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : FlipProfile.PrefInj s π) : M2Delta.NoIdle s π := by
  induction π generalizing s with
  | nil => trivial
  | cons a t ih => exact ⟨step_ne_self_of_prefInj h, ih (FlipProfile.prefInj_tail h)⟩

/-- **THE PARITY LENS.**  After a plan with no idle step, the value of every variable is the initial
value flipped exactly when the number of writes of that variable is odd. -/
theorem run_eq_parity {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : M2Delta.NoIdle s π) (w : Fin n) :
    run s π w = if M2Delta.wcnt π w % 2 = 0 then s w else !(s w) := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      have hne : step s a ≠ s := h.1
      have htail : M2Delta.NoIdle (step s a) t := h.2
      have hih := ih htail
      rw [M2Delta.wcnt_cons']
      by_cases hw : a.eff.var = w
      · have hstepw : step s a w = a.eff.val := TwoGoalAll.step_of_eq s a hw.symm
        have hval : a.eff.val = !(s w) := by
          have := eff_val_eq_not hne
          rwa [hw] at this
        show run (step s a) t w = _
        rw [hih, hstepw]
        by_cases hp : M2Delta.wcnt t w % 2 = 0
        · rw [if_pos hp, if_pos hw, if_neg (by omega)]; exact hval
        · rw [if_neg hp, if_pos hw, if_pos (by omega)]; rw [hval]; simp
      · have hstepw : step s a w = s w := TwoGoalAll.step_of_ne s a (fun hh => hw hh.symm)
        show run (step s a) t w = _
        rw [hih, hstepw, if_neg hw]
        simp

/-- **A window whose write counts are all even is a no-op.** -/
theorem run_eq_self_of_forall_even {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : M2Delta.NoIdle s π) (hall : ∀ w, M2Delta.wcnt π w % 2 = 0) : run s π = s := by
  funext w
  rw [run_eq_parity h w, if_pos (hall w)]

/-- **NO EVEN WINDOW.**  In a plan with distinct prefix states, every nonempty window flips some
variable an odd number of times.  Equivalently: the prefix parity vectors are pairwise distinct, so
a shortest plan is a simple path in the parity cube. -/
theorem no_even_window {s : State (Fin n)} {α σ : List (Action (Fin n))}
    (hinj : FlipProfile.PrefInj s (α ++ σ)) (hni : M2Delta.NoIdle s (α ++ σ))
    (hσ : σ ≠ []) : ∃ w : Fin n, M2Delta.wcnt σ w % 2 = 1 := by
  by_contra h
  push Not at h
  have hall : ∀ w, M2Delta.wcnt σ w % 2 = 0 := fun w => by
    have := h w; omega
  have hni' : M2Delta.NoIdle (run s α) σ := M2Delta.noIdle_append_right α σ s hni
  have heq : run (run s α) σ = run s α := run_eq_self_of_forall_even hni' hall
  have hkey : run s ((α ++ σ).take α.length) = run s ((α ++ σ).take (α ++ σ).length) := by
    rw [List.take_left, List.take_length, Bounds.run_append]
    exact heq.symm
  have hlen := hinj α.length (α ++ σ).length (by simp) (le_refl _) hkey
  have hpos : 0 < σ.length := List.length_pos_of_ne_nil hσ
  simp only [List.length_append] at hlen
  omega

#print axioms Strips11.M13.run_eq_parity
#print axioms Strips11.M13.no_even_window

/-! ## §2  Multiplicity of one action -/

/-- Deprecated: actions of a valid plan belong to the task. -/
theorem mem_acts_of_valid {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → ∀ a ∈ π, a ∈ T.acts
  | s, [], _, a, ha => by simp at ha
  | s, b :: t, h, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact mem_acts_of_valid (T := T) h.2.2 a ha

/-- The length of a valid plan is the sum of the multiplicities of the task's actions. -/
theorem sum_acnt_eq_length (A : Finset (Action (Fin n))) (π : List (Action (Fin n)))
    (h : ∀ a ∈ π, a ∈ A) : ∑ a ∈ A, Prov.acnt π a = π.length := by
  induction π with
  | nil => simp [Prov.acnt]
  | cons z t ih =>
      have hz : z ∈ A := h z (by simp)
      have ht : ∀ a ∈ t, a ∈ A := fun a ha => h a (by simp [ha])
      have hstep : ∀ a ∈ A, Prov.acnt (z :: t) a = Prov.acnt t a + (if a = z then 1 else 0) := by
        intro a _
        rw [Prov.acnt_cons]
        by_cases hh : z = a
        · simp [hh]
        · simp [hh, Ne.symm hh]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih ht,
        Finset.sum_ite_eq' A z (fun _ => 1)]
      simp [hz]

/-- **A task has at most `4n²` actions**: an action is determined by its two literals, i.e. by four
coordinates. -/
theorem acts_card_le (T : Task (Fin n)) : T.acts.card ≤ 4 * n * n := by
  classical
  set f : Action (Fin n) → (Fin n × Bool) × (Fin n × Bool) :=
    fun a => ((a.pre.var, a.pre.val), (a.eff.var, a.eff.val)) with hf
  have hinj : ∀ a ∈ T.acts, ∀ b ∈ T.acts, f a = f b → a = b := by
    intro a _ b _ hab
    have h1 : a.pre.var = b.pre.var := by
      simpa [hf] using congrArg (fun t => t.1.1) hab
    have h2 : a.pre.val = b.pre.val := by
      simpa [hf] using congrArg (fun t => t.1.2) hab
    have h3 : a.eff.var = b.eff.var := by
      simpa [hf] using congrArg (fun t => t.2.1) hab
    have h4 : a.eff.val = b.eff.val := by
      simpa [hf] using congrArg (fun t => t.2.2) hab
    cases a with
    | mk pre eff =>
      cases b with
      | mk pre' eff' =>
        have hpre : pre = pre' := by
          cases pre; cases pre'; simp_all
        have heff : eff = eff' := by
          cases eff; cases eff'; simp_all
        rw [hpre, heff]
  calc T.acts.card = (T.acts.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ((Fin n × Bool) × (Fin n × Bool)) := Finset.card_le_univ _
    _ = 4 * n * n := by
        simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring

#print axioms Strips11.M13.sum_acnt_eq_length
#print axioms Strips11.M13.acts_card_le

/-- **THE ROUTE: a per-action multiplicity bound closes `PolyPlans`.**
If in every shortest plan of every self-free task each action of the task occurs at most `C·n` times
(`C ≥ 1`, `n ≥ 2`), then `PolyPlans` holds, with the explicit polynomial `p n = 4*C*n^3 + 2`. -/
theorem polyPlans_of_noSelf_mult_const (C : ℕ) (_hC : 1 ≤ C)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ a ∈ T.acts, Prov.acnt π a ≤ C * n) :
    Witness.PolyPlans := by
  let p : ℕ → ℕ := fun n => 4 * C * n ^ 3 + 2
  have hp : Witness.IsPoly p := by
    refine ⟨4 * C + 2, 3, fun m => ?_⟩
    have h1 : (m : ℕ) ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h1' := Nat.mul_le_mul_left (4 * C) h1
    have h2 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    show 4 * C * m ^ 3 + 2 ≤ (4 * C + 2) * (m + 1) ^ 3
    calc 4 * C * m ^ 3 + 2 ≤ 4 * C * (m + 1) ^ 3 + 2 * (m + 1) ^ 3 := by nlinarith
      _ = (4 * C + 2) * (m + 1) ^ 3 := by ring
  refine ⟨p, hp, fun n T hT => ?_⟩
  · by_cases hn : 2 ≤ n
    · -- pass to the self-free normal form, which preserves `minLen`
      have hns : M2Delta.NoSelf (M6SelfFree.sfTask hn T) := M6SelfFree.noSelf_sfTask hn T
      have hsol' : (M6SelfFree.sfTask hn T).Solvable := M6SelfFree.solvable_sfTask hn T hT
      obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol'
      have hmult : ∀ a ∈ (M6SelfFree.sfTask hn T).acts, Prov.acnt π a ≤ C * n :=
        fun a ha => h n hn _ hns π hπ hlen a ha
      have hsum : ∑ a ∈ (M6SelfFree.sfTask hn T).acts, Prov.acnt π a = π.length :=
        sum_acnt_eq_length _ π (fun a ha => mem_acts_of_valid hπ.1 a ha)
      have hcard : (M6SelfFree.sfTask hn T).acts.card ≤ 4 * n * n := acts_card_le _
      have hlen3 : π.length ≤ 4 * C * n ^ 3 := by
        rw [← hsum]
        calc ∑ a ∈ (M6SelfFree.sfTask hn T).acts, Prov.acnt π a
            ≤ ∑ a ∈ (M6SelfFree.sfTask hn T).acts, C * n := Finset.sum_le_sum hmult
          _ = (M6SelfFree.sfTask hn T).acts.card * (C * n) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (4 * n * n) * (C * n) := Nat.mul_le_mul_right _ hcard
          _ = 4 * C * n ^ 3 := by ring
      have hmin : Witness.minLen T = Witness.minLen (M6SelfFree.sfTask hn T) :=
        (M6SelfFree.minLen_sfTask hn T).symm
      obtain ⟨πT, hπT, hlenT⟩ := Witness.minLen_spec hT
      refine ⟨πT, hπT, ?_⟩
      show πT.length ≤ 4 * C * n ^ 3 + 2
      rw [hlenT, hmin, ← hlen]
      omega
    · -- n ≤ 1: only trivial tasks
      have hn1 : n ≤ 1 := by omega
      obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
      have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      refine ⟨π, hπ, ?_⟩
      show π.length ≤ 4 * C * n ^ 3 + 2
      rw [hlen]
      omega

#print axioms Strips11.M13.polyPlans_of_noSelf_mult_const

/-- Occurrences of `a` are counted among the steps writing `a.eff.var`. -/
theorem acnt_le_wcnt (π : List (Action (Fin n))) (a : Action (Fin n)) :
    Prov.acnt π a ≤ M2Delta.wcnt π a.eff.var := by
  induction π with
  | nil => simp [Prov.acnt, M2Delta.wcnt]
  | cons z t ih =>
      rw [Prov.acnt_cons, M2Delta.wcnt_cons']
      by_cases hz : z = a
      · subst hz; simp only [if_pos rfl, if_pos rfl]; omega
      · simp only [if_neg hz]; omega

#print axioms Strips11.M13.acnt_le_wcnt

/-- **The hierarchy**: a linear profile bound `wcnt ≤ c·n` (the tree's `P4n` target) implies the
multiplicity bound with the same constant, so §2's route is available from the sharp target. -/
theorem mult_bound_of_wcnt_bound {c : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, M2Delta.wcnt π v ≤ c * n) :
    ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ a ∈ T.acts, Prov.acnt π a ≤ c * n := by
  intro n hn T hT π hπ hlen a _
  have h1 : Prov.acnt π a ≤ M2Delta.wcnt π a.eff.var := acnt_le_wcnt π a
  exact le_trans h1 (h n hn T hT π hπ hlen a.eff.var)

#print axioms Strips11.M13.mult_bound_of_wcnt_bound

/-! ## §3  The target, packaged -/

/-- **THE MULTIPLICITY TARGET.**  Every action of a self-free task occurs at most `C·n` times in
every shortest solving plan (`n ≥ 2`).  This is implied by the tree's linear profile bound
`wcnt π v ≤ C·n` (`MultBound_of_wcnt`) and implies `PolyPlans` (`polyPlans_of_multBound`). -/
def MultBound (C : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
    ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
    ∀ a ∈ T.acts, Prov.acnt π a ≤ C * n

/-- **`MultBound C` closes `PolyPlans`** at the explicit polynomial `p n = 4C·n³ + 2`. -/
theorem polyPlans_of_multBound (C : ℕ) (hC : 1 ≤ C) (h : MultBound C) : Witness.PolyPlans :=
  polyPlans_of_noSelf_mult_const C hC h

#print axioms Strips11.M13.polyPlans_of_multBound

/-- The profile target implies the multiplicity target at the same constant. -/
theorem MultBound_of_wcnt {c : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, M2Delta.wcnt π v ≤ c * n) : MultBound c :=
  mult_bound_of_wcnt_bound h

#print axioms Strips11.M13.MultBound_of_wcnt

/-- **The one-sided (value-resolved) station.**  If every literal of every variable is written at
most `C·n` times in every shortest plan, then every action occurs at most `(C+1)·n` times. -/
theorem MultBound_of_wcntV {C : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, ∀ b : Bool, Prov.wcntV π v b ≤ C * n) : MultBound (C + 1) := by
  intro n hn T hT π hπ hlen a ha
  have hbase := Prov.count_le_wcntV (T := T) a π T.init hπ.1
    (DetEffect.noOpFree_of_shortest hπ hlen)
  have hnv := h n hn T hT π hπ hlen a.eff.var (!a.eff.val)
  have hdrop : (if T.init a.eff.var = a.eff.val then 0 else 1) ≤ 1 := by split <;> omega
  calc Prov.acnt π a
      ≤ (if T.init a.eff.var = a.eff.val then 0 else 1) + Prov.wcntV π a.eff.var !a.eff.val := hbase
    _ ≤ 1 + C * n := by omega
    _ ≤ (C + 1) * n := by
        have hn1 : 1 ≤ n := by omega
        nlinarith

#print axioms Strips11.M13.MultBound_of_wcntV

/-- **Any linear LENGTH bound implies the multiplicity bound with the same constant**: every action
of the plan is a step of the plan.  So `MultBound` sits below every linear-length target of the tree
(`T1` sum-of-laps gives `π.length ≤ (c+1)·n`, `T2`/`T3` give linear length through the profile). -/
theorem MultBound_of_length {c : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      π.length ≤ c * n) : MultBound c := by
  intro n hn T hT π hπ hlen a ha
  have h1 : Prov.acnt π a ≤ π.length := by
    rw [Prov.acnt]; exact List.length_filter_le _ _
  exact le_trans h1 (h n hn T hT π hπ hlen)

#print axioms Strips11.M13.MultBound_of_length

/-- **The per-task form**: `MultBound C` bounds the shortest plan length of every self-free task by
`4C·n³`. -/
theorem minLen_le_of_multBound {C : ℕ} (h : MultBound C) {T : Task (Fin n)}
    (hns : M2Delta.NoSelf T) (hn : 2 ≤ n) (hsol : T.Solvable) :
    Witness.minLen T ≤ 4 * C * n ^ 3 := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  have hmult : ∀ a ∈ T.acts, Prov.acnt π a ≤ C * n := h n hn T hns π hπ hlen
  have hsum : ∑ a ∈ T.acts, Prov.acnt π a = π.length :=
    sum_acnt_eq_length _ π (fun a ha => mem_acts_of_valid hπ.1 a ha)
  have hcard : T.acts.card ≤ 4 * n * n := acts_card_le T
  rw [← hlen, ← hsum]
  calc ∑ a ∈ T.acts, Prov.acnt π a ≤ ∑ a ∈ T.acts, C * n := Finset.sum_le_sum hmult
    _ = T.acts.card * (C * n) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * n * n) * (C * n) := Nat.mul_le_mul_right _ hcard
    _ = 4 * C * n ^ 3 := by ring

#print axioms Strips11.M13.minLen_le_of_multBound

/-! ## §5  Two machine-checked instances of the target (so it is not vacuous) -/

/-- **Every action occurs at most `3n` times when the goal has at most one literal.**  In that class
the tree's `Bounds.minLen_le_two_n_add_one` gives `minLen T ≤ 2n + 1`, so no action can be used more
often than that (no `NoSelf` hypothesis is needed). -/
theorem mult_bound_single_goal {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (hcard : T.goal.card ≤ 1)
    (a : Action (Fin n)) : Prov.acnt π a ≤ 3 * n := by
  have h1 : Prov.acnt π a ≤ π.length := by
    rw [Prov.acnt]; exact List.length_filter_le _ _
  have h2 : π.length ≤ 2 * n + 1 := by
    rw [hlen]; exact Bounds.minLen_le_two_n_add_one T ⟨π, hsol⟩ hcard
  have hn1 : (a.eff.var.val : ℕ) < n := a.eff.var.isLt
  omega

#print axioms Strips11.M13.mult_bound_single_goal

/-- **`MultBound 4` holds on the whole range `n ≤ 5`**, for every task (not only self-free ones):
`FlipProfile.wcnt_le_two_pow_sub_one` gives `wcnt ≤ 2^(n-1) ≤ 4n` there. -/
theorem mult_bound_of_le_five (hn5 : n ≤ 5) {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (a : Action (Fin n)) :
    Prov.acnt π a ≤ 4 * n := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.eff.var.isLt
  have h1 : Prov.acnt π a ≤ M2Delta.wcnt π a.eff.var := acnt_le_wcnt π a
  have h2 : M2Delta.wcnt π a.eff.var ≤ 4 * n := M4Rung.wcnt_le_four_mul_of_le_five (by omega) hn5 hsol hlen _
  omega

#print axioms Strips11.M13.mult_bound_of_le_five

/-! ## §6  Relaxing the record's BEST target (`T1`) from linear to QUADRATIC

  `M16Fiber.polyPlans_of_sum_laps` (addendum 333, the record's best target) asks for
  `Σ_{i∈G} laps π i ≤ c·n` on the deepest profile-carrying chains.  For closing `PolyPlans` the
  LINEAR form is not needed: `wcnt_le_terms_add_sum_laps` gives `wcnt π v ≤ #terminals + Σ`,
  `#terminals ≤ n` (`Justify.card_terms_le`), so a QUADRATIC sum-of-laps bound gives the quadratic
  profile bound `wcnt π v ≤ n + c·n²` and hence a cubic length bound.  On the engine that sum is
  `≤ 6n` (addendum 333), so the quadratic form has a full factor `n` of slack. -/

/-- **THE QUADRATIC SUM-OF-LAPS TARGET CLOSES `PolyPlans`.**  Same hypothesis as
`M16Fiber.polyPlans_of_sum_laps`, with `c·n²` in place of `c·n`. -/
theorem polyPlans_of_sum_laps_quadratic (c : ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, Justify.wvar π i = v ∧ ∀ j : Fin π.length, Justify.wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → Justify.lev π j ≤ Justify.lev π i) ∧
          (∀ i : Fin π.length, Justify.wvar π i = v →
            ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, Justify.laps π i) ≤ c * n ^ 2) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => n + c * n ^ 2 + 2, ⟨c + 3, 2, fun m => ?_⟩, ?_⟩
  · show m + c * m ^ 2 + 2 ≤ (c + 3) * (m + 1) ^ 2
    have h1 : c * m ^ 2 ≤ c * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) 2)
    have h2 : m + 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith [Nat.zero_le m]
    have h3 : (c + 3) * (m + 1) ^ 2 = c * (m + 1) ^ 2 + 3 * (m + 1) ^ 2 := by ring
    omega
  · intro n T hsol
    by_cases hn : 2 ≤ n
    · obtain ⟨π, hπ, hlen, hw⟩ :=
        P4nRoute.exists_shortest_profile_of_noSelf_forall hn (fun n => n + c * n ^ 2 + 2)
          (fun T hT π hπ hlen v => by
            obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hπ hlen v
            have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
            have h2 : (Finset.univ.filter (fun t : Fin π.length => Justify.justR π t = none)).card ≤ n :=
              Justify.card_terms_le π (M16Fiber.justified_of_shortest hπ hlen)
            omega) T hsol
      exact ⟨π, hπ, hlen, hw⟩
    · have hn1 : n ≤ 1 := by omega
      obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
      have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      refine ⟨π, hπ, hlen, fun v => ?_⟩
      have hw : M2Delta.wcnt π v ≤ π.length := by
        rw [M2Delta.wcnt]; exact List.length_filter_le _ _
      show M2Delta.wcnt π v ≤ n + c * n ^ 2 + 2
      omega

#print axioms Strips11.M13.polyPlans_of_sum_laps_quadratic

/-! ## §7  The weakest form of the multiplicity route: an AVERAGE multiplicity bound -/

/-- **The average form.**  `minLen T ≤ C·n·|T.acts|` on every self-free task.  Weaker than
`MultBound C` (which bounds the maximum multiplicity) and already sufficient: `|T.acts| ≤ 4n²`
makes it cubic. -/
def AvgMultBound (C : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
    ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
    π.length ≤ C * n * T.acts.card

/-- `MultBound C` implies the average form (`|π| = Σ_{a∈acts} acnt π a`). -/
theorem AvgMultBound_of_multBound {C : ℕ} (h : MultBound C) : AvgMultBound C := by
  intro n hn T hT π hπ hlen
  have hsum : ∑ a ∈ T.acts, Prov.acnt π a = π.length :=
    sum_acnt_eq_length _ π (fun a ha => mem_acts_of_valid hπ.1 a ha)
  have hmult : ∀ a ∈ T.acts, Prov.acnt π a ≤ C * n := h n hn T hT π hπ hlen
  rw [← hsum]
  calc ∑ a ∈ T.acts, Prov.acnt π a ≤ ∑ a ∈ T.acts, C * n := Finset.sum_le_sum hmult
    _ = T.acts.card * (C * n) := by rw [Finset.sum_const, smul_eq_mul]
    _ = C * n * T.acts.card := by ring

#print axioms Strips11.M13.AvgMultBound_of_multBound

/-- **The average multiplicity bound closes `PolyPlans`** at `p n = 4C·n³ + 2`. -/
theorem polyPlans_of_avgMultBound (C : ℕ) (_hC : 1 ≤ C) (h : AvgMultBound C) :
    Witness.PolyPlans := by
  let p : ℕ → ℕ := fun n => 4 * C * n ^ 3 + 2
  have hp : Witness.IsPoly p := by
    refine ⟨4 * C + 2, 3, fun m => ?_⟩
    have h1 : (m : ℕ) ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h1' := Nat.mul_le_mul_left (4 * C) h1
    have h2 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    show 4 * C * m ^ 3 + 2 ≤ (4 * C + 2) * (m + 1) ^ 3
    calc 4 * C * m ^ 3 + 2 ≤ 4 * C * (m + 1) ^ 3 + 2 * (m + 1) ^ 3 := by nlinarith
      _ = (4 * C + 2) * (m + 1) ^ 3 := by ring
  refine ⟨p, hp, fun n T hT => ?_⟩
  by_cases hn : 2 ≤ n
  · have hns : M2Delta.NoSelf (M6SelfFree.sfTask hn T) := M6SelfFree.noSelf_sfTask hn T
    have hsol' : (M6SelfFree.sfTask hn T).Solvable := M6SelfFree.solvable_sfTask hn T hT
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol'
    have hlen' : π.length ≤ C * n * (M6SelfFree.sfTask hn T).acts.card := h n hn _ hns π hπ hlen
    have hcard : (M6SelfFree.sfTask hn T).acts.card ≤ 4 * n * n := acts_card_le _
    have hmin : Witness.minLen T = Witness.minLen (M6SelfFree.sfTask hn T) :=
      (M6SelfFree.minLen_sfTask hn T).symm
    obtain ⟨πT, hπT, hlenT⟩ := Witness.minLen_spec hT
    refine ⟨πT, hπT, ?_⟩
    show πT.length ≤ 4 * C * n ^ 3 + 2
    rw [hlenT, hmin, ← hlen]
    have : C * n * (M6SelfFree.sfTask hn T).acts.card ≤ C * n * (4 * n * n) :=
      Nat.mul_le_mul_left _ hcard
    nlinarith
  · have hn1 : n ≤ 1 := by omega
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
    have hb := ClassMax.minLen_le_two_pow_sub_one T hT
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    refine ⟨π, hπ, ?_⟩
    show π.length ≤ 4 * C * n ^ 3 + 2
    rw [hlen]
    omega

#print axioms Strips11.M13.polyPlans_of_avgMultBound

/-! ## §8  A machine-checked CLASS instance of the target: the acyclic-`Dep'` class -/

/-- **`MultBound 1` on the class where no `Dep'`-cycle passes through the effect variable.**  With
`M10Cycle.wcnt_le_n_of_noCycle` (`wcnt π v ≤ n` there), every action writing such a variable occurs
at most `n` times in every shortest plan. -/
theorem mult_bound_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (a : Action (Fin n))
    (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) a.eff.var a.eff.var) :
    Prov.acnt π a ≤ n := by
  have h1 : Prov.acnt π a ≤ M2Delta.wcnt π a.eff.var := acnt_le_wcnt π a
  have h2 : M2Delta.wcnt π a.eff.var ≤ n :=
    M10Cycle.wcnt_le_n_of_noCycle hsol.1 (M16Fiber.justified_of_shortest hsol hlen) hcyc
  omega

#print axioms Strips11.M13.mult_bound_of_noCycle

/-! ## §9  The polynomial form of the sum-of-laps relaxation -/

/-- **ANY polynomial sum-of-laps bound closes `PolyPlans`.**  Same `G`-hypothesis as
`M16Fiber.polyPlans_of_sum_laps`, with `c·n` replaced by an arbitrary polynomial `q n`. -/
theorem polyPlans_of_sum_laps_poly (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, Justify.wvar π i = v ∧ ∀ j : Fin π.length, Justify.wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → Justify.lev π j ≤ Justify.lev π i) ∧
          (∀ i : Fin π.length, Justify.wvar π i = v →
            ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, Justify.laps π i) ≤ q n) :
    Witness.PolyPlans := by
  have hid : Witness.IsPoly (fun n => n) := ⟨1, 1, fun m => by simp⟩
  have hp : Witness.IsPoly (fun n => n + q n + 2) := (hid.add hq).add (Witness.IsPoly.const 2)
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => n + q n + 2, hp, fun n T hsol => ?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨π, hπ, hlen, hw⟩ :=
      P4nRoute.exists_shortest_profile_of_noSelf_forall hn (fun n => n + q n + 2)
        (fun T hT π hπ hlen v => by
          obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hπ hlen v
          have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
          have h2 : (Finset.univ.filter (fun t : Fin π.length => Justify.justR π t = none)).card ≤ n :=
            Justify.card_terms_le π (M16Fiber.justified_of_shortest hπ hlen)
          omega) T hsol
    exact ⟨π, hπ, hlen, hw⟩
  · have hn1 : n ≤ 1 := by omega
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hw : M2Delta.wcnt π v ≤ π.length := by
      rw [M2Delta.wcnt]; exact List.length_filter_le _ _
    show M2Delta.wcnt π v ≤ n + q n + 2
    omega

#print axioms Strips11.M13.polyPlans_of_sum_laps_poly


/-! ### Axiom audit for every theorem of this file -/

#print axioms Strips11.M13.step_ne_self_of_prefInj
#print axioms Strips11.M13.eff_val_eq_not
#print axioms Strips11.M13.noIdle_of_prefInj
#print axioms Strips11.M13.run_eq_parity
#print axioms Strips11.M13.run_eq_self_of_forall_even
#print axioms Strips11.M13.no_even_window
#print axioms Strips11.M13.mem_acts_of_valid
#print axioms Strips11.M13.sum_acnt_eq_length
#print axioms Strips11.M13.acts_card_le
#print axioms Strips11.M13.polyPlans_of_noSelf_mult_const
#print axioms Strips11.M13.acnt_le_wcnt
#print axioms Strips11.M13.mult_bound_of_wcnt_bound
#print axioms Strips11.M13.polyPlans_of_multBound
#print axioms Strips11.M13.MultBound_of_wcnt
#print axioms Strips11.M13.MultBound_of_wcntV
#print axioms Strips11.M13.MultBound_of_length
#print axioms Strips11.M13.minLen_le_of_multBound
#print axioms Strips11.M13.mult_bound_single_goal
#print axioms Strips11.M13.mult_bound_of_le_five
#print axioms Strips11.M13.polyPlans_of_sum_laps_quadratic
#print axioms Strips11.M13.AvgMultBound_of_multBound
#print axioms Strips11.M13.polyPlans_of_avgMultBound
#print axioms Strips11.M13.mult_bound_of_noCycle
#print axioms Strips11.M13.polyPlans_of_sum_laps_poly

end M13
end Strips11
