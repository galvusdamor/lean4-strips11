/-
  quadT is an EXACT all-n law at constant 1/2: minLen = tri(n-1) even, tri(n-2) odd, and minLen < tri n (swarm smw5haei1 m3; addendum 177).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **`quadT` IS NOW AN EXACT ALL-`n` LAW AT LEADING CONSTANT 1/2** (swarm smw5haei1, member m3;
  addendum 177).  This closes the upper half that `QuadLaw` left open.

      quadT_minLen_even :  Even n, 2 <= n  ->  minLen (quadT n) = tri (n-1)
      quadT_minLen_odd  :  Odd  n, 2 <= n  ->  minLen (quadT n) = tri (n-2)
      quadT_lt_acyclic_cap :  minLen (quadT n) < tri n

  `QuadLaw` gave the matching LOWER bounds (`tri(n-1) <= minLen` at even n, `tri(n-2)` at odd n);
  the upper bounds come from a phase construction: with `ng = n-2` (even) / `n-3` (odd), for
  `j = ng` down to 0 do one phase writing `x_0, x_1, ..., x_j` all `:= altVal j` ASCENDING (`j+1`
  writes); phase `j+1` leaves `x_0 = !altVal j` so the `flipTo` at `x_0` fires, and each copyTo at
  `x_i` reads `x_{i-1} = altVal j` left by the previous write.  Phases total
  `sum_{j<=ng} (j+1) = tri(ng+1)` = the lower bound, so equality.  The assistant's own BFS agrees at
  n = 3..18.

  `quadT_lt_acyclic_cap` is the sharp qualitative content: the optimum is STRICTLY BELOW `tri n`, so
  `quadT` witnesses that the acyclic cap `tri(|effVars|)` is sharp (attained, `AcycCalib.tri_attained`
  gives 15 at n = 6) but NOT saturated by every acyclic task -- attainment needs the `m = k`
  goal-count regime (`Consume.goalVars_eq_of_tri`).

  SCOPE: `quadT`'s `D` is the one-way path with `x_0` self-loops, i.e. the ACYCLIC regime.  This pins
  the constant and the parity defect of `tri n`; it is NOT a single-class result.  (The single-class
  laws are `M7Ring`, the copy/flip invariant in `TransportChain`, and the closed-track values.)

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE EXACT ALL-`n` LAW FOR `quadT`: `minLen = tri(n-1)` at even `n`, `tri(n-2)` at odd `n`**
  (swarm smw5haei1, member m3).

      quadT_minLen_even :  Even n -> 2 <= n -> minLen (quadT n h) = tri (n-1)
      quadT_minLen_odd  :  Odd  n -> 2 <= n -> minLen (quadT n h) = tri (n-2)

  `QuadFamily`/`QuadLaw` proved the bracket `tri (n-2) <= minLen (quadT n) <= tri n` and then
  sharpened the LOWER end to `tri (n-1)` at even `n` (`quad_minLen_ge_even`,
  `quad_minLen_ge_odd`), leaving the UPPER end open -- QuadLaw's own closing note says
  "sharpening the upper bound is now the open half".  This module closes it, so the family's
  optimum is an EXACT all-`n` law at leading constant `1/2`.

  The parametric optimal plan.  Let `ng` be the largest even index with `ng <= n-2`, i.e. `n-2`
  for even `n` and `n-3` for odd `n`.  For `j = ng, ng-1, ..., 0` run one PHASE: write
  `x_0 := altVal j`, then `x_1 := altVal j`, ..., then `x_j := altVal j`, ascending.  Each of
  these is a legal action of `quadT`: the first is `flipTo` (guarded by `x_0 = !altVal j`, true
  because phase `j+1` just wrote `x_0 := altVal (j+1) = !altVal j`), every later one is the copy
  `copyTo (altVal j) x_i`, guarded by `x_{i-1} = altVal j`, which the previous write of the same
  phase just established.  Phase `j` costs exactly `j+1`, the phases sum to
  `tri (ng+1) = tri (n-1)` (even) or `tri (n-2)` (odd), and after phase `j` the state is
  `lvl j`: a constant block `altVal j` on `0..j` over the alternating pattern above it, so after
  the last phase the goal holds.

  MECHANISM, and why it is the triangular number: the copy at `x_i` can only transfer the value
  that currently sits at `x_{i-1}`, so to reach the alternating goal the plan must re-write an
  ever-longer prefix; phase `j` is the `j+1` writes needed to flip the parity of the whole block
  `0..j` once the pattern above it is already right.  Building from the TOP down (`ng` first) is
  what makes each phase independent of the ones after it.

  This is a calibration, not the open statement: `quadT`'s read->write digraph is the one-way
  path `0 -> 1 -> ... -> n-1` (cyclic only through the `x_0` self-loops), so the family lies in
  the ACYCLIC regime and the value is BELOW the acyclic cap `tri (|effVars|) = tri n`.  What it
  pins is the exact constant of the tree's highest-lower-bound family and the parity correction
  `n-1`, which is the exact defect of `tri n` on this family.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.QuadLaw

namespace Strips11
namespace Quad

variable {n : ℕ}

/-! ### The level state -/

/-- The state whose block `0..j` is constantly `altVal j` and whose entries above `j` carry the
alternating pattern (and `false` above `n-2`). -/
noncomputable def lvl (j : ℕ) : State (Fin n) :=
  fun i => if (i : ℕ) ≤ j then altVal j else if (i : ℕ) ≤ n - 2 then altVal (i : ℕ) else false

/-- Overwrite the prefix `0..i` with the constant `b`. -/
noncomputable def wpfx (s : State (Fin n)) (i : ℕ) (b : Bool) : State (Fin n) :=
  fun v => if (v : ℕ) ≤ i then b else s v

theorem wpfx_le (s : State (Fin n)) (i : ℕ) (b : Bool) {v : Fin n} (hv : (v : ℕ) ≤ i) :
    wpfx s i b v = b := by
  simp [wpfx, hv]

theorem wpfx_gt (s : State (Fin n)) (i : ℕ) (b : Bool) {v : Fin n} (hv : ¬ (v : ℕ) ≤ i) :
    wpfx s i b v = s v := by
  simp [wpfx, hv]

theorem lvl_self {j : ℕ} {v : Fin n} (hv : (v : ℕ) ≤ j) : lvl j v = altVal j := by
  simp [lvl, hv]

theorem lvl_up {j : ℕ} {v : Fin n} (hv : ¬ (v : ℕ) ≤ j) :
    lvl j v = if (v : ℕ) ≤ n - 2 then altVal (v : ℕ) else false := by
  simp [lvl, hv]

theorem lvl_zero_val (h : 0 < n) : lvl (n := n) 0 ⟨0, h⟩ = true := by
  have h0 : ((⟨0, h⟩ : Fin n) : ℕ) = 0 := rfl
  rw [lvl_self (v := ⟨0, h⟩) (le_of_eq h0.symm)]
  exact altVal_zero

theorem lvl_succ_val (h : 0 < n) (j : ℕ) : lvl (n := n) (j + 1) ⟨0, h⟩ = !altVal j := by
  have h0 : ((⟨0, h⟩ : Fin n) : ℕ) = 0 := rfl
  rw [lvl_self (v := ⟨0, h⟩) (by rw [h0]; exact Nat.zero_le _)]
  exact altVal_succ j

/-- One phase moves the level state down by one: overwriting `0..j` with `altVal j`. -/
theorem lvl_step {j : ℕ} (hj : j + 1 ≤ n - 2 ∨ altVal (j + 1) = false) :
    wpfx (lvl (n := n) (j + 1)) j (altVal j) = lvl (n := n) j := by
  funext v
  by_cases hv : (v : ℕ) ≤ j
  · rw [wpfx_le _ _ _ hv, lvl_self hv]
  · rw [wpfx_gt _ _ _ hv]
    by_cases hv2 : (v : ℕ) ≤ j + 1
    · have hveq : (v : ℕ) = j + 1 := by omega
      have hleft : lvl (n := n) (j + 1) v = altVal (j + 1) := lvl_self hv2
      rw [hleft, lvl_up hv]
      by_cases hv3 : (v : ℕ) ≤ n - 2
      · rw [if_pos hv3, hveq]
      · rw [if_neg hv3]
        have hfalse : altVal (j + 1) = false := by
          rcases hj with h1 | h2
          · omega
          · exact h2
        rw [hfalse]
    · rw [lvl_up hv2, lvl_up hv]

/-- The level state `K+1` is the initial state `0^n`. -/
theorem lvl_init {K : ℕ} (hKe : Even K)
    (hKb : ∀ v : ℕ, K + 1 < v → v ≤ n - 2 → altVal v = false) :
    lvl (n := n) (K + 1) = (fun _ => false : State (Fin n)) := by
  funext v
  by_cases hv : (v : ℕ) ≤ K + 1
  · have hodd : Odd (K + 1) := by
      obtain ⟨m, hm⟩ := hKe
      exact ⟨m, by omega⟩
    rw [lvl_self hv, altVal_odd hodd]
  · have hv' : K + 1 < (v : ℕ) := by omega
    by_cases hv3 : (v : ℕ) ≤ n - 2
    · rw [lvl_up hv, if_pos hv3, hKb (v : ℕ) hv' hv3]
    · rw [lvl_up hv, if_neg hv3]

/-! ### The phase: ascending block writes -/

/-- The phase list `x_0 := b, x_1 := b, ..., x_i := b`, in that (ascending) order. -/
def fillUp (b : Bool) : (i : ℕ) → i < n → List (Action (Fin n))
  | 0, hi => [flipTo hi (!b) b]
  | (k + 1), hi => fillUp b k (by omega) ++ [copyTo b ⟨k + 1, hi⟩]

theorem fillUp_zero (b : Bool) (hi : 0 < n) :
    fillUp (n := n) b 0 hi = [flipTo hi (!b) b] := rfl

theorem fillUp_succ (b : Bool) (k : ℕ) (hi : k + 1 < n) :
    fillUp (n := n) b (k + 1) hi
      = fillUp (n := n) b k (by omega) ++ [copyTo b ⟨k + 1, hi⟩] := rfl

theorem fillUp_length (b : Bool) : ∀ (i : ℕ) (hi : i < n),
    (fillUp (n := n) b i hi).length = i + 1
  | 0, hi => rfl
  | (k + 1), hi => by
      rw [fillUp_succ, List.length_append, fillUp_length b k (by omega), List.length_singleton]

theorem copyTo_pre (b : Bool) (i : ℕ) (hi : i + 1 < n) :
    (copyTo (n := n) b ⟨i + 1, hi⟩).pre = (⟨⟨i, by omega⟩, b⟩ : Lit (Fin n)) := by
  apply Lit.mk.injEq _ _ _ _ |>.mpr
  refine ⟨?_, rfl⟩
  apply Fin.ext
  show ((i + 1) - 1) = i
  omega

/-- Applying `State.set` is a conditional overwrite. -/
theorem set_apply (s : State (Fin n)) (l : Lit (Fin n)) (v : Fin n) :
    s.set l v = if v = l.var then l.val else s v := rfl

/-- Copying the freshly written value one step up: the block write and a copy compose. -/
theorem wpfx_step (s : State (Fin n)) (i : ℕ) (b : Bool) (hi : i + 1 < n) :
    step (wpfx s i b) (copyTo (n := n) b ⟨i + 1, hi⟩) = wpfx s (i + 1) b := by
  funext v
  show (if v = (⟨i + 1, hi⟩ : Fin n) then b else wpfx s i b v)
      = (if (v : ℕ) ≤ i + 1 then b else s v)
  by_cases hv : v = (⟨i + 1, hi⟩ : Fin n)
  · subst hv
    rw [if_pos rfl, if_pos (le_refl (i + 1))]
  · rw [if_neg hv]
    by_cases hv2 : (v : ℕ) ≤ i
    · rw [wpfx_le _ _ _ hv2, if_pos (by omega)]
    · rw [wpfx_gt _ _ _ hv2, if_neg (by
        intro hh
        refine hv (Fin.ext ?_)
        have h2 : ((⟨i + 1, hi⟩ : Fin n) : ℕ) = i + 1 := rfl
        omega)]

theorem fillUp_run (h : 0 < n) (b : Bool) :
    ∀ (i : ℕ) (hi : i < n) (s : State (Fin n)), s ⟨0, h⟩ = !b →
      (quadT n h).Valid s (fillUp (n := n) b i hi) ∧
        run s (fillUp (n := n) b i hi) = wpfx s i b
  | 0, hi, s, hs => by
      have hval : (quadT n h).Valid s (fillUp (n := n) b 0 hi) := by
        rw [fillUp_zero]
        have hmem : flipTo h (!b) b ∈ (quadT n h).acts := flipTo_mem h (!b) b
        have hsat : s.Sat (flipTo h (!b) b).pre := by
          show s (⟨0, h⟩ : Fin n) = !b
          exact hs
        exact ⟨hmem, hsat, trivial⟩
      refine ⟨hval, ?_⟩
      rw [fillUp_zero]
      show step s (flipTo h (!b) b) = wpfx s 0 b
      funext v
      by_cases hv : (v : ℕ) ≤ 0
      · have hveq : v = ⟨0, h⟩ := by
          apply Fin.ext
          have hvv : (v : ℕ) = 0 := by omega
          rw [hvv]
        rw [wpfx_le _ _ _ hv, hveq]
        show s.set (⟨⟨0, h⟩, b⟩ : Lit (Fin n)) ⟨0, h⟩ = b
        exact State.set_same s _
      · rw [wpfx_gt _ _ _ hv]
        have hne : v ≠ (⟨0, h⟩ : Fin n) := by
          intro hh
          rw [hh] at hv
          exact hv (Nat.zero_le _)
        show s.set (⟨⟨0, h⟩, b⟩ : Lit (Fin n)) v = s v
        exact State.set_other s _ hne
  | (k + 1), hi, s, hs => by
      have hpre : (quadT n h).Valid s (fillUp (n := n) b k (by omega)) ∧
          run s (fillUp (n := n) b k (by omega)) = wpfx s k b :=
        fillUp_run h b k (by omega) s hs
      have hlast : (quadT n h).Valid (run s (fillUp (n := n) b k (by omega)))
          [copyTo b ⟨k + 1, hi⟩] := by
        refine ⟨copyTo_mem h b ⟨k + 1, hi⟩, ?_, trivial⟩
        rw [copyTo_pre, hpre.2]
        exact wpfx_le s k b (le_of_eq rfl)
      refine ⟨?_, ?_⟩
      · rw [fillUp_succ]
        exact (valid_append' (quadT n h) s _ _).mpr ⟨hpre.1, hlast⟩
      · rw [fillUp_succ, run_append', hpre.2]
        show step (wpfx s k b) (copyTo b ⟨k + 1, hi⟩) = wpfx s (k + 1) b
        exact wpfx_step s k b hi

/-! ### The level state as a run of phases -/

theorem lvl_phase (h : 0 < n) {j : ℕ} (hj : j < n)
    (hstep : wpfx (lvl (n := n) (j + 1)) j (altVal j) = lvl (n := n) j) :
    (quadT n h).Valid (lvl (n := n) (j + 1)) (fillUp (n := n) (altVal j) j hj) ∧
      run (lvl (n := n) (j + 1)) (fillUp (n := n) (altVal j) j hj) = lvl (n := n) j := by
  have hup := fillUp_run (n := n) h (altVal j) j hj (lvl (n := n) (j + 1)) (lvl_succ_val h j)
  exact ⟨hup.1, by rw [hup.2, hstep]⟩

/-- The whole plan: the phases `j, j-1, ..., 0`. -/
def planDn : (j : ℕ) → j < n → List (Action (Fin n))
  | 0, hj => fillUp (n := n) (altVal 0) 0 hj
  | (k + 1), hj => fillUp (n := n) (altVal (k + 1)) (k + 1) hj ++ planDn k (by omega)

theorem planDn_zero (hj : 0 < n) :
    planDn (n := n) 0 hj = fillUp (n := n) (altVal 0) 0 hj := rfl

theorem planDn_succ (k : ℕ) (hj : k + 1 < n) :
    planDn (n := n) (k + 1) hj
      = fillUp (n := n) (altVal (k + 1)) (k + 1) hj ++ planDn (n := n) k (by omega) := rfl

theorem planDn_length : ∀ (j : ℕ) (hj : j < n),
    (planDn (n := n) j hj).length = tri (j + 1)
  | 0, hj => by
      rw [planDn_zero, fillUp_length]
      rfl
  | (k + 1), hj => by
      rw [planDn_succ, List.length_append, fillUp_length, planDn_length k (by omega)]
      rw [tri_succ (k + 1)]
      omega

theorem planDn_spec (h : 0 < n) :
    ∀ (j : ℕ) (hj : j < n),
      (∀ i : ℕ, i ≤ j → wpfx (lvl (n := n) (i + 1)) i (altVal i) = lvl (n := n) i) →
      (quadT n h).Valid (lvl (n := n) (j + 1)) (planDn (n := n) j hj) ∧
        run (lvl (n := n) (j + 1)) (planDn (n := n) j hj) = lvl (n := n) 0
  | 0, hj, hst => by
      have hph := lvl_phase (n := n) h hj (hst 0 (Nat.zero_le _))
      rw [planDn_zero]
      exact hph
  | (k + 1), hj, hst => by
      have hhead := lvl_phase (n := n) h (j := k + 1) hj (hst (k + 1) (Nat.le_refl _))
      have htail := planDn_spec h k (by omega) (fun i hi => hst i (by omega))
      rw [planDn_succ]
      refine ⟨(valid_append' (quadT n h) _ _ _).mpr ⟨hhead.1, ?_⟩, ?_⟩
      · rw [hhead.2]
        exact htail.1
      · rw [run_append', hhead.2]
        exact htail.2


/-! ### The goal -/

theorem lvl_zero_at (i : Fin n) (hi : (i : ℕ) ≤ n - 2) :
    lvl (n := n) 0 i = altVal (i : ℕ) := by
  by_cases h0 : (i : ℕ) ≤ 0
  · have hz : (i : ℕ) = 0 := by omega
    rw [lvl_self h0, hz]
  · rw [lvl_up h0, if_pos hi]

theorem lvl_zero_sat {l : Lit (Fin n)} (hl : l ∈ quadGoal n) :
    (lvl (n := n) 0).Sat l := by
  rw [quadGoal] at hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
  have hi2 : (i : ℕ) ≤ n - 2 := by
    have hi : (i : ℕ) < n - 1 := i.isLt
    omega
  exact lvl_zero_at ⟨(i : ℕ), by omega⟩ hi2

/-! ### The exact law -/

theorem quad_plan_solves {K : ℕ} (h : 0 < n) (hn : 2 ≤ n) (hKn : K ≤ n - 2) (hKe : Even K)
    (hTop : K + 1 ≤ n - 2 ∨ altVal (K + 1) = false)
    (hKb : ∀ v : ℕ, K + 1 < v → v ≤ n - 2 → altVal v = false) :
    (quadT n h).Solves (planDn (n := n) K (by omega)) := by
  have hst : ∀ i : ℕ, i ≤ K → wpfx (lvl (n := n) (i + 1)) i (altVal i) = lvl (n := n) i := by
    intro i hi
    apply lvl_step
    rcases hTop with h1 | h2
    · left; omega
    · by_cases h3 : i + 1 ≤ n - 2
      · left; exact h3
      · right
        have hieq : i = K := by omega
        rw [hieq]; exact h2
  have hspec := planDn_spec (n := n) h K (by omega) hst
  have hinit : lvl (n := n) (K + 1) = (fun _ => false : State (Fin n)) := lvl_init hKe hKb
  refine ⟨?_, ?_⟩
  · rw [show (quadT n h).init = lvl (n := n) (K + 1) from hinit.symm]
    exact hspec.1
  · have hrun : run (quadT n h).init (planDn (n := n) K (by omega))
        = lvl (n := n) 0 := by
      rw [show (quadT n h).init = lvl (n := n) (K + 1) from hinit.symm]
      exact hspec.2
    intro l hl
    rw [hrun]
    exact lvl_zero_sat hl

theorem quad_minLen_le_of {K : ℕ} (h : 0 < n) (hn : 2 ≤ n) (hKn : K ≤ n - 2)
    (hKe : Even K) (hTop : K + 1 ≤ n - 2 ∨ altVal (K + 1) = false)
    (hKb : ∀ v : ℕ, K + 1 < v → v ≤ n - 2 → altVal v = false) :
    Witness.minLen (quadT n h) ≤ tri (K + 1) := by
  have hsolves := quad_plan_solves (n := n) h hn hKn hKe hTop hKb
  have hle := Witness.minLen_le hsolves
  rwa [planDn_length] at hle

theorem quad_minLen_le_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n) :
    Witness.minLen (quadT n h) ≤ tri (n - 1) := by
  obtain ⟨m, hm⟩ := hev
  have hmain := quad_minLen_le_of (n := n) (K := n - 2) h hn (le_refl _) ⟨m - 1, by omega⟩
    (by right; exact altVal_odd ⟨m - 1, by omega⟩) (by intro v h1 h2; omega)
  have heq : n - 2 + 1 = n - 1 := by omega
  rwa [heq] at hmain

theorem quad_minLen_le_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n) :
    Witness.minLen (quadT n h) ≤ tri (n - 2) := by
  obtain ⟨m, hm⟩ := hod
  have hmain := quad_minLen_le_of (n := n) (K := n - 3) h hn (by omega) ⟨m - 1, by omega⟩
    (by left; omega) (by intro v h1 h2; omega)
  have heq : n - 3 + 1 = n - 2 := by omega
  rwa [heq] at hmain

/-- The parametric plan solves the family at even `n`. -/
theorem quad_plan_solves_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n) :
    (quadT n h).Solves (planDn (n := n) (n - 2) (by omega)) := by
  obtain ⟨m, hm⟩ := hev
  exact quad_plan_solves (n := n) h hn (le_refl _) ⟨m - 1, by omega⟩
    (by right; exact altVal_odd ⟨m - 1, by omega⟩) (by intro v h1 h2; omega)

/-- The parametric plan solves the family at odd `n`. -/
theorem quad_plan_solves_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n) :
    (quadT n h).Solves (planDn (n := n) (n - 3) (by omega)) := by
  obtain ⟨m, hm⟩ := hod
  exact quad_plan_solves (n := n) h hn (by omega) ⟨m - 1, by omega⟩
    (by left; omega) (by intro v h1 h2; omega)

/-- **The exact law at even `n`**: `minLen = tri (n-1) = n(n-1)/2`. -/
theorem quadT_minLen_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n) :
    Witness.minLen (quadT n h) = tri (n - 1) := by
  have hle := quad_minLen_le_even h hn hev
  have hge := quad_minLen_ge_even (n := n) h hn hev ⟨_, quad_plan_solves_even h hn hev⟩
  omega

/-- **The exact law at odd `n`**: `minLen = tri (n-2) = (n-1)(n-2)/2`. -/
theorem quadT_minLen_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n) :
    Witness.minLen (quadT n h) = tri (n - 2) := by
  have hle := quad_minLen_le_odd h hn hod
  have hge := quad_minLen_ge_odd (n := n) h hn hod ⟨_, quad_plan_solves_odd h hn hod⟩
  omega

/-- The doubled form at even `n`. -/
theorem quadT_two_mul_minLen_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n) :
    2 * Witness.minLen (quadT n h) = n * (n - 1) := by
  rw [quadT_minLen_even h hn hev, two_mul_tri]
  have heq : n - 1 + 1 = n := by omega
  rw [heq, Nat.mul_comm]

/-- The doubled form at odd `n`. -/
theorem quadT_two_mul_minLen_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n) :
    2 * Witness.minLen (quadT n h) = (n - 1) * (n - 2) := by
  rw [quadT_minLen_odd h hn hod, two_mul_tri]
  have heq : n - 2 + 1 = n - 1 := by omega
  rw [heq, Nat.mul_comm]

/-- The acyclic cap `tri n` is NEVER attained by the family: the exact value sits one or two
triangular rows below it (`n` at even `n`, `2n-1` at odd `n`). -/
theorem quadT_lt_acyclic_cap (h : 0 < n) (hn : 2 ≤ n) :
    Witness.minLen (quadT n h) < tri n := by
  have hn1 : n - 1 + 1 = n := by omega
  have h2 : 2 * tri n = n * (n + 1) := two_mul_tri n
  rcases Nat.even_or_odd n with hev | hod
  · rw [quadT_minLen_even h hn hev]
    have h1 : 2 * tri (n - 1) = (n - 1) * n := by
      have := two_mul_tri (n - 1)
      rwa [hn1] at this
    nlinarith
  · rw [quadT_minLen_odd h hn hod]
    have h3 : n - 2 + 1 = n - 1 := by omega
    have h1 : 2 * tri (n - 2) = (n - 2) * (n - 1) := by
      have := two_mul_tri (n - 2)
      rwa [h3] at this
    nlinarith

end Quad
end Strips11

#print axioms Strips11.Quad.quadT_minLen_even
#print axioms Strips11.Quad.quadT_minLen_odd
#print axioms Strips11.Quad.quadT_two_mul_minLen_even
#print axioms Strips11.Quad.quadT_two_mul_minLen_odd
#print axioms Strips11.Quad.quadT_lt_acyclic_cap
