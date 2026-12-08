/-
  THE CONTAINMENT TABLE, machine-checked half (swarm smw93opsu, member m4, direction 5).

  (1) `class_collapses_of_all_bipolar`: on a task in which NO variable is unipolar,
      `CoreRank`'s hypothesis is exactly `ACap`'s, so `CoreRank` adds nothing.
      `not_class_of_all_bipolar` turns that into an EMPTY class when `D` is cyclic.

  (2) Every variable is bipolar -- hence `CoreRank`'s class is empty -- for
      `gateT L` (§2), `ringT L` (§3), `flipT L hL` (§4), `PnAll.P n` (§5).

  (3) `TwoGoalAll.T n` (§6) is the exception and the correction to addendum 208: its LAST
      variable is written only by `up (n-2)` with value `true`, so it IS unipolar
      (`T_unipolar_last`).  `T n` also fails the copy-rank hypothesis (the literal digraph's
      `0`- and `1`-lanes are closed by the `jumpDn`/`jumpUp` chords) -- that part is
      computation, in RESULT.md.

  No `sorry`.  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.CoreRank
import Strips11.GateExact
import Strips11.RingClass
import Strips11.FlipTrack
import Strips11.PnAll
import Strips11.TwoGoalAll

namespace Strips11
namespace M4Table

open Strips11.ACap
open Strips11.TwoGoalAll

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §1  The collapse: all-bipolar tasks make `CoreRank` equal to `ACap` -/

/-- The `U = empty` core is the task itself. -/
theorem coreTask_empty (T : Task (Fin n)) : CoreRank.coreTask T ∅ = T := by
  obtain ⟨init, goal, acts⟩ := T
  simp [CoreRank.coreTask]

/-- If no variable is unipolar then the only admissible `U` is empty. -/
theorem eq_empty_of_all_not_unipolar {T : Task (Fin n)}
    (huni : ∀ v, ¬ Bip.Unipolar T v) {U : Finset (Fin n)}
    (hU : ∀ v ∈ U, Bip.Unipolar T v) : U = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro v hv
  exact huni v (hU v hv)

/-- **The collapse.**  On a task in which every variable is bipolar, `CoreRank`'s hypothesis is
exactly `ACap`'s: the class gains nothing. -/
theorem class_collapses_of_all_bipolar {T : Task (Fin n)}
    (huni : ∀ v, ¬ Bip.Unipolar T v) :
    (∃ U : Finset (Fin n),
        (∀ v ∈ U, Bip.Unipolar T v) ∧ AcyclicD (CoreRank.coreTask T U)) ↔ AcyclicD T := by
  constructor
  · rintro ⟨U, hU, hac⟩
    rw [eq_empty_of_all_not_unipolar huni hU, coreTask_empty] at hac
    exact hac
  · intro hac
    exact ⟨∅, (by simp), by rwa [coreTask_empty]⟩

/-- **The class is empty** on an all-bipolar task with a cyclic `D`. -/
theorem not_class_of_all_bipolar {T : Task (Fin n)}
    (huni : ∀ v, ¬ Bip.Unipolar T v) (hcyc : ¬ AcyclicD T) :
    ¬ ∃ U : Finset (Fin n),
        (∀ v ∈ U, Bip.Unipolar T v) ∧ AcyclicD (CoreRank.coreTask T U) := by
  intro h
  exact hcyc ((class_collapses_of_all_bipolar huni).mp h)

/-! ### §2  `gateT`: the closed track with the three-action gate -/

/-- The `n`-cycle: every `D`-edge of the ring is present. -/
theorem gateT_dep_nxt (L : ℕ) :
    ∀ u : Fin (L + 1), Dep (M4Gate.gateT L) u (M1Ring.nxt L u) := by
  intro u
  by_cases hu : u.val < L
  · rw [M1Ring.nxt_of_lt L hu]
    refine ⟨M4Gate.cp L u.val hu true, M4Gate.cp_mem L ⟨u.val, hu⟩ true, ?_, ?_⟩
    · apply Fin.ext; rfl
    · apply Fin.ext; rfl
  · rw [M1Ring.nxt_of_le L hu]
    have huv : u.val = L := by have := u.isLt; omega
    refine ⟨M4Gate.gw L false, M4Gate.gw_mem L false, ?_, ?_⟩
    · apply Fin.ext; simp [M4Gate.gw, huv]
    · apply Fin.ext; simp [M4Gate.gw]

theorem gateT_not_acyclicD (L : ℕ) : ¬ AcyclicD (M4Gate.gateT L) :=
  M1Ring.not_acyclicD L (gateT_dep_nxt L)

/-- **Every variable of `gateT L` is bipolar.** -/
theorem gateT_not_unipolar (L : ℕ) (v : Fin (L + 1)) :
    ¬ Bip.Unipolar (M4Gate.gateT L) v := by
  intro hu
  by_cases hv : v.val = 0
  · have h1 : (M4Gate.gw L false).eff.var = v := by
      apply Fin.ext; simp [M4Gate.gw, hv]
    have h2 : (M4Gate.gw L true).eff.var = v := by
      apply Fin.ext; simp [M4Gate.gw, hv]
    have h := hu (M4Gate.gw L false) (M4Gate.gw_mem L false) (M4Gate.gw L true)
      (M4Gate.gw_mem L true) h1 h2
    simp [M4Gate.gw] at h
  · have hv1 : 1 ≤ v.val := by omega
    have hu' : v.val - 1 < L := by have := v.isLt; omega
    have h1 : (M4Gate.cp L (v.val - 1) hu' false).eff.var = v := by
      apply Fin.ext; simp [M4Gate.cp]; omega
    have h2 : (M4Gate.cp L (v.val - 1) hu' true).eff.var = v := by
      apply Fin.ext; simp [M4Gate.cp]; omega
    have h := hu (M4Gate.cp L (v.val - 1) hu' false) (M4Gate.cp_mem L ⟨v.val - 1, hu'⟩ false)
      (M4Gate.cp L (v.val - 1) hu' true) (M4Gate.cp_mem L ⟨v.val - 1, hu'⟩ true) h1 h2
    simp [M4Gate.cp] at h

/-- **`CoreRank` gives no bound on `gateT L`.** -/
theorem gateT_coreRank_excluded (L : ℕ) :
    ¬ ∃ U : Finset (Fin (L + 1)),
        (∀ v ∈ U, Bip.Unipolar (M4Gate.gateT L) v) ∧
          AcyclicD (CoreRank.coreTask (M4Gate.gateT L) U) :=
  not_class_of_all_bipolar (fun v => gateT_not_unipolar L v) (gateT_not_acyclicD L)

/-! ### §3  `ringT`: the closed copy ring -/

theorem ringT_dep_nxt (L : ℕ) :
    ∀ u : Fin (L + 1), Dep (M7Ring.ringT L) u (M1Ring.nxt L u) := by
  intro u
  by_cases hu : u.val < L
  · rw [M1Ring.nxt_of_lt L hu]
    have hlt : u.val + 1 < L + 1 := by omega
    refine ⟨M7Ring.writeFrom L true ⟨u.val + 1, hlt⟩,
      M7Ring.writeFrom_mem L true ⟨u.val + 1, hlt⟩, ?_, ?_⟩
    · apply Fin.ext
      simp [M7Ring.writeFrom]
    · apply Fin.ext
      simp [M7Ring.writeFrom]
  · rw [M1Ring.nxt_of_le L hu]
    have huv : u.val = L := by have := u.isLt; omega
    have hlt : 0 < L + 1 := by omega
    refine ⟨M7Ring.writeFrom L false ⟨0, hlt⟩, M7Ring.writeFrom_mem L false ⟨0, hlt⟩, ?_, ?_⟩
    · apply Fin.ext
      simp [M7Ring.writeFrom, M7Ring.gateZero, huv]
    · apply Fin.ext
      simp [M7Ring.writeFrom, M7Ring.gateZero]

theorem ringT_not_acyclicD (L : ℕ) : ¬ AcyclicD (M7Ring.ringT L) :=
  M1Ring.not_acyclicD L (ringT_dep_nxt L)

/-- The gate literals, as effects. -/
theorem gateOne_eff (L : ℕ) :
    (M7Ring.gateOne L).eff = (⟨⟨0, Nat.succ_pos L⟩, true⟩ : Lit (Fin (L + 1))) := rfl

theorem gateZero_eff (L : ℕ) :
    (M7Ring.gateZero L).eff = (⟨⟨0, Nat.succ_pos L⟩, false⟩ : Lit (Fin (L + 1))) := rfl

theorem writeFrom_zero_true (L : ℕ) :
    M7Ring.writeFrom L true (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) = M7Ring.gateOne L := by
  simp [M7Ring.writeFrom]

theorem writeFrom_zero_false (L : ℕ) :
    M7Ring.writeFrom L false (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) = M7Ring.gateZero L := by
  simp [M7Ring.writeFrom]

/-- **Every variable of the copy ring is bipolar.** -/
theorem ringT_not_unipolar (L : ℕ) (v : Fin (L + 1)) :
    ¬ Bip.Unipolar (M7Ring.ringT L) v := by
  intro hu
  by_cases hv : v.val = 0
  · have hve : v = (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) := Fin.ext hv
    have h1 : (M7Ring.writeFrom L true v).eff.var = v := by
      rw [hve, writeFrom_zero_true]; rfl
    have h2 : (M7Ring.writeFrom L false v).eff.var = v := by
      rw [hve, writeFrom_zero_false]; rfl
    have h := hu (M7Ring.writeFrom L true v) (M7Ring.writeFrom_mem L true v)
      (M7Ring.writeFrom L false v) (M7Ring.writeFrom_mem L false v) h1 h2
    rw [hve, writeFrom_zero_true, writeFrom_zero_false, gateOne_eff, gateZero_eff] at h
    simp at h
  · have h1 : (M7Ring.writeFrom L true v).eff.var = v := by
      apply Fin.ext
      simp [M7Ring.writeFrom, hv]
    have h2 : (M7Ring.writeFrom L false v).eff.var = v := by
      apply Fin.ext
      simp [M7Ring.writeFrom, hv]
    have h := hu (M7Ring.writeFrom L true v) (M7Ring.writeFrom_mem L true v)
      (M7Ring.writeFrom L false v) (M7Ring.writeFrom_mem L false v) h1 h2
    simp [M7Ring.writeFrom, hv] at h

/-- **`CoreRank` gives no bound on the copy ring.** -/
theorem ringT_coreRank_excluded (L : ℕ) :
    ¬ ∃ U : Finset (Fin (L + 1)),
        (∀ v ∈ U, Bip.Unipolar (M7Ring.ringT L) v) ∧
          AcyclicD (CoreRank.coreTask (M7Ring.ringT L) U) :=
  not_class_of_all_bipolar (fun v => ringT_not_unipolar L v) (ringT_not_acyclicD L)

/-! ### §4  `flipT`: the closed track with one edge flipped -/

theorem flipT_dep_nxt (L : ℕ) (hL : 0 < L) :
    ∀ u : Fin (L + 1), Dep (M12Flip.flipT L hL) u (M1Ring.nxt L u) := by
  intro u
  by_cases hu : u.val < L
  · rw [M1Ring.nxt_of_lt L hu]
    by_cases h0 : u.val = 0
    · refine ⟨M12Flip.fl L hL true, M12Flip.fl_mem L hL true, ?_, ?_⟩
      · apply Fin.ext; simp [M12Flip.fl, h0]
      · apply Fin.ext; simp [M12Flip.fl, h0]
    · have hu1 : 1 ≤ u.val := by omega
      refine ⟨M4Gate.cp L u.val hu true,
        M12Flip.cp_mem_f L hL (u := ⟨u.val, hu⟩) hu1 true, ?_, ?_⟩
      · apply Fin.ext; rfl
      · apply Fin.ext; rfl
  · rw [M1Ring.nxt_of_le L hu]
    have huv : u.val = L := by have := u.isLt; omega
    refine ⟨M4Gate.gw L false, M12Flip.gw_mem_f L hL false, ?_, ?_⟩
    · apply Fin.ext; simp [M4Gate.gw, huv]
    · apply Fin.ext; simp [M4Gate.gw]

theorem flipT_not_acyclicD (L : ℕ) (hL : 0 < L) : ¬ AcyclicD (M12Flip.flipT L hL) :=
  M1Ring.not_acyclicD L (flipT_dep_nxt L hL)

/-- **Every variable of `flipT L` is bipolar.** -/
theorem flipT_not_unipolar (L : ℕ) (hL : 0 < L) (v : Fin (L + 1)) :
    ¬ Bip.Unipolar (M12Flip.flipT L hL) v := by
  intro hu
  by_cases hv : v.val = 0
  · have h1 : (M4Gate.gw L false).eff.var = v := by
      apply Fin.ext; simp [M4Gate.gw, hv]
    have h2 : (M4Gate.gw L true).eff.var = v := by
      apply Fin.ext; simp [M4Gate.gw, hv]
    have h := hu (M4Gate.gw L false) (M12Flip.gw_mem_f L hL false) (M4Gate.gw L true)
      (M12Flip.gw_mem_f L hL true) h1 h2
    simp [M4Gate.gw] at h
  · have hv1 : 1 ≤ v.val := by omega
    by_cases h1v : v.val = 1
    · have h1 : (M12Flip.fl L hL false).eff.var = v := by
        apply Fin.ext; simp [M12Flip.fl, h1v]
      have h2 : (M12Flip.fl L hL true).eff.var = v := by
        apply Fin.ext; simp [M12Flip.fl, h1v]
      have h := hu (M12Flip.fl L hL false) (M12Flip.fl_mem L hL false)
        (M12Flip.fl L hL true) (M12Flip.fl_mem L hL true) h1 h2
      simp [M12Flip.fl] at h
    · have hv2 : 2 ≤ v.val := by omega
      have hu' : v.val - 1 < L := by have := v.isLt; omega
      have hu1 : 1 ≤ v.val - 1 := by omega
      have h1 : (M4Gate.cp L (v.val - 1) hu' false).eff.var = v := by
        apply Fin.ext; simp [M4Gate.cp]; omega
      have h2 : (M4Gate.cp L (v.val - 1) hu' true).eff.var = v := by
        apply Fin.ext; simp [M4Gate.cp]; omega
      have h := hu (M4Gate.cp L (v.val - 1) hu' false)
        (M12Flip.cp_mem_f L hL (u := ⟨v.val - 1, hu'⟩) hu1 false)
        (M4Gate.cp L (v.val - 1) hu' true)
        (M12Flip.cp_mem_f L hL (u := ⟨v.val - 1, hu'⟩) hu1 true) h1 h2
      simp [M4Gate.cp] at h

/-- **`CoreRank` gives no bound on `flipT L`.** -/
theorem flipT_coreRank_excluded (L : ℕ) (hL : 0 < L) :
    ¬ ∃ U : Finset (Fin (L + 1)),
        (∀ v ∈ U, Bip.Unipolar (M12Flip.flipT L hL) v) ∧
          AcyclicD (CoreRank.coreTask (M12Flip.flipT L hL) U) :=
  not_class_of_all_bipolar (fun v => flipT_not_unipolar L hL v) (flipT_not_acyclicD L hL)


/-! ### §5  `PnAll.P n`: the ladder family -/


attribute [local instance] Classical.propDecidable

/-- The two `wAct` actions of `P n` are in the action set. -/
theorem Pn_mem_wAct {n : ℕ} (hn : 3 ≤ n) (b : Bool) :
    PnAll.wAct (by omega : 0 < n) b ∈ (PnAll.P hn).acts := by
  show _ ∈ ((Finset.univ.image (fun i : Fin (n - 1) => PnAll.aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => PnAll.aOP i false))
      ∪ ({PnAll.wAct (by omega) false, PnAll.wAct (by omega) true, PnAll.kAct hn}
          : Finset (Action (Fin n))))
  refine Finset.mem_union_right _ ?_
  cases b <;> simp

/-- The copy action `aOP i b` of `P n` is in the action set. -/
theorem Pn_mem_aOP {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 1)) (b : Bool) :
    PnAll.aOP i b ∈ (PnAll.P hn).acts := by
  show _ ∈ ((Finset.univ.image (fun i : Fin (n - 1) => PnAll.aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => PnAll.aOP i false))
      ∪ ({PnAll.wAct (by omega) false, PnAll.wAct (by omega) true, PnAll.kAct hn}
          : Finset (Action (Fin n))))
  cases b
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

/-- **Every variable of `P n` is bipolar.** -/
theorem Pn_not_unipolar {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ¬ Bip.Unipolar (PnAll.P hn) v := by
  intro hu
  by_cases hv : v.val = 0
  · have h1 : (PnAll.wAct (by omega : 0 < n) false).eff.var = v := by
      apply Fin.ext; simp [PnAll.wAct, hv]
    have h2 : (PnAll.wAct (by omega : 0 < n) true).eff.var = v := by
      apply Fin.ext; simp [PnAll.wAct, hv]
    have h := hu _ (Pn_mem_wAct hn false) _ (Pn_mem_wAct hn true) h1 h2
    simp [PnAll.wAct] at h
  · have hv1 : 1 ≤ v.val := by omega
    have hi : v.val - 1 < n - 1 := by have := v.isLt; omega
    have h1 : (PnAll.aOP (⟨v.val - 1, hi⟩ : Fin (n - 1)) false).eff.var = v := by
      apply Fin.ext; simp [PnAll.aOP]; omega
    have h2 : (PnAll.aOP (⟨v.val - 1, hi⟩ : Fin (n - 1)) true).eff.var = v := by
      apply Fin.ext; simp [PnAll.aOP]; omega
    have h := hu _ (Pn_mem_aOP hn ⟨v.val - 1, hi⟩ false) _ (Pn_mem_aOP hn ⟨v.val - 1, hi⟩ true) h1 h2
    simp [PnAll.aOP] at h

/-- The chord `kAct` of `P n` is in the action set. -/
theorem Pn_mem_kAct {n : ℕ} (hn : 3 ≤ n) : PnAll.kAct hn ∈ (PnAll.P hn).acts := by
  show _ ∈ ((Finset.univ.image (fun i : Fin (n - 1) => PnAll.aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => PnAll.aOP i false))
      ∪ ({PnAll.wAct (by omega) false, PnAll.wAct (by omega) true, PnAll.kAct hn}
          : Finset (Action (Fin n))))
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- **`P n`'s dependency digraph contains the 3-cycle `x0 -> x1 -> x2 -> x0`.** -/
theorem Pn_not_acyclicD {n : ℕ} (hn : 3 ≤ n) : ¬ AcyclicD (PnAll.P hn) := by
  intro hac
  have h01 : Dep (PnAll.P hn) (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) :=
    ⟨PnAll.aOP (⟨0, by omega⟩ : Fin (n - 1)) true, Pn_mem_aOP hn _ true, rfl, rfl⟩
  have h12 : Dep (PnAll.P hn) (⟨1, by omega⟩ : Fin n) (⟨2, by omega⟩ : Fin n) :=
    ⟨PnAll.aOP (⟨1, by omega⟩ : Fin (n - 1)) true, Pn_mem_aOP hn _ true, rfl, rfl⟩
  have h20 : Dep (PnAll.P hn) (⟨2, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) :=
    ⟨PnAll.kAct hn, Pn_mem_kAct hn, rfl, rfl⟩
  exact hac ⟨0, by omega⟩
    (Relation.TransGen.tail
      (Relation.TransGen.tail (Relation.TransGen.single h01) h12) h20)

/-- **`CoreRank` gives no bound on `P n`.** -/
theorem Pn_coreRank_excluded {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ U : Finset (Fin n),
        (∀ v ∈ U, Bip.Unipolar (PnAll.P hn) v) ∧
          AcyclicD (CoreRank.coreTask (PnAll.P hn) U) :=
  not_class_of_all_bipolar (fun v => Pn_not_unipolar hn v) (Pn_not_acyclicD hn)


/-! ### §6  `TwoGoalAll.T n`: the two-goal family -/

open Strips11.TwoGoalAll

attribute [local instance] Classical.propDecidable

/-! ### §1  `upChain` writes only `1`, `dnChain` only below its top index -/

theorem up_eff_true {n : ℕ} (i : ℕ) (h : i + 1 < n) : (up (n := n) i h).eff.val = true := rfl

theorem dn_eff_var {n : ℕ} (i : ℕ) (h : i < n) : (dn (n := n) i h).eff.var.val = i - 1 := rfl

theorem upChain_eff_true {n : ℕ} (a : ℕ) :
    ∀ (m : ℕ) (h : a + m < n), ∀ x ∈ upChain (n := n) a m h, x.eff.val = true := by
  intro m
  induction m with
  | zero =>
      intro h x hx
      simp [upChain] at hx
  | succ m ih =>
      intro h x hx
      have hstep : upChain (n := n) a (m + 1) h
          = upChain (n := n) a m (by omega) ++ [up (n := n) (a + m) (by omega)] := rfl
      rw [hstep] at hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact ih _ x h1
      · simp only [List.mem_singleton] at h1
        rw [h1]
        exact up_eff_true _ _

theorem dnChain_eff_var_le {n : ℕ} (t : ℕ) :
    ∀ (m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1),
      ∀ x ∈ dnChain (n := n) t m h hm, x.eff.var.val ≤ t := by
  intro m
  induction m with
  | zero =>
      intro h hm x hx
      simp [dnChain] at hx
  | succ m ih =>
      intro h hm x hx
      have hstep : dnChain (n := n) t (m + 1) h hm
          = dnChain (n := n) t m (by omega) (by omega) ++ [dn (n := n) (t - m + 1) (by omega)] := rfl
      rw [hstep] at hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact ih _ _ x h1
      · simp only [List.mem_singleton] at h1
        rw [h1, dn_eff_var]
        omega

/-! ### §2  Every action of the plan either writes `1` or writes below the last variable -/

/-- The predicate every action of `plan` satisfies. -/
def Good {n : ℕ} (x : Action (Fin n)) : Prop := x.eff.var.val ≤ n - 2 ∨ x.eff.val = true

theorem good_seedUp {n : ℕ} (h : 0 < n) : Good (seedUp (n := n) h) := by
  exact Or.inr rfl

theorem good_up {n : ℕ} (i : ℕ) (h : i + 1 < n) : Good (up (n := n) i h) := by
  exact Or.inr rfl

theorem good_jumpUp {n : ℕ} (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    Good (jumpUp (n := n) j h1 h2) := by
  exact Or.inr rfl

theorem good_seedDn {n : ℕ} (h : 1 < n) : Good (seedDn (n := n) h) := by
  left
  exact le_refl _

theorem good_jumpDn {n : ℕ} (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    Good (jumpDn (n := n) j h1 h2) := by
  left
  exact Nat.sub_le _ _

theorem good_upChain {n : ℕ} (a : ℕ) :
    ∀ (m : ℕ) (h : a + m < n), ∀ x ∈ upChain (n := n) a m h, Good x :=
  fun m h x hx => Or.inr (upChain_eff_true a m h x hx)

theorem good_dnChain {n : ℕ} (t : ℕ) :
    ∀ (m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1),
      ∀ x ∈ dnChain (n := n) t m h hm, Good x := by
  intro m h hm x hx
  left
  have := dnChain_eff_var_le t m h hm x hx
  omega

theorem good_roundA0 {n : ℕ} (hn : 2 ≤ n) : ∀ x ∈ roundA0 hn, Good x := by
  intro x hx
  have hstep : roundA0 hn = seedUp (by omega : 0 < n) :: upChain (n := n) 0 (n - 1) (by omega) :=
    rfl
  rw [hstep] at hx
  rcases List.mem_cons.mp hx with h1 | h1
  · rw [h1]; exact good_seedUp _
  · exact good_upChain 0 (n - 1) _ x h1

theorem good_roundB0 {n : ℕ} (h3 : 3 ≤ n) : ∀ x ∈ roundB0 (n := n) (by omega), Good x := by
  intro x hx
  have hstep : roundB0 (n := n) (by omega : 2 ≤ n)
      = seedDn (by omega : 1 < n) :: dnChain (n := n) (n - 3) (n - 2) (by omega) (by omega) := by
    rw [roundB0, dif_pos h3]
  rw [hstep] at hx
  rcases List.mem_cons.mp hx with h1 | h1
  · rw [h1]; exact good_seedDn _
  · exact good_dnChain (n - 3) (n - 2) _ _ x h1

theorem good_roundAj {n : ℕ} (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    ∀ x ∈ roundAj (n := n) j h1 h, Good x := by
  intro x hx
  have hstep : roundAj (n := n) j h1 h
      = jumpUp (n := n) j h1 h :: upChain (n := n) j (n - 1 - 2 * j) (by omega) := rfl
  rw [hstep] at hx
  rcases List.mem_cons.mp hx with h1' | h1'
  · rw [h1']; exact good_jumpUp j h1 h
  · exact good_upChain j (n - 1 - 2 * j) _ x h1'

theorem good_roundBj {n : ℕ} (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    ∀ x ∈ roundBj (n := n) j h1 h, Good x := by
  intro x hx
  have hstep : roundBj (n := n) j h1 h
      = jumpDn (n := n) j h1 h :: dnChain (n := n) (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega) :=
    rfl
  rw [hstep] at hx
  rcases List.mem_cons.mp hx with h1' | h1'
  · rw [h1']; exact good_jumpDn j h1 h
  · exact good_dnChain (n - 3 - j) (n - 2 - 2 * j) _ _ x h1'

theorem good_roundBj' {n : ℕ} (j : ℕ) (h1 : 1 ≤ j) :
    ∀ x ∈ roundBj' (n := n) j h1, Good x := by
  intro x hx
  by_cases h : 2 * j ≤ n - 2
  · have hstep : roundBj' (n := n) j h1 = roundBj (n := n) j h1 h := dif_pos h
    rw [hstep] at hx
    exact good_roundBj j h1 h x hx
  · have hstep : roundBj' (n := n) j h1 = [] := dif_neg h
    rw [hstep] at hx
    simp at hx

theorem good_stages {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), ∀ x ∈ stages (n := n) hn m hm, Good x := by
  intro m
  induction m with
  | zero =>
      intro hm x hx
      have h0 : stages (n := n) hn 0 hm = [] := rfl
      rw [h0] at hx
      simp at hx
  | succ m ih =>
      intro hm x hx
      have hstep : stages (n := n) hn (m + 1) hm
          = stages (n := n) hn m (by omega)
            ++ roundAj (n := n) (m + 1) (by omega) (by omega)
            ++ roundBj' (n := n) (m + 1) (by omega) := rfl
      rw [hstep] at hx
      rcases List.mem_append.mp hx with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact ih _ x h2
        · exact good_roundAj (m + 1) (by omega) (by omega) x h2
      · exact good_roundBj' (m + 1) (by omega) x h1

/-- **Every action of the plan writes `1` or writes a variable below the last one.** -/
theorem plan_good {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) : ∀ x ∈ plan hn, Good x := by
  intro x hx
  have hstep : plan hn = roundA0 hn ++ roundB0 hn ++ stages (n := n) hn ((n - 1) / 2) (by omega) :=
    rfl
  rw [hstep] at hx
  rcases List.mem_append.mp hx with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact good_roundA0 hn x h2
    · exact good_roundB0 h3 x h2
  · exact good_stages hn _ _ x h1

/-- **The last variable of `TwoGoalAll.T n` is unipolar: nothing but `1` is ever written to it.** -/
theorem T_unipolar_last {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    Bip.Unipolar (T hn) (⟨n - 1, by omega⟩ : Fin n) := by
  intro a ha b hb hae hbe
  have ha' : a ∈ plan hn := by simpa [T] using ha
  have hb' : b ∈ plan hn := by simpa [T] using hb
  have ga : Good a := plan_good hn h3 a ha'
  have gb : Good b := plan_good hn h3 b hb'
  have hav : a.eff.var.val ≤ n - 2 ∨ a.eff.val = true := ga
  have hbv : b.eff.var.val ≤ n - 2 ∨ b.eff.val = true := gb
  have hav1 : a.eff.var.val = n - 1 := by rw [hae]
  have hbv1 : b.eff.var.val = n - 1 := by rw [hbe]
  rcases hav with h | h
  · omega
  rcases hbv with h2 | h2
  · omega
  rw [h, h2]


end M4Table
end Strips11

#print axioms Strips11.M4Table.class_collapses_of_all_bipolar
#print axioms Strips11.M4Table.gateT_coreRank_excluded
#print axioms Strips11.M4Table.ringT_coreRank_excluded
#print axioms Strips11.M4Table.flipT_coreRank_excluded
#print axioms Strips11.M4Table.Pn_not_unipolar
#print axioms Strips11.M4Table.Pn_not_acyclicD
#print axioms Strips11.M4Table.Pn_coreRank_excluded
#print axioms Strips11.M4Table.T_unipolar_last
