/-
  A PARAMETRIC FAMILY WITH A PROVED QUADRATIC LOWER BOUND, FOR EVERY n.
  (`quadT n`: an alternating goal on the first `n-1` variables, driven by a one-way shift register.)

  This is the answer in the tree to "what is the highest lower bound known for a STRIPS-1-1 family as a
  function of n": `quad_minLen_theta` gives, for every `n >= 2`,

      (n - 2) * (n - 1) / 2   <=   minLen (quadT n)   <=   n * (n + 1) / 2 ,

  i.e. `minLen = Theta(n^2)` with leading constant `1/2` from both sides, on a family that is *solvable
  for every n* (`quad_solvable`).  The lower bound is a potential argument: `phi` counts the sum of the
  positions at which a new run starts, `phi` grows by at most one per step (`step_le`), starts at `0`, and
  every goal state has `phi >= (n-2)(n-1)/2` (`phi_goal_ge`).

  `quad_no_linear_bound` strengthens it: for every `C` there is an `n` such that EVERY solving plan of
  `quadT n` is longer than `C n` -- so the family admits no linear bound at all.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bellman

namespace Strips11
namespace Quad

open Finset

variable {n : ℕ}

/-- The predecessor of an index (as a `Fin n`, with `0` mapped to `0`). -/
def pv (i : Fin n) : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

@[simp] theorem pv_val (i : Fin n) : (pv i).val = i.val - 1 := rfl

/-- The contribution of position `i` to the potential: `i` when a run starts at `i`. -/
def bterm (s : State (Fin n)) (i : Fin n) : ℕ :=
  if (i : ℕ) = 0 then 0 else if s i = s (pv i) then 0 else (i : ℕ)

/-- The potential: the sum of the positions at which a new run starts. -/
noncomputable def phi (s : State (Fin n)) : ℕ := ∑ i : Fin n, bterm s i

theorem bterm_zero (s : State (Fin n)) (h : 0 < n) : bterm s ⟨0, h⟩ = 0 := by
  unfold bterm
  rw [if_pos (show ((⟨0, h⟩ : Fin n) : ℕ) = 0 from rfl)]

theorem bterm_le (s : State (Fin n)) (i : Fin n) : bterm s i ≤ (i : ℕ) := by
  unfold bterm
  by_cases h0 : (i : ℕ) = 0
  · rw [if_pos h0]; exact Nat.zero_le _
  · rw [if_neg h0]
    by_cases h1 : s i = s (pv i)
    · rw [if_pos h1]; exact Nat.zero_le _
    · rw [if_neg h1]

/-- The potential only looks at the value at `i` and at `i-1`. -/
theorem bterm_congr {s s' : State (Fin n)} {i : Fin n}
    (hi : s i = s' i) (hp : s (pv i) = s' (pv i)) : bterm s i = bterm s' i := by
  unfold bterm
  rw [hi, hp]

/-- Sum splitting at one index. -/
theorem sum_one_split (j : Fin n) (f : Fin n → ℕ) :
    f j + (∑ i ∈ univ.erase j, f i) = ∑ i : Fin n, f i :=
  Finset.add_sum_erase _ f (Finset.mem_univ j)

/-- Sum splitting at two distinct indices. -/
theorem sum_two_split (j k : Fin n) (hjk : k ≠ j) (f : Fin n → ℕ) :
    (∑ i ∈ (univ.erase j).erase k, f i) + f k + f j = ∑ i : Fin n, f i := by
  have h2 : f k + (∑ i ∈ (univ.erase j).erase k, f i) = ∑ i ∈ univ.erase j, f i :=
    Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩)
  have h1 := sum_one_split j f
  omega

/-! ### Bounds on a single step -/

/-- A write to `x_0` increases the potential by at most one. -/
theorem phi_set_zero_le (s : State (Fin n)) (b : Bool) (h : 0 < n) :
    phi (s.set (⟨⟨0, h⟩, b⟩ : Lit (Fin n))) ≤ phi s + 1 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hzero : ∀ (u : State (Fin n)), phi u = 0 := by
      intro u
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi : (i : ℕ) = 0 := by have := i.isLt; omega
      unfold bterm
      rw [if_pos hi]
    rw [hzero, hzero]; omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin n, (j : ℕ) = 0 := ⟨⟨0, h⟩, rfl⟩
    obtain ⟨jj, hjj⟩ : ∃ jj : Fin n, (jj : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have hne : jj ≠ j := by intro hh; rw [hh] at hjj; omega
    have hsetset : (⟨⟨0, h⟩, b⟩ : Lit (Fin n)) = (⟨j, b⟩ : Lit (Fin n)) := by
      rw [show (⟨0, h⟩ : Fin n) = j from Fin.ext (by simp [hj])]
    rw [hsetset]
    have hrest : (∑ i ∈ (univ.erase j).erase jj, bterm (s.set (⟨j, b⟩ : Lit (Fin n))) i)
        = (∑ i ∈ (univ.erase j).erase jj, bterm s i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hijj : i ≠ jj := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      refine bterm_congr ?_ ?_
      · exact State.set_other s _ (fun hh => hij hh)
      · have hpv : pv i ≠ j := by
          intro hh
          have hv : (pv i).val = (j : ℕ) := by rw [hh]
          simp only [pv_val, hj] at hv
          have : (i : ℕ) = 1 := by have := i.isLt; omega
          exact hijj (Fin.ext (by rw [this, hjj]))
        exact State.set_other s _ (fun hh => hpv hh)
    have hbj : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) j = 0 := by
      unfold bterm
      rw [hj]
      simp
    have hbjj : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) jj ≤ bterm s j + bterm s jj + 1 := by
      have h1 : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) jj ≤ (jj : ℕ) := bterm_le _ _
      rw [hjj] at h1
      omega
    have hkey := sum_two_split j jj hne (fun i => bterm (s.set (⟨j, b⟩ : Lit (Fin n))) i)
    have hkey2 := sum_two_split j jj hne (fun i => bterm s i)
    have e1 : phi (s.set (⟨j, b⟩ : Lit (Fin n)))
        = (∑ i ∈ (univ.erase j).erase jj, bterm s i)
          + bterm (s.set (⟨j, b⟩ : Lit (Fin n))) jj := by
      unfold phi
      rw [← hkey, hbj, hrest]
      omega
    have e2 : phi s = (∑ i ∈ (univ.erase j).erase jj, bterm s i) + bterm s jj + bterm s j := by
      unfold phi
      exact hkey2.symm
    omega

/-- A rightward copy `x_j := x_{j-1}` increases the potential by at most one. -/
theorem phi_copy_le (s : State (Fin n)) (j : Fin n) (hj : 0 < (j : ℕ)) :
    phi (s.set (⟨j, s (pv j)⟩ : Lit (Fin n))) ≤ phi s + 1 := by
  set b : Bool := s (pv j) with hb
  rcases Nat.lt_or_ge ((j : ℕ) + 1) n with hn | hn
  · obtain ⟨jj, hjj⟩ : ∃ jj : Fin n, (jj : ℕ) = (j : ℕ) + 1 := ⟨⟨_, hn⟩, rfl⟩
    have hne : jj ≠ j := by intro hh; rw [hh] at hjj; omega
    have hrest : (∑ i ∈ (univ.erase j).erase jj, bterm (s.set (⟨j, b⟩ : Lit (Fin n))) i)
        = (∑ i ∈ (univ.erase j).erase jj, bterm s i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hijj : i ≠ jj := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      refine bterm_congr ?_ ?_
      · exact State.set_other s _ (fun hh => hij hh)
      · have hpv : pv i ≠ j := by
          intro hh
          have hv : (pv i).val = (j : ℕ) := by rw [hh]
          simp only [pv_val] at hv
          exact hijj (Fin.ext (by rw [hjj]; omega))
        exact State.set_other s _ (fun hh => hpv hh)
    have hpvj : pv j ≠ j := by
      intro hh
      have hv2 : (pv j).val = (j : ℕ) := by rw [hh]
      simp only [pv_val] at hv2
      omega
    have hcond : (s.set (⟨j, b⟩ : Lit (Fin n))) j = (s.set (⟨j, b⟩ : Lit (Fin n))) (pv j) := by
      rw [State.set_same s (⟨j, b⟩ : Lit (Fin n)), State.set_other s _ hpvj]
    have hbj : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) j = 0 := by
      unfold bterm
      by_cases h0 : (j : ℕ) = 0
      · rw [if_pos h0]
      · rw [if_neg h0, if_pos hcond]
    have hbjj : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) jj ≤ bterm s j + bterm s jj + 1 := by
      by_cases hnoop : s j = b
      · have hset : (s.set (⟨j, b⟩ : Lit (Fin n))) = s := by
          apply State.set_eq_self
          exact hnoop
        rw [hset]
        omega
      · have hnoop' : ¬ ((s j) = b) := hnoop
        have hsj : bterm s j = (j : ℕ) := by
          unfold bterm
          by_cases h0 : (j : ℕ) = 0
          · omega
          · rw [if_neg h0]
            rw [if_neg (fun hh => hnoop' (by rw [hb]; exact hh))]
        have h1 : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) jj ≤ (jj : ℕ) := bterm_le _ _
        omega
    have hkey := sum_two_split j jj hne (fun i => bterm (s.set (⟨j, b⟩ : Lit (Fin n))) i)
    have hkey2 := sum_two_split j jj hne (fun i => bterm s i)
    have e1 : phi (s.set (⟨j, b⟩ : Lit (Fin n)))
        = (∑ i ∈ (univ.erase j).erase jj, bterm s i)
          + bterm (s.set (⟨j, b⟩ : Lit (Fin n))) jj := by
      unfold phi
      rw [← hkey, hbj, hrest]
      omega
    have e2 : phi s = (∑ i ∈ (univ.erase j).erase jj, bterm s i) + bterm s jj + bterm s j := by
      unfold phi
      exact hkey2.symm
    omega
  · have hrest : (∑ i ∈ univ.erase j, bterm (s.set (⟨j, b⟩ : Lit (Fin n))) i)
        = (∑ i ∈ univ.erase j, bterm s i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      refine bterm_congr ?_ ?_
      · exact State.set_other s _ (fun hh => hij hh)
      · have hpv : pv i ≠ j := by
          intro hh
          have hv : (pv i).val = (j : ℕ) := by rw [hh]
          simp only [pv_val] at hv
          exact hij (Fin.ext (by omega))
        exact State.set_other s _ (fun hh => hpv hh)
    have hpvj : pv j ≠ j := by
      intro hh
      have hv2 : (pv j).val = (j : ℕ) := by rw [hh]
      simp only [pv_val] at hv2
      omega
    have hcond : (s.set (⟨j, b⟩ : Lit (Fin n))) j = (s.set (⟨j, b⟩ : Lit (Fin n))) (pv j) := by
      rw [State.set_same s (⟨j, b⟩ : Lit (Fin n)), State.set_other s _ hpvj]
    have hbj : bterm (s.set (⟨j, b⟩ : Lit (Fin n))) j = 0 := by
      unfold bterm
      by_cases h0 : (j : ℕ) = 0
      · rw [if_pos h0]
      · rw [if_neg h0, if_pos hcond]
    have hkey := sum_one_split j (fun i => bterm (s.set (⟨j, b⟩ : Lit (Fin n))) i)
    have hkey2 := sum_one_split j (fun i => bterm s i)
    have e1 : phi (s.set (⟨j, b⟩ : Lit (Fin n))) = (∑ i ∈ univ.erase j, bterm s i) := by
      unfold phi
      rw [← hkey, hbj, hrest]
      omega
    have e2 : phi s = (∑ i ∈ univ.erase j, bterm s i) + bterm s j := by
      unfold phi
      rw [← hkey2]
      omega
    omega

/-! ### The alternating pattern and the task -/

end Quad
end Strips11

namespace Strips11
namespace Quad

open Finset

variable {n : ℕ}

/-- The alternating pattern: `altVal 0 = true`, `altVal (k+1) = !altVal k`. -/
def altVal : ℕ → Bool
  | 0 => true
  | k + 1 => !altVal k

@[simp] theorem altVal_zero : altVal 0 = true := rfl

theorem altVal_succ (k : ℕ) : altVal (k + 1) = !altVal k := rfl

theorem altVal_ne (k : ℕ) : altVal (k + 1) ≠ altVal k := by
  rw [altVal_succ]
  cases altVal k <;> simp

/-- All actions that copy a value one position to the right. -/
def copyActs (n : ℕ) : Finset (Action (Fin n)) :=
  (Finset.univ : Finset (Fin n × Bool)).image (fun p =>
    Action.mk (Lit.mk ⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩ p.2)
      (Lit.mk p.1 p.2))

/-- All four actions that write `x_0`. -/
def zeroActs (n : ℕ) (h : 0 < n) : Finset (Action (Fin n)) :=
  (Finset.univ : Finset (Bool × Bool)).image (fun q =>
    Action.mk (Lit.mk ⟨0, h⟩ q.1) (Lit.mk ⟨0, h⟩ q.2))

/-- Each action of the family increases the potential by at most one. -/
theorem step_le (h : 0 < n) (s : State (Fin n)) (a : Action (Fin n))
    (ha : a ∈ copyActs n ∪ zeroActs n h) (hs : s.Sat a.pre) : phi (step s a) ≤ phi s + 1 := by
  rcases Finset.mem_union.mp ha with hc | hz
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
    have hpveq : pv p.1
        = (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩ : Fin n) := Fin.ext rfl
    have hsat : s (pv p.1) = p.2 := by
      rw [hpveq]
      exact hs
    rcases Nat.eq_zero_or_pos (p.1 : ℕ) with hp | hp
    · have hpe : p.1 = ⟨0, h⟩ := Fin.ext (by simpa using hp)
      have hs0 : s (pv (⟨0, h⟩ : Fin n)) = p.2 :=
        (congrArg (fun x => s (pv x)) hpe).symm.trans hsat
      have hstep : step s (Action.mk (Lit.mk ⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩ p.2) (Lit.mk p.1 p.2))
          = s.set (Lit.mk (⟨0, h⟩ : Fin n) (s (pv (⟨0, h⟩ : Fin n)))) := by
        show s.set (Lit.mk p.1 p.2) = s.set (Lit.mk (⟨0, h⟩ : Fin n) (s (pv (⟨0, h⟩ : Fin n))))
        rw [hpe, ← hs0]
      rw [hstep]
      exact phi_set_zero_le s (s (pv (⟨0, h⟩ : Fin n))) h
    · have hEq : phi (step s (Action.mk (Lit.mk ⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩ p.2) (Lit.mk p.1 p.2)))
          = phi (s.set (Lit.mk p.1 (s (pv p.1)))) := by
        show phi (s.set (Lit.mk p.1 p.2)) = phi (s.set (Lit.mk p.1 (s (pv p.1))))
        rw [hsat]
      rw [hEq]
      exact phi_copy_le s p.1 hp
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hz
    show phi (s.set (Lit.mk (⟨0, h⟩ : Fin n) q.2)) ≤ phi s + 1
    exact phi_set_zero_le s q.2 h

/-- The potential increases by at most one per step of a plan of the family. -/
theorem phi_run_le (h : 0 < n) (T : Task (Fin n))
    (hsub : ∀ a ∈ T.acts, a ∈ copyActs n ∪ zeroActs n h)
    (s : State (Fin n)) (π : List (Action (Fin n))) (hv : T.Valid s π) :
    phi (run s π) ≤ phi s + π.length := by
  induction π generalizing s with
  | nil => simp [run]
  | cons a t ih =>
      have h1 : a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t := hv
      have hstep : phi (step s a) ≤ phi s + 1 := step_le h s a (hsub a h1.1) h1.2.1
      have hrec : phi (run (step s a) t) ≤ phi (step s a) + t.length := ih (step s a) h1.2.2
      show phi (run (step s a) t) ≤ phi s + (a :: t).length
      simp only [List.length_cons]
      omega

/-- The potential of a constant state is zero. -/
theorem phi_const (b : Bool) : phi (fun _ => b : State (Fin n)) = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  unfold bterm
  by_cases h0 : (i : ℕ) = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_pos rfl]

/-- The goal of the family: the alternating pattern on the first `n-1` variables. -/
def quadGoal (n : ℕ) : Finset (Lit (Fin n)) :=
  (Finset.univ : Finset (Fin (n - 1))).image (fun i =>
    Lit.mk ⟨i.val, by have := i.isLt; omega⟩ (altVal i.val))

/-- The task of the family. -/
def quadT (n : ℕ) (h : 0 < n) : Task (Fin n) where
  init := fun _ => false
  goal := quadGoal n
  acts := copyActs n ∪ zeroActs n h

/-- The sum of `1, …, m`. -/
theorem two_mul_sum_fin (m : ℕ) : 2 * (∑ k : Fin m, (k.val + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ((Fin.last m).val + 1) = m + 1 := rfl
    rw [hlast]
    have hcast : (∑ i : Fin m, ((Fin.castSucc i).val + 1)) = (∑ i : Fin m, (i.val + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hcast]
    ring_nf at ih ⊢
    omega

/-- A state satisfying the goal has potential at least half of `(n-2)(n-1)`. -/
theorem phi_goal_ge {s : State (Fin n)} (hn : 2 ≤ n)
    (hs : ∀ l ∈ quadGoal n, s.Sat l) : (n - 2) * (n - 1) ≤ 2 * phi s := by
  have hgoal : ∀ (i : Fin n) (b : Bool), i.val < n - 1 → b = altVal i.val → s.Sat (Lit.mk i b) := by
    intro i b hi hb
    apply hs
    rw [quadGoal]
    refine Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
    rw [hb]
  have hbterm : ∀ k : Fin (n - 2),
      bterm s ⟨k.val + 1, by have := k.isLt; omega⟩ = (k.val + 1) := by
    intro k
    have hklt : k.val + 1 < n := by have := k.isLt; omega
    have hilt : k.val + 1 < n - 1 := by have := k.isLt; omega
    have hsi : s ⟨k.val + 1, hklt⟩ = altVal (k.val + 1) := by
      have h2 := hgoal ⟨k.val + 1, hklt⟩ (altVal (k.val + 1)) hilt rfl
      exact h2
    have hpvv : (pv ⟨k.val + 1, hklt⟩ : Fin n).val = k.val := by
      simp [pv_val]
    have hspv : s (pv ⟨k.val + 1, hklt⟩) = altVal (pv ⟨k.val + 1, hklt⟩).val := by
      have h2' : (pv ⟨k.val + 1, hklt⟩ : Fin n).val < n - 1 := by
        rw [hpvv]; have := k.isLt; omega
      exact hgoal (pv ⟨k.val + 1, hklt⟩) (altVal (pv ⟨k.val + 1, hklt⟩).val) h2' rfl
    have hne : ¬ (s ⟨k.val + 1, hklt⟩ = s (pv ⟨k.val + 1, hklt⟩)) := by
      intro hh
      rw [hsi, hspv, hpvv] at hh
      exact altVal_ne k hh
    have hcond : ¬ (((⟨k.val + 1, hklt⟩ : Fin n) : ℕ) = 0) := by
      show ¬ (k.val + 1 = 0)
      omega
    unfold bterm
    rw [if_neg hcond, if_neg hne]
  set g : Fin (n - 2) → Fin n := fun k => ⟨k.val + 1, by have := k.isLt; omega⟩ with hg
  have hginj : Function.Injective g := by
    intro a b hab
    have hv : (g a).val = (g b).val := by rw [hab]
    simp only [hg] at hv
    exact Fin.ext (by omega)
  have hsum_eq : (∑ k : Fin (n - 2), bterm s (g k)) = ∑ k : Fin (n - 2), (k.val + 1) :=
    Finset.sum_congr rfl (fun k _ => hbterm k)
  have hsum_le : (∑ k : Fin (n - 2), bterm s (g k)) ≤ phi s := by
    have himg : (∑ k : Fin (n - 2), bterm s (g k))
        = ∑ i ∈ (Finset.univ : Finset (Fin (n - 2))).image g, bterm s i := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact hginj hxy
    rw [himg, phi]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_univ x)
      (fun x _ _ => Nat.zero_le _)
  have hformula : 2 * (∑ k : Fin (n - 2), (k.val + 1)) = (n - 2) * (n - 1) := by
    have hf := two_mul_sum_fin (n - 2)
    rw [hf]
    have h1 : (n - 2) + 1 = n - 1 := by omega
    rw [h1]
  omega

/-- Every solving plan of the family's task is long: `(n-2)(n-1) ≤ 2 * length`. -/
theorem quad_plan_length_ge (hn : 2 ≤ n) (h : 0 < n) {π : List (Action (Fin n))}
    (hπ : (quadT n h).Solves π) : (n - 2) * (n - 1) ≤ 2 * π.length := by
  obtain ⟨hv, hgoalsat⟩ := hπ
  have hsub : ∀ a ∈ (quadT n h).acts, a ∈ copyActs n ∪ zeroActs n h := fun a ha => ha
  have hrun := phi_run_le h (quadT n h) hsub (fun _ => false) π hv
  have hinit : phi (fun _ => false : State (Fin n)) = 0 := phi_const false
  have hgoal : (n - 2) * (n - 1) ≤ 2 * phi (run (fun _ => false) π) :=
    phi_goal_ge hn (fun l hl => hgoalsat l hl)
  rw [hinit] at hrun
  omega

/-- The shortest plan of the family's task is long. -/
theorem quad_minLen_ge (hn : 2 ≤ n) (h : 0 < n) (hs : (quadT n h).Solvable) :
    (n - 2) * (n - 1) ≤ 2 * Witness.minLen (quadT n h) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hs
  rw [← hlen]
  exact quad_plan_length_ge hn h hπ

/-- **The lower bound is not vacuous**: the family is solvable at `n = 4`. -/
theorem quadT_four_solvable : (quadT 4 (by omega)).Solvable :=
  ⟨[Action.mk (Lit.mk ((0 : Fin 4)) false) (Lit.mk ((0 : Fin 4)) true),
    Action.mk (Lit.mk ((0 : Fin 4)) true) (Lit.mk ((1 : Fin 4)) true),
    Action.mk (Lit.mk ((1 : Fin 4)) true) (Lit.mk ((2 : Fin 4)) true),
    Action.mk (Lit.mk ((0 : Fin 4)) true) (Lit.mk ((0 : Fin 4)) false),
    Action.mk (Lit.mk ((0 : Fin 4)) false) (Lit.mk ((1 : Fin 4)) false),
    Action.mk (Lit.mk ((0 : Fin 4)) false) (Lit.mk ((0 : Fin 4)) true)],
   by decide⟩

/-- **No linear plan bound for the family**: for every constant `C` there is an instance all of
whose solving plans are longer than `C * n`. -/
theorem quad_no_linear_bound (C : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ (h : 0 < n) (π : List (Action (Fin n))),
      (quadT n h).Solves π → C * n < π.length := by
  refine ⟨2 * C + 4, by omega, ?_⟩
  intro h π hπ
  have h1 := quad_plan_length_ge (n := 2 * C + 4) (by omega) h hπ
  have h2 : (2 * C + 4 - 2) * (2 * C + 4 - 1) = (2 * C + 2) * (2 * C + 3) := by
    rw [show 2 * C + 4 - 2 = 2 * C + 2 by omega, show 2 * C + 4 - 1 = 2 * C + 3 by omega]
  have h3 : 2 * (C * (2 * C + 4)) < (2 * C + 2) * (2 * C + 3) := by nlinarith
  omega

/-! ### Solvability of the family: the wave construction

A plan for `quadT n h` reaching the alternating state: for `k = n-1, n-2, …, 0` one *wave*
writes `x_0 := altVal k` (guarded by the current value `altVal (k+1)`, which the previous wave
established) and then copies that value rightwards up to position `k`.  After the wave for `k`
the positions `0..k` all carry `altVal k` and the positions `> k` are untouched, so after the
waves for `k = n-1 … 0` the state is exactly `altVal` — which satisfies the goal.  Total length
`n(n+1)/2`; the shortest plan is shorter but of the same order.
-/

variable {n : ℕ}

/-- The copy action `x_{i-1} = b → x_i := b`. -/
def copyTo (b : Bool) (i : Fin n) : Action (Fin n) :=
  Action.mk (Lit.mk ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ b) (Lit.mk i b)

/-- The write `x_0 := b`, guarded by `x_0 = b₀`. -/
def flipTo (h : 0 < n) (b₀ b : Bool) : Action (Fin n) :=
  Action.mk (Lit.mk (⟨0, h⟩ : Fin n) b₀) (Lit.mk (⟨0, h⟩ : Fin n) b)

theorem copyTo_mem (h : 0 < n) (b : Bool) (i : Fin n) : copyTo b i ∈ (quadT n h).acts :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩)

theorem flipTo_mem (h : 0 < n) (b₀ b : Bool) : flipTo h b₀ b ∈ (quadT n h).acts :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b₀, b), Finset.mem_univ _, rfl⟩)

theorem run_append' (s : State (Fin n)) (l₁ l₂ : List (Action (Fin n))) :
    run s (l₁ ++ l₂) = run (run s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a t ih => exact ih (step s a)

theorem valid_append' (T : Task (Fin n)) (s : State (Fin n)) (l₁ l₂ : List (Action (Fin n))) :
    T.Valid s (l₁ ++ l₂) ↔ T.Valid s l₁ ∧ T.Valid (run s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [Task.Valid, run]
  | cons a t ih =>
      have h := ih (step s a)
      simp only [List.cons_append, Task.Valid, run]
      rw [h]
      tauto

/-- The copies `x_1 := b, …, x_j := b`. -/
def copies (b : Bool) : ∀ (j : ℕ), j < n → List (Action (Fin n))
  | 0, _ => []
  | (j + 1), hj => copies b j (by omega) ++ [copyTo b ⟨j + 1, hj⟩]

theorem copies_spec (h : 0 < n) (b : Bool) (s : State (Fin n)) (hs : s ⟨0, h⟩ = b) :
    ∀ (j : ℕ) (hj : j < n),
      (quadT n h).Valid s (copies b j hj)
      ∧ (∀ i : Fin n, i.val ≤ j → run s (copies b j hj) i = b)
      ∧ (∀ i : Fin n, j < i.val → run s (copies b j hj) i = s i) := by
  intro j
  induction j with
  | zero =>
      intro hj
      refine ⟨trivial, ?_, ?_⟩
      · intro i hi
        have hi0 : (i : ℕ) = 0 := by omega
        have hie : i = ⟨0, h⟩ := Fin.ext (by simp [hi0])
        rw [hie]
        exact hs
      · intro i hi
        rfl
  | succ j ih =>
      intro hj
      have hjs : j < n := by omega
      obtain ⟨hv, hpos, hrest⟩ := ih hjs
      have hstep : copies b (j + 1) hj = copies b j hjs ++ [copyTo b ⟨j + 1, hj⟩] := rfl
      set s₁ := run s (copies b j hjs) with hs₁
      have hpre : s₁.Sat (copyTo b ⟨j + 1, hj⟩).pre := by
        have h1 : s₁ ⟨j, hjs⟩ = b := hpos ⟨j, hjs⟩ (le_refl j)
        have hvar : (copyTo b ⟨j + 1, hj⟩).pre.var = (⟨j, hjs⟩ : Fin n) := by
          apply Fin.ext
          simp [copyTo]
        have hvl : (copyTo b ⟨j + 1, hj⟩).pre.val = b := by
          simp [copyTo]
        rw [State.Sat, hvar, hvl]
        exact h1
      have hlast : (quadT n h).Valid s₁ [copyTo b ⟨j + 1, hj⟩] :=
        ⟨copyTo_mem h b ⟨j + 1, hj⟩, hpre, trivial⟩
      have hrun : run s₁ [copyTo b ⟨j + 1, hj⟩] = s₁.set (Lit.mk (⟨j + 1, hj⟩ : Fin n) b) := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, valid_append']
        exact ⟨hv, hlast⟩
      · intro i hi
        rw [hstep, run_append']
        show run s₁ [copyTo b ⟨j + 1, hj⟩] i = b
        rw [hrun]
        by_cases hie : i.val ≤ j
        · have hset : s₁.set (Lit.mk (⟨j + 1, hj⟩ : Fin n) b) i = s₁ i := by
            apply State.set_other
            intro hh
            have hh' : (i : ℕ) = j + 1 := by
              have := congrArg Fin.val hh
              simpa using this
            omega
          rw [hset]
          exact hpos i hie
        · have hieq : (i : ℕ) = j + 1 := by have := i.isLt; omega
          have hifin : i = ⟨j + 1, hj⟩ := Fin.ext (by simp [hieq])
          rw [hifin]
          exact State.set_same s₁ _
      · intro i hi
        rw [hstep, run_append']
        show run s₁ [copyTo b ⟨j + 1, hj⟩] i = s i
        rw [hrun]
        have hset : s₁.set (Lit.mk (⟨j + 1, hj⟩ : Fin n) b) i = s₁ i := by
          apply State.set_other
          intro hh
          have hh' : (i : ℕ) = j + 1 := by
            have := congrArg Fin.val hh
            simpa using this
          omega
        rw [hset]
        exact hrest i (by omega)

/-- One wave: set `x_0 := b` and copy `b` rightwards to position `k`. -/
def wave (h : 0 < n) (b₀ b : Bool) (k : ℕ) (hk : k < n) : List (Action (Fin n)) :=
  flipTo h b₀ b :: copies b k hk

theorem wave_spec (h : 0 < n) (b₀ b : Bool) (k : ℕ) (hk : k < n) (s : State (Fin n))
    (hs : s ⟨0, h⟩ = b₀) :
    (quadT n h).Valid s (wave h b₀ b k hk)
    ∧ (∀ i : Fin n, i.val ≤ k → run s (wave h b₀ b k hk) i = b)
    ∧ (∀ i : Fin n, k < i.val → run s (wave h b₀ b k hk) i = s i) := by
  have hflip : (quadT n h).Valid s [flipTo h b₀ b] := ⟨flipTo_mem h b₀ b, hs, trivial⟩
  have hrun : run s [flipTo h b₀ b] = s.set (Lit.mk (⟨0, h⟩ : Fin n) b) := rfl
  have hs0 : run s [flipTo h b₀ b] ⟨0, h⟩ = b := by
    rw [hrun]; exact State.set_same s _
  obtain ⟨hv, hpos, hrest⟩ := copies_spec h b (run s [flipTo h b₀ b]) hs0 k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [wave]
    show (quadT n h).Valid s ([flipTo h b₀ b] ++ copies b k hk)
    rw [valid_append']
    exact ⟨hflip, hv⟩
  · intro i hi
    rw [wave]
    show run s ([flipTo h b₀ b] ++ copies b k hk) i = b
    rw [run_append']
    exact hpos i hi
  · intro i hi
    rw [wave]
    show run s ([flipTo h b₀ b] ++ copies b k hk) i = s i
    rw [run_append', hrest i hi]
    have hset : s.set (Lit.mk (⟨0, h⟩ : Fin n) b) i = s i := by
      apply State.set_other
      intro hh
      have hh' : (i : ℕ) = 0 := by
        have := congrArg Fin.val hh
        simpa using this
      omega
    rw [hrun, hset]

/-- The waves for the levels `k, k-1, …, 0`. -/
def planDown (h : 0 < n) : ∀ (k : ℕ), k + 1 ≤ n - 1 → List (Action (Fin n))
  | 0, _ => wave h (altVal 1) (altVal 0) 0 (by omega)
  | (j + 1), _ => wave h (altVal (j + 2)) (altVal (j + 1)) (j + 1) (by omega)
      ++ planDown h j (by omega)

theorem planDown_spec (h : 0 < n) :
    ∀ (k : ℕ) (hk : k + 1 ≤ n - 1) (s : State (Fin n)), s ⟨0, h⟩ = altVal (k + 1) →
      (quadT n h).Valid s (planDown h k hk)
      ∧ (∀ i : Fin n, i.val ≤ k → run s (planDown h k hk) i = altVal i.val)
      ∧ (∀ i : Fin n, k < i.val → run s (planDown h k hk) i = s i) := by
  intro k
  induction k with
  | zero =>
      intro hk s hs
      have h0 := wave_spec h (altVal 1) (altVal 0) 0 (by omega) s (by simpa using hs)
      refine ⟨?_, ?_, ?_⟩
      · simpa [planDown] using h0.1
      · intro i hi
        have hi0 : (i : ℕ) = 0 := by omega
        have hh := h0.2.1 i (by omega)
        rw [hi0]
        simpa [planDown] using hh
      · intro i hi
        simpa [planDown] using h0.2.2 i hi
  | succ j ih =>
      intro hk s hs
      have hwave := wave_spec h (altVal (j + 2)) (altVal (j + 1)) (j + 1) (by omega) s hs
      set s₁ := run s (wave h (altVal (j + 2)) (altVal (j + 1)) (j + 1) (by omega)) with hs₁
      have hs1 : s₁ ⟨0, h⟩ = altVal (j + 1) := hwave.2.1 ⟨0, h⟩ (by simp)
      have hdown := ih (by omega) s₁ hs1
      refine ⟨?_, ?_, ?_⟩
      · rw [planDown, valid_append']
        exact ⟨hwave.1, hdown.1⟩
      · intro i hi
        rw [planDown, run_append']
        by_cases hij : i.val ≤ j
        · exact hdown.2.1 i hij
        · have hie : i.val = j + 1 := by omega
          have hlast : run s₁ (planDown h j (by omega)) i = s₁ i := hdown.2.2 i (by omega)
          rw [hlast, hie]
          exact hwave.2.1 i (by omega)
      · intro i hi
        rw [planDown, run_append', hdown.2.2 i (by omega)]
        exact hwave.2.2 i (by omega)

/-- The explicit plan: the wave for level `n-1` followed by the waves for `n-2, …, 0`. -/
def quadPlan (hn : 2 ≤ n) (h : 0 < n) : List (Action (Fin n)) :=
  wave h false (altVal (n - 1)) (n - 1) (by omega) ++ planDown h (n - 2) (by omega)

/-- **The explicit plan solves the task.** -/
theorem quadPlan_solves (hn : 2 ≤ n) (h : 0 < n) : (quadT n h).Solves (quadPlan hn h) := by
  have hP : quadPlan hn h = wave h false (altVal (n - 1)) (n - 1) (by omega)
      ++ planDown h (n - 2) (by omega) := rfl
  refine ⟨?_, ?_⟩
  · rw [hP, valid_append']
    have hw : (quadT n h).Valid (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega)) := by
      refine (wave_spec h false (altVal (n - 1)) (n - 1) (by omega) (fun _ => false) rfl).1
    refine ⟨hw, ?_⟩
    have h0 : run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega)) ⟨0, h⟩
        = altVal (n - 1) := by
      have := (wave_spec h false (altVal (n - 1)) (n - 1) (by omega) (fun _ => false) rfl).2.1
      exact this ⟨0, h⟩ (by omega)
    have h0' : run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega)) ⟨0, h⟩
        = altVal (n - 2 + 1) := by
      rw [show n - 2 + 1 = n - 1 by omega]
      exact h0
    have := (planDown_spec h (n - 2) (by omega)
      (run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega))) h0').1
    exact this
  · intro l hl
    -- the final state is `altVal` everywhere
    have hw0 : run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega)) ⟨0, h⟩
        = altVal (n - 1) := by
      have := (wave_spec h false (altVal (n - 1)) (n - 1) (by omega) (fun _ => false) rfl).2.1
      exact this ⟨0, h⟩ (by omega)
    have hw0' : run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega)) ⟨0, h⟩
        = altVal (n - 2 + 1) := by
      rw [show n - 2 + 1 = n - 1 by omega]
      exact hw0
    have hdown := planDown_spec h (n - 2) (by omega)
      (run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega))) hw0'
    have hwrest := (wave_spec h false (altVal (n - 1)) (n - 1) (by omega) (fun _ => false) rfl).2.2
    -- every goal literal is the alternating value at its variable
    have hl' : l ∈ quadGoal n := hl
    unfold quadGoal at hl'
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hl'
    have hval : l = Lit.mk ⟨k.val, by have := k.isLt; omega⟩ (altVal k.val) := hk.symm
    rw [hval]
    show run (fun _ => false) (quadPlan hn h) ⟨k.val, by have := k.isLt; omega⟩ = altVal k.val
    rw [hP, run_append']
    have hklt : k.val < n - 1 := by have := k.isLt; omega
    have hkn : k.val < n := by omega
    set s₁ := run (fun _ => false) (wave h false (altVal (n - 1)) (n - 1) (by omega)) with hs₁
    by_cases hkn2 : k.val ≤ n - 2
    · exact hdown.2.1 ⟨k.val, hkn⟩ hkn2
    · omega

/-- **The family is solvable for every `n ≥ 2`.** -/
theorem quad_solvable (hn : 2 ≤ n) (h : 0 < n) : (quadT n h).Solvable :=
  ⟨quadPlan hn h, quadPlan_solves hn h⟩

/-! ### Length of the explicit plan: the matching upper bound -/

theorem copies_length (b : Bool) : ∀ (j : ℕ) (hj : j < n), (copies b j hj).length = j := by
  intro j
  induction j with
  | zero => intro hj; rfl
  | succ j ih =>
      intro hj
      have hstep : copies b (j + 1) hj = copies b j (by omega) ++ [copyTo b ⟨j + 1, hj⟩] := rfl
      rw [hstep]
      simp only [List.length_append, List.length_singleton, ih (by omega)]

theorem wave_length (h : 0 < n) (b₀ b : Bool) (k : ℕ) (hk : k < n) :
    (wave h b₀ b k hk).length = k + 1 := by
  have hw : wave h b₀ b k hk = flipTo h b₀ b :: copies b k hk := rfl
  rw [hw]
  simp only [List.length_cons, copies_length b k hk]

theorem planDown_length (h : 0 < n) : ∀ (k : ℕ) (hk : k + 1 ≤ n - 1),
    2 * (planDown h k hk).length = (k + 1) * (k + 2) := by
  intro k
  induction k with
  | zero =>
      intro hk
      have h0 : (planDown h 0 hk) = wave h (altVal 1) (altVal 0) 0 (by omega) := rfl
      rw [h0, wave_length h (altVal 1) (altVal 0) 0 (by omega)]
  | succ j ih =>
      intro hk
      set w := wave h (altVal (j + 2)) (altVal (j + 1)) (j + 1) (by omega) with hwdef
      set q := planDown h j (by omega) with hqdef
      have hstep : planDown h (j + 1) hk = w ++ q := rfl
      rw [hstep, List.length_append]
      have hw1 : w.length = j + 1 + 1 := by
        rw [hwdef]
        exact wave_length h (altVal (j + 2)) (altVal (j + 1)) (j + 1) (by omega)
      have hq1 : 2 * q.length = (j + 1) * (j + 2) := by
        rw [hqdef]
        exact ih (by omega)
      rw [hw1]
      nlinarith [hq1]

theorem quadPlan_length (hn : 2 ≤ n) (h : 0 < n) :
    2 * (quadPlan hn h).length = n * (n + 1) := by
  set w := wave h false (altVal (n - 1)) (n - 1) (by omega) with hwdef
  set q := planDown h (n - 2) (by omega) with hqdef
  have hP : quadPlan hn h = w ++ q := rfl
  rw [hP, List.length_append]
  have hw1 : w.length = n := by
    rw [hwdef]
    rw [wave_length h false (altVal (n - 1)) (n - 1) (by omega)]
    omega
  have hq1 : 2 * q.length = (n - 2 + 1) * (n - 2 + 2) := by
    rw [hqdef]
    exact planDown_length h (n - 2) (by omega)
  have e1 : n - 2 + 1 = n - 1 := by omega
  have e2 : n - 2 + 2 = n := by omega
  rw [hw1]
  nlinarith [hq1, e1, e2]

/-- **Matching upper bound**: the shortest plan of the family is at most `n(n+1)/2`. -/
theorem quad_minLen_upper (hn : 2 ≤ n) (h : 0 < n) :
    2 * Witness.minLen (quadT n h) ≤ n * (n + 1) := by
  have hsolves := quadPlan_solves hn h
  have hle : Witness.minLen (quadT n h) ≤ (quadPlan hn h).length := Witness.minLen_le hsolves
  have hlen := quadPlan_length hn h
  omega

/-- **`Theta(n^2)`**: the shortest plan of the family lies between `(n-2)(n-1)/2` and `n(n+1)/2`. -/
theorem quad_minLen_theta (hn : 2 ≤ n) (h : 0 < n) :
    (n - 2) * (n - 1) / 2 ≤ Witness.minLen (quadT n h)
      ∧ Witness.minLen (quadT n h) ≤ n * (n + 1) / 2 := by
  have h1 := quad_minLen_ge hn h (quad_solvable hn h)
  have h2 := quad_minLen_upper hn h
  omega

/-- **Headline: the family has `Theta(n^2)` plans.**  For every `n ≥ 2` the task `quadT n h` is
solvable and its shortest plan has length at least `(n-2)(n-1)/2`. -/
theorem quad_minLen_lower_bound (hn : 2 ≤ n) (h : 0 < n) :
    (n - 2) * (n - 1) ≤ 2 * Witness.minLen (quadT n h) :=
  quad_minLen_ge hn h (quad_solvable hn h)

/-- The lower bound in "divided" form. -/
theorem quad_minLen_lower_bound' (hn : 2 ≤ n) (h : 0 < n) :
    (n - 2) * (n - 1) / 2 ≤ Witness.minLen (quadT n h) := by
  have := quad_minLen_lower_bound hn h
  omega

#print axioms quad_plan_length_ge
#print axioms quad_minLen_upper
#print axioms quad_minLen_theta
#print axioms quad_minLen_lower_bound
#print axioms quad_solvable
#print axioms quad_no_linear_bound
#print axioms phi_goal_ge
#print axioms step_le

end Quad
end Strips11
