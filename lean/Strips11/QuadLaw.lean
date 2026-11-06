/-
  `quadT`: THE LOWER BOUND IMPROVED TO `n^2/2 - n/2` AT EVEN `n` (swarm smw53tdna, member m6; addendum 164).

      quad_minLen_ge_even :  Even n -> tri (n-1) <= minLen (quadT n)      -- was tri (n-2)
      quad_minLen_ge_odd  :  Odd  n -> tri (n-2) <= minLen (quadT n)
      quad4/5/6/7_exact   :  exact values at n = 4..7

  `QuadFamily.lean` proves `tri (n-2) <= minLen (quadT n) <= tri n`.  The exact value (assistant's
  own BFS, n = 3..18, reproduced independently by two members) is `tri (n-1)` for even `n` and
  `tri (n-2)` for odd `n`.  So at ODD `n` the bracket's lower end is already exact, and this module
  closes the EVEN case from below: `tri (n-1) = n^2/2 - n/2`, a strict improvement of `n - 1`.

  Consequence: the tree's best machine-checked lower bound for an all-`n` family improves from
  `n^2/2 - 1.5n + 1` to `n^2/2 - n/2` (even `n`), and the remaining gap at even `n` is only on the
  UPPER side (`tri n` proved, `tri (n-1)` true).  Sharpening the upper bound is now the open half.

  Proof: the refined potential `psi = phi + [x_{n-1}] * (n - ...)` over the existing `QuadFamily`
  potential argument.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.QuadFamily

namespace Strips11
namespace Quad

open Finset

variable {n : ℕ}

/-! ### Triangular numbers -/

/-- `k(k+1)/2`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

theorem two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self k
  unfold tri
  rw [hc, show c + c = 2 * c from by ring, Nat.mul_div_right c (by norm_num)]

theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 : 2 * tri (k + 1) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
  have h2 : 2 * tri k = k * (k + 1) := two_mul_tri k
  nlinarith

theorem tri_step (L : ℕ) (hL : 1 ≤ L) : tri (L + 1) = tri (L - 1) + (2 * L + 1) := by
  have h1 := tri_succ L
  have h2 := tri_succ (L - 1)
  rw [show L - 1 + 1 = L from by omega] at h2
  omega

theorem tri_step2 (L : ℕ) : tri (L + 2) = tri L + (2 * L + 3) := by
  have h1 : 2 * tri (L + 2) = (L + 2) * (L + 3) := two_mul_tri (L + 2)
  have h2 : 2 * tri L = L * (L + 1) := two_mul_tri L
  nlinarith

theorem tri_le_phi_iff {m : ℕ} {p : ℕ} (h : m * (m + 1) ≤ 2 * p) : tri m ≤ p := by
  have h2 := two_mul_tri m
  omega

/-! ### The last index -/

/-- The last variable `x_{n-1}`. -/
def last (h : 0 < n) : Fin n := ⟨n - 1, by omega⟩

/-- The variable `x_{n-2}`. -/
def pred (h : 0 < n) : Fin n := ⟨n - 2, by omega⟩

@[simp] theorem last_val (h : 0 < n) : (last h).val = n - 1 := rfl

@[simp] theorem pred_val (h : 0 < n) : (pred h).val = n - 2 := rfl

theorem pred_ne_last (h : 0 < n) (hn : 2 ≤ n) : pred h ≠ last h := by
  intro hh
  have hv : (pred h).val = (last h).val := by rw [hh]
  rw [pred_val, last_val] at hv
  omega

theorem pv_last (h : 0 < n) (hn : 2 ≤ n) : pv (last h) = pred h := by
  apply Fin.ext
  rw [pv_val, last_val, pred_val]
  omega

theorem no_pv_last (h : 0 < n) (hn : 2 ≤ n) : ∀ i : Fin n, pv i ≠ last h := by
  intro i hi
  have hv : (pv i).val = (last h).val := by rw [hi]
  rw [pv_val, last_val] at hv
  have := i.isLt
  omega

/-- `bterm` at the last index is `n-1` exactly on a run start there. -/
theorem bterm_last (h : 0 < n) (hn : 2 ≤ n) (s : State (Fin n)) :
    bterm s (last h) = if s (last h) = s (pred h) then 0 else n - 1 := by
  have h0 : ¬ (((last h : Fin n) : ℕ) = 0) := by
    rw [last_val h]; omega
  unfold bterm
  rw [if_neg h0, pv_last h hn, last_val h]

/-- Writing the last variable changes only the last term of `phi`. -/
theorem phi_set_last (h : 0 < n) (hn : 2 ≤ n) (s : State (Fin n)) (v : Bool) :
    phi (s.set (⟨last h, v⟩ : Lit (Fin n))) + bterm s (last h)
      = phi s + bterm (s.set (⟨last h, v⟩ : Lit (Fin n))) (last h) := by
  have hsplit : ∀ (u : State (Fin n)),
      (∑ i ∈ univ.erase (last h), bterm u i) + bterm u (last h) = phi u := by
    intro u
    unfold phi
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hcongr : (∑ i ∈ univ.erase (last h), bterm (s.set (⟨last h, v⟩ : Lit (Fin n))) i)
      = (∑ i ∈ univ.erase (last h), bterm s i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≠ last h := Finset.ne_of_mem_erase hi
    refine bterm_congr ?_ ?_
    · exact State.set_other s _ (fun hh => hi' hh)
    · exact State.set_other s _ (fun hh => no_pv_last h hn i hh)
  have h1 := hsplit (s.set (⟨last h, v⟩ : Lit (Fin n)))
  have h2 := hsplit s
  rw [hcongr] at h1
  omega

/-! ### The refined potential -/

/-- `n-1` when the last variable is `true`, else `0`. -/
def bonus (h : 0 < n) (s : State (Fin n)) : ℕ := if s (last h) then n - 1 else 0

/-- Run-start sum plus the last-variable bonus. -/
noncomputable def psi (h : 0 < n) (s : State (Fin n)) : ℕ := phi s + bonus h s

theorem psi_def (h : 0 < n) (s : State (Fin n)) :
    psi h s = phi s + (if s (last h) then n - 1 else 0) := rfl

theorem mem_copyActs_iff {a : Action (Fin n)} :
    a ∈ copyActs n ↔ ∃ (i : Fin n) (b : Bool), a = copyTo b i := by
  constructor
  · intro ha
    obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨i, b, rfl⟩
  · rintro ⟨i, b, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩

theorem mem_zeroActs_iff (h : 0 < n) {a : Action (Fin n)} :
    a ∈ zeroActs n h ↔ ∃ (b₀ b : Bool), a = flipTo h b₀ b := by
  constructor
  · intro ha
    obtain ⟨⟨b₀, b⟩, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b₀, b, rfl⟩
  · rintro ⟨b₀, b, rfl⟩
    exact Finset.mem_image.mpr ⟨(b₀, b), Finset.mem_univ _, rfl⟩

/-- An action of the family writing the last variable is a rightward copy into it. -/
theorem acts_last (h : 0 < n) (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (quadT n h).acts)
    (hv : a.eff.var = last h) : ∃ b : Bool, a = copyTo b (last h) := by
  rcases Finset.mem_union.mp ha with hc | hz
  · obtain ⟨i, b, rfl⟩ := mem_copyActs_iff.mp hc
    have hi : i = last h := by
      have hv' : (copyTo b i).eff.var = last h := hv
      have hv'' : (copyTo b i).eff.var = i := rfl
      rw [hv''] at hv'
      exact hv'
    rw [hi]
    exact ⟨b, rfl⟩
  · obtain ⟨b₀, b, rfl⟩ := mem_zeroActs_iff h |>.mp hz
    exfalso
    have hv' : (flipTo h b₀ b).eff.var = last h := hv
    have hv2 : (flipTo h b₀ b).eff.var = (⟨0, h⟩ : Fin n) := rfl
    rw [hv2] at hv'
    have hval := last_val h
    rw [← hv'] at hval
    have hzero : ((⟨0, h⟩ : Fin n)).val = 0 := rfl
    rw [hzero] at hval
    omega

theorem copyTo_last_pre (h : 0 < n) (hn : 2 ≤ n) (b : Bool) :
    (copyTo b (last h)).pre = (⟨pred h, b⟩ : Lit (Fin n)) := by
  have h1 : ((last h).val - 1) = (pred h).val := by
    rw [last_val h, pred_val h]; omega
  apply Lit.mk.injEq _ _ _ _ |>.mpr
  refine ⟨?_, rfl⟩
  exact Fin.ext h1

theorem copyTo_last_eff (h : 0 < n) (b : Bool) :
    (copyTo b (last h)).eff = (⟨last h, b⟩ : Lit (Fin n)) := rfl

/-- **Writing the last variable: `psi` does not increase.**  The guard forces `x_{n-2} = b`. -/
theorem psi_last_write (h : 0 < n) (hn : 2 ≤ n) (s : State (Fin n)) (b : Bool)
    (hpre : s (pred h) = b) :
    psi h (s.set (⟨last h, b⟩ : Lit (Fin n))) ≤ psi h s + 1 := by
  set s' := s.set (⟨last h, b⟩ : Lit (Fin n)) with hs'
  have hlast' : s' (last h) = b := State.set_same s _
  have hpred' : s' (pred h) = s (pred h) :=
    State.set_other s _ (pred_ne_last h hn)
  have hb_after : bterm s' (last h) = 0 := by
    rw [bterm_last h hn]
    rw [if_pos]
    rw [hlast', hpred', hpre]
  have hphi := phi_set_last h hn s b
  rw [← hs', hb_after] at hphi
  have hb_s : bterm s (last h) = (if s (last h) = b then 0 else n - 1) := by
    rw [bterm_last h hn, hpre]
  have hpsi_s : psi h s = phi s + (if s (last h) then n - 1 else 0) := psi_def h s
  have hpsi' : psi h s' = phi s' + (if b then n - 1 else 0) := by
    rw [psi_def, hlast']
  have hb_sif : bterm s (last h) = (if s (last h) = b then 0 else n - 1) := by
    rw [bterm_last h hn, hpre]
  rw [hb_sif] at hphi
  rw [hpsi', hpsi_s]
  have key : (if b then n - 1 else 0)
      ≤ (if s (last h) then n - 1 else 0) + (if s (last h) = b then 0 else n - 1) := by
    rcases b with _ | _ <;> rcases hsl : s (last h) with _ | _ <;> simp [hsl]
  omega

/-- **The step law for `psi`.** -/
theorem psi_step_le (h : 0 < n) (hn : 2 ≤ n) (s : State (Fin n)) (a : Action (Fin n))
    (ha : a ∈ (quadT n h).acts) (hs : s.Sat a.pre) :
    psi h (step s a) ≤ psi h s + 1 := by
  have hphi := step_le h s a ha hs
  by_cases hlast : a.eff.var = last h
  · obtain ⟨b, hb⟩ := acts_last h hn ha hlast
    rw [hb] at hs ⊢
    have hpre : s (pred h) = b := by
      have h2 := hs
      rw [copyTo_last_pre h hn b] at h2
      simpa [State.Sat] using h2
    have heff : step s (copyTo b (last h)) = s.set (⟨last h, b⟩ : Lit (Fin n)) := by
      unfold step
      rw [copyTo_last_eff h b]
    rw [heff]
    exact psi_last_write h hn s b hpre
  · have hstep_last : (step s a) (last h) = s (last h) := by
      unfold step
      exact State.set_other s _ (fun hh => hlast hh.symm)
    have hbonus : bonus h (step s a) = bonus h s := by
      unfold bonus
      rw [hstep_last]
    unfold psi
    rw [hbonus]
    omega

/-- **Run law for `psi`.** -/
theorem psi_run_le (h : 0 < n) (hn : 2 ≤ n) (T : Task (Fin n))
    (hsub : ∀ a ∈ T.acts, a ∈ (quadT n h).acts)
    (s : State (Fin n)) (π : List (Action (Fin n))) (hv : T.Valid s π) :
    psi h (run s π) ≤ psi h s + π.length := by
  induction π generalizing s with
  | nil => simp [run]
  | cons a t ih =>
      obtain ⟨ha, hp, ht⟩ := hv
      have hstep : psi h (step s a) ≤ psi h s + 1 := psi_step_le h hn s a (hsub a ha) hp
      have hrec := ih (step s a) ht
      show psi h (run (step s a) t) ≤ psi h s + (a :: t).length
      simp only [List.length_cons]
      omega

theorem psi_init (h : 0 < n) : psi h (fun _ => false : State (Fin n)) = 0 := by
  rw [psi_def, phi_const]
  simp [last]

/-! ### Goal estimates -/

/-- Goal satisfaction gives the alternating pattern on `0, …, n-2`. -/
theorem goal_val (h : 0 < n) (hn : 2 ≤ n) {s : State (Fin n)}
    (hs : ∀ l ∈ quadGoal n, s.Sat l) (i : Fin n) (hi : i.val < n - 1) :
    s i = altVal i.val := by
  have hmem : (⟨i, altVal i.val⟩ : Lit (Fin n)) ∈ quadGoal n := by
    rw [quadGoal]
    exact Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
  have h2 := hs _ hmem
  simpa [State.Sat] using h2

/-- The run starts `1, …, n-2` are present at any goal state. -/
theorem goal_bterm (h : 0 < n) (hn : 2 ≤ n) {s : State (Fin n)}
    (hs : ∀ l ∈ quadGoal n, s.Sat l) (k : Fin (n - 2)) :
    bterm s ⟨k.val + 1, by have := k.isLt; omega⟩ = (k.val + 1) := by
  have hklt : k.val + 1 < n := by have := k.isLt; omega
  have hilt : k.val + 1 < n - 1 := by have := k.isLt; omega
  set j : Fin n := ⟨k.val + 1, hklt⟩ with hj
  have hsi : s j = altVal j.val := goal_val h hn hs j hilt
  have hpvv : (pv j).val = k.val := by simp [pv_val, hj]
  have hspv : s (pv j) = altVal k.val := by
    have h2 : s (pv j) = altVal (pv j).val := by
      apply goal_val h hn hs
      rw [hpvv]; have := k.isLt; omega
    rwa [hpvv] at h2
  have hne : ¬ (s j = s (pv j)) := by
    rw [hsi, hspv, hj]
    exact altVal_ne k.val
  have hcond : ¬ ((j : ℕ) = 0) := by
    show ¬ (k.val + 1 = 0)
    omega
  unfold bterm
  rw [if_neg hcond, if_neg hne, hj]

/-- At a goal state `phi >= tri (n-2)`, with the last term counted separately. -/
theorem goal_phi_split (h : 0 < n) (hn : 2 ≤ n) {s : State (Fin n)}
    (hs : ∀ l ∈ quadGoal n, s.Sat l) :
    (n - 2) * (n - 1) + 2 * bterm s (last h) ≤ 2 * phi s := by
  set g : Fin (n - 2) → Fin n := fun k => ⟨k.val + 1, by have := k.isLt; omega⟩ with hg
  have hginj : Function.Injective g := by
    intro a b hab
    have hv : (g a).val = (g b).val := by rw [hab]
    simp only [hg] at hv
    exact Fin.ext (by omega)
  have hbterm : ∀ k : Fin (n - 2), bterm s (g k) = (k.val + 1) := fun k => goal_bterm h hn hs k
  have himg : (∑ k : Fin (n - 2), bterm s (g k))
      = ∑ i ∈ (Finset.univ : Finset (Fin (n - 2))).image g, bterm s i := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact hginj hxy
  have hsum_eq : (∑ k : Fin (n - 2), bterm s (g k)) = ∑ k : Fin (n - 2), (k.val + 1) :=
    Finset.sum_congr rfl (fun k _ => hbterm k)
  have hsub : (Finset.univ : Finset (Fin (n - 2))).image g ⊆ univ.erase (last h) := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hxl
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hx
    have hv : (g k).val = (last h).val := by rw [hk, hxl]
    simp only [hg, last_val h] at hv
    have := k.isLt
    omega
  have hle : (∑ i ∈ (Finset.univ : Finset (Fin (n - 2))).image g, bterm s i)
      ≤ ∑ i ∈ univ.erase (last h), bterm s i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
  have hsplit : phi s = (∑ i ∈ univ.erase (last h), bterm s i) + bterm s (last h) := by
    unfold phi
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have hformula : 2 * (∑ k : Fin (n - 2), (k.val + 1)) = (n - 2) * (n - 1) := by
    have hf := two_mul_sum_fin (n - 2)
    rw [hf]
    have h1 : (n - 2) + 1 = n - 1 := by omega
    rw [h1]
  rw [← himg, hsum_eq] at hle
  nlinarith [hformula, hle, hsplit]

theorem altVal_add_two' : ∀ r : ℕ, altVal (r + 2) = altVal r := by
  intro r
  rw [altVal_succ, altVal_succ, Bool.not_not]

theorem altVal_even {k : ℕ} (hk : Even k) : altVal k = true := by
  obtain ⟨r, rfl⟩ := hk
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [show r + 1 + (r + 1) = (r + r) + 2 from by ring, altVal_add_two' (r + r)]
      exact ih

theorem altVal_odd {k : ℕ} (hk : Odd k) : altVal k = false := by
  obtain ⟨r, rfl⟩ := hk
  rw [show 2 * r + 1 = (2 * r) + 1 from rfl, altVal_succ, altVal_even ⟨r, by ring⟩]
  rfl

/-- **Every goal state has `psi >= tri (n-1)` for even `n`.** -/
theorem psi_goal_ge_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n) {s : State (Fin n)}
    (hs : ∀ l ∈ quadGoal n, s.Sat l) : tri (n - 1) ≤ psi h s := by
  have hsplit := goal_phi_split h hn hs
  have hstep : tri (n - 1) = tri (n - 2) + (n - 1) := by
    have h := tri_succ (n - 2)
    have h1 : n - 2 + 1 = n - 1 := by omega
    rw [h1] at h
    exact h
  rw [psi_def]
  by_cases hlast : s (last h) = true
  · rw [if_pos hlast]
    have hphi : tri (n - 2) ≤ phi s := by
      apply tri_le_phi_iff
      have hprod : (n - 2) * (n - 2 + 1) = (n - 2) * (n - 1) := by
        rw [show n - 2 + 1 = n - 1 from by omega]
      have hb : 0 ≤ 2 * bterm s (last h) := Nat.zero_le _
      omega
    omega
  · rw [if_neg hlast]
    have hsv : s (last h) = false := by simpa using hlast
    have hpred : s (pred h) = true := by
      have h1 : (pred h).val < n - 1 := by rw [pred_val h]; omega
      have h2 := goal_val h hn hs (pred h) h1
      rw [h2]
      obtain ⟨r, hr⟩ := hev
      have h3 : Even (n - 2) := by
        refine ⟨r - 1, ?_⟩
        omega
      exact altVal_even h3
    have hne : ¬ (s (last h) = s (pred h)) := by
      rw [hsv, hpred]; simp
    have hb : bterm s (last h) = n - 1 := by
      rw [bterm_last h hn, if_neg hne]
    rw [hb] at hsplit
    have hprod : (n - 2) * (n - 2 + 1) = (n - 2) * (n - 1) := by
      rw [show n - 2 + 1 = n - 1 from by omega]
    have hmul := two_mul_tri (n - 2)
    omega

/-- **Every goal state has `psi >= tri (n-2)` for odd `n`.** -/
theorem psi_goal_ge_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n) {s : State (Fin n)}
    (hs : ∀ l ∈ quadGoal n, s.Sat l) : tri (n - 2) ≤ psi h s := by
  rw [psi_def]
  have hsplit := goal_phi_split h hn hs
  have hphi : tri (n - 2) ≤ phi s := by
    apply tri_le_phi_iff
    have hprod : (n - 2) * (n - 2 + 1) = (n - 2) * (n - 1) := by
      rw [show n - 2 + 1 = n - 1 from by omega]
    have hb : 0 ≤ 2 * bterm s (last h) := Nat.zero_le _
    omega
  exact le_trans hphi (Nat.le_add_right _ _)

/-! ### The lower bounds on `minLen` -/

theorem plan_length_ge_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n)
    {π : List (Action (Fin n))} (hπ : (quadT n h).Solves π) :
    tri (n - 1) ≤ π.length := by
  obtain ⟨hv, hgs⟩ := hπ
  have hrun := psi_run_le h hn (quadT n h) (fun a ha => ha) (quadT n h).init π hv
  have hinit : psi h (quadT n h).init = 0 := psi_init h
  have hfin := psi_goal_ge_even h hn hev hgs
  rw [hinit] at hrun
  omega

theorem plan_length_ge_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n)
    {π : List (Action (Fin n))} (hπ : (quadT n h).Solves π) :
    tri (n - 2) ≤ π.length := by
  obtain ⟨hv, hgs⟩ := hπ
  have hrun := psi_run_le h hn (quadT n h) (fun a ha => ha) (quadT n h).init π hv
  have hinit : psi h (quadT n h).init = 0 := psi_init h
  have hfin := psi_goal_ge_odd h hn hod hgs
  rw [hinit] at hrun
  omega

/-- `minLen` lower bound, even `n`: `tri (n-1)`. -/
theorem quad_minLen_ge_even (h : 0 < n) (hn : 2 ≤ n) (hev : Even n)
    (hsol : (quadT n h).Solvable) : tri (n - 1) ≤ Witness.minLen (quadT n h) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  rw [← hlen]
  exact plan_length_ge_even h hn hev hπ

/-- `minLen` lower bound, odd `n`: `tri (n-2)`. -/
theorem quad_minLen_ge_odd (h : 0 < n) (hn : 2 ≤ n) (hod : Odd n)
    (hsol : (quadT n h).Solvable) : tri (n - 2) ≤ Witness.minLen (quadT n h) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  rw [← hlen]
  exact plan_length_ge_odd h hn hod hπ



/-! ### Explicit optimal plans for small `n` (decided, not fitted) -/

/-- The optimal plan for `n = 4` (6 steps). -/
def plan4 : List (Action (Fin 4)) :=
  [flipTo (n := 4) (by norm_num) false true,
    copyTo (n := 4) true ⟨1, by decide⟩,
    copyTo (n := 4) true ⟨2, by decide⟩,
    flipTo (n := 4) (by norm_num) true false,
    copyTo (n := 4) false ⟨1, by decide⟩,
    flipTo (n := 4) (by norm_num) false true]

theorem plan4_solves : (quadT 4 (by norm_num)).Solves plan4 := by decide

/-- The optimal plan for `n = 5` (6 steps). -/
def plan5 : List (Action (Fin 5)) :=
  [flipTo (n := 5) (by norm_num) false true,
    copyTo (n := 5) true ⟨1, by decide⟩,
    copyTo (n := 5) true ⟨2, by decide⟩,
    flipTo (n := 5) (by norm_num) true false,
    copyTo (n := 5) false ⟨1, by decide⟩,
    flipTo (n := 5) (by norm_num) false true]

theorem plan5_solves : (quadT 5 (by norm_num)).Solves plan5 := by decide

/-- The optimal plan for `n = 6` (15 steps). -/
def plan6 : List (Action (Fin 6)) :=
  [flipTo (n := 6) (by norm_num) false true,
    copyTo (n := 6) true ⟨1, by decide⟩,
    copyTo (n := 6) true ⟨2, by decide⟩,
    flipTo (n := 6) (by norm_num) true false,
    copyTo (n := 6) false ⟨1, by decide⟩,
    flipTo (n := 6) (by norm_num) false true,
    copyTo (n := 6) true ⟨3, by decide⟩,
    copyTo (n := 6) true ⟨4, by decide⟩,
    copyTo (n := 6) false ⟨2, by decide⟩,
    copyTo (n := 6) false ⟨3, by decide⟩,
    copyTo (n := 6) true ⟨1, by decide⟩,
    copyTo (n := 6) true ⟨2, by decide⟩,
    flipTo (n := 6) (by norm_num) true false,
    copyTo (n := 6) false ⟨1, by decide⟩,
    flipTo (n := 6) (by norm_num) false true]

theorem plan6_solves : (quadT 6 (by norm_num)).Solves plan6 := by decide

/-- The optimal plan for `n = 7` (15 steps). -/
def plan7 : List (Action (Fin 7)) :=
  [flipTo (n := 7) (by norm_num) false true,
    copyTo (n := 7) true ⟨1, by decide⟩,
    copyTo (n := 7) true ⟨2, by decide⟩,
    flipTo (n := 7) (by norm_num) true false,
    copyTo (n := 7) false ⟨1, by decide⟩,
    flipTo (n := 7) (by norm_num) false true,
    copyTo (n := 7) true ⟨3, by decide⟩,
    copyTo (n := 7) true ⟨4, by decide⟩,
    copyTo (n := 7) false ⟨2, by decide⟩,
    copyTo (n := 7) false ⟨3, by decide⟩,
    copyTo (n := 7) true ⟨1, by decide⟩,
    copyTo (n := 7) true ⟨2, by decide⟩,
    flipTo (n := 7) (by norm_num) true false,
    copyTo (n := 7) false ⟨1, by decide⟩,
    flipTo (n := 7) (by norm_num) false true]

theorem plan7_solves : (quadT 7 (by norm_num)).Solves plan7 := by decide


/-! ### Exact values at `n = 4, 5, 6, 7` -/

theorem quad4_exact : Witness.minLen (quadT 4 (by norm_num)) = 6 := by
  have hle : Witness.minLen (quadT 4 (by norm_num)) ≤ plan4.length :=
    Witness.minLen_le plan4_solves
  have hge := quad_minLen_ge_even (n := 4) (by norm_num) (by norm_num)
    (show Even 4 from ⟨2, by norm_num⟩) ⟨plan4, plan4_solves⟩
  have h1 : plan4.length = 6 := rfl
  have h2 : tri (4 - 1) = 6 := rfl
  omega

theorem quad5_exact : Witness.minLen (quadT 5 (by norm_num)) = 6 := by
  have hle : Witness.minLen (quadT 5 (by norm_num)) ≤ plan5.length :=
    Witness.minLen_le plan5_solves
  have hge := quad_minLen_ge_odd (n := 5) (by norm_num) (by norm_num)
    (show Odd 5 from ⟨2, by norm_num⟩) ⟨plan5, plan5_solves⟩
  have h1 : plan5.length = 6 := rfl
  have h2 : tri (5 - 2) = 6 := rfl
  omega

theorem quad6_exact : Witness.minLen (quadT 6 (by norm_num)) = 15 := by
  have hle : Witness.minLen (quadT 6 (by norm_num)) ≤ plan6.length :=
    Witness.minLen_le plan6_solves
  have hge := quad_minLen_ge_even (n := 6) (by norm_num) (by norm_num)
    (show Even 6 from ⟨3, by norm_num⟩) ⟨plan6, plan6_solves⟩
  have h1 : plan6.length = 15 := rfl
  have h2 : tri (6 - 1) = 15 := rfl
  omega

theorem quad7_exact : Witness.minLen (quadT 7 (by norm_num)) = 15 := by
  have hle : Witness.minLen (quadT 7 (by norm_num)) ≤ plan7.length :=
    Witness.minLen_le plan7_solves
  have hge := quad_minLen_ge_odd (n := 7) (by norm_num) (by norm_num)
    (show Odd 7 from ⟨3, by norm_num⟩) ⟨plan7, plan7_solves⟩
  have h1 : plan7.length = 15 := rfl
  have h2 : tri (7 - 2) = 15 := rfl
  omega


end Quad
end Strips11
#print axioms Strips11.Quad.quad_minLen_ge_even
#print axioms Strips11.Quad.quad_minLen_ge_odd
#print axioms Strips11.Quad.quad4_exact
#print axioms Strips11.Quad.quad5_exact
#print axioms Strips11.Quad.quad6_exact
#print axioms Strips11.Quad.quad7_exact
