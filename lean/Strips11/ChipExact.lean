import Strips11.Chip

set_option maxHeartbeats 2000000

namespace Strips11
namespace M6Exact

open M4Chip

variable {n : ℕ}

/-! ### Indicator of a bit, as an integer -/

/-- The indicator of a Boolean, as an integer. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem bitZ_true : bitZ true = 1 := rfl
@[simp] theorem bitZ_false : bitZ false = 0 := rfl

theorem bitZ_nonneg (b : Bool) : 0 ≤ bitZ b := by cases b <;> simp

theorem bitZ_le_one (b : Bool) : bitZ b ≤ 1 := by cases b <;> simp

theorem bitZ_not (b : Bool) : bitZ (!b) = 1 - bitZ b := by cases b <;> simp

theorem bitZ_eq_one_iff {b : Bool} : bitZ b = 1 ↔ b = true := by
  cases b <;> simp

theorem bitZ_eq_zero_iff {b : Bool} : bitZ b = 0 ↔ b = false := by
  cases b <;> simp

theorem bitZ_eq (b : Bool) (h : b = true) : bitZ b = 1 := by simp [h]

/-- A single-move indicator: `1` at the site `u`. -/
def singZ (u v : Fin n) : ℤ := if v = u then 1 else 0

/-- The annihilation indicator of a move at `u` into the site `v`. -/
def annZ (c : Fin n → Bool) (u v : Fin n) : ℤ :=
  if c (nxt u) = true ∧ nxt u = v then 1 else 0

theorem annZ_nonneg (c : Fin n → Bool) (u v : Fin n) : 0 ≤ annZ c u v := by
  unfold annZ; split <;> norm_num

theorem annZ_eq (c : Fin n → Bool) (u v : Fin n) (h : c (nxt u) = true ∧ nxt u = v) :
    annZ c u v = 1 := by unfold annZ; rw [if_pos h]

/-! ### The per-site move count of one move -/

@[simp] theorem kcount_nil (v : Fin n) : kcount ([] : List (Fin n)) v = 0 := rfl

theorem kcount_single (u v : Fin n) : kcount [u] v = if u = v then 1 else 0 := by
  unfold kcount
  by_cases h : u = v
  · simp [h]
  · simp [h]

theorem kcount_single_Z (u v : Fin n) : (kcount [u] v : ℤ) = singZ u v := by
  rw [kcount_single]; unfold singZ
  by_cases h : u = v
  · simp [h]
  · simp [h, Ne.symm h]

theorem kcount_cons (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    kcount (u :: t) v = kcount [u] v + kcount t v := by
  unfold kcount
  rw [List.filter_cons]
  by_cases h : u = v
  · simp [h]; omega
  · simp [h]

theorem kcount_append (L₁ L₂ : List (Fin n)) (v : Fin n) :
    kcount (L₁ ++ L₂) v = kcount L₁ v + kcount L₂ v := by
  unfold kcount
  rw [List.filter_append, List.length_append]

theorem kcount_single_prv_Z (u v : Fin n) : (kcount [u] (prv v) : ℤ) = singZ (nxt u) v := by
  rw [kcount_single_Z]
  unfold singZ
  by_cases h : v = nxt u
  · subst h; simp [prv_nxt]
  · have h2 : ¬ (prv v = u) := by
      intro hh; exact h (by rw [← nxt_prv v, hh])
    simp [h, h2]

theorem kcount_cons_Z (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    (kcount (u :: t) v : ℤ) = singZ u v + (kcount t v : ℤ) := by
  rw [kcount_cons]
  push_cast
  rw [kcount_single_Z]

theorem kcount_cons_prv_Z (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    (kcount (u :: t) (prv v) : ℤ) = singZ (nxt u) v + (kcount t (prv v) : ℤ) := by
  rw [kcount_cons]
  push_cast
  rw [kcount_single_prv_Z]

/-! ### The annihilation count -/

/-- Number of annihilation events at site `v` in the list of moves, run from configuration `c`. -/
def xcount (c : Fin n → Bool) : List (Fin n) → Fin n → ℕ
  | [], _ => 0
  | u :: t, v => (if c (nxt u) = true ∧ nxt u = v then 1 else 0) + xcount (chipStep c u) t v

@[simp] theorem xcount_nil (c : Fin n → Bool) (v : Fin n) : xcount c [] v = 0 := rfl

@[simp] theorem xcount_cons (c : Fin n → Bool) (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    xcount c (u :: t) v =
      (if c (nxt u) = true ∧ nxt u = v then 1 else 0) + xcount (chipStep c u) t v := rfl

theorem xcount_cons_Z (c : Fin n → Bool) (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    (xcount c (u :: t) v : ℤ) = annZ c u v + (xcount (chipStep c u) t v : ℤ) := by
  rw [xcount_cons]
  unfold annZ
  push_cast
  ring

theorem xcount_append (c : Fin n → Bool) (L₁ L₂ : List (Fin n)) (v : Fin n) :
    xcount c (L₁ ++ L₂) v = xcount c L₁ v + xcount (chipRun c L₁) L₂ v := by
  induction L₁ generalizing c with
  | nil => simp
  | cons u t ih =>
    show (if c (nxt u) = true ∧ nxt u = v then 1 else 0)
        + xcount (chipStep c u) (t ++ L₂) v
      = ((if c (nxt u) = true ∧ nxt u = v then 1 else 0) + xcount (chipStep c u) t v)
        + xcount (chipRun (chipStep c u) t) L₂ v
    rw [ih (chipStep c u)]
    ring

/-- **The one-move balance identity.**  A move at the occupied site `u` changes the indicator at
`v` by `[v = nxt u] - [v = u]` and creates an annihilation at `nxt u` when that site is occupied. -/
theorem balance_step (hn : 2 ≤ n) (c : Fin n → Bool) (u : Fin n) (hu : c u = true) (v : Fin n) :
    bitZ (chipStep c u v) = bitZ (c v) + singZ (nxt u) v - singZ u v - 2 * annZ c u v := by
  have hne : nxt u ≠ u := nxt_ne_self hn u
  by_cases h1 : v = nxt u
  · subst v
    cases hb : c (nxt u) <;>
      simp_all [chipStep_apply, singZ, annZ, bitZ, prv_nxt]
  · by_cases h2 : v = u
    · subst v
      cases hb : c (nxt u) <;>
        simp_all [chipStep_apply, singZ, annZ, bitZ]
    · have h1' : nxt u ≠ v := fun hh => h1 hh.symm
      cases hb : c (nxt u) <;>
        simp_all [chipStep_apply, singZ, annZ, bitZ]

/-! ### The balance law along a play -/

/-- The indicator of the run configuration. -/
theorem bitZ_chipRun_eq (c : Fin n → Bool) (L : List (Fin n)) (hn : 2 ≤ n)
    (h : ChipValid c L) (v : Fin n) :
    bitZ (chipRun c L v)
      = bitZ (c v) + (kcount L (prv v) : ℤ) - (kcount L v : ℤ) - 2 * (xcount c L v : ℤ) := by
  induction L generalizing c with
  | nil => simp
  | cons u t ih =>
    have hu : c u = true := h.1
    have htail : ChipValid (chipStep c u) t := h.2
    have hstep := balance_step (n := n) hn c u hu v
    have hrec := ih (c := chipStep c u) htail
    show bitZ (chipRun (chipStep c u) t v) = _
    rw [hrec, hstep, kcount_cons_prv_Z, kcount_cons_Z, xcount_cons_Z]
    ring

/-- **The balance law.**  In a valid play from `A` to `B` the per-site move counts `k`, the
annihilation counts `x` and the endpoint indicators satisfy

    k v - k (prv v) = 1_A(v) - 1_B(v) - 2 x v .  -/
theorem balance_law {A B : Fin n → Bool} {L : List (Fin n)} (hn : 2 ≤ n)
    (h : ChipValid A L) (hend : chipRun A L = B) (v : Fin n) :
    (kcount L v : ℤ) - (kcount L (prv v) : ℤ)
      = bitZ (A v) - bitZ (B v) - 2 * (xcount A L v : ℤ) := by
  have hb := bitZ_chipRun_eq (c := A) (L := L) hn h v
  rw [hend] at hb
  linarith


/-! ### The cyclic predecessor as an equivalence -/

/-- The cyclic predecessor, as an equivalence of `Fin n`. -/
def prvEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := fun v => prv v
  invFun := fun v => nxt v
  left_inv := fun v => nxt_prv v
  right_inv := fun v => prv_nxt v

theorem sum_prv (f : Fin n → ℤ) : ∑ v, f (prv v) = ∑ v, f v :=
  Fintype.sum_equiv (prvEquiv n) (fun v => f (prv v)) f (fun v => rfl)

theorem sum_nxt (f : Fin n → ℤ) : ∑ v, f (nxt v) = ∑ v, f v :=
  Fintype.sum_equiv (prvEquiv n).symm (fun v => f (nxt v)) f (fun v => rfl)

theorem sum_singZ (u : Fin n) : ∑ v, singZ u v = 1 := by
  unfold singZ
  rw [Finset.sum_ite_eq' Finset.univ u (fun _ => (1 : ℤ)), if_pos (Finset.mem_univ u)]

/-- The total number of moves of a list is the sum of its per-site counts. -/
theorem sum_kcount (L : List (Fin n)) : ∑ v, (kcount L v : ℤ) = (L.length : ℤ) := by
  induction L with
  | nil => simp
  | cons u t ih =>
    have h1 : ∀ v, (kcount (u :: t) v : ℤ) = singZ u v + (kcount t v : ℤ) := kcount_cons_Z u t
    calc ∑ v, (kcount (u :: t) v : ℤ)
        = ∑ v, (singZ u v + (kcount t v : ℤ)) := Finset.sum_congr rfl (fun v _ => h1 v)
      _ = ∑ v, singZ u v + ∑ v, (kcount t v : ℤ) := by rw [Finset.sum_add_distrib]
      _ = 1 + (t.length : ℤ) := by rw [sum_singZ, ih]
      _ = ((u :: t).length : ℤ) := by simp; ring

/-! ### The difference vector and the potential -/

/-- The difference vector `c - 2x`, with `c = 1_A - 1_B`. -/
def dx (A B : Fin n → Bool) (x : Fin n → ℕ) (v : Fin n) : ℤ :=
  bitZ (A v) - bitZ (B v) - 2 * (x v : ℤ)

/-- The potential of the profile `x`, normalised at the site `0`: its differences are `dx`. -/
def pot (A B : Fin n → Bool) (x : Fin n → ℕ) (v : Fin n) : ℤ :=
  ∑ j ∈ Finset.range v.val, (if h : j + 1 < n then dx A B x ⟨j + 1, h⟩ else 0)

theorem pot_zero (A B : Fin n → Bool) (x : Fin n → ℕ) (h0 : 0 < n) :
    pot A B x ⟨0, h0⟩ = 0 := by
  unfold pot
  simp

theorem pot_succ (A B : Fin n → Bool) (x : Fin n → ℕ) (m : ℕ) (hm : m + 1 < n) :
    pot A B x ⟨m + 1, hm⟩ = pot A B x ⟨m, by omega⟩ + dx A B x ⟨m + 1, hm⟩ := by
  unfold pot
  rw [Finset.sum_range_succ]
  rw [dif_pos hm]

theorem prv_succ {m : ℕ} (hm : m + 1 < n) :
    prv (⟨m + 1, hm⟩ : Fin n) = ⟨m, by omega⟩ := by
  refine Fin.ext ?_
  rw [prv_val]
  have h1 : m + 1 + n - 1 = m + n := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem prv_zero (h0 : 0 < n) : prv (⟨0, h0⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
  refine Fin.ext ?_
  rw [prv_val]
  have h1 : (0 + n - 1) = n - 1 := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- The sum of the shifted differences over a full cycle. -/
theorem sum_shift_dx (hn : 2 ≤ n) (A B : Fin n → Bool) (x : Fin n → ℕ) :
    (∑ j ∈ Finset.range n, (if h : j + 1 < n then dx A B x ⟨j + 1, h⟩ else 0))
      = (∑ v, dx A B x v) - dx A B x ⟨0, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set f : ℕ → ℤ := fun i => (if h : i < m + 1 then dx A B x ⟨i, h⟩ else 0) with hf
  have A1 : (∑ v : Fin (m + 1), dx A B x v) = ∑ i ∈ Finset.range (m + 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range f (m + 1)]
    exact Finset.sum_congr rfl (fun i _ => by
      show dx A B x i = (if h : (i : ℕ) < m + 1 then dx A B x ⟨i, h⟩ else 0)
      rw [dif_pos i.isLt])
  have A2 : (∑ i ∈ Finset.range (m + 1), f i)
      = (∑ k ∈ Finset.range m, (if h : k + 1 < m + 1 then dx A B x ⟨k + 1, h⟩ else 0)) + dx A B x ⟨0, by omega⟩ := by
    have A2a := Finset.sum_range_succ' (f := f) (n := m)
    have h0 : f 0 = dx A B x ⟨0, by omega⟩ := by simp [hf]
    have hs : (∑ k ∈ Finset.range m, f (k + 1))
        = ∑ k ∈ Finset.range m, (if h : k + 1 < m + 1 then dx A B x ⟨k + 1, h⟩ else 0) :=
      Finset.sum_congr rfl (fun k _ => by
        show f (k + 1) = (if h : k + 1 < m + 1 then dx A B x ⟨k + 1, h⟩ else 0)
        rw [hf])
    rw [A2a, h0, hs]
  have A3 : (∑ j ∈ Finset.range (m + 1), (if h : j + 1 < m + 1 then dx A B x ⟨j + 1, h⟩ else 0))
      = ∑ k ∈ Finset.range m, (if h : k + 1 < m + 1 then dx A B x ⟨k + 1, h⟩ else 0) := by
    rw [Finset.sum_range_succ (f := fun j => (if h : j + 1 < m + 1 then dx A B x ⟨j + 1, h⟩ else 0)) (n := m)]
    have hlast : ¬ (m + 1 < m + 1) := by omega
    rw [dif_neg hlast, add_zero]
  rw [A3, A1, A2]
  ring

/-- The potential has the required differences, provided the profile is admissible. -/
theorem pot_diff (hn : 2 ≤ n) (A B : Fin n → Bool) (x : Fin n → ℕ)
    (hcyc : (∑ v, dx A B x v) = 0) (v : Fin n) :
    pot A B x v - pot A B x (prv v) = dx A B x v := by
  have h0 : 0 < n := by omega
  rcases Nat.eq_zero_or_pos v.val with hv | hv
  · have hv0 : v = ⟨0, h0⟩ := Fin.ext (by simpa using hv)
    rw [hv0, pot_zero A B x h0, prv_zero h0]
    have hpot : pot A B x ⟨n - 1, by omega⟩
        = -(dx A B x ⟨0, h0⟩) := by
      have h1 : pot A B x ⟨n - 1, by omega⟩
          = ∑ j ∈ Finset.range (n - 1), (if h : j + 1 < n then dx A B x ⟨j + 1, h⟩ else 0) := rfl
      rw [h1]
      have h2 : (∑ j ∈ Finset.range n, (if h : j + 1 < n then dx A B x ⟨j + 1, h⟩ else 0))
          = (∑ j ∈ Finset.range (n - 1), (if h : j + 1 < n then dx A B x ⟨j + 1, h⟩ else 0)) + 0 := by
        have hsucc := Finset.sum_range_succ
          (f := fun j => (if h : j + 1 < n then dx A B x ⟨j + 1, h⟩ else 0)) (n := n - 1)
        rw [show n - 1 + 1 = n from by omega] at hsucc
        rw [hsucc]
        have hlast : ¬ (n < n) := by omega
        simp only [dif_neg hlast, add_zero]
      have h3 := sum_shift_dx hn A B x
      rw [hcyc] at h3
      linarith
    rw [hpot]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, v.val = m + 1 := ⟨v.val - 1, by omega⟩
    have hvm : v = ⟨m + 1, by omega⟩ := Fin.ext (by simpa using hm)
    rw [hvm, prv_succ (m := m) (by omega), pot_succ]
    ring


/-! ### The minimum of a potential, and constancy along the cycle -/

/-- The minimum of an integer-valued function on the cycle. -/
noncomputable def minv (hn : 0 < n) (f : Fin n → ℤ) : ℤ :=
  (Finset.univ.image f).min' (by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact hne.image f)

theorem minv_le (hn : 0 < n) (f : Fin n → ℤ) (v : Fin n) : minv hn f ≤ f v :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ v))

theorem le_minv (hn : 0 < n) (f : Fin n → ℤ) (m : ℤ) (h : ∀ v, m ≤ f v) : m ≤ minv hn f :=
  Finset.le_min' _ _ _ (fun y hy => by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hy
    exact h v)

/-- A function on the cycle that does not change when stepping backwards is constant. -/
theorem eq_const_of_prv_step (hn : 2 ≤ n) {f : Fin n → ℤ} (h : ∀ v, f v = f (prv v)) :
    ∀ (m : ℕ) (hm : m < n), f ⟨m, hm⟩ = f ⟨0, by omega⟩ := by
  intro m
  induction m with
  | zero => intro hm; rfl
  | succ m ih =>
    intro hm
    rw [h ⟨m + 1, hm⟩, prv_succ hm]
    exact ih (by omega)

/-- **The per-move invariant, integrated: the lower half of the exact chip distance.** -/
theorem length_ge_pot (hn : 2 ≤ n) {A B : Fin n → Bool} {L : List (Fin n)}
    (hval : ChipValid A L) (hend : chipRun A L = B) :
    (∑ v, pot A B (xcount A L) v) - (n : ℤ) * minv (by omega) (pot A B (xcount A L))
      ≤ (L.length : ℤ) := by
  have h0 : 0 < n := by omega
  -- the cycle condition for the profile of the play
  have hcyc : (∑ v, dx A B (xcount A L) v) = 0 := by
    have h1 : (∑ v, ((kcount L v : ℤ) - (kcount L (prv v) : ℤ))) = 0 := by
      rw [Finset.sum_sub_distrib, ← sum_prv]
      ring
    rw [← h1]
    exact Finset.sum_congr rfl (fun v _ => (balance_law hn hval hend v).symm)
  -- the difference between the move counts and the potential is constant
  have hf : ∀ v, ((kcount L v : ℤ) - pot A B (xcount A L) v)
      = ((kcount L (prv v) : ℤ) - pot A B (xcount A L) (prv v)) := by
    intro v
    have h1 := balance_law hn hval hend v
    have h2 : pot A B (xcount A L) v - pot A B (xcount A L) (prv v)
        = bitZ (A v) - bitZ (B v) - 2 * (xcount A L v : ℤ) := pot_diff hn A B (xcount A L) hcyc v
    linarith
  have hconst : ∀ v, ((kcount L v : ℤ) - pot A B (xcount A L) v)
      = ((kcount L ⟨0, h0⟩ : ℤ) - pot A B (xcount A L) ⟨0, h0⟩) := by
    intro v
    have := eq_const_of_prv_step hn (f := fun w => ((kcount L w : ℤ) - pot A B (xcount A L) w)) hf v.val v.isLt
    simpa using this
  set c : ℤ := ((kcount L ⟨0, h0⟩ : ℤ) - pot A B (xcount A L) ⟨0, h0⟩) with hc
  have hk : ∀ v, (kcount L v : ℤ) = pot A B (xcount A L) v + c := by
    intro v
    have := hconst v
    linarith
  have hcle : ∀ v, -c ≤ pot A B (xcount A L) v := by
    intro v
    have h := hk v
    have hk0 : (0 : ℤ) ≤ (kcount L v : ℤ) := Nat.cast_nonneg _
    linarith
  have hminv : -c ≤ minv h0 (pot A B (xcount A L)) := le_minv h0 _ _ hcle
  have hsum : (∑ v, (kcount L v : ℤ))
      = (∑ v, pot A B (xcount A L) v) + (n : ℤ) * c := by
    rw [Finset.sum_congr rfl (fun v _ => hk v), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_kcount L, hsum]
  nlinarith


/-! ### The cyclic order -/

/-- The site `j` steps clockwise from `s`. -/
def siteOf (s : Fin n) (j : ℕ) : Fin n :=
  ⟨(s.val + j) % n, Nat.mod_lt _ (by have := s.isLt; omega)⟩

/-- The number of clockwise steps from `s` to `u`. -/
def cw (s u : Fin n) : ℕ := (u.val + n - s.val) % n

theorem cw_lt (s u : Fin n) : cw s u < n := Nat.mod_lt _ (by have := s.isLt; omega)

theorem add_mod_mod (a b k : ℕ) : (a + b % k) % k = (a + b) % k := by
  rw [Nat.add_mod a (b % k) k, Nat.add_mod a b k, Nat.mod_mod]

@[simp] theorem siteOf_zero (s : Fin n) : siteOf s 0 = s := by
  refine Fin.ext ?_
  show (s.val + 0) % n = s.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt s.isLt]

theorem nxt_siteOf (hn : 2 ≤ n) (s : Fin n) (j : ℕ) : nxt (siteOf s j) = siteOf s (j + 1) := by
  refine Fin.ext ?_
  show ((s.val + j) % n + 1) % n = (s.val + (j + 1)) % n
  rw [show s.val + (j + 1) = (s.val + j) + 1 from by ring]
  have h1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.add_mod (s.val + j) 1 n, h1]

theorem siteOf_cw (s u : Fin n) : siteOf s (cw s u) = u := by
  refine Fin.ext ?_
  show (s.val + (u.val + n - s.val) % n) % n = u.val
  rw [add_mod_mod, show s.val + (u.val + n - s.val) = u.val + n from by have := s.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]

theorem siteOf_inj {s : Fin n} {j k : ℕ} (hj : j < n) (hk : k < n)
    (h : siteOf s j = siteOf s k) : j = k := by
  have h' : (s.val + j) % n = (s.val + k) % n := congrArg Fin.val h
  have h2 : j ≡ k [MOD n] := Nat.ModEq.add_left_cancel' s.val h'
  exact Nat.ModEq.eq_of_lt_of_lt h2 hj hk

theorem cw_siteOf {s : Fin n} {j : ℕ} (hj : j < n) : cw s (siteOf s j) = j :=
  siteOf_inj (cw_lt s _) hj (siteOf_cw s (siteOf s j))

theorem prv_siteOf (hn : 2 ≤ n) (s : Fin n) {j : ℕ} (hj : 1 ≤ j) :
    prv (siteOf s j) = siteOf s (j - 1) := by
  have h : nxt (siteOf s (j - 1)) = siteOf s j := by
    rw [nxt_siteOf hn, show j - 1 + 1 = j from by omega]
  rw [← h, prv_nxt]


/-! ### The good move: existence -/

/-- The difference equations summed round the cycle vanish. -/
theorem sum_diff_zero {κ : Fin n → ℤ} : (∑ v, (κ v - κ (prv v))) = 0 := by
  rw [Finset.sum_sub_distrib, ← sum_prv]
  ring

/-- If every `κ` is non-negative and one is zero, and the total flow is positive, then there is a
legal move that decreases the flow by one, keeps it non-negative and keeps the minimum at zero.
This is the engine of the upper half of the exact-distance theorem. -/
theorem exists_good_move (hn : 2 ≤ n) {A B : Fin n → Bool} {x : Fin n → ℕ} {κ : Fin n → ℤ}
    (hκ0 : ∀ v, 0 ≤ κ v) (hzero : ∃ v, κ v = 0)
    (hdiff : ∀ v, κ v - κ (prv v) = bitZ (A v) - bitZ (B v) - 2 * (x v : ℤ))
    (hpos : 0 < ∑ v, κ v) :
    ∃ u, A u = true ∧ 1 ≤ κ u ∧ ∃ w, w ≠ u ∧ κ w = 0 ∧
      (A (nxt u) = false ∨ 1 ≤ x (nxt u)) := by
  have h0 : 0 < n := by omega
  -- an argmin of κ
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) κ
    ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hκv₀ : κ v₀ = 0 := by
    obtain ⟨z, hz⟩ := hzero
    have h1 : κ v₀ ≤ 0 := by rw [← hz]; exact hv₀ z (Finset.mem_univ z)
    have h2 := hκ0 v₀
    omega
  -- the sites where κ is at least one
  set T : Finset (Fin n) := Finset.univ.filter (fun u => 1 ≤ κ u) with hT
  have hTne : T.Nonempty := by
    by_contra hempty
    have hzeroT : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hempty
    have hall : ∀ u : Fin n, κ u ≤ 0 := by
      intro u
      by_contra hcon
      have : u ∈ T := by simp [hT]; omega
      rw [hzeroT] at this
      exact absurd this (Finset.notMem_empty u)
    have := Finset.sum_nonpos (s := Finset.univ) (f := κ) (fun u _ => hall u)
    linarith
  -- the site of T that is closest to the minimum, clockwise
  obtain ⟨w, hwT, hwmin⟩ := Finset.exists_min_image T (cw v₀) hTne
  have hκw : 1 ≤ κ w := by rw [hT] at hwT; simpa using hwT
  have hwne : w ≠ v₀ := by
    intro hw; rw [hw, hκv₀] at hκw; omega
  set d : ℕ := cw v₀ w with hd
  have hsite_w : siteOf v₀ d = w := by rw [hd]; exact siteOf_cw v₀ w
  have hdpos : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      rw [h] at hsite_w
      simp only [siteOf_zero] at hsite_w
      exact hwne hsite_w.symm
    · exact h
  have hsite_prev : siteOf v₀ (d - 1) = prv w := by
    rw [← prv_siteOf hn v₀ hdpos, hsite_w]
  have hprv_zero : κ (prv w) = 0 := by
    by_contra hcon
    have hge : 1 ≤ κ (prv w) := by have := hκ0 (prv w); omega
    have hmem : prv w ∈ T := by simp [hT, hge]
    have hle := hwmin (prv w) hmem
    have hdle : d ≤ n := by rw [hd]; exact le_of_lt (cw_lt v₀ w)
    rw [← hsite_prev, cw_siteOf (s := v₀) (j := d - 1) (by omega)] at hle
    omega
  -- the difference equation at w pins down A, B and x there
  have hdw := hdiff w
  rw [hprv_zero] at hdw
  have hAw : A w = true := by
    have h1 : bitZ (B w) ≥ 0 := bitZ_nonneg (B w)
    have h2 : (0 : ℤ) ≤ (x w : ℤ) := Nat.cast_nonneg _
    have h3 : bitZ (A w) ≤ 1 := bitZ_le_one (A w)
    by_contra hcon
    have hAf : A w = false := by simpa using hcon
    rw [hAf] at hdw
    simp at hdw
    linarith
  have hxw : x w = 0 := by
    have h1 : bitZ (B w) ≥ 0 := bitZ_nonneg (B w)
    have h2 : bitZ (A w) ≤ 1 := bitZ_le_one (A w)
    have h3 : (0 : ℤ) ≤ (x w : ℤ) := Nat.cast_nonneg _
    have h4 : ((x w : ℤ)) = 0 := by linarith
    omega
  have hκw1 : κ w = 1 := by
    have h1 : bitZ (B w) ≥ 0 := bitZ_nonneg (B w)
    have h2 : bitZ (A w) ≤ 1 := bitZ_le_one (A w)
    linarith
  -- the maximal run of `A = true, x = 0` sites from `w` clockwise
  set P : ℕ → Prop := fun j => (A (siteOf w j) = true ∧ x (siteOf w j) = 0) with hP
  set Q : ℕ → Prop := fun k => ∀ j < k, P j with hQ
  have hQ0 : Q 0 := by intro j hj; omega
  have hQ1 : Q 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    show A (siteOf w 0) = true ∧ x (siteOf w 0) = 0
    rw [siteOf_zero]
    exact ⟨hAw, hxw⟩
  set K : ℕ := Nat.findGreatest Q n with hK
  have hQK : Q K := Nat.findGreatest_spec (P := Q) (m := 0) (by omega) hQ0
  have hKle : K ≤ n := Nat.findGreatest_le n
  have hKge : 1 ≤ K := by
    have := Nat.findGreatest_is_greatest (P := Q) (n := n) (k := 1)
    by_contra hcon
    have h1 : Nat.findGreatest Q n < 1 := by omega
    exact this h1 (by omega) hQ1
  have hKlt : K < n := by
    by_contra hcon
    have hKn : K = n := by omega
    have hQn : Q n := by rw [← hKn]; exact hQK
    have hAall : ∀ v, A v = true := by
      intro v
      have := (hQn (cw w v) (cw_lt w v)).1
      rwa [siteOf_cw] at this
    have hxall : ∀ v, x v = 0 := by
      intro v
      have := (hQn (cw w v) (cw_lt w v)).2
      rwa [siteOf_cw] at this
    have hsum0 : (∑ v, (κ v - κ (prv v))) = 0 := sum_diff_zero
    have hdif : ∀ v, κ v - κ (prv v) = 1 - bitZ (B v) := by
      intro v
      have h := hdiff v
      rw [hAall v, hxall v] at h
      simpa using h
    have hsum1 : (∑ v, (1 - bitZ (B v) : ℤ)) = 0 := by
      rw [← hsum0]
      exact Finset.sum_congr rfl (fun v _ => (hdif v).symm)
    have hBeq : ∀ v, bitZ (B v) = 1 := by
      have hnn : ∀ v ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ 1 - bitZ (B v) := by
        intro v _
        have := bitZ_le_one (B v)
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum1
      intro v
      have := hall v (Finset.mem_univ v)
      linarith
    have hz : ∀ v, κ v - κ (prv v) = 0 := by
      intro v
      have h := hdiff v
      rw [hAall v, hxall v, hBeq v] at h
      simpa using h
    have hconst : ∀ v, κ v = κ ⟨0, h0⟩ := by
      intro v
      have hf : ∀ u, (fun y => κ y) u = (fun y => κ y) (prv u) := by
        intro u; have := hz u; linarith
      exact eq_const_of_prv_step hn hf v.val v.isLt
    have hzero0 : κ ⟨0, h0⟩ = 0 := by
      have h := hconst v₀
      rw [hκv₀] at h
      exact h.symm
    have hsumκ : (∑ v, κ v) = 0 := by
      rw [Finset.sum_congr rfl (fun v _ => hconst v), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hzero0]
      ring
    linarith
  have hnotQ : ¬ Q (K + 1) :=
    Nat.findGreatest_is_greatest (P := Q) (n := n) (k := K + 1) (by omega) (by omega)
  have hPK : ¬ P K := by
    intro hPK'
    apply hnotQ
    intro j hj
    rcases Nat.lt_or_ge j K with h | h
    · exact hQK j h
    · have hje : j = K := by omega
      rw [hje]; exact hPK'
  have hprev : K - 1 < K := by omega
  have hAu : A (siteOf w (K - 1)) = true := (hQK (K - 1) hprev).1
  have hxn : nxt (siteOf w (K - 1)) = siteOf w K := by
    rw [nxt_siteOf hn, show K - 1 + 1 = K from by omega]
  have hz : A (siteOf w K) = false ∨ 1 ≤ x (siteOf w K) := by
    rcases Nat.eq_zero_or_pos (x (siteOf w K)) with hxz | hxz
    · by_cases hAz : A (siteOf w K) = true
      · exact absurd ⟨hAz, hxz⟩ hPK
      · left; simpa using hAz
    · exact Or.inr hxz
  have hgrowth : ∀ j, j < K → 1 ≤ κ (siteOf w j) := by
    intro j
    induction j with
    | zero => intro _; simp only [siteOf_zero]; omega
    | succ j ih =>
      intro hj
      have hprv : prv (siteOf w (j + 1)) = siteOf w j := prv_siteOf hn w (by omega)
      have hd := hdiff (siteOf w (j + 1))
      rw [hprv] at hd
      have hAa : A (siteOf w (j + 1)) = true := (hQK (j + 1) hj).1
      have hxx : x (siteOf w (j + 1)) = 0 := (hQK (j + 1) hj).2
      rw [hAa, hxx] at hd
      simp only [bitZ_true, Nat.cast_zero, mul_zero, sub_zero] at hd
      have hB0 : 0 ≤ bitZ (B (siteOf w (j + 1))) := bitZ_nonneg _
      have hB1 : bitZ (B (siteOf w (j + 1))) ≤ 1 := bitZ_le_one _
      have := ih (by omega)
      linarith
  refine ⟨siteOf w (K - 1), hAu, ?_, prv w, ?_, hprv_zero, ?_⟩
  · have := hgrowth (K - 1) hprev; omega
  · intro hEq
    have h1 := hgrowth (K - 1) hprev
    rw [← hEq] at h1
    omega
  · rw [hxn]; exact hz


/-- The annihilation indicator of a move, as a natural number. -/
def annN (c : Fin n → Bool) (u v : Fin n) : ℕ := if c (nxt u) = true ∧ nxt u = v then 1 else 0

theorem annN_zero (c : Fin n → Bool) (u v : Fin n)
    (h : ¬ (c (nxt u) = true ∧ nxt u = v)) : annN c u v = 0 := by
  unfold annN; rw [if_neg h]

theorem xcount_cons_N (c : Fin n → Bool) (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    xcount c (u :: t) v = annN c u v + xcount (chipStep c u) t v := rfl

theorem xcount_cons_cast (c : Fin n → Bool) (u : Fin n) (t : List (Fin n)) (v : Fin n) :
    ((xcount c (u :: t) v : ℕ) : ℤ) = (annN c u v : ℤ) + ((xcount (chipStep c u) t v : ℕ) : ℤ) := by
  rw [xcount_cons_N]; push_cast; ring

theorem annN_casts_annZ (c : Fin n → Bool) (u v : Fin n) :
    (annN c u v : ℤ) = annZ c u v := by
  unfold annN annZ
  by_cases h : c (nxt u) = true ∧ nxt u = v <;> simp [h]

/-- **Realisation of a non-negative flow.**  Any non-negative integer flow `κ` with a zero, whose
backward differences are `1_A - 1_B - 2x`, is realised by a chip play from `A` to `B` with exactly
`κ` moves out of each site and exactly `x` annihilations at each site. -/
theorem flow_realisable (hn : 2 ≤ n) (B : Fin n → Bool) :
    ∀ (N : ℕ) (A : Fin n → Bool) (x : Fin n → ℕ) (κ : Fin n → ℤ),
      (∀ v, 0 ≤ κ v) → (∃ v, κ v = 0) →
      (∀ v, κ v - κ (prv v) = bitZ (A v) - bitZ (B v) - 2 * (x v : ℤ)) →
      (∑ v, κ v) = (N : ℤ) →
      ∃ L, ChipValid A L ∧ chipRun A L = B ∧ (∀ v, (kcount L v : ℤ) = κ v)
        ∧ (∀ v, xcount A L v = x v) := by
  intro N
  induction N with
  | zero =>
    intro A x κ hκ0 hzero hdiff hsum
    have hκzero : ∀ v, κ v = 0 := by
      have hnn : ∀ v ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ κ v := fun v _ => hκ0 v
      intro v
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum v (Finset.mem_univ v)
    have hpoint : ∀ v, A v = B v ∧ x v = 0 := by
      intro v
      have h := hdiff v
      rw [hκzero v, hκzero (prv v)] at h
      have hx2 : (0 : ℤ) ≤ (x v : ℤ) := Nat.cast_nonneg _
      have hA0 : 0 ≤ bitZ (A v) := bitZ_nonneg _
      have hA1 : bitZ (A v) ≤ 1 := bitZ_le_one _
      have hB0 : 0 ≤ bitZ (B v) := bitZ_nonneg _
      have hB1 : bitZ (B v) ≤ 1 := bitZ_le_one _
      have hxe : (x v : ℤ) = 0 := by omega
      have hbe : bitZ (A v) = bitZ (B v) := by omega
      constructor
      · rcases hAb : A v with _ | _ <;> rcases hBb : B v with _ | _ <;> simp_all [bitZ]
      · omega
    have hAB : A = B := funext (fun v => (hpoint v).1)
    have hxall : ∀ v, x v = 0 := fun v => (hpoint v).2
    exact ⟨[], trivial, hAB, by intro v; simp [hκzero v], by intro v; simp [hxall v]⟩
  | succ N ih =>
    intro A x κ hκ0 hzero hdiff hsum
    have hpos : 0 < ∑ v, κ v := by rw [hsum]; push_cast; linarith
    obtain ⟨u, hAu, hκu, w, hwu, hκw0, hmove⟩ := exists_good_move hn hκ0 hzero hdiff hpos
    -- the successor data
    set κ' : Fin n → ℤ := fun v => κ v - singZ u v with hκ'def
    set x' : Fin n → ℕ := fun v => x v - annN A u v with hx'def
    have hsingZ_prv : ∀ v : Fin n, singZ u (prv v) = singZ (nxt u) v := by
      intro v
      unfold singZ
      by_cases h : v = nxt u
      · rw [if_pos (show prv v = u by rw [h, prv_nxt]), if_pos h]
      · rw [if_neg h,
          if_neg (show ¬ (prv v = u) from fun hh => h (by rw [← hh, nxt_prv]))]
    have hκ'0 : ∀ v, 0 ≤ κ' v := by
      intro v
      have h1 : singZ u v = if v = u then (1 : ℤ) else 0 := rfl
      rw [hκ'def]
      simp only [h1]
      by_cases hv : v = u
      · rw [if_pos hv, hv]; linarith
      · rw [if_neg hv]; linarith [hκ0 v]
    have hκ'zero : ∃ v, κ' v = 0 := by
      refine ⟨w, ?_⟩
      show κ w - singZ u w = 0
      have hs : singZ u w = 0 := by
        unfold singZ
        rw [if_neg]; omega
      rw [hs, hκw0]; ring
    have hsum' : (∑ v, κ' v) = (N : ℤ) := by
      have h1 : (∑ v, singZ u v) = 1 := sum_singZ u
      have h2 : (∑ v, κ' v) = (∑ v, κ v) - (∑ v, singZ u v) := by
        rw [hκ'def, Finset.sum_sub_distrib]
      rw [h2, h1, hsum]
      push_cast
      ring
    have hx'le : ∀ v, (x' v : ℤ) = (x v : ℤ) - annZ A u v := by
      intro v
      have hle : annN A u v ≤ x v := by
        unfold annN
        by_cases hc : A (nxt u) = true ∧ nxt u = v
        · rw [if_pos hc]
          obtain ⟨hAa, hv⟩ := hc
          rcases hmove with hf | hx
          · rw [hf] at hAa; exact absurd hAa (by simp)
          · rw [← hv]; exact hx
        · rw [if_neg hc]; omega
      show ((x v - annN A u v : ℕ) : ℤ) = (x v : ℤ) - annZ A u v
      push_cast [hle]
      rw [annN_casts_annZ]
    have hdiff' : ∀ v, κ' v - κ' (prv v) = bitZ (chipStep A u v) - bitZ (B v) - 2 * (x' v : ℤ) := by
      intro v
      have h1 : κ' v - κ' (prv v) = (κ v - κ (prv v)) - singZ u v + singZ (nxt u) v := by
        show (κ v - singZ u v) - (κ (prv v) - singZ u (prv v)) = _
        rw [hsingZ_prv v]
        ring
      have h2 := balance_step hn A u hAu v
      have h3 : annZ A u v = annN A u v := (annN_casts_annZ A u v).symm
      have h4 := hdiff v
      rw [h1, h2, hx'le v, h3]
      linarith
    obtain ⟨L', hval', hrun', hk', hxres⟩ := ih (chipStep A u) x' κ' hκ'0 hκ'zero hdiff' hsum'
    refine ⟨u :: L', ⟨hAu, hval'⟩, hrun', ?_, ?_⟩
    · intro v
      rw [kcount_cons]
      push_cast
      rw [kcount_single_Z]
      have hk2 := hk' v
      show singZ u v + (kcount L' v : ℤ) = κ v
      rw [hk2]
      show singZ u v + (κ v - singZ u v) = κ v
      ring
    · intro v
      rw [xcount_cons_N, hxres v]
      show annN A u v + (x v - annN A u v) = x v
      unfold annN
      by_cases hc : A (nxt u) = true ∧ nxt u = v
      · rw [if_pos hc]
        have hx1 : 1 ≤ x v := by
          obtain ⟨hAa, hv⟩ := hc
          rcases hmove with hf | hx
          · rw [hf] at hAa; exact absurd hAa (by simp)
          · rw [← hv]; exact hx
        omega
      · rw [if_neg hc]
        omega


/-! ### The exact distance: Theorem A -/

/-- **The upper half.**  Every admissible profile `x` is realised: there is a chip play from `A` to
`B` of length exactly `Σ_v pot v - n · min_v pot`, whose profile is `x`. -/
theorem exists_play_of_profile (hn : 2 ≤ n) (A B : Fin n → Bool) (x : Fin n → ℕ)
    (hadm : (∑ v, dx A B x v) = 0) :
    ∃ L, ChipValid A L ∧ chipRun A L = B ∧ (∀ v, xcount A L v = x v) ∧
      (L.length : ℤ) = (∑ v, pot A B x v) - (n : ℤ) * minv (by omega) (pot A B x) := by
  have h0 : 0 < n := by omega
  set φ : Fin n → ℤ := pot A B x with hφ
  set κ : Fin n → ℤ := fun v => φ v - minv h0 φ with hκ
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) φ
    ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hφmin : φ v₀ = minv h0 φ := by
    refine le_antisymm ?_ (minv_le h0 φ v₀)
    exact le_minv h0 φ _ (fun v => hv₀ v (Finset.mem_univ v))
  have hκ0 : ∀ v, 0 ≤ κ v := by
    intro v
    show 0 ≤ φ v - minv h0 φ
    linarith [minv_le h0 φ v]
  have hκzero : ∃ v, κ v = 0 := by
    refine ⟨v₀, ?_⟩
    show φ v₀ - minv h0 φ = 0
    linarith
  have hdiff : ∀ v, κ v - κ (prv v) = bitZ (A v) - bitZ (B v) - 2 * (x v : ℤ) := by
    intro v
    have h1 : pot A B x v - pot A B x (prv v) = bitZ (A v) - bitZ (B v) - 2 * (x v : ℤ) :=
      pot_diff hn A B x hadm v
    show (φ v - minv h0 φ) - (φ (prv v) - minv h0 φ)
      = bitZ (A v) - bitZ (B v) - 2 * (x v : ℤ)
    rw [hφ]
    linarith
  have hsum : (∑ v, κ v) = ((∑ v, φ v) - (n : ℤ) * minv h0 φ) := by
    show (∑ v, (φ v - minv h0 φ)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hnn : 0 ≤ ∑ v, κ v := Finset.sum_nonneg (fun v _ => hκ0 v)
  have hN : ((∑ v, κ v).toNat : ℤ) = ∑ v, κ v := Int.toNat_of_nonneg hnn
  obtain ⟨L, hval, hrun, hk, hxr⟩ :=
    flow_realisable hn B (∑ v, κ v).toNat A x κ hκ0 hκzero hdiff hN.symm
  refine ⟨L, hval, hrun, hxr, ?_⟩
  rw [← sum_kcount L]
  have hL : (∑ v, (kcount L v : ℤ)) = ∑ v, κ v := Finset.sum_congr rfl (fun v _ => hk v)
  rw [hL]
  exact hsum

/-- **Theorem A: the exact minimum length of the chip game.**  For all configurations `A`, `B` and
all `n ≥ 2`, the minimum length of a chip play from `A` to `B` is

    min over admissible profiles x of  ( Σ_v Φ_x(v) - n · min_v Φ_x(v) ),

where `Φ_x` is the potential with `Φ_x(v) - Φ_x(v-1) = 1_A(v) - 1_B(v) - 2 x_v`.  The two
components are: every play is at least the value of its own profile (lower half, `length_ge_pot`),
and every admissible profile is the profile of a play of exactly its value (`exists_play_of_profile`). -/
theorem chip_exact_distance (hn : 2 ≤ n) (A B : Fin n → Bool) :
    (∀ L, ChipValid A L → chipRun A L = B →
        (∑ v, pot A B (xcount A L) v) - (n : ℤ) * minv (by omega) (pot A B (xcount A L))
          ≤ (L.length : ℤ)) ∧
      (∀ x : Fin n → ℕ, (∑ v, dx A B x v) = 0 →
        ∃ L, ChipValid A L ∧ chipRun A L = B ∧ (∀ v, xcount A L v = x v) ∧
          (L.length : ℤ) = (∑ v, pot A B x v) - (n : ℤ) * minv (by omega) (pot A B x)) :=
  ⟨fun L hval hend => length_ge_pot hn hval hend,
    fun x hadm => exists_play_of_profile hn A B x hadm⟩

/-- The profile of a play is admissible: its differences sum to zero round the cycle. -/
theorem xcount_admissible (hn : 2 ≤ n) {A B : Fin n → Bool} {L : List (Fin n)}
    (hval : ChipValid A L) (hend : chipRun A L = B) :
    (∑ v, dx A B (xcount A L) v) = 0 := by
  have h1 : (∑ v, ((kcount L v : ℤ) - (kcount L (prv v) : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← sum_prv]
    ring
  rw [← h1]
  exact Finset.sum_congr rfl (fun v _ => (balance_law hn hval hend v).symm)

/-- **Corollary: the minimum of the profile values IS the minimum length.**  For a shortest play
`L` every admissible profile has value at least `L.length`, and the play's own profile has value
exactly `L.length`. -/
theorem chip_minLen_eq (hn : 2 ≤ n) (A B : Fin n → Bool) {L : List (Fin n)}
    (hval : ChipValid A L) (hend : chipRun A L = B)
    (hmin : ∀ (L' : List (Fin n)), ChipValid A L' → chipRun A L' = B → L'.length ≥ L.length) :
    (∀ x : Fin n → ℕ, (∑ v, dx A B x v) = 0 →
        (L.length : ℤ) ≤ (∑ v, pot A B x v) - (n : ℤ) * minv (by omega) (pot A B x)) ∧
      ((∑ v, pot A B (xcount A L) v) - (n : ℤ) * minv (by omega) (pot A B (xcount A L))
        = (L.length : ℤ)) := by
  have hlower : ∀ x : Fin n → ℕ, (∑ v, dx A B x v) = 0 →
      (L.length : ℤ) ≤ (∑ v, pot A B x v) - (n : ℤ) * minv (by omega) (pot A B x) := by
    intro x hadm
    obtain ⟨L', hval', hrun', -, hlen'⟩ := exists_play_of_profile hn A B x hadm
    have h1 : L'.length ≥ L.length := hmin L' hval' hrun'
    have h2 : (L.length : ℤ) ≤ (L'.length : ℤ) := by exact_mod_cast h1
    exact h2.trans_eq hlen'
  refine ⟨hlower, ?_⟩
  have hle := length_ge_pot hn hval hend
  have hge := hlower (xcount A L) (xcount_admissible hn hval hend)
  linarith

end M6Exact
end Strips11
