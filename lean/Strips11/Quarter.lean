import Strips11.M5Exact

set_option maxHeartbeats 2000000

/-!
# The chip diameter is at most `⌊n²/4⌋`

`M5Exact.chipLen_eq_min_pval` says the chip distance is the minimum of `pval` over admissible
profiles; this file exhibits an explicit profile whose `pval` is at most `n*n/4` for **every**
reachable pair, which gives `chipLen A B h ≤ n*n/4`.

The explicit profile: if `wt A - wt B = 2q`, flip (i.e. put `x v = 1` on) any `q` sites that
carry a chip of `A` and none of `B`.  Then `dx v = A v - B v - 2 x v ∈ {-1,0,1}`, so the
potential `pot` is a cyclic walk with unit steps, and the area of a cyclic unit-step walk above
its minimum is at most `⌊n²/4⌋` (a quarter square), because every vertex at cyclic distance `k`
from a minimum has height at most `k`.

This is a `ClosedTrack`/chip-game law, not a `PolyPlans` bound.
-/

namespace Strips11

open M4Chip M6Exact M5Exact
open Classical

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### 1. The quarter-square sum -/

theorem sum_min_two_mul (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), min i (2 * k - i)) = k * k := by
  have hsplit : 2 * k = k + k := by ring
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range k, min i (k + k - i) = i := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact min_eq_left (by omega)
  have h2 : ∀ j ∈ Finset.range k, min (k + j) (k + k - (k + j)) = k - j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : k + k - (k + j) = k - j := by omega
    rw [e]
    exact min_eq_right (by omega)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hB : (∑ j ∈ Finset.range k, (k - j)) = (∑ j ∈ Finset.range k, j) + k := by
    have hr := Finset.sum_range_reflect (fun j => j) k
    calc (∑ j ∈ Finset.range k, (k - j))
        = ∑ j ∈ Finset.range k, ((k - 1 - j) + 1) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Finset.mem_range] at hj
          omega
      _ = (∑ j ∈ Finset.range k, (k - 1 - j)) + ∑ j ∈ Finset.range k, (1 : ℕ) :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range k, j) + k := by
          rw [hr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hB]
  have hA : (∑ i ∈ Finset.range k, i) * 2 = k * (k - 1) := Finset.sum_range_id_mul_two k
  rcases k with _ | m
  · simp
  · have hsub : (m + 1) * (m + 1 - 1) = (m + 1) * m := by rw [Nat.add_sub_cancel]
    rw [hsub] at hA
    nlinarith

theorem sum_min_two_mul_add_one (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 1), min i (2 * k + 1 - i)) = k * k + k := by
  have hsplit : 2 * k + 1 = (k + 1) + k := by ring
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range (k + 1), min i ((k + 1) + k - i) = i := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact min_eq_left (by omega)
  have h2 : ∀ j ∈ Finset.range k, min ((k + 1) + j) ((k + 1) + k - ((k + 1) + j)) = k - j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : (k + 1) + k - ((k + 1) + j) = k - j := by omega
    rw [e]
    exact min_eq_right (by omega)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hB : (∑ j ∈ Finset.range k, (k - j)) = (∑ j ∈ Finset.range k, j) + k := by
    have hr := Finset.sum_range_reflect (fun j => j) k
    calc (∑ j ∈ Finset.range k, (k - j))
        = ∑ j ∈ Finset.range k, ((k - 1 - j) + 1) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Finset.mem_range] at hj
          omega
      _ = (∑ j ∈ Finset.range k, (k - 1 - j)) + ∑ j ∈ Finset.range k, (1 : ℕ) :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range k, j) + k := by
          rw [hr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hB]
  rw [Finset.sum_range_succ]
  have hA : (∑ i ∈ Finset.range k, i) * 2 = k * (k - 1) := Finset.sum_range_id_mul_two k
  rcases k with _ | m
  · simp
  · have hsub : (m + 1) * (m + 1 - 1) = (m + 1) * m := by rw [Nat.add_sub_cancel]
    rw [hsub] at hA
    nlinarith

theorem sum_range_min_le (N : ℕ) :
    (∑ i ∈ Finset.range N, min i (N - i)) ≤ N * N / 4 := by
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hN : N = 2 * k := by omega
    rw [hN, sum_min_two_mul, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    nlinarith
  · have hN : N = 2 * k + 1 := by omega
    rw [hN, sum_min_two_mul_add_one, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    nlinarith

/-! ### 2. Iterating the successor -/

theorem mod_succ_mod_nat (a n : ℕ) : (a % n + 1) % n = (a + 1) % n := by
  conv_rhs => rw [← Nat.div_add_mod a n]
  rw [show n * (a / n) + a % n + 1 = a % n + 1 + n * (a / n) by omega]
  rw [Nat.add_mul_mod_self_left]

theorem succ_iter_val (v : Fin n) (d : ℕ) :
    ((nxt^[d]) v).val = (v.val + d) % n := by
  induction d with
  | zero => simpa using (Nat.mod_eq_of_lt v.isLt).symm
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have h : (nxt (nxt^[d] v)).val = ((nxt^[d] v).val + 1) % n := rfl
    rw [h, ih, mod_succ_mod_nat]
    congr 1

theorem le_add_of_iter {f : Fin n → ℤ} (hf : ∀ v, f (nxt v) ≤ f v + 1) :
    ∀ (d : ℕ) (v : Fin n), f ((nxt^[d]) v) ≤ f v + d := by
  intro d
  induction d with
  | zero => intro v; simpa using le_refl (f v)
  | succ d ih =>
    intro v
    rw [Function.iterate_succ_apply']
    have h1 := hf ((nxt^[d]) v)
    have h2 := ih v
    push_cast
    linarith

/-! ### 3. The cyclic distance from a minimum -/

theorem nxt_iter_n (v : Fin n) : nxt^[n] v = v := by
  apply Fin.ext
  rw [succ_iter_val]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

theorem le_add_of_prv_iter {f : Fin n → ℤ} (hf : ∀ v, f (prv v) ≤ f v + 1) :
    ∀ (d : ℕ) (v : Fin n), f ((prv^[d]) v) ≤ f v + d := by
  intro d
  induction d with
  | zero => intro v; simpa using le_refl (f v)
  | succ d ih =>
    intro v
    rw [Function.iterate_succ_apply']
    have h1 := hf ((prv^[d]) v)
    have h2 := ih v
    push_cast
    linarith

theorem nxt_iter_prv_iter (a : Fin n) : ∀ k, nxt^[k] (prv^[k] a) = a := by
  intro k
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', nxt_prv, ih]

theorem prv_iter_eq_of_nxt_iter {a v : Fin n} {s : ℕ} (h : nxt^[s] v = a) :
    prv^[s] a = v := by
  induction s generalizing v with
  | zero => simpa using h.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    rw [Function.iterate_succ_apply']
    rw [ih (v := nxt v) h, prv_nxt]

/-- The forward distance from `a` to `v`, a natural number in `[0,n)`. -/
def cdist (a v : Fin n) : ℕ := (v.val + n - a.val) % n

theorem cdist_lt (hn : 0 < n) (a v : Fin n) : cdist a v < n := Nat.mod_lt _ hn

theorem add_mod_mod_right (a c n : ℕ) : (a + c % n) % n = (a + c) % n := by
  rw [Nat.add_mod a (c % n) n, Nat.add_mod a c n, Nat.mod_mod]

theorem nxt_cdist (hn : 0 < n) (a v : Fin n) : nxt^[cdist a v] a = v := by
  apply Fin.ext
  rw [succ_iter_val]
  show (a.val + cdist a v) % n = v.val
  unfold cdist
  rw [add_mod_mod_right]
  have e : a.val + (v.val + n - a.val) = v.val + n := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

theorem prv_cdist (hn : 0 < n) (a v : Fin n) : prv^[n - cdist a v] a = v := by
  refine prv_iter_eq_of_nxt_iter (v := v) (a := a) ?_
  have h1 : nxt^[n - cdist a v] (nxt^[cdist a v] a) = a := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt (cdist_lt hn a v)),
      nxt_iter_n]
  rwa [nxt_cdist hn a v] at h1

theorem le_add_cdist (hn : 0 < n) {f : Fin n → ℤ}
    (hf : ∀ v, f (nxt v) ≤ f v + 1) (hfb : ∀ v, f (prv v) ≤ f v + 1) (a v : Fin n) :
    f v ≤ f a + (min (cdist a v) (n - cdist a v) : ℕ) := by
  have h1 : f v ≤ f a + (cdist a v : ℕ) := by
    have h := le_add_of_iter hf (cdist a v) a
    rwa [nxt_cdist hn a v] at h
  have h2 : f v ≤ f a + ((n - cdist a v : ℕ) : ℕ) := by
    have h := le_add_of_prv_iter hfb (n - cdist a v) a
    rwa [prv_cdist hn a v] at h
  rcases le_total (cdist a v) (n - cdist a v) with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

/-! ### 4. Reindexing the cyclic distance -/

theorem mod_add_cancel {n : ℕ} {u v c : ℕ} (hu : u < n) (hv : v < n)
    (h : (u + c) % n = (v + c) % n) : u = v := by
  have h' : u + c ≡ v + c [MOD n] := h
  have h'' : u ≡ v [MOD n] := Nat.ModEq.add_right_cancel' c h'
  exact Nat.ModEq.eq_of_lt_of_lt h'' hu hv

theorem mod_add_inv {n : ℕ} {b a : ℕ} (hb : b < n) (ha : a < n) :
    ((b + a) % n + n - a) % n = b := by
  have hM : ((b + a) % n + n - a) + a ≡ b + a [MOD n] := by
    rw [show ((b + a) % n + n - a) + a = (b + a) % n + n from by
      have := Nat.mod_lt (b + a) (by omega : 0 < n)
      omega]
    rw [Nat.ModEq]
    rw [Nat.add_mod_right, Nat.mod_mod]
  have hM2 : ((b + a) % n + n - a) ≡ b [MOD n] := Nat.ModEq.add_right_cancel' a hM
  rw [Nat.ModEq] at hM2
  rw [hM2, Nat.mod_eq_of_lt hb]

theorem sum_cdist_eq (hn : 0 < n) (a : Fin n) :
    (∑ v : Fin n, min (cdist a v) (n - cdist a v))
      = ∑ i ∈ Finset.range n, min i (n - i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => min i (n - i)) n]
  refine Finset.sum_bij (fun v (_ : v ∈ Finset.univ) => (⟨cdist a v, cdist_lt hn a v⟩ : Fin n))
    (fun v _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro v1 _ v2 _ h
    have h' : (v1.val + (n - a.val)) % n = (v2.val + (n - a.val)) % n := by
      have h2 := congrArg Fin.val h
      simp only [cdist] at h2
      convert h2 using 2 <;> omega
    apply Fin.ext
    exact mod_add_cancel v1.isLt v2.isLt h'
  · intro b _
    refine ⟨⟨(b.val + a.val) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    show ((((b.val + a.val) % n) + n - a.val) % n) = b.val
    exact mod_add_inv b.isLt a.isLt
  · intro v _
    rfl

theorem sum_cdist_le (hn : 0 < n) (a : Fin n) :
    (∑ v : Fin n, min (cdist a v) (n - cdist a v)) ≤ n * n / 4 := by
  rw [sum_cdist_eq hn a]
  exact sum_range_min_le n

/-! ### 5. The area of a cyclic unit-step walk -/

theorem area_le (hn : 2 ≤ n) (f : Fin n → ℤ)
    (hf : ∀ v, f (nxt v) ≤ f v + 1) (hfb : ∀ v, f (prv v) ≤ f v + 1) :
    (∑ v, f v) - (n : ℤ) * minv (by omega : 0 < n) f ≤ (n * n / 4 : ℤ) := by
  have h0 : 0 < n := by omega
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) f
    ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hmin : minv h0 f = f a := by
    refine le_antisymm (minv_le h0 f a) ?_
    exact le_minv h0 f (f a) (fun v => ha v (Finset.mem_univ v))
  have hpoint : ∀ v : Fin n, f v - f a ≤ ((min (cdist a v) (n - cdist a v) : ℕ) : ℤ) := by
    intro v
    have h1 := le_add_cdist h0 hf hfb a v
    linarith
  calc (∑ v, f v) - (n : ℤ) * minv h0 f
      = ∑ v, (f v - f a) := by
        rw [hmin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
        simp
    _ ≤ ∑ v, ((min (cdist a v) (n - cdist a v) : ℕ) : ℤ) :=
        Finset.sum_le_sum (fun v _ => hpoint v)
    _ = ((∑ v : Fin n, min (cdist a v) (n - cdist a v) : ℕ) : ℤ) := by push_cast; rfl
    _ ≤ ((n * n / 4 : ℕ) : ℤ) := by exact_mod_cast sum_cdist_le h0 a

/-! ### 6. The explicit profile -/

theorem wt_eq_card (A : Fin n → Bool) :
    wt A = ((Finset.univ.filter (fun v => A v = true)).card : ℤ) := by
  have h : ∀ v : Fin n, bitZ (A v) = (if A v = true then (1 : ℤ) else 0) := by
    intro v; by_cases hv : A v <;> simp [bitZ, hv]
  unfold wt
  rw [Finset.sum_congr rfl (fun v _ => h v)]
  simpa using Finset.sum_boole (R := ℤ) (p := fun v : Fin n => A v = true) (s := Finset.univ)

theorem sdiff_filter (A B : Fin n → Bool) :
    (Finset.univ.filter (fun v => A v = true) \ Finset.univ.filter (fun v => B v = true))
      = Finset.univ.filter (fun v => A v = true ∧ B v = false) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    by_contra h
    exact hB (by simpa using h)
  · rintro ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    rw [hB]
    simp

theorem card_le_of_wt (hn : 2 ≤ n) (A B : Fin n → Bool) (q : ℕ)
    (hq : wt A - wt B = 2 * (q : ℤ)) :
    q ≤ (Finset.univ.filter (fun v => A v = true ∧ B v = false)).card := by
  set P : Finset (Fin n) := Finset.univ.filter (fun v => A v = true) with hP
  set Q : Finset (Fin n) := Finset.univ.filter (fun v => B v = true) with hQ
  set S : Finset (Fin n) := Finset.univ.filter (fun v => A v = true ∧ B v = false) with hS
  have hPQz : (P.card : ℤ) - (Q.card : ℤ) = 2 * (q : ℤ) := by
    rw [hP, hQ, ← wt_eq_card A, ← wt_eq_card B]
    exact hq
  have hQleP : Q.card ≤ P.card := by
    have : (Q.card : ℤ) ≤ (P.card : ℤ) := by linarith
    exact_mod_cast this
  have hPQn : P.card - Q.card = 2 * q := by
    have hcast : ((P.card - Q.card : ℕ) : ℤ) = 2 * (q : ℤ) := by
      rw [Nat.cast_sub hQleP]
      exact hPQz
    exact_mod_cast hcast
  have hSD : P \ Q = S := by
    rw [hP, hQ, hS]
    exact sdiff_filter A B
  have h1 : P.card - Q.card ≤ (P \ Q).card := Finset.le_card_sdiff Q P
  rw [hSD] at h1
  omega

theorem exists_profile_le (hn : 2 ≤ n) (A B : Fin n → Bool) (q : ℕ)
    (hq : wt A - wt B = 2 * (q : ℤ)) :
    ∃ x : Fin n → ℕ, (∑ v, dx A B x v) = 0 ∧
      (∑ v, pot A B x v) - (n : ℤ) * minv (by omega : 0 < n) (pot A B x) ≤ (n * n / 4 : ℤ) := by
  have h0 : 0 < n := by omega
  obtain ⟨S', hS'sub, hS'card⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.filter (fun v => A v = true ∧ B v = false))
      (n := q) (card_le_of_wt hn A B q hq)
  set x : Fin n → ℕ := fun v => if v ∈ S' then 1 else 0 with hxdef
  have hxsum : (∑ v : Fin n, (x v : ℤ)) = (q : ℤ) := by
    have h1 : (∑ v : Fin n, (if v ∈ S' then (1 : ℤ) else 0)) = (S'.card : ℤ) := by
      simpa using Finset.sum_boole (R := ℤ) (p := fun v : Fin n => v ∈ S') (s := Finset.univ)
    have h2 : (∑ v : Fin n, (x v : ℤ))
        = (∑ v : Fin n, (if v ∈ S' then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [hxdef]
    rw [h2, h1, hS'card]
  have hdx : (∑ v, dx A B x v) = 0 := by
    rw [sum_dx, hxsum]
    linarith
  have hstep : ∀ v, dx A B x v = -1 ∨ dx A B x v = 0 ∨ dx A B x v = 1 := by
    intro v
    by_cases hv : v ∈ S'
    · have hmem : v ∈ Finset.univ.filter (fun w => A w = true ∧ B w = false) := hS'sub hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨hA, hB⟩ := hmem
      have hx1 : x v = 1 := by simp [hxdef, hv]
      have h1 : bitZ (A v) = 1 := by rw [bitZ_eq_one_iff]; exact hA
      have h2 : bitZ (B v) = 0 := by rw [bitZ_eq_zero_iff]; exact hB
      left
      unfold dx
      rw [h1, h2, hx1]
      norm_num
    · have hx0 : x v = 0 := by simp [hxdef, hv]
      have h1 : bitZ (A v) = 0 ∨ bitZ (A v) = 1 := by cases A v <;> simp [bitZ]
      have h2 : bitZ (B v) = 0 ∨ bitZ (B v) = 1 := by cases B v <;> simp [bitZ]
      unfold dx
      rw [hx0]
      push_cast
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  refine ⟨x, hdx, ?_⟩
  have hf : ∀ v, pot A B x (nxt v) ≤ pot A B x v + 1 := by
    intro v
    have h1 := pot_diff hn A B x hdx (nxt v)
    rw [prv_nxt] at h1
    rcases hstep (nxt v) with h | h | h <;> rw [h] at h1 <;> linarith
  have hfb : ∀ v, pot A B x (prv v) ≤ pot A B x v + 1 := by
    intro v
    have h1 := pot_diff hn A B x hdx v
    rcases hstep v with h | h | h <;> rw [h] at h1 <;> linarith
  exact area_le hn (pot A B x) hf hfb

/-! ### 7. The chip diameter -/

/-- **The chip diameter is at most `⌊n²/4⌋`.**  Every reachable pair of configurations is joined by a
chip play of length at most `n*n/4`. -/
theorem chipLen_le_quarter (hn : 2 ≤ n) (A B : Fin n → Bool) (h : Reachable A B) :
    chipLen A B h ≤ n * n / 4 := by
  obtain ⟨q, hq⟩ := (reachable_iff hn A B).1 h
  obtain ⟨x, hdx, hbound⟩ := exists_profile_le hn A B q hq
  obtain ⟨L, hv, hr, -, hlen⟩ := exists_play_of_profile hn A B x hdx
  have h1 : chipLen A B h ≤ L.length := chipLen_min A B h hv hr
  have h2 : L.length ≤ n * n / 4 := by
    have h3 : (L.length : ℤ) ≤ (n * n / 4 : ℤ) := by
      rw [hlen]
      exact hbound
    exact_mod_cast h3
  exact le_trans h1 h2

#print axioms chipLen_le_quarter
#print axioms sum_range_min_le
#print axioms area_le
#print axioms exists_profile_le

/-! ### 8. Sharpness at even `n`, and the refutation of the naive sheet-flip claim -/

/-- **The chip diameter of the `2m`-cycle is exactly `m² = ⌊n²/4⌋`**: `chipLen_le_quarter` gives the
upper bound and `M5Exact.chipLen_half_exact` the matching lower bound at the pair (upper half, lower
half). -/
theorem chipLen_half_exact_le (m : ℕ) (hm : 1 ≤ m) :
    chipLen (halfA m) (halfB m) (M5Exact.reachable_half m hm) = m * m := by
  refine le_antisymm ?_ ?_
  · have h := chipLen_le_quarter (n := m + m) (by omega) (halfA m) (halfB m)
      (M5Exact.reachable_half m hm)
    have h4 : (m + m) * (m + m) / 4 = m * m := by
      have e : m + m = 2 * m := by ring
      rw [e, show (2 * m) * (2 * m) = (m * m) * 4 by ring]
      exact Nat.mul_div_cancel (m * m) (by norm_num : 0 < 4)
    rwa [h4] at h
  · have h := M5Exact.chipLen_half_exact m hm
    have h2 : ((m * m : ℕ) : ℤ) ≤
        (chipLen (halfA m) (halfB m) (M5Exact.reachable_half m hm) : ℤ) := by
      rw [h]
      push_cast
      linarith
    exact_mod_cast h2

/-- **The naive sheet-flip claim is FALSE.**  In the toggle model, `dist p (¬p) ≤ n` cannot hold for
*every* `(eps,p)`: with `eps ≡ false` and `p ≡ false` **no move is legal at all**, while `¬p ≠ p` for
`n ≥ 1`.  (Addendum 273's structural identity `toggle diameter = chip diameter + max dist(p,¬p)` uses
the sheet cost only on the reachable pairs; the corrected statement has to exclude this case.) -/
theorem not_every_sheet_flip (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∀ (eps p : Fin n → Bool), ∃ L : List (Fin n),
      TogValid eps p L ∧ togRun p L = fun v => !(p v) := by
  intro H
  obtain ⟨L, hLv, hLr⟩ := H (fun _ => false) (fun _ => false)
  have hnil : L = [] := by
    cases L with
    | nil => rfl
    | cons v t =>
      have hd : defect (fun _ => false) (fun _ => false) v = true := hLv.1
      simp [defect] at hd
  subst hnil
  have h1 : (togRun (fun _ => false) [] : Fin n → Bool) = fun _ => false := rfl
  rw [h1] at hLr
  have h2 := congrFun hLr ⟨0, by omega⟩
  simp at h2

#print axioms chipLen_half_exact_le
#print axioms not_every_sheet_flip

/-! ### 9. The odd cycle: the chip diameter is `⌊n²/4⌋` for every `n` -/

/-- The lower half of the `(2m+1)`-cycle. -/
def oddA (m : ℕ) : Fin (m + m + 1) → Bool := fun v => decide (v.val < m)

/-- The upper half of the `(2m+1)`-cycle (one empty site in between). -/
def oddB (m : ℕ) : Fin (m + m + 1) → Bool := fun v => decide (m < v.val)

theorem wt_oddA (m : ℕ) : wt (oddA m) = (m : ℤ) := by
  unfold wt oddA
  rw [Fin.sum_univ_eq_sum_range (fun i => bitZ (decide (i < m))) (m + m + 1)]
  rw [show m + m + 1 = m + (m + 1) by ring]
  rw [Finset.sum_range_add (fun i => bitZ (decide (i < m))) m (m + 1)]
  have h1 : (∑ x ∈ Finset.range m, bitZ (decide (x < m))) = (m : ℤ) := by
    have hh : ∀ x ∈ Finset.range m, bitZ (decide (x < m)) = (1 : ℤ) := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [bitZ_decide, if_pos hx]
    rw [Finset.sum_congr rfl hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  have h2 : (∑ x ∈ Finset.range (m + 1), bitZ (decide (m + x < m))) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [bitZ_decide, if_neg (by omega)]
  rw [h1, h2]
  ring

theorem wt_oddB (m : ℕ) : wt (oddB m) = (m : ℤ) := by
  unfold wt oddB
  rw [Fin.sum_univ_eq_sum_range (fun i => bitZ (decide (m < i))) (m + m + 1)]
  rw [show m + m + 1 = (m + 1) + m by ring]
  rw [Finset.sum_range_add (fun i => bitZ (decide (m < i))) (m + 1) m]
  have h1 : (∑ x ∈ Finset.range (m + 1), bitZ (decide (m < x))) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.mem_range] at hx
    rw [bitZ_decide, if_neg (by omega)]
  have h2 : (∑ x ∈ Finset.range m, bitZ (decide (m < (m + 1 + x)))) = (m : ℤ) := by
    have hh : ∀ x ∈ Finset.range m, bitZ (decide (m < (m + 1 + x))) = (1 : ℤ) := by
      intro x _
      rw [bitZ_decide, if_pos (by omega)]
    rw [Finset.sum_congr rfl hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  rw [h1, h2]
  ring

theorem reachable_odd (m : ℕ) (hm : 1 ≤ m) : Reachable (oddA m) (oddB m) :=
  (reachable_iff (n := m + m + 1) (by omega) _ _).2 ⟨0, by rw [wt_oddA, wt_oddB]; ring⟩

theorem dx_odd_lt (m j : ℕ) (hj : j < m + m + 1) (h : j < m) :
    dx (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨j, hj⟩ = 1 := by
  show bitZ (oddA m ⟨j, hj⟩) - bitZ (oddB m ⟨j, hj⟩) - 2 * ((0 : ℕ) : ℤ) = 1
  have hA : oddA m ⟨j, hj⟩ = true := by unfold oddA; simp [h]
  have hB : oddB m ⟨j, hj⟩ = false := by unfold oddB; simp [show ¬ (m < j) by omega]
  rw [hA, hB]
  norm_num

theorem dx_odd_eq (m j : ℕ) (hj : j < m + m + 1) (h : j = m) :
    dx (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨j, hj⟩ = 0 := by
  show bitZ (oddA m ⟨j, hj⟩) - bitZ (oddB m ⟨j, hj⟩) - 2 * ((0 : ℕ) : ℤ) = 0
  have hA : oddA m ⟨j, hj⟩ = false := by unfold oddA; simp [show ¬ (j < m) by omega]
  have hB : oddB m ⟨j, hj⟩ = false := by unfold oddB; simp [show ¬ (m < j) by omega]
  rw [hA, hB]
  norm_num

theorem dx_odd_gt (m j : ℕ) (hj : j < m + m + 1) (h : m < j) :
    dx (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨j, hj⟩ = -1 := by
  show bitZ (oddA m ⟨j, hj⟩) - bitZ (oddB m ⟨j, hj⟩) - 2 * ((0 : ℕ) : ℤ) = -1
  have hA : oddA m ⟨j, hj⟩ = false := by unfold oddA; simp [show ¬ (j < m) by omega]
  have hB : oddB m ⟨j, hj⟩ = true := by unfold oddB; simp [h]
  rw [hA, hB]
  norm_num

/-- The potential of the zero profile on the odd pair, shifted by one: `pot v + 1 = min (v+1) (2m-v)`. -/
theorem pot_odd (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j < m + m + 1) :
    pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨j, hj⟩ + 1
      = ((min (j + 1) (m + m - j) : ℕ) : ℤ) := by
  induction j with
  | zero =>
    rw [pot_zero]
    have h : ((min (0 + 1) (m + m - 0) : ℕ) : ℤ) = 1 := by
      rw [Nat.min_eq_left (by omega)]
      norm_num
    rw [h]
    norm_num
  | succ i ih =>
    have hi : i < m + m + 1 := by omega
    have hps := pot_succ (A := oddA m) (B := oddB m) (x := fun _ => (0 : ℕ)) (m := i) (by omega)
    have hrearr : pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨i, hi⟩
        + dx (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨i + 1, hj⟩ + 1
          = (pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨i, hi⟩ + 1)
            + dx (oddA m) (oddB m) (fun _ => (0 : ℕ)) ⟨i + 1, hj⟩ := by ring
    rw [hps, hrearr, ih hi]
    by_cases hlt : i + 1 < m
    · rw [dx_odd_lt m (i + 1) hj hlt]
      have e1 : ((min (i + 1) (m + m - i) : ℕ) : ℤ) = (i : ℤ) + 1 := by
        rw [Nat.min_eq_left (by omega)]; push_cast; ring
      have e2 : ((min (i + 1 + 1) (m + m - (i + 1)) : ℕ) : ℤ) = (i : ℤ) + 2 := by
        rw [Nat.min_eq_left (by omega)]; push_cast; ring
      rw [e1, e2]; ring
    · by_cases heq : i + 1 = m
      · rw [dx_odd_eq m (i + 1) hj heq]
        have e1 : ((min (i + 1) (m + m - i) : ℕ) : ℤ) = (m : ℤ) := by
          rw [Nat.min_eq_left (by omega)]; omega
        have e2 : ((min (i + 1 + 1) (m + m - (i + 1)) : ℕ) : ℤ) = (m : ℤ) := by
          rw [Nat.min_eq_right (by omega)]; omega
        rw [e1, e2]; ring
      · rw [dx_odd_gt m (i + 1) hj (by omega)]
        have e1 : ((min (i + 1) (m + m - i) : ℕ) : ℤ) = ((m : ℤ) + m - i) := by
          rw [Nat.min_eq_right (by omega), Nat.cast_sub (by omega : i ≤ m + m)]
          push_cast
          ring
        have e2 : ((min (i + 1 + 1) (m + m - (i + 1)) : ℕ) : ℤ) = ((m : ℤ) + m - i - 1) := by
          rw [Nat.min_eq_right (by omega), Nat.cast_sub (by omega : i + 1 ≤ m + m)]
          push_cast
          ring
        rw [e1, e2]; ring

theorem sum_pot_odd (m : ℕ) (hm : 1 ≤ m) :
    (∑ v : Fin (m + m + 1), pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) v) + (m + m + 1 : ℤ)
      = ((m : ℤ) * m + m) := by
  have h1 : ∀ v : Fin (m + m + 1),
      pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) v + 1
        = ((min (v.val + 1) (m + m - v.val) : ℕ) : ℤ) := fun v => pot_odd m hm v.val v.isLt
  have hL : (∑ v : Fin (m + m + 1), (pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) v + 1))
      = (∑ v : Fin (m + m + 1), pot (oddA m) (oddB m) (fun _ => (0 : ℕ)) v)
        + (m + m + 1 : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← hL, Finset.sum_congr rfl (fun v _ => h1 v), ← Nat.cast_sum]
  have hnat : (∑ v : Fin (m + m + 1), min (v.val + 1) (m + m - v.val)) = m * m + m := by
    rw [Fin.sum_univ_eq_sum_range (fun i => min (i + 1) (m + m - i)) (m + m + 1)]
    have hbridge : (∑ v ∈ Finset.range (m + m + 1), min (v + 1) (m + m - v))
        = (∑ j ∈ Finset.range (m + m + 1), min j (m + m + 1 - j)) := by
      rw [Finset.sum_range_succ (f := fun v => min (v + 1) (m + m - v)),
        Finset.sum_range_succ' (f := fun j => min j (m + m + 1 - j))]
      have hA : min (m + m + 1) (m + m - (m + m)) = 0 := by
        rw [show m + m - (m + m) = 0 by omega, Nat.min_eq_right (by omega)]
      have hB : min 0 (m + m + 1 - 0) = 0 := by
        rw [Nat.min_eq_left (by omega)]
      rw [hA, hB]
      simp only [Nat.add_zero]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1
      omega
    rw [hbridge, show m + m + 1 = 2 * m + 1 by ring, sum_min_two_mul_add_one m]
  rw [hnat]
  push_cast
  ring

theorem minv_pot_odd (m : ℕ) (hm : 1 ≤ m) :
    minv (n := m + m + 1) (by omega)
      (pot (oddA m) (oddB m) (fun _ => (0 : ℕ))) = -1 := by
  have h0 : 0 < m + m + 1 := by omega
  refine le_antisymm ?_ ?_
  · have hle := minv_le (n := m + m + 1) h0
      (pot (oddA m) (oddB m) (fun _ => (0 : ℕ))) (⟨m + m, by omega⟩ : Fin (m + m + 1))
    have hp := pot_odd m hm (m + m) (by omega)
    have hval : ((min (m + m + 1) (m + m - (m + m)) : ℕ) : ℤ) = 0 := by
      rw [show m + m - (m + m) = 0 by omega, Nat.min_eq_right (by omega)]
      norm_num
    rw [hval] at hp
    linarith
  · refine le_minv h0 _ (-1) (fun v => ?_)
    have hp := pot_odd m hm v.val v.isLt
    have hnn : (0 : ℤ) ≤ ((min (v.val + 1) (m + m - v.val) : ℕ) : ℤ) := by positivity
    linarith

/-- **The chip distance on the odd pair is exactly `m(m+1) = ⌊n²/4⌋`.** -/
theorem chipLen_odd_exact (m : ℕ) (hm : 1 ≤ m) :
    chipLen (oddA m) (oddB m) (reachable_odd m hm) = m * (m + 1) := by
  obtain ⟨x₀, hx₀mem, hx₀eq, -⟩ :=
    chipLen_eq_min_pval (n := m + m + 1) (by omega) (oddA m) (oddB m) 0
      (by rw [wt_oddA, wt_oddB]; ring) (reachable_odd m hm)
  have hx0 : x₀ = fun _ => (0 : ℕ) := by
    have hsum0 : (∑ v, x₀ v) = 0 := mem_admF.1 hx₀mem
    funext v
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := x₀)
      (fun i _ => Nat.zero_le _)).1 hsum0
    exact h0' v (Finset.mem_univ v)
  have hpval : pval (by omega : 0 < m + m + 1) (oddA m) (oddB m) (fun _ => (0 : ℕ))
      = ((m : ℤ) * m + m) := by
    unfold pval
    rw [minv_pot_odd m hm]
    have h := sum_pot_odd m hm
    push_cast at h ⊢
    linarith
  have hfin : (chipLen (oddA m) (oddB m) (reachable_odd m hm) : ℤ) = ((m : ℤ) * m + m) := by
    rw [hx₀eq, hx0, hpval]
  have hcast : ((m * (m + 1) : ℕ) : ℤ) = ((m : ℤ) * m + m) := by push_cast; ring
  rw [← hcast] at hfin
  exact_mod_cast hfin

#print axioms chipLen_odd_exact
