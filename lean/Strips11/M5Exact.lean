import Strips11.ChipExact

/-!
# The exact chip distance, II: the minimum over profiles is attained, plus reachability

`Strips11.M6Exact` proves the two halves of the exact chip distance:

* `length_ge_pot` : every play is at least the value of its own profile,
* `exists_play_of_profile` : every admissible profile is realised by a play of exactly its value.

This file closes the packaging gap and adds the two statements the lower half alone does not give.

* `M5Exact.exists_shortest_play` : for every reachable pair there is a **shortest** play whose length
  is exactly `Σ_v pot − n·min_v pot` of a profile that **minimises** that value over all admissible
  profiles.  Hence `minLen = min_x A(x)`, with the minimum on the right attained.
* `M5Exact.chipLen_eq_min_pval` : the same as an equality with an explicit minimum length `chipLen`.
* `M5Exact.exists_unused_site_of_shortest` : **every** shortest play leaves some site unused
  (`min_v k_v = 0`).  This is `CHIP-CYCLE` with constant `0`, proved, not computed: it is strictly
  stronger than the constant `2` the planning record needs.
* `M5Exact.reachable_iff` : `B` is reachable from `A` iff `|A| − |B| = 2q` for some `q ≥ 0`,
  i.e. counting is the *only* obstruction to reachability.
-/

set_option maxHeartbeats 1000000

namespace Strips11
namespace M5Exact

open M4Chip M6Exact

open Classical

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### Weights, and the characterisation of admissible profiles -/

/-- The number of chips in a configuration, as an integer. -/
def wt (A : Fin n → Bool) : ℤ := ∑ v, bitZ (A v)

theorem wt_nonneg (A : Fin n → Bool) : 0 ≤ wt A :=
  Finset.sum_nonneg (fun v _ => bitZ_nonneg (A v))

theorem wt_le (A : Fin n → Bool) : wt A ≤ (n : ℤ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun v : Fin n => bitZ (A v))
    (g := fun _ => (1 : ℤ)) (fun v _ => bitZ_le_one (A v))
  simpa [wt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- The differences of the profile `x` sum to `|A| − |B| − 2·Σx`. -/
theorem sum_dx (A B : Fin n → Bool) (x : Fin n → ℕ) :
    (∑ v, dx A B x v) = wt A - wt B - 2 * (∑ v, (x v : ℤ)) := by
  unfold dx wt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Admissibility is exactly `Σx = q`, given `|A| − |B| = 2q`. -/
theorem sum_x_eq_iff {A B : Fin n → Bool} {x : Fin n → ℕ} {q : ℕ}
    (hq : wt A - wt B = 2 * (q : ℤ)) :
    (∑ v, dx A B x v) = 0 ↔ (∑ v, x v) = q := by
  constructor
  · intro h
    have h3 := sum_dx A B x
    have h4 : (∑ v, (x v : ℤ)) = (q : ℤ) := by linarith
    rw [← Nat.cast_sum] at h4
    exact_mod_cast h4
  · intro h
    have h4 : (∑ v, (x v : ℤ)) = (q : ℤ) := by
      rw [← Nat.cast_sum, h]
    have h3 := sum_dx A B x
    linarith

/-- The finite set of admissible profiles: `x ≥ 0`, `Σx = q`, and `x` bounded by `q`. -/
def admF (q : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (q + 1))).filter (fun x => ∑ v, x v = q)

theorem mem_admF {q : ℕ} {x : Fin n → ℕ} : x ∈ admF (n := n) q ↔ (∑ v, x v) = q := by
  unfold admF
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨fun v => ?_, h⟩
    rw [Finset.mem_range]
    have h1 : x v ≤ ∑ u, x u :=
      Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
    omega

theorem admF_nonempty (hn : 0 < n) (q : ℕ) : (admF (n := n) q).Nonempty := by
  refine ⟨fun v => if v = ⟨0, hn⟩ then q else 0, ?_⟩
  rw [mem_admF]
  have h : (∑ v : Fin n, (if v = ⟨0, hn⟩ then q else 0))
      = (if (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) then q else 0) :=
    Finset.sum_ite_eq' _ _ _
  rw [h]
  simp

/-! ### The potential value of a profile -/

/-- The value of the profile `x`: the length of the play that realises it. -/
noncomputable def pval (hn : 0 < n) (A B : Fin n → Bool) (x : Fin n → ℕ) : ℤ :=
  (∑ v, pot A B x v) - (n : ℤ) * minv hn (pot A B x)

/-! ### The exact distance: the minimum over profiles is attained by a shortest play -/

/-- **The exact chip distance, with the minimum over profiles.**  If `|A| − |B| = 2q` then there is a
profile `x₀` minimising the potential value over *all* admissible profiles, and a play realising `x₀`
that is at least as short as every play from `A` to `B`.  So the least length equals the least value
of `Σ_v pot − n·min_v pot` over admissible profiles. -/
theorem exists_shortest_play (hn : 2 ≤ n) (A B : Fin n → Bool) (q : ℕ)
    (hq : wt A - wt B = 2 * (q : ℤ)) :
    ∃ x₀ : Fin n → ℕ, x₀ ∈ admF q ∧
      (∀ x : Fin n → ℕ, (∑ v, dx A B x v) = 0 →
        pval (by omega) A B x₀ ≤ pval (by omega) A B x) ∧
      ∃ L, ChipValid A L ∧ chipRun A L = B ∧ (L.length : ℤ) = pval (by omega) A B x₀ ∧
        (∀ L', ChipValid A L' → chipRun A L' = B → L.length ≤ L'.length) := by
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := Finset.exists_min_image (admF (n := n) q)
    (fun x => pval (by omega) A B x) (admF_nonempty (by omega) q)
  have hx₀adm : (∑ v, dx A B x₀ v) = 0 := (sum_x_eq_iff hq).2 (mem_admF.1 hx₀mem)
  obtain ⟨L, hLv, hLr, -, hLl⟩ := exists_play_of_profile hn A B x₀ hx₀adm
  refine ⟨x₀, hx₀mem, ?_, L, hLv, hLr, hLl, ?_⟩
  · intro x hx
    exact hx₀min x (mem_admF.2 ((sum_x_eq_iff hq).1 hx))
  · intro L' hv' hr'
    have hmem' : xcount A L' ∈ admF (n := n) q :=
      mem_admF.2 ((sum_x_eq_iff hq).1 (xcount_admissible hn hv' hr'))
    have h1 : pval (by omega) A B x₀ ≤ pval (by omega) A B (xcount A L') := hx₀min _ hmem'
    have h2 : pval (by omega) A B (xcount A L') ≤ (L'.length : ℤ) := length_ge_pot hn hv' hr'
    have h3 : (L.length : ℤ) ≤ (L'.length : ℤ) := by
      simp only [pval] at h1 h2 hLl ⊢
      linarith
    exact_mod_cast h3

/-! ### An explicit minimum length -/

/-- Reachability of `B` from `A`. -/
def Reachable (A B : Fin n → Bool) : Prop :=
  ∃ L : List (Fin n), ChipValid A L ∧ chipRun A L = B

/-- The set of lengths of the plays from `A` to `B`. -/
def lenSet (A B : Fin n → Bool) : Set ℕ :=
  {k : ℕ | ∃ L : List (Fin n), ChipValid A L ∧ chipRun A L = B ∧ L.length = k}

/-- The minimum length of a play from `A` to `B`, when one exists. -/
noncomputable def chipLen (A B : Fin n → Bool) (h : Reachable A B) : ℕ :=
  Nat.find (show ∃ k, k ∈ lenSet A B from
    let ⟨L, h1, h2⟩ := h
    ⟨L.length, L, h1, h2, rfl⟩)

theorem chipLen_mem (A B : Fin n → Bool) (h : Reachable A B) : chipLen A B h ∈ lenSet A B :=
  Nat.find_spec _

theorem chipLen_min (A B : Fin n → Bool) (h : Reachable A B) {L' : List (Fin n)}
    (hv : ChipValid A L') (hr : chipRun A L' = B) : chipLen A B h ≤ L'.length :=
  Nat.find_min' _ ⟨L', hv, hr, rfl⟩

/-- **Theorem A, as an equality of numbers.**  The minimum length `chipLen A B` equals the minimum
of `Σ_v pot − n·min_v pot` over the admissible profiles, and that minimum is attained. -/
theorem chipLen_eq_min_pval (hn : 2 ≤ n) (A B : Fin n → Bool) (q : ℕ)
    (hq : wt A - wt B = 2 * (q : ℤ)) (h : Reachable A B) :
    ∃ x₀ : Fin n → ℕ, x₀ ∈ admF q ∧ (chipLen A B h : ℤ) = pval (by omega) A B x₀ ∧
      ∀ x : Fin n → ℕ, (∑ v, dx A B x v) = 0 →
        pval (by omega) A B x₀ ≤ pval (by omega) A B x := by
  obtain ⟨x₀, hx₀, hmin, L, hLv, hLr, hLl, hshort⟩ := exists_shortest_play hn A B q hq
  refine ⟨x₀, hx₀, ?_, hmin⟩
  -- `chipLen ≤ L.length` by shortness, and `L.length ≤ chipLen` by the lower half applied to
  -- `chipLen`'s own witness play
  have h1 : chipLen A B h ≤ L.length := chipLen_min A B h hLv hLr
  obtain ⟨L', hv', hr', hlen'⟩ := chipLen_mem A B h
  have h2 : (chipLen A B h : ℤ) = (L'.length : ℤ) := by rw [← hlen']
  have h3 : pval (by omega) A B (xcount A L') ≤ (L'.length : ℤ) := length_ge_pot hn hv' hr'
  have h4 : pval (by omega) A B x₀ ≤ pval (by omega) A B (xcount A L') :=
    hmin _ (xcount_admissible hn hv' hr')
  have h5 : (L.length : ℤ) ≤ (chipLen A B h : ℤ) := by
    rw [h2, hLl]
    simp only [pval] at h3 h4 ⊢
    linarith
  have h6 : (chipLen A B h : ℤ) = (L.length : ℤ) := by
    have : (chipLen A B h : ℤ) ≤ (L.length : ℤ) := by exact_mod_cast h1
    linarith
  rw [h6, hLl]

/-! ### Every shortest play leaves a site unused: `CHIP-CYCLE` with constant `0` -/

/-- The move counts and the potential differ by a constant. -/
theorem kcount_eq_pot_add (hn : 2 ≤ n) {A B : Fin n → Bool} {L : List (Fin n)}
    (hval : ChipValid A L) (hend : chipRun A L = B) :
    ∃ c : ℤ, ∀ v, (kcount L v : ℤ) = pot A B (xcount A L) v + c := by
  have hn0 : 0 < n := by omega
  have hcyc : (∑ v, dx A B (xcount A L) v) = 0 := xcount_admissible hn hval hend
  have hf : ∀ v, ((kcount L v : ℤ) - pot A B (xcount A L) v)
      = ((kcount L (prv v) : ℤ) - pot A B (xcount A L) (prv v)) := by
    intro v
    have h1 := balance_law hn hval hend v
    have h2 := pot_diff hn A B (xcount A L) hcyc v
    simp only [dx] at h2
    linarith
  refine ⟨(kcount L ⟨0, hn0⟩ : ℤ) - pot A B (xcount A L) ⟨0, hn0⟩, ?_⟩
  intro v
  have h3 := eq_const_of_prv_step hn
    (f := fun w => ((kcount L w : ℤ) - pot A B (xcount A L) w)) hf v.val v.isLt
  show (kcount L v : ℤ) = pot A B (xcount A L) v
    + ((kcount L ⟨0, hn0⟩ : ℤ) - pot A B (xcount A L) ⟨0, hn0⟩)
  linarith

/-- **Every shortest play leaves a site unused.**  For `n ≥ 2`, if `L` is a shortest valid play from
`A` to `B`, then `kcount L v = 0` for some site `v`: `CHIP-CYCLE` holds with constant `0`. -/
theorem exists_unused_site_of_shortest (hn : 2 ≤ n) {A B : Fin n → Bool} {L : List (Fin n)}
    (hval : ChipValid A L) (hend : chipRun A L = B)
    (hmin : ∀ L', ChipValid A L' → chipRun A L' = B → L.length ≤ L'.length) :
    ∃ v, kcount L v = 0 := by
  have hn0 : 0 < n := by omega
  have hcyc : (∑ v, dx A B (xcount A L) v) = 0 := xcount_admissible hn hval hend
  -- the play's own profile has value exactly its length
  obtain ⟨L', hv', hr', -, hlen'⟩ := exists_play_of_profile hn A B (xcount A L) hcyc
  have h1 : L.length ≤ L'.length := hmin L' hv' hr'
  have h2 : pval (by omega) A B (xcount A L) ≤ (L.length : ℤ) := length_ge_pot hn hval hend
  have h3 : (L.length : ℤ) ≤ pval (by omega) A B (xcount A L) := by
    simp only [pval]
    rw [← hlen']
    exact_mod_cast h1
  have heq : (L.length : ℤ) = pval (by omega) A B (xcount A L) := le_antisymm h3 h2
  -- hence the additive constant is minus the potential minimum
  obtain ⟨c, hc⟩ := kcount_eq_pot_add hn hval hend
  have hsum : (L.length : ℤ) = (∑ v, pot A B (xcount A L) v) + (n : ℤ) * c := by
    rw [← sum_kcount L]
    rw [Finset.sum_congr rfl (fun v _ => hc v), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnc : (n : ℤ) * c = -((n : ℤ) * minv hn0 (pot A B (xcount A L))) := by
    have hpv : (L.length : ℤ)
        = (∑ v, pot A B (xcount A L) v) - (n : ℤ) * minv hn0 (pot A B (xcount A L)) := heq
    linarith
  have hnz : (n : ℤ) ≠ 0 := by
    have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn0
    omega
  have hc0 : c = - minv hn0 (pot A B (xcount A L)) := by
    have h2 : (n : ℤ) * c = (n : ℤ) * (- minv hn0 (pot A B (xcount A L))) := by linarith
    exact mul_left_cancel₀ hnz h2
  -- a site attaining the potential minimum
  have hmem : minv hn0 (pot A B (xcount A L))
      ∈ (Finset.univ : Finset (Fin n)).image (pot A B (xcount A L)) :=
    Finset.min'_mem _ _
  obtain ⟨v₀, -, hv₀⟩ := Finset.mem_image.1 hmem
  refine ⟨v₀, ?_⟩
  have hk : (kcount L v₀ : ℤ) = 0 := by
    rw [hc v₀, hv₀, hc0]
    ring
  exact Int.ofNat_eq_zero.mp hk

/-! ### Reachability -/

/-- **Reachability is exactly counting.**  `B` is reachable from `A` iff the chip difference is
non-negative and even, `|A| − |B| = 2q`. -/
theorem reachable_iff (hn : 2 ≤ n) (A B : Fin n → Bool) :
    Reachable A B ↔ ∃ q : ℕ, wt A - wt B = 2 * (q : ℤ) := by
  constructor
  · rintro ⟨L, hv, hr⟩
    have hcyc : (∑ v, dx A B (xcount A L) v) = 0 := xcount_admissible hn hv hr
    have h3 := sum_dx A B (xcount A L)
    refine ⟨∑ v, xcount A L v, ?_⟩
    have h4 : (∑ v, ((xcount A L v : ℕ) : ℤ)) = ((∑ v, xcount A L v : ℕ) : ℤ) :=
      (Nat.cast_sum (Finset.univ) (fun v => xcount A L v)).symm
    linarith
  · rintro ⟨q, hq⟩
    obtain ⟨x₀, hx₀⟩ := admF_nonempty (n := n) (by omega) q
    have hadm : (∑ v, dx A B x₀ v) = 0 := (sum_x_eq_iff hq).2 (mem_admF.1 hx₀)
    obtain ⟨L, hLv, hLr, -, -⟩ := exists_play_of_profile hn A B x₀ hadm
    exact ⟨L, hLv, hLr⟩

/-! ### `CHIP-CYCLE` is TRUE, with constant `0`

`M4Chip.ChipCycle c C` is the conjecture as the tree states it: every minimum-length chip sequence
from `c` to `C` uses some site at most twice.  `exists_unused_site_of_shortest` gives `0`, so the
conjecture holds outright — for **every** instance, with no hypothesis. -/

/-- **`CHIP-CYCLE` is true, with constant `0`**: every shortest chip sequence from `c` to `C` leaves
some site unused.  (`ChipCycle c C` only asks for `≤ 2`.) -/
theorem chipCycle_true (hn : 2 ≤ n) (c C : Fin n → Bool) : ChipCycle c C := by
  intro L hv hr hmin
  obtain ⟨v, hv0⟩ := exists_unused_site_of_shortest hn hv hr hmin
  exact ⟨v, by omega⟩

/-- The sharp form of `chipCycle_true`. -/
theorem chipCycle_zero (hn : 2 ≤ n) (c C : Fin n → Bool) {L : List (Fin n)}
    (hv : ChipValid c L) (hr : chipRun c L = C)
    (hmin : ∀ L', ChipValid c L' → chipRun c L' = C → L.length ≤ L'.length) :
    ∃ v, kcount L v ≤ 0 := by
  obtain ⟨v, hv0⟩ := exists_unused_site_of_shortest hn hv hr hmin
  exact ⟨v, by omega⟩

/-- **The toggle statement of `ChipCycle`, with constant `0`.**  For a goal given as a full defect
class (`defect eps (togRun p L) = C`, i.e. a gauge-closed goal), every shortest legal toggle sequence
leaves a site unused.  This is the goal-set form of `c2`; the single-state form (a prescribed sheet,
`togRun p L = P`) is *not* what the chip game sees, because `defect` is two-to-one. -/
theorem toggle_unused_site_of_goal (hn : 2 ≤ n) (eps p C : Fin n → Bool) :
    ∀ L : List (Fin n), TogValid eps p L → defect eps (togRun p L) = C →
      (∀ L', TogValid eps p L' → defect eps (togRun p L') = C → L.length ≤ L'.length) →
      ∃ v, kcount L v = 0 := by
  intro L hv hd hmin
  have hc : ChipValid (defect eps p) L := (chip_valid_iff_toggle hn eps p L).2 hv
  have hrun : chipRun (defect eps p) L = C := by
    rw [chipRun_defect hn eps p L hv]; exact hd
  refine exists_unused_site_of_shortest hn hc hrun ?_
  intro L' hc' hd'
  have hv' := (chip_valid_iff_toggle hn eps p L').1 hc'
  exact hmin L' hv' (by rw [← chipRun_defect hn eps p L' hv']; exact hd')

/-! ### Calibration: the chip diameter is quadratic, for all `n`

The pair "upper half → lower half" on the `2m`-cycle has `|A| = |B|`, so `q = 0` and every profile is
`0`; the balance law then pins the move counts to an arithmetic progression, and summing it gives
`m² ≤ minLen`.  Hence the chip game's diameter grows like `n²/4`: the chip route can only ever produce
quadratic demands, which is consistent with `PolyPlans` and therefore cannot decide it. -/

/-- The upper half of the `2m`-cycle. -/
def halfA (m : ℕ) : Fin (m + m) → Bool := fun v => decide (m ≤ v.val)

/-- The lower half of the `2m`-cycle. -/
def halfB (m : ℕ) : Fin (m + m) → Bool := fun v => decide (v.val < m)

theorem bitZ_decide (p : Prop) [Decidable p] : bitZ (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem wt_halfA (m : ℕ) : wt (halfA m) = (m : ℤ) := by
  unfold wt halfA
  rw [Fin.sum_univ_eq_sum_range (fun i => bitZ (decide (m ≤ i))) (m + m)]
  rw [Finset.sum_range_add (fun i => bitZ (decide (m ≤ i))) m m]
  have h1 : (∑ x ∈ Finset.range m, bitZ (decide (m ≤ x))) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [bitZ_decide, if_neg (by omega)]
  have h2 : (∑ x ∈ Finset.range m, bitZ (decide (m ≤ (m + x)))) = (m : ℤ) := by
    have hh : ∀ x : ℕ, bitZ (decide (m ≤ (m + x))) = (1 : ℤ) := by
      intro x
      rw [bitZ_decide, if_pos (by omega)]
    rw [Finset.sum_congr rfl (fun x _ => hh x), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp
  rw [h1, h2]
  ring

theorem wt_halfB (m : ℕ) : wt (halfB m) = (m : ℤ) := by
  unfold wt halfB
  rw [Fin.sum_univ_eq_sum_range (fun i => bitZ (decide (i < m))) (m + m)]
  rw [Finset.sum_range_add (fun i => bitZ (decide (i < m))) m m]
  have h1 : (∑ x ∈ Finset.range m, bitZ (decide (x < m))) = (m : ℤ) := by
    have hh : ∀ x ∈ Finset.range m, bitZ (decide (x < m)) = (1 : ℤ) := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [bitZ_decide, if_pos hx]
    rw [Finset.sum_congr rfl hh, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp
  have h2 : (∑ x ∈ Finset.range m, bitZ (decide (m + x < m))) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [bitZ_decide, if_neg (by omega)]
  rw [h1, h2]
  ring

/-- `Σ_{j<m} j`, as an integer. -/
theorem sum_range_idZ (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℤ)) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  rw [← Nat.cast_sum, Finset.sum_range_id]

/-- The half-to-half task is reachable: the two halves have the same weight. -/
theorem reachable_half (m : ℕ) (hm : 1 ≤ m) : Reachable (halfA m) (halfB m) :=
  (reachable_iff (n := m + m) (by omega) _ _).2 ⟨0, by rw [wt_halfA, wt_halfB]; ring⟩

/-- **The chip diameter is at least `n²/4`**: on the `2m`-cycle, the distance from the upper half to
the lower half is at least `m²`.  (Computation puts it exactly at `m²`; this is the proved half.) -/
theorem sq_le_chipLen_half (m : ℕ) (hm : 1 ≤ m) :
    (m : ℤ) * m ≤ (chipLen (halfA m) (halfB m) (reachable_half m hm) : ℤ) := by
  have hreach : Reachable (halfA m) (halfB m) := reachable_half m hm
  -- the shortest play
  obtain ⟨L, hLv, hLr, hLlen⟩ := chipLen_mem (halfA m) (halfB m) hreach
  -- no annihilations: the two configurations have the same weight
  have hWB : wt (halfA m) - wt (halfB m) = 0 := by rw [wt_halfA, wt_halfB]; ring
  have hxsum : (∑ v, (xcount (halfA m) L v : ℤ)) = 0 := by
    have h1 := sum_dx (halfA m) (halfB m) (xcount (halfA m) L)
    have h2 := xcount_admissible (n := m + m) (by omega) hLv hLr
    linarith
  have hxz : ∀ v, xcount (halfA m) L v = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun v => xcount (halfA m) L v)
      (fun i _ => Nat.zero_le _)).1 (by exact_mod_cast hxsum)
    exact fun v => h0 v (Finset.mem_univ v)
  -- the balance law with `x = 0`: consecutive move counts differ by `c = ±1`
  have hbal : ∀ v : Fin (m + m), (kcount L v : ℤ) = (kcount L (prv v) : ℤ)
      + (if v.val < m then (-1 : ℤ) else 1) := by
    intro v
    have h := balance_law (n := m + m) (by omega) hLv hLr v
    rw [hxz v] at h
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h
    have hc : bitZ (halfA m v) - bitZ (halfB m v) = if v.val < m then (-1 : ℤ) else 1 := by
      unfold halfA halfB
      rw [bitZ_decide, bitZ_decide]
      by_cases hv : v.val < m
      · simp only [if_pos hv, if_neg (show ¬ m ≤ v.val from by omega)]
        ring
      · simp only [if_neg hv, if_pos (show m ≤ v.val from by omega)]
        ring
    linarith
  -- the arithmetic progression, by induction
  have key : ∀ (j : ℕ) (hj : j < m + m), (kcount L ⟨j, hj⟩ : ℤ)
      = (kcount L ⟨0, by omega⟩ : ℤ) + (if j < m then -(j : ℤ) else (j : ℤ) - 2 * (m : ℤ) + 2) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [if_pos (show (0 : ℕ) < m by omega)]
      have h00 : (⟨0, hj⟩ : Fin (m + m)) = ⟨0, by omega⟩ := rfl
      rw [h00]
      push_cast
      ring
    | succ j ih =>
      intro hj
      have hstep := hbal (⟨j + 1, hj⟩ : Fin (m + m))
      have hprv : prv (⟨j + 1, hj⟩ : Fin (m + m)) = ⟨j, by omega⟩ :=
        prv_succ (n := m + m) (by omega)
      rw [hprv] at hstep
      have hih := ih (by omega)
      rcases Nat.lt_or_ge (j + 1) m with hc | hc
      · have hjlt : j < m := by omega
        rw [if_pos hc] at hstep ⊢
        rw [if_pos hjlt] at hih
        push_cast at hstep hih ⊢
        linarith
      · rcases Nat.eq_or_lt_of_le hc with heq | hgt
        · have hjlt : j < m := by omega
          rw [if_neg (show ¬ (j + 1 < m) from by omega)] at hstep ⊢
          rw [if_pos hjlt] at hih
          push_cast at hstep hih ⊢
          linarith
        · have hjge : ¬ j < m := by omega
          rw [if_neg (show ¬ (j + 1 < m) by omega)] at hstep ⊢
          rw [if_neg hjge] at hih
          push_cast at hstep hih ⊢
          linarith
  -- evaluate `Σ_v kk v` from the progression
  have hsum_eq : (∑ v : Fin (m + m), (kcount L v : ℤ))
      = ((m : ℤ) + m) * (kcount L ⟨0, by omega⟩ : ℤ) + (2 * (m : ℤ) - (m : ℤ) * m) := by
    have hcongr : ∀ j ∈ Finset.range (m + m),
        (if h : j < m + m then (kcount L ⟨j, h⟩ : ℤ) else 0)
          = (kcount L ⟨0, by omega⟩ : ℤ)
            + (if j < m then -(j : ℤ) else (j : ℤ) - 2 * (m : ℤ) + 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [dif_pos hj]
      exact key j hj
    have hfirst : (∑ v : Fin (m + m), (kcount L v : ℤ))
        = ∑ v : Fin (m + m),
            (if h : (v : ℕ) < m + m then (kcount L ⟨(v : ℕ), h⟩ : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [dif_pos v.isLt]
    have hstep1 : (∑ v : Fin (m + m), (kcount L v : ℤ))
        = ∑ j ∈ Finset.range (m + m),
            (if h : j < m + m then (kcount L ⟨j, h⟩ : ℤ) else 0) := by
      rw [hfirst, Fin.sum_univ_eq_sum_range
        (fun j => if h : j < m + m then (kcount L ⟨j, h⟩ : ℤ) else 0) (m + m)]
    rw [hstep1, Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    -- the geometric part
    rw [Finset.sum_range_add
      (fun j => if j < m then -(j : ℤ) else (j : ℤ) - 2 * (m : ℤ) + 2) m m]
    have hA : (∑ x ∈ Finset.range m, (if x < m then -(x : ℤ) else (x : ℤ) - 2 * (m : ℤ) + 2))
        = -(∑ x ∈ Finset.range m, (x : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun x hx => by
        rw [Finset.mem_range] at hx
        rw [if_pos hx])
    have hB : (∑ x ∈ Finset.range m,
        (if m + x < m then -(((m + x : ℕ)) : ℤ) else (((m + x : ℕ)) : ℤ) - 2 * (m : ℤ) + 2))
        = (∑ x ∈ Finset.range m, (x : ℤ)) + (m : ℤ) * (2 - (m : ℤ)) := by
      have hpt : ∀ x ∈ Finset.range m,
          (if m + x < m then -(((m + x : ℕ)) : ℤ) else (((m + x : ℕ)) : ℤ) - 2 * (m : ℤ) + 2)
            = (x : ℤ) + (2 - (m : ℤ)) := by
        intro x _
        rw [if_neg (show ¬ (m + x < m) from by omega)]
        push_cast
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hA, hB, sum_range_idZ]
    push_cast
    ring
  -- `k₀ ≥ m − 1` from the progression at `m − 1`
  have hk0 : (m : ℤ) - 1 ≤ (kcount L ⟨0, by omega⟩ : ℤ) := by
    have h1 := key (m - 1) (by omega)
    rw [if_pos (show m - 1 < m by omega)] at h1
    have hnn : (0 : ℤ) ≤ (kcount L ⟨m - 1, by omega⟩ : ℤ) := Nat.cast_nonneg _
    have hcast : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub hm]; simp
    linarith
  -- assemble
  have hlen : (L.length : ℤ) = (∑ v : Fin (m + m), (kcount L v : ℤ)) := by
    rw [← sum_kcount]
  have hlen' : (L.length : ℤ) = ((m : ℤ) + m) * (kcount L ⟨0, by omega⟩ : ℤ)
      + (2 * (m : ℤ) - (m : ℤ) * m) := by rw [hlen, hsum_eq]
  rw [← hLlen]
  nlinarith

/-! ### The exact distance of the half-to-half family

The lower bound `m²` of `sq_le_chipLen_half` is attained: the potential of the half-to-half pair at
the zero profile is the explicit staircase `hhalf`, and its value is `m²`.  So the chip distance
between the two halves of the `2m`-cycle is *exactly* `m²`. -/

/-- The staircase `−v` below `m`, `v − 2m + 2` above. -/
def hhalf (m : ℕ) : Fin (m + m) → ℤ :=
  fun v => if v.val < m then -(v.val : ℤ) else (v.val : ℤ) - 2 * (m : ℤ) + 2

theorem zero_dx (m : ℕ) (v : Fin (m + m)) :
    dx (halfA m) (halfB m) (fun _ => (0 : ℕ)) v = bitZ (halfA m v) - bitZ (halfB m v) := by
  unfold dx
  simp

theorem cval (m : ℕ) (v : Fin (m + m)) :
    bitZ (halfA m v) - bitZ (halfB m v) = if v.val < m then (-1 : ℤ) else 1 := by
  unfold halfA halfB
  rw [bitZ_decide, bitZ_decide]
  by_cases hv : v.val < m
  · simp only [if_pos hv, if_neg (show ¬ m ≤ v.val from by omega)]
    ring
  · simp only [if_neg hv, if_pos (show m ≤ v.val from by omega)]
    ring

/-- The staircase steps by `c`: its increment at `j+1` is `±1` as the configuration says. -/
theorem hhalf_step (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    (if j < m then -(j : ℤ) else (j : ℤ) - 2 * (m : ℤ) + 2)
        + (if j + 1 < m then (-1 : ℤ) else 1)
      = (if j + 1 < m then -(((j + 1 : ℕ)) : ℤ)
          else (((j + 1 : ℕ)) : ℤ) - 2 * (m : ℤ) + 2) := by
  by_cases h1 : j + 1 < m
  · rw [if_pos h1, if_pos (show j < m from by omega), if_pos h1]
    push_cast
    ring
  · rw [if_neg h1]
    by_cases h2 : j + 1 = m
    · rw [if_pos (show j < m from by omega), if_neg h1]
      have hjc : (((j + 1 : ℕ)) : ℤ) = (m : ℤ) := by exact_mod_cast h2
      push_cast at hjc ⊢
      linarith
    · rw [if_neg (show ¬ j < m from by omega), if_neg h1]
      push_cast
      ring

/-- The potential of the zero profile is the staircase. -/
theorem pot_half (m : ℕ) (hm : 1 ≤ m) :
    ∀ (j : ℕ) (hj : j < m + m),
      pot (halfA m) (halfB m) (fun _ => (0 : ℕ)) ⟨j, hj⟩ = hhalf m ⟨j, hj⟩ := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [pot_zero (A := halfA m) (B := halfB m) (x := fun _ => (0 : ℕ)) (h0 := by omega)]
    unfold hhalf
    rw [if_pos (show (0 : ℕ) < m from by omega)]
    simp
  | succ j ih =>
    intro hj
    have hih : pot (halfA m) (halfB m) (fun _ => (0 : ℕ)) ⟨j, by omega⟩ = hhalf m ⟨j, by omega⟩ :=
      ih (by omega)
    rw [pot_succ (A := halfA m) (B := halfB m) (x := fun _ => (0 : ℕ)) (m := j) (hm := hj),
      hih, zero_dx, cval]
    simpa [hhalf] using hhalf_step m hm j

/-- The staircase sums to `2m − m²`. -/
theorem sum_hhalf (m : ℕ) :
    (∑ v : Fin (m + m), hhalf m v) = 2 * (m : ℤ) - (m : ℤ) * m := by
  have hfirst : (∑ v : Fin (m + m), hhalf m v)
      = ∑ v : Fin (m + m),
          (if h : (v : ℕ) < m + m then hhalf m ⟨(v : ℕ), h⟩ else 0) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [dif_pos v.isLt]
  have hstep : (∑ v : Fin (m + m), hhalf m v)
      = ∑ j ∈ Finset.range (m + m),
          (if h : j < m + m then hhalf m ⟨j, h⟩ else 0) := by
    rw [hfirst, Fin.sum_univ_eq_sum_range
      (fun j => if h : j < m + m then hhalf m ⟨j, h⟩ else 0) (m + m)]
  have hcongr : ∀ j ∈ Finset.range (m + m),
      (if h : j < m + m then hhalf m ⟨j, h⟩ else 0)
        = (if j < m then -(j : ℤ) else (j : ℤ) - 2 * (m : ℤ) + 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [dif_pos hj]
    rfl
  rw [hstep, Finset.sum_congr rfl hcongr,
    Finset.sum_range_add (fun j => if j < m then -(j : ℤ) else (j : ℤ) - 2 * (m : ℤ) + 2) m m]
  have hA : (∑ x ∈ Finset.range m, (if x < m then -(x : ℤ) else (x : ℤ) - 2 * (m : ℤ) + 2))
      = -(∑ x ∈ Finset.range m, (x : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x hx => by
      rw [Finset.mem_range] at hx
      rw [if_pos hx])
  have hB : (∑ x ∈ Finset.range m,
      (if m + x < m then -(((m + x : ℕ)) : ℤ) else (((m + x : ℕ)) : ℤ) - 2 * (m : ℤ) + 2))
      = (∑ x ∈ Finset.range m, (x : ℤ)) + (m : ℤ) * (2 - (m : ℤ)) := by
    have hpt : ∀ x ∈ Finset.range m,
        (if m + x < m then -(((m + x : ℕ)) : ℤ) else (((m + x : ℕ)) : ℤ) - 2 * (m : ℤ) + 2)
          = (x : ℤ) + (2 - (m : ℤ)) := by
      intro x _
      rw [if_neg (show ¬ (m + x < m) from by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hA, hB, sum_range_idZ]
  ring

/-- The staircase's minimum is `−(m−1)`, attained at `m−1`. -/
theorem minv_hhalf (m : ℕ) (hm : 1 ≤ m) :
    minv (n := m + m) (by omega) (hhalf m) = -((m : ℤ) - 1) := by
  have h0 : 0 < m + m := by omega
  refine le_antisymm ?_ ?_
  · -- attained at `m − 1`
    have hle := minv_le (n := m + m) h0 (hhalf m) (⟨m - 1, by omega⟩ : Fin (m + m))
    have hval : hhalf m ⟨m - 1, by omega⟩ = -((m : ℤ) - 1) := by
      unfold hhalf
      rw [if_pos (show m - 1 < m by omega)]
      have hcast : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub hm]; simp
      rw [hcast]
    linarith [hval, hle]
  · -- a lower bound
    refine le_minv (n := m + m) h0 (hhalf m) (-((m : ℤ) - 1)) ?_
    intro v
    unfold hhalf
    by_cases hv : v.val < m
    · rw [if_pos hv]
      have : (0 : ℤ) ≤ (v.val : ℤ) := Nat.cast_nonneg _
      have h2 : (v.val : ℤ) ≤ (m : ℤ) - 1 := by
        have : v.val ≤ m - 1 := by omega
        calc (v.val : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by exact_mod_cast this
          _ = (m : ℤ) - 1 := by rw [Nat.cast_sub hm]; simp
      linarith
    · rw [if_neg hv]
      have : (m : ℤ) ≤ (v.val : ℤ) := by exact_mod_cast (by omega : m ≤ v.val)
      linarith

/-- The value of the zero profile. -/
theorem pval_zero_half (m : ℕ) (hm : 1 ≤ m) :
    pval (n := m + m) (by omega) (halfA m) (halfB m) (fun _ => (0 : ℕ))
      = (m : ℤ) * m := by
  unfold pval
  have hpot : pot (halfA m) (halfB m) (fun _ => (0 : ℕ)) = hhalf m := by
    funext v
    obtain ⟨j, hj⟩ := v
    exact pot_half m hm j hj
  rw [hpot, sum_hhalf, minv_hhalf m hm]
  push_cast
  ring

/-- **The chip distance between the halves of the `2m`-cycle is exactly `m²`.** -/
theorem chipLen_half_exact (m : ℕ) (hm : 1 ≤ m) :
    (chipLen (halfA m) (halfB m) (reachable_half m hm) : ℤ) = (m : ℤ) * m := by
  have hreach : Reachable (halfA m) (halfB m) := reachable_half m hm
  obtain ⟨x₀, hx₀mem, hx₀eq, -⟩ :=
    chipLen_eq_min_pval (n := m + m) (by omega) (halfA m) (halfB m) 0
      (by rw [wt_halfA, wt_halfB]; ring) hreach
  have hsum0 : (∑ v, x₀ v) = 0 := mem_admF.1 hx₀mem
  have hx0 : x₀ = fun _ => (0 : ℕ) := by
    funext v
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := x₀)
      (fun i _ => Nat.zero_le _)).1 hsum0
    exact h0 v (Finset.mem_univ v)
  rw [hx₀eq, hx0, pval_zero_half m hm]

end M5Exact
end Strips11

#print axioms Strips11.M5Exact.sum_dx
#print axioms Strips11.M5Exact.sum_x_eq_iff
#print axioms Strips11.M5Exact.mem_admF
#print axioms Strips11.M5Exact.admF_nonempty
#print axioms Strips11.M5Exact.exists_shortest_play
#print axioms Strips11.M5Exact.chipLen_eq_min_pval
#print axioms Strips11.M5Exact.kcount_eq_pot_add
#print axioms Strips11.M5Exact.exists_unused_site_of_shortest
#print axioms Strips11.M5Exact.reachable_iff
#print axioms Strips11.M5Exact.chipCycle_true
#print axioms Strips11.M5Exact.chipCycle_zero
#print axioms Strips11.M5Exact.toggle_unused_site_of_goal
#print axioms Strips11.M5Exact.wt_halfA
#print axioms Strips11.M5Exact.wt_halfB
#print axioms Strips11.M5Exact.reachable_half
#print axioms Strips11.M5Exact.sq_le_chipLen_half
#print axioms Strips11.M5Exact.pot_half
#print axioms Strips11.M5Exact.sum_hhalf
#print axioms Strips11.M5Exact.minv_hhalf
#print axioms Strips11.M5Exact.pval_zero_half
#print axioms Strips11.M5Exact.chipLen_half_exact
#check @Strips11.M5Exact.chipLen_half_exact
#check @Strips11.M5Exact.minv_hhalf
#check @Strips11.M5Exact.sq_le_chipLen_half
#check @Strips11.M5Exact.exists_shortest_play
#check @Strips11.M5Exact.chipCycle_true
#check @Strips11.M5Exact.exists_unused_site_of_shortest
#check @Strips11.M5Exact.reachable_iff
#print axioms Strips11.M6Exact.length_ge_pot
#print axioms Strips11.M6Exact.exists_good_move
#print axioms Strips11.M6Exact.flow_realisable
#print axioms Strips11.M6Exact.exists_play_of_profile
#print axioms Strips11.M6Exact.chip_exact_distance
#print axioms Strips11.M6Exact.chip_minLen_eq
