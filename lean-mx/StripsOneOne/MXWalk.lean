import StripsOneOne.MXPeriodic

/-!
# Deviation walks (HANDOFF.md §46, (L5) and the 1D walk lemma)

In a flower mutual top the liveness of the folded marking at a cut depends only on the deviation
vector `e` (§46 (L1)), and a live value of `e` that recurs two rounds later gives a shortcut (L3).
The two combinatorial facts behind the walk formulation are proved here.

* **`far_repeat`** (L5): a sequence of length `N` with values in a set of size `K` and no value
  repeated at distance `≥ g` has `N ≤ K·g`.  So a long run repeats some value of `e` far apart,
  and every far-recurring value of a cheapest run is dead.
* **`walk_ivt`**: a walk on `ℤ` with steps of size at most one that is `≥ ℓ` at one time and `≤ u`
  at another, with `ℓ ≤ u`, lies in `[ℓ, u]` at some time in between.
* **`walk_hits_window`** (1D walk lemma): if lower bounds `ℓ` and upper bounds `u` (`ℓ ≤ u`) are
  each satisfied at some time of a window, the walk lies in `[ℓ, u]` at some time of the window.
  With one deviating flower this is the statement that a run firing every circuit of the fold
  passes a live value in every window of a few rounds.
-/

namespace MX

/-- **Far repeats (pigeonhole).**  If `e : ℕ → α` takes values in `S` (of size `K`) on `[0, N)`
and no value repeats at distance `≥ g > 0`, then `N ≤ K * g`. -/
theorem far_repeat {α : Type*} [DecidableEq α] (S : Finset α) (e : ℕ → α) {N g : ℕ}
    (hg : 0 < g) (hS : ∀ t < N, e t ∈ S)
    (hno : ∀ t t', t + g ≤ t' → t' < N → e t ≠ e t') : N ≤ S.card * g := by
  classical
  -- the samples `0, g, 2g, …` below `N` have pairwise different values
  set n := (N + g - 1) / g with hn
  have hinj : Set.InjOn (fun i => e (i * g)) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    have hi' : i * g < N := by
      have : i + 1 ≤ n := hi
      have := Nat.mul_le_mul_right g this
      have h2 : n * g ≤ N + g - 1 := Nat.div_mul_le_self _ _
      rw [add_mul, one_mul] at this; omega
    have hj' : j * g < N := by
      have : j + 1 ≤ n := hj
      have := Nat.mul_le_mul_right g this
      have h2 : n * g ≤ N + g - 1 := Nat.div_mul_le_self _ _
      rw [add_mul, one_mul] at this; omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hno (i * g) (j * g) (by nlinarith) hj' hij
    · exact hno (j * g) (i * g) (by nlinarith) hi' hij.symm
  have hcard : (Finset.range n).card ≤ S.card :=
    Finset.card_le_card_of_injOn _ (fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      apply hS
      have : i + 1 ≤ n := hi
      have := Nat.mul_le_mul_right g this
      have h2 : n * g ≤ N + g - 1 := Nat.div_mul_le_self _ _
      rw [add_mul, one_mul] at this; omega) hinj
  rw [Finset.card_range] at hcard
  have : N ≤ n * g := by
    have := Nat.div_add_mod (N + g - 1) g
    have hm := Nat.mod_lt (N + g - 1) hg
    rw [hn]
    have : N + g - 1 < g * ((N + g - 1) / g) + g := by omega
    rw [mul_comm] at this
    omega
  exact this.trans (Nat.mul_le_mul_right g hcard)

/-- **Discrete intermediate values.**  A walk with steps of size at most one that is `≥ ℓ` at `t₁`
and `≤ u` at `t₂ ≥ t₁`, with `ℓ ≤ u`, lies in `[ℓ, u]` at some time of `[t₁, t₂]`. -/
theorem walk_ivt_fwd (e : ℕ → ℤ) (hstep : ∀ t, |e (t + 1) - e t| ≤ 1) {ℓ u : ℤ} (hlu : ℓ ≤ u)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h1 : ℓ ≤ e t₁) (h2 : e t₂ ≤ u) :
    ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ ℓ ≤ e t ∧ e t ≤ u := by
  induction t₂, h12 using Nat.le_induction with
  | base => exact ⟨t₁, le_rfl, le_rfl, h1, h2⟩
  | succ t₂ h12 ih =>
    by_cases hu : e t₂ ≤ u
    · obtain ⟨t, ht1, ht2, h3, h4⟩ := ih hu
      exact ⟨t, ht1, by omega, h3, h4⟩
    · have := hstep t₂
      rw [abs_le] at this
      refine ⟨t₂ + 1, by omega, le_rfl, by omega, h2⟩

/-- The same with the roles of the two times exchanged. -/
theorem walk_ivt_bwd (e : ℕ → ℤ) (hstep : ∀ t, |e (t + 1) - e t| ≤ 1) {ℓ u : ℤ} (hlu : ℓ ≤ u)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h1 : e t₁ ≤ u) (h2 : ℓ ≤ e t₂) :
    ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ ℓ ≤ e t ∧ e t ≤ u := by
  obtain ⟨t, h3, h4, h5, h6⟩ := walk_ivt_fwd (fun t => -e t)
    (fun t => by have := hstep t; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2])
    (ℓ := -u) (u := -ℓ) (by linarith) h12 (by show -u ≤ -e t₁; linarith)
    (by show -e t₂ ≤ -ℓ; linarith)
  have h5' : -u ≤ -e t := h5
  have h6' : -e t ≤ -ℓ := h6
  exact ⟨t, h3, h4, by linarith, by linarith⟩

/-- **Discrete intermediate values**, in any order of the two times. -/
theorem walk_ivt (e : ℕ → ℤ) (hstep : ∀ t, |e (t + 1) - e t| ≤ 1) {ℓ u : ℤ} (hlu : ℓ ≤ u)
    {t₁ t₂ : ℕ} (h1 : ℓ ≤ e t₁) (h2 : e t₂ ≤ u) :
    ∃ t, min t₁ t₂ ≤ t ∧ t ≤ max t₁ t₂ ∧ ℓ ≤ e t ∧ e t ≤ u := by
  rcases le_total t₁ t₂ with h | h
  · obtain ⟨t, h3, h4, h5, h6⟩ := walk_ivt_fwd e hstep hlu h h1 h2
    exact ⟨t, by rw [min_eq_left h]; exact h3, by rw [max_eq_right h]; exact h4, h5, h6⟩
  · obtain ⟨t, h3, h4, h5, h6⟩ := walk_ivt_bwd e hstep hlu h h2 h1
    exact ⟨t, by rw [min_eq_right h]; exact h3, by rw [max_eq_left h]; exact h4, h5, h6⟩

/-- **The 1D walk lemma.**  Let a family of lower bounds `ℓ i` and upper bounds `u j` satisfy
`ℓ i ≤ u j`.  If on a window `[a, b]` every lower bound holds at some time and every upper bound
holds at some time, then at some time of the window all of them hold at once (the walk is *live*
there), provided at least one bound of each kind exists. -/
theorem walk_hits_window (e : ℕ → ℤ) (hstep : ∀ t, |e (t + 1) - e t| ≤ 1) {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (ℓ : ι → ℤ) (u : κ → ℤ)
    (hlu : ∀ i j, ℓ i ≤ u j) {a b : ℕ}
    (hlo : ∀ i, ∃ t, a ≤ t ∧ t ≤ b ∧ ℓ i ≤ e t) (hup : ∀ j, ∃ t, a ≤ t ∧ t ≤ b ∧ e t ≤ u j) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ (∀ i, ℓ i ≤ e t) ∧ ∀ j, e t ≤ u j := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ ℓ Finset.univ_nonempty
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  obtain ⟨t₁, h1a, h1b, h1⟩ := hlo i₀
  obtain ⟨t₂, h2a, h2b, h2⟩ := hup j₀
  obtain ⟨t, h3, h4, h5, h6⟩ := walk_ivt e hstep (hlu i₀ j₀) h1 h2
  refine ⟨t, le_trans (le_min h1a h2a) h3, le_trans h4 (max_le h1b h2b), fun i => ?_, fun j => ?_⟩
  · exact le_trans (hi₀ i (Finset.mem_univ _)) h5
  · exact le_trans h6 (hj₀ j (Finset.mem_univ _))

end MX
