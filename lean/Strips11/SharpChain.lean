/-
  **THE SHARP CHAIN BOUND ON A CLOSED TRACK** (addendum 261, formalised).

  `Strips11.M7Profile.length_le_of_wcnt_le` bounds every `wcnt π u` uniformly by
  `c + (n - 1)` and then sums, giving `π.length <= n * (c + n - 1)`.  That loses a
  factor of 2 in the second term, because the chain inequality is *positional*:

      wcnt π u  <=  wcnt π u₀ + k_u ,    k_u := the number of `succ`-steps from u to u₀,

  and on the n-cycle `{k_u : u} = {0, 1, ..., n-1}` exactly, so `Σ_u k_u = n(n-1)/2` and

      π.length  <=  n * c + n * (n - 1) / 2 .

  At `c = 2` this is `n(n+3)/2` (`length_le_sharp_two`), which is exactly `flipT`'s
  computed law.  It is ATTAINED, in the strongest available sense, at `n = 4, 6, 8`: the
  certified closed tracks `Closed14`, `M8Ring.N6`, `M8Ring.N8` have `minLen = 14, 27, 44`,
  their shortest plans DO write a position exactly twice, and §6 re-derives
  `minLen = n(n+3)/2` through `minLen_le_sharp_of_exists_two` itself — so at those `n` the
  constant is the class maximum and no smaller one can hold.  Their write profiles are
  exactly the bound's own staircase `2 + k_u` at every position (§6.1), i.e. the chain
  inequality is an equality position by position.  At `c = 1` the constant is `n(n+1)/2`
  (`length_le_sharp_one`), the one owed by `TOGGLE-1`; at `c = 0` it is `n(n-1)/2`
  (`length_le_sharp_zero`), the `CHIP-CYCLE` shape.

  Nothing here adds a hypothesis: the improvement is free, and `sharp_implies_old` below
  machine-checks that the new bound IMPLIES the old one at every `(n, c)`.

  PROVENANCE.  Addendum 261 recorded the observation and a proof plan but not the Lean.
  This file is that Lean, plus the wiring into `ChainAny`'s existential form, plus the
  attainment statement.  Correction to the record, checked here: addendum 261 cites
  `FlipTrack.flipT_minLen_exact` as machine-checked; that declaration does NOT exist in the
  tree (only a docstring target of that name in `FlipTrack.lean`; `#check` fails), so
  attainment is established here from `Closed14`/`M8Ring.N6`/`M8Ring.N8` instead — see the
  note above `sharp_two_attained`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainAny
import Strips11.ChainProfile
import Strips11.C1Refute
import Strips11.Closed14
import Strips11.M2Delta
import Strips11.RingMax

set_option maxHeartbeats 1000000

namespace Strips11

namespace M7Sharp

open M8Ring

variable {n : ℕ}

/-! ### §1  The step count `k_u` from `u` forward to `u₀` -/

/-- **The number of `succ`-steps from `u` to `u₀`**, as an explicit natural number: the
modular distance `(u₀ - u) mod n`.  `u₀` is an explicit argument (it has to be: `stepsTo u₀`
is a function of `u`, whereas a partially applied `stepsTo u` would not be a number). -/
def stepsTo (u₀ u : Fin n) : ℕ := (u₀.val + n - u.val) % n

/-- The step count is below `n`. -/
theorem stepsTo_lt (u₀ u : Fin n) : stepsTo u₀ u < n :=
  Nat.mod_lt _ (by have := u.isLt; omega)

/-- The step count is at most `n - 1` (the hypothesis shape of `exists_iterate_eq`). -/
theorem stepsTo_le (u₀ u : Fin n) : stepsTo u₀ u ≤ n - 1 := by
  have := stepsTo_lt u₀ u
  omega

/-- **The defining property**: `stepsTo u₀ u` successor steps from `u` land exactly on `u₀`. -/
theorem stepsTo_iterate (hn : 1 ≤ n) (u₀ u : Fin n) :
    (M7Profile.succ^[stepsTo u₀ u]) u = u₀ := by
  refine Fin.ext ?_
  rw [M7Profile.succ_iterate_val]
  exact M7Profile.mod_add_dist hn u u₀

/-- **The step count is injective in its second argument** — that is what makes
`u ↦ stepsTo u₀ u` a bijection of `Fin n` onto `{0, ..., n-1}`. -/
theorem stepsTo_inj (hn : 1 ≤ n) {u₀ u v : Fin n} (h : stepsTo u₀ u = stepsTo u₀ v) : u = v := by
  have hsinj : Function.Injective (M7Profile.succ (n := n)) :=
    fun a b hab => M7Profile.succ_inj hab
  have hinj : Function.Injective (M7Profile.succ (n := n)^[stepsTo u₀ u]) :=
    hsinj.iterate _
  refine hinj ?_
  rw [stepsTo_iterate hn u₀ u, h, stepsTo_iterate hn u₀ v]

/-- **`Σ_u k_u = n(n-1)/2`**: the step counts are a bijection onto `{0, ..., n-1}`, so they
sum to the triangular number — this is the whole content of the sharpening. -/
theorem sum_stepsTo (hn : 1 ≤ n) (u₀ : Fin n) :
    ∑ u : Fin n, stepsTo u₀ u = n * (n - 1) / 2 := by
  classical
  set K : Finset ℕ := (Finset.univ : Finset (Fin n)).image (fun u => stepsTo u₀ u) with hK
  have hsub : K ⊆ Finset.range n := by
    intro i hi
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (stepsTo_lt u₀ u)
  have hcard : K.card = n := by
    rw [hK, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact stepsTo_inj hn hab
  have himg : K = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard]
    simp
  have hsum : ∑ i ∈ K, i = ∑ u : Fin n, stepsTo u₀ u :=
    Finset.sum_image (fun a _ b _ hab => stepsTo_inj hn hab)
  rw [← hsum, himg, Finset.sum_range_id]

/-! ### §2  The sharp per-position inequality and the sharp chain bound -/

/-- **The sharp per-position inequality**: the chain gives each position its OWN budget,
`wcnt u <= wcnt u₀ + (steps from u to u₀)`, not the uniform `c + (n-1)`. -/
theorem wcnt_le_add_stepsTo (hn : 1 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (u₀ u : Fin n) :
    M7Profile.wcnt π u ≤ M7Profile.wcnt π u₀ + stepsTo u₀ u := by
  have h := M7Profile.wcnt_iterate hchain u (stepsTo u₀ u)
  rwa [stepsTo_iterate hn u₀ u] at h

/-- The length of a plan is the sum of its per-position write counts, in `M7Profile`'s
`writesB`-filter form (the `ChainProfile` proof, restated for reuse). -/
theorem length_eq_sum_wcnt (π : List (Action (Fin n))) :
    π.length = ∑ u : Fin n, M7Profile.wcnt π u := by
  rw [← sum_countP_writesB π]
  exact Finset.sum_congr rfl (fun u _ => by
    rw [M7Profile.wcnt, List.countP_eq_length_filter])

/-! ### §2b  The `M2Delta` bridge (addendum 261's gotcha 3)

`M7Profile.wcnt` is a `writesB` filter and `M2Delta.wcnt` a `decide` filter.  Addendum 261
prescribes summing with `M2Delta.sum_wcnt`; these two lemmas make the two summations
interchangeable, so the sum identity used by `length_le_sharp` is the SAME one the tree
already had (`sum_countP_writesB` = `M2Delta.sum_wcnt`), not a private re-derivation. -/

/-- `M7Profile.wcnt` and `M2Delta.wcnt` count the same steps. -/
theorem wcnt_eq_M2 (π : List (Action (Fin n))) (v : Fin n) :
    M7Profile.wcnt π v = M2Delta.wcnt π v := by
  unfold M7Profile.wcnt M2Delta.wcnt
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_congr ?_
  intro a _
  by_cases h : a.eff.var = v <;> simp [writesB, h]

/-- The length is the sum of `M2Delta.wcnt` (`M2Delta.sum_wcnt`, restated). -/
theorem length_eq_sum_wcnt_M2 (π : List (Action (Fin n))) :
    π.length = ∑ v : Fin n, M2Delta.wcnt π v :=
  (M2Delta.sum_wcnt π).symm

/-- **The two summations agree** — the check that `length_eq_sum_wcnt` is `M2Delta.sum_wcnt`
in the `writesB` presentation. -/
theorem sum_wcnt_agree (π : List (Action (Fin n))) :
    (∑ u : Fin n, M7Profile.wcnt π u) = ∑ v : Fin n, M2Delta.wcnt π v :=
  Finset.sum_congr rfl (fun v _ => wcnt_eq_M2 π v)

/-- **THE SHARP CHAIN BOUND.**  If a plan on a closed track satisfies the per-position chain
`wcnt u <= wcnt (succ u) + 1` and writes some position `u₀` at most `c` times, then

    π.length  <=  n * c + n * (n - 1) / 2 .

The `ChainProfile` bound is `n * (c + n - 1)`: this improves the second term by a factor of
2, because `Σ_u (steps from u to u₀) = n(n-1)/2` and not `n(n-1)`. -/
theorem length_le_sharp (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (c : ℕ) (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * c + n * (n - 1) / 2 := by
  have hb : ∀ u : Fin n, M7Profile.wcnt π u ≤ c + stepsTo u₀ u := by
    intro u
    have h := wcnt_le_add_stepsTo (by omega : 1 ≤ n) hchain u₀ u
    omega
  rw [length_eq_sum_wcnt]
  calc ∑ u : Fin n, M7Profile.wcnt π u
      ≤ ∑ u : Fin n, (c + stepsTo u₀ u) := Finset.sum_le_sum (fun u _ => hb u)
    _ = n * c + ∑ u : Fin n, stepsTo u₀ u := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    _ = n * c + n * (n - 1) / 2 := by rw [sum_stepsTo (by omega : 1 ≤ n) u₀]

/-- **The sharp bound implies the old one**: `n*c + n(n-1)/2 <= n*(c + (n-1))`.  The
mechanical check that `length_le_sharp` is a strengthening and not a re-labelling of
`M7Profile.length_le_of_wcnt_le` (whose conclusion is the last line here). -/
theorem sharp_implies_old (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (c : ℕ) (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * (c + (n - 1)) := by
  have h := length_le_sharp hn hchain c u₀ hu₀
  have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
  have h3 : n * c + n * (n - 1) / 2 ≤ n * (c + (n - 1)) := by
    rw [Nat.mul_add]
    omega
  omega

/-- **The sharp bound at a NAMED position, with no cheapness hypothesis at all**: for every
position `u₀`,

    π.length  <=  n * wcnt π u₀ + n(n-1)/2 .

This is the cleanest form of the sharpening: choosing `u₀` at the minimum gives the bound in
terms of `min_v wcnt π v`, and choosing `u₀` with `wcnt π u₀ <= c` gives `length_le_sharp`.
No hypothesis is left over — `c := wcnt π u₀` needs no cheapness at all. -/
theorem length_le_sharp_at (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (u₀ : Fin n) :
    π.length ≤ n * M7Profile.wcnt π u₀ + n * (n - 1) / 2 :=
  length_le_sharp hn hchain _ u₀ le_rfl

/-- **The `minLen` form of `length_le_sharp_at`** for a shortest plan of a closed track: the
class bound in terms of ONE position's write count, no `c`. -/
theorem minLen_le_sharp_at {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (u₀ : Fin n) :
    Witness.minLen T ≤ n * M7Profile.wcnt π u₀ + n * (n - 1) / 2 := by
  rw [← hlen]
  exact length_le_sharp_at hn (M6Any.chain_of_shortest hn hT hsol hlen) u₀

/-! ### §3  The closed forms: `n(n+3)/2` at `c = 2`, `n(n+1)/2` at `c = 1`

The bound `length_le_sharp` keeps the `/2` where the record states it.  These lemmas convert
it to the constants the campaign quotes; §7 checks them against their values. -/

/-- `(m(m-1)/2) * 2 = m(m-1)`: the triangular number is exact, no truncation. -/
theorem half_mul_two (m : ℕ) : m * (m - 1) / 2 * 2 = m * (m - 1) := by
  rw [← Finset.sum_range_id m, Finset.sum_range_id_mul_two]

/-- `m(m-1) + 4m = m(m+3)` — the doubling bookkeeping at `c = 2`. -/
theorem arith_two_key (m : ℕ) : m * (m - 1) + 4 * m = m * (m + 3) := by
  cases m with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one]; ring

/-- `m(m-1) + 2m = m(m+1)` — the doubling bookkeeping at `c = 1`. -/
theorem arith_one_key (m : ℕ) : m * (m - 1) + 2 * m = m * (m + 1) := by
  cases m with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one]; ring

/-- `(n*2 + n(n-1)/2) * 2 = n(n+3)`: the sharp `c = 2` bound, doubled (division-free). -/
theorem arith_two_doubled (m : ℕ) : (m * 2 + m * (m - 1) / 2) * 2 = m * (m + 3) := by
  rw [Nat.add_mul, half_mul_two]
  have h : m * 2 * 2 = 4 * m := by ring
  rw [h, Nat.add_comm (4 * m) (m * (m - 1))]
  exact arith_two_key m

/-- `(n*1 + n(n-1)/2) * 2 = n(n+1)`: the sharp `c = 1` bound, doubled. -/
theorem arith_one_doubled (m : ℕ) : (m * 1 + m * (m - 1) / 2) * 2 = m * (m + 1) := by
  rw [Nat.add_mul, half_mul_two, Nat.mul_one]
  have h : m * 2 = 2 * m := Nat.mul_comm m 2
  rw [h, Nat.add_comm (2 * m) (m * (m - 1))]
  exact arith_one_key m

/-- **The record's `c = 2` constant**: `n*2 + n(n-1)/2 = n(n+3)/2`, for EVERY `n`. -/
theorem arith_two_form (m : ℕ) : m * 2 + m * (m - 1) / 2 = m * (m + 3) / 2 :=
  Nat.eq_div_of_mul_eq_left (c := 2) (by decide) (arith_two_doubled m)

/-- **The record's `c = 1` constant**: `n*1 + n(n-1)/2 = n(n+1)/2`, for EVERY `n`. -/
theorem arith_one_form (m : ℕ) : m * 1 + m * (m - 1) / 2 = m * (m + 1) / 2 :=
  Nat.eq_div_of_mul_eq_left (c := 2) (by decide) (arith_one_doubled m)

/-! ### §4  `c = 2`, `c = 1` and `c = 0` instances of the sharp chain bound -/

/-- **Sharp chain bound, `c = 2`**: `π.length <= n(n+3)/2` (the `flipT` law). -/
theorem length_le_sharp_two (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ 2) :
    π.length ≤ n * (n + 3) / 2 := by
  have h := length_le_sharp hn hchain 2 u₀ hu₀
  rwa [arith_two_form] at h

/-- **Sharp chain bound, `c = 1`**: `π.length <= n(n+1)/2`.  This is the constant owed by
`TOGGLE-1` (a shortest plan of the all-bijective closed track with one position written at
most once). -/
theorem length_le_sharp_one (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ 1) :
    π.length ≤ n * (n + 1) / 2 := by
  have h := length_le_sharp hn hchain 1 u₀ hu₀
  rwa [arith_one_form] at h

/-- **Sharp chain bound, `c = 0`**: the `CHIP-CYCLE` shape, `π.length <= n(n-1)/2`. -/
theorem length_le_sharp_zero (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1)
    (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ 0) :
    π.length ≤ n * (n - 1) / 2 := by
  have h := length_le_sharp hn hchain 0 u₀ hu₀
  simpa using h

/-! ### §5  Wiring the sharp bound into `ChainAny`'s existential (`minLen`) form

`ChainAny` shows the chain hypothesis needs only ONE shortest plan
(`M6Any.chain_of_shortest`), so the sharp bound is available in exactly the same existential
shape as the old one, with the constant improved.  `c2` (every shortest plan) is stronger
than needed; the existential form is what these corollaries consume. -/

/-- **The sharp bound for a shortest plan with a cheap position.** -/
theorem length_le_sharp_of_shortest_cheap {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (c : ℕ) (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * c + n * (n - 1) / 2 :=
  length_le_sharp hn (M6Any.chain_of_shortest hn hT hsol hlen) c u₀ hu₀

/-- **The sharp class bound from an existential cheap position.** -/
theorem minLen_le_sharp_of_exists_cheap {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (c : ℕ)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ c) :
    Witness.minLen T ≤ n * c + n * (n - 1) / 2 := by
  obtain ⟨π, hsol, hlen, u₀, hu₀⟩ := h
  rw [← hlen]
  exact length_le_sharp_of_shortest_cheap hn hT hsol hlen c u₀ hu₀

/-- **`c = 2`, existential form: `minLen T <= n(n+3)/2`** — the sharpening of
`M6Any.minLen_le_n_mul_succ_of_exists_two`, which gives `n(n+1)`. -/
theorem minLen_le_sharp_of_exists_two {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 2) :
    Witness.minLen T ≤ n * (n + 3) / 2 := by
  have h1 := minLen_le_sharp_of_exists_cheap hn hT 2 h
  rwa [arith_two_form] at h1

/-- **`c = 2`, universal form (`c2`): the whole-class bound `n(n+3)/2`.** -/
theorem minLen_le_sharp_of_all_two {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable)
    (h : ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 2) :
    Witness.minLen T ≤ n * (n + 3) / 2 := by
  obtain ⟨π, hsolπ, hlen⟩ := Witness.minLen_spec hsol
  exact minLen_le_sharp_of_exists_two hn hT ⟨π, hsolπ, hlen, h π hsolπ hlen⟩

/-- **`c = 1`, existential form: `minLen T <= n(n+1)/2`** — the constant owed by `TOGGLE-1`:
a shortest plan of the all-bijective closed track with ONE position written at most once. -/
theorem minLen_le_sharp_of_exists_one {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 1) :
    Witness.minLen T ≤ n * (n + 1) / 2 := by
  have h1 := minLen_le_sharp_of_exists_cheap hn hT 1 h
  rwa [arith_one_form] at h1

/-- **`c = 1`, universal form.** -/
theorem minLen_le_sharp_of_all_one {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable)
    (h : ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 1) :
    Witness.minLen T ≤ n * (n + 1) / 2 := by
  obtain ⟨π, hsolπ, hlen⟩ := Witness.minLen_spec hsol
  exact minLen_le_sharp_of_exists_one hn hT ⟨π, hsolπ, hlen, h π hsolπ hlen⟩

/-- **`c = 0`, existential form: `minLen T <= n(n-1)/2`** — the `CHIP-CYCLE` shape
(`ChipCycle`: some site is never used). -/
theorem minLen_le_sharp_of_exists_zero {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 0) :
    Witness.minLen T ≤ n * (n - 1) / 2 := by
  have h1 := minLen_le_sharp_of_exists_cheap hn hT 0 h
  simpa using h1

/-! ### §6  The sharp `c = 2` constant is ATTAINED — and the extremal profile IS the staircase

The three certified closed tracks below have `minLen` exactly `n(n+3)/2` at `n = 4, 6, 8`, and
the shortest plan exhibited by `Closed14` / `M8Ring.N6` / `M8Ring.N8` has a position written
exactly TWICE.  So the hypothesis of `minLen_le_sharp_of_exists_two` is *satisfied* on these
instances, its conclusion `minLen <= n(n+3)/2` meets the certified optimum with EQUALITY, and
nothing below `n(n+3)/2` can be true of the class at those `n`.

More than that: the profiles of those three plans are exactly the chain bound's own
staircase `2 + k_u` at EVERY position (§6.1), i.e. the chain inequality is an equality
position by position.  That is the strongest form of sharpness available for this argument —
the accounting is not merely an upper bound, it is the exact profile structure of the class
maximum.

RECORD CORRECTION.  Addendum 261 justifies "attained" by citing
`FlipTrack.flipT_minLen_exact`.  That declaration is NOT in `lean/Strips11`: the occurrence
at `FlipTrack.lean:16` is a docstring target, and `#check @Strips11.M12Flip.flipT_minLen_exact`
fails with "unknown identifier", so `flipT`'s exact value is COMPUTATION only (the record's
own addendum 249/250 wording).  Attainment is therefore taken from the `decide`-certified
families `Closed14` (n = 4) and `M8Ring.N6` (n = 6), `M8Ring.N8` (n = 8). -/

/-! #### §6.1  The extremal profiles: `wcnt u = 2 + k_u` at every position (COMPUTATION) -/

/-- COMPUTATION (`decide`): the 14-step shortest plan of `Closed14` has profile `[4,3,2,5]`
and this is exactly `2 + k_u` with `u₀ = 2` — the staircase of the sharp bound. -/
theorem profile_four :
    ∀ u : Fin 4, M7Profile.wcnt Closed14.plan u = 2 + stepsTo (⟨2, by decide⟩ : Fin 4) u := by
  decide

/-- COMPUTATION (`decide`): the 27-step shortest plan of `M8Ring.N6` has profile
`[7,6,5,4,3,2] = 2 + k_u` with `u₀ = 5`. -/
theorem profile_six :
    ∀ u : Fin 6, M7Profile.wcnt M8Ring.N6.plan u = 2 + stepsTo (⟨5, by decide⟩ : Fin 6) u := by
  decide

/-- COMPUTATION (`decide`): the 44-step shortest plan of `M8Ring.N8` has profile
`[8,7,6,5,4,3,2,9] = 2 + k_u` with `u₀ = 6`. -/
theorem profile_eight :
    ∀ u : Fin 8, M7Profile.wcnt M8Ring.N8.plan u = 2 + stepsTo (⟨6, by decide⟩ : Fin 8) u := by
  decide

/-! #### §6.2  The bound is exact at `n = 4, 6, 8` -/

/-- **`n = 4`: `minLen = 4(4+3)/2` derived THROUGH the sharp `c = 2` bound.**  The
existential cheap-position hypothesis is discharged by `Closed14.plan` (`wcnt 2 = 2`), the
upper side by `minLen_le_sharp_of_exists_two`, the lower side by `Closed14.T_minLen`. -/
theorem minLen_eq_sharp_two_four : Witness.minLen Closed14.T = 4 * (4 + 3) / 2 := by
  refine le_antisymm ?_ ?_
  · refine minLen_le_sharp_of_exists_two (by decide) Closed14.closedTrack ?_
    exact ⟨Closed14.plan, Closed14.plan_solves,
      by rw [Closed14.plan_len, Closed14.T_minLen], ⟨⟨2, by decide⟩, by decide⟩⟩
  · rw [Closed14.T_minLen]

/-- **`n = 6`: `minLen = 6(6+3)/2` derived through the sharp `c = 2` bound** (`wcnt 5 = 2`). -/
theorem minLen_eq_sharp_two_six : Witness.minLen M8Ring.N6.T = 6 * (6 + 3) / 2 := by
  refine le_antisymm ?_ ?_
  · refine minLen_le_sharp_of_exists_two (by decide) M8Ring.N6.closedTrack_T ?_
    exact ⟨M8Ring.N6.plan, M8Ring.N6.plan_solves,
      by rw [M8Ring.N6.plan_len, M8Ring.N6.T_minLen], ⟨⟨5, by decide⟩, by decide⟩⟩
  · rw [M8Ring.N6.T_minLen]

/-- **`n = 8`: `minLen = 8(8+3)/2` derived through the sharp `c = 2` bound** (`wcnt 6 = 2`). -/
theorem minLen_eq_sharp_two_eight : Witness.minLen M8Ring.N8.T = 8 * (8 + 3) / 2 := by
  refine le_antisymm ?_ ?_
  · refine minLen_le_sharp_of_exists_two (by decide) M8Ring.N8.closedTrack_T ?_
    exact ⟨M8Ring.N8.plan, M8Ring.N8.plan_solves,
      by rw [M8Ring.N8.plan_len, M8Ring.N8.T_minLen], ⟨⟨6, by decide⟩, by decide⟩⟩
  · rw [M8Ring.N8.T_minLen]

/-- **Sharpness at `n = 4, 6, 8`**: closed tracks whose `minLen` equals `n(n+3)/2` exactly,
each value obtained through `minLen_le_sharp_of_exists_two` (§6.2). -/
theorem sharp_two_attained :
    (∃ T : Task (Fin 4), ClosedTrack T ∧ Witness.minLen T = 4 * (4 + 3) / 2) ∧
    (∃ T : Task (Fin 6), ClosedTrack T ∧ Witness.minLen T = 6 * (6 + 3) / 2) ∧
    (∃ T : Task (Fin 8), ClosedTrack T ∧ Witness.minLen T = 8 * (8 + 3) / 2) :=
  ⟨⟨Closed14.T, Closed14.closedTrack, minLen_eq_sharp_two_four⟩,
   ⟨M8Ring.N6.T, M8Ring.N6.closedTrack_T, minLen_eq_sharp_two_six⟩,
   ⟨M8Ring.N8.T, M8Ring.N8.closedTrack_T, minLen_eq_sharp_two_eight⟩⟩

/-- The certified exact optima as the record's table states them: `14, 27, 44` at `n = 4, 6, 8`
(exactly `n(n+3)/2`) and, at the odd `n = 5, 7`, `19 = 5·8/2 − 1` and `34 = 7·10/2 − 1` — the
record's parity correction `n(n+3)/2 − 1` at odd `n`, which lies BELOW the `c = 2` bound as it
must. -/
theorem certified_values :
    Witness.minLen Closed14.T = 4 * (4 + 3) / 2 ∧
      Witness.minLen M8Ring.N6.T = 6 * (6 + 3) / 2 ∧
      Witness.minLen M8Ring.N8.T = 8 * (8 + 3) / 2 ∧
      Witness.minLen M8Ring.N5.T = 5 * (5 + 3) / 2 - 1 ∧
      Witness.minLen M8Ring.N7.T = 7 * (7 + 3) / 2 - 1 :=
  ⟨minLen_eq_sharp_two_four, minLen_eq_sharp_two_six, minLen_eq_sharp_two_eight,
    M8Ring.N5.T_minLen, M8Ring.N7.T_minLen⟩

/-! #### §6.3  The existential `c = 1` form FAILS on the general class (a USE of the bound)

`C1Refute.c1_false` refutes the UNIVERSAL `c = 1` statement by exhibiting one shortest plan all
of whose positions are written at least twice.  The sharp `c = 1` bound turns that into the
stronger statement that NO shortest plan of that task has a position written at most once:
if one had, `minLen ≤ 4·5/2 = 10`, but `minLen = 14`.  So `c = 2` is genuinely needed on the
general `ClosedTrack` class, and `c1_false` cannot be repaired by passing to the existential
form.  (This does NOT touch `TOGGLE-1`, which is a claim about the ALL-BIJECTIVE class; that
task's edges are copies and a gate, not bijections.) -/

/-- **The existential `c = 1` hypothesis is false on `C1Refute.T`**, derived from the sharp
`c = 1` bound `n(n+1)/2 = 10 < 14 = minLen`. -/
theorem exists_one_false :
    ¬ (∃ π : List (Action (Fin 4)), C1Refute.T.Solves π ∧
        π.length = Witness.minLen C1Refute.T ∧ ∃ u₀ : Fin 4, M7Profile.wcnt π u₀ ≤ 1) := by
  rintro ⟨π, hsol, hlen, u₀, hu₀⟩
  have h := minLen_le_sharp_of_exists_one (n := 4) (by decide) C1Refute.closedTrack_T
    ⟨π, hsol, hlen, u₀, hu₀⟩
  rw [C1Refute.T_minLen] at h
  omega

/-- The same in the `c = 2` shape: every shortest plan of that task DOES write some position at
most twice (`C1Refute.plan_wcnt_two`), so the instance sits exactly ON the `c = 2` boundary —
`c = 2` is attained there and `c = 1` is not. -/
theorem on_the_c2_boundary :
    (∃ u₀ : Fin 4, M7Profile.wcnt C1Refute.plan u₀ ≤ 2) ∧
      ¬ (∃ u₀ : Fin 4, M7Profile.wcnt C1Refute.plan u₀ ≤ 1) := by
  refine ⟨C1Refute.plan_wcnt_two, ?_⟩
  rintro ⟨u₀, hu₀⟩
  exact exists_one_false ⟨C1Refute.plan, C1Refute.plan_solves, C1Refute.plan_shortest,
    u₀, hu₀⟩

/-! ### §7  Value checks (COMPUTATION, `decide`) -/

/-- The closed forms checked against their VALUES — every `m < 13`, not a sample: the two
constants of §3 against the divided form of §2, and the sharp/old comparison.  The general
statements are `arith_two_form`, `arith_one_form`, `sharp_implies_old`; this is the
independent table. -/
theorem closed_forms_table :
    ∀ m ∈ Finset.range 13,
      (m * 2 + m * (m - 1) / 2 = m * (m + 3) / 2 ∧
       m * 1 + m * (m - 1) / 2 = m * (m + 1) / 2 ∧
       m * 0 + m * (m - 1) / 2 = m * (m - 1) / 2 ∧
       m * (m - 1) / 2 ≤ m * (m - 1)) := by
  decide

/-- COMPUTATION (`decide`): `sum_stepsTo` evaluated from the DEFINITION
`stepsTo u₀ u = (u₀ + n - u) % n` at `n = 3` — the modular arithmetic, not the `Finset`
identity, so this is an independent check of the bijection claim. -/
theorem stepsTo_check_three : ∀ u₀ : Fin 3, (∑ u : Fin 3, stepsTo u₀ u) = 3 * (3 - 1) / 2 := by
  decide

/-- COMPUTATION (`decide`), `n = 4`. -/
theorem stepsTo_check_four : ∀ u₀ : Fin 4, (∑ u : Fin 4, stepsTo u₀ u) = 4 * (4 - 1) / 2 := by
  decide

/-- COMPUTATION (`decide`), `n = 5`. -/
theorem stepsTo_check_five : ∀ u₀ : Fin 5, (∑ u : Fin 5, stepsTo u₀ u) = 5 * (5 - 1) / 2 := by
  decide

/-- COMPUTATION (`decide`), `n = 6`. -/
theorem stepsTo_check_six : ∀ u₀ : Fin 6, (∑ u : Fin 6, stepsTo u₀ u) = 6 * (6 - 1) / 2 := by
  decide

/-- COMPUTATION (`decide`), `n = 7`. -/
theorem stepsTo_check_seven : ∀ u₀ : Fin 7, (∑ u : Fin 7, stepsTo u₀ u) = 7 * (7 - 1) / 2 := by
  decide

/-- COMPUTATION (`decide`), `n = 8`. -/
theorem stepsTo_check_eight : ∀ u₀ : Fin 8, (∑ u : Fin 8, stepsTo u₀ u) = 8 * (8 - 1) / 2 := by
  decide

/-- The record's table of addendum 261, reproduced by evaluation: at `n = 6, 8, 10, 12` the
sharp `c = 2` constant `n(n+3)/2` against the `ChainProfile` constant `n(n+1)`. -/
theorem record_table :
    ((6 * (6 + 3) / 2, 6 * (6 + 1)) = (27, 42) ∧
     (8 * (8 + 3) / 2, 8 * (8 + 1)) = (44, 72) ∧
     (10 * (10 + 3) / 2, 10 * (10 + 1)) = (65, 110) ∧
     (12 * (12 + 3) / 2, 12 * (12 + 1)) = (90, 156)) := by
  decide

end M7Sharp

end Strips11

/-! ### Audit -/

-- Part 2: kernel signatures of the headline theorems
#check @Strips11.M7Sharp.length_le_sharp
#check @Strips11.M7Sharp.length_le_sharp_at
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_two
#check @Strips11.M7Sharp.minLen_le_sharp_of_all_two
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_one
#check @Strips11.M7Sharp.minLen_le_sharp_of_exists_zero
#check @Strips11.M7Sharp.sharp_two_attained

#print axioms Strips11.M7Sharp.stepsTo_iterate
#print axioms Strips11.M7Sharp.stepsTo_inj
#print axioms Strips11.M7Sharp.sum_stepsTo
#print axioms Strips11.M7Sharp.wcnt_le_add_stepsTo
#print axioms Strips11.M7Sharp.length_eq_sum_wcnt
#print axioms Strips11.M7Sharp.wcnt_eq_M2
#print axioms Strips11.M7Sharp.length_eq_sum_wcnt_M2
#print axioms Strips11.M7Sharp.sum_wcnt_agree
#print axioms Strips11.M7Sharp.length_le_sharp
#print axioms Strips11.M7Sharp.length_le_sharp_at
#print axioms Strips11.M7Sharp.minLen_le_sharp_at
#print axioms Strips11.M7Sharp.sharp_implies_old
#print axioms Strips11.M7Sharp.arith_two_form
#print axioms Strips11.M7Sharp.arith_one_form
#print axioms Strips11.M7Sharp.length_le_sharp_two
#print axioms Strips11.M7Sharp.length_le_sharp_one
#print axioms Strips11.M7Sharp.length_le_sharp_zero
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_cheap
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_two
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_all_two
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_one
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_all_one
#print axioms Strips11.M7Sharp.minLen_le_sharp_of_exists_zero
#print axioms Strips11.M7Sharp.profile_four
#print axioms Strips11.M7Sharp.profile_six
#print axioms Strips11.M7Sharp.profile_eight
#print axioms Strips11.M7Sharp.minLen_eq_sharp_two_four
#print axioms Strips11.M7Sharp.minLen_eq_sharp_two_six
#print axioms Strips11.M7Sharp.minLen_eq_sharp_two_eight
#print axioms Strips11.M7Sharp.exists_one_false
#print axioms Strips11.M7Sharp.on_the_c2_boundary
#print axioms Strips11.M7Sharp.sharp_two_attained
#print axioms Strips11.M7Sharp.certified_values
#print axioms Strips11.M7Sharp.stepsTo_check_three
#print axioms Strips11.M7Sharp.stepsTo_check_six
#print axioms Strips11.M7Sharp.stepsTo_check_eight
#print axioms Strips11.M7Sharp.closed_forms_table
#print axioms Strips11.M7Sharp.record_table
