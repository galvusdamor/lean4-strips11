/-
  **THE DOUBLED-PROJECTION COUNT: `#doubled <= #keys`, and `wcnt` is sandwiched.**

  (swarm smw9w3cld, member m3, direction 2: the doubled-projection count.)

  THE OBJECT.  For a plan `π` from `s` and a variable `v`, `M4Profile.projKeys v s π` is the set of
  values taken by the projection to the other `n - 1` coordinates, and every `v`-pair of the cube
  has at most two lifts, so

      |π| + 1  =  #keys  +  #doubled ,        #doubled := |π| + 1 - #keys

  is a split of the visited states into "the projection was new" and "the projection was already
  visited".  `M4Profile.wcnt_add_card_projKeys_le` says `wcnt + #keys <= |π| + 1`, i.e.
  `wcnt π v <= #doubled`, and the direction-2 question is to bound `#doubled`.

  WHAT THIS FILE SETTLES, in three machine-checked steps.

  §1-§2  THE PIGEONHOLE (new).  For `PrefInj` plans (all shortest plans, by
      `FlipProfile.prefInj_of_shortest`),

        two_mul_card_projKeys_ge : |π| + 1 <= 2 * #keys

      Proof: `i ↦ (key v (state i), (state i) v)` injects the visited states into `keys × Bool`.

  §3  THE SANDWICH (new), and it CORRECTS a natural guess.  The pigeonhole is equivalent to
      `#doubled <= #keys`, so with `M4Profile.wcnt_le_length_sub_card`,

        wcnt π v  <=  #doubled  <=  #keys  <=  |π| + 1 .

      Consequences:
        (a) `wcnt_le_card_projKeys`   `wcnt π v <= #keys`: a TRUE bound, but DOMINATED — the count
            of distinct projections is never the binding half, because the repeat count is always
            at most it.  The mirror route "bound `#keys`, conclude `wcnt`" is therefore dead.
        (b) `2 * #doubled <= |π| + 1`, i.e. `FlipProfile.two_mul_wcnt_le` with its middle term
            named: the pair bound says AT MOST HALF the projections are doubled.
        (c) `#doubled` is exactly intermediate: `wcnt <= #doubled <= (|π| + 1)/2`.  So bounding
            the doubled-projection count by `4n` is the same target as bounding `max_v wcnt`, with
            no loss above and a factor two of slack below.

  §4  THE `#keys` HALF IS INERT (proved, not asserted).  `dual_collapses_of_long`: on a plan with
      `|π| + 1 > 8n` every variable's projection is already `> 4n`-valued, so no `#keys` bound can
      yield a `c·n` profile bound with `c <= 4`.  This is (a) made quantitative.

  §5  THE TARGET, RESTATED AT THE RIGHT STRENGTH.  `max_v wcnt <= 4n` is automatic when
      `|π| + 1 <= 8n` (`profile_four_n_of_minLen`), so only plans longer than `8n - 1` matter; and
      `minLen_le_of_repeats` is the exact interface a proof must fill: a `c` bound on the doubled
      count of every variable's projection gives `minLen <= n·c` (`4n²` at `c = 4n`).

  §6-§7  CALIBRATION.  The record's extremal instances.  On `Path6` (39 steps) the route's worst
      variable is NOT the profile's worst variable: `max_v #doubled = 16` at variable `4`, while
      `max_v wcnt = 10` at variable `2` (`Path6_repeat_sharper` looks at variable `2`, where
      `#doubled = 14`).  On the record's extremal `n = 7` engine, `#doubled = wcnt = 15 = 4n - 13`
      for variable `4` in the certified shortest plan AND `#doubled >= 15` in EVERY solving plan
      (`engine7_repeats_ge`), so the reformulation costs nothing there.  `#doubled = #keys` is
      attained at `n = 2` (`N2_dual_tight`), so the pigeonhole cannot be improved.

  WHAT THIS DOES NOT DO.  It does not prove `max_v wcnt <= 4n`, and it has no class bound.  §3(c)
  says the doubled-count route is not easier than the target; §7 says it is not harder either, on
  the one family where the constant is attained.  That is a reduction of the object, and a proof
  that the mirror route cannot work — not a proof of `PolyPlans`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`; the `decide`s are
  over the concrete tasks `Path6`, `ClassMax.N2` and `M3Eng7`.
-/
import Strips11.M4Profile
import Strips11.Path6
import Strips11.ClassMax
import Strips11.M3Eng7
import Strips11.Record52

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000000

namespace Strips11
namespace M3Rep

open Strips11.Witness
open Strips11.M4Profile
open Strips11.FlipProfile

variable {n : ℕ}

/-! ### §1  The projection of a prefix state is a visited key -/

/-- **Every prefix state's key is one of the visited keys.**  (The definitional unfolding of
`projKeys`: it is the set of keys of the states `run s (π.take i)`, `0 ≤ i ≤ |π|`.) -/
theorem key_run_take_mem_projKeys (v : Fin n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)) (i : ℕ),
      key v (run s (π.take i)) ∈ projKeys v s π := by
  intro π
  induction π with
  | nil =>
      intro s i
      rw [List.take_nil]
      exact Finset.mem_singleton_self _
  | cons a t ih =>
      intro s i
      match i with
      | 0 => exact Finset.mem_insert_self _ _
      | k + 1 =>
          have htake : (a :: t).take (k + 1) = a :: t.take k := List.take_succ_cons ..
          rw [htake]
          exact Finset.mem_insert_of_mem (ih (step s a) k)

/-! ### §2  The pigeonhole: a projection has at most two lifts -/

/-- **A no-repeat plan meets a v-pair at most twice.**  Hence `|π| + 1 ≤ 2 * #keys`: the visited
states inject into `(visited keys) × Bool` by `i ↦ (key v (state i), (state i) v)`.

This is the pigeonhole half of the projection bound.  `M4Profile.wcnt_add_card_projKeys_le` is
the other half (`wcnt + #keys ≤ |π| + 1`); together they give §3. -/
theorem two_mul_card_projKeys_ge (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) : π.length + 1 ≤ 2 * (projKeys v s π).card := by
  classical
  set g : Fin (π.length + 1) → State (Fin n) × Bool :=
    fun i => (key v (run s (π.take i.val)), (run s (π.take i.val)) v) with hg
  have hmem : Set.MapsTo g ↑(Finset.univ : Finset (Fin (π.length + 1)))
      ↑(projKeys v s π ×ˢ (Finset.univ : Finset Bool)) := by
    intro i _
    exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨key_run_take_mem_projKeys v π s i.val, Finset.mem_univ _⟩)
  have hinj : (↑(Finset.univ : Finset (Fin (π.length + 1))) : Set (Fin (π.length + 1))).InjOn g := by
    intro i _ j _ hij
    have hk : key v (run s (π.take i.val)) = key v (run s (π.take j.val)) :=
      congrArg (fun p : State (Fin n) × Bool => p.1) hij
    have hv : (run s (π.take i.val)) v = (run s (π.take j.val)) v :=
      congrArg (fun p : State (Fin n) × Bool => p.2) hij
    have heq : run s (π.take i.val) = run s (π.take j.val) := by
      funext w
      by_cases hw : w = v
      · subst hw; exact hv
      · rw [← key_of_ne (v := v) (s := run s (π.take i.val)) hw,
            ← key_of_ne (v := v) (s := run s (π.take j.val)) hw, hk]
    have hi : i.val ≤ π.length := by have := i.isLt; omega
    have hj : j.val ≤ π.length := by have := j.isLt; omega
    exact Fin.ext (h i.val j.val hi hj heq)
  have hmain := Finset.card_le_card_of_injOn g hmem hinj
  have h1 : (Finset.univ : Finset (Fin (π.length + 1))).card = π.length + 1 := by simp
  have h2 : (projKeys v s π ×ˢ (Finset.univ : Finset Bool)).card
      = (projKeys v s π).card * 2 := by
    rw [Finset.card_product]
    simp
  rw [h1, h2] at hmain
  omega

/-! ### §3  The dual bound, and the exact form of the pair bound -/

/-- **The `#keys` bound.**  A no-repeat plan writes `v` at most as many times as the projection to
the other `n - 1` coordinates takes DISTINCT values.

TRUE but DOMINATED: `wcnt_le_length_sub_card` gives `wcnt π v ≤ #doubled`, and
`doubled_le_card_projKeys` below gives `#doubled ≤ #keys`, so this is never the binding half.  It is
recorded because it is what the mirror route would use, and §4 shows that route is dead. -/
theorem wcnt_le_card_projKeys (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) : M2Delta.wcnt π v ≤ (projKeys v s π).card := by
  have h1 := wcnt_add_card_projKeys_le π s v
  have h2 := two_mul_card_projKeys_ge (n := n) v h
  omega

/-- **The two halves side by side**: the write count is at most the smaller of the number of
distinct projections and the number of repeats of the projection.  By `doubled_le_card_projKeys`
the `min` is always the SECOND entry, so this is a restatement of `wcnt_le_length_sub_card` — kept
to make the domination explicit and machine-checked. -/
theorem wcnt_le_min_card_repeats (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) :
    M2Delta.wcnt π v ≤ min (projKeys v s π).card (π.length + 1 - (projKeys v s π).card) := by
  refine le_min ?_ ?_
  · exact wcnt_le_card_projKeys v h
  · exact wcnt_le_length_sub_card π s v

/-- **`#doubled ≤ #keys`**: at most as many projections are doubled as are distinct.  This is
exactly the pigeonhole `two_mul_card_projKeys_ge` rewritten through `#doubled + #keys = |π| + 1`. -/
theorem doubled_le_card_projKeys (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) : π.length + 1 - (projKeys v s π).card ≤ (projKeys v s π).card := by
  have h1 := two_mul_card_projKeys_ge (n := n) v h
  have h2 := wcnt_add_card_projKeys_le π s v
  omega

/-- **THE SANDWICH.**  `wcnt π v ≤ #doubled ≤ #keys ≤ |π| + 1`.  The doubled-projection count is
the exact intermediate object between the write count and the pair bound: a `4n` bound on it is
equivalent to the round's target from above, with a factor two of slack below. -/
theorem wcnt_le_doubled_le_card (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) :
    M2Delta.wcnt π v ≤ π.length + 1 - (projKeys v s π).card ∧
      π.length + 1 - (projKeys v s π).card ≤ (projKeys v s π).card :=
  ⟨wcnt_le_length_sub_card π s v, doubled_le_card_projKeys v h⟩

/-- **The pair bound with its middle term**: `2 * #doubled ≤ |π| + 1`, i.e. **at most half of the
visited projections are doubled**.  Equivalently `#doubled ≤ (|π| + 1) / 2`. -/
theorem two_mul_doubled_le (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) : 2 * (π.length + 1 - (projKeys v s π).card) ≤ π.length + 1 := by
  have h1 := two_mul_card_projKeys_ge (n := n) v h
  omega

/-- **Second, independent proof of the pair bound** `2 * wcnt ≤ |π| + 1`: the middle term is named.
`wcnt + #keys ≤ |π| + 1` (M4Profile) and `wcnt ≤ #keys` (this file) give `2 * wcnt ≤ |π| + 1`; see
`two_mul_doubled_le` for the sharper form `2 * #doubled ≤ |π| + 1`. -/
theorem two_mul_wcnt_le_of_dual (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) : 2 * M2Delta.wcnt π v ≤ π.length + 1 := by
  have h1 := wcnt_add_card_projKeys_le π s v
  have h2 := wcnt_le_card_projKeys v h
  omega

/-- **Exact form.**  The pair bound `2 * wcnt ≤ |π| + 1` as a consequence of the sandwich. -/
theorem min_card_repeats_pair (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) :
    M2Delta.wcnt π v ≤ (π.length + 1) / 2 := by
  have h1 := two_mul_wcnt_le_of_dual (n := n) v h
  omega

/-- A plan with zero writes of `v` writes no variable `v`. -/
theorem no_write_of_wcnt_zero {π : List (Action (Fin n))} {v : Fin n}
    (h : M2Delta.wcnt π v = 0) : ∀ z ∈ π, z.eff.var ≠ v := by
  intro z hz hzv
  have hpos : 0 < M2Delta.wcnt π v := wcnt_pos ⟨z, hz, hzv⟩
  omega

/-- **The all-`keys` case.**  If the projection takes `|π| + 1` distinct values then `v` is never
written.  (No hypothesis.) -/
theorem wcnt_eq_zero_of_card_eq (v : Fin n) (π : List (Action (Fin n))) (s : State (Fin n))
    (h : (projKeys v s π).card = π.length + 1) : M2Delta.wcnt π v = 0 := by
  have h1 := wcnt_le_length_sub_card π s v
  rw [h] at h1
  omega

/-- **`wcnt π v = 0` iff the projection is injective on the visited states**, for a no-repeat
plan.  So the two halves of `wcnt ≤ min(#keys, repeats)` meet exactly at "`v` is never written",
where both are `|π| + 1`. -/
theorem card_eq_of_wcnt_eq_zero (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (hpi : PrefInj s π) (hv : M2Delta.wcnt π v = 0) :
    (projKeys v s π).card = π.length + 1 := by
  classical
  have hno : ∀ z ∈ π, z.eff.var ≠ v := no_write_of_wcnt_zero hv
  have hval : ∀ i, i ≤ π.length → (run s (π.take i)) v = s v := fun i _ =>
    run_apply_of_no_write (v := v) (s := s) (π := (List.take i π))
      (fun z hz => hno z (List.mem_of_mem_take hz))
  have hinj : Function.Injective
      (fun i : Fin (π.length + 1) => key v (run s (π.take i.val))) := by
    intro i j hij
    have hij' : key v (run s (π.take i.val)) = key v (run s (π.take j.val)) := hij
    have heq : run s (π.take i.val) = run s (π.take j.val) := by
      funext w
      by_cases hw : w = v
      · subst hw
        rw [hval i.val (by have := i.isLt; omega), hval j.val (by have := j.isLt; omega)]
      · rw [← key_of_ne (v := v) (s := run s (π.take i.val)) hw,
            ← key_of_ne (v := v) (s := run s (π.take j.val)) hw, hij']
    exact Fin.ext (hpi i.val j.val (by have := i.isLt; omega) (by have := j.isLt; omega) heq)
  have hmem : Set.MapsTo (fun i : Fin (π.length + 1) => key v (run s (π.take i.val)))
      ↑(Finset.univ : Finset (Fin (π.length + 1))) ↑(projKeys v s π) := by
    intro i _
    exact Finset.mem_coe.2 (key_run_take_mem_projKeys v π s i.val)
  have hinjOn : (↑(Finset.univ : Finset (Fin (π.length + 1))) : Set (Fin (π.length + 1))).InjOn
      (fun i => key v (run s (π.take i.val))) := by
    intro i _ j _ hij
    exact hinj hij
  have hge : π.length + 1 ≤ (projKeys v s π).card := by
    have h := Finset.card_le_card_of_injOn
      (fun i : Fin (π.length + 1) => key v (run s (π.take i.val))) hmem hinjOn
    simpa using h
  have hupper := wcnt_add_card_projKeys_le π s v
  rw [hv, Nat.zero_add] at hupper
  omega

/-! ### §4  The `#keys` half is inert on long plans: the dead end, proved

`two_mul_card_projKeys_ge` says `#keys ≥ (|π| + 1) / 2`.  Consequently, once a plan is longer
than `2c`, the `#keys` half of `wcnt ≤ min(#keys, repeats)` exceeds `c` for EVERY variable, so
it cannot certify any profile bound below half the plan length.  With `c = 4n` this says: on a
plan of length `> 8n - 1` the dual bound is strictly weaker than `4n` on every variable, and
the dichotomy `min(#keys, repeats)` collapses to the repeat side. -/

/-- **The `#keys` bound is at least half the plan length.** -/
theorem card_ge_half (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) : (π.length + 1) / 2 ≤ (projKeys v s π).card := by
  have h1 := two_mul_card_projKeys_ge (n := n) v h
  omega

/-- **The `#keys` bound cannot certify `wcnt ≤ c` on a plan longer than `2c`.** -/
theorem card_gt_of_long (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) {c : ℕ} (hc : 2 * c < π.length + 1) : c < (projKeys v s π).card := by
  have h1 := two_mul_card_projKeys_ge (n := n) v h
  omega

/-- **THE DEAD END, at the round's constant.**  On a `PrefInj` plan with `|π| + 1 > 8n`, every
variable's projection takes MORE than `4n` distinct values, so the bound
`wcnt_le_card_projKeys` gives only `wcnt ≤ #keys` with `#keys > 4n`: it cannot yield
`max_v wcnt ≤ 4n`.  So a `c·n` profile bound with `c ≤ 4` cannot be proved from the projection
side; the only live half of `wcnt ≤ min(#keys, repeats)` is the repeat count. -/
theorem dual_collapses_of_long (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) (hlen : 8 * n < π.length + 1) : 4 * n < (projKeys v s π).card := by
  have h1 := two_mul_card_projKeys_ge (n := n) v h
  omega

/-! ### §5  What this gives for the round's target `max_v wcnt ≤ 4n`

Two things, neither of them the target:

* `wcnt_le_four_n_of_short` — the pair bound already gives `4n` whenever `|π| + 1 ≤ 8n`, so
  `P4n` is a question about plans LONGER than `8n - 1` only.  This is a genuine reduction of
  the range (the superlinear regime), not a class restriction.
* `minLen_le_of_repeats` — the repeat interface: a `4n` bound on the repeat count of every
  variable's projection gives `minLen ≤ 4n²`, i.e. `PolyPlans` with `p n = 4n²`.  This is the
  exact statement the round's evidence supports, and it is the same shape as
  `M4Profile.repeats_imp_p2n` with `2n` replaced by any `c`. -/

/-- **`4n` is automatic for plans of length at most `8n - 1`.** -/
theorem wcnt_le_four_n_of_short (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) (hlen : π.length + 1 ≤ 8 * n) : M2Delta.wcnt π v ≤ 4 * n := by
  have h1 := two_mul_wcnt_le_of_dual (n := n) v h
  omega

/-- **The same for the task, in `minLen` form**: if a shortest plan is no longer than `8n - 1`,
every variable is written at most `4n` times in it.  So `max_v wcnt ≤ 4n` needs proof only on
tasks with `8n ≤ minLen`. -/
theorem profile_four_n_of_minLen (T : Task (Fin n)) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (hshort : minLen T + 1 ≤ 8 * n)
    (v : Fin n) : M2Delta.wcnt π v ≤ 4 * n :=
  wcnt_le_four_n_of_short v (prefInj_of_shortest hsol hlen) (by omega)

/-- **The repeat interface for `PolyPlans`.**  If in a shortest plan of `T` every variable's
projection to the other `n - 1` coordinates repeats at most `c` times, then `minLen T ≤ n * c`
(and with `c = 4n`, `minLen T ≤ 4n²`).  This is the exact hypothesis a proof of the round's
target has to establish, and by §4 no bound on `#keys` can replace it. -/
theorem minLen_le_of_repeats {T : Task (Fin n)} {π : List (Action (Fin n))} {c : ℕ}
    (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hrep : ∀ v : Fin n, π.length + 1 - (projKeys v T.init π).card ≤ c) : minLen T ≤ n * c :=
  FlipProfile.minLen_le_mul_of_profile hsol hlen
    (fun v => le_trans (wcnt_le_length_sub_card π T.init v) (hrep v))

/-- The `c = 4n` instance, i.e. `minLen ≤ 4n²` from a `4n` repeat bound. -/
theorem minLen_le_four_n_sq {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hrep : ∀ v : Fin n, π.length + 1 - (projKeys v T.init π).card ≤ 4 * n) :
    minLen T ≤ n * (4 * n) :=
  minLen_le_of_repeats hsol hlen hrep

/-! ### §6  Calibration on the record's own extremal instances (computation)

`Path6.plan` is the record's `n = 6` extremal shortest plan (39 steps).  `M4Profile` records the
pairs `(wcnt, #keys) = (6,28) (5,24) (10,26) (6,25) (7,24) (5,25)`; the numbers below re-derive
the two halves and the `min` for the extremal variable `2`. -/

/-- The dual bound and the repeat bound on `Path6`, variable `2`: `wcnt = 10`, `#keys = 26`,
repeats `= 40 - 26 = 14`, pair bound `(39+1)/2 = 20`.  So on the record's own extremal task the
pair bound loses 6 from the repeat half and 16 from the dual half, and the pigeonhole
`2 * #keys = 52 ≥ 40 = |π| + 1` is slack by 12. -/
theorem Path6_dual_values :
    M2Delta.wcnt Path6.plan 2 = 10 ∧ (projKeys (2 : Fin 6) Path6.T.init Path6.plan).card = 26 ∧
      Path6.plan.length + 1 = 40 ∧
      2 * (projKeys (2 : Fin 6) Path6.T.init Path6.plan).card = 52 := by
  decide

/-- **The pigeonhole `|π| + 1 ≤ 2 * #keys` is ATTAINED** at `n = 2` on the record's `N2`, where
`#keys = 2` and `|π| + 1 = 4`; there the dual bound `wcnt ≤ #keys` is also tight (`wcnt = 2`).
So neither the dual bound nor the pigeonhole behind it can be improved uniformly. -/
theorem N2_dual_tight :
    M2Delta.wcnt ClassMax.N2.plan 0 = 2 ∧
      (projKeys (0 : Fin 2) ClassMax.N2.T.init ClassMax.N2.plan).card = 2 ∧
      ClassMax.N2.plan.length + 1 = 4 ∧
      2 * (projKeys (0 : Fin 2) ClassMax.N2.T.init ClassMax.N2.plan).card = ClassMax.N2.plan.length + 1 := by
  decide

/-- **And the two halves can be far apart**, on `Path6` variable `2`: `#keys = 26` but the repeat
count is `14`, so `min` is realised by the repeat side there — while the dual bound `10 ≤ 26` is
slack by 16.  Recorded so that neither half is quoted as if it were the whole bound. -/
theorem Path6_dual_gap :
    (projKeys (2 : Fin 6) Path6.T.init Path6.plan).card = 26 ∧
      Path6.plan.length + 1 - (projKeys (2 : Fin 6) Path6.T.init Path6.plan).card = 14 ∧
      M2Delta.wcnt Path6.plan 2 = 10 := by
  decide


/-- **The route's worst variable is not the profile's worst variable.**  On `Path6`, bounding the
doubled count of every variable needs `16` (`max_v #doubled = 16`, at variable `4`), while the
profile needs only `10` (`max_v wcnt = 10`, at variable `2`).  `M4Profile.Path6_repeat_sharper`
reads variable `2`, where `#doubled = 14`; a bound on `#doubled` has to cover all `v`, and `4` is
worse.  Computation (`decide`). -/
theorem Path6_max_repeats :
    (∀ v : Fin 6, Path6.plan.length + 1 - (projKeys v Path6.T.init Path6.plan).card ≤ 16) ∧
      Path6.plan.length + 1 - (projKeys (4 : Fin 6) Path6.T.init Path6.plan).card = 16 ∧
      M2Delta.wcnt Path6.plan 4 = 7 ∧
      (∀ v : Fin 6, M2Delta.wcnt Path6.plan v ≤ 10) ∧
      M2Delta.wcnt Path6.plan 2 = 10 ∧
      (projKeys (4 : Fin 6) Path6.T.init Path6.plan).card = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### §7  The repeat count SATURATES the same law on the record's extremal family

`M3Eng7` is the record's machine-checked extremal `n = 7` instance (`M10Engine.engTask 2` on
`Fin 7`, `minLen = 38`), with `T_writes_four_ge : every solving plan writes variable 4 at least
15 times` and `plan_writes_15 : the certified plan writes it exactly 15`, and `4 * 7 - 13 = 15`.

Because `wcnt π v ≤ |π| + 1 - #keys` holds with NO hypothesis, the repeat count inherits that
lower bound: **every** solving plan of the engine task repeats the projection of variable `4` at
least 15 times, and the certified shortest plan repeats it exactly 15 times.  So
`min over solving plans of (repeats at 4) = 15 = 4n - 13` at `n = 7`: the repeat reformulation is
LOSSLESS on the record's extremal instance, not weaker than the profile statement there. -/

/-- **Every solving plan of the record's extremal `n = 7` engine repeats variable 4's projection
at least `15 = 4·7 - 13` times.**  Hypothesis-free transfer from `M3Eng7.T_writes_four_ge` through
`wcnt_le_length_sub_card`. -/
theorem engine7_repeats_ge {π : List (Action (Fin 7))} (hπ : M3Eng7.T.Solves π) :
    15 ≤ π.length + 1 - (projKeys (4 : Fin 7) M3Eng7.T.init π).card := by
  have h1 : 15 ≤ M2Delta.wcnt π 4 := M3Eng7.T_writes_four_ge hπ
  have h2 : M2Delta.wcnt π 4 ≤ π.length + 1 - (projKeys (4 : Fin 7) M3Eng7.T.init π).card :=
    wcnt_le_length_sub_card π M3Eng7.T.init 4
  omega

/-- **The certified shortest plan attains it**: the projection of variable `4` takes exactly
`39 - 15 = 24` values on the 39 visited states, so the repeat count is exactly `15`, and the dual
bound `wcnt ≤ #keys` reads only `15 ≤ 24` there.  So on the extremal instance the repeat half is
exact and the dual half is slack — the mirror image of `Path6`, where the repeat half is slack
(`14` against `10`). -/
theorem engine7_repeat_attained :
    (projKeys (4 : Fin 7) M3Eng7.T.init M3Eng7.plan).card = 24 ∧
      M3Eng7.plan.length + 1 - (projKeys (4 : Fin 7) M3Eng7.T.init M3Eng7.plan).card = 15 ∧
      M2Delta.wcnt M3Eng7.plan 4 = 15 ∧
      4 * 7 - 13 = 15 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · decide
  · decide
  · exact M3Eng7.plan_writes_15

/-- **A SECOND extremal family where the doubled count equals the write count.**  On the record's
`n = 8`, 52-step instance `Record52` (the `19 > 16 = 2n` task), variable `4` is written `19` times
and its projection takes `34` values out of `53` visited states, so the doubled count is
`53 - 34 = 19` — again exactly the write count.  Two independent extremal families (`M3Eng7`,
`Record52`) therefore both have `#doubled = wcnt` at the extremal variable: the doubled-projection
reformulation costs nothing there.  Computation (`decide`). -/
theorem Record52_repeat_attained :
    M2Delta.wcnt Record52.plan 4 = 19 ∧
      (projKeys (4 : Fin 8) Record52.T.init Record52.plan).card = 34 ∧
      Record52.plan.length + 1 - (projKeys (4 : Fin 8) Record52.T.init Record52.plan).card = 19 ∧
      Record52.plan.length = 52 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end M3Rep
end Strips11

/-! ### §7  Audit (inside the file, as the standing rule requires) -/
#print axioms Strips11.M3Rep.key_run_take_mem_projKeys
#print axioms Strips11.M3Rep.two_mul_card_projKeys_ge
#print axioms Strips11.M3Rep.wcnt_le_card_projKeys
#print axioms Strips11.M3Rep.wcnt_le_min_card_repeats
#print axioms Strips11.M3Rep.two_mul_doubled_le
#print axioms Strips11.M3Rep.doubled_le_card_projKeys
#print axioms Strips11.M3Rep.wcnt_le_doubled_le_card
#print axioms Strips11.M3Rep.two_mul_wcnt_le_of_dual
#print axioms Strips11.M3Rep.min_card_repeats_pair
#print axioms Strips11.M3Rep.no_write_of_wcnt_zero
#print axioms Strips11.M3Rep.wcnt_eq_zero_of_card_eq
#print axioms Strips11.M3Rep.card_eq_of_wcnt_eq_zero
#print axioms Strips11.M3Rep.card_ge_half
#print axioms Strips11.M3Rep.card_gt_of_long
#print axioms Strips11.M3Rep.dual_collapses_of_long
#print axioms Strips11.M3Rep.wcnt_le_four_n_of_short
#print axioms Strips11.M3Rep.profile_four_n_of_minLen
#print axioms Strips11.M3Rep.minLen_le_of_repeats
#print axioms Strips11.M3Rep.minLen_le_four_n_sq
#print axioms Strips11.M3Rep.Path6_dual_values
#print axioms Strips11.M3Rep.N2_dual_tight
#print axioms Strips11.M3Rep.Path6_dual_gap
#print axioms Strips11.M3Rep.Path6_max_repeats
#print axioms Strips11.M3Rep.engine7_repeats_ge
#print axioms Strips11.M3Rep.engine7_repeat_attained
#print axioms Strips11.M3Rep.Record52_repeat_attained
