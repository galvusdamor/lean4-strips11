/-
  **M1Geo — the geodesic / P2 subcube-count route to `P4n`: what it can and cannot give.**
  (swarm `smwdk3nah`, member m1, direction d1: geodesic + P2 subcube counting.)

  THE ROUTE UNDER TEST.  A shortest plan is a geodesic (every contiguous subpath is shortest
  between its endpoints) and by `FlipProfile.prefInj_of_shortest` no state repeats; P2 (subcube
  uniformity) says one action orients all `2^(n-2)` edges of one direction inside one subcube
  `{x_u = p}`.  The suggested mechanism was:

      (i)   bound the number of `v`-flips inside one VISIT to a subcube `{x_u = p}`;
      (ii)  count the visits, a number controlled by the writes of `u`;
      (iii) conclude `wcnt pi v <= c * n`.

  WHAT IS PROVED HERE, machine-checked.

  §1b `no_single_step_shortcut` (with `no_single_step_shortcut'`): the REPLACEMENT form of geodesy,
      complementing the deletion form `Bounds.exists_shorter_of_run_eq`.  If a task action takes
      the state at position `i` straight to the state at position `j >= i+2`, the middle is
      replaceable by that one action and the plan is not shortest.  So in a shortest plan no state
      is one task step away from any state two or more steps later.  (This is exactly the lemma a
      "two flips cancel" argument needs; the `v`-flip / read / `v`-flip pattern is the case
      `j = i+2`, and it is NOT excluded -- the read action is guarded by the *old* value of `v`,
      so the single step is not available.  The lemma therefore yields the blocking statement,
      not a bound.)

  §1c `run_const_of_nowrite`, `take_const`, `one_subcube_holds_all`.  A plan that never writes
      `u` keeps `u` fixed at every prefix.  So if `pi` never writes `u`, EVERY step of `pi` is
      taken inside the single subcube `{x_u = s u}`: step (i) applied there IS the full profile
      bound.  Hence (i) must already be `O(n)` in the only case that matters, and cannot be
      obtained from geodesy inside one subcube (a geodesic inside a subcube of codimension one
      may be exponentially long -- it is a geodesic of `Q_{n-1}`).

  §2  `sum_wcnt_eq_length`, `sum_blocks_eq_length_add`.  A plan's steps are partitioned by the
      variable they write, so the total number of `(variable, visit)` pairs is `|pi| + n`, not
      `O(n)`.  Together with §1: the route's conclusion has the shape
      `wcnt v <= B * (|pi| + n)`, which is vacuous exactly in the regime where a counterexample
      must live (`M1Hunt.counterexample_needs_long_plan`: `4n < wcnt v` forces `8n <= minLen`).

  §3  `engine10_route_obstruction`.  The per-visit bound of (i) is not merely unproved, it is
      FALSE for every constant, already at `n = 10`, on the certified engine `EngCert10.T`
      (`minLen = 80 = 8n`, machine-checked in the tree, `NoSelf` by `M1Hunt.boundary_noSelf`).
      In the in-tree shortest plan `EngCert10.plan` a single visit to the subcube
      `{x_9 = false}` contains exactly the first `23` of the `27 = 4n - 13` writes of variable 4.
      So any per-visit bound must be at least `23 = 2.3 n` there: the route needs a per-visit
      bound of the same order as the conclusion it is trying to prove.

  §4  `payment_lp_unbounded`.  The strongest purely local law in the tree
      (`M5Refeed.wcnt_le_one_add_sum_dep`: `wcnt v <= 1 + sum over depSet v`) has, on every task
      whose variables all have a dependent, the constant solution `w := K` for EVERY `K`.  So no
      rank / potential / LP-duality argument built out of the payment law can bound a profile
      entry; the bound must consume the goal through geodesy.  §5 shows the payment law is also
      not pointwise improvable: on the certified engine it is an EQUALITY at the variable that
      carries the whole profile (`wcnt 4 = 27 = 1 + wcnt 1 + wcnt 2 = 1 + 13 + 13`), and likewise
      at the head of the track (`wcnt 5 = 5 = 1 + wcnt 6`).

  WHAT THIS DOES NOT DO.  It does not bound `wcnt`; `exists c, ...` is untouched.  It settles that
  two of the suggested mechanisms (per-subcube-visit counting, and any potential/bank argument on
  the payment law) are provably unavailable, and it locates the missing lemma.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
  The `decide`s are over the concrete 80-step list `EngCert10.plan`, its concrete 65-step prefix
  `eng10pre`, and `Fin 10`: computations on the exact objects, not a search space.
-/
import Strips11.M1Hunt
import Strips11.M5Refeed
import Strips11.Prov

set_option maxHeartbeats 1000000

namespace Strips11
namespace M1Geo

open Strips11.M2Delta

variable {n : ℕ}

/-! ### §1b  The single-step shortcut criterion (geodesy, replacement form)

`Bounds.exists_shorter_of_run_eq` is the DELETION form of geodesy (cut a loop).  The REPLACEMENT
form is stronger and is what a "two steps cancel" argument needs: if some action `c` of the task
takes the state at position `i` straight to the state at position `j ≥ i+2`, the middle can be
replaced by `c` alone and the plan gets shorter.  So in a shortest plan **no state is one task step
away from any state two or more steps later**. -/

open Strips11 in
/-- **No single-step shortcut in a shortest plan.** -/
theorem no_single_step_shortcut (T : Task (Fin n)) {π : List (Action (Fin n))}
    {c : Action (Fin n)} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hc : c ∈ T.acts) {i j : ℕ} (hj : j ≤ π.length) (hij : i + 1 < j)
    (hguard : (run T.init (π.take i)).Sat c.pre)
    (hstep : step (run T.init (π.take i)) c = run T.init (π.take j)) : False := by
  classical
  have hsub : List.Sublist (π.take j) π := List.take_sublist ..
  have hval : T.Valid T.init (π.take i ++ c :: π.drop j) := by
    have h1 : T.Valid T.init (π.take i) :=
      ((Bounds.valid_append T T.init (π.take i) (π.drop i)).1
        (by rw [List.take_append_drop]; exact hπ.1)).1
    have h2 : T.Valid (run T.init (π.take j)) (π.drop j) :=
      ((Bounds.valid_append T T.init (π.take j) (π.drop j)).1
        (by rw [List.take_append_drop]; exact hπ.1)).2
    refine (Bounds.valid_append T T.init (π.take i) (c :: π.drop j)).2 ⟨h1, ?_⟩
    refine ⟨hc, hguard, ?_⟩
    rw [hstep]
    exact h2
  have hrun : run T.init (π.take i ++ c :: π.drop j) = run T.init π := by
    rw [Bounds.run_append]
    simp only [run]
    rw [hstep, ← Bounds.run_append, List.take_append_drop]
  have hshort : (π.take i ++ c :: π.drop j).length < π.length := by
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  have := Witness.minLen_le (T := T) ⟨hval, by rw [hrun]; exact hπ.2⟩
  omega

/-- The same statement with the shortcut applied from the *initial* position of a step: if the state
after step `i` is one task action away from the state at position `j ≥ i+3`, the plan is not
shortest.  (Stated in the ready-to-use form: `i + 1 < j` with the guard at `i`.) -/
theorem no_single_step_shortcut' (T : Task (Fin n)) {π : List (Action (Fin n))}
    {c : Action (Fin n)} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hc : c ∈ T.acts) {i j : ℕ} (hj : j ≤ π.length) (hij : i + 1 < j)
    (hguard : (run T.init (π.take i)).Sat c.pre)
    (hstep : step (run T.init (π.take i)) c = run T.init (π.take j)) : False :=
  no_single_step_shortcut T hπ hlen hc hj hij hguard hstep

/-! ### §1c  A plan that never writes `u` never leaves one subcube -/

/-- **The variable `u` is constant along a plan that never writes it.** -/
theorem run_const_of_nowrite (π : List (Action (Fin n))) (s : State (Fin n)) (u : Fin n)
    (h : ∀ a ∈ π, a.eff.var ≠ u) : (run s π) u = s u := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      have ha : a.eff.var ≠ u := h a (by simp)
      have ht : ∀ b ∈ t, b.eff.var ≠ u := fun b hb => h b (by simp [hb])
      have hstep : (step s a) u = s u := by
        have h1 : u ≠ a.eff.var := fun hc => ha hc.symm
        have h2 := State.set_other s a.eff (v := u) h1
        simpa [step] using h2
      rw [run]
      exact (ih (step s a) ht).trans hstep

/-- Every prefix of such a plan keeps `u` constant (prefixes are sublists). -/
theorem take_const (π : List (Action (Fin n))) (s : State (Fin n)) (u : Fin n)
    (h : ∀ a ∈ π, a.eff.var ≠ u) (i : ℕ) : (run s (π.take i)) u = s u :=
  run_const_of_nowrite (π.take i) s u (fun a ha => h a (List.mem_of_mem_take ha))

/-- **One subcube holds the whole plan.**  If `pi` never writes `u`, every step of `pi` starts in
a state whose `u`-value is the initial one: the whole plan is a single visit to the subcube
`{x_u = s u}`.  So "at most `B` flips of `v` per subcube visit", applied here, is literally
"`B` bounds the number of `v`-flips of `pi`" -- no subcube counting happens. -/
theorem one_subcube_holds_all (π : List (Action (Fin n))) (s : State (Fin n)) (u : Fin n)
    (h : ∀ a ∈ π, a.eff.var ≠ u) :
    ∀ i, i < π.length → (run s (π.take i)) u = s u :=
  fun i _ => take_const π s u h i

/-! ### §2  The number of subcube visits is the plan length, not `n` -/

/-- **A plan's steps are partitioned by the variable they write.** -/
theorem sum_wcnt_eq_length (π : List (Action (Fin n))) :
    ∑ v : Fin n, M2Delta.wcnt π v = π.length := by
  induction π with
  | nil => simp [M2Delta.wcnt]
  | cons a t ih =>
      have hsplit : ∑ v : Fin n, M2Delta.wcnt (a :: t) v
          = (∑ v : Fin n, if a.eff.var = v then 1 else 0)
            + (∑ v : Fin n, M2Delta.wcnt t v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => M5Gate.wcnt_cons'' a t v)
      rw [hsplit, ih, Finset.sum_ite_eq]
      simp
      omega

/-- **The number of `(variable, visit)` pairs is `|pi| + n`.**  So a "count the subcubes"
argument multiplies the per-visit bound by the plan length and not by `n`. -/
theorem sum_blocks_eq_length_add (π : List (Action (Fin n))) :
    ∑ v : Fin n, (M2Delta.wcnt π v + 1) = π.length + n := by
  rw [Finset.sum_add_distrib, sum_wcnt_eq_length]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-! ### §3  The per-visit bound is FALSE at `n = 10` on the certified engine

`EngCert10.T` is the `n = 10` engine: `NoSelf` (`M1Hunt.boundary_noSelf`), `minLen = 80 = 8n`
(`EngCert10.T_minLen`), and `EngCert10.plan` is an in-tree shortest plan of length `80`
(`EngCert10.plan_len`) writing variable `4` exactly `27 = 4n - 13` times
(`M1Hunt.boundary_wcnt`).  The last track cell, variable `9`, is written exactly once. -/

/-- The prefix of the certified shortest plan that runs before the unique write of variable `9`:
all of it takes place inside the subcube `{x_9 = false}`. -/
def eng10pre : List (Action (Fin 10)) :=
  EngCert10.plan.takeWhile (fun a => a.eff.var ≠ (9 : Fin 10))

theorem eng10pre_prefix : eng10pre <+: EngCert10.plan := by decide

theorem eng10pre_length : eng10pre.length = 65 := by decide

/-- `eng10pre` writes no `9`. -/
theorem eng10pre_nowrite : ∀ a ∈ eng10pre, a.eff.var ≠ (9 : Fin 10) := by
  intro a ha
  have h := List.mem_takeWhile_imp ha
  simpa [eng10pre] using h

/-- The single write of variable `9` in the whole plan. -/
theorem engine10_wcnt_nine : M2Delta.wcnt EngCert10.plan (9 : Fin 10) = 1 := by decide

/-- `23` of the `27` writes of variable `4` are inside `eng10pre`. -/
theorem eng10pre_wcnt_four : M2Delta.wcnt eng10pre (4 : Fin 10) = 23 := by decide

/-- **THE OBSTRUCTION.**  At `n = 10` the certified engine has a shortest plan and a variable `9`
such that a SINGLE visit to the subcube `{x_9 = false}` contains `23 = 2.3 n` writes of variable
`4`.  Hence "at most `B` flips of `v` per subcube visit" is false for every `B < 23` at `n = 10`,
and a per-visit bound of order `n` is the best the subcube decomposition can give. -/
theorem engine10_route_obstruction :
    ∃ ρ : List (Action (Fin 10)),
      ρ <+: EngCert10.plan
      ∧ (∀ a ∈ ρ, a.eff.var ≠ (9 : Fin 10))
      ∧ 23 ≤ M2Delta.wcnt ρ (4 : Fin 10)
      ∧ (∀ i, i < ρ.length → (run EngCert10.T.init (ρ.take i)) (9 : Fin 10)
          = EngCert10.T.init (9 : Fin 10)) := by
  refine ⟨eng10pre, eng10pre_prefix, eng10pre_nowrite, ?_, ?_⟩
  · rw [eng10pre_wcnt_four]
  · intro i hi
    exact one_subcube_holds_all eng10pre EngCert10.T.init (9 : Fin 10) eng10pre_nowrite i hi

/-- The task of the obstruction is `NoSelf`, as the target requires. -/
theorem engine10_noSelf : M2Delta.NoSelf EngCert10.T := M1Hunt.boundary_noSelf

/-- And the plan of the obstruction is a shortest plan of it. -/
theorem engine10_plan_shortest : EngCert10.plan.length = Witness.minLen EngCert10.T :=
  M1Hunt.boundary_plan_shortest

/-! ### §4  No potential can come out of the payment law

The payment law `M5Refeed.wcnt_le_one_add_sum_dep` is the strongest local statement in the tree:
`wcnt pi v <= 1 + sum over w in depSet T v of wcnt pi w` for every shortest plan of a `NoSelf`
task.  As a linear system in the profile vector it admits the constant solution `K` for every `K`,
so by itself it cannot bound any entry. -/

/-- **The payment law's system admits `w := K` for every `K`.** -/
theorem payment_lp_unbounded (T : Task (Fin n)) (K : ℕ)
    (hne : ∀ v : Fin n, (M5Refeed.depSet T v).Nonempty) :
    ∀ v : Fin n, K ≤ 1 + ∑ _w ∈ M5Refeed.depSet T v, K := by
  intro v
  have h1 : 1 ≤ (M5Refeed.depSet T v).card := Finset.card_pos.2 (hne v)
  have h2 : K ≤ (M5Refeed.depSet T v).card * K := by
    calc K = 1 * K := (Nat.one_mul K).symm
      _ ≤ (M5Refeed.depSet T v).card * K := Nat.mul_le_mul_right K h1
  rw [Finset.sum_const, smul_eq_mul]
  omega

/-! ### §5  Calibration: the payment law is an EQUALITY at the profile-maximising variable -/

/-- The certified engine's plan writes variable `4` exactly `4n - 13 = 27` times. -/
theorem engine10_wcnt_four : M2Delta.wcnt EngCert10.plan (4 : Fin 10) = 27 :=
  M1Hunt.boundary_wcnt

/-- The engine's hub/track profile on the in-tree shortest plan. -/
theorem engine10_profile :
    M2Delta.wcnt EngCert10.plan (0 : Fin 10) = 6
    ∧ M2Delta.wcnt EngCert10.plan (1 : Fin 10) = 13
    ∧ M2Delta.wcnt EngCert10.plan (2 : Fin 10) = 13
    ∧ M2Delta.wcnt EngCert10.plan (3 : Fin 10) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- `depSet T 4 = {1,2}` for the engine: the four actions reading variable `4` write variables
`1` and `2` only. -/
theorem engine10_depSet_four :
    M5Refeed.depSet EngCert10.T (4 : Fin 10) = {(1 : Fin 10), 2} := by decide

/-- **THE PAYMENT LAW IS AN EQUALITY AT THE PROFILE MAXIMUM.**  On the certified `n = 10` engine's
in-tree shortest plan,
`wcnt 4 = 27 = 1 + wcnt 1 + wcnt 2 = 1 + 13 + 13`, i.e. the payment law
`M5Refeed.wcnt_le_one_add_sum_dep` is EXACTLY tight at the variable that carries the whole profile.
So that law is not pointwise improvable where it matters, and no argument that only uses it can
improve `4n - 13`. -/
theorem engine10_payment_tight :
    M2Delta.wcnt EngCert10.plan (4 : Fin 10)
      = 1 + ∑ w ∈ M5Refeed.depSet EngCert10.T (4 : Fin 10),
          M2Delta.wcnt EngCert10.plan w := by
  rw [engine10_depSet_four, engine10_wcnt_four]
  have h1 : M2Delta.wcnt EngCert10.plan (1 : Fin 10) = 13 := by decide
  have h2 : M2Delta.wcnt EngCert10.plan (2 : Fin 10) = 13 := by decide
  simp [h1, h2]

/-- The track profile: `wcnt` decreases by exactly one per track cell. -/
theorem engine10_track_profile :
    M2Delta.wcnt EngCert10.plan (5 : Fin 10) = 5
    ∧ M2Delta.wcnt EngCert10.plan (6 : Fin 10) = 4
    ∧ M2Delta.wcnt EngCert10.plan (7 : Fin 10) = 3
    ∧ M2Delta.wcnt EngCert10.plan (8 : Fin 10) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- `depSet T 5 = {6}`: the two actions reading track cell `5` write cell `6`. -/
theorem engine10_depSet_five :
    M5Refeed.depSet EngCert10.T (5 : Fin 10) = {(6 : Fin 10)} := by decide

/-- The same equality along the track: `wcnt 5 = 5 = 1 + wcnt 6`, so the chain law is exactly
tight at the head of the track too. -/
theorem engine10_track_tight :
    M2Delta.wcnt EngCert10.plan (5 : Fin 10)
      = 1 + ∑ w ∈ M5Refeed.depSet EngCert10.T (5 : Fin 10),
          M2Delta.wcnt EngCert10.plan w := by
  rw [engine10_depSet_five]
  have h5 : M2Delta.wcnt EngCert10.plan (5 : Fin 10) = 5 := by decide
  have h6 : M2Delta.wcnt EngCert10.plan (6 : Fin 10) = 4 := by decide
  simp [h5, h6]

/-! ### Cited tree lemmas, checked at HEAD -/
#check @Strips11.M5Refeed.wcnt_le_one_add_sum_dep
#check @Strips11.M5Refeed.depSet
#check @Strips11.M5Gate.wcnt_le_rcnt
#check @Strips11.M5Gate.wcnt_cons''
#check @Strips11.FlipProfile.two_mul_wcnt_le
#check @Strips11.FlipProfile.prefInj_of_shortest
#check @Strips11.FlipProfile.wcnt_le_two_pow_sub_one
#check @Strips11.M1Hunt.counterexample_needs_long_plan
#check @Strips11.M1Hunt.boundary_noSelf
#check @Strips11.M1Hunt.boundary_wcnt
#check @Strips11.M1Hunt.boundary_plan_shortest
#check @Strips11.EngCert10.T_minLen
#check @Strips11.EngCert10.plan_len
#check @Strips11.EngCert10.plan_solves
#check @Strips11.M3Rep.profile_four_n_of_minLen

#print axioms Strips11.M1Geo.no_single_step_shortcut
#print axioms Strips11.M1Geo.no_single_step_shortcut'
#print axioms Strips11.M1Geo.run_const_of_nowrite
#print axioms Strips11.M1Geo.take_const
#print axioms Strips11.M1Geo.one_subcube_holds_all
#print axioms Strips11.M1Geo.sum_wcnt_eq_length
#print axioms Strips11.M1Geo.sum_blocks_eq_length_add
#print axioms Strips11.M1Geo.eng10pre_prefix
#print axioms Strips11.M1Geo.eng10pre_length
#print axioms Strips11.M1Geo.eng10pre_nowrite
#print axioms Strips11.M1Geo.engine10_wcnt_nine
#print axioms Strips11.M1Geo.eng10pre_wcnt_four
#print axioms Strips11.M1Geo.engine10_route_obstruction
#print axioms Strips11.M1Geo.engine10_noSelf
#print axioms Strips11.M1Geo.engine10_plan_shortest
#print axioms Strips11.M1Geo.payment_lp_unbounded
#print axioms Strips11.M1Geo.engine10_wcnt_four
#print axioms Strips11.M1Geo.engine10_profile
#print axioms Strips11.M1Geo.engine10_depSet_four
#print axioms Strips11.M1Geo.engine10_payment_tight
#print axioms Strips11.M1Geo.engine10_track_profile
#print axioms Strips11.M1Geo.engine10_depSet_five
#print axioms Strips11.M1Geo.engine10_track_tight

end M1Geo
end Strips11
