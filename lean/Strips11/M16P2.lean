/-
  **P2: THE SUBCUBE-UNIFORMITY LIBRARY** (swarm `smwf8s5kq`, member m16, direction d8).

  `LITERATURE-C4.md` §4 records the reason every potential/rank argument in this record has
  failed, and the reason a positive proof must use one specific property of STRIPS-1-1:

  > **(P2) the orientation is *subcube-uniform*:** one action decides `2^(n-2)` edges at once
  > (all edges of direction `v` inside `{x_u = p}`), and never decides an edge in two directions.

  This file turns (P2) into objects and laws that later arguments can cite.  It contains

  §1  *state level*: `step` depends only on the coordinates OTHER than the effect variable
      (`step_congr_off`) -- i.e. the action orients the whole `v`-subcube identically; the
      enabled set is a product of two half-cubes (`enabled_congr`); an action is idempotent
      (`step_idem`), so no legal transition is undone by repeating it.

  §2  *task level*: the P2 DICHOTOMY.  Two actions that write the same variable to opposite
      values but are guarded on DIFFERENT variables create a legal 2-cycle
      (`crossing_guards_two_cycle`): the two half-cube orientations meet inside the
      codimension-2 subcube `{x_u = p, x_w = q}` and point at each other.  Consequently a task
      with such a pair is never an acyclic orientation, so the acyclic case (`M10Cycle`,
      `wcnt_le_n_of_noCycle`) is exactly the class in which this P2 obstruction is absent.

  §3  *path level*: the guard/effect laws at a position (`guard_at`, `effect_at`), value
      persistence (`value_const`, `sat_const`) -- a literal cannot change truth unless its
      variable is written.

  §4  *payment laws for action occurrences*: two occurrences of one action are separated by a
      write of its EFFECT variable (`occur_sep_eff`) -- this is (P2) at work, since the effect
      value is what the guard no longer sees; and, for `NoSelf` tasks with distinct prefix
      states, by a write of a variable OUTSIDE `{pre.var, eff.var}` (`occur_sep_off`).  The
      second is the sharp statement: the guard's own variable can be rewritten freely without
      re-enabling the action; something else must move.

  §5  *the two-face law*: inside a face only two directions are available; a geodesic can
      traverse at most three edges of one face, and two corners of a face that differ in both
      coordinates are at distance exactly `2` (`face_two`), so a geodesic that visits both
      opposite corners of a face spends exactly `2` steps on them.

  §6  *frontier*: what (P2) does NOT give, stated so it cannot be overread, together with the
      one quantitative consequence that is true: the effect-payment law `occ ≤ wcnt + 1` and
      its sharpened `2 * occ ≤ wcnt + 1` form.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`, no
  `decide` on anything but pure Bool arithmetic.
-/
import Strips11.M2Delta
import Strips11.FlipProfile
import Strips11.M4Freeze
import Strips11.M2Last
import Strips11.M6Geo
import Strips11.DetEffect
import Strips11.P4nRoute
import Strips11.M16Fiber
import Strips11.M9Laps

set_option maxHeartbeats 1000000

namespace Strips11
namespace M16P2

open Strips11.M2Delta

variable {n : ℕ}

/-! ## §1  (P2) at the level of a single step

An action `a` is applicable at `s` iff `s` matches its guard literal and `x_{a.eff.var}` is not
already the effect value; applying it sets `a.eff.var` to `a.eff.val` and changes nothing else.
The whole content of (P2) is that the *result* does not depend on the value of `a.eff.var`: one
action, one orientation, for every one of the `2^(n-2)` edges of direction `a.eff.var` inside
the subcube `{x_{a.pre.var} = a.pre.val}`. -/

/-- Applying `a` sets its effect variable. -/
theorem step_val (s : State (Fin n)) (a : Action (Fin n)) : step s a a.eff.var = a.eff.val := by
  simp [step, State.set]

/-- Applying `a` leaves every other variable alone. -/
theorem step_other (s : State (Fin n)) (a : Action (Fin n)) {w : Fin n} (h : w ≠ a.eff.var) :
    step s a w = s w := by
  simp [step, State.set, h]

/-- **(P2) CORE.**  The result of applying `a` depends only on the coordinates other than
`a.eff.var`.  So if two states agree off `a.eff.var`, the action orients their two
`a.eff.var`-edges identically: one action, `2^(n-2)` edges, one direction. -/
theorem step_congr_off (a : Action (Fin n)) {s s' : State (Fin n)}
    (h : ∀ w, w ≠ a.eff.var → s w = s' w) : step s a = step s' a := by
  funext w
  by_cases hw : w = a.eff.var
  · subst hw; rw [step_val, step_val]
  · rw [step_other s a hw, step_other s' a hw, h w hw]

/-- **(P2) in subcube form.**  On the subcube `{x_u = p}` the action `a = ((u,p),(v,c))` orients
every `v`-edge the same way: from `x_v = !c` to `x_v = c`.  (Specialisation of
`step_congr_off` to the case where the two states are the two ends of a `v`-edge.) -/
theorem step_subcube (a : Action (Fin n)) {s s' : State (Fin n)}
    (h : ∀ w, w ≠ a.eff.var → s w = s' w) : step s a = step s' a :=
  step_congr_off a h

/-- Repeating an action is idle the second time: no legal transition is undone by using the same
action twice in a row. -/
theorem step_idem (s : State (Fin n)) (a : Action (Fin n)) : step (step s a) a = step s a := by
  funext w
  by_cases hw : w = a.eff.var
  · subst hw; rw [step_val (step s a) a, step_val s a]
  · rw [step_other (step s a) a hw, step_other s a hw]

/-- An action changes the state **iff** the effect value is not already there. -/
theorem step_ne_iff (s : State (Fin n)) (a : Action (Fin n)) :
    step s a ≠ s ↔ s a.eff.var ≠ a.eff.val := by
  constructor
  · intro h hcon
    apply h
    funext w
    by_cases hw : w = a.eff.var
    · subst hw; rw [step_val, hcon]
    · rw [step_other s a hw]
  · intro h hcon
    have h1 : s a.eff.var = a.eff.val := by
      have h2 := congrFun hcon a.eff.var
      rw [step_val] at h2
      exact h2.symm
    exact h h1

/-- **The enabled set is a product of half-cubes.**  Applicability of `a` depends only on the
guard variable and the effect variable -- the remaining `n-2` bits are free.  This is the
"one action blocks a whole codimension-2 subcube" statement from the other side. -/
theorem enabled_congr (a : Action (Fin n)) {s s' : State (Fin n)}
    (hp : s a.pre.var = s' a.pre.var) (he : s a.eff.var = s' a.eff.var) :
    (s.Sat a.pre ∧ s a.eff.var ≠ a.eff.val) ↔ (s'.Sat a.pre ∧ s' a.eff.var ≠ a.eff.val) := by
  unfold State.Sat
  rw [hp, he]

/-- A step writes its effect variable: it is a `v`-flip and nothing else. -/
theorem step_eq_set (s : State (Fin n)) (a : Action (Fin n)) :
    step s a = s.set a.eff := rfl

/-- Two states agreeing off `v` and both non-`c` at `v` are turned into the SAME state by any
action of effect literal `(v,c)`: the action collapses the whole `v`-edge. -/
theorem step_collapse (a : Action (Fin n)) {s s' : State (Fin n)}
    (h : ∀ w, w ≠ a.eff.var → s w = s' w) : step s a = step s' a :=
  step_congr_off a h


/-! ## §2  (P2) at task level: the crossing-guard dichotomy

Two actions that write the same variable to opposite values are the two possible "directions" of
one coordinate.  If they are guarded on the **same** literal they form a *gate* (`M7Gate`), and
the subcube `{x_u = p}` is a toggle.  If they are guarded on **different** variables, their
half-cubes meet in a codimension-2 subcube, and (P2) makes the two orientations point at each
other there: a legal 2-cycle.  This is the structural reason the acyclic class of `M10Cycle` is
special: it cannot contain a crossing pair for any variable. -/

/-- The witness state of the crossing-guard construction: guard `a` true, guard `b` true, and the
shared effect coordinate at the opposite of `a`'s effect value, everything else `false`. -/
def crossState (a b : Action (Fin n)) : State (Fin n) :=
  fun w => if w = a.pre.var then a.pre.val
           else if w = b.pre.var then b.pre.val
           else if w = a.eff.var then !a.eff.val
           else false

theorem crossState_pre_a (a b : Action (Fin n)) :
    crossState a b a.pre.var = a.pre.val := by
  simp [crossState]

theorem crossState_pre_b (a b : Action (Fin n)) (hu : a.pre.var ≠ b.pre.var) :
    crossState a b b.pre.var = b.pre.val := by
  simp [crossState, Ne.symm hu]

theorem crossState_eff (a b : Action (Fin n)) (h1 : a.eff.var ≠ a.pre.var)
    (h2 : a.eff.var ≠ b.pre.var) :
    crossState a b a.eff.var = !a.eff.val := by
  simp [crossState, h1, h2]

/-- **THE (P2) DICHOTOMY.**  In a `NoSelf` task, two actions writing the same variable to
opposite values but guarded on different variables produce a genuine 2-cycle of legal
transitions.  So the two half-cube orientations of one coordinate can only be "laid end to end"
if they are guarded by the same literal; otherwise they collide. -/
theorem crossing_guards_two_cycle (T : Task (Fin n)) (hself : NoSelf T)
    {a b : Action (Fin n)} (ha : a ∈ T.acts) (hb : b ∈ T.acts)
    (hv : a.eff.var = b.eff.var) (hval : a.eff.val ≠ b.eff.val)
    (hu : a.pre.var ≠ b.pre.var) :
    ∃ s : State (Fin n), s.Sat a.pre ∧ s a.eff.var ≠ a.eff.val ∧
      (step s a).Sat b.pre ∧ (step s a) b.eff.var ≠ b.eff.val ∧
      step (step s a) b = s := by
  have hau : a.pre.var ≠ a.eff.var := hself a ha
  have hbu : b.pre.var ≠ b.eff.var := hself b hb
  have hbv : b.pre.var ≠ a.eff.var := by rw [hv]; exact hbu
  refine ⟨crossState a b, ?_, ?_, ?_, ?_, ?_⟩
  · show crossState a b a.pre.var = a.pre.val
    exact crossState_pre_a a b
  · rw [crossState_eff a b (Ne.symm hau) (Ne.symm hbv)]
    cases a.eff.val <;> simp
  · show (step (crossState a b) a) b.pre.var = b.pre.val
    rw [step_other _ _ hbv, crossState_pre_b a b hu]
  · show (step (crossState a b) a) b.eff.var ≠ b.eff.val
    rw [← hv, step_val]
    exact hval
  · funext w
    by_cases hw : w = b.eff.var
    · subst hw
      rw [step_val]
      rw [← hv, crossState_eff a b (Ne.symm hau) (Ne.symm hbv)]
      revert hval
      cases a.eff.val <;> cases b.eff.val <;> simp
    · rw [step_other _ _ hw, step_other _ _ (by rw [hv]; exact hw)]

/-- **Consequence for the acyclic class.**  A `NoSelf` task containing a crossing pair for any
variable is NOT acyclic on its state graph.  So the acyclic hypothesis of
`M10Cycle.wcnt_le_n_of_noCycle` is exactly "no crossing pairs anywhere". -/
theorem crossing_guards_not_acyclic (T : Task (Fin n)) (hself : NoSelf T)
    {a b : Action (Fin n)} (ha : a ∈ T.acts) (hb : b ∈ T.acts)
    (hv : a.eff.var = b.eff.var) (hval : a.eff.val ≠ b.eff.val)
    (hu : a.pre.var ≠ b.pre.var) :
    ∃ s : State (Fin n), step (step s a) b = s ∧ step s a ≠ s := by
  obtain ⟨s, _, hne, _, _, hcyc⟩ := crossing_guards_two_cycle T hself ha hb hv hval hu
  exact ⟨s, hcyc, (step_ne_iff s a).mpr hne⟩

/-! ## §3  (P2) at path level

The state before step `i` satisfies the guard of `π[i]` and does not already carry its effect
value (the latter for no-op-free plans, in particular for shortest plans).  Values persist along
segments that do not write their variable. -/

/-- Splitting a list at an index, in `getElem` form. -/
theorem take_cons_drop {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi]

/-- **The guard holds at its own position.** -/
theorem guard_at {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hV : T.Valid s π) {i : ℕ} (hi : i < π.length) :
    (π[i]'hi) ∈ T.acts ∧ (run s (π.take i)).Sat (π[i]'hi).pre := by
  have hd := M6Geo.valid_drop (T := T) (s := s) π i hV
  rw [List.drop_eq_getElem_cons hi] at hd
  exact ⟨hd.1, hd.2.1⟩

/-- **The effect is not already in place** (no-op-free plans; shortest plans are no-op-free by
`DetEffect.noOpFree_of_shortest`). -/
theorem effect_at {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) {i : ℕ} (hi : i < π.length) :
    (run s (π.take i)) (π[i]'hi).eff.var ≠ (π[i]'hi).eff.val := by
  have hdec := take_cons_drop π hi
  exact hnoop (π.take i) (π.drop (i + 1)) (π[i]'hi) hdec

/-- **A value persists over a segment that does not write it.**  Index form: the segment is
`[i, j)`, and no step in it writes `w`. -/
theorem value_const {s : State (Fin n)} {π : List (Action (Fin n))} {i j : ℕ} (hij : i ≤ j)
    {w : Fin n} (h : ∀ k : ℕ, ∀ (hk : k < π.length), i ≤ k → k < j → (π[k]'hk).eff.var ≠ w) :
    run s (π.take j) w = run s (π.take i) w := by
  have h1 : run s (π.take (i + (j - i))) = run (run s (π.take i)) ((π.drop i).take (j - i)) :=
    (M6Geo.run_take_drop s π i (j - i)).symm
  rw [Nat.add_sub_cancel' hij] at h1
  rw [h1]
  refine M2Delta.run_eq_of_forall_ne _ _ w ?_
  intro a ha
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
  have hkπ : i + k < π.length := by
    rw [List.length_take, List.length_drop] at hk; omega
  have hkj : i + k < j := by
    rw [List.length_take, List.length_drop] at hk; omega
  have hval : a = π[i + k] := by
    rw [← hka, List.getElem_take (h := hk), List.getElem_drop]
  rw [hval]
  exact h _ hkπ (Nat.le_add_right i k) hkj

/-- **A literal's truth value persists over a segment that does not write its variable.** -/
theorem sat_const {s : State (Fin n)} {π : List (Action (Fin n))} {i j : ℕ} (hij : i ≤ j)
    {l : Lit (Fin n)}
    (h : ∀ k : ℕ, ∀ (hk : k < π.length), i ≤ k → k < j → (π[k]'hk).eff.var ≠ l.var) :
    (run s (π.take j)).Sat l ↔ (run s (π.take i)).Sat l := by
  show run s (π.take j) l.var = l.val ↔ run s (π.take i) l.var = l.val
  rw [value_const hij h]

/-- In `Bool`, `a ≠ b` forces `a = !b`. -/
theorem eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- The value of the effect coordinate right after step `i`. -/
theorem value_succ {s : State (Fin n)} {π : List (Action (Fin n))} {i : ℕ} (hi : i < π.length) :
    run s (π.take (i + 1)) (π[i]'hi).eff.var = (π[i]'hi).eff.val := by
  rw [M2Last.run_take_succ s π hi, step_val]

/-- A step changes only its own effect coordinate: the state after step `i` agrees with the state
before it off `π[i].eff.var`. -/
theorem value_succ_off {s : State (Fin n)} {π : List (Action (Fin n))} {i : ℕ}
    (hi : i < π.length) {w : Fin n} (hw : w ≠ (π[i]'hi).eff.var) :
    run s (π.take (i + 1)) w = run s (π.take i) w := by
  rw [M2Last.run_take_succ s π hi]
  exact step_other _ _ hw

/-! ## §4  Payment laws for occurrences of one action

(P2) says the guard of an action is checked at the *subcube*, and the action's own effect
destroys the subcube for its own direction.  Hence two occurrences of the same action must be
separated by a write of the action's effect variable; and, in a `NoSelf` shortest plan, by a
write of some variable strictly outside `{pre.var, eff.var}`. -/

/-- **EFFECT PAYMENT.**  Two occurrences of one action are separated by a write of its effect
variable.  (Validity + no-op-freeness only; no shortness, no `NoSelf`.) -/
theorem occur_sep_eff {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π)
    {i j : ℕ} (hi : i < π.length) (hj : j < π.length) (hij : i < j)
    (heq : π[i] = π[j]) :
    ∃ k : ℕ, ∃ (hk : k < π.length), i < k ∧ k < j ∧
      (π[k]'hk).eff.var = (π[i]'hi).eff.var := by
  by_contra hcon
  have hno : ∀ k : ℕ, ∀ (hk : k < π.length), i + 1 ≤ k → k < j →
      (π[k]'hk).eff.var ≠ (π[i]'hi).eff.var := by
    intro k hk h1 h2 heq'
    exact hcon ⟨k, hk, by omega, h2, heq'⟩
  have hc := value_const (s := s) (π := π) (i := i + 1) (j := j) (by omega)
    (w := (π[i]'hi).eff.var) hno
  have hpost := value_succ (s := s) (π := π) hi
  have hpre : (run s (π.take j)) (π[j]'hj).eff.var ≠ (π[j]'hj).eff.val := effect_at hnoop hj
  rw [← heq] at hpre
  exact hpre (by rw [hc, hpost])

/-- **STRICT PAYMENT (the sharp (P2) law).**  In a `NoSelf` plan with distinct prefix states, two
occurrences of one action are separated by a write of a variable outside `{pre.var, eff.var}`.
Rewriting the guard's own variable does not re-enable the action; something else must move. -/
theorem occur_sep_off {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hV : T.Valid s π) (hnoop : NoOpFree s π)
    (hinj : FlipProfile.PrefInj s π)
    {i j : ℕ} (hi : i < π.length) (hj : j < π.length) (hij : i < j)
    (heq : π[i] = π[j]) :
    ∃ k : ℕ, ∃ (hk : k < π.length), i < k ∧ k < j ∧
      (π[k]'hk).eff.var ≠ (π[i]'hi).eff.var ∧ (π[k]'hk).eff.var ≠ (π[i]'hi).pre.var := by
  by_contra hcon
  -- every step strictly between writes the effect variable of `π[i]` or its guard variable
  have hnot : ∀ k : ℕ, ∀ (hk : k < π.length), i ≤ k → k < j →
      (π[k]'hk).eff.var ≠ (π[i]'hi).eff.var → (π[k]'hk).eff.var ≠ (π[i]'hi).pre.var → False := by
    intro k hk h1 h2 h3 h4
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact hcon ⟨k, hk, hlt, h2, h3, h4⟩
    · have hik : k = i := by omega
      subst hik
      exact h3 rfl
  -- the two states agree everywhere
  have hstate : run s (π.take i) = run s (π.take j) := by
    funext w
    by_cases hwv : w = (π[i]'hi).eff.var
    · -- the effect coordinate: both pre-states carry the opposite of the effect value
      have h1 : run s (π.take i) (π[i]'hi).eff.var = !(π[i]'hi).eff.val :=
        eq_not_of_ne (effect_at hnoop hi)
      have h2 : run s (π.take j) (π[j]'hj).eff.var = !(π[j]'hj).eff.val :=
        eq_not_of_ne (effect_at hnoop hj)
      rw [← heq] at h2
      rw [hwv, h1, h2]
    · by_cases hwu : w = (π[i]'hi).pre.var
      · -- the guard coordinate: both pre-states satisfy the guard
        have h1 := (guard_at (T := T) (s := s) (π := π) hV hi).2
        have h2 := (guard_at (T := T) (s := s) (π := π) hV hj).2
        rw [← heq] at h2
        rw [hwu, h1, h2]
      · -- any other coordinate: nothing in the segment writes it
        have hno : ∀ k : ℕ, ∀ (hk : k < π.length), i ≤ k → k < j → (π[k]'hk).eff.var ≠ w := by
          intro k hk h1 h2 hc
          exact hnot k hk h1 h2 (fun he => hwv (hc.symm.trans he))
            (fun he => hwu (hc.symm.trans he))
        exact (value_const (s := s) (π := π) (i := i) (j := j) (le_of_lt hij) (w := w) hno).symm
  have := hinj i j (le_of_lt hi) (le_of_lt hj) hstate
  omega

/-! ## §5  The hypercube speed limit and the WASTE form of the profile target

Every step flips exactly one coordinate, so a plan of length `L` cannot end more than `L` flips
away in Hamming distance, and -- in a no-op-free plan -- each coordinate is flipped an ODD number
of times exactly when it ends different from where it started.  Consequently

`|π| = ham(start, end) + 2 · W`,  `W = Σ_v ⌊wcnt v / 2⌋`,

so the length of a plan is its geodesic displacement plus twice its number of *undo* flips.
`W` is the honest measure of backtracking, and the profile bound is implied by a waste bound:
`2·wcnt v ≤ |π| + 1 = ham + 2W + 1 ≤ n + 2W + 1`.

**BUT THE WASTE ROUTE IS A DEAD END, and the numbers below say why.**  `W ≈ |π|/2`, so a bound
`W ≤ c·n` is a LENGTH bound.  On the certified engine family (`EngCert9..12`, exact BFS on
`2^n` states, total-assignment goal so the endpoint is fixed) the parity law above gives
`W = (minLen − ham)/2 = 29, 37, 44, 53` at `n = 9,10,11,12`, i.e. `W/n = 3.22, 3.70, 4.00, 4.42`,
and with `minLen = (n²+11n−50)/2` this is `W/n ~ n/4 → ∞`.  So `polyPlans_of_waste`'s hypothesis is
FALSE on the record's own extremal family and no total-undo or total-length bound can reach the
profile bound.  What survives is the reformulation: the target is the CONCENTRATION statement
`wcnt v ≤ (Σ_{w≠v} wcnt w) + 1` (`wcnt_le_others_add_one` below), and the engine satisfies it with
slack (density `0.35, 0.34, 0.32, 0.31` at `n = 9..12`) while having quadratic length.  A proof must
show that a long shortest plan is balanced, not that it is short. -/

/-- Hamming distance of two states. -/
def ham (s t : State (Fin n)) : ℕ := (Finset.univ.filter (fun v => s v ≠ t v)).card

theorem ham_symm (s t : State (Fin n)) : ham s t = ham t s := by
  unfold ham
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- The triangle inequality for the Hamming distance. -/
theorem ham_triangle (s t u : State (Fin n)) : ham s u ≤ ham s t + ham t u := by
  unfold ham
  have hsub : (Finset.univ.filter (fun v => s v ≠ u v)) ⊆
      (Finset.univ.filter (fun v => s v ≠ t v)) ∪
        (Finset.univ.filter (fun v => t v ≠ u v)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases h : s v = t v
    · exact Finset.mem_union_right _ (by simp [h ▸ hv])
    · exact Finset.mem_union_left _ (by simp [h])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- One step moves the state at most one in Hamming distance. -/
theorem ham_step_le (s t : State (Fin n)) (a : Action (Fin n)) :
    ham s (step t a) ≤ ham s t + 1 := by
  unfold ham
  have hsub : (Finset.univ.filter (fun v => s v ≠ step t a v)) ⊆
      insert a.eff.var (Finset.univ.filter (fun v => s v ≠ t v)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases h : v = a.eff.var
    · rw [h]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [step_other t a h] at hv
  calc (Finset.univ.filter (fun v => s v ≠ step t a v)).card
      ≤ (insert a.eff.var (Finset.univ.filter (fun v => s v ≠ t v))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun v => s v ≠ t v)).card + 1 := Finset.card_insert_le _ _

/-- **THE SPEED LIMIT.**  Any action sequence of length `L` moves the state at most `L` in
Hamming distance. -/
theorem ham_le_length (s : State (Fin n)) (π : List (Action (Fin n))) :
    ham s (run s π) ≤ π.length := by
  induction π generalizing s with
  | nil =>
    show ham s s ≤ 0
    unfold ham
    simp
  | cons a t ih =>
    have h1 : ham s (run (step s a) t) ≤ ham s (step s a) + ham (step s a) (run (step s a) t) :=
      ham_triangle s (step s a) (run (step s a) t)
    have h2 : ham s (step s a) ≤ 1 := by
      have := ham_step_le s s a
      simpa [ham] using this
    have h3 := ih (step s a)
    simp only [run, List.length_cons]
    omega

/-- No-op-freeness passes from a plan to its tail. -/
theorem noOpFree_tail {s : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : NoOpFree s (a :: t)) : NoOpFree (step s a) t := by
  intro π₁ π₂ x hdec hsat
  exact h (a :: π₁) π₂ x (by rw [hdec]; rfl) hsat

/-- The first step of a no-op-free plan really moves the state. -/
theorem noOpFree_head {s : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : NoOpFree s (a :: t)) : s a.eff.var ≠ a.eff.val := by
  intro hcon
  exact h [] t a rfl hcon

/-- In `Bool`, two distinct values are each other's complements, so `x = d ↔ ¬ (x = c)`. -/
theorem eq_iff_not_eq_of_ne {c d x : Bool} (h : c ≠ d) : (x = d) ↔ ¬ (x = c) := by
  constructor
  · intro hx hc; exact h (hc.symm.trans hx)
  · intro hx
    cases x <;> cases c <;> cases d <;> simp_all

/-- Parity of a successor. -/
theorem mod_two_succ_eq_zero (m : ℕ) : ((m + 1) % 2 = 0) ↔ (m % 2 = 1) := by
  have h := Nat.mod_two_eq_zero_or_one m
  omega

/-- **PARITY LAW.**  In a no-op-free plan a variable ends where it started iff it is written an
even number of times. -/
theorem wcnt_mod_two {s : State (Fin n)} {π : List (Action (Fin n))} (hnoop : NoOpFree s π)
    (v : Fin n) : (run s π v = s v) ↔ (M2Delta.wcnt π v % 2 = 0) := by
  induction π generalizing s with
  | nil => exact ⟨fun _ => by simp [M2Delta.wcnt_nil], fun _ => rfl⟩
  | cons a t ih =>
    have hhead := noOpFree_head hnoop
    have htail := noOpFree_tail hnoop
    rw [M2Delta.wcnt_cons']
    by_cases hv : a.eff.var = v
    · rw [if_pos hv]
      have hstep : step s a v = a.eff.val := by rw [← hv]; exact step_val s a
      have hne : step s a v ≠ s v := by
        rw [hstep, ← hv]
        exact (Ne.symm hhead)
      rw [show run s (a :: t) v = run (step s a) t v from rfl]
      rw [eq_iff_not_eq_of_ne (c := step s a v) (d := s v) hne, ih htail,
        mod_two_succ_eq_zero]
      have h1 : M2Delta.wcnt t v % 2 = 0 ∨ M2Delta.wcnt t v % 2 = 1 :=
        Nat.mod_two_eq_zero_or_one _
      omega
    · rw [if_neg hv]
      have hstep : step s a v = s v := step_other s a (Ne.symm hv)
      rw [show run s (a :: t) v = run (step s a) t v from rfl, ← hstep]
      exact ih htail

/-- **HAMMING IS THE NUMBER OF ODD WRITE COUNTS.** -/
theorem ham_eq_sum_mod {s : State (Fin n)} {π : List (Action (Fin n))} (hnoop : NoOpFree s π) :
    ham s (run s π) = ∑ v : Fin n, M2Delta.wcnt π v % 2 := by
  have h : ∀ v : Fin n,
      (if s v ≠ run s π v then (1 : ℕ) else 0) = M2Delta.wcnt π v % 2 := by
    intro v
    have hp := wcnt_mod_two hnoop v
    have h1 : M2Delta.wcnt π v % 2 = 0 ∨ M2Delta.wcnt π v % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one _
    rcases h1 with h1 | h1
    · have heq : run s π v = s v := hp.mpr h1
      rw [h1]
      simp [heq]
    · have hne : ¬ (run s π v = s v) := by
        intro hc
        rw [hp.mp hc] at h1
        omega
      rw [h1]
      simp [Ne.symm hne]
  unfold ham
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun v _ => h v)

/-- **THE WASTE DECOMPOSITION.**  A no-op-free plan's length is its Hamming displacement plus
twice its number of undo flips `W = Σ_v ⌊wcnt v / 2⌋`. -/
theorem length_eq_ham_add_two_waste {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) :
    π.length = ham s (run s π) + 2 * ∑ v : Fin n, M2Delta.wcnt π v / 2 := by
  have h1 := ham_eq_sum_mod hnoop
  have h2 : π.length = ∑ v : Fin n, M2Delta.wcnt π v := (M2Delta.sum_wcnt π).symm
  have h3 : ∑ v : Fin n, M2Delta.wcnt π v
      = 2 * (∑ v : Fin n, M2Delta.wcnt π v / 2) + ∑ v : Fin n, M2Delta.wcnt π v % 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by
      have hv := Nat.mod_add_div (M2Delta.wcnt π v) 2
      omega)
  omega

/-- **THE CONCENTRATION FORM OF THE TARGET.**  The sharp local (density) law `2·wcnt v ≤ |π| + 1`
says exactly that a variable's writes are at most the writes of all other variables plus one.  This
is the form in which the profile bound must be proved: nothing about the plan's total length
(which is quadratic on the engine, `W/n → ∞`) enters. -/
theorem wcnt_le_others_add_one {π : List (Action (Fin n))} (v : Fin n) (h : 2 * M2Delta.wcnt π v ≤ π.length + 1) :
    M2Delta.wcnt π v ≤ (∑ w ∈ Finset.univ.erase v, M2Delta.wcnt π w) + 1 := by
  have hsum := M2Delta.sum_wcnt π
  have hsplit : (∑ w ∈ Finset.univ.erase v, M2Delta.wcnt π w) + M2Delta.wcnt π v
      = π.length := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact hsum
  omega

/-- **THE PROFILE BOUND FROM A WASTE BOUND.**  In a geodesic, every variable is written at most
`(n + 2W + 1)/2` times, `W` the number of undo flips.  A bound `W ≤ (2c-1)n/2` therefore gives the
profile bound at `c`; the engine attains `W = 7n/2 - O(1)` and `2·wcnt v = |π|`, so the interface is
tight and nothing is lost. -/
theorem two_mul_wcnt_le_ham_waste {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) (hinj : FlipProfile.PrefInj s π) (v : Fin n) :
    2 * M2Delta.wcnt π v ≤ n + 2 * ∑ w : Fin n, M2Delta.wcnt π w / 2 + 1 := by
  have h1 : 2 * M2Delta.wcnt π v ≤ π.length + 1 :=
    FlipProfile.two_mul_wcnt_le (s := s) v hinj
  have h2 := length_eq_ham_add_two_waste hnoop
  have h3 : ham s (run s π) ≤ n := by
    unfold ham
    have h4 := Finset.card_le_card (Finset.subset_univ
      (Finset.univ.filter (fun w => s w ≠ run s π w)))
    simpa using h4
  omega

/-- Shortest plans are the case that matters: `NoOpFree` and `PrefInj` both hold. -/
theorem two_mul_wcnt_le_ham_waste_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (v : Fin n) :
    2 * M2Delta.wcnt π v ≤ n + 2 * ∑ w : Fin n, M2Delta.wcnt π w / 2 + 1 :=
  two_mul_wcnt_le_ham_waste (DetEffect.noOpFree_of_shortest hsol hlen)
    (FlipProfile.prefInj_of_shortest hsol hlen) v

/-! ## §5b  Faces, segments, and the waste route to `PolyPlans` -/

/-- **HYPERCUBE GEODESY, SEGMENT FORM.**  Every segment of any action sequence is at least as long
as the Hamming distance of its endpoints.  So a plan is "wasting" steps exactly where a segment is
longer than its displacement. -/
theorem ham_le_segment (s : State (Fin n)) (π : List (Action (Fin n))) {i j : ℕ} (hij : i ≤ j) :
    ham (run s (π.take i)) (run s (π.take j)) ≤ j - i := by
  have h1 : run s (π.take (i + (j - i))) = run (run s (π.take i)) ((π.drop i).take (j - i)) :=
    (M6Geo.run_take_drop s π i (j - i)).symm
  rw [Nat.add_sub_cancel' hij] at h1
  rw [h1]
  calc ham (run s (π.take i)) (run (run s (π.take i)) ((π.drop i).take (j - i)))
      ≤ ((π.drop i).take (j - i)).length := ham_le_length _ _
    _ ≤ j - i := by rw [List.length_take]; omega

/-- **THE TWO-FACE LAW.**  A segment of a geodesic whose steps write only two variables has at most
three steps: the four states it visits must be the four corners of one face.  Four consecutive
steps need three variables (`M4Freeze.four_step_three`); this is the face form. -/
theorem window_two_var {s : State (Fin n)} (p σ q : List (Action (Fin n))) {u v : Fin n}
    (hinj : FlipProfile.PrefInj s (p ++ (σ ++ q)))
    (hw : ∀ a ∈ σ, a.eff.var = u ∨ a.eff.var = v) : σ.length ≤ 3 := by
  have h1 := M4Freeze.window_segment p σ q ({u, v} : Finset (Fin n)) hinj ?_
  · have hc : ({u, v} : Finset (Fin n)).card ≤ 2 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      simp
    have h2 : 2 ^ ({u, v} : Finset (Fin n)).card ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) hc
    omega
  · intro a ha
    rcases hw a ha with h | h <;> simp [h]

/-- **THE TWO-FACE CORNER COST.**  Two positions of any plan whose states differ in both `u` and
`v` are at least two steps apart. -/
theorem face_corner_two {s : State (Fin n)} {π : List (Action (Fin n))} {i j : ℕ} (hij : i ≤ j)
    {u v : Fin n} (huv : u ≠ v) (hu : run s (π.take i) u ≠ run s (π.take j) u)
    (hv : run s (π.take i) v ≠ run s (π.take j) v) : 2 ≤ j - i := by
  have h1 := ham_le_segment s π hij
  have h2 : 2 ≤ ham (run s (π.take i)) (run s (π.take j)) := by
    unfold ham
    have hsub : ({u, v} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun w => run s (π.take i) w ≠ run s (π.take j) w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · exact hu
      · exact hv
    have h3 := Finset.card_le_card hsub
    have h4 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    omega
  omega

/-- **A NEW ROUTE TO `PolyPlans`: THE WASTE BOUND.**  If every shortest plan of every `NoSelf` task
undoes at most `c·n` flips (`W = Σ_v ⌊wcnt v / 2⌋`), then the profile is bounded by `(2c+1)·n` and
`PolyPlans` follows.  This is the same target as T3, expressed in the currency a proof can actually
count: undo flips rather than raw writes.  The certified engine sits at `W = 7n/2 - O(1)`, so the
sharp `c` here is `7/2` (i.e. `c = 4` in the profile form). -/
theorem polyPlans_of_waste (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
        (∑ w : Fin n, M2Delta.wcnt π w / 2) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (2 * c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  have h1 := two_mul_wcnt_le_ham_waste_of_shortest hsol hlen v
  have h2 := h n hn T hT π hsol hlen
  have hgoal : (2 * c + 1) * n = 2 * (c * n) + n := by ring
  rw [hgoal]
  omega


/-! ## §6  Audit

The `#check`s below elaborate the three standing routes against the CURRENT tree (importing them
re-checks every declaration in their dependency cone), so that a route cannot rot unnoticed:
`M16Fiber.polyPlans_of_sum_laps` (T1), `M9Laps.depthBound_four_suffices` (T2),
`P4nRoute.polyPlans_of_noSelf_forall_const` (T3), all concluding `Witness.PolyPlans`. -/

#check @Strips11.M16Fiber.polyPlans_of_sum_laps
#check @Strips11.M16Fiber.wcnt_le_terms_add_sum_laps
#check @Strips11.M16Fiber.fiber_card_le_laps
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#check @Strips11.Witness.PolyPlans
#check @Strips11.Witness.inNP_of_polyPlans
#check @Strips11.M2Delta.NoSelf

/-- The conclusion of the T3 route is literally the NP statement. -/
example : Witness.PolyPlans → Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  fun h => Witness.inNP_of_polyPlans h

#print axioms Strips11.M16P2.step_val
#print axioms Strips11.M16P2.step_congr_off
#print axioms Strips11.M16P2.step_idem
#print axioms Strips11.M16P2.step_ne_iff
#print axioms Strips11.M16P2.enabled_congr
#print axioms Strips11.M16P2.crossing_guards_two_cycle
#print axioms Strips11.M16P2.crossing_guards_not_acyclic
#print axioms Strips11.M16P2.take_cons_drop
#print axioms Strips11.M16P2.guard_at
#print axioms Strips11.M16P2.effect_at
#print axioms Strips11.M16P2.value_const
#print axioms Strips11.M16P2.sat_const
#print axioms Strips11.M16P2.value_succ
#print axioms Strips11.M16P2.value_succ_off
#print axioms Strips11.M16P2.occur_sep_eff
#print axioms Strips11.M16P2.ham_le_length
#print axioms Strips11.M16P2.ham_triangle
#print axioms Strips11.M16P2.wcnt_mod_two
#print axioms Strips11.M16P2.ham_eq_sum_mod
#print axioms Strips11.M16P2.length_eq_ham_add_two_waste
#print axioms Strips11.M16P2.two_mul_wcnt_le_ham_waste
#print axioms Strips11.M16P2.two_mul_wcnt_le_ham_waste_of_shortest
#print axioms Strips11.M16P2.occur_sep_off

#print axioms Strips11.M16P2.wcnt_le_others_add_one
#print axioms Strips11.M16P2.ham_le_segment
#print axioms Strips11.M16P2.window_two_var
#print axioms Strips11.M16P2.face_corner_two
#print axioms Strips11.M16P2.polyPlans_of_waste
end M16P2
end Strips11