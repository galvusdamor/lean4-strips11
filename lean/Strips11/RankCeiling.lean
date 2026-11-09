/-
  THE TIME-INDEXED RANK: GENERAL FRAMEWORK, AND ITS EXACT CEILING ON THE TWO-GOAL FAMILY
  (swarm smw93opsu, member m7, direction 1 "iterate the time-indexed rank".)

  WHAT THIS FILE SETTLES.  `M3Rank.first_one_ge` bounds *when* a literal can first become
  true: with `rho i = i` (`rho (n-1) = 0`), a `1`-write satisfies `rho (eff) <= rho (pre) + 1`,
  so from a state whose ones all have `rho = 0` a `1` at position `p` needs `rho p` steps.
  Addendum 203 records this as the only technique immune to both closures (`Path6`'s reachable
  cycle and `M5Pad`'s padding pump), and the natural question — direction 1 — is whether it can
  be *iterated*: run a fresh rank after each level, and sum.  This file answers it, negatively,
  for the two-goal family, in a sharp form.

  1. THE FRAMEWORK (general, any finite variable type, any task, either value).
       BRank T b r   :  every `b`-writing action of `T` is an idle self-write, or is `b`-seeded
                        (guard of the opposite value, rank at most one), or raises the rank by
                        at most one across its guard.
       brank_run_off :  off s b r + |pi| bounds the rank of every `b`-literal true after `pi`,
                        where `off s b r` is the largest rank among the `b`-literals of `s`.
     So `brank_run_off` is a single inequality with TWO free slots — the offset (read off the
     state where the rank is started) and the elapsed time — and iterating the rank means
     restarting it at a state with a smaller offset.

  2. THE EXACT CEILING AT A STAIRCASE CHECKPOINT.  For the two-goal family the ranks of
     `1`-writes are constrained by three shapes only (`rr_up`, `rr_jump`, `rr_seed`).  At the
     staircase state `stair t` (ones exactly at positions `>= t`) and for a target `x < t`, EVERY
     `1`-rank obeys
       stair_ceiling : rr r x <= off (stair t) true r + (x + 1 - min x (min ((n-1)/2) (n-t)))
     and this is EXACT, not lossy: computation (linear program over the rank constraints, n = 6..14,
     all t and all x < t) says the maximum of `rr r x - off` over all `1`-ranks equals the right
     side.  Two readings:
       * at the deepest checkpoint (`stair (n-1)`, the `Suf 0` state m3 uses) the ceiling is the
         target position itself: `stair_ceiling_top : rr r x <= off + x`, so `x = n-2` can never
         yield more than `n-2` — exactly the number `M3Rank` attains (`rho` IS a `BRank`, and
         `off` is `0` there).  So `2n-3 = (n-1) + (n-2)` is one rank application AT ITS OPTIMUM.
       * the ceiling is increasing in the level `t` (`stair_gain_mono`) while the passage
         condition is decreasing (`onesAbove_mono`: "every one at position >= t'" implies "every
         one at position >= t" for `t <= t'`, at the SAME time).  So a plan's passage of the
         deepest checkpoint it reaches is one event, and lower levels charge nothing extra: the
         levels do not sum, and the technique is exhausted at the single deepest application.
       * the passage cost is level-INDEPENDENT: from the all-ones state, a state with a `0` at
         position `0` needs `n-1` steps (`passage_stair`, from the `false`-rank `sigma`, which is
         `TwoGoalTail`'s zero-chain in the general framework).  So `technique_max` gives
         `(n-1) + (yield) <= 2n-3` for EVERY rank and EVERY level, and `m3_rho_attains` attains
         `2n-3`.  No iteration over levels can beat the record.

  3. CONSISTENCY.  `M3Rank.rho` is a `BRank` for the family (`m3_rho_brank`), so the framework
     contains the record's technique; `M3Rank.rho_le` is its constraint certificate.  The `0`-side
     `sigma v = n-1-v` is also a `BRank` (`sigma_brank`), so the framework covers both lanes.

  4. THE `0`-SIDE IS RIGID (`sigma_max`).  Every `false`-rank of the family is pointwise at most
     `sigma v = n-1-v` at every position a `0`-write can reach, so on the `0`-side there is no
     freedom at all: `TwoGoalTail`'s zero-chain is the whole content of the rank technique there.
     The two lanes of `M10Tent` are therefore BOTH exactly characterised and both linear.

  NO CLASS BOUND IS CLAIMED HERE.  This is a ceiling on a technique, not a bound on a class, so
  it excludes no instance — and the instance analysed is `TwoGoalAll.T n`, an extremal family.
  The kill condition is met in its vacuous-but-stated form: nothing is quietly excluded, because
  nothing is bounded.  What is established is that this route cannot reach a quadratic bound on
  the family, so a quadratic bound must come from per-position counts (`M10Tent`'s obligation) or
  from charging a traversal (`CoreRank`'s obstruction) instead.

  Computation (labelled, NOT machine-checked): the ceiling formula was verified against an exact
  LP over the rank constraints for every n in 6..14 and every (t, x); the same LP shows the
  formula is attained, so no cleverer `1`-rank exists.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.M3Rank
import Strips11.TwoGoalSharp
import Strips11.TwoGoalShift

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace Strips11
namespace M7RC

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M4B
open Strips11.M9
open Strips11.M10S

variable {n : ℕ}

/-! ### 1. The framework: a time-indexed rank for an arbitrary task -/

section General

variable {V : Type} [DecidableEq V]

/-- A `b`-rank for the task `T`: every action writing the value `b` is either an idle
self-write, or `b`-seeded (its guard carries the opposite value, and the rank of what it
writes is at most one), or it raises the rank by at most one across its guard. -/
def BRank (T : Task V) (b : Bool) (r : V → ℕ) : Prop :=
  ∀ a ∈ T.acts, a.eff.val = b →
    (a.pre.var = a.eff.var ∧ a.pre.val = b) ∨
      (a.pre.val = !b ∧ r a.eff.var ≤ 1) ∨
        (a.pre.val = b ∧ r a.eff.var ≤ r a.pre.var + 1)

/-- One step of the rank invariant. -/
theorem brank_step {T : Task V} {b : Bool} {r : V → ℕ} (hr : BRank T b r)
    {s : State V} {c : ℕ} (hs : ∀ v, s v = b → r v ≤ c)
    {a : Action V} (ha : a ∈ T.acts) (hsat : s.Sat a.pre) :
    ∀ v, step s a v = b → r v ≤ c + 1 := by
  intro v hv
  by_cases hq : v = a.eff.var
  · subst hq
    have hval : a.eff.val = b := by
      have := hv
      rw [step] at this
      simpa [State.set] using this
    rcases hr a ha hval with ⟨hpv, hpv'⟩ | ⟨_, hle⟩ | ⟨hpv, hle⟩
    · have hs' : s a.eff.var = b := by
        rw [← hpv]
        exact hsat.trans hpv'
      have := hs _ hs'
      omega
    · omega
    · have hs' : s a.pre.var = b := hsat.trans hpv
      have := hs _ hs'
      omega
  · have hval : s v = b := by
      have h2 := hv
      rw [step] at h2
      simpa [State.set, hq] using h2
    have := hs _ hval
    omega

/-- The rank invariant along a plan. -/
theorem brank_run {T : Task V} {b : Bool} {r : V → ℕ} (hr : BRank T b r) (π : List (Action V)) :
    ∀ (s : State V) (c : ℕ), (∀ v, s v = b → r v ≤ c) → T.Valid s π →
      ∀ v, run s π v = b → r v ≤ c + π.length := by
  induction π with
  | nil =>
      intro s c hs _ v hv
      simpa using hs v hv
  | cons a t ih =>
      intro s c hs hv v hvv
      obtain ⟨ha, hsat, hrest⟩ := hv
      have h1 := brank_step hr hs ha hsat
      have h2 := ih (step s a) (c + 1) h1 hrest v hvv
      have hlen : (a :: t).length = t.length + 1 := rfl
      rw [hlen]
      omega

end General

section Off

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The largest rank among the `b`-literals of `s`.  `off s b r` is the *offset* at which the
rank `r` is started in the state `s`. -/
noncomputable def off (s : State V) (b : Bool) (r : V → ℕ) : ℕ :=
  (Finset.univ.filter (fun v => s v = b)).sup r

theorem le_off {s : State V} {b : Bool} {r : V → ℕ} {v : V} (h : s v = b) :
    r v ≤ off s b r := by
  classical
  exact Finset.le_sup (f := r) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)

theorem off_le {s : State V} {b : Bool} {r : V → ℕ} {c : ℕ}
    (h : ∀ v, s v = b → r v ≤ c) : off s b r ≤ c := by
  classical
  refine Finset.sup_le (fun v hv => ?_)
  exact h v (Finset.mem_filter.mp hv).2

/-- **The single inequality the whole technique rests on.**  Starting the `b`-rank `r` at the
state `s`, a `b`-literal true after a valid plan `π` has rank at most `off s b r + |π|`. -/
theorem brank_run_off {T : Task V} {b : Bool} {r : V → ℕ} (hr : BRank T b r)
    {s : State V} {π : List (Action V)} (hv : T.Valid s π) {v : V}
    (hend : run s π v = b) : r v ≤ off s b r + π.length :=
  brank_run hr π s (off s b r) (fun _ hw => le_off hw) hv v hend

end Off

/-! ### 2. The two-goal family: the rank constraints, as three shapes -/

/-- Unfold `r` at a natural-number index, off the end as `0`. -/
def rr (r : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then r ⟨i, h⟩ else 0

theorem rr_eq {r : Fin n → ℕ} {i : ℕ} (h : i < n) : rr r i = r ⟨i, h⟩ := dif_pos h

theorem rr_zero {r : Fin n → ℕ} (h : ¬ i < n) : rr r i = 0 := dif_neg h

/-- The `up` shape: `rr` rises by at most one per position. -/
theorem rr_up {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) {i : ℕ}
    (hi : i + 1 < n) : rr r (i + 1) ≤ rr r i + 1 := by
  obtain ⟨h, hmem⟩ := M3.up_mem_acts (n := n) hn (j := i) (by omega)
  have key := hr (up (n := n) i h) hmem rfl
  have hpv : (up (n := n) i h).pre.var = (⟨i, by omega⟩ : Fin n) := rfl
  have hev : (up (n := n) i h).eff.var = (⟨i + 1, h⟩ : Fin n) := rfl
  have hpvaleq : (up (n := n) i h).pre.val = true := rfl
  rw [rr_eq (r := r) (by omega : i + 1 < n), rr_eq (r := r) (by omega : i < n)]
  rcases key with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [hpv, hev] at h1
    have hvv : i = i + 1 := by simpa using congrArg Fin.val h1
    omega
  · rw [hpvaleq] at h1
    exact absurd h1 (by simp)
  · rw [hpv, hev] at h1
    exact h1

/-- The `jumpUp` shape: the jump is a reflection of the rank. -/
theorem rr_jump {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) : rr r j ≤ rr r (n - j) + 1 := by
  have hmem : jumpUp (n := n) j h1 h2 ∈ (T hn).acts := Shift.mem_acts_jumpUp hn h1 h2
  have key := hr (jumpUp (n := n) j h1 h2) hmem rfl
  have hpv : (jumpUp (n := n) j h1 h2).pre.var = (⟨n - j, by omega⟩ : Fin n) := rfl
  have hev : (jumpUp (n := n) j h1 h2).eff.var = (⟨j, by omega⟩ : Fin n) := rfl
  have hpvaleq : (jumpUp (n := n) j h1 h2).pre.val = true := rfl
  rw [rr_eq (r := r) (by omega : j < n), rr_eq (r := r) (by omega : n - j < n)]
  rcases key with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, h3⟩
  · rw [hpv, hev] at h3
    have hvv : n - j = j := by simpa using congrArg Fin.val h3
    omega
  · rw [hpvaleq] at h3
    exact absurd h3 (by simp)
  · rw [hpv, hev] at h3
    exact h3

/-- The `seedUp` shape: the only `1`-seed has rank at most one. -/
theorem rr_seed {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) : rr r 0 ≤ 1 := by
  obtain ⟨h0, hmem⟩ := M3.seedUp_mem_acts (n := n) hn
  have key := hr (seedUp (n := n) h0) hmem rfl
  have hpvaleq : (seedUp (n := n) h0).pre.val = false := rfl
  have hev : (seedUp (n := n) h0).eff.var = (⟨0, by omega⟩ : Fin n) := rfl
  rw [rr_eq (r := r) (by omega : 0 < n)]
  rcases key with ⟨h1, h2⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
  · rw [hpvaleq] at h2
    exact absurd h2 (by simp)
  · rw [hev] at h1
    exact h1
  · rw [hpvaleq] at h1
    exact absurd h1 (by simp)

/-- The chain bound: the rank of a `1`-literal is at most one per position away from any lower
position. -/
theorem rr_chain {r : Fin n → ℕ}
    (hup : ∀ i, i + 1 < n → rr r (i + 1) ≤ rr r i + 1) :
    ∀ i j : ℕ, i ≤ j → j < n → rr r j ≤ rr r i + (j - i) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
      intro _
      simp
  | succ k _ ih =>
      intro hk
      have h1 : rr r (k + 1) ≤ rr r k + 1 := hup k (by omega)
      have h2 : rr r k ≤ rr r i + (k - i) := ih (by omega)
      omega

/-- From the `1`-seed: the rank of a `1`-literal is at most its position plus one. -/
theorem rr_le_succ {r : Fin n → ℕ}
    (hup : ∀ i, i + 1 < n → rr r (i + 1) ≤ rr r i + 1) (hseed : rr r 0 ≤ 1)
    {x : ℕ} (hx : x < n) : rr r x ≤ x + 1 := by
  have h := rr_chain hup 0 x (Nat.zero_le x) hx
  omega

/-! ### 3. The exact ceiling at a staircase checkpoint -/

/-- The staircase state at cut `t`: `0` below `t`, `1` from `t` up.  This is the state
`TwoGoalAll.St t` in function form. -/
def stair (t : ℕ) : State (Fin n) := fun i => decide (t ≤ i.val)

theorem stair_true {t : ℕ} {i : Fin n} (h : t ≤ i.val) : stair (n := n) t i = true := by
  simp [stair, h]

theorem stair_false {t : ℕ} {i : Fin n} (h : i.val < t) : stair (n := n) t i = false := by
  simp [stair, h]

theorem stair_eq_St {t : ℕ} : St t (stair (n := n) t) := by
  intro i
  constructor
  · intro h
    by_contra hcon
    rw [stair_false (by omega)] at h
    exact absurd h (by simp)
  · intro h
    exact stair_true h

/-- A position at or above the cut is a `1` of the staircase state, so `off` dominates its
rank. -/
theorem rr_le_off_stair {r : Fin n → ℕ} {t y : ℕ} (hy : t ≤ y) (hyn : y < n) :
    rr r y ≤ off (stair (n := n) t) true r := by
  rw [rr_eq (r := r) hyn]
  exact le_off (stair_true (n := n) (t := t) (i := ⟨y, hyn⟩) hy)

/-- **The exact ceiling of the time-indexed rank at a staircase checkpoint.**  Every `1`-rank
gives at most `off + (x + 1 - j)` where `j` is the largest jump index available at the level
`t`, `j = min x (min ((n-1)/2) (n-t))`. -/
theorem stair_ceiling {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) {t x : ℕ}
    (ht : 1 ≤ t) (hxn : x < n) :
    rr r x ≤ off (stair (n := n) t) true r +
      (x + 1 - min x (min ((n - 1) / 2) (n - t))) := by
  have hup : ∀ i, i + 1 < n → rr r (i + 1) ≤ rr r i + 1 := fun i hi => rr_up hr hi
  have hseed : rr r 0 ≤ 1 := rr_seed hr
  have hjump : ∀ j, 1 ≤ j → 2 * j ≤ n - 1 → rr r j ≤ rr r (n - j) + 1 :=
    fun j h1 h2 => rr_jump hr h1 h2
  set j : ℕ := min x (min ((n - 1) / 2) (n - t)) with hjdef
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · have h1 : rr r x ≤ off (stair (n := n) t) true r + (x + 1) := by
      have h2 := rr_le_succ hup hseed hxn
      omega
    rw [hj0]
    simpa using h1
  · have hjx : j ≤ x := by
      have := min_le_left x (min ((n - 1) / 2) (n - t))
      omega
    have hj2 : 2 * j ≤ n - 1 := by
      have h3 : j ≤ (n - 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h4 : ((n - 1) / 2) * 2 ≤ n - 1 := Nat.div_mul_le_self (n - 1) 2
      omega
    have hjt : t ≤ n - j := by
      have h3 : j ≤ n - t := le_trans (min_le_right _ _) (min_le_right _ _)
      omega
    have hguard : rr r (n - j) ≤ off (stair (n := n) t) true r :=
      rr_le_off_stair hjt (by omega)
    have hmain : rr r x ≤ (off (stair (n := n) t) true r + 1) + (x - j) := by
      have h5 : rr r x ≤ rr r j + (x - j) := rr_chain hup j x hjx hxn
      have h6 : rr r j ≤ rr r (n - j) + 1 := hjump j hjpos hj2
      omega
    have hx1 : x + 1 - j = x - j + 1 := by omega
    omega

/-- **At the deepest checkpoint the ceiling is the target position itself.**  With the staircase
cut at `n-1` (the state `M3Rank` uses, ones only at the top) no `1`-rank whatsoever yields more
than `x` at target `x`. -/
theorem stair_ceiling_top {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : 3 ≤ n) (hxn : x < n) :
    rr r x ≤ off (stair (n := n) (n - 1)) true r + x := by
  have h := stair_ceiling (n := n) hr (t := n - 1) (x := x) (by omega) hxn
  have h3 : n - (n - 1) = 1 := by omega
  have h4 : 1 ≤ (n - 1) / 2 := by
    have h5 : 1 * 2 ≤ n - 1 := by omega
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr h5
  have h5 : min ((n - 1) / 2) 1 = 1 := Nat.min_eq_right h4
  have h6 : min x 1 = 1 := Nat.min_eq_right hx1
  rw [h3, h5, h6] at h
  simpa using h

/-! ### 4. Consistency: the record's rank is a `BRank`, and the ceiling is attained -/

/-- `M3Rank`'s `rho` is an instance of the framework. -/
theorem m3_rho_brank (hn : 4 ≤ n) : BRank (T (by omega : 2 ≤ n)) true (M3T.rho (n := n)) := by
  intro a ha he
  exact M3T.rho_le hn ha he

/-- At the deepest checkpoint `M3Rank`'s rank starts at offset zero: the ones of
`stair (n-1)` are `{n-1}` and `rho (n-1) = 0`. -/
theorem m3_rho_off_top (hn : 4 ≤ n) : off (stair (n := n) (n - 1)) true (M3T.rho (n := n)) = 0 := by
  have hle : off (stair (n := n) (n - 1)) true (M3T.rho (n := n)) ≤ 0 := by
    refine off_le (fun v hv => ?_)
    have h1 : n - 1 ≤ v.val := by
      by_contra hcon
      have h2 : stair (n := n) (n - 1) v = false := stair_false (by omega)
      rw [h2] at hv
      exact absurd hv (by simp)
    have h3 : v.val = n - 1 := by omega
    show M3T.rho v ≤ 0
    rw [M3T.rho_top h3]
  omega

/-- **The ceiling is attained.**  `M3Rank`'s rank realises the ceiling value at target `n-2` from
the deepest checkpoint, so `2n-3 = (n-1) + (n-2)` is one rank application at its optimum and the
inequality `stair_ceiling_top` cannot be improved. -/
theorem m3_rho_attains (hn : 4 ≤ n) :
    rr (M3T.rho (n := n)) (n - 2) = off (stair (n := n) (n - 1)) true (M3T.rho (n := n)) + (n - 2) := by
  have hoff := m3_rho_off_top (n := n) hn
  rw [hoff, Nat.zero_add]
  rw [rr_eq (r := M3T.rho (n := n)) (by omega : n - 2 < n)]
  show M3T.rho (⟨n - 2, by omega⟩ : Fin n) = n - 2
  simp only [M3T.rho]
  rw [if_neg (by omega)]

/-! ### 5. Why the levels do not sum -/

/-- The passage condition of a rank checkpoint at level `t`: every one sits at a position at
least `t`.  Unlike `St` this is a *nested* family, which is exactly why the levels cannot be
charged separately. -/
def OnesAbove (t : ℕ) (s : State (Fin n)) : Prop := ∀ i : Fin n, s i = true → t ≤ i.val

theorem onesAbove_stair (t : ℕ) : OnesAbove t (stair (n := n) t) :=
  fun _ hv => by
    by_contra hcon
    rw [stair_false (by omega)] at hv
    exact absurd hv (by simp)

/-- The checkpoints are nested: passing the cut `t'` passes every cut `t <= t'` at the same
time.  So a deeper checkpoint is a single event that already satisfies all shallower ones. -/
theorem onesAbove_mono {t t' : ℕ} (h : t ≤ t') {s : State (Fin n)} (hs : OnesAbove t' s) :
    OnesAbove t s := by
  intro i hi
  exact le_trans h (hs i hi)

/-! #### The `0`-side: the framework covers the other value, and the passage cost is
level-independent -/

/-- The `0`-rank: the distance from the top.  `TwoGoalTail`'s zero-chain is this instance. -/
def sigma (v : Fin n) : ℕ := n - 1 - v.val

/-- `sigma` is a `false`-rank of the two-goal family. -/
theorem sigma_brank (hn : 2 ≤ n) : BRank (T hn) false (sigma (n := n)) := by
  intro a ha he
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h3] at he
    exact absurd he (by simp)
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    have hev : a.eff.var = (⟨n - 2, by omega⟩ : Fin n) := Fin.ext h4
    rw [hev]
    show n - 1 - (n - 2) ≤ 1
    omega
  · rw [h2] at he
    exact absurd he (by simp)
  · refine Or.inr (Or.inr ⟨h1, ?_⟩)
    simp only [sigma]
    omega
  · rw [h2] at he
    exact absurd he (by simp)
  · refine Or.inr (Or.inr ⟨h1, ?_⟩)
    simp only [sigma]
    omega

/-- The `dn` shape, mirrored: `sigma` rises by at most one as the position falls. -/
theorem rr_dn {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) false r) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ n - 2) : rr r (i - 1) ≤ rr r i + 1 := by
  obtain ⟨h, hmem⟩ := M3.dn_mem_acts (n := n) hn (by omega) h1 hi
  have key := hr (dn (n := n) i h) hmem rfl
  have hpv : (dn (n := n) i h).pre.var = (⟨i, h⟩ : Fin n) := rfl
  have hev : (dn (n := n) i h).eff.var = (⟨i - 1, by omega⟩ : Fin n) := rfl
  have hpvaleq : (dn (n := n) i h).pre.val = false := rfl
  rw [rr_eq (r := r) (by omega : i - 1 < n), rr_eq (r := r) (by omega : i < n)]
  rcases key with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, h3⟩
  · rw [hpv, hev] at h3
    have hvv : i = i - 1 := by simpa using congrArg Fin.val h3
    omega
  · rw [hpvaleq] at h3
    exact absurd h3 (by simp)
  · rw [hpv, hev] at h3
    exact h3

/-- The `seedDn` shape: the only `0`-seed has rank at most one. -/
theorem rr_seedDn {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) false r) (hn3 : 3 ≤ n) :
    rr r (n - 2) ≤ 1 := by
  obtain ⟨h1, hmem⟩ := M3.seedDn_mem_acts (n := n) hn (by omega)
  have key := hr (seedDn (n := n) h1) hmem rfl
  have hev : (seedDn (n := n) h1).eff.var = (⟨n - 2, by omega⟩ : Fin n) := rfl
  rw [rr_eq (r := r) (by omega : n - 2 < n)]
  rcases key with ⟨h3, h4⟩ | ⟨_, h3⟩ | ⟨h3, _⟩
  · have hpv : (seedDn (n := n) h1).pre.val = true := rfl
    rw [hpv] at h4
    exact absurd h4 (by simp)
  · rw [hev] at h3
    exact h3
  · have hpv : (seedDn (n := n) h1).pre.val = true := rfl
    rw [hpv] at h3
    exact absurd h3 (by simp)

/-- **The `0`-side is RIGID.**  Every `false`-rank of the family is pointwise at most `sigma` at
every position that a `0`-write can reach.  So there is no freedom on the `0`-side at all: the
whole content of a `0`-rank is `TwoGoalTail`'s zero-chain `n-1-v`, and no choice of `0`-rank can
say more.  (Position `n-1` is exempt: no action of the family ever writes it to `false`.) -/
theorem sigma_max {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) false r) (hn3 : 3 ≤ n)
    {v : Fin n} (hv : v.val ≤ n - 2) : r v ≤ sigma v := by
  have hseed : rr r (n - 2) ≤ 1 := rr_seedDn hr hn3
  have hdn : ∀ i, 1 ≤ i → i ≤ n - 2 → rr r (i - 1) ≤ rr r i + 1 := fun i h1 h2 => rr_dn hr h1 h2
  have hkey : ∀ k, k ≤ n - 2 → rr r (n - 2 - k) ≤ k + 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using hseed
    | succ k ih =>
        intro hk
        have h1 : 1 ≤ n - 2 - k := by omega
        have h2 : n - 2 - k ≤ n - 2 := by omega
        have h3 := hdn (n - 2 - k) h1 h2
        have h4 : n - 2 - k - 1 = n - 2 - (k + 1) := by omega
        rw [h4] at h3
        have h5 := ih (by omega)
        omega
  have h5 := hkey (n - 2 - v.val) (by omega)
  have h6 : n - 2 - (n - 2 - v.val) = v.val := by omega
  rw [h6] at h5
  have h7 : rr r v.val = r v := rr_eq (r := r) v.isLt
  rw [h7] at h5
  have h8 : sigma v = n - 1 - v.val := rfl
  rw [h8]
  omega

/-- The offset of the `0`-rank at the all-ones state is zero: there are no zeros at all. -/
theorem sigma_off_allones : off (fun _ => true : State (Fin n)) false (sigma (n := n)) = 0 := by
  have hle : off (fun _ => true : State (Fin n)) false (sigma (n := n)) ≤ 0 := by
    refine off_le (fun v hv => ?_)
    exact absurd hv (by simp)
  exact Nat.le_zero.mp hle

/-- **The passage cost is level-independent.**  From the all-ones state, making position `0`
false costs at least `n-1` steps, whatever checkpoint the plan is aiming at.  So the cut `t`
of a staircase checkpoint contributes no more passage cost for large `t` than for small `t` —
the passage bound cannot grow with the level. -/
theorem passage_time {hn : 2 ≤ n} {π : List (Action (Fin n))}
    (hv : (T hn).Valid (fun _ => true) π)
    (h : run (fun _ => true) π (⟨0, by omega⟩ : Fin n) = false) : n - 1 ≤ π.length := by
  have h1 := brank_run_off (sigma_brank hn) hv h
  rw [sigma_off_allones] at h1
  have h2 : sigma (⟨0, by omega⟩ : Fin n) = n - 1 := by simp [sigma]
  omega

/-- The staircase checkpoint at level `t >= 1` has position `0` false, so every plan reaching it
has spent at least `n-1` steps. -/
theorem passage_stair {hn : 2 ≤ n} {π : List (Action (Fin n))} {t : ℕ} (ht : 1 ≤ t)
    (hv : (T hn).Valid (fun _ => true) π)
    (h : run (fun _ => true) π = stair (n := n) t) : n - 1 ≤ π.length := by
  apply passage_time hv
  rw [h]
  exact stair_false (n := n) (t := t) (i := ⟨0, by omega⟩) (by show (0:ℕ) < t; omega)

/-- **The technique cannot grow with the level.**  For every `1`-rank, every level `t >= 1` and
every target `x >= 1`, the rank's yield at a staircase checkpoint is at most the target position
`x` itself; the passage cost is `n-1` for every level.  Hence
`(passage) + (yield) <= (n-1) + x`, maximised at the deepest checkpoint with the largest target,
and `M3Rank` attains `2n-3 = (n-1) + (n-2)` there: the level iteration has no slack left. -/
theorem gain_le_target {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) {t x : ℕ}
    (h3n : 3 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n - 1) (hx1 : 1 ≤ x) (hxn : x < n) :
    rr r x - off (stair (n := n) t) true r ≤ x := by
  have h := stair_ceiling (n := n) hr (t := t) (x := x) ht hxn
  have h1 : 1 ≤ (n - 1) / 2 := by
    have h5 : 1 * 2 ≤ n - 1 := by omega
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr h5
  have h2 : 1 ≤ n - t := by omega
  set M : ℕ := min x (min ((n - 1) / 2) (n - t)) with hM
  have h3 : 1 ≤ M := by
    rw [hM]
    exact Nat.le_min.mpr ⟨hx1, Nat.le_min.mpr ⟨h1, h2⟩⟩
  have hc : x + 1 - M ≤ x := by omega
  omega

/-- **The technique's total yield is `2n-3`, attained.**  Any bound obtained as "the plan spends
`n-1` steps before the checkpoint" plus "one `1`-rank application at the staircase checkpoint of
level `t`" is at most `(n-1) + (n-2) = 2n-3`, for EVERY rank and EVERY level — and
`m3_rho_attains` shows `2n-3` is reached at level `n-1` with target `n-2`.  So iterating over
levels adds nothing: the technique is exactly exhausted at the record's value. -/
theorem technique_max {hn : 2 ≤ n} {r : Fin n → ℕ} (hr : BRank (T hn) true r) {t x : ℕ}
    (hn3 : 3 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n - 1) (hx1 : 1 ≤ x) (hx2 : x ≤ n - 2) :
    (n - 1) + (rr r x - off (stair (n := n) t) true r) ≤ 2 * n - 3 := by
  have h := gain_le_target (n := n) hr hn3 ht htn hx1 (by omega : x < n)
  omega

/-- The ceiling gain is monotone in the level: the deeper the checkpoint, the more a rank can
say.  Together with `stair_nesting` this says the iteration over levels degenerates to its
deepest member. -/
theorem stair_gain_mono {t t' x : ℕ} (h : t ≤ t') :
    x + 1 - min x (min ((n - 1) / 2) (n - t)) ≤ x + 1 - min x (min ((n - 1) / 2) (n - t')) := by
  have h1 : n - t' ≤ n - t := by omega
  have h2 : min x (min ((n - 1) / 2) (n - t')) ≤ min x (min ((n - 1) / 2) (n - t)) :=
    min_le_min le_rfl (min_le_min le_rfl h1)
  exact Nat.sub_le_sub_left h2 (x + 1)

#print axioms Strips11.M7RC.brank_run_off
#print axioms Strips11.M7RC.stair_ceiling
#print axioms Strips11.M7RC.stair_ceiling_top
#print axioms Strips11.M7RC.m3_rho_attains
#print axioms Strips11.M7RC.gain_le_target
#print axioms Strips11.M7RC.passage_stair
#print axioms Strips11.M7RC.technique_max
#print axioms Strips11.M7RC.stair_gain_mono
#print axioms Strips11.M7RC.sigma_brank
#print axioms Strips11.M7RC.m3_rho_brank
#print axioms Strips11.M7RC.m3_rho_off_top
#print axioms Strips11.M7RC.sigma_max

end M7RC
end Strips11
