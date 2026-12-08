/-
  THE TENT PROFILE: the two-goal law is one per-position write count, with no slack.

  For the tail task `Tail n` (init `1^n`, goal `{x (n/2-1) = 0, x (n/2) = 1}`), let
  `bw pi q` be the number of steps of `pi` that write position `q` (to either value).
  Define the *tent*

      tent n q = min (2*q.val + 1) (2*(n-1-q.val)).

  Main results of this file.
    tent_sum          : sum over q of tent n q = n*(n-1)/2        (no slack at all)
    tail_ge_of_tent   : if every solving plan of `Tail n` writes `q` at least `tent n q`
                        times, for every `q`, then `n*(n-1)/2 <= minLen (Tail n)`.

  So the two-goal law is *exactly* the per-position bound `tent n q <= bw pi q`.

  Why the tent has this shape.  `2*min q (n-1-q)` is twice the number of positive sweep
  levels `j >= 1` whose window `[j, n-1-j]` contains `q`, and the correction
  `[2q+1 <= 2(n-1-q)]` is the level-0 zero write on the left arm.  So the tent says
  *two* writes per level (one zero, one one) plus one at level 0, and `tent_sum` says
  that is all of the law.  In particular counting 0-writes alone cannot suffice: the
  0-side family `min q (n-2-q) + 1` sums to `n(n-1)/2 - (n-1)/2`, linear short, because
  the alternation of the value of `x q` gives only `bw >= 2 * (0-writes) - 1`.

  Computation (NOT machine-checked: exhaustive 0-1 BFS over the `2^n` state graph,
  deciding the minimum of `bw pi q` over all solving plans, `n = 4..12`): that minimum
  is exactly `tent n q` for every `q`, and `minLen (Tail n) = n(n-1)/2`.  So the
  per-position bound is tight at every position simultaneously, and the tent is the
  exact per-position profile of an optimal plan, not merely a lower bound.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalTail

set_option maxHeartbeats 2000000

namespace Strips11
namespace M10Tent

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count
open Strips11.M9

variable {n : ℕ}

/-- Total number of steps of `π` that write position `q` (to either value). -/
def bw (π : List (Action (Fin n))) (q : Fin n) : ℕ := ones π q + zeros π q

/-- The tent profile: the exact number of writes of position `q` in an optimal plan. -/
def tent (n : ℕ) (q : Fin n) : ℕ := min (2 * q.val + 1) (2 * (n - 1 - q.val))

theorem bw_sum (π : List (Action (Fin n))) : (∑ q : Fin n, bw π q) = π.length := by
  show (∑ q : Fin n, (ones π q + zeros π q)) = π.length
  exact sum_counts π

/-! ### The arithmetic identity: `∑ tent = n(n-1)/2` -/

theorem tent_sum_two_mul (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, min (2 * i + 1) (2 * (n - 1 - i))) = n * (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ihk ihk1 =>
      have hstep : ∀ i : ℕ, i < k →
          min (2 * (i + 1) + 1) (2 * ((k + 2) - 1 - (i + 1)))
            = 2 + min (2 * i + 1) (2 * (k - 1 - i)) := by
        intro i hi
        have h1 : (k + 2) - 1 - (i + 1) = k - i := by omega
        rw [h1]
        have h2 : 2 * (k - i) = 2 * (k - 1 - i) + 2 := by omega
        rw [h2]
        have h3 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
        rw [h3]
        omega
      have hsplit : (∑ i ∈ Finset.range (k + 2),
            min (2 * i + 1) (2 * ((k + 2) - 1 - i)))
          = 1 + (2 * k + (∑ i ∈ Finset.range k, min (2 * i + 1) (2 * (k - 1 - i)))) := by
        rw [Finset.sum_range_succ']
        have hz : min (2 * 0 + 1) (2 * ((k + 2) - 1 - 0)) = 1 := by
          have hzz : 2 * ((k + 2) - 1 - 0) = 2 * (k + 1) := by omega
          rw [hzz]
          omega
        rw [hz]
        rw [Finset.sum_range_succ]
        have hmid : (∑ i ∈ Finset.range k,
              min (2 * (i + 1) + 1) (2 * ((k + 2) - 1 - (i + 1))))
            = ∑ i ∈ Finset.range k, (2 + min (2 * i + 1) (2 * (k - 1 - i))) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          exact hstep i (Finset.mem_range.mp hi)
        rw [hmid, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hlast : min (2 * (k + 1) + 1) (2 * ((k + 2) - 1 - (k + 1))) = 0 := by omega
        rw [hlast]
        omega
      rw [hsplit]
      have h2 : 2 * (∑ i ∈ Finset.range k, min (2 * i + 1) (2 * (k - 1 - i))) = k * (k - 1) := ihk
      have hexp : 2 * (1 + (2 * k + (∑ i ∈ Finset.range k, min (2 * i + 1) (2 * (k - 1 - i)))))
          = 2 + 4 * k + 2 * (∑ i ∈ Finset.range k, min (2 * i + 1) (2 * (k - 1 - i))) := by ring
      rw [hexp, h2]
      have hmul : k * (k - 1) = k * k - k := Nat.mul_pred k k
      rw [hmul]
      have hexp2 : (k + 2) * (k + 2 - 1) = k * k + 3 * k + 2 := by
        have hk : k + 2 - 1 = k + 1 := by omega
        rw [hk]
        ring
      rw [hexp2]
      have hle : k ≤ k * k := Nat.le_mul_self k
      omega

theorem tent_sum (n : ℕ) : (∑ q : Fin n, tent n q) = n * (n - 1) / 2 := by
  have h1 : (∑ q : Fin n, tent n q)
      = ∑ i ∈ Finset.range n, min (2 * i + 1) (2 * (n - 1 - i)) := by
    simp only [tent]
    exact Fin.sum_univ_eq_sum_range (fun i => min (2 * i + 1) (2 * (n - 1 - i))) n
  rw [h1]
  have h2 := tent_sum_two_mul n
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have hS : (∑ i ∈ Finset.range n, min (2 * i + 1) (2 * (n - 1 - i))) = t := by
    have h3 : 2 * (∑ i ∈ Finset.range n, min (2 * i + 1) (2 * (n - 1 - i))) = 2 * t := by
      rw [h2, ht]
    exact Nat.mul_left_cancel (by norm_num) h3
  rw [hS, ht]
  exact (Nat.mul_div_right t (by norm_num)).symm

/-! ### From the per-position profile to the law -/

/-- **The reduction**: if every solving plan of the tail task writes every position `q` at
least `tent n q` times, then the tail task needs at least `n(n-1)/2` steps, which is the
two-goal law. -/
theorem tail_ge_of_tent (hn : 2 ≤ n)
    (h : ∀ π : List (Action (Fin n)), (Tail hn).Solves π → ∀ q : Fin n, tent n q ≤ bw π q) :
    n * (n - 1) / 2 ≤ minLen (Tail hn) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (tail_solvable hn)
  have h1 : (∑ q : Fin n, tent n q) ≤ ∑ q : Fin n, bw π q :=
    Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => h π hπ q)
  rw [tent_sum, bw_sum, hlen] at h1
  exact h1

/-- **The two-goal law in tent form.** -/
theorem minLen_T_eq_tri_of_tent (hn : 2 ≤ n)
    (h : ∀ π : List (Action (Fin n)), (Tail hn).Solves π → ∀ q : Fin n, tent n q ≤ bw π q) :
    minLen (T hn) = n * (n + 1) / 2 := by
  have hge := tail_ge_of_tent hn h
  have hle := minLen_Tail_le hn
  exact law_iff hn |>.mpr (le_antisymm hle hge)

#print axioms Strips11.M10Tent.tent_sum
#print axioms Strips11.M10Tent.tail_ge_of_tent
#print axioms Strips11.M10Tent.minLen_T_eq_tri_of_tent


/-! ### Padding control: a shortest plan has no idle step -/

/-- `NoIdle s π`: every step of `π`, run from `s`, changes the state. -/
def NoIdle (s : State (Fin n)) : List (Action (Fin n)) → Prop
  | [] => True
  | a :: t => step s a ≠ s ∧ NoIdle (step s a) t

theorem noIdle_nil (s : State (Fin n)) : NoIdle s [] := trivial

/-- An idle step can be deleted: from any valid plan with an idle step there is a strictly
shorter valid plan that reaches the same state. -/
theorem exists_shorter_of_idle {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → ¬ NoIdle s π →
      ∃ π', T.Valid s π' ∧ run s π' = run s π ∧ π'.length < π.length := by
  intro s π
  induction π generalizing s with
  | nil => intro _ h; exact absurd (noIdle_nil s) h
  | cons a t ih =>
      intro hv hid
      obtain ⟨ha, hsat, hv'⟩ := hv
      by_cases heff : step s a = s
      · refine ⟨t, ?_, ?_, by simp⟩
        · rwa [heff] at hv'
        · show run s t = run (step s a) t
          rw [heff]
      · have hid' : ¬ NoIdle (step s a) t := fun h => hid ⟨heff, h⟩
        obtain ⟨t', hvt, hrun, hlt⟩ := ih hv' hid'
        exact ⟨a :: t', ⟨ha, hsat, hvt⟩, hrun, by simp; omega⟩

/-- **Padding control.**  A shortest solving plan of any task has no idle step. -/
theorem noIdle_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) : NoIdle T.init π := by
  by_contra h
  obtain ⟨π', hv', hrun, hlt⟩ := exists_shorter_of_idle (T := T) hπ.1 h
  have hgoal : ∀ l ∈ T.goal, (run T.init π').Sat l := by
    intro l hl
    rw [hrun]
    exact hπ.2 l hl
  have h2 := minLen_le (T := T) ⟨hv', hgoal⟩
  omega

#print axioms Strips11.M10Tent.noIdle_of_shortest

/-! ### Alternation: the value of a position flips at every write

In a plan with no idle step, every write of position `q` flips the value of `x q`, so the
writes at `q` alternate between `false` and `true`.  Hence at most one more `0`-write of
`q` than `1`-writes, measured against the initial value. -/

/-- The exact alternation relation between the `0`-write and `1`-write counts at `q`: the
imbalance is decided by the initial value of `x q` and by the value after the plan. -/
def AltC (π : List (Action (Fin n))) (s : State (Fin n)) (q : Fin n) : Prop :=
  (s q = true → run s π q = true → zeros π q = ones π q) ∧
  (s q = true → run s π q = false → zeros π q = ones π q + 1) ∧
  (s q = false → run s π q = false → zeros π q = ones π q) ∧
  (s q = false → run s π q = true → ones π q = zeros π q + 1)

/-- The write of `a` at `q` is the only change, so the value of `x q` before it is the
negation of the value written. -/
theorem step_eq_self_of_eq {a : Action (Fin n)} {s : State (Fin n)} {q : Fin n}
    (hq : a.eff.var = q) (h : s q = a.eff.val) : step s a = s := by
  funext x
  by_cases hx : x = q
  · subst hx
    rw [step_of_eq s a hq.symm, h]
  · exact step_of_ne s _ (fun hh => hx (hh.trans hq))

/-- An effective write of `q` writes the negation of the current value. -/
theorem pre_eq_not {a : Action (Fin n)} {s : State (Fin n)} {q : Fin n}
    (hq : a.eff.var = q) (heff : step s a ≠ s) : s q = !a.eff.val := by
  cases hb : s q <;> cases hb' : a.eff.val
  · exact absurd (step_eq_self_of_eq hq (hb.trans hb'.symm)) heff
  · rfl
  · rfl
  · exact absurd (step_eq_self_of_eq hq (hb.trans hb'.symm)) heff

theorem alt_aux (q : Fin n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), NoIdle s π → AltC π s q := by
  intro π
  induction π with
  | nil =>
      intro s _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ _; rfl
      · intro h1 h2
        have h2' : s q = false := h2
        rw [h1] at h2'
        exact absurd h2' (by decide)
      · intro _ _; rfl
      · intro h1 h2
        have h2' : s q = true := h2
        rw [h1] at h2'
        exact absurd h2' (by decide)
  | cons a t ih =>
      intro s hni
      obtain ⟨heff, hni'⟩ := hni
      have ih' := ih (step s a) hni'
      obtain ⟨j1, j2, j3, j4⟩ := ih'
      by_cases hq : a.eff.var = q
      · have hstepq : step s a q = a.eff.val := by rw [← hq]; exact step_eff' s a
        have hkey : s q = !a.eff.val := pre_eq_not hq heff
        cases hva : a.eff.val
        · -- writes `q` to false, so `s q = true`
          have hs : s q = true := by rw [hkey, hva]; rfl
          have hst : (step s a) q = false := by rw [hstepq, hva]
          have hz : zeros (a :: t) q = zeros t q + 1 := by
            rw [zeros_cons]; simp [hq, hva]; omega
          have ho : ones (a :: t) q = ones t q := by
            rw [ones_cons]; simp [hq, hva]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro _ h2
            have h2' : run (step s a) t q = true := h2
            have h4 := j4 (by rw [hst]) h2'
            rw [hz, ho]; omega
          · intro _ h2
            have h2' : run (step s a) t q = false := h2
            have h3 := j3 (by rw [hst]) h2'
            rw [hz, ho]; omega
          · intro h1
            rw [hs] at h1
            exact absurd h1 (by decide)
          · intro h1
            rw [hs] at h1
            exact absurd h1 (by decide)
        · -- writes `q` to true, so `s q = false`
          have hs : s q = false := by rw [hkey, hva]; rfl
          have hst : (step s a) q = true := by rw [hstepq, hva]
          have hz : zeros (a :: t) q = zeros t q := by
            rw [zeros_cons]; simp [hq, hva]
          have ho : ones (a :: t) q = ones t q + 1 := by
            rw [ones_cons]; simp [hq, hva]; omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h1
            rw [hs] at h1
            exact absurd h1 (by decide)
          · intro h1
            rw [hs] at h1
            exact absurd h1 (by decide)
          · intro _ h2
            have h2' : run (step s a) t q = false := h2
            have h2'' := j2 (by rw [hst]) h2'
            rw [hz, ho]; omega
          · intro _ h2
            have h2' : run (step s a) t q = true := h2
            have h1'' := j1 (by rw [hst]) h2'
            rw [hz, ho]; omega
      · have hstepq : step s a q = s q := step_of_ne s _ (fun hh => hq hh.symm)
        have hz : zeros (a :: t) q = zeros t q := by
          rw [zeros_cons]; simp [hq]
        have ho : ones (a :: t) q = ones t q := by
          rw [ones_cons]; simp [hq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h1 h2
          have h2' : run (step s a) t q = true := h2
          have h3 := j1 (by rw [hstepq]; exact h1) h2'
          rw [hz, ho]; exact h3
        · intro h1 h2
          have h2' : run (step s a) t q = false := h2
          have h3 := j2 (by rw [hstepq]; exact h1) h2'
          rw [hz, ho]; exact h3
        · intro h1 h2
          have h2' : run (step s a) t q = false := h2
          have h3 := j3 (by rw [hstepq]; exact h1) h2'
          rw [hz, ho]; exact h3
        · intro h1 h2
          have h2' : run (step s a) t q = true := h2
          have h3 := j4 (by rw [hstepq]; exact h1) h2'
          rw [hz, ho]; exact h3

/-- **Alternation.**  In a plan with no idle step started at a state where `x q` is
`true`, there is at most one more `0`-write of `q` than `1`-writes. -/
theorem zeros_le_ones_succ {π : List (Action (Fin n))} {s : State (Fin n)} {q : Fin n}
    (hni : NoIdle s π) (hs : s q = true) : zeros π q ≤ ones π q + 1 := by
  obtain ⟨j1, j2, -, -⟩ := alt_aux q π s hni
  by_cases hR : run s π q
  · have h := j1 hs hR; omega
  · have hR' : run s π q = false := by simpa using hR
    have h := j2 hs hR'; omega

#print axioms Strips11.M10Tent.alt_aux
#print axioms Strips11.M10Tent.zeros_le_ones_succ


/-! ### What the recorded 0-write target alone buys -/

/-- The recorded per-position target for `0`-writes, as a function on `Fin n`. -/
def Gf (n : ℕ) (q : Fin n) : ℕ := if q.val ≤ n - 2 then min q.val (n - 2 - q.val) + 1 else 0

/-- **The 0-side of the tent.**  Assume the recorded 0-write multiplicity bound
`zeros pi q >= min q (n-2-q) + 1`.  Then, by alternation, the total write count at `q` is
at least `2 * min q (n-2-q) + 1`, and summing gives the bound below. -/
theorem tail_ge_of_zero_counts (hn : 2 ≤ n)
    (h : ∀ π : List (Action (Fin n)), (Tail hn).Solves π → ∀ q : Fin n, Gf n q ≤ zeros π q) :
    (∑ q : Fin n, (2 * Gf n q - 1)) ≤ minLen (Tail hn) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (tail_solvable hn)
  have hni : NoIdle (Tail hn).init π := noIdle_of_shortest hπ hlen
  have hinit : ∀ q : Fin n, (Tail hn).init q = true := fun _ => rfl
  have h1 : ∀ q : Fin n, 2 * Gf n q - 1 ≤ bw π q := by
    intro q
    have h2 := h π hπ q
    have h3 : zeros π q ≤ ones π q + 1 := zeros_le_ones_succ hni (hinit q)
    show 2 * Gf n q - 1 ≤ ones π q + zeros π q
    omega
  calc (∑ q : Fin n, (2 * Gf n q - 1)) ≤ ∑ q : Fin n, bw π q :=
        Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => h1 q)
    _ = π.length := bw_sum π
    _ = minLen (Tail hn) := hlen

#print axioms Strips11.M10Tent.tail_ge_of_zero_counts

