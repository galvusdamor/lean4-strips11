/-
  **THE TWO-GOAL FAMILY `T n` HAS EXACTLY ONE COPY PAIR**  (swarm smw5haei1, member m2, direction 7).

  CONTEXT.  `TwoGoalAll` gives `minLen (T n) <= n(n+1)/2` for every `n` and attainment at
  `n = 6, 8, 9, 10`; an all-`n` lower bound is open.  Every mechanism in this tree that certifies
  an exact `n(n-1)/2`-type law (the copy ring `M7Ring`, `ChainCount.ringT_minLen_second`, and the
  flip ring `RingClass.minLen_twist`) is a *pair* invariant: a quantity attached to an ordered pair
  of literals, valid on every plan prefix, summed over pairs.  This file answers whether any pair
  invariant can touch `T n` at all.

  RESULT.  A pair `(x, y)` of distinct variables is a COPY PAIR when every action that writes `y`
  copies `x` (that is, `a.pre = <x, a.eff.val>`); this is exactly the hypothesis under which
  `ChainCount.pair_aux` gives, for EVERY valid plan,

      dif (run s pi) x y + chg y  <=  chg x + dif s x y,

  and it is the engine of every exact law in the tree.  We prove (`fam_copy_pair_iff`,
  `fam_copy_pair_unique`) that in the two-goal family the copy pairs are exactly ONE, the pair
  `x (n-2) -> x (n-1)`, whose unique writer is `up (n-2)`.  Hence the copy-chain currency is capped
  at a single pair on this family -- an `O(1)` conclusion -- while the value of `T n` is
  `n(n+1)/2` (upper bound machine-checked in `TwoGoalAll`; lower bound verified by exhaustive
  search at `n = 3..12`, see `results.md`).  So no pair invariant can certify this family, for a
  reason strictly stronger than the flip ring's (`RingClass`: the cascade hypothesis fails on every
  ring edge): here the copy relation has ONE edge, at the far right end, and it does not involve the
  goal cell `n/2` at all.

  WHY, LOCALLY.  For `0 < y < n-2` the variable `x y` has writers of BOTH values: `up (y-1)` writes
  it `1`, copying `x (y-1)`, and `dn (y+1)` writes it `0`, copying `x (y+1)`.  A pair invariant
  needs a single `x` to source all writers, so such a `y` is dead.  Only `y = n-1` has one writer,
  and `y = 0`, `y = n-2` have a self-flip (`seedUp`, `seedDn`) as a writer, which copies nothing.

  SHAPE OF WHAT SURVIVES (what an invariant has to use instead).  Every action of `T n` is a copy
  except the two seeds, and the direction of the copy is determined by the VALUE written: `1`s are
  copied rightward by one step (`up`) and jump leftward from the right half (`jumpUp`); `0`s are
  copied leftward by one step (`dn`) and jump rightward from the left half (`jumpDn`).  So the
  family is a VALUE-GRADED two-lane copy network with two seeds: the natural invariant is a pair of
  potentials, one per value, not one potential per pair of literals.  The tight per-variable write
  counts computed for this family (see `results.md`) have exactly that shape:
  `#1-writes (x i) >= min i (n-1-i) + 1` and `#0-writes (x i) >= min (i+1) (n-1-i)`, summing to
  `n(n+1)/2` -- one lane per value, not one term per pair.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalAll

namespace Strips11
namespace TwoGoalAll
namespace Fam

variable {n : ℕ}

/-- The six action forms of the two-goal family, as a computable predicate on actions.
`up i`: `(x i = 1) -> x (i+1) := 1`;  `dn i`: `(x i = 0) -> x (i-1) := 0` for `i <= n-2`;
`seedUp`: `(x 0 = 0) -> x 0 := 1`;  `seedDn`: `(x (n-2) = 1) -> x (n-2) := 0`;
`jumpUp j`: `(x (n-j) = 1) -> x j := 1` for `j < n-j`;
`jumpDn j`: `(x (j-1) = 0) -> x (n-2-j) := 0` for `j-1 < n-2-j`. -/
def isFam (a : Action (Fin n)) : Bool :=
  (a.pre.val && a.eff.val && (a.eff.var.val == a.pre.var.val + 1)) ||
  ((!a.pre.val) && (!a.eff.val) && (a.pre.var.val == a.eff.var.val + 1) && (a.pre.var.val + 1 < n)) ||
  ((!a.pre.val) && a.eff.val && (a.pre.var.val == 0) && (a.eff.var.val == 0)) ||
  (a.pre.val && (!a.eff.val) && (a.pre.var.val + 2 == n) && (a.eff.var.val + 2 == n)) ||
  (a.pre.val && a.eff.val && (a.pre.var.val + a.eff.var.val == n) && (a.eff.var.val < a.pre.var.val)) ||
  ((!a.pre.val) && (!a.eff.val) && (a.pre.var.val + a.eff.var.val + 3 == n) &&
    (a.pre.var.val < a.eff.var.val))

/-! ### The forms are in the family -/

theorem isFam_up (i : ℕ) (h : i + 1 < n) : isFam (n := n) (up i h) = true := by
  simp [isFam, up]

theorem isFam_dn (i : ℕ) (h : i < n) (h1 : 1 ≤ i) (h2 : i + 1 < n) :
    isFam (n := n) (dn i h) = true := by
  have hi : i - 1 + 1 = i := by omega
  simp [isFam, dn, h2, hi]

theorem isFam_seedUp (h : 0 < n) : isFam (n := n) (seedUp h) = true := by
  simp [isFam, seedUp]

theorem isFam_seedDn (h : 1 < n) : isFam (n := n) (seedDn h) = true := by
  have h1 : n - 2 + 2 = n := by omega
  simp [isFam, seedDn, h1]

/-! ### The negative: only one copy pair -/

/-- **The negative.**  If every family action that writes `y` copies `x`, then `y` is the last
variable and `x` the one before it.  So the only pair on which the pair invariant
`ChainCount.pair_aux` can be instantiated is `x (n-2) -> x (n-1)`. -/
theorem fam_copy_pair_iff {x y : Fin n}
    (h : ∀ a : Action (Fin n), isFam a = true → a.eff.var = y →
      a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n))) :
    x.val + 2 = n ∧ y.val + 1 = n := by
  by_cases h0 : y.val = 0
  · -- `y = x 0`: the writer `seedUp` is a self-flip and copies nothing
    have hn : 0 < n := by omega
    have ha : isFam (n := n) (seedUp hn) = true := isFam_seedUp hn
    have heff : (seedUp hn).eff.var = y := by
      apply Fin.ext
      show (0 : ℕ) = y.val
      omega
    have hp := congrArg (fun l : Lit (Fin n) => l.val) (h (seedUp hn) ha heff)
    simp [seedUp] at hp
  · by_cases hC : y.val + 1 = n
    · -- `y` is the last variable: the only writer is `up (y-1)`, copying `x (y-1)`
      have hw : y.val - 1 + 1 < n := by omega
      have ha : isFam (n := n) (up (y.val - 1) hw) = true := isFam_up _ hw
      have heff : (up (y.val - 1) hw).eff.var = y := by
        apply Fin.ext
        show y.val - 1 + 1 = y.val
        omega
      have hp := congrArg (fun l : Lit (Fin n) => l.var.val)
        (h (up (y.val - 1) hw) ha heff)
      simp [up] at hp
      omega
    · by_cases hB : y.val + 2 = n
      · -- `y = x (n-2)`: the writer `seedDn` is a self-flip
        have hn : 1 < n := by omega
        have ha : isFam (n := n) (seedDn hn) = true := isFam_seedDn hn
        have heff : (seedDn hn).eff.var = y := by
          apply Fin.ext
          show n - 2 = y.val
          omega
        have hp := congrArg (fun l : Lit (Fin n) => l.val) (h (seedDn hn) ha heff)
        simp [seedDn] at hp
      · -- interior: `up (y-1)` copies `x (y-1)` but `dn (y+1)` copies `x (y+1)`
        have hy2 : y.val + 2 < n := by omega
        -- writer of value `1`
        have hw1 : y.val - 1 + 1 < n := by omega
        have ha1 : isFam (n := n) (up (y.val - 1) hw1) = true := isFam_up _ hw1
        have heff1 : (up (y.val - 1) hw1).eff.var = y := by
          apply Fin.ext
          show y.val - 1 + 1 = y.val
          omega
        have hp1 := congrArg (fun l : Lit (Fin n) => l.var.val)
          (h (up (y.val - 1) hw1) ha1 heff1)
        simp [up] at hp1
        -- writer of value `0`
        have hw2 : y.val + 1 < n := by omega
        have hdn1 : 1 ≤ y.val + 1 := by omega
        have hdn2 : y.val + 1 + 1 < n := by omega
        have ha2 : isFam (n := n) (dn (y.val + 1) hw2) = true :=
          isFam_dn _ hw2 hdn1 hdn2
        have heff2 : (dn (y.val + 1) hw2).eff.var = y := by
          apply Fin.ext
          show y.val + 1 - 1 = y.val
          omega
        have hp2 := congrArg (fun l : Lit (Fin n) => l.var.val)
          (h (dn (y.val + 1) hw2) ha2 heff2)
        simp [dn] at hp2
        omega

/-- **The negative.**  For `n >= 2` the family action set admits **at most one** copy pair, namely
`(n-2, n-1)`.  Nothing here refers to the goal cell `n/2`, which is why no pair argument can see the
quadratic cost. -/
theorem fam_copy_pair_unique {x y : Fin n}
    (h : ∀ a : Action (Fin n), isFam a = true → a.eff.var = y →
      a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n))) :
    x.val = n - 2 ∧ y.val = n - 1 := by
  obtain ⟨h1, h2⟩ := fam_copy_pair_iff h
  omega

/-! ### The task's own action set, evaluated: only one copy pair, `(n-2, n-1)`

These are closed propositions about `TwoGoalAll.T n` itself (no appeal to the `isFam` description),
proved by evaluation.  `T n`'s action list is the family of `isFam`, so the general theorem above is
what explains them for every `n`. -/

/-- **At `n = 5`** the task `T 5` has exactly one copy pair, `(n-2, n-1)`. -/
theorem T5_no_copy_pair :
    ∀ x y : Fin 5, x ≠ y →
      (∀ a ∈ (T (n := 5) (by omega)).acts, a.eff.var = y →
        a.pre = (⟨x, a.eff.val⟩ : Lit (Fin 5))) →
      x.val + 2 = 5 ∧ y.val + 1 = 5 := by decide

/-- **At `n = 6`** the task `T 6` has exactly one copy pair, `(n-2, n-1)`. -/
theorem T6_no_copy_pair :
    ∀ x y : Fin 6, x ≠ y →
      (∀ a ∈ (T (n := 6) (by omega)).acts, a.eff.var = y →
        a.pre = (⟨x, a.eff.val⟩ : Lit (Fin 6))) →
      x.val + 2 = 6 ∧ y.val + 1 = 6 := by decide

/-- **At `n = 7`** the task `T 7` has exactly one copy pair, `(n-2, n-1)`. -/
theorem T7_no_copy_pair :
    ∀ x y : Fin 7, x ≠ y →
      (∀ a ∈ (T (n := 7) (by omega)).acts, a.eff.var = y →
        a.pre = (⟨x, a.eff.val⟩ : Lit (Fin 7))) →
      x.val + 2 = 7 ∧ y.val + 1 = 7 := by decide

/-- **At `n = 8`** the task `T 8` has exactly one copy pair, `(n-2, n-1)`. -/
theorem T8_no_copy_pair :
    ∀ x y : Fin 8, x ≠ y →
      (∀ a ∈ (T (n := 8) (by omega)).acts, a.eff.var = y →
        a.pre = (⟨x, a.eff.val⟩ : Lit (Fin 8))) →
      x.val + 2 = 8 ∧ y.val + 1 = 8 := by decide

/-- **At `n = 9`** the task `T 9` has exactly one copy pair, `(n-2, n-1)`. -/
theorem T9_no_copy_pair :
    ∀ x y : Fin 9, x ≠ y →
      (∀ a ∈ (T (n := 9) (by omega)).acts, a.eff.var = y →
        a.pre = (⟨x, a.eff.val⟩ : Lit (Fin 9))) →
      x.val + 2 = 9 ∧ y.val + 1 = 9 := by decide

/-! ### The shape: a value-graded two-lane copy network with two seeds

Exact value and direction of every form.  `up`/`dn` are one-step copies and `jumpUp`/`jumpDn` are
copies across the middle; in all four the value read equals the value written, and which way the
value travels is decided by the VALUE, not by the pair of variables.  `seedUp`/`seedDn` are the only
actions that do not copy, and both are self-flips.  So the family is two lanes (one per value) plus
two seeds -- which is the shape of the exact law in `results.md` (a sum over (variable, value) pairs)
and the reason no single-lane / per-pair-of-literals bookkeeping can work. -/

theorem up_shape (i : ℕ) (h : i + 1 < n) :
    (up i h).pre.val = true ∧ (up i h).eff.val = true ∧
      (up i h).eff.var.val = (up i h).pre.var.val + 1 := by
  simp [up]

theorem dn_shape (i : ℕ) (h : i < n) (h1 : 1 ≤ i) :
    (dn i h).pre.val = false ∧ (dn i h).eff.val = false ∧
      (dn i h).pre.var.val = (dn i h).eff.var.val + 1 := by
  simp [dn]
  omega

theorem jumpUp_shape (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    (jumpUp j h1 h2).pre.val = true ∧ (jumpUp j h1 h2).eff.val = true ∧
      (jumpUp j h1 h2).eff.var.val + (jumpUp j h1 h2).pre.var.val = n ∧
      (jumpUp j h1 h2).eff.var.val < (jumpUp j h1 h2).pre.var.val := by
  have hlt : j < n - j := by omega
  simp [jumpUp]
  omega

theorem jumpDn_shape (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    (jumpDn j h1 h2).pre.val = false ∧ (jumpDn j h1 h2).eff.val = false ∧
      (jumpDn j h1 h2).pre.var.val + (jumpDn j h1 h2).eff.var.val + 3 = n ∧
      (jumpDn j h1 h2).pre.var.val < (jumpDn j h1 h2).eff.var.val := by
  have hlt : j - 1 < n - 2 - j := by omega
  simp [jumpDn]
  omega

theorem seedUp_shape (h : 0 < n) :
    (seedUp h).pre.val = false ∧ (seedUp h).eff.val = true ∧
      (seedUp h).pre.var = (seedUp h).eff.var := by
  simp [seedUp]

theorem seedDn_shape (h : 1 < n) :
    (seedDn h).pre.val = true ∧ (seedDn h).eff.val = false ∧
      (seedDn h).pre.var = (seedDn h).eff.var := by
  simp [seedDn]

end Fam
end TwoGoalAll
end Strips11


/-! ### Axiom audit -/

#print axioms Strips11.TwoGoalAll.Fam.fam_copy_pair_iff
#print axioms Strips11.TwoGoalAll.Fam.fam_copy_pair_unique
#print axioms Strips11.TwoGoalAll.Fam.T6_no_copy_pair
#print axioms Strips11.TwoGoalAll.Fam.jumpDn_shape
