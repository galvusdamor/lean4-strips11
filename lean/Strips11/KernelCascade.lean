/-
  Twist-free kernel cascade: for ANY f, read-dependence + aligned init + anti-aligned goal gives wc y + 1 <= wc x, and level_law gives |pi| >= m(m+1)/2 for ARBITRARY per-edge twists (swarm smw5haei1 m7; addendum 178).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE SHARED HYPOTHESIS OF THE COPY CASCADE AND THE FLIP RING**
  (swarm smw5haei1, member m7, direction d10.)

  `M7.cascade` proves, for a PAIR `x, y` of variables: if every action writing `y` COPIES `x`
  and the goal forces `x` and `y` apart, then `#writes y + 1 <= #writes x` in every shortest plan.
  The flip ring (`RingClass` §8) satisfies the law `minLen = n(n-1)/2` too, but there every
  ring-edge action REVERSES the bit it reads, so the copying hypothesis fails on every edge; the
  tree proves that law by TRANSPORT along the twist, not by a cascade.

  This file isolates what both mechanisms actually use.  The copying hypothesis is used only in
  the form "the value written to `y` is a FUNCTION of the value read at `x`".  For any
  `f : Bool -> Bool`, call the pair *aligned* when `y`'s value is the `f`-image of `x`'s value.
  Then

      kernel_cascade :  every action writing `y` reads `x` and writes `f` of what it reads;
                        `init` is aligned; the goal forces `y` and `f (x)` apart;
                        ==>  #writes y + 1 <= #writes x   in every shortest plan.

  The proof is a prefix invariant with the indicator `AL f s x y` (1 when misaligned), and it is
  twist-free: `f = id` is exactly `M7.cascade` (`cascade_id` below), while `f = not` is the FLIP
  ring.  So the shared structure is ALIGNMENT FLIP, not copying:

      copy ring :  init constant,   goal alternating,  f = id
      flip ring :  init alternating, goal constant,    f = not

  and the two families are one theorem with the two factors exchanged (`flip_lower`: the flip
  ring's `n(n-1)/2` lower bound by the same cascade, with no transport).

  Chained over `m` edges with an ARBITRARY per-edge twist (`level_law`), the mechanism gives
  `minLen >= m(m+1)/2` for every shortest plan, hence `n(n-1)/2` for a ring of `n` variables --
  for EVERY twist assignment, all-id and all-not included.  And its ceiling is exactly the
  cascade ceiling: a chain visits `m+1` distinct variables, so `m+1 <= n` (`chain_length_le`) and
  the best bound this mechanism can ever give is `tri(n-1) = n(n-1)/2`.  So on the closed track,
  whose certified values exceed `tri(n-1)` (14 > 10 at n = 4, 44 > 28 at n = 8), ALIGNMENT ALONE
  CANNOT BE ENOUGH: a third ingredient (laps) is genuinely needed there.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.RingClass

namespace Strips11
namespace M7K

open Strips11.M7

variable {n : ℕ}

/-! ### §1  The alignment indicator and the one-step inequality -/

/-- Misalignment indicator: `0` when `y` holds the `f`-image of `x`'s value, `1` otherwise. -/
def AL (f : Bool → Bool) (s : State (Fin n)) (x y : Fin n) : ℕ :=
  if s y = f (s x) then 0 else 1

theorem AL_le_one (f : Bool → Bool) (s : State (Fin n)) (x y : Fin n) : AL f s x y ≤ 1 := by
  unfold AL; split <;> omega

theorem AL_of_eq (f : Bool → Bool) {s : State (Fin n)} {x y : Fin n}
    (h : s y = f (s x)) : AL f s x y = 0 := by
  unfold AL; rw [if_pos h]

theorem AL_of_ne (f : Bool → Bool) {s : State (Fin n)} {x y : Fin n}
    (h : s y ≠ f (s x)) : AL f s x y = 1 := by
  unfold AL; rw [if_neg h]

/-- **The one-step inequality.**  A step that writes `y` (reading `x`, writing `f` of what it
reads) can only fire when the pair is misaligned, and it leaves the pair aligned; it therefore
costs nothing but the write it performs.  A step writing `x` may misalign the pair, but it pays
for that with a write of `x`.  Any other step does not see the pair. -/
theorem step_AL {x y : Fin n} (hxy : x ≠ y) {f : Bool → Bool} {a : Action (Fin n)}
    (hlic : a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val)
    {s : State (Fin n)} (happ : s.Sat a.pre) (heff : step s a ≠ s) :
    (if a.eff.var = y then 1 else 0) + AL f (step s a) x y ≤
      (if a.eff.var = x then 1 else 0) + AL f s x y := by
  by_cases hy : a.eff.var = y
  · -- the step writes `y`
    obtain ⟨hpx, hfe⟩ := hlic hy
    have hpre : s x = a.pre.val := by
      have h2 : s a.pre.var = a.pre.val := happ
      rw [hpx] at h2
      exact h2
    have hsne : s y ≠ f (s x) := by
      intro hc
      apply heff
      refine State.set_eq_self (s := s) (l := a.eff) ?_
      show s a.eff.var = a.eff.val
      rw [hy, hfe, ← hpre]
      exact hc
    have hnew_y : (step s a) y = f ((step s a) x) := by
      have hyv : (step s a) y = a.eff.val := by
        rw [← hy]; exact State.set_same s a.eff
      have hxv : (step s a) x = s x := by
        refine State.set_other s a.eff ?_
        intro h; exact hxy (h.trans hy)
      rw [hyv, hxv, hfe, hpre]
    have e1 : (if a.eff.var = y then 1 else 0) = 1 := if_pos hy
    have e2 : (if a.eff.var = x then 1 else 0) = 0 := if_neg (by intro h; exact hxy (by rw [← h, hy]))
    have e3 : AL f (step s a) x y = 0 := AL_of_eq f hnew_y
    have e4 : AL f s x y = 1 := AL_of_ne f hsne
    omega
  · by_cases hx : a.eff.var = x
    · -- the step writes `x`
      have e1 : (if a.eff.var = y then 1 else 0) = 0 := if_neg hy
      have e2 : (if a.eff.var = x then 1 else 0) = 1 := if_pos hx
      have h3 := AL_le_one f (step s a) x y
      have h4 : 0 ≤ AL f s x y := Nat.zero_le _
      omega
    · -- the step sees neither `x` nor `y`
      have hx' : (step s a) x = s x := State.set_other s a.eff (fun h => hx h.symm)
      have hy' : (step s a) y = s y := State.set_other s a.eff (fun h => hy h.symm)
      have e1 : (if a.eff.var = y then 1 else 0) = 0 := if_neg hy
      have e2 : (if a.eff.var = x then 1 else 0) = 0 := if_neg hx
      have hAL : AL f (step s a) x y = AL f s x y := by
        unfold AL; rw [hx', hy']
      omega

/-! ### §2  The fold -/

/-- **The kernel fold.**  For every valid plan whose every step is effective and in which every
action writing `y` reads `x` and writes `f` of what it reads:

    #writes y + [final pair misaligned] <= #writes x + [initial pair misaligned]. -/
theorem kernel_aux {x y : Fin n} (hxy : x ≠ y) {f : Bool → Bool} {T : Task (Fin n)}
    (hlic : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      (∀ (i : ℕ) (hi : i < π.length),
        step (run s (π.take i)) π[i] ≠ run s (π.take i)) →
      wc y π + AL f (run s π) x y ≤ wc x π + AL f s x y
  | s, [], _, _ => by
      show wc y ([] : List (Action (Fin n))) + AL f s x y ≤ wc x [] + AL f s x y
      simp only [wc_nil]
      omega
  | s, a :: t, hv, he => by
      have ha : a ∈ T.acts := hv.1
      have happ : s.Sat a.pre := hv.2.1
      have htail : T.Valid (step s a) t := hv.2.2
      have hhead : step s a ≠ s := he 0 (by simp)
      have hetail : ∀ (i : ℕ) (hi : i < t.length),
          step (run (step s a) (t.take i)) t[i] ≠ run (step s a) (t.take i) := by
        intro i hi
        have h1 := he (i + 1) (by simpa using hi)
        simpa only [List.take_succ_cons, List.getElem_cons_succ, run] using h1
      have ih := kernel_aux hxy hlic (step s a) t htail hetail
      have hst := step_AL hxy (f := f) (fun h => hlic a ha h) happ hhead
      have hr : run s (a :: t) = run (step s a) t := rfl
      rw [wc_cons, wc_cons, hr]
      omega

/-- **The twist-free cascade.**  Let `x ≠ y` and let `f : Bool → Bool`.  Suppose every action of
the task that writes `y` reads `x` and writes `f` of the value it reads.  Suppose the initial
state is aligned (`init y = f (init x)`) and the goal forces the pair apart
(`y`'s goal value is not `f` of `x`'s goal value).  Then in every shortest plan the variable `x`
is written strictly more often than `y`:

    #writes y + 1 <= #writes x.

Copying is the case `f = id`; the flip ring is the case `f = not`. -/
theorem kernel_cascade {x y : Fin n} (hxy : x ≠ y) {f : Bool → Bool} {T : Task (Fin n)}
    (hlic : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val)
    (hinit : T.init y = f (T.init x))
    {bx byv : Bool} (hgx : (⟨x, bx⟩ : Lit (Fin n)) ∈ T.goal)
    (hgy : (⟨y, byv⟩ : Lit (Fin n)) ∈ T.goal) (hb : byv ≠ f bx)
    {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wc y π + 1 ≤ wc x π := by
  have hvalid : T.Valid T.init π := hπ.1
  have heff := Bounds.shortest_plan_no_noop T hπ hlen
  have h := kernel_aux hxy hlic T.init π hvalid heff
  rw [AL_of_eq f hinit] at h
  have hx_val : (run T.init π) x = bx := hπ.2 _ hgx
  have hy_val : (run T.init π) y = byv := hπ.2 _ hgy
  have hfin : AL f (run T.init π) x y = 1 :=
    AL_of_ne f (by rw [hx_val, hy_val]; exact hb)
  rw [hfin] at h
  omega

/-! ### §3  The copy cascade is the case `f = id` -/

/-- `M7.cascade` is the `f = id` instance of `kernel_cascade`: copying is not the hypothesis,
read-dependence is. -/
theorem cascade_id {x y : Fin n} (hxy : x ≠ y) {T : Task (Fin n)}
    (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n)))
    (hinit : T.init x = T.init y)
    {bx byv : Bool} (hgx : (⟨x, bx⟩ : Lit (Fin n)) ∈ T.goal)
    (hgy : (⟨y, byv⟩ : Lit (Fin n)) ∈ T.goal) (hb : bx ≠ byv)
    {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wc y π + 1 ≤ wc x π :=
  kernel_cascade hxy (f := id)
    (fun a ha h => by
      have h1 : a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n)) := hcopy a ha h
      constructor
      · show a.pre.var = x
        rw [h1]
      · show a.eff.val = id a.pre.val
        rw [h1]
        rfl)
    (by show T.init y = T.init x; exact hinit.symm) hgx hgy (fun hc => hb hc.symm) hπ hlen

/-! ### §4  The flip ring is the case `f = not` -/

open Strips11.M7Ring
open Strips11.M1Ring

/-- `bne` with a different second argument is the negation of `bne` with the first. -/
theorem bne_neg {v p q : Bool} (h : p ≠ q) : (v != p) = !(v != q) := by
  cases v <;> cases p <;> cases q <;> simp_all

/-- The flip ring: the conjugate of the copy ring under the alternating twist.  Every ring-edge
action REVERSES the bit it reads, so `M7.cascade` cannot be applied to it. -/
def FR (L : ℕ) : Task (Fin (L+1)) := twistTask L (ringT L)

/-- **On the flip ring every action writing the non-zero variable `i` reads `i-1` and writes its
NEGATION** -- i.e. the read-dependence licence with `f = not`. -/
theorem FR_lic {L : ℕ} {i : ℕ} (hi : 1 ≤ i) (hL : i ≤ L) {a : Action (Fin (L+1))}
    (ha : a ∈ (FR L).acts) (heff : a.eff.var = (⟨i, by omega⟩ : Fin (L+1))) :
    a.pre.var = (⟨i - 1, by omega⟩ : Fin (L+1)) ∧ a.eff.val = !(a.pre.val) := by
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  have heff₀ : a₀.eff.var = (⟨i, by omega⟩ : Fin (L+1)) := heff
  have hpre := copy_of_mem L ha₀ hi hL heff₀
  have e1 : (twistAct L a₀).pre.val
      = (a₀.eff.val != parT L (⟨i - 1, by omega⟩ : Fin (L+1))) := by
    show (a₀.pre.val != parT L a₀.pre.var) = _
    rw [hpre]
  have e2 : (twistAct L a₀).eff.val
      = (a₀.eff.val != parT L (⟨i, by omega⟩ : Fin (L+1))) := by
    show (a₀.eff.val != parT L a₀.eff.var) = _
    rw [heff₀]
  constructor
  · show (twistLit L a₀.pre).var = (⟨i - 1, by omega⟩ : Fin (L+1))
    rw [twistLit_var, hpre]
  · rw [e1, e2]
    exact bne_neg (fun h => parT_ne L hi hL h.symm)

/-- **The flip ring's initial state is aligned at every ring edge**: `init i = not (init (i-1))`. -/
theorem FR_init_aligned {L : ℕ} {i : ℕ} (hi : 1 ≤ i) (hL : i ≤ L) :
    (FR L).init (⟨i, by omega⟩ : Fin (L+1))
      = !((FR L).init (⟨i - 1, by omega⟩ : Fin (L+1))) := by
  show ((false : Bool) != parT L (⟨i, by omega⟩ : Fin (L+1)))
      = !((false : Bool) != parT L (⟨i - 1, by omega⟩ : Fin (L+1)))
  have hpar : parT L (⟨i - 1, by omega⟩ : Fin (L+1))
      ≠ parT L (⟨i, by omega⟩ : Fin (L+1)) := parT_ne L hi hL
  cases h1 : parT L (⟨i, by omega⟩ : Fin (L+1)) <;>
    cases h2 : parT L (⟨i - 1, by omega⟩ : Fin (L+1)) <;> simp_all

/-- **The flip ring's goal is CONSTANT**: it forces `false` at every variable. -/
theorem FR_mem_goal {L : ℕ} (j : Fin (L+1)) :
    (⟨j, false⟩ : Lit (Fin (L+1))) ∈ (FR L).goal := by
  show (⟨j, false⟩ : Lit (Fin (L+1))) ∈ (ringT L).goal.image (twistLit L)
  have h : (⟨j, parT L j⟩ : Lit (Fin (L+1))) ∈ (ringT L).goal := by
    rw [mem_goal_iff]
    simp only [Strips11.M7Ring.tgt, Strips11.M1Ring.parT]
  refine Finset.mem_image.mpr ⟨_, h, ?_⟩
  refine Lit.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
  show (parT L j != parT L j) = false
  cases parT L j <;> rfl

/-- **THE FLIP RING'S `n(n-1)/2` LOWER BOUND, DIRECTLY.**  The kernel cascade applies edge by
edge with `f = not`: variable `i-1` is written strictly more often than variable `i`, so along
the chain `0 <- 1 <- ... <- L` the write counts are at least `L, L-1, ..., 0` and

    `L(L+1)/2 = n(n-1)/2 <= minLen`.

Copying is nowhere used, and no transport/conjugacy argument is involved. -/
theorem FR_lower (L : ℕ) : L * (L + 1) ≤ 2 * Witness.minLen (FR L) := by
  have hsolv : (FR L).Solvable :=
    (solvable_twist L (T := ringT L)).mpr (M1Ring.ringT_solvable L)
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec (T := FR L) hsolv
  have key : ∀ k : ℕ, k ≤ L → k ≤ wc (⟨L - k, by omega⟩ : Fin (L+1)) π := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hkL : k ≤ L := by omega
        have hklt : k < L := by omega
        have h1 : k ≤ wc (⟨L - k, by omega⟩ : Fin (L+1)) π := ih hkL
        have hdist : (⟨L - k - 1, by omega⟩ : Fin (L+1))
            ≠ (⟨L - k, by omega⟩ : Fin (L+1)) := by
          intro h
          have h2 := congrArg Fin.val h
          simp only at h2
          omega
        have hcas : wc (⟨L - k, by omega⟩ : Fin (L+1)) π + 1
            ≤ wc (⟨L - k - 1, by omega⟩ : Fin (L+1)) π :=
          kernel_cascade (x := (⟨L - k - 1, by omega⟩ : Fin (L+1)))
            (y := (⟨L - k, by omega⟩ : Fin (L+1))) (f := fun b => !b) (T := FR L)
            hdist
            (fun a ha hae => FR_lic (i := L - k) (by omega) (by omega) ha hae)
            (FR_init_aligned (i := L - k) (by omega) (by omega))
            (FR_mem_goal (⟨L - k - 1, by omega⟩ : Fin (L+1)))
            (FR_mem_goal (⟨L - k, by omega⟩ : Fin (L+1)))
            (by decide) hsol hlen
        have hidx : (⟨L - (k + 1), by omega⟩ : Fin (L+1))
            = (⟨L - k - 1, by omega⟩ : Fin (L+1)) := Fin.ext (by simp only; omega)
        rw [hidx]
        omega
  have hsum : (∑ i : Fin (L+1), (L - i.val)) ≤ ∑ i : Fin (L+1), wc i π := by
    apply Finset.sum_le_sum
    intro i _
    have h := key (L - i.val) (by omega)
    have hidx : (⟨L - (L - i.val), by omega⟩ : Fin (L+1)) = i := Fin.ext (by simp only; omega)
    rwa [hidx] at h
  rw [sum_wc] at hsum
  have h2 : 2 * (∑ i : Fin (L+1), (L - i.val)) = L * (L + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => L - i) (L + 1)]
    exact two_mul_sum_sub L
  omega

/-- **The flip ring's exact law, with the lower bound from the kernel cascade and the upper bound
from the tree's sweep.**  This is the same `n(n-1)/2` as the copy ring, with the two roles of
"copying" and "alignment" exchanged. -/
theorem FR_exact (L : ℕ) : 2 * Witness.minLen (FR L) = L * (L + 1) :=
  le_antisymm (by
    have h : 2 * Witness.minLen (twistTask L (ringT L)) = L * (L + 1) := flip_bound_attained L
    exact le_of_eq h) (FR_lower L)

/-- **THE LEVEL LAW.**  Let `v 0, ..., v m` be distinct variables.  Suppose that for each `i < m`
every action writing `v (i+1)` reads `v i` and writes `f i` of the value it reads -- the per-edge
twist `f i` is ARBITRARY (copying, flipping, or anything else, and it may differ from edge to
edge) -- that the initial state is ALIGNED at every edge, and that the goal forces
ANTI-ALIGNMENT at every edge.  Then every shortest plan has at least `m(m+1)/2` steps.

Both ring laws are the case `m = n-1`: the copy ring (all `f = id`, constant init, alternating
goal) and the flip ring (all `f = not`, alternating init, constant goal) differ ONLY in which
side of the pair realises the alignment flip.  Copying is not part of the hypothesis. -/
theorem level_law {m : ℕ} {v : Fin (m+1) → Fin n} (hinj : Function.Injective v)
    {f : Fin m → Bool → Bool} {T : Task (Fin n)}
    (hlic : ∀ (i : Fin m) (a : Action (Fin n)), a ∈ T.acts → a.eff.var = v i.succ →
      a.pre.var = v (Fin.castSucc i) ∧ a.eff.val = f i (a.pre.val))
    (hinit : ∀ i : Fin m, T.init (v i.succ) = f i (T.init (v (Fin.castSucc i))))
    (hg : ∀ i : Fin m, ∃ (bx byv : Bool), (⟨v (Fin.castSucc i), bx⟩ : Lit (Fin n)) ∈ T.goal ∧
      (⟨v i.succ, byv⟩ : Lit (Fin n)) ∈ T.goal ∧ byv ≠ f i bx)
    {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    m * (m + 1) ≤ 2 * π.length := by
  have hedge : ∀ i : Fin m, wc (v i.succ) π + 1 ≤ wc (v (Fin.castSucc i)) π := by
    intro i
    obtain ⟨bx, byv, h1, h2, h3⟩ := hg i
    have hne : v (Fin.castSucc i) ≠ v i.succ := by
      intro h
      have h2' : (Fin.castSucc i) = i.succ := hinj h
      have h3' := congrArg Fin.val h2'
      simp at h3'
    exact kernel_cascade (x := v (Fin.castSucc i)) (y := v i.succ) (f := f i) (T := T) hne
      (fun a ha hae => hlic i a ha hae) (hinit i) h1 h2 h3 hπ hlen
  have key : ∀ k : ℕ, k ≤ m → k ≤ wc (v ⟨m - k, by omega⟩) π := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hk' : k ≤ m := by omega
        have h1 := ih hk'
        have hidx : (⟨m - k - 1, by omega⟩ : Fin m) = ⟨m - (k + 1), by omega⟩ := by
          apply Fin.ext
          show m - k - 1 = m - (k + 1)
          omega
        have hcas := hedge ⟨m - k - 1, by omega⟩
        rw [hidx] at hcas
        have hsucc : (⟨m - (k + 1), by omega⟩ : Fin m).succ
            = (⟨m - k, by omega⟩ : Fin (m+1)) := by
          apply Fin.ext
          show (m - (k + 1)) + 1 = m - k
          omega
        have hcast : (Fin.castSucc (⟨m - (k + 1), by omega⟩ : Fin m))
            = (⟨m - k - 1, by omega⟩ : Fin (m+1)) := by
          apply Fin.ext
          show m - (k + 1) = m - k - 1
          omega
        rw [hsucc, hcast] at hcas
        have hidx2 : (⟨m - (k + 1), by omega⟩ : Fin (m+1))
            = (⟨m - k - 1, by omega⟩ : Fin (m+1)) := by
          apply Fin.ext
          show m - (k + 1) = m - k - 1
          omega
        rw [hidx2]
        omega
  have hsum : (∑ i : Fin (m+1), (m - i.val)) ≤ ∑ i : Fin (m+1), wc (v i) π := by
    apply Finset.sum_le_sum
    intro i _
    have h := key (m - i.val) (by omega)
    have hidx : (⟨m - (m - i.val), by omega⟩ : Fin (m+1)) = i := by
      apply Fin.ext
      show m - (m - i.val) = i.val
      omega
    rwa [hidx] at h
  have hle' : ((Finset.univ.image v).sum (fun y => wc y π))
      ≤ (Finset.univ : Finset (Fin n)).sum (fun y => wc y π) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x _; simp
    · intro x _ _; exact Nat.zero_le _
  have himg : ((Finset.univ.image v).sum (fun y => wc y π))
      = ∑ i : Fin (m+1), wc (v i) π :=
    Finset.sum_image (fun a _ b _ h => hinj h)
  rw [himg, sum_wc] at hle'
  have h2 : 2 * (∑ i : Fin (m+1), (m - i.val)) = m * (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => m - i) (m + 1)]
    exact two_mul_sum_sub m
  omega

/-- **The ceiling of the alignment mechanism.**  A cascade chain visits `m+1` DISTINCT variables,
so `m + 1 <= n`: the largest lower bound `level_law` can ever produce on `n` variables is therefore
`tri(n-1) = n(n-1)/2`.  This is the exact analogue, for the twist-free cascade, of the cap
`ChainCount.chain_bound_cap`: on the closed track `minLen` EXCEEDS `tri(n-1)`, so the alignment
mechanism alone cannot prove its bound. -/
theorem chain_length_le {m : ℕ} {v : Fin (m+1) → Fin n} (hinj : Function.Injective v) :
    m + 1 ≤ n := by
  have h : Fintype.card (Fin (m+1)) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective v hinj
  simpa using h

/-- **The copy ring is the `f = id` instance of `level_law`** -- constant init, alternating goal.
Together with `FR_lower` this makes the claim precise: the copy ring and the flip ring are the
SAME theorem with the alignment flip realised on opposite sides of the pair. -/
theorem copy_ring_level (L : ℕ) : L * (L + 1) ≤ 2 * Witness.minLen (ringT L) := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec (T := ringT L) (M1Ring.ringT_solvable L)
  have h := level_law (n := L+1) (m := L) (T := ringT L) (v := fun i => i)
      (f := fun (_ : Fin L) (b : Bool) => b) (π := π)
      (fun a b h => h)
      (fun i a ha heff => by
        have hc := copy_of_mem L ha (by omega) (by omega) heff
        constructor
        · show a.pre.var = (Fin.castSucc i : Fin (L+1))
          rw [hc]
          apply Fin.ext
          show (i : ℕ) + 1 - 1 = (i : ℕ)
          omega
        · show a.eff.val = (fun (_ : Fin L) (b : Bool) => b) i a.pre.val
          rw [hc])
      (fun i => rfl)
      (fun i => by
        refine ⟨tgt L (Fin.castSucc i), tgt L i.succ, ?_, ?_, ?_⟩
        · rw [mem_goal_iff]
        · rw [mem_goal_iff]
        · show tgt L i.succ ≠ (fun (_ : Fin L) (b : Bool) => b) i (tgt L (Fin.castSucc i))
          have harith : L - (i : ℕ) = (L - ((i : ℕ) + 1)) + 1 := by
            have := i.isLt; omega
          have hflip : tgt L i.succ = !(tgt L (Fin.castSucc i)) := by
            show alt (L - (i.succ).val) = !(alt (L - (Fin.castSucc i).val))
            rw [show (i.succ).val = (i : ℕ) + 1 from rfl,
              show (Fin.castSucc i).val = (i : ℕ) from rfl, harith, alt_succ]
            cases alt (L - ((i : ℕ) + 1)) <;> rfl
          rw [hflip]
          exact bnot_ne_self _)
      hsol hlen
  rw [hlen] at h
  exact h

end M7K
end Strips11

/-! ### Audit -/

#print axioms Strips11.M7K.kernel_cascade
#print axioms Strips11.M7K.cascade_id
#print axioms Strips11.M7K.FR_lic
#print axioms Strips11.M7K.FR_lower
#print axioms Strips11.M7K.FR_exact

#print axioms Strips11.M7K.level_law
#print axioms Strips11.M7K.bne_neg
#print axioms Strips11.M7K.step_AL
#print axioms Strips11.M7K.kernel_aux
#print axioms Strips11.M7K.FR_init_aligned
#print axioms Strips11.M7K.FR_mem_goal
#check @Strips11.M7K.level_law
#check @Strips11.M7K.kernel_cascade
#print axioms Strips11.M7K.copy_ring_level
#print axioms Strips11.M7K.chain_length_le
#check @Strips11.M7K.copy_ring_level
#check @Strips11.M7K.chain_length_le
