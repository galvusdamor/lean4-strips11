/-
  **k NON-COPY EDGES ANYWHERE ON THE CLOSED TRACK**  (swarm smw9d1d8e, member m2, direction d5)

  RESULT.  Let `n >= 2` and let `T` be a task on `Fin n` in the class `KFlip`:
  there is a sign vector `f : Fin (n-1) -> Bool` such that

    * the edge `u -> u+1` (`u < n-1`) carries the COPY actions `(u,b) -> (u+1,b)` when
      `f u = false` and the FLIP actions `(u,b) -> (u+1,!b)` when `f u = true`, for BOTH values `b`;
    * the closing edge `n-1 -> 0` carries the three-action monotone gate
      `(n-1,false) -> (0,false)`, `(n-1,false) -> (0,true)`, `(n-1,true) -> (0,true)`;
    * no other action occurs.

  Then EVERY solvable goal satisfies  `2 * minLen T <= n * (n + 3)`.

  HOW `C` DEPENDS ON `k`.  The number `k` of non-copy edges in `KFlip` is the number of `u` with
  `f u = true`; it may be ANY value from `0` up to `n-1`, and the edges may sit anywhere on the
  cycle.  The constant is `C = 1/2` (i.e. `minLen <= n(n+3)/2`) for every `k`: it does not depend
  on `k` at all.  The reason is structural, not a slack in the counting: the plan fires each edge
  exactly ONCE in the sweep phase, so the number of non-copy edges cannot lengthen it, and the
  injection phase needs a correct value at each position but never a copy at a particular edge --
  a flip edge only changes WHICH value must be injected at position `0`, namely `tr f p (aim p)`
  instead of `aim p`.  Flip edges make the schedule cheaper to describe, not more expensive.

  THERE IS NO GOAL-PATTERN CONDITION.  `PolyClass.minLen_le_ringClass` (6 hypotheses) excludes
  goals forcing `x 0 = false` together with `x (n-1) = true`; here the sweep has a single
  COLLISION edge, which may be chosen freely among the `n` edges, and the excluded pattern is
  simply the case where the collision sits on the closing edge.  If NO edge is goal-compatible the
  task is unsolvable unless the initial state already satisfies the goal (`all_bad_trivial`,
  the last-write-order lemma), so nothing is lost.

  THE TWO PHASES (addendum 230's mechanism, generalised).
  `aim f G p` is the value position `p` must carry so that firing edge `p` writes `G (p+1)`; the
  closing position is held at `false`.  `fillA` writes the shifted goal at position `p` by firing
  the gate and then pushing along the edges `0 .. p-1`, for `p = n-2` down to `0` (cost
  `n(n-1)/2`); `sweepTop` / `sweepEdge` then fires each edge once, cyclically descending, so that
  every edge reads its pre-sweep value except the one collision edge, which is goal-compatible
  (cost exactly `n`).  A bootstrap of cost at most `n` first makes `x (n-1) = false`
  (`boot_cases`).

  CONTAINMENT.  `gateT L` (`k = 0`, `M4Gate.gateT_oneClass`) and `flipT L` (`k = 1`, the flip on
  edge `0 -> 1`, `FlipOC.oneClass_flipT`) are both instances (`gateT_mem_KFlip`,
  `flipT_mem_KFlip`), and `gateT_bound'` re-proves `2 * minLen (gateT L) <= (L+1)(L+4)` from the
  general theorem.  `ringT` / the pure copy ring is NOT in the class: it has no
  `(n-1,false) -> (0,true)` action, and with `k = 0` nothing can create a `true` at position `0`
  from a `false` at `n-1`.

  WHAT THIS DOES NOT COVER.  Edges that are neither copies nor flips (a constant edge
  `(u,b) -> (u+1,c)` with `c` independent of `b`) break the injection phase, because the transport
  `tr p` from position `0` to position `p` is no longer a bijection of `Bool`: the value that
  arrives at `p` is then not controllable, and there are solvable-but-unreachable pattern pairs.
  Those are exactly the edges excluded by the hypothesis, not a gap in the argument.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.FlipTrack

set_option maxHeartbeats 4000000

namespace Strips11
namespace M2K

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  The four action shapes -/

/-- The copy action on the edge `u -> u+1`. -/
def cpA (u : Fin (n - 1)) (b : Bool) : Action (Fin n) :=
  { pre := ⟨⟨u.val, by omega⟩, b⟩, eff := ⟨⟨u.val + 1, by omega⟩, b⟩ }

/-- The flip action on the edge `u -> u+1`. -/
def flA (u : Fin (n - 1)) (b : Bool) : Action (Fin n) :=
  { pre := ⟨⟨u.val, by omega⟩, b⟩, eff := ⟨⟨u.val + 1, by omega⟩, !b⟩ }

/-- The gate action `(n-1, false) -> (i0, c)`. -/
def gAd (i0 : Fin n) (c : Bool) : Action (Fin n) :=
  { pre := ⟨⟨n - 1, by have := i0.isLt; omega⟩, false⟩, eff := ⟨i0, c⟩ }

/-- The gate action `(n-1, true) -> (i0, true)`. -/
def gBd (i0 : Fin n) : Action (Fin n) :=
  { pre := ⟨⟨n - 1, by have := i0.isLt; omega⟩, true⟩, eff := ⟨i0, true⟩ }

theorem cpA_pre_var (u : Fin (n - 1)) (b : Bool) : (cpA u b).pre.var = ⟨u.val, by omega⟩ := rfl
theorem cpA_pre_val (u : Fin (n - 1)) (b : Bool) : (cpA u b).pre.val = b := rfl
theorem cpA_eff_var (u : Fin (n - 1)) (b : Bool) : (cpA u b).eff.var = ⟨u.val + 1, by omega⟩ := rfl
theorem cpA_eff_val (u : Fin (n - 1)) (b : Bool) : (cpA u b).eff.val = b := rfl
theorem flA_pre_var (u : Fin (n - 1)) (b : Bool) : (flA u b).pre.var = ⟨u.val, by omega⟩ := rfl
theorem flA_pre_val (u : Fin (n - 1)) (b : Bool) : (flA u b).pre.val = b := rfl
theorem flA_eff_var (u : Fin (n - 1)) (b : Bool) : (flA u b).eff.var = ⟨u.val + 1, by omega⟩ := rfl
theorem flA_eff_val (u : Fin (n - 1)) (b : Bool) : (flA u b).eff.val = !b := rfl
theorem gAd_pre_val (i0 : Fin n) (c : Bool) : (gAd i0 c).pre.val = false := rfl
theorem gAd_pre_var (i0 : Fin n) (c : Bool) : (gAd i0 c).pre.var.val = n - 1 := rfl
theorem gAd_eff_var (i0 : Fin n) (c : Bool) : (gAd i0 c).eff.var = i0 := rfl
theorem gAd_eff_val (i0 : Fin n) (c : Bool) : (gAd i0 c).eff.val = c := rfl
theorem gBd_pre_val (i0 : Fin n) : (gBd i0).pre.val = true := rfl
theorem gBd_pre_var (i0 : Fin n) : (gBd i0).pre.var.val = n - 1 := rfl
theorem gBd_eff_var (i0 : Fin n) : (gBd i0).eff.var = i0 := rfl
theorem gBd_eff_val (i0 : Fin n) : (gBd i0).eff.val = true := rfl

/-- The first position. -/
def ifst (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The last position. -/
def jtop (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

@[simp] theorem ifst_val (hn : 2 ≤ n) : (ifst hn).val = 0 := rfl
@[simp] theorem jtop_val (hn : 2 ≤ n) : (jtop hn).val = n - 1 := rfl

theorem ifst_ne_jtop (hn : 2 ≤ n) : ifst hn ≠ jtop hn := by
  intro h
  have hh := congrArg Fin.val h
  simp at hh
  omega

theorem pos_ext {i j : Fin n} (h : i.val = j.val) : i = j := Fin.ext h

/-- **The class**: a closed track whose edges `0 .. n-2` are copies or flips (`f` says which)
and whose closing edge `n-1 -> i0` carries the monotone gate, plus a no-junk condition. -/
structure KFlip (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) : Prop where
  edge_mem : ∀ (u : Fin (n - 1)) (b : Bool), (if f u then flA u b else cpA u b) ∈ T.acts
  gate_mem : ∀ c : Bool, gAd (ifst hn) c ∈ T.acts
  gback_mem : gBd (ifst hn) ∈ T.acts
  all_acts : ∀ a ∈ T.acts,
    (∃ (u : Fin (n - 1)) (b : Bool), a = (if f u then flA u b else cpA u b)) ∨
      a = gAd (ifst hn) false ∨ a = gAd (ifst hn) true ∨ a = gBd (ifst hn)

/-! ### §2  Step helpers -/

theorem step_eff_val (s : State (Fin n)) (a : Action (Fin n)) : step s a a.eff.var = a.eff.val :=
  State.set_same s a.eff

theorem step_ne (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v ≠ a.eff.var) :
    step s a v = s v := State.set_other s a.eff h

theorem run_append_one (s : State (Fin n)) (l : List (Action (Fin n))) (a : Action (Fin n)) :
    run s (l ++ [a]) = step (run s l) a := by
  rw [run_append]; rfl

/-! ### §3  The edge value map, the parity `sg` and the transport `tr` -/

/-- The value map of the edge `p`: identity for a copy, negation for a flip. -/
def ev (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (b : Bool) : Bool := if f p then !b else b

theorem ev_invol (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (b : Bool) :
    ev f p (ev f p b) = b := by
  unfold ev; cases f p <;> simp

/-- The parity of the flips on the edges `0 .. p-1`. -/
def sg (f : Fin (n - 1) → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if h : k < n - 1 then (sg f k != f ⟨k, h⟩) else sg f k

theorem sg_succ (f : Fin (n - 1) → Bool) (k : ℕ) (h : k < n - 1) :
    sg f (k + 1) = (sg f k != f ⟨k, h⟩) := by
  rw [sg]; simp [dif_pos h]

/-- The transport of `b` from position `0` to position `p`. -/
def tr (f : Fin (n - 1) → Bool) (p : ℕ) (b : Bool) : Bool := if sg f p then !b else b

theorem tr_zero (f : Fin (n - 1) → Bool) (b : Bool) : tr f 0 b = b := by
  unfold tr; simp [sg]

theorem tr_invol (f : Fin (n - 1) → Bool) (p : ℕ) (b : Bool) : tr f p (tr f p b) = b := by
  unfold tr; cases sg f p <;> simp

theorem tr_succ (f : Fin (n - 1) → Bool) (k : ℕ) (h : k < n - 1) (b : Bool) :
    tr f (k + 1) b = (if f ⟨k, h⟩ then !(tr f k b) else tr f k b) := by
  unfold tr; rw [sg_succ f k h]; cases sg f k <;> cases f ⟨k, h⟩ <;> simp

theorem tr_neutral_or (f : Fin (n - 1) → Bool) (p : ℕ) (b : Bool) :
    tr f p b = b ∨ tr f p b = !b := by
  unfold tr; cases sg f p <;> simp

/-! ### §4  The aim vector and the injected value -/

/-- `aim f G j` is the value that position `j` must carry before the final sweep so that
firing edge `j` writes `G (j+1)`; the last position is held at `false` (the gate condition). -/
def aim (f : Fin (n - 1) → Bool) (G : Fin n → Bool) : Fin n → Bool := fun j =>
  if h : j.val < n - 1 then
    (if f ⟨j.val, h⟩ then !(G ⟨j.val + 1, by omega⟩) else G ⟨j.val + 1, by omega⟩)
  else false

/-- The value injected at position `0` so that a push to position `p` leaves `aim p`. -/
def vj (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin n) : Bool := tr f p.val (aim f G p)

theorem aim_top (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) :
    aim f G (jtop hn) = false := by
  unfold aim
  rw [dif_neg (by rw [jtop_val hn]; omega)]

theorem aim_low (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    aim f G ⟨p.val, by omega⟩ = (if f p then !(G ⟨p.val + 1, by omega⟩) else G ⟨p.val + 1, by omega⟩) := by
  unfold aim
  rw [dif_pos p.isLt]

theorem aim_spec (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    ev f p (aim f G ⟨p.val, by omega⟩) = G ⟨p.val + 1, by omega⟩ := by
  unfold ev
  rw [aim_low]
  cases f p <;> simp

theorem tr_vj (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    tr f p.val (vj f G ⟨p.val, by omega⟩) = aim f G ⟨p.val, by omega⟩ := tr_invol f p.val _

/-! ### §5  `actAt`: the class action at edge `p` whose pre-value is `tr p c` -/

/-- The copy/flip action at edge `p` carrying the value `tr f p.val c`. -/
def actAt (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (c : Bool) : Action (Fin n) :=
  if f p then flA p (tr f p.val c) else cpA p (tr f p.val c)

theorem actAt_pre_var (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (c : Bool) :
    (actAt f p c).pre.var = ⟨p.val, by omega⟩ := by
  unfold actAt; cases f p <;> rfl

theorem actAt_pre_val (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (c : Bool) :
    (actAt f p c).pre.val = tr f p.val c := by
  unfold actAt; cases f p <;> rfl

theorem actAt_eff_var (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (c : Bool) :
    (actAt f p c).eff.var = ⟨p.val + 1, by omega⟩ := by
  unfold actAt; cases f p <;> rfl

theorem actAt_eff_val (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (c : Bool) :
    (actAt f p c).eff.val = ev f p (tr f p.val c) := by
  unfold actAt ev; cases f p <;> rfl

theorem actAt_mem (hn : 2 ≤ n) (T : Task (Fin n)) {f : Fin (n - 1) → Bool} (hk : KFlip hn T f)
    (p : Fin (n - 1)) (c : Bool) : actAt f p c ∈ T.acts :=
  hk.edge_mem p (tr f p.val c)

theorem ev_tr (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (b : Bool) :
    ev f p (tr f p.val b) = tr f (p.val + 1) b := by
  unfold ev
  rw [tr_succ f p.val p.isLt b]

/-! ### §6  The increasing push `upA` -/

/-- Push the value injected at position `a` (namely `tr f a c`) forward to position `a+k`:
fires the edges `a, a+1, ..., a+k-1`, each with its class action. -/
def upA (f : Fin (n - 1) → Bool) (a : ℕ) (c : Bool) : (k : ℕ) → a + k ≤ n - 1 →
    List (Action (Fin n))
  | 0, _ => []
  | k + 1, h => actAt f ⟨a, by omega⟩ c :: upA f (a + 1) c k (by omega)

theorem upA_succ (f : Fin (n - 1) → Bool) (a k : ℕ) (c : Bool) (h : a + (k + 1) ≤ n - 1) :
    upA f a c (k + 1) h
      = actAt f ⟨a, by omega⟩ c :: upA f (a + 1) c k (by omega) := rfl

theorem length_upA (f : Fin (n - 1) → Bool) (a : ℕ) (c : Bool) :
    ∀ (k : ℕ) (h : a + k ≤ n - 1), (upA f a c k h).length = k
  | 0, _ => rfl
  | k + 1, h => by
      rw [upA_succ, List.length_cons, length_upA f (a + 1) c k (by omega)]

theorem run_upA (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (c : Bool) :
    ∀ (k a : ℕ) (h : a + k ≤ n - 1) (s : State (Fin n)),
      s ⟨a, by omega⟩ = tr f a c →
      (∀ m : Fin n, a < m.val → m.val ≤ a + k → run s (upA f a c k h) m = tr f m.val c) ∧
      (∀ m : Fin n, m.val ≤ a → run s (upA f a c k h) m = s m) ∧
      (∀ m : Fin n, a + k < m.val → run s (upA f a c k h) m = s m) := by
  intro k
  induction k with
  | zero =>
      intro a h s hs
      refine ⟨?_, ?_, ?_⟩
      · intro m h1 h2; omega
      · intro m _; rfl
      · intro m _; rfl
  | succ k ih =>
      intro a h s hs
      have ha : a < n - 1 := by omega
      have ha1 : a + 1 < n := by omega
      have h' : a + 1 + k ≤ n - 1 := by omega
      set act : Action (Fin n) := actAt f ⟨a, ha⟩ c with hactdef
      have heff : act.eff.var = (⟨a + 1, ha1⟩ : Fin n) := by
        rw [hactdef, actAt_eff_var]
      have hval : act.eff.val = tr f (a + 1) c := by
        rw [hactdef, actAt_eff_val, ev_tr]
      have hstep : (step s act) ⟨a + 1, ha1⟩ = tr f (a + 1) c := by
        have hm : (⟨a + 1, ha1⟩ : Fin n) = act.eff.var := heff.symm
        rw [hm, step_eff_val, hval]
      have hunf : upA f a c (k + 1) h = act :: upA f (a + 1) c k h' := by
        rw [upA_succ]
      obtain ⟨ih1, ih2, ih3⟩ := ih (a + 1) h' (step s act) hstep
      have hrun : ∀ l, run s (act :: l) = run (step s act) l := fun l => rfl
      refine ⟨?_, ?_, ?_⟩
      · intro m h1 h2
        rw [hunf, hrun]
        by_cases hm : m.val = a + 1
        · have hme : m = (⟨a + 1, ha1⟩ : Fin n) := pos_ext (by simp [hm])
          rw [ih2 m (by omega), hme, hstep]
        · rw [ih1 m (by omega) (by omega)]
      · intro m h1
        rw [hunf, hrun, ih2 m (by omega)]
        have hne : m ≠ act.eff.var := by
          rw [heff]
          intro hh
          have hc := congrArg Fin.val hh
          simp at hc
          omega
        exact step_ne s act hne
      · intro m h1
        rw [hunf, hrun, ih3 m (by omega)]
        have hne : m ≠ act.eff.var := by
          rw [heff]
          intro hh
          have hc := congrArg Fin.val hh
          simp at hc
          omega
        exact step_ne s act hne

theorem valid_upA (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (c : Bool) :
    ∀ (k a : ℕ) (h : a + k ≤ n - 1) (s : State (Fin n)),
      s ⟨a, by omega⟩ = tr f a c → T.Valid s (upA f a c k h) := by
  intro k
  induction k with
  | zero => intro a h s hs; exact trivial
  | succ k ih =>
      intro a h s hs
      have ha : a < n - 1 := by omega
      have ha1 : a + 1 < n := by omega
      have h' : a + 1 + k ≤ n - 1 := by omega
      rw [upA_succ]
      refine ⟨actAt_mem hn T hk _ c, ?_, ?_⟩
      · show s (actAt f ⟨a, ha⟩ c).pre.var = (actAt f ⟨a, ha⟩ c).pre.val
        rw [actAt_pre_var, actAt_pre_val]
        exact hs
      · have hstep : (step s (actAt f ⟨a, ha⟩ c)) ⟨a + 1, ha1⟩ = tr f (a + 1) c := by
          have heff : (actAt f ⟨a, ha⟩ c).eff.var = (⟨a + 1, ha1⟩ : Fin n) := by
            rw [actAt_eff_var]
          have hval : (actAt f ⟨a, ha⟩ c).eff.val = tr f (a + 1) c := by
            rw [actAt_eff_val, ev_tr]
          rw [heff.symm, step_eff_val, hval]
        exact ih (a + 1) h' _ hstep

/-! ### §7  One injection block: fire the gate, then push -/

/-- Fire the gate to write `vj j` at position `0`, then push it up to position `j`. -/
def blk (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (j : ℕ) (hj : j ≤ n - 2) :
    List (Action (Fin n)) :=
  gAd (ifst hn) (vj f G ⟨j, by omega⟩) :: upA f 0 (vj f G ⟨j, by omega⟩) j (by omega)

theorem length_blk (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (j : ℕ)
    (hj : j ≤ n - 2) : (blk hn f G j hj).length = j + 1 := by
  rw [blk, List.length_cons, length_upA]

theorem run_blk (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (j : ℕ) (hj : j ≤ n - 2)
    (s : State (Fin n)) (hs : s (jtop hn) = false) :
    (∀ i : Fin n, i.val ≤ j → run s (blk hn f G j hj) i = tr f i.val (vj f G ⟨j, by omega⟩)) ∧
    (∀ i : Fin n, j < i.val → run s (blk hn f G j hj) i = s i) ∧
    run s (blk hn f G j hj) (jtop hn) = false := by
  have hj1 : j < n := by omega
  set g : Action (Fin n) := gAd (ifst hn) (vj f G ⟨j, hj1⟩) with hgdef
  set c : Bool := vj f G ⟨j, hj1⟩ with hcdef
  have hgunf : blk hn f G j hj = g :: upA f 0 c j (by omega) := by
    rw [blk, hgdef, hcdef]
  have hgeff : g.eff.var = (⟨0, by omega⟩ : Fin n) := by
    rw [hgdef, gAd_eff_var]; exact pos_ext (by simp [ifst_val])
  have hgval : g.eff.val = c := by rw [hgdef, gAd_eff_val]
  have hstep0 : (step s g) ⟨0, by omega⟩ = tr f 0 c := by
    have hm : (⟨0, by omega⟩ : Fin n) = g.eff.var := hgeff.symm
    rw [hm, step_eff_val, hgval, tr_zero]
  obtain ⟨hp1, hp2, hp3⟩ := run_upA hn f c j 0 (by omega) (step s g) hstep0
  have hrun : ∀ l, run s (g :: l) = run (step s g) l := fun l => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [hgunf, hrun]
    by_cases hi0 : i.val = 0
    · have hie : i = (⟨0, by omega⟩ : Fin n) := pos_ext (by simp [hi0])
      rw [hp2 i (by omega), hie, hstep0]
    · rw [hp1 i (by omega) (by omega)]
  · intro i hi
    rw [hgunf, hrun, hp3 i (by omega)]
    have hne : i ≠ g.eff.var := by
      rw [hgeff]
      intro hh
      have hc' := congrArg Fin.val hh
      simp at hc'
      omega
    exact step_ne s g hne
  · have htop : n - 1 > j := by omega
    rw [hgunf, hrun, hp3 (jtop hn) (by rw [jtop_val hn]; omega)]
    have hne : jtop hn ≠ g.eff.var := by
      rw [hgeff]
      intro hh
      have hc' := congrArg Fin.val hh
      simp at hc'
      omega
    rw [step_ne s g hne]
    exact hs

theorem valid_blk (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) (j : ℕ) (hj : j ≤ n - 2)
    (s : State (Fin n)) (hs : s (jtop hn) = false) : T.Valid s (blk hn f G j hj) := by
  have hj1 : j < n := by omega
  set g : Action (Fin n) := gAd (ifst hn) (vj f G ⟨j, hj1⟩) with hgdef
  set c : Bool := vj f G ⟨j, hj1⟩ with hcdef
  have hgunf : blk hn f G j hj = g :: upA f 0 c j (by omega) := by
    rw [blk, hgdef, hcdef]
  have hgeff : g.eff.var = (⟨0, by omega⟩ : Fin n) := by
    rw [hgdef, gAd_eff_var]; exact pos_ext (by simp [ifst_val])
  have hgval : g.eff.val = c := by rw [hgdef, gAd_eff_val]
  have hstep0 : (step s g) ⟨0, by omega⟩ = tr f 0 c := by
    have hm : (⟨0, by omega⟩ : Fin n) = g.eff.var := hgeff.symm
    rw [hm, step_eff_val, hgval, tr_zero]
  rw [hgunf]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgdef]; exact KFlip.gate_mem hk _
  · rw [hgdef]; exact hs
  · refine valid_upA hn T f hk c j 0 (by omega) (step s g) hstep0

/-! ### §8  The injection phase -/

/-- The blocks for `j = m, m-1, ..., 0`. -/
def fillA (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) :
    (m : ℕ) → m ≤ n - 2 → List (Action (Fin n))
  | 0, _ => blk hn f G 0 (by omega)
  | m + 1, h => blk hn f G (m + 1) (by omega) ++ fillA hn f G m (by omega)

theorem fillA_irrel (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool)
    (m : ℕ) (h1 h2 : m ≤ n - 2) : fillA hn f G m h1 = fillA hn f G m h2 := by
  rw [Subsingleton.elim h1 h2]

theorem arith_fill (m L : ℕ) (h : 2 * L = (m + 1) * (m + 2)) :
    2 * (m + 1 + 1 + L) = (m + 1 + 1) * (m + 1 + 2) := by
  have e : 2 * (m + 1 + 1 + L) = 2 * (m + 1 + 1) + 2 * L := by ring
  rw [e, h]; ring

theorem length_fillA (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n - 2), 2 * (fillA hn f G m hm).length = (m + 1) * (m + 2)
  | 0, hm => by
      rw [show fillA hn f G 0 hm = blk hn f G 0 (by omega) from rfl, length_blk]
  | m + 1, hm => by
      have hm' : m ≤ n - 2 := by omega
      have hunf : fillA hn f G (m + 1) hm
          = blk hn f G (m + 1) (by omega) ++ fillA hn f G m (by omega) := rfl
      rw [hunf, List.length_append, length_blk,
        fillA_irrel hn f G m (by omega) hm']
      exact arith_fill m _ (length_fillA hn f G m hm')

theorem run_fillA (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n - 2) (s : State (Fin n)), s (jtop hn) = false →
      (∀ i : Fin n, i.val ≤ m → run s (fillA hn f G m hm) i = aim f G i) ∧
      (∀ i : Fin n, m < i.val → run s (fillA hn f G m hm) i = s i) := by
  intro m
  induction m with
  | zero =>
      intro hm s hs
      obtain ⟨hb1, hb2, -⟩ := run_blk hn f G 0 (by omega) s hs
      have hunf : fillA hn f G 0 hm = blk hn f G 0 (by omega) := rfl
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [hunf, hb1 i (by omega)]
        have hi0 : i = (⟨0, by omega⟩ : Fin n) := Fin.ext (by show i.val = 0; omega)
        rw [hi0]
        have hp : (0 : ℕ) < n - 1 := by omega
        exact tr_vj f G ⟨0, hp⟩
      · intro i hi
        rw [hunf]; exact hb2 i (by omega)
  | succ m ih =>
      intro hm s hs
      have hm' : m ≤ n - 2 := by omega
      obtain ⟨hb1, hb2, hb3⟩ := run_blk hn f G (m + 1) (by omega) s hs
      obtain ⟨hi1, hi2⟩ := ih hm' (run s (blk hn f G (m + 1) (by omega))) hb3
      have hunf : fillA hn f G (m + 1) hm
          = blk hn f G (m + 1) (by omega) ++ fillA hn f G m (by omega) := rfl
      have hirr : fillA hn f G m (by omega) = fillA hn f G m hm' :=
        fillA_irrel hn f G m _ _
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [hunf, run_append, hirr]
        by_cases hic : i.val ≤ m
        · exact hi1 i hic
        · have hmi : m + 1 < n := by omega
          have hie : i = (⟨m + 1, hmi⟩ : Fin n) := Fin.ext (by show i.val = m + 1; omega)
          rw [hi2 i (by omega), hb1 i (by omega), hie]
          have hp : (m + 1 : ℕ) < n - 1 := by omega
          exact tr_vj f G ⟨m + 1, hp⟩
      · intro i hi
        rw [hunf, run_append, hirr, hi2 i (by omega)]
        exact hb2 i (by omega)

theorem valid_fillA (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n - 2) (s : State (Fin n)), s (jtop hn) = false →
      T.Valid s (fillA hn f G m hm) := by
  intro m
  induction m with
  | zero =>
      intro hm s hs
      rw [show fillA hn f G 0 hm = blk hn f G 0 (by omega) from rfl]
      exact valid_blk hn T f hk G 0 (by omega) s hs
  | succ m ih =>
      intro hm s hs
      obtain ⟨-, -, hb3⟩ := run_blk hn f G (m + 1) (by omega) s hs
      have hm' : m ≤ n - 2 := by omega
      have hunf : fillA hn f G (m + 1) hm
          = blk hn f G (m + 1) (by omega) ++ fillA hn f G m (by omega) := rfl
      have hirr : fillA hn f G m (by omega) = fillA hn f G m hm' := fillA_irrel hn f G m _ _
      rw [hunf, valid_append, hirr]
      exact ⟨valid_blk hn T f hk G (m + 1) (by omega) s hs,
        ih hm' (run s (blk hn f G (m + 1) (by omega))) hb3⟩

/-! ### §9  The descending sweep over an interval -/

/-- Fire the edges `a+k-1, a+k-2, ..., a` in that (descending) order. -/
def downA (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (a : ℕ) :
    (k : ℕ) → a + k ≤ n - 1 → List (Action (Fin n))
  | 0, _ => []
  | k + 1, h => actAt f ⟨a + k, by omega⟩ (vj f G ⟨a + k, by omega⟩) ::
      downA f G a k (by omega)

theorem downA_succ (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (a k : ℕ)
    (h : a + (k + 1) ≤ n - 1) :
    downA f G a (k + 1) h
      = actAt f ⟨a + k, by omega⟩ (vj f G ⟨a + k, by omega⟩) ::
        downA f G a k (by omega) := rfl

theorem length_downA (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (a : ℕ) :
    ∀ (k : ℕ) (h : a + k ≤ n - 1), (downA f G a k h).length = k
  | 0, _ => rfl
  | k + 1, h => by
      rw [downA_succ, List.length_cons, length_downA f G a k (by omega)]

theorem actAt_pre_aim (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    (actAt f p (vj f G ⟨p.val, by omega⟩)).pre.val = aim f G ⟨p.val, by omega⟩ := by
  rw [actAt_pre_val]; exact tr_vj f G p

theorem actAt_eff_goal (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    (actAt f p (vj f G ⟨p.val, by omega⟩)).eff.val = G ⟨p.val + 1, by omega⟩ := by
  rw [actAt_eff_val, tr_vj]; exact aim_spec f G p

theorem run_downA (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) :
    ∀ (k a : ℕ) (h : a + k ≤ n - 1) (s : State (Fin n)),
      (∀ p : Fin n, a ≤ p.val → p.val ≤ a + k → s p = aim f G p) →
      (∀ m : Fin n, a < m.val → m.val ≤ a + k → run s (downA f G a k h) m = G m) ∧
      (∀ m : Fin n, m.val ≤ a → run s (downA f G a k h) m = s m) ∧
      (∀ m : Fin n, a + k < m.val → run s (downA f G a k h) m = s m) := by
  intro k
  induction k with
  | zero =>
      intro a h s hs
      exact ⟨by intro m h1 h2; omega, by intro m _; rfl, by intro m _; rfl⟩
  | succ k ih =>
      intro a h s hs
      have ha : a + k < n - 1 := by omega
      have h' : a + k ≤ n - 1 := by omega
      have hk1 : a + k + 1 < n := by omega
      have hk0 : a + k < n := by omega
      set act : Action (Fin n) := actAt f ⟨a + k, ha⟩ (vj f G ⟨a + k, hk0⟩) with hactdef
      have heff : act.eff.var = (⟨a + k + 1, hk1⟩ : Fin n) := by
        rw [hactdef, actAt_eff_var]
      have hval : act.eff.val = G ⟨a + k + 1, hk1⟩ := by
        rw [hactdef]; exact actAt_eff_goal f G ⟨a + k, ha⟩
      have hpre : s (actAt f ⟨a + k, ha⟩ (vj f G ⟨a + k, hk0⟩)).pre.var
          = (actAt f ⟨a + k, ha⟩ (vj f G ⟨a + k, hk0⟩)).pre.val := by
        rw [actAt_pre_var, actAt_pre_aim]
        have h1' : a ≤ (⟨a + k, hk0⟩ : Fin n).val := by simp only [Fin.val_mk]; omega
        have h2' : (⟨a + k, hk0⟩ : Fin n).val ≤ a + k := by simp only [Fin.val_mk]; omega
        exact hs ⟨a + k, hk0⟩ h1' (by omega)
      have hs' : ∀ p : Fin n, a ≤ p.val → p.val ≤ a + k → (step s act) p = aim f G p := by
        intro p h1 h2
        have hne : p ≠ act.eff.var := by
          rw [heff]
          intro hh
          have hc := congrArg Fin.val hh
          simp at hc
          omega
        rw [step_ne s act hne]
        exact hs p h1 (by omega)
      obtain ⟨ih1, ih2, ih3⟩ := ih a h' (step s act) hs'
      have hunf : downA f G a (k + 1) h = act :: downA f G a k h' := by rw [downA_succ]
      have hrun : ∀ l, run s (act :: l) = run (step s act) l := fun l => rfl
      refine ⟨?_, ?_, ?_⟩
      · intro m h1 h2
        rw [hunf, hrun]
        by_cases hm : m.val = a + k + 1
        · have hme : m = (⟨a + k + 1, hk1⟩ : Fin n) := pos_ext (by simp [hm])
          rw [ih3 m (by omega), hme]
          have hstep : (step s act) (⟨a + k + 1, hk1⟩ : Fin n) = act.eff.val := by
            have hh : (⟨a + k + 1, hk1⟩ : Fin n) = act.eff.var := heff.symm
            rw [hh, step_eff_val]
          rw [hstep, hval]
        · rw [ih1 m (by omega) (by omega)]
      · intro m h1
        rw [hunf, hrun, ih2 m h1]
        have hne : m ≠ act.eff.var := by
          rw [heff]
          intro hh
          have hc := congrArg Fin.val hh
          simp at hc
          omega
        exact step_ne s act hne
      · intro m h1
        rw [hunf, hrun, ih3 m (by omega)]
        have hne : m ≠ act.eff.var := by
          rw [heff]
          intro hh
          have hc := congrArg Fin.val hh
          simp at hc
          omega
        exact step_ne s act hne

theorem valid_downA (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) :
    ∀ (k a : ℕ) (h : a + k ≤ n - 1) (s : State (Fin n)),
      (∀ p : Fin n, a ≤ p.val → p.val ≤ a + k → s p = aim f G p) →
      T.Valid s (downA f G a k h) := by
  intro k
  induction k with
  | zero => intro a h s hs; exact trivial
  | succ k ih =>
      intro a h s hs
      have ha : a + k < n - 1 := by omega
      have h' : a + k ≤ n - 1 := by omega
      have hk1 : a + k + 1 < n := by omega
      have hk0 : a + k < n := by omega
      rw [downA_succ]
      refine ⟨actAt_mem hn T hk _ _, ?_, ?_⟩
      · show s (actAt f ⟨a + k, ha⟩ (vj f G ⟨a + k, hk0⟩)).pre.var
            = (actAt f ⟨a + k, ha⟩ (vj f G ⟨a + k, hk0⟩)).pre.val
        rw [actAt_pre_var, actAt_pre_aim]
        have h1' : a ≤ (⟨a + k, hk0⟩ : Fin n).val := by simp only [Fin.val_mk]; omega
        have h2' : (⟨a + k, hk0⟩ : Fin n).val ≤ a + k := by simp only [Fin.val_mk]; omega
        exact hs ⟨a + k, hk0⟩ h1' (by omega)
      · apply ih a h'
        intro p h1 h2
        have hne : p ≠ (actAt f ⟨a + k, ha⟩ (vj f G ⟨a + k, hk0⟩)).eff.var := by
          rw [actAt_eff_var]
          intro hh
          have hc := congrArg Fin.val hh
          simp at hc
          omega
        rw [step_ne s _ hne]
        exact hs p h1 (by omega)

/-! ### §10  The two collision actions -/

/-- The gate action that reads `G (n-1)` and writes `G 0`. -/
def gateAct (hn : 2 ≤ n) (G : Fin n → Bool) : Action (Fin n) :=
  if G (jtop hn) = false then gAd (ifst hn) (G (ifst hn)) else gBd (ifst hn)

/-- The goal-compatibility of the closing edge. -/
def okGate (hn : 2 ≤ n) (G : Fin n → Bool) : Prop :=
  G (ifst hn) = true ∨ G (jtop hn) = false

/-- The class action at a copy/flip edge `p` reading `G p`. -/
def cmpA (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) : Action (Fin n) :=
  if f p then flA p (G ⟨p.val, by omega⟩) else cpA p (G ⟨p.val, by omega⟩)

/-- The goal-compatibility of a copy/flip edge. -/
def okEdge (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) : Prop :=
  ev f p (G ⟨p.val, by omega⟩) = G ⟨p.val + 1, by omega⟩

theorem gateAct_mem (hn : 2 ≤ n) (T : Task (Fin n)) {f : Fin (n - 1) → Bool} (hk : KFlip hn T f)
    (G : Fin n → Bool) : gateAct hn G ∈ T.acts := by
  unfold gateAct
  by_cases h : G (jtop hn) = false
  · rw [if_pos h]; exact KFlip.gate_mem hk _
  · rw [if_neg h]; exact KFlip.gback_mem hk

theorem gateAct_pre (hn : 2 ≤ n) (G : Fin n → Bool) :
    (gateAct hn G).pre.var = jtop hn ∧ (gateAct hn G).pre.val = G (jtop hn) := by
  unfold gateAct
  by_cases h : G (jtop hn) = false
  · rw [if_pos h]
    exact ⟨pos_ext (by rw [gAd_pre_var, jtop_val hn]), by rw [gAd_pre_val]; exact h.symm⟩
  · rw [if_neg h]
    have h2 : G (jtop hn) = true := by cases hg : G (jtop hn) <;> simp_all
    exact ⟨pos_ext (by rw [gBd_pre_var, jtop_val hn]), by rw [gBd_pre_val]; exact h2.symm⟩

theorem gateAct_eff (hn : 2 ≤ n) (G : Fin n → Bool) (hG : okGate hn G) :
    (gateAct hn G).eff.var = ifst hn ∧ (gateAct hn G).eff.val = G (ifst hn) := by
  unfold gateAct
  by_cases h : G (jtop hn) = false
  · rw [if_pos h]
    exact ⟨gAd_eff_var _ _, gAd_eff_val _ _⟩
  · rw [if_neg h]
    have h2 : G (ifst hn) = true := by
      rcases hG with h3 | h3
      · exact h3
      · exact absurd h3 h
    exact ⟨gBd_eff_var _, by rw [gBd_eff_val]; exact h2.symm⟩

theorem cmpA_mem (hn : 2 ≤ n) (T : Task (Fin n)) {f : Fin (n - 1) → Bool} (hk : KFlip hn T f)
    (G : Fin n → Bool) (p : Fin (n - 1)) : cmpA f G p ∈ T.acts :=
  hk.edge_mem p (G ⟨p.val, by omega⟩)

theorem cmpA_pre (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    (cmpA f G p).pre.var = ⟨p.val, by omega⟩ ∧ (cmpA f G p).pre.val = G ⟨p.val, by omega⟩ := by
  unfold cmpA
  by_cases h : f p = true
  · rw [if_pos h]
    exact ⟨flA_pre_var _ _, by rw [flA_pre_val]⟩
  · rw [if_neg h]
    exact ⟨cpA_pre_var _ _, by rw [cpA_pre_val]⟩

theorem cmpA_eff (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    (cmpA f G p).eff.var = ⟨p.val + 1, by omega⟩ ∧
      (cmpA f G p).eff.val = ev f p (G ⟨p.val, by omega⟩) := by
  unfold cmpA
  by_cases h : f p = true
  · rw [if_pos h]
    exact ⟨flA_eff_var _ _, by rw [flA_eff_val]; simp [ev, h]⟩
  · rw [if_neg h]
    exact ⟨cpA_eff_var _ _, by rw [cpA_eff_val]; simp [ev, h]⟩

theorem gAd_pre_sat (hn : 2 ≤ n) {s : State (Fin n)} (c : Bool)
    (h : State.Sat s (gAd (ifst hn) c).pre) : s (jtop hn) = false := by
  have hpv : (gAd (ifst hn) c).pre.var = jtop hn :=
    pos_ext (by rw [gAd_pre_var, jtop_val hn])
  have hpval : (gAd (ifst hn) c).pre.val = false := gAd_pre_val _ _
  have h' : s (gAd (ifst hn) c).pre.var = (gAd (ifst hn) c).pre.val := h
  rw [hpv, hpval] at h'
  exact h'

theorem gBd_pre_sat (hn : 2 ≤ n) {s : State (Fin n)}
    (h : State.Sat s (gBd (ifst hn)).pre) : s (jtop hn) = true := by
  have hpv : (gBd (ifst hn)).pre.var = jtop hn :=
    pos_ext (by rw [gBd_pre_var, jtop_val hn])
  have hpval : (gBd (ifst hn)).pre.val = true := gBd_pre_val _
  have h' : s (gBd (ifst hn)).pre.var = (gBd (ifst hn)).pre.val := h
  rw [hpv, hpval] at h'
  exact h'

theorem edge_pre (f : Fin (n - 1) → Bool) (u : Fin (n - 1)) (b : Bool) :
    (if f u then flA u b else cpA u b).pre.var = ⟨u.val, by omega⟩ ∧
      (if f u then flA u b else cpA u b).pre.val = b := by
  by_cases h : f u = true
  · rw [if_pos h]; exact ⟨flA_pre_var _ _, flA_pre_val _ _⟩
  · rw [if_neg h]; exact ⟨cpA_pre_var _ _, cpA_pre_val _ _⟩

theorem edge_eff (f : Fin (n - 1) → Bool) (u : Fin (n - 1)) (b : Bool) :
    (if f u then flA u b else cpA u b).eff.var = ⟨u.val + 1, by omega⟩ ∧
      (if f u then flA u b else cpA u b).eff.val = ev f u b := by
  by_cases h : f u = true
  · rw [if_pos h]; exact ⟨flA_eff_var _ _, by rw [flA_eff_val]; simp [ev, h]⟩
  · rw [if_neg h]; exact ⟨cpA_eff_var _ _, by rw [cpA_eff_val]; simp [ev, h]⟩

/-! ### §11  The sweep when the closing edge is the collision -/

/-- Descending sweep over the edges `n-2 .. 0`, then the closing edge. -/
def sweepTop (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) : List (Action (Fin n)) :=
  downA f G 0 (n - 1) (by omega) ++ [gateAct hn G]

theorem length_sweepTop (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) :
    (sweepTop hn f G).length = n := by
  rw [sweepTop, List.length_append, length_downA, List.length_singleton]
  omega

theorem run_sweepTop (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (hG : okGate hn G)
    (s : State (Fin n)) (hs : ∀ q : Fin n, s q = aim f G q) :
    ∀ m : Fin n, run s (sweepTop hn f G) m = G m := by
  have hz : ∀ q : Fin n, 0 ≤ q.val → q.val ≤ 0 + (n - 1) → s q = aim f G q :=
    fun q _ _ => hs q
  obtain ⟨hd1, hd2, hd3⟩ := run_downA hn f G (n - 1) 0 (by omega) s hz
  set s1 : State (Fin n) := run s (downA f G 0 (n - 1) (by omega)) with hs1
  have htop : s1 (jtop hn) = G (jtop hn) :=
    hd1 (jtop hn) (by rw [jtop_val hn]; omega) (by rw [jtop_val hn]; omega)
  have hzer : s1 (ifst hn) = aim f G (ifst hn) := by
    rw [hd2 (ifst hn) (by rw [ifst_val hn])]
    exact hs _
  obtain ⟨hprev, hpreval⟩ := gateAct_pre hn G
  obtain ⟨heffv, heffval⟩ := gateAct_eff hn G hG
  have hpre1 : s1.Sat (gateAct hn G).pre := by
    show s1 (gateAct hn G).pre.var = (gateAct hn G).pre.val
    rw [hprev, hpreval]; exact htop
  intro m
  rw [sweepTop, run_append, hs1.symm]
  show step s1 (gateAct hn G) m = G m
  by_cases hm : m = ifst hn
  · rw [hm]
    have hstep : step s1 (gateAct hn G) (ifst hn) = (gateAct hn G).eff.val := by
      have h := step_eff_val s1 (gateAct hn G)
      rw [heffv] at h
      exact h
    rw [hstep, heffval]
  · rw [step_ne s1 _ (by rw [heffv]; exact hm)]
    exact hd1 m (by
      have h0 : m.val ≠ 0 := by
        intro h0
        exact hm (pos_ext (by rw [ifst_val hn]; exact h0))
      omega) (by have := m.isLt; omega)

theorem valid_sweepTop (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) (hG : okGate hn G) (s : State (Fin n))
    (hs : ∀ q : Fin n, s q = aim f G q) : T.Valid s (sweepTop hn f G) := by
  have hz : ∀ q : Fin n, 0 ≤ q.val → q.val ≤ 0 + (n - 1) → s q = aim f G q :=
    fun q _ _ => hs q
  have hdv : T.Valid s (downA f G 0 (n - 1) (by omega)) :=
    valid_downA hn T f hk G (n - 1) 0 (by omega) s hz
  obtain ⟨hd1, hd2, hd3⟩ := run_downA hn f G (n - 1) 0 (by omega) s hz
  have htop : run s (downA f G 0 (n - 1) (by omega)) (jtop hn) = G (jtop hn) :=
    hd1 (jtop hn) (by rw [jtop_val hn]; omega) (by rw [jtop_val hn]; omega)
  obtain ⟨hprev, hpreval⟩ := gateAct_pre hn G
  have hpre1 : (run s (downA f G 0 (n - 1) (by omega))).Sat (gateAct hn G).pre := by
    show (run s (downA f G 0 (n - 1) (by omega))) (gateAct hn G).pre.var
      = (gateAct hn G).pre.val
    rw [hprev, hpreval]; exact htop
  rw [sweepTop, valid_append]
  exact ⟨hdv, gateAct_mem hn T hk G, hpre1, trivial⟩

/-! ### §12  The sweep when a copy/flip edge is the collision -/

/-- Descending sweep over `p-1 .. 0`, the closing edge, `n-2 .. p+1`, then edge `p`. -/
def sweepEdge (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool) (p : Fin (n - 1)) :
    List (Action (Fin n)) :=
  ((downA f G 0 p.val (by omega) ++ [gAd (ifst hn) (G (ifst hn))]) ++
    downA f G (p.val + 1) (n - 2 - p.val) (by omega)) ++ [cmpA f G p]

theorem length_sweepEdge (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool)
    (p : Fin (n - 1)) : (sweepEdge hn f G p).length = n := by
  rw [sweepEdge, List.length_append, List.length_append, List.length_append,
    length_downA, length_downA, List.length_singleton, List.length_singleton]
  have := p.isLt
  omega

theorem run_sweepEdge (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (G : Fin n → Bool)
    (p : Fin (n - 1)) (hok : okEdge f G p) (s : State (Fin n))
    (hs : ∀ q : Fin n, s q = aim f G q) :
    ∀ m : Fin n, run s (sweepEdge hn f G p) m = G m := by
  have hlt : p.val < n - 1 := by have := p.isLt; omega
  -- piece 1
  have hz1 : ∀ q : Fin n, 0 ≤ q.val → q.val ≤ 0 + p.val → s q = aim f G q :=
    fun q _ _ => hs q
  obtain ⟨hd1, hd2, hd3⟩ := run_downA hn f G p.val 0 (by omega) s hz1
  set s1 : State (Fin n) := run s (downA f G 0 p.val (by omega)) with hs1
  have hs1aim : ∀ q : Fin n, p.val < q.val → s1 q = aim f G q := by
    intro q hq
    rw [hd3 q (by omega)]
    exact hs q
  have hs1pos : ∀ q : Fin n, 0 < q.val → q.val ≤ p.val → s1 q = G q :=
    fun q h1 h2 => hd1 q h1 (by omega)
  -- the closing edge
  have htop1 : s1 (jtop hn) = false := by
    rw [hs1aim (jtop hn) (by rw [jtop_val hn]; omega), aim_top hn]
  have hg : (gAd (ifst hn) (G (ifst hn))) = (gAd (ifst hn) (G (ifst hn))) := rfl
  have hgeff : (gAd (ifst hn) (G (ifst hn))).eff.var = ifst hn := gAd_eff_var _ _
  have hgpre : s1.Sat (gAd (ifst hn) (G (ifst hn))).pre := by
    show s1 (gAd (ifst hn) (G (ifst hn))).pre.var
      = (gAd (ifst hn) (G (ifst hn))).pre.val
    have hpe : (gAd (ifst hn) (G (ifst hn))).pre.var = jtop hn :=
      pos_ext (by rw [gAd_pre_var, jtop_val hn])
    have hpv : (gAd (ifst hn) (G (ifst hn))).pre.val = false := gAd_pre_val _ _
    rw [hpe, hpv]
    exact htop1
  set s2 : State (Fin n) := step s1 (gAd (ifst hn) (G (ifst hn))) with hs2
  have hs2zero : s2 (ifst hn) = G (ifst hn) := by
    rw [hs2]
    have h := step_eff_val s1 (gAd (ifst hn) (G (ifst hn)))
    rw [hgeff] at h
    rw [h, gAd_eff_val]
  have hs2oth : ∀ q : Fin n, q.val ≠ 0 → s2 q = s1 q := by
    intro q hq
    rw [hs2]
    exact step_ne s1 _ (v := q) (by
      intro hh
      have hc := congrArg Fin.val hh
      rw [gAd_eff_var] at hc
      simp at hc
      omega)
  -- piece 2
  have hz2 : ∀ q : Fin n, p.val + 1 ≤ q.val → q.val ≤ p.val + 1 + (n - 2 - p.val) →
      s2 q = aim f G q := by
    intro q h1 h2
    have hq0 : q.val ≠ 0 := by omega
    rw [hs2oth q hq0]
    exact hs1aim q (by omega)
  obtain ⟨he1, he2, he3⟩ := run_downA hn f G (n - 2 - p.val) (p.val + 1) (by omega) s2 hz2
  set s3 : State (Fin n) := run s2 (downA f G (p.val + 1) (n - 2 - p.val) (by omega)) with hs3
  have hs3low : ∀ q : Fin n, q.val ≤ p.val + 1 → s3 q = s2 q :=
    fun q hq => he2 q hq
  have hs3high : ∀ q : Fin n, p.val + 1 < q.val → s3 q = G q :=
    fun q hq => he1 q hq (by have := q.isLt; omega)
  -- the collision action
  obtain ⟨hcprev, hcpreval⟩ := cmpA_pre f G p
  obtain ⟨hceffv, hceffval⟩ := cmpA_eff f G p
  have hcp1 : (⟨p.val, by omega⟩ : Fin n).val ≤ p.val := le_rfl
  have hpre3 : s3.Sat (cmpA f G p).pre := by
    show s3 (cmpA f G p).pre.var = (cmpA f G p).pre.val
    rw [hcprev, hcpreval]
    by_cases h0 : p.val = 0
    · have hpi : (⟨p.val, by omega⟩ : Fin n) = ifst hn := Fin.ext (by rw [ifst_val hn]; omega)
      rw [hpi, hs3low (ifst hn) (by rw [ifst_val hn]; omega), hs2zero]
    · rw [hs3low (⟨p.val, by omega⟩) (by omega),
        hs2oth (⟨p.val, by omega⟩) (by simp only [Fin.val_mk]; omega)]
      exact hs1pos (⟨p.val, by omega⟩) (by simp only [Fin.val_mk]; omega) hcp1
  intro m
  rw [sweepEdge, run_append, run_append, run_append, hs1.symm]
  show step (run (step s1 (gAd (ifst hn) (G (ifst hn))))
      (downA f G (p.val + 1) (n - 2 - p.val) (by omega))) (cmpA f G p) m = G m
  rw [← hs2, ← hs3]
  by_cases hm : m.val = p.val + 1
  · have hmi : m = (⟨p.val + 1, by omega⟩ : Fin n) := Fin.ext (by omega)
    rw [hmi]
    have h := step_eff_val s3 (cmpA f G p)
    rw [hceffv] at h
    rw [h, hceffval]
    exact hok
  · have hne : m ≠ (cmpA f G p).eff.var := by
      rw [hceffv]
      intro hh
      have hc := congrArg Fin.val hh
      simp at hc
      omega
    rw [step_ne s3 _ hne]
    by_cases hml : m.val ≤ p.val
    · rw [hs3low m (by omega)]
      by_cases h0 : m.val = 0
      · have hmi : m = ifst hn := Fin.ext (by rw [ifst_val hn]; omega)
        rw [hmi, hs2zero]
      · rw [hs2oth m (by omega)]
        exact hs1pos m (by omega) hml
    · exact hs3high m (by omega)

theorem valid_sweepEdge (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) (p : Fin (n - 1)) (s : State (Fin n))
    (hs : ∀ q : Fin n, s q = aim f G q) : T.Valid s (sweepEdge hn f G p) := by
  have hlt : p.val < n - 1 := by have := p.isLt; omega
  have hz1 : ∀ q : Fin n, 0 ≤ q.val → q.val ≤ 0 + p.val → s q = aim f G q :=
    fun q _ _ => hs q
  have hdv1 : T.Valid s (downA f G 0 p.val (by omega)) :=
    valid_downA hn T f hk G p.val 0 (by omega) s hz1
  obtain ⟨hd1, hd2, hd3⟩ := run_downA hn f G p.val 0 (by omega) s hz1
  set s1 : State (Fin n) := run s (downA f G 0 p.val (by omega)) with hs1
  have hs1aim : ∀ q : Fin n, p.val < q.val → s1 q = aim f G q := by
    intro q hq
    rw [hd3 q (by omega)]
    exact hs q
  have htop1 : s1 (jtop hn) = false := by
    rw [hs1aim (jtop hn) (by rw [jtop_val hn]; omega), aim_top hn]
  have hgeff : (gAd (ifst hn) (G (ifst hn))).eff.var = ifst hn := gAd_eff_var _ _
  have hgpre : s1.Sat (gAd (ifst hn) (G (ifst hn))).pre := by
    show s1 (gAd (ifst hn) (G (ifst hn))).pre.var
      = (gAd (ifst hn) (G (ifst hn))).pre.val
    have hpe : (gAd (ifst hn) (G (ifst hn))).pre.var = jtop hn :=
      pos_ext (by rw [gAd_pre_var, jtop_val hn])
    have hpv : (gAd (ifst hn) (G (ifst hn))).pre.val = false := gAd_pre_val _ _
    rw [hpe, hpv]
    exact htop1
  have hdv2 : T.Valid s1 [gAd (ifst hn) (G (ifst hn))] :=
    ⟨KFlip.gate_mem hk _, hgpre, trivial⟩
  set s2 : State (Fin n) := step s1 (gAd (ifst hn) (G (ifst hn))) with hs2
  have hs2oth : ∀ q : Fin n, q.val ≠ 0 → s2 q = s1 q := by
    intro q hq
    rw [hs2]
    exact step_ne s1 _ (v := q) (by
      intro hh
      have hc := congrArg Fin.val hh
      rw [gAd_eff_var] at hc
      simp at hc
      omega)
  have hz2 : ∀ q : Fin n, p.val + 1 ≤ q.val → q.val ≤ p.val + 1 + (n - 2 - p.val) →
      s2 q = aim f G q := by
    intro q h1 h2
    have hq0 : q.val ≠ 0 := by omega
    rw [hs2oth q hq0]
    exact hs1aim q (by omega)
  have hdv3 : T.Valid s2 (downA f G (p.val + 1) (n - 2 - p.val) (by omega)) :=
    valid_downA hn T f hk G (n - 2 - p.val) (p.val + 1) (by omega) s2 hz2
  obtain ⟨he1, he2, he3⟩ := run_downA hn f G (n - 2 - p.val) (p.val + 1) (by omega) s2 hz2
  set s3 : State (Fin n) := run s2 (downA f G (p.val + 1) (n - 2 - p.val) (by omega)) with hs3
  have hs3low : ∀ q : Fin n, q.val ≤ p.val + 1 → s3 q = s2 q :=
    fun q hq => he2 q hq
  have hs2zero : s2 (ifst hn) = G (ifst hn) := by
    rw [hs2]
    have h := step_eff_val s1 (gAd (ifst hn) (G (ifst hn)))
    rw [hgeff] at h
    rw [h, gAd_eff_val]
  have hcpre3 : s3.Sat (cmpA f G p).pre := by
    obtain ⟨hcprev, hcpreval⟩ := cmpA_pre f G p
    show s3 (cmpA f G p).pre.var = (cmpA f G p).pre.val
    rw [hcprev, hcpreval]
    by_cases h0 : p.val = 0
    · have hpi : (⟨p.val, by omega⟩ : Fin n) = ifst hn := Fin.ext (by rw [ifst_val hn]; omega)
      rw [hpi, hs3low (ifst hn) (by rw [ifst_val hn]; omega), hs2zero]
    · have hkv : (⟨p.val, by omega⟩ : Fin n).val = p.val := rfl
      have hs1pos : s1 (⟨p.val, by omega⟩) = G ⟨p.val, by omega⟩ :=
        hd1 (⟨p.val, by omega⟩) (by rw [hkv]; omega) (by rw [hkv]; omega)
      rw [hs3low (⟨p.val, by omega⟩) (by rw [hkv]; omega),
        hs2oth (⟨p.val, by omega⟩) (by rw [hkv]; omega)]
      exact hs1pos
  rw [sweepEdge, valid_append, valid_append, valid_append]
  have e1 : run s (downA f G 0 p.val (by omega) ++ [gAd (ifst hn) (G (ifst hn))]) = s2 := by
    rw [run_append]; rfl
  have e2 : run s ((downA f G 0 p.val (by omega) ++ [gAd (ifst hn) (G (ifst hn))]) ++
      downA f G (p.val + 1) (n - 2 - p.val) (by omega)) = s3 := by
    rw [run_append, run_append]; rfl
  rw [e1, e2]
  exact ⟨⟨⟨hdv1, hdv2⟩, hdv3⟩, cmpA_mem hn T hk G p, hcpre3, trivial⟩

/-! ### §13  The trapped state -/

/-- The value that must sit at position `q` so that a push from `q` lands `false` at `n-1`. -/
def rho (f : Fin (n - 1) → Bool) (q : ℕ) : Bool := tr f q (tr f (n - 1) false)

/-- The state in which every edge is dead for the purpose of reaching `false` at the top. -/
def trappedState (f : Fin (n - 1) → Bool) : Fin n → Bool := fun q => !(rho f q.val)

theorem rho_succ (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (q : ℕ) (hq : q < n - 1) :
    rho f (q + 1) = ev f ⟨q, hq⟩ (rho f q) := by
  unfold rho
  rw [tr_succ f q hq]
  unfold ev
  rfl

theorem rho_top (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) : rho f (n - 1) = false := by
  unfold rho
  exact tr_invol f (n - 1) false

theorem ev_not (f : Fin (n - 1) → Bool) (p : Fin (n - 1)) (b : Bool) :
    ev f p (!b) = !(ev f p b) := by
  unfold ev; cases f p <;> simp

theorem trapped_top (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    trappedState f (jtop hn) = true := by
  unfold trappedState
  rw [jtop_val hn, rho_top hn, Bool.not_false]

theorem trapped_state_set (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (u : Fin (n - 1)) (b : Bool)
    (hb : trappedState f ⟨u.val, by omega⟩ = b) :
    trappedState f ⟨u.val + 1, by omega⟩ = ev f u b := by
  have hlt : u.val < n - 1 := by have := u.isLt; omega
  unfold trappedState at *
  rw [rho_succ hn f u.val hlt, ← ev_not, hb]

theorem trapped_edges_step (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) (u : Fin (n - 1)) (b : Bool)
    (hpre : trappedState f ⟨u.val, by omega⟩ = b) :
    step (trappedState f) ((if f u then flA u b else cpA u b)) = trappedState f := by
  by_cases h : f u = true
  · rw [if_pos h]
    apply State.set_eq_self
    show trappedState f ⟨u.val + 1, by omega⟩ = (flA u b).eff.val
    rw [trapped_state_set hn f u b hpre]
    unfold ev
    rw [if_pos h]
    rfl
  · rw [if_neg h]
    apply State.set_eq_self
    show trappedState f ⟨u.val + 1, by omega⟩ = (cpA u b).eff.val
    rw [trapped_state_set hn f u b hpre]
    unfold ev
    rw [if_neg h]
    rfl

theorem trapped_gBd_step (hn : 2 ≤ n) (f : Fin (n - 1) → Bool)
    (hc0 : tr f (n - 1) false = false) :
    step (trappedState f) (gBd (ifst hn)) = trappedState f := by
  apply State.set_eq_self
  show trappedState f (ifst hn) = true
  unfold trappedState rho
  rw [ifst_val hn, tr_zero, hc0, Bool.not_false]

theorem trapped_step (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (hc0 : tr f (n - 1) false = false) {a : Action (Fin n)} (ha : a ∈ T.acts)
    (hpre : State.Sat (trappedState f) a.pre) : step (trappedState f) a = trappedState f := by
  rcases hk.all_acts a ha with ⟨u, b, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨hpv, hpvl⟩ := edge_pre f u b
    have h' : trappedState f ⟨u.val, by omega⟩ = b := by
      have h : trappedState f (if f u then flA u b else cpA u b).pre.var
          = (if f u then flA u b else cpA u b).pre.val := hpre
      rw [hpv, hpvl] at h
      exact h
    exact trapped_edges_step hn f u b h'
  · exfalso
    have h1 : trappedState f (jtop hn) = false := gAd_pre_sat hn false hpre
    rw [trapped_top hn] at h1
    exact Bool.noConfusion h1
  · exfalso
    have h1 : trappedState f (jtop hn) = false := gAd_pre_sat hn true hpre
    rw [trapped_top hn] at h1
    exact Bool.noConfusion h1
  · have h1 : trappedState f (jtop hn) = true := gBd_pre_sat hn hpre
    exact trapped_gBd_step hn f hc0

theorem trapped_run (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (hc0 : tr f (n - 1) false = false) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), s = trappedState f → T.Valid s π →
      run s π = s := by
  intro π
  induction π with
  | nil => intro s hs hv; rfl
  | cons a t ih =>
      intro s hs hv
      obtain ⟨ha, hpre, ht⟩ := hv
      subst hs
      have hstep := trapped_step hn T f hk hc0 ha hpre
      show run (step (trappedState f) a) t = trappedState f
      rw [hstep] at ht ⊢
      exact ih (trappedState f) rfl ht

/-! ### §14  No compatible edge: the task is trivial -/

/-- **Last-write-order, one-step form.**  If no edge is goal-compatible, then a valid plan can
end at `G` only if it starts at `G`. -/
theorem all_bad_trivial (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) (hbadE : ∀ p : Fin (n - 1), ¬ okEdge f G p) (hbadG : ¬ okGate hn G) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), T.Valid s π → run s π = G → s = G := by
  intro π
  induction π with
  | nil => intro s hv hrun; exact hrun.symm ▸ rfl
  | cons a t ih =>
      intro s hv hrun
      obtain ⟨ha, hpre, ht⟩ := hv
      have hrun' : run (step s a) t = G := hrun
      have hstep : step s a = G := ih (step s a) ht hrun'
      rcases hk.all_acts a ha with ⟨u, b, rfl⟩ | rfl | rfl | rfl
      · -- a copy or flip at edge u
        exfalso
        clear ih
        have hu : u.val < n - 1 := by have := u.isLt; omega
        have hpre' : s ⟨u.val, by omega⟩ = b := by
          obtain ⟨hpv, hpvl⟩ := edge_pre f u b
          have h : s (if f u then flA u b else cpA u b).pre.var
              = (if f u then flA u b else cpA u b).pre.val := hpre
          rw [hpv, hpvl] at h
          exact h
        have heffv : (if f u then flA u b else cpA u b).eff.var = (⟨u.val + 1, by omega⟩ : Fin n) := by
          by_cases h : f u = true
          · rw [if_pos h]; exact flA_eff_var _ _
          · rw [if_neg h]; exact cpA_eff_var _ _
        have heffval : (if f u then flA u b else cpA u b).eff.val = ev f u b := by
          by_cases h : f u = true
          · rw [if_pos h]; rw [flA_eff_val]; simp [ev, h]
          · rw [if_neg h]; rw [cpA_eff_val]; simp [ev, h]
        have hGu : G ⟨u.val, by omega⟩ = s ⟨u.val, by omega⟩ := by
          have hne : (⟨u.val, by omega⟩ : Fin n) ≠ (⟨u.val + 1, by omega⟩ : Fin n) := by
            intro hh
            have hc := congrArg Fin.val hh
            simp at hc
          rw [← hstep, step_ne s _ (by rw [heffv]; exact hne)]
        have hGu1 : G ⟨u.val + 1, by omega⟩ = ev f u b := by
          rw [← hstep, heffv.symm, step_eff_val, heffval]
        exact hbadE u (by rw [okEdge, hGu, hpre', hGu1])
      · exfalso
        have h1 : s (jtop hn) = false := gAd_pre_sat hn false hpre
        have h2 : G (jtop hn) = s (jtop hn) := by
          have hne : jtop hn ≠ (gAd (ifst hn) false).eff.var := by
            rw [gAd_eff_var]
            exact fun hh => ifst_ne_jtop hn hh.symm
          rw [← hstep, step_ne s _ hne]
        exact hbadG (Or.inr (by rw [h2, h1]))
      · exfalso
        have h1 : s (jtop hn) = false := gAd_pre_sat hn true hpre
        have h2 : G (jtop hn) = s (jtop hn) := by
          have hne : jtop hn ≠ (gAd (ifst hn) true).eff.var := by
            rw [gAd_eff_var]
            exact fun hh => ifst_ne_jtop hn hh.symm
          rw [← hstep, step_ne s _ hne]
        exact hbadG (Or.inr (by rw [h2, h1]))
      · exfalso
        have h1 : G (ifst hn) = true := by
          rw [← hstep]
          have h := step_eff_val s (gBd (ifst hn))
          rw [gBd_eff_var] at h
          exact h.trans (gBd_eff_val _)
        exact hbadG (Or.inl h1)

/-! ### §15  Getting `x (n-1) = false` -/

/-- **Case analysis on the initial state.**  Either the top is already `false`, or a valid plan of
length at most `n` makes it `false`, or the initial state is trapped and every plan leaves it
fixed. -/
theorem boot_cases (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f) :
    (T.init (jtop hn) = false) ∨
      (∃ σ : List (Action (Fin n)), T.Valid T.init σ ∧ (run T.init σ) (jtop hn) = false ∧
        σ.length ≤ n) ∨
      ((tr f (n - 1) false = false) ∧ (T.init = trappedState f)) := by
  by_cases h1 : T.init (jtop hn) = false
  · exact Or.inl h1
  have hinit : T.init (jtop hn) = true := by
    cases h : T.init (jtop hn) <;> simp_all
  by_cases h2 : ∃ q : Fin n, q.val ≤ n - 2 ∧ T.init q = rho f q.val
  · obtain ⟨q, hqle, hqval⟩ := h2
    refine Or.inr (Or.inl ⟨upA f q.val (tr f (n - 1) false) (n - 1 - q.val) (by omega),
      ?_, ?_, ?_⟩)
    · refine valid_upA hn T f hk (tr f (n - 1) false) (n - 1 - q.val) q.val (by omega) T.init ?_
      exact hqval
    · have hcl := (run_upA hn f (tr f (n - 1) false) (n - 1 - q.val) q.val (by omega) T.init
        hqval).1
      have htop : (jtop hn).val ≤ q.val + (n - 1 - q.val) := by
        rw [jtop_val hn]; omega
      rw [hcl (jtop hn) (by rw [jtop_val hn]; omega) htop]
      exact tr_invol f (n - 1) false
    · rw [length_upA]
      omega
  · right
    have hne : ∀ q : Fin n, q.val ≤ n - 2 → T.init q = !(rho f q.val) := by
      intro q hq
      have hq' : T.init q ≠ rho f q.val := fun hh => h2 ⟨q, hq, hh⟩
      cases hA : T.init q <;> cases hB : rho f q.val <;> simp_all
    by_cases hc0 : tr f (n - 1) false = false
    · refine Or.inr ⟨hc0, ?_⟩
      funext q
      by_cases hq : q.val ≤ n - 2
      · exact hne q hq
      · have hqt : q = jtop hn := pos_ext (by rw [jtop_val hn]; omega)
        rw [hqt, trapped_top hn, hinit]
    · have hc0' : tr f (n - 1) false = true := by
        cases h : tr f (n - 1) false <;> simp_all
      refine Or.inl ⟨gBd (ifst hn) :: upA f 0 (tr f (n - 1) false) (n - 1) (by omega),
        ?_, ?_, ?_⟩
      · refine ⟨KFlip.gback_mem hk, ?_, ?_⟩
        · show T.init (jtop hn) = true
          exact hinit
        · refine valid_upA hn T f hk (tr f (n - 1) false) (n - 1) 0 (by omega) _ ?_
          show (step T.init (gBd (ifst hn))) ⟨0, by omega⟩ = tr f 0 (tr f (n - 1) false)
          have hstep : (gBd (ifst hn)).eff.var = (⟨0, by omega⟩ : Fin n) :=
            pos_ext (by rw [gBd_eff_var, ifst_val hn])
          have h := step_eff_val T.init (gBd (ifst hn))
          rw [hstep] at h
          rw [h, gBd_eff_val, hc0', tr_zero]
      · have hcl := (run_upA hn f (tr f (n - 1) false) (n - 1) 0 (by omega)
          (step T.init (gBd (ifst hn))) ?_).1
        · have htop : (jtop hn).val ≤ 0 + (n - 1) := by rw [jtop_val hn]; omega
          rw [show run T.init (gBd (ifst hn) :: upA f 0 (tr f (n - 1) false) (n - 1) (by omega))
            = run (step T.init (gBd (ifst hn))) (upA f 0 (tr f (n - 1) false) (n - 1) (by omega))
            from rfl]
          rw [hcl (jtop hn) (by rw [jtop_val hn]; omega) htop]
          exact tr_invol f (n - 1) false
        · show (step T.init (gBd (ifst hn))) ⟨0, by omega⟩ = tr f 0 (tr f (n - 1) false)
          have hstep : (gBd (ifst hn)).eff.var = (⟨0, by omega⟩ : Fin n) :=
            pos_ext (by rw [gBd_eff_var, ifst_val hn])
          have h := step_eff_val T.init (gBd (ifst hn))
          rw [hstep] at h
          rw [h, gBd_eff_val, hc0', tr_zero]
      · rw [List.length_cons, length_upA]
        omega

/-! ### §16  The plan once the top is `false` -/

theorem plan_of_false (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (G : Fin n → Bool) (hGsat : ∀ l ∈ T.goal, G l.var = l.val)
    (hcomp : (∃ p : Fin (n - 1), okEdge f G p) ∨ okGate hn G)
    (σ : List (Action (Fin n))) (hvσ : T.Valid T.init σ)
    (hfalse : (run T.init σ) (jtop hn) = false) (hlenσ : σ.length ≤ n) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧
      π.length ≤ (fillA hn f G (n - 2) (by omega)).length + 2 * n := by
  set s1 : State (Fin n) := run T.init σ with hs1
  have hvfill : T.Valid s1 (fillA hn f G (n - 2) (by omega)) :=
    valid_fillA hn T f hk G (n - 2) (by omega) s1 hfalse
  obtain ⟨hf1, hf2⟩ := run_fillA hn f G (n - 2) (by omega) s1 hfalse
  set sf : State (Fin n) := run s1 (fillA hn f G (n - 2) (by omega)) with hsf
  have haim : ∀ q : Fin n, sf q = aim f G q := by
    intro q
    by_cases hq : q.val ≤ n - 2
    · exact hf1 q hq
    · have hqt : q = jtop hn := pos_ext (by rw [jtop_val hn]; omega)
      rw [hqt]
      rw [hf2 (jtop hn) (by rw [jtop_val hn]; omega), hfalse, aim_top hn]
  rcases hcomp with ⟨p, hp⟩ | hg
  · refine ⟨σ ++ fillA hn f G (n - 2) (by omega) ++ sweepEdge hn f G p, ⟨?_, ?_⟩, ?_⟩
    · rw [valid_append, valid_append]
      have e : run T.init (σ ++ fillA hn f G (n - 2) (by omega)) = sf := by
        rw [run_append, ← hs1]
      rw [e]
      exact ⟨⟨hvσ, hvfill⟩, valid_sweepEdge hn T f hk G p sf haim⟩
    · intro l hl
      have hrun : run T.init (σ ++ fillA hn f G (n - 2) (by omega) ++ sweepEdge hn f G p) = G := by
        funext m
        rw [run_append, run_append, ← hs1, ← hsf]
        exact run_sweepEdge hn f G p hp sf haim m
      rw [hrun]
      exact hGsat l hl
    · rw [List.length_append, List.length_append, length_sweepEdge]
      omega
  · refine ⟨σ ++ fillA hn f G (n - 2) (by omega) ++ sweepTop hn f G, ⟨?_, ?_⟩, ?_⟩
    · rw [valid_append, valid_append]
      have e : run T.init (σ ++ fillA hn f G (n - 2) (by omega)) = sf := by
        rw [run_append, ← hs1]
      rw [e]
      exact ⟨⟨hvσ, hvfill⟩, valid_sweepTop hn T f hk G hg sf haim⟩
    · intro l hl
      have hrun : run T.init (σ ++ fillA hn f G (n - 2) (by omega) ++ sweepTop hn f G) = G := by
        funext m
        rw [run_append, run_append, ← hs1, ← hsf]
        exact run_sweepTop hn f G hg sf haim m
      rw [hrun]
      exact hGsat l hl
    · rw [List.length_append, List.length_append, length_sweepTop]
      omega

/-! ### §17  The bound -/

theorem arith_two (n L P : ℕ) (h1 : L * 2 = (n - 1) * n) (h2 : P ≤ L + 2 * n) :
    2 * P ≤ (n - 1) * n + 2 * n + 2 * n := by
  have e : 2 * L = (n - 1) * n := by rw [Nat.mul_comm]; exact h1
  have h3 : 2 * P ≤ 2 * (L + 2 * n) := Nat.mul_le_mul_left 2 h2
  have h4 : 2 * (L + 2 * n) = (n - 1) * n + 2 * n + 2 * n := by
    rw [Nat.mul_add, e]; ring
  calc 2 * P ≤ 2 * (L + 2 * n) := h3
    _ = (n - 1) * n + 2 * n + 2 * n := h4

theorem arith_main (n : ℕ) : (n - 1) * n + 2 * n + 2 * n = n * (n + 3) := by
  rcases n with _ | m
  · rfl
  · have h1 : (m + 1 - 1) * (m + 1) = m * (m + 1) := by rw [Nat.add_sub_cancel]
    rw [h1]; ring

/-- **The main theorem.**  A closed track whose `n-1` copy edges are copies or flips, with the
monotone gate on the closing edge, has `minLen <= n(n+3)/2` on every solvable goal. -/
theorem two_mul_minLen_le (hn : 2 ≤ n) (T : Task (Fin n)) (f : Fin (n - 1) → Bool) (hk : KFlip hn T f)
    (hsol : T.Solvable) : 2 * minLen T ≤ n * (n + 3) := by
  classical
  obtain ⟨π₀, hπ₀v, hπ₀g⟩ := hsol
  set G : Fin n → Bool := run T.init π₀ with hGdef
  have hGsat : ∀ l ∈ T.goal, G l.var = l.val := hπ₀g
  by_cases hcomp : (∃ p : Fin (n - 1), okEdge f G p) ∨ okGate hn G
  · rcases boot_cases hn T f hk with h1 | ⟨σ, hvσ, hfr, hlen⟩ | ⟨hc0, htr⟩
    · obtain ⟨π, hsolves, hlenπ⟩ :=
        plan_of_false hn T f hk G hGsat hcomp [] trivial h1 (by simp)
      have h1' : minLen T ≤ π.length := minLen_le hsolves
      have hfill : (fillA hn f G (n - 2) (by omega)).length * 2 = (n - 1) * n := by
        rw [Nat.mul_comm]
        have h := length_fillA hn f G (n - 2) (by omega)
        have e1 : n - 2 + 1 = n - 1 := by omega
        have e2 : n - 2 + 2 = n := by omega
        rw [h, e1, e2]
      have h2 : 2 * π.length ≤ (n - 1) * n + 2 * n + 2 * n :=
        arith_two n _ _ hfill hlenπ
      calc 2 * minLen T ≤ 2 * π.length := by omega
        _ ≤ (n - 1) * n + 2 * n + 2 * n := h2
        _ = n * (n + 3) := arith_main n
    · obtain ⟨π, hsolves, hlenπ⟩ :=
        plan_of_false hn T f hk G hGsat hcomp σ hvσ hfr hlen
      have h1' : minLen T ≤ π.length := minLen_le hsolves
      have hfill : (fillA hn f G (n - 2) (by omega)).length * 2 = (n - 1) * n := by
        rw [Nat.mul_comm]
        have h := length_fillA hn f G (n - 2) (by omega)
        have e1 : n - 2 + 1 = n - 1 := by omega
        have e2 : n - 2 + 2 = n := by omega
        rw [h, e1, e2]
      have h2 : 2 * π.length ≤ (n - 1) * n + 2 * n + 2 * n :=
        arith_two n _ _ hfill hlenπ
      calc 2 * minLen T ≤ 2 * π.length := by omega
        _ ≤ (n - 1) * n + 2 * n + 2 * n := h2
        _ = n * (n + 3) := arith_main n
    · have hun : run T.init π₀ = T.init := trapped_run hn T f hk hc0 π₀ T.init htr hπ₀v
      have hG : G = T.init := by rw [hGdef, hun]
      have hsolves0 : T.Solves [] := ⟨trivial, fun l hl => by
        have h : State.Sat G l := hπ₀g l hl
        show State.Sat T.init l
        rw [← hG]
        exact h⟩
      have h0 : minLen T = 0 := by
        have h := minLen_le hsolves0
        simpa using h
      rw [h0]
      omega
  · have hbadE : ∀ p : Fin (n - 1), ¬ okEdge f G p := by
      intro p hp
      exact hcomp (Or.inl ⟨p, hp⟩)
    have hbadG : ¬ okGate hn G := by
      intro hg
      exact hcomp (Or.inr hg)
    have hun : run T.init π₀ = G := rfl
    have hinit : T.init = G := all_bad_trivial hn T f hk G hbadE hbadG π₀ T.init hπ₀v hun
    have hsolves0 : T.Solves [] := ⟨trivial, fun l hl => by
      have h := hGsat l hl
      rw [hinit]
      exact h⟩
    have h0 : minLen T = 0 := by
      have h := minLen_le hsolves0
      simpa using h
    rw [h0]
    omega

/-! ### §18  The certified extremal families -/

/-- The sign function of the copy-only ring: no flips. -/
def noFlip (L : ℕ) : Fin (L + 1 - 1) → Bool := fun _ => false

/-- The sign function of `flipT`: the flip sits on the edge `0 -> 1`. -/
def flipAt0 (L : ℕ) : Fin (L + 1 - 1) → Bool := fun u => if u.val = 0 then true else false

theorem gateT_mem_KFlip (L : ℕ) (hL : 1 ≤ L) :
    KFlip (n := L + 1) (by omega) (M4Gate.gateT L) (noFlip L) := by
  have hn : 2 ≤ L + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b
    exact M4Gate.cp_mem L u b
  · intro c
    exact M4Gate.gw_mem L c
  · exact M4Gate.gcopy_mem L
  · intro a ha
    have ha' : a ∈ M4Gate.acts L := ha
    rw [M4Gate.acts] at ha'
    rcases Finset.mem_union.mp ha' with h | h
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h
      obtain ⟨u, b⟩ := p
      exact Or.inl ⟨u, b, hp.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

/-- **`gateT` obeys the bound for every `L >= 1`** — `k = 0` non-copy edges. -/
theorem gateT_bound' (L : ℕ) (hL : 1 ≤ L) :
    2 * minLen (M4Gate.gateT L) ≤ (L + 1) * (L + 1 + 3) :=
  two_mul_minLen_le (by omega) _ (noFlip L) (gateT_mem_KFlip L hL) (M4Gate.gateT_solvable L hL)

theorem flipT_mem_KFlip (L : ℕ) (h : 0 < L) :
    KFlip (n := L + 1) (by omega) (M12Flip.flipT L h) (flipAt0 L) := by
  have hn : 2 ≤ L + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b
    by_cases h0 : u.val = 0
    · have hu : u = (⟨0, by omega⟩ : Fin (L + 1 - 1)) := Fin.ext (by rw [h0])
      have hf : flipAt0 L u = true := by
        rw [hu]; simp [flipAt0]
      rw [if_pos hf]
      rw [hu]
      exact M12Flip.fl_mem L h b
    · have hf : flipAt0 L u = false := by
        simp only [flipAt0, if_neg h0]
      rw [if_neg (by rw [hf]; exact Bool.false_ne_true)]
      have hu : 1 ≤ u.val := by have := u.isLt; omega
      exact M12Flip.cp_mem_f L h hu b
  · intro c
    exact M12Flip.gw_mem_f L h c
  · exact M12Flip.gcopy_mem_f L h
  · intro a ha
    rcases M12Flip.mem_facts_cases L h ha with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, v, rfl⟩
    · refine Or.inl ⟨⟨0, by omega⟩, false, ?_⟩
      have hf : flipAt0 L (⟨0, by omega⟩ : Fin (L + 1 - 1)) = true := by simp [flipAt0]
      rw [if_pos hf]
      rfl
    · refine Or.inl ⟨⟨0, by omega⟩, true, ?_⟩
      have hf : flipAt0 L (⟨0, by omega⟩ : Fin (L + 1 - 1)) = true := by simp [flipAt0]
      rw [if_pos hf]
      rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · refine Or.inl ⟨u, v, ?_⟩
      have h0 : u.val ≠ 0 := by omega
      have hf : flipAt0 L u = false := by simp only [flipAt0, if_neg h0]
      rw [if_neg (by rw [hf]; exact Bool.false_ne_true)]
      rfl



end M2K
end Strips11

#print axioms Strips11.M2K.two_mul_minLen_le
#print axioms Strips11.M2K.all_bad_trivial
#print axioms Strips11.M2K.trapped_run

#check @Strips11.M2K.two_mul_minLen_le
#check @Strips11.M2K.gateT_bound'
#check @Strips11.M2K.gateT_mem_KFlip
#check @Strips11.M2K.flipT_mem_KFlip
#check @Strips11.M2K.all_bad_trivial
#check @Strips11.M2K.boot_cases
#check @Strips11.M2K.KFlip
#print axioms Strips11.M2K.two_mul_minLen_le
#print axioms Strips11.M2K.gateT_bound'
#print axioms Strips11.M2K.flipT_mem_KFlip
