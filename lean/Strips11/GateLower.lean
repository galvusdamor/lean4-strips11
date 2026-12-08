/-
  **THE CLOSED TRACK IS `Theta(n^2)` WITH LEADING CONSTANT EXACTLY 1/2** — first two-sided bound on a
  single-class, rankless family (swarm smw7tde3s, member m7; addendum 184).

      gateT_minLen_ge      :  4 <= L  ->  (L+1)(L+2) <= 2 * minLen (gateT L)     i.e. minLen >= n(n+1)/2
      gateT_minLen_bracket :  4 <= L  ->  (L+1)(L+2) <= 2*minLen <= (L+1)(L+4)    i.e.
                                          n(n+1)/2  <=  minLen (gateT L)  <=  n(n+3)/2

  THE POINT: `gateT` is a closed track -- one `D`-class on all `n = L+1` variables, **no rank certificate**,
  `{id,neg}`-alignment inapplicable (`TransportChain.N4_no_guard`), chain/cascade bounds capped at
  `tri(n-1)` (`ChainCount.chain_bound_cap`).  Every earlier result on this side was a lower bound without a
  matching upper (`M11Ring`) or an upper without a lower (`GateTrack`); this brackets it at `1/2`, inside
  the open case rather than beside it.

  PROOF, and the parts worth reusing: cascade on the copy segment (only the copies `(k-1,v) -> (k,v)` write
  `x_k`, both inits true, goals differ) gives `wc k + 1 <= wc (k-1)`, hence `wc j >= wc L + (L-j)`; the
  sharp step is `wc L >= 2`, because `wc L <= 1` forces `x_L` constantly true, disabling `gw`, after which
  every action preserves "the zeros of `x_1..x_L` form an interval `(j,k]` anchored at 1 whenever
  `x_0 = false`" -- while the alternating goal violates that for `L >= 4`; and `wc 0 >= 1` from
  `goal_0 != init_0`.  Summing gives `|pi| >= 1 + L(L+3)/2`, doubling gives `(L+1)(L+2)`.

  CAVEATS, all essential.  The hypothesis `4 <= L` cannot be dropped (minLen is 1, 2, 4 at `L <= 3`).
  The certified `14, 19, 27, 34, 44` belong to `M8Ring.ClosedTrack`, NOT to `gateT` -- an earlier brief
  conflated them.  Upper bound not improved, exact value NOT proved; the gap between the bracket and the
  computed `minLen = L(L+3)/2 + L + [L even]` (L = 4..12, COMPUTATION from an independent BFS) is about
  `n/2`, and that slack is the precise gap on this family.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **AN ALL-`n` LOWER BOUND FOR THE CLOSED TRACK**: `2 * minLen (gateT L) >= (L+1)(L+2)`, i.e.
  `minLen >= n(n-1)/2 + n` with `n = L+1`, for every `L >= 4`.

  (swarm smw7tde3s, member m7, direction d7.)

  The upper bound `2 * minLen (gateT L) <= (L+1)(L+4)` is `M4Gate.gateT_minLen_le` (GateTrack.lean).
  This file supplies the lower bound.

  THE ARGUMENT, in three pieces.

  * The chain.  For `k = 2..L` the only actions writing `x_k` are the two copies `(k-1,v) -> (k,v)`;
    the initial values at `k-1` and `k` are both `true` and the goal fixes them to different values.
    So the copy-pair cascade `M7.cascade` applies to every pair `(k-1,k)` inside a shortest plan:
    `wc k + 1 <= wc (k-1)`.

  * The bottom of the chain.  `goal_L = init_L = true`, so `wc L` is `0` or at least `2`.  It cannot
    be `0`: if `x_L` is never written then `x_L = true` throughout, so the gate action `gw` (which
    needs `x_L = false`) is never enabled, and every action preserves the shape "the set of zeros
    among `x_1..x_L` is an interval `(j,k]`, starting at `1` whenever `x_0 = false`".  The initial
    state has that shape (`j = k = 0`) and the alternating goal does not (its zeros are `p` and
    `p+2` with a one in between), so no such plan solves the task.

  * The gate count.  `goal_0 = true != false = init_0`, so `1 <= wc 0`.

  Summing: `|pi| = sum_v wc v >= 1 + sum_{j=1..L} (2 + L - j) = 1 + L(L+3)/2`, and doubling gives
  `(L+1)(L+2)`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.GateTrack
import Strips11.RingT

set_option maxHeartbeats 2000000

namespace Strips11
namespace M4GateLow

open Strips11.Witness
open Strips11.M7
open Strips11.M4Gate

/-! ### Variables and one-step lemmas -/

/-- The variable `0`. -/
def f0 (L : Nat) : Fin (L + 1) := ⟨0, Nat.succ_pos L⟩

/-- The last variable `L`. -/
def fL (L : Nat) : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩

/-- The variable `k` for `k <= L`. -/
def fk (L : Nat) (k : Nat) (h : k ≤ L) : Fin (L + 1) := ⟨k, Nat.lt_succ_of_le h⟩

@[simp] theorem f0_val (L : Nat) : (f0 L).val = 0 := rfl

@[simp] theorem fL_val (L : Nat) : (fL L).val = L := rfl

@[simp] theorem fk_val (L : Nat) (k : Nat) (h : k ≤ L) : (fk L k h).val = k := rfl

theorem fk_fL (L : Nat) : fk L L (le_refl L) = fL L := rfl

theorem fk_f0 (L : Nat) (h : 0 ≤ L) : fk L 0 h = f0 L := rfl

/-- A step writes its effect variable to its effect value. -/
theorem step_eff_apply (L : Nat) (s : State (Fin (L + 1))) (a : Action (Fin (L + 1))) :
    step s a a.eff.var = a.eff.val := by
  simp [step, State.set]

/-- A step leaves every other variable alone. -/
theorem step_apply_ne (L : Nat) (s : State (Fin (L + 1))) (a : Action (Fin (L + 1)))
    {i : Fin (L + 1)} (h : i ≠ a.eff.var) : step s a i = s i := by
  simp [step, State.set, h]

/-- A copy step never touches `x_0`. -/
theorem step_cp_f0 (L : Nat) (s : State (Fin (L + 1))) (u : Nat) (hu : u < L) (b : Bool) :
    step s (cp L u hu b) (f0 L) = s (f0 L) := by
  refine step_apply_ne L s _ ?_
  rw [show (cp L u hu b).eff.var = fk L (u + 1) (by omega) from Fin.ext rfl]
  intro hh
  have hv := congrArg Fin.val hh
  simp only [f0_val, fk_val] at hv
  omega

/-- A run whose actions never write `v` leaves `v` alone. -/
theorem run_const (L : Nat) :
    ∀ (pi : List (Action (Fin (L + 1)))) (s : State (Fin (L + 1))) (v : Fin (L + 1)),
      (∀ a ∈ pi, a.eff.var ≠ v) → run s pi v = s v
  | [], _, _, _ => rfl
  | a :: t, s, v, h => by
      have ha : a.eff.var ≠ v := h a (by simp)
      have ht : ∀ b ∈ t, b.eff.var ≠ v := fun b hb => h b (by simp [hb])
      have hstep : step s a v = s v := by
        by_cases hc : v = a.eff.var
        · exact absurd hc.symm ha
        · exact step_apply_ne L s a hc
      show run (step s a) t v = s v
      rw [run_const L t (step s a) v ht, hstep]

/-! ### The shape of a state -/

/-- The zeros of `s` on `1..L` form the interval `(j, k]`. -/
def ZSh (L : Nat) (j k : Nat) (s : State (Fin (L + 1))) : Prop :=
  ∀ i : Fin (L + 1), 1 ≤ i.val → (s i = false ↔ j < i.val ∧ i.val ≤ k)

/-- `Shape` is the interval condition plus the anchoring of the interval at `1` in the phase where
`x_0` is `false`. -/
def Shape (L : Nat) (s : State (Fin (L + 1))) : Prop :=
  ∃ j k : Nat, (s (f0 L) = false → j = 0) ∧ ZSh L j k s

theorem shape_init (L : Nat) : Shape L (ginit L) := by
  refine ⟨0, 0, fun _ => rfl, ?_⟩
  intro i hi
  have hne : i.val ≠ 0 := by omega
  have hpos : ginit L i = true := ginit_pos L hne
  rw [hpos]
  exact ⟨fun h => absurd h (by simp), fun h => by omega⟩

/-! ### Copy steps preserve the shape -/

/-- A copy `x_u -> x_{u+1}` with `u >= 1` and `x_u = true` shifts the left end of the interval. -/
theorem zsh_cp_true (L : Nat) (j k u : Nat) (hu : u < L) (hu1 : 1 ≤ u) (s : State (Fin (L + 1)))
    (hz : ZSh L j k s) (hsu : s (fk L u (by omega)) = true) :
    ZSh L (if j < u + 1 ∧ u + 1 ≤ k then j + 1 else j) k
      (step s (cp L u hu true)) := by
  have heff : (cp L u hu true).eff.var = fk L (u + 1) (by omega) := Fin.ext rfl
  have hval : (cp L u hu true).eff.val = true := rfl
  intro i hi
  have hnu : ¬ (j < u ∧ u ≤ k) := by
    intro hh
    have h1 := (hz (fk L u (by omega)) hu1).mpr hh
    rw [h1] at hsu
    exact absurd hsu (by simp)
  by_cases h : i.val = u + 1
  · have hstep : step s (cp L u hu true) i = true := by
      have h1 : i = (cp L u hu true).eff.var := by rw [heff]; exact Fin.ext h
      rw [h1, step_eff_apply, hval]
    rw [hstep, h]
    by_cases hj : j < u + 1 ∧ u + 1 ≤ k
    · rw [if_pos hj]
      exact ⟨fun hh => absurd hh (by simp), fun hh => absurd hh.1 (by omega)⟩
    · rw [if_neg hj]
      exact ⟨fun hh => absurd hh (by simp), fun hh => absurd hh hj⟩
  · have hstep : step s (cp L u hu true) i = s i := by
      refine step_apply_ne L s _ ?_
      rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
    rw [hstep, hz i hi]
    by_cases hj : j < u + 1 ∧ u + 1 ≤ k
    · rw [if_pos hj]
      have huj : u = j := by omega
      subst huj
      constructor <;> intro hh <;> omega
    · rw [if_neg hj]

/-- A copy `x_u -> x_{u+1}` with `u >= 1` and `x_u = false` extends the right end. -/
theorem zsh_cp_false (L : Nat) (j k u : Nat) (hu : u < L) (hu1 : 1 ≤ u) (s : State (Fin (L + 1)))
    (hz : ZSh L j k s) (hsu : s (fk L u (by omega)) = false) :
    ZSh L j (if k < u + 1 then u + 1 else k) (step s (cp L u hu false)) := by
  have heff : (cp L u hu false).eff.var = fk L (u + 1) (by omega) := Fin.ext rfl
  have hval : (cp L u hu false).eff.val = false := rfl
  have hzu : j < u ∧ u ≤ k := (hz (fk L u (by omega)) hu1).mp hsu
  intro i hi
  by_cases hk : k < u + 1
  · rw [if_pos hk]
    by_cases h : i.val = u + 1
    · have hstep : step s (cp L u hu false) i = false := by
        have h1 : i = (cp L u hu false).eff.var := by rw [heff]; exact Fin.ext h
        rw [h1, step_eff_apply, hval]
      rw [hstep, h]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
    · have hstep : step s (cp L u hu false) i = s i := by
        refine step_apply_ne L s _ ?_
        rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
      rw [hstep, hz i hi]
      constructor <;> intro hh <;> omega
  · rw [if_neg hk]
    by_cases h : i.val = u + 1
    · have hstep : step s (cp L u hu false) i = false := by
        have h1 : i = (cp L u hu false).eff.var := by rw [heff]; exact Fin.ext h
        rw [h1, step_eff_apply, hval]
      rw [hstep, h]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
    · have hstep : step s (cp L u hu false) i = s i := by
        refine step_apply_ne L s _ ?_
        rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
      rw [hstep]
      exact hz i hi

/-- A copy out of the gate variable with `x_0 = false` writes `x_1 := false`. -/
theorem zsh_cp_gate_false (L : Nat) (j k : Nat) (hu : 0 < L) (s : State (Fin (L + 1)))
    (hz : ZSh L j k s) (hj : s (f0 L) = false → j = 0) (hsu : s (f0 L) = false) :
    ZSh L j (if k < 1 then 1 else k) (step s (cp L 0 hu false)) := by
  have h0 : j = 0 := hj hsu
  have heff : (cp L 0 hu false).eff.var = fk L 1 (by omega) := Fin.ext rfl
  have hval : (cp L 0 hu false).eff.val = false := rfl
  intro i hi
  by_cases hk : k < 1
  · rw [if_pos hk]
    by_cases h : i.val = 1
    · have hstep : step s (cp L 0 hu false) i = false := by
        have h1 : i = (cp L 0 hu false).eff.var := by rw [heff]; exact Fin.ext h
        rw [h1, step_eff_apply, hval]
      rw [hstep, h, h0]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
    · have hstep : step s (cp L 0 hu false) i = s i := by
        refine step_apply_ne L s _ ?_
        rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
      rw [hstep, hz i hi, h0]
      constructor <;> intro hh <;> omega
  · rw [if_neg hk]
    by_cases h : i.val = 1
    · have hstep : step s (cp L 0 hu false) i = false := by
        have h1 : i = (cp L 0 hu false).eff.var := by rw [heff]; exact Fin.ext h
        rw [h1, step_eff_apply, hval]
      rw [hstep, h, h0]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
    · have hstep : step s (cp L 0 hu false) i = s i := by
        refine step_apply_ne L s _ ?_
        rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
      rw [hstep]
      exact hz i hi

/-- A copy out of the gate variable with `x_0 = true` writes `x_1 := true`. -/
theorem zsh_cp_gate_true (L : Nat) (j k : Nat) (hu : 0 < L) (s : State (Fin (L + 1)))
    (hz : ZSh L j k s) (_hsu : s (f0 L) = true) :
    ZSh L (if j < 1 then 1 else j) k (step s (cp L 0 hu true)) := by
  have heff : (cp L 0 hu true).eff.var = fk L 1 (by omega) := Fin.ext rfl
  have hval : (cp L 0 hu true).eff.val = true := rfl
  intro i hi
  by_cases hj : j < 1
  · rw [if_pos hj]
    have hj0 : j = 0 := by omega
    by_cases h : i.val = 1
    · have hstep : step s (cp L 0 hu true) i = true := by
        have h1 : i = (cp L 0 hu true).eff.var := by rw [heff]; exact Fin.ext h
        rw [h1, step_eff_apply, hval]
      rw [hstep, h]
      exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
    · have hstep : step s (cp L 0 hu true) i = s i := by
        refine step_apply_ne L s _ ?_
        rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
      rw [hstep, hz i hi, hj0]
      constructor <;> intro hh <;> omega
  · rw [if_neg hj]
    by_cases h : i.val = 1
    · have hstep : step s (cp L 0 hu true) i = true := by
        have h1 : i = (cp L 0 hu true).eff.var := by rw [heff]; exact Fin.ext h
        rw [h1, step_eff_apply, hval]
      rw [hstep, h]
      exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
    · have hstep : step s (cp L 0 hu true) i = s i := by
        refine step_apply_ne L s _ ?_
        rw [heff]; intro hh; exact h (by simpa using congrArg Fin.val hh)
      rw [hstep]
      exact hz i hi

/-! ### The gate actions preserve the shape -/

theorem zsh_gate (L : Nat) (s : State (Fin (L + 1))) {j k : Nat} (hz : ZSh L j k s) (c : Bool) :
    ZSh L j k (step s (gw L c)) := by
  have heff : (gw L c).eff.var = f0 L := Fin.ext rfl
  intro i hi
  have hne : i ≠ (gw L c).eff.var := by
    rw [heff]; intro hh
    have hv : i.val = 0 := by simpa using congrArg Fin.val hh
    omega
  rw [step_apply_ne L s _ hne, hz i hi]

theorem zsh_gcopy (L : Nat) (s : State (Fin (L + 1))) {j k : Nat} (hz : ZSh L j k s) :
    ZSh L j k (step s (gcopy L)) := by
  have heff : (gcopy L).eff.var = f0 L := Fin.ext rfl
  intro i hi
  have hne : i ≠ (gcopy L).eff.var := by
    rw [heff]; intro hh
    have hv : i.val = 0 := by simpa using congrArg Fin.val hh
    omega
  rw [step_apply_ne L s _ hne, hz i hi]

/-! ### One action preserves the shape -/

theorem shape_step (L : Nat) (hL : 1 ≤ L) {s : State (Fin (L + 1))} (hs : Shape L s)
    {a : Action (Fin (L + 1))} (ha : a ∈ acts L) (hpre : s.Sat a.pre)
    (hlast : s (fL L) = true) : Shape L (step s a) := by
  obtain ⟨j, k, hj0, hz⟩ := hs
  have ha' : a ∈ acts L := ha
  unfold acts at ha'
  rcases Finset.mem_union.mp ha' with h | h
  · obtain ⟨⟨u, b⟩, -, rfl⟩ := Finset.mem_image.mp h
    have hpre' : s (fk L u.val (by omega)) = b := hpre
    have hanch : ∀ hh : step s (cp L u.val u.isLt b) (f0 L) = false, j = 0 := by
      intro hh
      rw [step_cp_f0] at hh
      exact hj0 hh
    by_cases hu0 : u.val = 0
    · have huc : u = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩ := Fin.ext (by simpa using hu0)
      subst huc
      cases b with
      | false =>
          refine ⟨j, (if k < 1 then 1 else k), hanch,
            zsh_cp_gate_false L j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hL) s hz hj0 hpre'⟩
      | true =>
          refine ⟨(if j < 1 then 1 else j), k, ?_,
            zsh_cp_gate_true L j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hL) s hz hpre'⟩
          intro hh
          exfalso
          have h2 : s (f0 L) = true := hpre'
          have h3 : s (f0 L) = false := by
            rw [← step_cp_f0 L s 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hL) true]
            exact hh
          rw [h2] at h3
          exact absurd h3 (by simp)
    · have hu1 : 1 ≤ u.val := by omega
      cases b with
      | true =>
          refine ⟨(if j < u.val + 1 ∧ u.val + 1 ≤ k then j + 1 else j), k, ?_,
            zsh_cp_true L j k u.val u.isLt hu1 s hz hpre'⟩
          intro hh
          by_cases hc : j < u.val + 1 ∧ u.val + 1 ≤ k
          · rw [if_pos hc]
            exfalso
            have hj' : j = 0 := hanch hh
            have hsu : s (fk L u.val (by omega)) = true := hpre'
            have hcontra := (hz (fk L u.val (by omega)) hu1).mpr (by omega : j < u.val ∧ u.val ≤ k)
            rw [hcontra] at hsu
            exact absurd hsu (by simp)
          · rw [if_neg hc]
            exact hanch hh
      | false =>
          refine ⟨j, (if k < u.val + 1 then u.val + 1 else k), hanch,
            zsh_cp_false L j k u.val u.isLt hu1 s hz hpre'⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exfalso
      have hpre2 : s (fk L L (le_refl L)) = false := hpre
      rw [fk_fL] at hpre2
      rw [hpre2] at hlast
      exact absurd hlast (by simp)
    · exfalso
      have hpre2 : s (fk L L (le_refl L)) = false := hpre
      rw [fk_fL] at hpre2
      rw [hpre2] at hlast
      exact absurd hlast (by simp)
    · refine ⟨j, k, ?_, zsh_gcopy L s hz⟩
      intro hh
      exfalso
      have he : (gcopy L).eff.var = f0 L := Fin.ext rfl
      rw [← he, step_eff_apply] at hh
      have hv : (gcopy L).eff.val = true := rfl
      rw [hv] at hh
      exact absurd hh (by simp)

/-! ### The shape along a run -/

/-- If `x_L` stays `true`, every state of a valid run has the shape. -/
theorem shape_run (L : Nat) (hL : 1 ≤ L) :
    ∀ (pi : List (Action (Fin (L + 1)))) (s : State (Fin (L + 1))), (gateT L).Valid s pi →
      (∀ i : Nat, i ≤ pi.length → run s (pi.take i) (fL L) = true) → Shape L s → Shape L (run s pi)
  | [], _, _, _, hs => hs
  | a :: t, s, hv, hc, hs => by
      have hs0 : s (fL L) = true := hc 0 (by omega)
      have hs' : Shape L (step s a) := shape_step L hL hs hv.1 hv.2.1 hs0
      refine shape_run L hL t (step s a) hv.2.2 ?_ hs'
      intro i hi
      have h1 := hc (i + 1) (by simpa using hi)
      rw [List.take_succ_cons] at h1
      exact h1

/-! ### The goal is not of that shape -/

theorem alt_two (m : Nat) : alt (m + 2) = alt m := by
  rw [alt_succ, alt_succ]
  cases alt m <;> rfl

/-- The value of the goal at a nonzero position. -/
theorem gtgt_of_ne (L i : Nat) (h : i ≤ L) (hi : i ≠ 0) :
    gtgt L (fk L i h) = alt (L - i + 1) := by
  unfold gtgt
  rw [if_neg (by intro hh; exact hi (by simpa using hh)), fk_val]

/-- Positions two apart carry the same goal value. -/
theorem gtgt_two (L : Nat) {p : Nat} (h1 : 1 ≤ p) (h3 : p + 2 ≤ L) :
    gtgt L (fk L (p + 2) h3) = gtgt L (fk L p (by omega)) := by
  rw [gtgt_of_ne L (p + 2) h3 (by omega), gtgt_of_ne L p (by omega) (by omega)]
  have e : L - p + 1 = (L - (p + 2) + 1) + 2 := by omega
  rw [e, alt_two]

/-- Consecutive positions carry opposite goal values. -/
theorem gtgt_succ (L : Nat) {p : Nat} (h1 : 1 ≤ p) (h2 : p + 1 ≤ L) :
    gtgt L (fk L (p + 1) h2) = !(gtgt L (fk L p (by omega))) := by
  rw [gtgt_of_ne L (p + 1) h2 (by omega), gtgt_of_ne L p (by omega) (by omega)]
  have e : L - (p + 1) + 1 = L - p := by omega
  rw [e, show alt (L - p + 1) = !alt (L - p) from alt_succ (L - p)]
  simp

/-- `x_L` is `true` in the goal. -/
theorem gtgt_last (L : Nat) (hL : 1 ≤ L) : gtgt L (fL L) = true := by
  unfold gtgt
  rw [if_neg (by
    intro hh
    simp only [fL_val] at hh
    omega), fL_val]
  have e : L - L + 1 = 1 := by omega
  rw [e]
  rfl

/-- The goal of `gateT` is not of the shape, for `L >= 4`. -/
theorem goal_not_shape (L : Nat) (hL : 4 ≤ L) : ¬ Shape L (fun i => gtgt L i) := by
  rintro ⟨j, k, -, hz⟩
  have hz1 : ∀ (i : Fin (L + 1)), 1 ≤ i.val → ((gtgt L i = false) ↔ j < i.val ∧ i.val ≤ k) := hz
  have hzero : gtgt L (fk L 1 (by omega)) = false ∨ gtgt L (fk L 2 (by omega)) = false := by
    cases h : gtgt L (fk L 1 (by omega))
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hs := gtgt_succ L (p := 1) (by omega) (by omega)
      rw [h] at hs
      simpa using hs
  have key : ∀ (p : Nat) (hp1 : 1 ≤ p) (hpL : p ≤ L),
      gtgt L (fk L p hpL) = false → p + 2 ≤ L → False := by
    intro p hp1 hpL hpf hp2
    have h2 := hz1 (fk L p hpL) (by simp only [fk_val]; omega)
    rw [hpf] at h2
    have hp : j < p ∧ p ≤ k := by simpa only [fk_val] using h2.mp rfl
    have h4 := hz1 (fk L (p + 2) hp2) (by simp only [fk_val]; omega)
    have e4 : gtgt L (fk L (p + 2) hp2) = gtgt L (fk L p hpL) := gtgt_two L hp1 hp2
    rw [e4, hpf] at h4
    have hp2' : j < p + 2 ∧ p + 2 ≤ k := by simpa only [fk_val] using h4.mp rfl
    have hm := hz1 (fk L (p + 1) (by omega)) (by simp only [fk_val]; omega)
    have hval : gtgt L (fk L (p + 1) (by omega)) = true := by
      have hs := gtgt_succ L hp1 (by omega : p + 1 ≤ L)
      rw [hpf] at hs
      simpa using hs
    rw [hval] at hm
    have hmid : j < (fk L (p + 1) (by omega)).val ∧ (fk L (p + 1) (by omega)).val ≤ k := by
      simp only [fk_val]; omega
    exact absurd (hm.mpr hmid) (by simp)
  rcases hzero with h | h
  · exact key 1 (by omega) (by omega) h (by omega)
  · exact key 2 (by omega) (by omega) h (by omega)

/-- A variable written by a member of a list is written at least once. -/
theorem wc_pos_of_mem (L : Nat) :
    ∀ (t : List (Action (Fin (L + 1)))) (v : Fin (L + 1)) (b : Action (Fin (L + 1))),
      b ∈ t → b.eff.var = v → 1 ≤ wc v t
  | [], v, b, hb, _ => absurd hb (by simp)
  | a :: t, v, b, hb, hv => by
      rw [wc_cons]
      by_cases hab : a = b
      · subst hab; rw [if_pos hv]; omega
      · have hb' : b ∈ t := by
          rcases List.mem_cons.mp hb with h | h
          · exact absurd h.symm hab
          · exact h
        have := wc_pos_of_mem L t v b hb' hv
        omega

/-! ### A variable written at most once, ending where it started, never moves -/

theorem run_const_of_wc_le_one (L : Nat) :
    ∀ (pi : List (Action (Fin (L + 1)))) (s : State (Fin (L + 1))) (v : Fin (L + 1)),
      wc v pi ≤ 1 → run s pi v = s v →
      ∀ i : Nat, i ≤ pi.length → run s (pi.take i) v = s v
  | [], s, v, _, _, i, hi => by
      have h0 : i = 0 := by simpa using hi
      subst h0
      rfl
  | a :: t, s, v, h1, h2, i, hi => by
      by_cases hw : a.eff.var = v
      · have hle : wc v t = 0 := by
          rw [wc_cons] at h1
          have hh : (if a.eff.var = v then 1 else 0) = 1 := by rw [if_pos hw]
          omega
        have hnowrite : ∀ b ∈ t, b.eff.var ≠ v := by
          intro b hb hc
          have hpos := wc_pos_of_mem L t v b hb hc
          omega
        have ht : run (step s a) t v = step s a v := run_const L t (step s a) v hnowrite
        have hsa : step s a v = a.eff.val := by
          rw [← hw]; exact step_eff_apply L s a
        have hfin : a.eff.val = s v := by
          have h2' : run (step s a) t v = s v := h2
          rw [ht, hsa] at h2'
          exact h2'
        cases i with
        | zero => rfl
        | succ m =>
            show run (step s a) (t.take m) v = s v
            rw [run_const L (t.take m) (step s a) v (fun b hb => by
              have := List.mem_of_mem_take hb
              exact hnowrite b this), hsa, hfin]
      · have hsv : step s a v = s v := by
          by_cases hc : v = a.eff.var
          · exact absurd hc.symm hw
          · exact step_apply_ne L s a hc
        have h1' : wc v t ≤ 1 := by
          rw [wc_cons] at h1
          have hh : (if a.eff.var = v then 1 else 0) = 0 := by rw [if_neg hw]
          omega
        have h2' : run (step s a) t v = step s a v := by
          rw [show run (step s a) t v = s v from h2, hsv]
        have ih := run_const_of_wc_le_one L t (step s a) v h1' h2'
        cases i with
        | zero => rfl
        | succ m =>
            show run (step s a) (t.take m) v = s v
            rw [ih m (by simpa using (Nat.succ_le_succ_iff.mp hi)), hsv]

/-- **The last variable is written at least twice.** -/
theorem wc_last_ge_two (L : Nat) (hL : 4 ≤ L) {pi : List (Action (Fin (L + 1)))}
    (hpi : (gateT L).Solves pi) : 2 ≤ wc (fL L) pi := by
  by_contra hcon
  have hle : wc (fL L) pi ≤ 1 := by omega
  have hgl : (⟨fL L, true⟩ : Lit (Fin (L + 1))) ∈ (gateT L).goal :=
    (mem_ggoal L (fL L) true).mpr (gtgt_last L (by omega))
  have hfin : run (ginit L) pi (fL L) = true := hpi.2 _ hgl
  have hinit : ginit L (fL L) = true := ginit_pos L (by simp only [fL_val]; omega)
  have hconst : ∀ i : Nat, i ≤ pi.length → run (ginit L) (pi.take i) (fL L) = true := by
    intro i hi
    have h := run_const_of_wc_le_one L pi (ginit L) (fL L) hle (by rw [hfin, hinit]) i hi
    rw [h, hinit]
  have hshape : Shape L (run (ginit L) pi) :=
    shape_run L (by omega) pi (ginit L) hpi.1 hconst (shape_init L)
  have hgoal_eq : run (ginit L) pi = fun i => gtgt L i := by
    funext i
    exact hpi.2 _ ((mem_ggoal L i (gtgt L i)).mpr rfl)
  rw [hgoal_eq] at hshape
  exact goal_not_shape L hL hshape

/-! ### The arithmetic of the sum -/

theorem two_mul_sum_range_pred : ∀ L : Nat, 2 * (∑ i ∈ Finset.range L, (L - 1 - i)) = L * (L - 1)
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ']
      have h1 : ∀ i ∈ Finset.range L, ((L + 1) - 1 - (i + 1)) = (L - 1 - i) := by
        intro i _; omega
      rw [Finset.sum_congr rfl h1]
      have h2 : (L + 1) - 1 - 0 = L := by omega
      rw [h2]
      have ih := two_mul_sum_range_pred L
      have h3 : (L + 1) - 1 = L := by omega
      rw [h3, Nat.mul_add, ih]
      have h4 : L * (L - 1) + L = L * L := mul_pred_add L
      have h5 : (L + 1) * L = L * L + L := by rw [Nat.succ_mul]
      omega

theorem two_mul_sum_fin (L : Nat) : 2 * (∑ j : Fin L, (L - 1 - (j : Nat))) = L * (L - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => L - 1 - i) L]
  exact two_mul_sum_range_pred L

/-! ### The main lower bound -/

theorem gateT_minLen_ge (L : Nat) (hL : 4 ≤ L) :
    (L + 1) * (L + 2) ≤ 2 * minLen (gateT L) := by
  obtain ⟨pi, hpi, hlen⟩ := minLen_spec (gateT_solvable L (by omega))
  have hcasc : ∀ (k : Nat) (hk2 : 2 ≤ k) (hkL : k ≤ L),
      wc (fk L k hkL) pi + 1 ≤ wc (fk L (k - 1) (by omega)) pi := by
    intro k hk2 hkL
    have hxy : fk L (k - 1) (by omega) ≠ fk L k hkL := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [fk_val] at hv
      omega
    refine cascade (x := fk L (k - 1) (by omega)) (y := fk L k hkL)
      (bx := gtgt L (fk L (k - 1) (by omega))) (byv := gtgt L (fk L k hkL))
      hxy ?_ ?_ ?_ ?_ ?_ hpi hlen
    · intro a ha heff
      have ha' : a ∈ acts L := ha
      unfold acts at ha'
      rcases Finset.mem_union.mp ha' with h | h
      · obtain ⟨⟨u, b⟩, -, rfl⟩ := Finset.mem_image.mp h
        have huv : u.val + 1 = k := by
          have h1 : (cp L u.val u.isLt b).eff.var = fk L k hkL := heff
          have hv := congrArg Fin.val h1
          have hv2 : (cp L u.val u.isLt b).eff.var.val = u.val + 1 := rfl
          have hv3 : (fk L k hkL).val = k := fk_val L k hkL
          omega
        have hpre : (cp L u.val u.isLt b).pre = (⟨⟨u.val, by omega⟩, b⟩ : Lit (Fin (L + 1))) := rfl
        rw [hpre]
        have heffv : (cp L u.val u.isLt b).eff.val = b := rfl
        rw [heffv]
        congr 1
        have hfk : (fk L (k - 1) (by omega)).val = k - 1 := fk_val L (k - 1) _
        apply Fin.ext
        rw [hfk]
        show u.val = k - 1
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hk : (fk L k hkL).val = k := fk_val L k hkL
        rcases h with rfl | rfl | rfl
        · exfalso
          have h0 : (gw L false).eff.var.val = 0 := rfl
          have h1 := congrArg Fin.val heff
          omega
        · exfalso
          have h0 : (gw L true).eff.var.val = 0 := rfl
          have h1 := congrArg Fin.val heff
          omega
        · exfalso
          have h0 : (gcopy L).eff.var.val = 0 := rfl
          have h1 := congrArg Fin.val heff
          omega
    · have h1 : ginit L (fk L (k - 1) (by omega)) = true := ginit_pos L (by simp [fk_val]; omega)
      have h2 : ginit L (fk L k hkL) = true := ginit_pos L (by simp [fk_val]; omega)
      change ginit L (fk L (k - 1) (by omega)) = ginit L (fk L k hkL)
      rw [h1, h2]
    · exact (mem_ggoal L (fk L (k - 1) (by omega)) (gtgt L (fk L (k - 1) (by omega)))).mpr rfl
    · exact (mem_ggoal L (fk L k hkL) (gtgt L (fk L k hkL))).mpr rfl
    · have hs : gtgt L (fk L k hkL) = !(gtgt L (fk L (k - 1) (by omega))) := by
        have h := gtgt_succ L (p := k - 1) (by omega) (by omega)
        have he : fk L (k - 1 + 1) (by omega) = fk L k hkL := by
          apply Fin.ext
          rw [fk_val, fk_val]
          omega
        rwa [he] at h
      intro hc
      rw [hs] at hc
      cases hb : gtgt L (fk L (k - 1) (by omega))
      · rw [hb] at hc
        exact absurd hc.symm (by simp)
      · rw [hb] at hc
        exact absurd hc.symm (by simp)
  have hd : ∀ d : Nat, d + 1 ≤ L →
      wc (fL L) pi + d ≤ wc (fk L (L - d) (by omega)) pi := by
    intro d
    induction d with
    | zero =>
        intro _
        have he : fk L (L - 0) (by omega) = fL L := by
          apply Fin.ext
          rw [fk_val, fL_val]
          omega
        rw [he]
        omega
    | succ d ih =>
        intro hdL
        have h1 := ih (by omega)
        have h2 := hcasc (L - d) (by omega) (by omega)
        have he : fk L (L - (d + 1)) (by omega) = fk L (L - d - 1) (by omega) := by
          apply Fin.ext
          rw [fk_val, fk_val]
          omega
        rw [he]
        omega
  have hwcL : 2 ≤ wc (fL L) pi := wc_last_ge_two L hL hpi
  have hwc0 : 1 ≤ wc (f0 L) pi := by
    have hgl : (⟨f0 L, true⟩ : Lit (Fin (L + 1))) ∈ (gateT L).goal :=
      (mem_ggoal L (f0 L) true).mpr rfl
    have hfin : run (ginit L) pi (f0 L) = true := hpi.2 _ hgl
    by_contra hcon
    have hz0 : wc (f0 L) pi = 0 := by omega
    have hnowrite : ∀ a ∈ pi, a.eff.var ≠ f0 L := by
      intro a ha hc
      have hpos := wc_pos_of_mem L pi (f0 L) a ha hc
      omega
    have hbad := run_const L pi (ginit L) (f0 L) hnowrite
    have hz : ginit L (f0 L) = false := ginit_zero L
    rw [hfin, hz] at hbad
    exact absurd hbad (by simp)
  have hsplit : (∑ v : Fin (L + 1), wc v pi)
      = wc (0 : Fin (L + 1)) pi + ∑ j : Fin L, wc (Fin.succ j) pi := Fin.sum_univ_succ _
  have hb2 : (∑ j : Fin L, (wc (fL L) pi + (L - 1 - (j : Nat))))
      ≤ ∑ j : Fin L, wc (Fin.succ j) pi := by
    apply Finset.sum_le_sum
    intro j _
    have hjv : (j : Nat) < L := j.isLt
    have h := hd (L - 1 - (j : Nat)) (by omega)
    have he : fk L (L - (L - 1 - (j : Nat))) (by omega) = Fin.succ j := by
      apply Fin.ext
      rw [fk_val, Fin.val_succ]
      omega
    rwa [he] at h
  have hsum2 : (∑ j : Fin L, (wc (fL L) pi + (L - 1 - (j : Nat))))
      = L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : Nat)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hS : 2 * (∑ j : Fin L, (L - 1 - (j : Nat))) = L * (L - 1) := two_mul_sum_fin L
  have hwc0' : 1 ≤ wc (0 : Fin (L + 1)) pi := hwc0
  have htot : 1 + (L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : Nat))) ≤ pi.length := by
    have hbb := hb2
    rw [hsum2] at hbb
    have hsum := Strips11.M7Ring.sum_wc (n := L + 1) pi
    have hle : 1 + (L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : Nat)))
        ≤ wc (0 : Fin (L + 1)) pi + ∑ j : Fin L, wc (Fin.succ j) pi := by omega
    calc 1 + (L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : Nat)))
        ≤ wc (0 : Fin (L + 1)) pi + ∑ j : Fin L, wc (Fin.succ j) pi := hle
      _ = (∑ v : Fin (L + 1), wc v pi) := hsplit.symm
      _ = pi.length := hsum
  have hmul : L * 2 ≤ L * wc (fL L) pi := Nat.mul_le_mul_left L hwcL
  have hLL : (L + 1) * (L + 2) = L * L + 2 * L + L + 2 := by ring
  have h4 : L * (L - 1) + L = L * L := mul_pred_add L
  have hlen2 : pi.length = minLen (gateT L) := hlen
  omega

/-! ### The two-sided law -/

/-- **The closed track at `n = L+1` is bracketed**: `n(n+1)/2 <= minLen <= n(n+3)/2`.  The lower
side is this file, the upper side is `M4Gate.gateT_minLen_le` (`GateTrack`). -/
theorem gateT_minLen_bracket (L : Nat) (hL : 4 ≤ L) :
    (L + 1) * (L + 2) ≤ 2 * minLen (gateT L) ∧ 2 * minLen (gateT L) ≤ (L + 1) * (L + 4) :=
  ⟨gateT_minLen_ge L hL, gateT_minLen_le L (by omega)⟩

/-- The lower bound in the `minLen >= tri(n) + n` form of the brief, with `tri n = n(n-1)/2`
stated without division: `tri(n) + n = n(n+1)/2`, so `2*n*(n+1)/2 = n(n+1)`. -/
theorem gateT_minLen_ge_tri (L : Nat) (hL : 4 ≤ L) :
    (L + 1) * (L + 2) ≤ 2 * minLen (gateT L) := gateT_minLen_ge L hL

end M4GateLow
end Strips11

/-! ### Audit -/

#print axioms Strips11.M4GateLow.gateT_minLen_ge
#print axioms Strips11.M4GateLow.wc_last_ge_two
#print axioms Strips11.M4GateLow.goal_not_shape
#print axioms Strips11.M4GateLow.shape_run
#print axioms Strips11.M4GateLow.gateT_minLen_bracket
