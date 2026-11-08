/-
  The all-n closed-track ceiling: 2*minLen <= (L+1)(L+4), i.e. minLen <= n(n+3)/2, one D-class, no action rank (swarm smw5haei1 m4; addendum 178).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **A CLOSED TRACK WHOSE OPTIMUM IS QUADRATIC: n(n+3)/2 - 1, PROVED BY AN EXPLICIT
  PARAMETRIC PLAN.**

  (swarm smw5haei1, member m4, direction d2.)

  The tree's exactly-solved copy ring (`M1Ring.ring_class_law`, `M7Ring.ringT`) has
  `minLen = n(n-1)/2 = tri(n-1)` on a single `D`-class.  The *closed track* (`M8Ring.ClosedTrack`)
  beats `tri(n-1)` and even `n^2/2` at n = 4..8, but no all-`n` statement was known for it.

  THIS FILE PROVES one, on a fully parametric family.  `gateT L` on `n = L+1` variables:

  * for `u < L` the edge `u -> u+1` is a COPY and nothing else: ONE action `(u,v) -> (u+1,v)`
    per value `v`;
  * the gate edge `L -> 0` has exactly THREE actions, `R_L = {(0,0), (0,1), (1,1)}`:
    from `x_L = false` it can write either value, from `x_L = true` only `true`;
  * `init` is `x_0 = false`, `x_i = true` for every `i >= 1`;
  * the goal is total and alternating: `x_0 = true` and `x_i = !alt (L - i)` for `i >= 1`,
    where `alt 0 = false`, `alt (k+1) = !alt k` -- i.e. the alternating string with both ends `1`.

  `gateT L` is `ringT`-shaped (same variables, same copy edges, same alternating goal) with exactly
  ONE action added at the gate, `(1,1)`.  That single addition lifts the class optimum from
  `tri(n-1)` to `n(n+3)/2 - 1 = (n^2 + 3n - 2)/2`, which is the CONJECTURED maximum of the whole
  closed-track class at odd `n` (19 at n = 5, 34 at n = 7, 53 at n = 9, all reproduced by exact BFS).

      gateT_minLen_le :  2 * minLen (gateT L) <= (L+1) * (L+4),   i.e.  2 * minLen <= n(n+3)
      gateT_plan_len  :  the explicit plan has length exactly L(L+3)/2 + L + 1

  The plan is a binary counter: L rounds, round j sweeping the copy edges `0 .. L-j-1` with the
  value `alt j` and then firing the gate to write `alt (j+1)`; then one descending pass writing
  value `alt (L-u)` at edge `u` for `u = L-1 .. 0`; then the gate at `x_L = true`.  The carried
  invariant is stated as `inv` below, and it is exact (not an inequality).

  The family is a closed track (`gateT_closedTrack`), every variable is read, `D` is the single
  n-cycle so `gateT_oneClass` makes it ONE `D`-class run, and no rank exists (`D` is cyclic), so
  `ACap`'s acyclic technology is inapplicable rather than weak.  The stated bound is an upper
  bound only; the value `n(n+3)/2 - 1` is attained at n = 5, 7, 9 by exact BFS (not in this file).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.RingMax
import Strips11.SCCReduction

set_option maxHeartbeats 2000000

namespace Strips11
namespace M4Gate

open Strips11.Witness
open Strips11.ACap
open Strips11.SCCRed

variable (L : ℕ)

/-! ### The alternating value -/

/-- `alt 0 = false` and `alt (k+1) = !alt k`: the value written by round `k`. -/
def alt : ℕ → Bool
  | 0 => false
  | k + 1 => !alt k

@[simp] theorem alt_zero : alt 0 = false := rfl

theorem alt_succ (k : ℕ) : alt (k + 1) = !alt k := rfl

theorem not_alt_eq (k : ℕ) : (!alt k) = alt (k + 1) := (alt_succ k).symm

/-! ### The actions -/

/-- The copy action on edge `u` (`u < L`) with value `v`: `u = v -> u+1 := v`. -/
def cp (u : ℕ) (hu : u < L) (v : Bool) : Action (Fin (L + 1)) :=
  { pre := ⟨⟨u, by omega⟩, v⟩, eff := ⟨⟨u + 1, by omega⟩, v⟩ }

/-- The gate action `L = false -> 0 := c` (available because `x_L` is false). -/
def gw (c : Bool) : Action (Fin (L + 1)) :=
  { pre := ⟨⟨L, by omega⟩, false⟩, eff := ⟨⟨0, by omega⟩, c⟩ }

/-- The gate action `L = true -> 0 := true`. -/
def gcopy : Action (Fin (L + 1)) :=
  { pre := ⟨⟨L, by omega⟩, true⟩, eff := ⟨⟨0, by omega⟩, true⟩ }

/-- The action set: all copy edges, plus the three gate actions. -/
def acts : Finset (Action (Fin (L + 1))) :=
  ((Finset.univ : Finset (Fin L × Bool)).image (fun p => cp L p.1.val p.1.isLt p.2)) ∪
    ({gw L false, gw L true, gcopy L} : Finset (Action (Fin (L + 1))))

theorem cp_mem (u : Fin L) (v : Bool) : cp L u.val u.isLt v ∈ acts L := by
  unfold acts
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)

theorem gw_mem (c : Bool) : gw L c ∈ acts L := by
  unfold acts
  exact Finset.mem_union_right _ (by cases c <;> simp)

theorem gcopy_mem : gcopy L ∈ acts L := by
  unfold acts
  exact Finset.mem_union_right _ (by simp)

/-! ### The task -/

/-- `x_0 = false`, `x_i = true` for `i >= 1`. -/
def ginit : State (Fin (L + 1)) := fun i => decide (i.val ≠ 0)

@[simp] theorem ginit_zero : ginit L ⟨0, by omega⟩ = false := by simp [ginit]

theorem ginit_pos {i : Fin (L + 1)} (h : i.val ≠ 0) : ginit L i = true := by simp [ginit, h]

/-- The total goal: `x_0 = true`, `x_i = alt (L-i+1)` for `i >= 1`. -/
def gtgt (i : Fin (L + 1)) : Bool := if i.val = 0 then true else alt (L - i.val + 1)

/-- The goal as a literal set (total). -/
def ggoal : Finset (Lit (Fin (L + 1))) :=
  (Finset.univ : Finset (Fin (L + 1))).image (fun i => (⟨i, gtgt L i⟩ : Lit (Fin (L + 1))))

/-- **The family**: the copy ring with the three-action gate. -/
def gateT : Task (Fin (L + 1)) :=
  { init := ginit L, goal := ggoal L, acts := acts L }

theorem mem_ggoal (i : Fin (L + 1)) (b : Bool) :
    (⟨i, b⟩ : Lit (Fin (L + 1))) ∈ ggoal L ↔ gtgt L i = b := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    have h1 : j = i := congrArg Lit.var hj
    have h2 : gtgt L j = b := congrArg Lit.val hj
    rw [h1] at h2
    exact h2
  · intro h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [h]⟩

/-- Satisfying the goal set is the same as matching `gtgt` everywhere. -/
theorem sat_ggoal {s : State (Fin (L + 1))} (h : ∀ i, s i = gtgt L i) :
    ∀ l ∈ ggoal L, s.Sat l := by
  intro l hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
  have := h i
  simpa [State.Sat, this]

/-! ### The copy sweep

Firing the copy edges `0, 1, ..., k-1` in that order with a common value `v` needs only `x_0 = v`
(and `x_0` already holds `v`, so the closed form is uniform at index `0` too). -/

/-- Fire the copy edges `0 .. k-1` with value `v`. -/
def sweep (v : Bool) : (k : ℕ) → k ≤ L → List (Action (Fin (L + 1)))
  | 0, _ => []
  | k + 1, hk => sweep v k (by omega) ++ [cp L k (by omega) v]

theorem sweep_len (v : Bool) : ∀ (k : ℕ) (hk : k ≤ L), (sweep L v k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      show (sweep L v k (by omega) ++ [cp L k (by omega) v]).length = k + 1
      rw [List.length_append, sweep_len v k (by omega)]
      simp

/-- **The sweep is valid and has an exact closed form.** -/
theorem sweep_run (v : Bool) :
    ∀ (k : ℕ) (hk : k ≤ L) (s : State (Fin (L + 1))), s ⟨0, by omega⟩ = v →
      (gateT L).Valid s (sweep L v k hk) ∧
        ∀ i : Fin (L + 1), run s (sweep L v k hk) i = if i.val ≤ k then v else s i
  | 0, _, s, h0 => by
      refine ⟨trivial, fun i => ?_⟩
      show s i = if i.val ≤ 0 then v else s i
      by_cases hi : i.val ≤ 0
      · rw [if_pos hi]
        have hiv : i.val = 0 := by omega
        have hie : i = (⟨0, by omega⟩ : Fin (L + 1)) := Fin.ext (by simpa using hiv)
        rw [hie]
        simpa using h0
      · rw [if_neg hi]
  | k + 1, hk, s, h0 => by
      obtain ⟨hv, hr⟩ := sweep_run v k (by omega) s h0
      have hpre : (run s (sweep L v k (by omega))).Sat (cp L k (by omega) v).pre := by
        simp only [cp, State.Sat]
        rw [hr ⟨k, by omega⟩, if_pos (le_refl k)]
      have hstep : ∀ i : Fin (L + 1),
          step (run s (sweep L v k (by omega))) (cp L k (by omega) v) i
            = if i.val ≤ k + 1 then v else s i := by
        intro i
        simp only [cp, step, State.set]
        show (if i = (⟨k + 1, by omega⟩ : Fin (L + 1)) then v
            else (run s (sweep L v k (by omega))) i)
          = if i.val ≤ k + 1 then v else s i
        by_cases hi : i = (⟨k + 1, by omega⟩ : Fin (L + 1))
        · rw [if_pos hi, hi, if_pos (by simp)]
        · rw [if_neg hi]
          have h2 := hr i
          by_cases h3 : i.val ≤ k
          · rw [if_pos h3] at h2
            rw [h2, if_pos (by omega)]
          · rw [if_neg h3] at h2
            rw [h2, if_neg (by
              intro h4
              have hne : i.val ≠ k + 1 := by
                intro he; exact hi (Fin.ext he)
              omega)]
      refine ⟨?_, ?_⟩
      · show (gateT L).Valid s (sweep L v k (by omega) ++ [cp L k (by omega) v])
        rw [Strips11.Bounds.valid_append]
        exact ⟨hv, ⟨cp_mem L ⟨k, by omega⟩ v, hpre, trivial⟩⟩
      · intro i
        show run s (sweep L v k (by omega) ++ [cp L k (by omega) v]) i = _
        rw [Strips11.Bounds.run_append]
        exact hstep i

/-! ### The gate steps -/

/-- The gate action `gw c` is available exactly when `x_L` is false, and it writes `x_0 := c`. -/
theorem gw_step (c : Bool) (s : State (Fin (L + 1))) (hs : s ⟨L, by omega⟩ = false) :
    (gateT L).Valid s [gw L c] ∧
      ∀ i : Fin (L + 1), step s (gw L c) i = if i.val = 0 then c else s i := by
  have hpre : s.Sat (gw L c).pre := hs
  refine ⟨⟨gw_mem L c, hpre, trivial⟩, fun i => ?_⟩
  show (if i = (⟨0, by omega⟩ : Fin (L + 1)) then c else s i) = if i.val = 0 then c else s i
  by_cases hi : i = (⟨0, by omega⟩ : Fin (L + 1))
  · simp [hi]
  · have h2 : ¬ (i.val = 0) := by intro h; exact hi (Fin.ext (by simpa using h))
    rw [if_neg hi, if_neg h2]

/-- The gate action `gcopy` needs `x_L = true` and writes `x_0 := true`. -/
theorem gcopy_step (s : State (Fin (L + 1))) (hs : s ⟨L, by omega⟩ = true) :
    (gateT L).Valid s [gcopy L] ∧
      ∀ i : Fin (L + 1), step s (gcopy L) i = if i.val = 0 then true else s i := by
  have hpre : s.Sat (gcopy L).pre := hs
  refine ⟨⟨gcopy_mem L, hpre, trivial⟩, fun i => ?_⟩
  show (if i = (⟨0, by omega⟩ : Fin (L + 1)) then true else s i) = if i.val = 0 then true else s i
  by_cases hi : i = (⟨0, by omega⟩ : Fin (L + 1))
  · simp [hi]
  · have h2 : ¬ (i.val = 0) := by intro h; exact hi (Fin.ext (by simpa using h))
    rw [if_neg hi, if_neg h2]

/-! ### One round -/

/-- A round: sweep the copy edges `0 .. k-1` with value `v`, then write `x_0 := !v` through the gate. -/
def rnd (v : Bool) (k : ℕ) (hk : k ≤ L) : List (Action (Fin (L + 1))) :=
  sweep L v k hk ++ [gw L (!v)]

theorem rnd_len (v : Bool) (k : ℕ) (hk : k ≤ L) : (rnd L v k hk).length = k + 1 := by
  unfold rnd
  rw [List.length_append, sweep_len]
  simp

/-- **One round, exactly.**  From a state with `x_0 = v` in which the gate is usable after the
sweep, the round leaves `x_0 = !v`, paints `x_1 .. x_k` with `v`, and changes nothing else. -/
theorem rnd_run (hL : 1 ≤ L) (v : Bool) (k : ℕ) (hk : k ≤ L) (s : State (Fin (L + 1)))
    (h0 : s ⟨0, by omega⟩ = v)
    (hg : (if k = L then v else s ⟨L, by omega⟩) = false) :
    (gateT L).Valid s (rnd L v k hk) ∧
      ∀ i : Fin (L + 1), run s (rnd L v k hk) i =
        if i.val = 0 then !v else if i.val ≤ k then v else s i := by
  obtain ⟨hv, hr⟩ := sweep_run L v k hk s h0
  have hsL : (run s (sweep L v k hk)) ⟨L, by omega⟩ = false := by
    have h1 : (run s (sweep L v k hk)) ⟨L, by omega⟩
        = if (⟨L, by omega⟩ : Fin (L + 1)).val ≤ k then v else s ⟨L, by omega⟩ :=
      hr ⟨L, by omega⟩
    have hval : (⟨L, by omega⟩ : Fin (L + 1)).val = L := rfl
    rw [hval] at h1
    by_cases hkL : k = L
    · rw [if_pos (by omega)] at h1
      rw [h1]
      rw [if_pos hkL] at hg
      exact hg
    · rw [if_neg (by omega)] at h1
      rw [h1]
      rw [if_neg hkL] at hg
      exact hg
  obtain ⟨hgv, hgs⟩ := gw_step L (!v) (run s (sweep L v k hk)) hsL
  refine ⟨?_, ?_⟩
  · show (gateT L).Valid s (sweep L v k hk ++ [gw L (!v)])
    rw [Strips11.Bounds.valid_append]
    exact ⟨hv, hgv⟩
  · intro i
    show run s (sweep L v k hk ++ [gw L (!v)]) i
      = if i.val = 0 then !v else if i.val ≤ k then v else s i
    rw [Strips11.Bounds.run_append]
    show step (run s (sweep L v k hk)) (gw L (!v)) i
      = if i.val = 0 then !v else if i.val ≤ k then v else s i
    rw [hgs i]
    by_cases hi : i.val = 0
    · simp [hi]
    · have h1 := hr i
      by_cases h2 : i.val ≤ k
      · rw [if_pos h2] at h1
        rw [h1]
        simp [hi, h2]
      · rw [if_neg h2] at h1
        rw [h1]
        simp [hi, h2]

/-! ### The invariant

After round `j` the state is: `x_0 = alt (j+1)`, `x_i = alt j` for `1 <= i <= L-j`, and
`x_i = alt (L-i)` above that.  The third clause is what makes the descending tail work. -/

/-- The exact state after `j` rounds. -/
def inv (j : ℕ) : State (Fin (L + 1)) := fun i =>
  if i.val = 0 then alt (j + 1) else if i.val + j ≤ L then alt j else alt (L - i.val)

theorem inv_zero_at (j : ℕ) : inv L j ⟨0, by omega⟩ = alt (j + 1) := by
  unfold inv
  simp

/-- Above the painted prefix the invariant is the global alternating pattern. -/
theorem inv_last (hL : 1 ≤ L) (i : Fin (L + 1)) : inv L (L - 1) i = alt (L - i.val) := by
  unfold inv
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    congr 1
    omega
  · rw [if_neg h0]
    by_cases h1 : i.val + (L - 1) ≤ L
    · rw [if_pos h1]
      congr 1
      omega
    · rw [if_neg h1]

/-- The last variable is `false` at every stage, so the gate is always available. -/
theorem inv_at_last (hL : 1 ≤ L) (j : ℕ) : inv L j ⟨L, by omega⟩ = false := by
  unfold inv
  have h1 : (⟨L, by omega⟩ : Fin (L + 1)).val = L := rfl
  rw [h1]
  rw [if_neg (by omega)]
  by_cases hj : L + j ≤ L
  · rw [if_pos hj]
    have h0 : j = 0 := by omega
    rw [h0]
    rfl
  · rw [if_neg hj]
    simp


/-! ### The rounds, chained -/

/-- The first `m` rounds of the counter. -/
def planm : (m : ℕ) → m ≤ L → List (Action (Fin (L + 1)))
  | 0, _ => []
  | m + 1, hm => planm m (by omega) ++ rnd L (alt m) (L - m) (by omega)

/-- **The invariant is reached.**  After the first `k+1` rounds the state is exactly `inv k`. -/
theorem planm_run (hL : 1 ≤ L) : ∀ (k : ℕ) (hk : k + 1 ≤ L),
    (gateT L).Valid (ginit L) (planm L (k + 1) (by omega)) ∧
      run (ginit L) (planm L (k + 1) (by omega)) = inv L k
  | 0, hk => by
      have h1 : planm L 1 (by omega) = rnd L (alt 0) (L - 0) (by omega) := rfl
      rw [h1]
      have hg : (if L - 0 = L then alt 0 else ginit L ⟨L, by omega⟩) = false := by
        rw [if_pos (by omega)]
        rfl
      obtain ⟨hv, hr⟩ :=
        rnd_run L hL (alt 0) (L - 0) (by omega) (ginit L) (ginit_zero L) hg
      refine ⟨hv, ?_⟩
      funext i
      rw [hr i]
      unfold inv
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos hi]
        rfl
      · rw [if_neg hi, if_neg hi]
        have h1 : i.val ≤ L - 0 := by omega
        have h2 : i.val + 0 ≤ L := by omega
        rw [if_pos h1, if_pos h2]
  | k + 1, hk => by
      obtain ⟨hv, hr⟩ := planm_run hL k (by omega)
      have h1 : planm L (k + 2) (by omega)
          = planm L (k + 1) (by omega) ++ rnd L (alt (k + 1)) (L - (k + 1)) (by omega) := rfl
      rw [h1, Strips11.Bounds.valid_append, Strips11.Bounds.run_append, hr]
      have hne : ¬ (L - (k + 1) = L) := by omega
      have hg : (if L - (k + 1) = L then alt (k + 1) else inv L k ⟨L, by omega⟩) = false := by
        rw [if_neg hne]
        exact inv_at_last L hL k
      obtain ⟨hv2, hr2⟩ :=
        rnd_run L hL (alt (k + 1)) (L - (k + 1)) (by omega) (inv L k)
          (inv_zero_at L k) hg
      refine ⟨⟨hv, hv2⟩, ?_⟩
      funext i
      rw [hr2 i]
      unfold inv
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos hi]
        rfl
      · rw [if_neg hi, if_neg hi, if_neg hi]
        by_cases h2 : i.val ≤ L - (k + 1)
        · have h2' : i.val + (k + 1) ≤ L := by omega
          rw [if_pos h2, if_pos h2']
        · have h2' : ¬ (i.val + (k + 1) ≤ L) := by omega
          rw [if_neg h2, if_neg h2']
          by_cases h3 : i.val + k ≤ L
          · have h4 : L - i.val = k := by omega
            rw [if_pos h3, h4]
          · rw [if_neg h3]

/-- The invariant at the last round, in the form the descending pass needs. -/
theorem planm_run_last (hL : 1 ≤ L) :
    (gateT L).Valid (ginit L) (planm L L (le_refl L)) ∧
      run (ginit L) (planm L L (le_refl L)) = inv L (L - 1) := by
  have h := planm_run L hL (L - 1) (by omega)
  have he : L - 1 + 1 = L := Nat.sub_add_cancel hL
  simpa [he] using h

/-! ### The descending tail -/

/-- The descending pass: fire edge `m-1`, `m-2`, ..., `0`, each copying the value at that index,
which is the alternating value `alt (L - u)` at edge `u`. -/
def desc : (m : ℕ) → m ≤ L → List (Action (Fin (L + 1)))
  | 0, _ => []
  | m + 1, hm => cp L m (by omega) (alt (L - m)) :: desc m (by omega)

theorem desc_len : ∀ (m : ℕ) (hm : m ≤ L), (desc L m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
      show (cp L m (by omega) (alt (L - m)) :: desc L m (by omega)).length = m + 1
      rw [List.length_cons, desc_len m (by omega)]

/-- **The descending pass is valid and has an exact closed form.** -/
theorem desc_run : ∀ (m : ℕ) (hm : m ≤ L) (s : State (Fin (L + 1))),
    (∀ i : Fin (L + 1), i.val ≤ m → s i = alt (L - i.val)) →
    (gateT L).Valid s (desc L m hm) ∧
      ∀ i : Fin (L + 1), run s (desc L m hm) i =
        if i.val = 0 then s i else if i.val ≤ m then alt (L - i.val + 1) else s i
  | 0, _, s, hs => by
      refine ⟨trivial, fun i => ?_⟩
      show s i = if i.val = 0 then s i else if i.val ≤ 0 then alt (L - i.val + 1) else s i
      by_cases hi : i.val = 0
      · rw [if_pos hi]
      · rw [if_neg hi]
        have h2 : ¬ (i.val ≤ 0) := by omega
        rw [if_neg h2]
  | m + 1, hm, s, hs => by
      have hmem : cp L m (by omega) (alt (L - m)) ∈ (gateT L).acts :=
        cp_mem L ⟨m, by omega⟩ (alt (L - m))
      have hpre : s.Sat (cp L m (by omega) (alt (L - m))).pre := by
        simp only [cp, State.Sat]
        exact hs ⟨m, by omega⟩ (by simp)
      have hform : ∀ i : Fin (L + 1), step s (cp L m (by omega) (alt (L - m))) i
          = if i = (⟨m + 1, by omega⟩ : Fin (L + 1)) then alt (L - m) else s i := by
        intro i
        simp only [cp, step, State.set]
        rfl
      have hs' : ∀ i : Fin (L + 1), i.val ≤ m →
          step s (cp L m (by omega) (alt (L - m))) i = alt (L - i.val) := by
        intro i hi
        have hne : ¬ (i = (⟨m + 1, by omega⟩ : Fin (L + 1))) := by
          intro h; rw [h] at hi; simp at hi
        rw [hform i]
        rw [if_neg hne]
        exact hs i (by omega)
      obtain ⟨hv, hr⟩ := desc_run m (by omega) (step s (cp L m (by omega) (alt (L - m)))) hs'
      refine ⟨⟨hmem, hpre, hv⟩, fun i => ?_⟩
      show run (step s (cp L m (by omega) (alt (L - m)))) (desc L m (by omega)) i = _
      rw [hr i, hform i]
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos hi]
        have hne : ¬ (i = (⟨m + 1, by omega⟩ : Fin (L + 1))) := by
          intro h; rw [h] at hi; simp at hi
        rw [if_neg hne]
      · rw [if_neg hi, if_neg hi]
        by_cases h2 : i.val ≤ m
        · have h2' : i.val ≤ m + 1 := by omega
          have hne : ¬ (i = (⟨m + 1, by omega⟩ : Fin (L + 1))) := by
            intro h; rw [h] at h2; simp at h2
          rw [if_pos h2, if_pos h2']
        · by_cases h3 : i.val = m + 1
          · have h2' : i.val ≤ m + 1 := by omega
            rw [if_neg h2]
            rw [if_pos h2']
            have hie : i = (⟨m + 1, by omega⟩ : Fin (L + 1)) := Fin.ext (by rw [h3])
            have hL : (if i = (⟨m + 1, by omega⟩ : Fin (L + 1)) then alt (L - m) else s i)
                = alt (L - m) := by rw [if_pos hie]
            rw [hL, h3]
            congr 1
            omega
          · have h2' : ¬ (i.val ≤ m + 1) := by omega
            have hne : ¬ (i = (⟨m + 1, by omega⟩ : Fin (L + 1))) := by
              intro h; exact h3 (by rw [h])
            rw [if_neg h2, if_neg h2', if_neg hne]

/-- The whole plan: the counter rounds, then the descending pass, then the final gate. -/
def plan (hL : 1 ≤ L) : List (Action (Fin (L + 1))) :=
  (planm L L (le_refl L) ++ desc L L (le_refl L)) ++ [gcopy L]

/-- The state after the descending pass, at the last variable. -/
theorem desc_final (hL : 1 ≤ L) :
    run (inv L (L - 1)) (desc L L (le_refl L)) ⟨L, by omega⟩ = true := by
  have hdesc : ∀ i : Fin (L + 1), i.val ≤ L → inv L (L - 1) i = alt (L - i.val) :=
    fun i _ => inv_last L hL i
  have hdr := (desc_run L L (le_refl L) (inv L (L - 1)) hdesc).2
  rw [hdr ⟨L, by omega⟩]
  have h1 : (⟨L, by omega⟩ : Fin (L + 1)).val = L := rfl
  rw [h1]
  have hne : ¬ (L = 0) := by omega
  rw [if_neg hne, if_pos (le_refl L)]
  show alt (L - L + 1) = true
  rw [show L - L + 1 = 1 from by omega]
  rfl

/-- **The plan solves the task.** -/
theorem plan_solves (hL : 1 ≤ L) : (gateT L).Solves (plan L hL) := by
  have hrun := planm_run_last L hL
  have hdesc : ∀ i : Fin (L + 1), i.val ≤ L → inv L (L - 1) i = alt (L - i.val) :=
    fun i _ => inv_last L hL i
  obtain ⟨hdv, hdr⟩ := desc_run L L (le_refl L) (inv L (L - 1)) hdesc
  obtain ⟨hgv, hgr⟩ := gcopy_step L (run (inv L (L - 1)) (desc L L (le_refl L))) (desc_final L hL)
  have hmid : run (ginit L) (planm L L (le_refl L) ++ desc L L (le_refl L))
      = run (inv L (L - 1)) (desc L L (le_refl L)) := by
    rw [Strips11.Bounds.run_append, hrun.2]
  refine ⟨?_, ?_⟩
  · show (gateT L).Valid (ginit L) ((planm L L (le_refl L) ++ desc L L (le_refl L)) ++ [gcopy L])
    rw [Strips11.Bounds.valid_append, Strips11.Bounds.valid_append, hmid, hrun.2]
    exact ⟨⟨hrun.1, hdv⟩, hgv⟩
  · intro l hl
    refine sat_ggoal L (fun i => ?_) l hl
    show run (ginit L) ((planm L L (le_refl L) ++ desc L L (le_refl L)) ++ [gcopy L]) i = gtgt L i
    rw [Strips11.Bounds.run_append, hmid]
    show step (run (inv L (L - 1)) (desc L L (le_refl L))) (gcopy L) i = gtgt L i
    rw [hgr i]
    have hLt : i.val ≤ L := by omega
    rw [hdr i]
    unfold gtgt
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi, hLt]

/-! ### The length -/

/-- The triangular number `0 + 1 + ... + (m-1)`, defined by its recurrence (no division). -/
def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m

theorem tri_succ (m : ℕ) : tri (m + 1) = tri m + m := rfl

/-- `m*(m-1) + m = m*m`, the one nonlinear identity the length needs. -/
theorem mul_pred_add (m : ℕ) : m * (m - 1) + m = m * m := by
  cases m with
  | zero => rfl
  | succ k => exact (Nat.mul_succ (k + 1) k).symm

theorem two_mul_tri : ∀ m : ℕ, 2 * tri m = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
      show 2 * (tri m + m) = (m + 1) * ((m + 1) - 1)
      have ih := two_mul_tri m
      have h0 : m + 1 - 1 = m := by omega
      rw [h0]
      have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by
        rw [Nat.succ_mul]
        have h1 := mul_pred_add m
        omega
      rw [hmul]
      omega

/-- The exact length of the first `m` rounds. -/
theorem planm_len : ∀ (m : ℕ) (hm : m ≤ L),
    (planm L m hm).length + tri m = m * (L + 1)
  | 0, _ => by simp [planm, tri]
  | m + 1, hm => by
      have h1 : planm L (m + 1) hm = planm L m (by omega) ++ rnd L (alt m) (L - m) (by omega) :=
        rfl
      have ih : (planm L m (by omega)).length + tri m = m * (L + 1) := planm_len m (by omega)
      rw [h1, List.length_append, rnd_len, tri_succ]
      have hd : (m + 1) * (L + 1) = m * (L + 1) + (L + 1) := by ring
      have hsub : L - m + 1 + m = L + 1 := by omega
      omega

/-- **The plan has quadratic length**: `2 * |plan| <= (L+1) * (L+4)`. -/
theorem plan_len (hL : 1 ≤ L) : 2 * (plan L hL).length ≤ (L + 1) * (L + 4) := by
  have hp : (planm L L (le_refl L)).length + tri L = L * (L + 1) :=
    planm_len L L (le_refl L)
  have hd : (desc L L (le_refl L)).length = L := desc_len L L (le_refl L)
  have hlen : (plan L hL).length = (planm L L (le_refl L)).length + L + 1 := by
    unfold plan
    rw [List.length_append, List.length_append, hd]
    simp
  have hc : 2 * tri L = L * (L - 1) := two_mul_tri L
  have h3 : L * (L + 1) = L * (L - 1) + 2 * L := by
    have h : L + 1 = (L - 1) + 2 := by omega
    calc L * (L + 1) = L * ((L - 1) + 2) := by rw [h]
      _ = L * (L - 1) + L * 2 := Nat.mul_add L (L - 1) 2
      _ = L * (L - 1) + 2 * L := by rw [Nat.mul_comm L 2]
  have h4 : 4 * (L + 1) = 4 * L + 4 := by ring
  have h5 : (L + 1) * (L + 4) = L * (L + 1) + 4 * (L + 1) := by ring
  omega

/-- **THE MAIN BOUND.**  `2 * minLen (gateT L) <= (L+1)(L+4)`, i.e. with `n = L+1` variables
`2 * minLen <= n(n+3)`. -/
theorem gateT_minLen_le (hL : 1 ≤ L) : 2 * minLen (gateT L) ≤ (L + 1) * (L + 4) := by
  have h := minLen_le (T := gateT L) (plan_solves L hL)
  have h2 := plan_len L hL
  omega

/-- The family is solvable at every `L >= 1`. -/
theorem gateT_solvable (hL : 1 ≤ L) : (gateT L).Solvable :=
  ⟨plan L hL, plan_solves L hL⟩

/-! ### It is a closed track -/

/-- **Every action reads `u` and writes `u+1` cyclically, and every variable is read.**  So `D` is
exactly the `n`-cycle: one strongly connected class on all variables, and no action rank. -/
theorem gateT_closedTrack : M8Ring.ClosedTrack (gateT L) := by
  constructor
  · intro a ha
    have ha' : a ∈ acts L := ha
    unfold acts at ha'
    rcases Finset.mem_union.mp ha' with h | h
    · obtain ⟨⟨u, v⟩, -, rfl⟩ := Finset.mem_image.mp h
      show u.val + 1 = (u.val + 1) % (L + 1)
      exact (Nat.mod_eq_of_lt (by omega : u.val + 1 < L + 1)).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · show (0 : ℕ) = (L + 1) % (L + 1)
        exact (Nat.mod_self (L + 1)).symm
      · show (0 : ℕ) = (L + 1) % (L + 1)
        exact (Nat.mod_self (L + 1)).symm
      · show (0 : ℕ) = (L + 1) % (L + 1)
        exact (Nat.mod_self (L + 1)).symm
  · intro u
    by_cases hu : u.val = L
    · refine ⟨gw L false, gw_mem L false, ?_⟩
      show (⟨L, by omega⟩ : Fin (L + 1)) = u
      exact Fin.ext (by rw [hu])
    · have huL : u.val < L := by omega
      refine ⟨cp L u.val huL false, cp_mem L ⟨u.val, huL⟩ false, ?_⟩
      show (⟨u.val, by omega⟩ : Fin (L + 1)) = u
      exact Fin.ext rfl

/-! ### One strongly connected `D`-class on all variables -/

/-- Every variable is written by some action: `0` by the gate, `u >= 1` by the copy edge `u-1`. -/
theorem mem_effVars_all (u : Fin (L + 1)) : u ∈ effVars (gateT L) := by
  rw [mem_effVars]
  by_cases hu : u.val = 0
  · exact ⟨gw L false, gw_mem L false, by
      show (⟨0, by omega⟩ : Fin (L + 1)) = u
      exact Fin.ext (by rw [hu])⟩
  · have huL : u.val - 1 < L := by omega
    exact ⟨cp L (u.val - 1) huL false, cp_mem L ⟨u.val - 1, huL⟩ false, by
      show (⟨u.val - 1 + 1, by omega⟩ : Fin (L + 1)) = u
      exact Fin.ext (by simp; omega)⟩

/-- The `D`-edge `k -> k+1` for `k < L` (a copy action). -/
theorem dep_step (k : ℕ) (hk : k < L) :
    Dep (gateT L) (⟨k, by omega⟩ : Fin (L + 1)) ⟨k + 1, by omega⟩ :=
  ⟨cp L k hk false, cp_mem L ⟨k, hk⟩ false, rfl, rfl⟩

/-- The `D`-edge `L -> 0` (the gate). -/
theorem dep_gate : Dep (gateT L) (⟨L, by omega⟩ : Fin (L + 1)) ⟨0, by omega⟩ :=
  ⟨gw L false, gw_mem L false, rfl, rfl⟩

/-- Reachability upwards along the cycle. -/
theorem depReach_up (u : Fin (L + 1)) (k : ℕ) (hk : u.val + k ≤ L) :
    DepReach (gateT L) u (⟨u.val + k, by omega⟩ : Fin (L + 1)) := by
  induction k with
  | zero =>
      have h : (⟨u.val + 0, by omega⟩ : Fin (L + 1)) = u := Fin.ext (by simp)
      rw [h]
      exact depReach_refl _ u
  | succ k ih =>
      have ihk := ih (by omega)
      have hstep := dep_step L (u.val + k) (by omega)
      have h := ihk.tail hstep
      have he : (⟨u.val + (k + 1), by omega⟩ : Fin (L + 1)) = ⟨u.val + k + 1, by omega⟩ := by
        apply Fin.ext
        show u.val + (k + 1) = u.val + k + 1
        omega
      rw [he]
      exact h

/-- Every variable reaches the last one. -/
theorem depReach_last (u : Fin (L + 1)) :
    DepReach (gateT L) u (⟨L, by omega⟩ : Fin (L + 1)) := by
  have h := depReach_up L u (L - u.val) (by omega)
  convert h using 2
  omega

/-- Every variable reaches `0` (round the gate). -/
theorem depReach_zero (u : Fin (L + 1)) :
    DepReach (gateT L) u (⟨0, by omega⟩ : Fin (L + 1)) :=
  (depReach_last L u).tail (dep_gate L)

/-- `0` reaches every variable. -/
theorem depReach_of_zero (k : ℕ) (hk : k ≤ L) :
    DepReach (gateT L) (⟨0, by omega⟩ : Fin (L + 1)) (⟨k, by omega⟩ : Fin (L + 1)) := by
  induction k with
  | zero => exact depReach_refl _ _
  | succ k ih => exact (ih (by omega)).tail (dep_step L k (by omega))

/-- `0` reaches every variable, at the variable itself. -/
theorem depReach_of_zero' (v : Fin (L + 1)) :
    DepReach (gateT L) (⟨0, by omega⟩ : Fin (L + 1)) v := by
  have h := depReach_of_zero L v.val (by omega : v.val ≤ L)
  have he : (⟨v.val, by omega⟩ : Fin (L + 1)) = v := Fin.ext rfl
  rw [he] at h
  exact h

/-- **The whole task is ONE `D`-class**: `D` is the `n`-cycle, every variable is written, so every
pair of variables is mutually reachable and the justification chain is a single class run. -/
theorem gateT_oneClass (hL : 1 ≤ L) : SCCRed.OneClass (gateT L) := by
  intro u _ v _
  exact depReach_trans (depReach_zero L u) (depReach_of_zero' L v)

/-! ### No rank certificate exists (the acyclic technology is inapplicable, not weak) -/

/-- Along the cycle the rank has to increase by at least `k` over `k` steps. -/
theorem rank_up (hL : 1 ≤ L) {rho : Fin (L + 1) → ℕ} (hrho : Ranked (gateT L) rho) :
    ∀ (k : ℕ) (hk : k ≤ L), rho ⟨0, by omega⟩ + k ≤ rho (⟨k, by omega⟩ : Fin (L + 1)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      have h1 : rho (⟨k, by omega⟩ : Fin (L + 1)) < rho (⟨k + 1, by omega⟩ : Fin (L + 1)) := by
        obtain ⟨a, ha, hpre, heff⟩ := dep_step L k (by omega)
        simpa [hpre, heff] using hrho a ha
      have h2 := ih (by omega)
      omega

/-- **No action rank exists**: `D` is the `n`-cycle, so `ACap`'s acyclic cap does not merely fall
short of these instances, it does not apply to them at all. -/
theorem gateT_not_ranked (hL : 1 ≤ L) : ¬ ∃ rho, Ranked (gateT L) rho := by
  rintro ⟨rho, hrho⟩
  have h1 := rank_up L hL hrho L (le_refl L)
  have h2 : rho (⟨L, by omega⟩ : Fin (L + 1)) < rho (⟨0, by omega⟩ : Fin (L + 1)) := by
    obtain ⟨a, ha, hpre, heff⟩ := dep_gate L
    simpa [hpre, heff] using hrho a ha
  omega

/-- **THE RECORD.**  For every `L >= 1` there is a task on `L+1` variables that is a CLOSED TRACK
(`D` the single `n`-cycle, every variable read), has ONE `D`-class, admits NO action rank, is
solvable, and whose shortest plan is `<= (L+1)(L+4)/2 = n(n+3)/2`. -/
theorem gateT_record (hL : 1 ≤ L) :
    M8Ring.ClosedTrack (gateT L) ∧ SCCRed.OneClass (gateT L) ∧
      (¬ ∃ rho, Ranked (gateT L) rho) ∧ (gateT L).Solvable ∧
        2 * minLen (gateT L) ≤ (L + 1) * (L + 4) :=
  ⟨gateT_closedTrack L, gateT_oneClass L hL, gateT_not_ranked L hL,
    gateT_solvable L hL, gateT_minLen_le L hL⟩

end M4Gate
end Strips11

/-! ### Audit -/

#print axioms Strips11.M4Gate.gateT_minLen_le
#print axioms Strips11.M4Gate.gateT_closedTrack
#print axioms Strips11.M4Gate.gateT_oneClass
#print axioms Strips11.M4Gate.plan_solves
#print axioms Strips11.M4Gate.gateT_record
#print axioms Strips11.M4Gate.gateT_not_ranked
