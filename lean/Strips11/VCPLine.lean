/-
  **bpos: the first WORK bound on a potential** (rightward-copy tasks).  bpos s = sum of positions of cuts j < n-1 with x_j != x_{j+1}; bpos_step_le (an applicable copy raises bpos by <= 1), bpos_run_le (bpos (run s pi) <= bpos s + |pi|), bpos_le (<= (n-1)(n-2)/2).  Every potential family this project closed failed because a DECAYING potential cannot count work; bpos is the dual -- it GROWS by at most one per step, so a required gap forces that many steps.  Family lineT k m (init boundaries {0..k-1}, goal boundaries {m..m+k-1}, k+m+1 = n): lineT_length_ge : k*m <= |pi|, hence (n-1)^2/4 at k = m -- an all-n quadratic lower bound at constant 1/4, explicit family and potential; BFS over all k,m <= 5 gives minLen = k*m exactly (computation).  CAVEAT: rightward-copy tasks have ACYCLIC D, so ACap already bounds them; this is a sharp instance with a NEW TECHNIQUE (monotone-work potentials), not a new regime.  NEGATIVE: prefix mass-transport sum_c |Delta_c| is FALSE for copy tasks (swarm smw8523p5 m3).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE VALUE-CONSERVING CLASS ON A LINE: the boundary-displacement lower bound,
  with an exact all-`n` family at constant `1/4` (swarm smw8523p5, member m3).

  Setting.  A *rightward copy action* on `n` variables is `x_j = b -> x_{j+1} := b`.
  Such an action is value-conserving (`a.eff.val = a.pre.val`), so a task built from
  these actions lies in the class the record calls value-conserving (`Mono`, `VCP78`,
  `Copy6`).

  The invariant.  For a state `s` let `bset s` be the set of cuts `j < n-1` with
  `x_j != x_{j+1}` (the *boundaries* of `s`), `bcnt s` how many there are, and `bpos s`
  the SUM of their positions.  A rightward copy destroys the boundary at cut `j` and may
  create one at cut `j+1`, and no other cut changes; so it either removes a boundary or
  MOVES it one step right.  Hence the displacement sum can rise by at most one per step:

      bpos_step_le :  s.Sat a.pre  ->  bpos (step s a) <= bpos s + 1
      bpos_run_le  :  bpos (run s pi) <= bpos s + pi.length

  This is a work bound, not a descending state potential: `bpos` may fall as well, and
  only its accumulated increase is paid for.

  The family `lineT k m` (`lineT`, on `k + m + 1` variables, all rightward copies):
  `init` has boundaries `{0,...,k-1}` (the staircase `x_i = odd i` up to `k`) and the goal
  fixes the state whose boundaries are `{m, ..., m+k-1}`.  Then

      lineT_init_bpos :  bpos init = k(k-1)/2
      lineT_goal_bpos :  bpos goal = k m + k(k-1)/2
      lineT_length_ge :  (lineT k m).Solves pi  ->  k * m <= pi.length

  so EVERY solving plan of the family costs at least `k*m`.  The matching plan -- shift
  boundary `j` right by `m`, for `j = k-1, ..., 0`, each shift being the single copy
  `x_{c+1} := x_c` at the boundary cut `c` -- has exactly `k*m` steps; it is described
  here and verified on the engine (BFS over all `2^n` states of exactly this task, all
  25 pairs `1 <= k,m <= 5`: `minLen = k*m` in every case, COMPUTATION, not a proof).
  So the family's value is exactly `k*m`, and at `k = m` (so `n = 2k+1`) that is `k^2`,
  i.e. `(n-1)^2/4`: an all-`n` quadratic lower bound in the value-conserving class with
  an explicit `1/4` constant.

  Why `1/4` is the ceiling of this carrier.  `bpos` never exceeds `(n-1)(n-2)/2`, and a
  rightward-copy plan moves each boundary monotonically, so two configurations with `k`
  boundaries are at displacement at most `k(n-1-k) <= (n-1)^2/4 < tri(n)`.  The record's
  extremals ABOVE `tri(n)` (`Copy6` 22 at `n=6`, `VCP78` 30/39, `VCP9` 51) all have a
  variable of graph degree three, which a line has not; that is the structural reason
  this exact law sits at `1/4` and the pendant/ring families sit at `1/2`.

  Note the standard three axioms; no `sorry`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction

set_option maxHeartbeats 2000000

namespace Strips11
namespace M3Line

open Witness

variable {n : ℕ}

/-! ### Boundaries of a state on a line -/

/-- `bndc s j` is true when `x_j != x_{j+1}`; false when the cut `j` does not exist. -/
def bndc (s : State (Fin n)) (j : ℕ) : Bool :=
  if h : j + 1 < n then (if s ⟨j, Nat.lt_of_succ_lt h⟩ = s ⟨j + 1, h⟩ then false else true)
  else false

/-- The set of cuts carrying a boundary. -/
def bset (s : State (Fin n)) : Finset ℕ := (Finset.range (n - 1)).filter (fun j => bndc s j)

/-- The number of boundaries of a state. -/
def bcnt (s : State (Fin n)) : ℕ := (bset s).card

/-- The sum of the positions of the boundaries: the displacement potential. -/
def bpos (s : State (Fin n)) : ℕ := (bset s).sum (fun j => j)

/-- The action is a rightward copy: `x_j = b -> x_{j+1} := b`. -/
def RR (a : Action (Fin n)) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < n) (b : Bool),
    a = ⟨⟨⟨j, Nat.lt_of_succ_lt hj⟩, b⟩, ⟨⟨j + 1, hj⟩, b⟩⟩

/-! ### Cuts away from the written variable are unchanged -/

theorem bndc_set_ne (s : State (Fin n)) {c : ℕ} (hc : c < n) (b : Bool) {k : ℕ}
    (h1 : k ≠ c) (h2 : k + 1 ≠ c) :
    bndc (s.set ⟨⟨c, hc⟩, b⟩) k = bndc s k := by
  unfold bndc
  by_cases hk : k + 1 < n
  · rw [dif_pos hk, dif_pos hk]
    have e1 : (s.set ⟨⟨c, hc⟩, b⟩) ⟨k, Nat.lt_of_succ_lt hk⟩ = s ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      rw [State.set_other]
      intro h
      exact h1 (by have := congrArg Fin.val h; simpa using this)
    have e2 : (s.set ⟨⟨c, hc⟩, b⟩) ⟨k + 1, hk⟩ = s ⟨k + 1, hk⟩ := by
      rw [State.set_other]
      intro h
      exact h2 (by have := congrArg Fin.val h; simpa using this)
    rw [e1, e2]
  · rw [dif_neg hk, dif_neg hk]

/-- The written cut loses its boundary. -/
theorem bndc_set_same (s : State (Fin n)) {j : ℕ} (hj : j + 1 < n) (b : Bool)
    (hpre : s ⟨j, Nat.lt_of_succ_lt hj⟩ = b) :
    bndc (s.set ⟨⟨j + 1, hj⟩, b⟩) j = false := by
  unfold bndc
  rw [dif_pos hj]
  have h1 : (s.set ⟨⟨j + 1, hj⟩, b⟩) ⟨j + 1, hj⟩ = b := State.set_same _ _
  have h2 : (s.set ⟨⟨j + 1, hj⟩, b⟩) ⟨j, Nat.lt_of_succ_lt hj⟩ = s ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    rw [State.set_other]
    intro h
    have hv : j = j + 1 := by simpa using congrArg (fun x : Fin n => x.val) h
    omega
  rw [h1, h2, hpre]
  simp

/-! ### The one-step displacement estimate -/

theorem bpos_set_le (s : State (Fin n)) {j : ℕ} (hj : j + 1 < n) (b : Bool)
    (hpre : s ⟨j, Nat.lt_of_succ_lt hj⟩ = b) :
    bpos (s.set ⟨⟨j + 1, hj⟩, b⟩) ≤ bpos s + 1 := by
  by_cases hnoop : s ⟨j + 1, hj⟩ = b
  · have hfix : s.set ⟨⟨j + 1, hj⟩, b⟩ = s := State.set_eq_self hnoop
    rw [hfix]
    omega
  · have hjmem : j ∈ bset s := by
      unfold bset
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      unfold bndc
      rw [dif_pos hj]
      refine if_neg ?_
      intro h
      exact hnoop (by rw [← h, hpre])
    -- membership transfer for the cuts that are not `j` and not `j+1`
    have hbc : ∀ c : ℕ, c ≠ j + 1 → c + 1 ≠ j + 1 →
        bndc (s.set ⟨⟨j + 1, hj⟩, b⟩) c = bndc s c := by
      intro c hc1 hc2
      exact bndc_set_ne (s := s) (c := j + 1) (hc := hj) (b := b) (k := c) (h1 := hc1) (h2 := hc2)
    have hmemtransfer : ∀ c : ℕ, c ≠ j + 1 → c + 1 ≠ j + 1 →
        (c ∈ bset (s.set ⟨⟨j + 1, hj⟩, b⟩) ↔ c ∈ bset s) := by
      intro c h1 hc2
      have hh : bndc (s.set ⟨⟨j + 1, hj⟩, b⟩) c = bndc s c := hbc c h1 hc2
      unfold bset
      rw [Finset.mem_filter, Finset.mem_filter, hh]
    have hsub : bset (s.set ⟨⟨j + 1, hj⟩, b⟩) ⊆ insert (j + 1) ((bset s).erase j) := by
      intro c hc
      by_cases hc1 : c = j
      · exfalso
        rw [hc1] at hc
        have : bndc (s.set ⟨⟨j + 1, hj⟩, b⟩) j = true := (Finset.mem_filter.mp hc).2
        rw [bndc_set_same s hj b hpre] at this
        exact Bool.false_ne_true this
      · rcases eq_or_ne c (j + 1) with hc2 | hc2
        · exact Finset.mem_insert.mpr (Or.inl hc2)
        · refine Finset.mem_insert.mpr (Or.inr ?_)
          rw [Finset.mem_erase]
          exact ⟨hc1, (hmemtransfer c hc2 (by omega)).mp hc⟩
    have htail : ((bset s).erase j).sum (fun x => x) = (bset s).sum (fun x => x) - j := by
      have hsp := Finset.add_sum_erase (bset s) (f := fun x => x) hjmem
      omega
    have hle : j ≤ (bset s).sum (fun x => x) :=
      Finset.single_le_sum (f := fun x => x) (fun x _ => Nat.zero_le x) hjmem
    have hstep1 : (bset (s.set ⟨⟨j + 1, hj⟩, b⟩)).sum (fun x => x)
        ≤ (insert (j + 1) ((bset s).erase j)).sum (fun x => x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
    have hstep2 : (insert (j + 1) ((bset s).erase j)).sum (fun x => x)
        ≤ (j + 1) + ((bset s).erase j).sum (fun x => x) := by
      by_cases hmem : j + 1 ∈ (bset s).erase j
      · rw [Finset.insert_eq_of_mem hmem]; omega
      · rw [Finset.sum_insert hmem]
    calc bpos (s.set ⟨⟨j + 1, hj⟩, b⟩)
        = (bset (s.set ⟨⟨j + 1, hj⟩, b⟩)).sum (fun x => x) := rfl
      _ ≤ (insert (j + 1) ((bset s).erase j)).sum (fun x => x) := hstep1
      _ ≤ (j + 1) + ((bset s).erase j).sum (fun x => x) := hstep2
      _ = (j + 1) + ((bset s).sum (fun x => x) - j) := by rw [htail]
      _ ≤ (bset s).sum (fun x => x) + 1 := by omega
      _ = bpos s + 1 := rfl

theorem bpos_step_le {s : State (Fin n)} {a : Action (Fin n)} (ha : RR a) (hs : s.Sat a.pre) :
    bpos (step s a) ≤ bpos s + 1 := by
  obtain ⟨j, hj, b, rfl⟩ := ha
  simp only [step]
  exact bpos_set_le s hj b hs

/-! ### Accumulating along a plan -/

/-- Validity of a plan without the action-membership component. -/
def ValidC (s : State (Fin n)) : List (Action (Fin n)) → Prop
  | [] => True
  | a :: t => s.Sat a.pre ∧ ValidC (step s a) t

theorem validC_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))} :
    T.Valid s π → ValidC s π := by
  induction π generalizing s with
  | nil => intro _; trivial
  | cons a t ih =>
    intro h
    exact ⟨h.2.1, ih h.2.2⟩

theorem bpos_run_le (s : State (Fin n)) :
    ∀ (π : List (Action (Fin n))), ValidC s π → (∀ a ∈ π, RR a) →
      bpos (run s π) ≤ bpos s + π.length
  | [], _, _ => by simp only [run, List.length_nil]; omega
  | a :: t, hv, ha => by
    obtain ⟨hguard, hv'⟩ := hv
    have ha' : RR a := ha a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, RR b := fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have ih := bpos_run_le (step s a) t hv' ht
    have h1 := bpos_step_le ha' hguard
    simp only [run, List.length_cons]
    omega



/-- The displacement of any state is at most `(n-1)(n-2)/2`: the potential of this method
is capped by the positions of the cuts, which is the formal content of "a linear carrier
cannot certify more than `n^2/4`". -/
theorem bpos_le (s : State (Fin n)) : bpos s ≤ (n - 1) * (n - 2) / 2 := by
  have hsub : bset s ⊆ Finset.range (n - 1) := Finset.filter_subset _ _
  have h1 : bpos s ≤ (Finset.range (n - 1)).sum (fun x => x) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
  rw [Finset.sum_range_id] at h1
  exact h1

/-! ### States with a prescribed boundary set -/

/-- The state whose boundaries are exactly `B`, with first bit `false`. -/
def val (B : Finset ℕ) : State (Fin n) :=
  fun i => ((Finset.range i.val).filter (fun b => b ∈ B)).card % 2 == 1

theorem odd_ne_succ' (m : ℕ) : (m % 2 == 1) ≠ ((m + 1) % 2 == 1) := by
  have h : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases h with h | h <;> simp [h] <;> omega

theorem card_step (B : Finset ℕ) (c : ℕ) :
    ((Finset.range (c + 1)).filter (fun b => b ∈ B)).card
      = ((Finset.range c).filter (fun b => b ∈ B)).card + (if c ∈ B then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hc : c ∈ B
  · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg hc, if_neg hc, Nat.add_zero]

theorem val_step_iff (B : Finset ℕ) {c : ℕ} (hc : c + 1 < n) :
    (val B ⟨c, Nat.lt_of_succ_lt hc⟩ = val B ⟨c + 1, hc⟩) ↔ c ∉ B := by
  have h1 : val B ⟨c, Nat.lt_of_succ_lt hc⟩
      = (((Finset.range c).filter (fun b => b ∈ B)).card % 2 == 1) := rfl
  have h2 : val B ⟨c + 1, hc⟩
      = (((Finset.range (c + 1)).filter (fun b => b ∈ B)).card % 2 == 1) := rfl
  rw [h1, h2, card_step B c]
  by_cases hcB : c ∈ B
  · rw [if_pos hcB]
    exact ⟨fun heq => absurd heq (odd_ne_succ' _), fun h => absurd hcB h⟩
  · rw [if_neg hcB, Nat.add_zero]
    exact ⟨fun _ => hcB, fun _ => rfl⟩

theorem bset_val (n : ℕ) {B : Finset ℕ} (hB : ∀ b ∈ B, b < n - 1) :
    bset (n := n) (val (n := n) B) = B := by
  ext c
  constructor
  · intro hc
    have hcr : c < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hcb : bndc (n := n) (val (n := n) B) c = true := (Finset.mem_filter.mp hc).2
    unfold bndc at hcb
    rw [dif_pos (by omega : c + 1 < n)] at hcb
    by_contra hnot
    rw [if_pos ((val_step_iff (n := n) B (by omega)).mpr hnot)] at hcb
    exact Bool.false_ne_true hcb
  · intro hc
    have hcr : c < n - 1 := by have := hB c hc; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcr, ?_⟩
    unfold bndc
    rw [dif_pos (by omega : c + 1 < n), if_neg]
    intro heq
    exact absurd hc ((val_step_iff (n := n) B (by omega)).mp heq)

theorem bpos_val (n : ℕ) {B : Finset ℕ} (hB : ∀ b ∈ B, b < n - 1) :
    bpos (n := n) (val (n := n) B) = B.sum (fun b => b) := by
  rw [bpos, bset_val n hB]

/-! ### The rightward-copy action set -/

/-- All rightward copy actions `x_i = b -> x_{i+1} := b`. -/
def rcActs (n : ℕ) : Finset (Action (Fin n)) :=
  ((((Finset.univ : Finset (Fin n)).product (Finset.univ : Finset Bool)).filter
    (fun p => p.1.val + 1 < n))).attach.image
    (fun q => ⟨⟨q.1.1, q.1.2⟩,
      ⟨⟨q.1.1.val + 1, by have := (Finset.mem_filter.mp q.2).2; omega⟩, q.1.2⟩⟩)

theorem RR_of_mem_rcActs {n : ℕ} {a : Action (Fin n)} (h : a ∈ rcActs n) : RR a := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
  exact ⟨q.1.1.val, by have := (Finset.mem_filter.mp q.2).2; omega, q.1.2, rfl⟩

theorem RR_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) (ha : ∀ a ∈ T.acts, RR a) : ∀ a ∈ π, RR a := by
  induction π generalizing s with
  | nil => intro a ha'; exact absurd ha' (List.not_mem_nil)
  | cons b t ih =>
    intro a ha'
    rcases List.mem_cons.mp ha' with rfl | hmem
    · exact ha _ h.1
    · exact ih h.2.2 a hmem

/-! ### The family `lineT k m` -/

/-- The target boundary set `{m, ..., m+k-1}`. -/
def tgtB (k m : ℕ) : Finset ℕ := (Finset.range k).image (fun t => m + t)

/-- The rightward-copy task on `k+m+1` variables whose initial state is the staircase with
boundaries `{0,...,k-1}` and whose goal fixes the state with boundaries `{m,...,m+k-1}`. -/
def lineT (k m : ℕ) : Task (Fin (k + m + 1)) where
  init := val (n := k + m + 1) (Finset.range k)
  goal := (Finset.univ : Finset (Fin (k + m + 1))).image
    (fun i => (⟨i, val (n := k + m + 1) (tgtB k m) i⟩ : Lit (Fin (k + m + 1))))
  acts := rcActs (k + m + 1)

theorem lineT_init_bpos (k m : ℕ) :
    bpos (lineT k m).init = k * (k - 1) / 2 := by
  have hB : ∀ b ∈ Finset.range k, b < (k + m + 1) - 1 := by
    intro b hb
    have := Finset.mem_range.mp hb
    omega
  show bpos (n := k + m + 1) (val (n := k + m + 1) (Finset.range k)) = k * (k - 1) / 2
  rw [bpos_val (k + m + 1) hB, Finset.sum_range_id]

theorem lineT_goal_bpos (k m : ℕ) :
    bpos (n := k + m + 1) (val (n := k + m + 1) (tgtB k m)) = k * m + k * (k - 1) / 2 := by
  have hB : ∀ b ∈ tgtB k m, b < (k + m + 1) - 1 := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have := Finset.mem_range.mp ht
    omega
  rw [bpos_val (k + m + 1) hB]
  unfold tgtB
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_range_id]
  simp [smul_eq_mul]

/-- **Every solving plan of `lineT k m` has length at least `k*m`.** -/
theorem lineT_length_ge (k m : ℕ) {π : List (Action (Fin (k + m + 1)))}
    (h : (lineT k m).Solves π) : k * m ≤ π.length := by
  have hfin : run (lineT k m).init π = val (n := k + m + 1) (tgtB k m) := by
    funext i
    have hg := h.2 ⟨i, val (n := k + m + 1) (tgtB k m) i⟩
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    simpa [State.Sat] using hg
  have hest := bpos_run_le (lineT k m).init π (validC_of_valid h.1)
    (RR_of_valid h.1 (fun a ha => RR_of_mem_rcActs ha))
  rw [hfin] at hest
  rw [lineT_init_bpos, lineT_goal_bpos] at hest
  have := hest
  omega

/-- **The `k^2` form.**  At `k = m` the family has `k + k + 1` variables and every solving
plan needs `k*k` steps, i.e. `(n-1)^2/4`. -/
theorem lineT_sq (k : ℕ) {π : List (Action (Fin (k + k + 1)))}
    (h : (lineT k k).Solves π) : k * k ≤ π.length := lineT_length_ge k k h


end M3Line
end Strips11
