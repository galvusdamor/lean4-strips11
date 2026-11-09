/-
  **THE WRITE PROFILE OF THE CANONICAL TWO-GOAL PLAN, FOR EVERY `n`** (swarm smw96ztbe, m3).

  `M10Tent` isolates the surviving obligation as a per-position write-count bound:
  if every solving plan of `M9.Tail n` writes position `q` at least `tent n q` times
  (BOTH values counted), then `tri (n-1) <= minLen (Tail n)`, i.e. the two-goal law.
  Which `f` can appear there?  This file answers the upper half exactly, for all `n`:

      bw_tailPlan  (hn : 2 <= n) (q : Fin n) :  bw (tailPlan hn) q = tent n q
      tent_attained (hn : 2 <= n) :  exists pi, (Tail hn).Solves pi and forall q, bw pi q = tent n q
      tent_sharp (hn : 2 <= n) (f : Fin n -> Nat)
          (hf : forall pi, (Tail hn).Solves pi -> forall q, f q <= bw pi q) :
          forall q, f q <= tent n q

  So the canonical plan `M9.tailPlan` attains the tent EXACTLY at every position
  simultaneously, and consequently `tent` is the pointwise strongest per-position
  write-count obligation that holds on this family at all: any `f` that every solving
  plan dominates pointwise is dominated by `tent`.  A class hypothesis stated as
  "every solving plan writes `q` at least `f q` times" can therefore never demand more
  of `T n` / `Tail n` than the tent, for any `n`.

  The proof is a direct count of the plan's effects.  Auxiliary results (all for every `n`):
      bw_cons, bw_single, bw_append          -- bw is the number of steps writing `q`
      bw_upChain                             -- `upChain a m` writes `q` iff a < q <= a+m
      bw_dnChain                             -- `dnChain t m` writes `q` iff t+1-m <= q <= t
      bw_roundAj, bw_roundBj, bw_roundBj', bw_roundB0
      bw_stages   : bw (stages hn m) q = min m (min q (n-1-q)) + min m (min q (n-2-q))
      tent_arith  : min q (n-1-q) + min q (n-2-q) + [q <= n-2] = min (2q+1) (2(n-1-q))

  The closed form of the profile is
      bw (tailPlan hn) q = min q (n-1-q) + min q (n-2-q) + [q <= n-2].

  NOT proved here (and not claimed): the per-position LOWER bound, i.e. that no solving
  plan writes `q` fewer than `tent n q` times.  That is the open obligation of `M10Tent`;
  this file shows only that the obligation is sharp, i.e. cannot be strengthened.

  Also in this directory: `TentAttain.lean` machine-checks the same profile equation by
  kernel evaluation at n = 4..20 (an independent check of the statement above), and
  `tent.c` / `tentshort.c` / `pn.c` carry the exhaustive searches (labelled computation).

  Axioms: propext, Classical.choice, Quot.sound (checked at the end).
-/
/-
  THE WRITE PROFILE OF THE CANONICAL TWO-GOAL PLAN (staging file, part 1).

  Counting lemmas for `M10Tent.bw` on the building blocks of `M9.tailPlan`:
  chains (`upChain`, `dnChain`) and rounds.
-/
import Strips11.M10Tent

set_option maxHeartbeats 1000000

namespace Strips11
namespace TentProfile

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count
open Strips11.M9
open Strips11.M10Tent

variable {n : ℕ}

/-! ### `bw` is an additive count of the effect variables -/

@[simp] theorem bw_nil (q : Fin n) : bw ([] : List (Action (Fin n))) q = 0 := rfl

theorem bw_cons (a : Action (Fin n)) (t : List (Action (Fin n))) (q : Fin n) :
    bw (a :: t) q = (if a.eff.var = q then 1 else 0) + bw t q := by
  show ones (a :: t) q + zeros (a :: t) q
      = (if a.eff.var = q then 1 else 0) + (ones t q + zeros t q)
  rw [ones_cons, zeros_cons]
  split_ifs with h1 h2 h3
  all_goals first
    | omega
    | (exfalso; omega)
    | simp_all

theorem bw_single (a : Action (Fin n)) (q : Fin n) :
    bw ([a] : List (Action (Fin n))) q = (if a.eff.var = q then 1 else 0) := by
  rw [bw_cons]
  simp [bw_nil]

theorem bw_append (l₁ l₂ : List (Action (Fin n))) (q : Fin n) :
    bw (l₁ ++ l₂) q = bw l₁ q + bw l₂ q := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, bw_cons, ih]; omega

/-! ### `Fin` bookkeeping -/

theorem fin_eq_iff (a : ℕ) (ha : a < n) (q : Fin n) :
    ((⟨a, ha⟩ : Fin n) = q) ↔ (q.val = a) :=
  ⟨fun h => by rw [← h], fun h => Fin.ext h.symm⟩

theorem ite_fin_eq (a : ℕ) (ha : a < n) (q : Fin n) :
    (if (⟨a, ha⟩ : Fin n) = q then (1 : ℕ) else 0) = (if q.val = a then 1 else 0) := by
  by_cases h : q.val = a
  · rw [if_pos ((fin_eq_iff a ha q).mpr h), if_pos h]
  · rw [if_neg (fun hc => h ((fin_eq_iff a ha q).mp hc)), if_neg h]

/-! ### The `1`-chain -/

theorem upChain_succ (a m : ℕ) (h : a + (m + 1) < n) :
    upChain a (m + 1) h
      = upChain a m (by omega) ++ [up (a + m) (by omega)] := rfl

theorem upChain_effect (a m : ℕ) (h : a + m + 1 < n) :
    (up (a + m) h : Action (Fin n)).eff.var = (⟨a + m + 1, h⟩ : Fin n) := rfl

/-- Position `q` is written exactly once by `upChain a m` iff `a < q ≤ a+m`. -/
theorem bw_upChain (a m : ℕ) (h : a + m < n) (q : Fin n) :
    bw (upChain a m h) q = if a < q.val ∧ q.val ≤ a + m then 1 else 0 := by
  revert h
  induction m with
  | zero =>
      intro h
      rw [show upChain a 0 h = [] from rfl, bw_nil]
      rw [if_neg (by omega)]
  | succ m ih =>
      intro h
      rw [upChain_succ a m h, bw_append, ih (by omega), bw_single, upChain_effect]
      rw [ite_fin_eq (a + m + 1) h q]
      by_cases hp : (a < q.val ∧ q.val ≤ a + m)
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · by_cases hq : q.val = a + m + 1
        · rw [if_neg hp, if_pos hq, if_pos (by omega)]
        · rw [if_neg hp, if_neg hq, if_neg (by omega)]

/-! ### The `0`-chain -/

theorem dnChain_succ (t m : ℕ) (h : t + 1 < n) (hm : m + 1 ≤ t + 1) :
    dnChain t (m + 1) h hm
      = dnChain t m h (by omega) ++ [dn (t - m + 1) (by omega)] := rfl

theorem dnChain_effect (t m : ℕ) (h : t - m + 1 < n) :
    (dn (t - m + 1) h : Action (Fin n)).eff.var = (⟨t - m, by omega⟩ : Fin n) := by
  refine Fin.ext ?_
  show (t - m + 1) - 1 = t - m
  omega

/-- Position `q` is written exactly once by `dnChain t m` iff `t+1-m ≤ q ≤ t`. -/
theorem bw_dnChain (t m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1) (q : Fin n) :
    bw (dnChain t m h hm) q = if t + 1 - m ≤ q.val ∧ q.val ≤ t then 1 else 0 := by
  revert h hm
  induction m with
  | zero =>
      intro h hm
      rw [show dnChain t 0 h hm = [] from rfl, bw_nil]
      rw [if_neg (by omega)]
  | succ m ih =>
      intro h hm
      rw [dnChain_succ t m h hm, bw_append, ih h (by omega), bw_single, dnChain_effect]
      rw [ite_fin_eq (t - m) (by omega) q]
      by_cases hp : (t + 1 - m ≤ q.val ∧ q.val ≤ t)
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · by_cases hq : q.val = t - m
        · rw [if_neg hp, if_pos hq, if_pos (by omega)]
        · rw [if_neg hp, if_neg hq, if_neg (by omega)]

/-! ### The rounds -/

theorem bw_roundAj (hn : 2 ≤ n) (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) (q : Fin n) :
    bw (roundAj j h1 h) q = if j ≤ q.val ∧ q.val ≤ n - 1 - j then 1 else 0 := by
  show bw ((jumpUp j h1 h) :: upChain j (n - 1 - 2 * j) (by omega)) q = _
  rw [bw_cons, bw_upChain]
  have hju : (jumpUp j h1 h : Action (Fin n)).eff.var = (⟨j, by omega⟩ : Fin n) := by
    refine Fin.ext ?_
    show j = j
    rfl
  rw [hju, ite_fin_eq j (by omega) q]
  split_ifs with c1 c2
  all_goals omega

theorem bw_roundBj (hn : 2 ≤ n) (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) (q : Fin n) :
    bw (roundBj j h1 h) q = if j ≤ q.val ∧ q.val ≤ n - 2 - j then 1 else 0 := by
  show bw ((jumpDn j h1 h) :: dnChain (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega)) q = _
  rw [bw_cons, bw_dnChain]
  have hjd : (jumpDn j h1 h : Action (Fin n)).eff.var = (⟨n - 2 - j, by omega⟩ : Fin n) := by
    refine Fin.ext ?_
    show n - 2 - j = n - 2 - j
    rfl
  rw [hjd, ite_fin_eq (n - 2 - j) (by omega) q]
  split_ifs with c1 c2
  all_goals omega

theorem bw_roundBj' (hn : 2 ≤ n) (j : ℕ) (h1 : 1 ≤ j) (q : Fin n) :
    bw (roundBj' j h1) q
      = if 2 * j ≤ n - 2 ∧ j ≤ q.val ∧ q.val ≤ n - 2 - j then 1 else 0 := by
  by_cases h : 2 * j ≤ n - 2
  · rw [roundBj', dif_pos h, bw_roundBj hn j h1 h]
    by_cases c : (j ≤ q.val ∧ q.val ≤ n - 2 - j)
    · rw [if_pos c, if_pos (by tauto)]
    · rw [if_neg c, if_neg (by tauto)]
  · rw [roundBj', dif_neg h]
    simp only [bw_nil]
    rw [if_neg (by tauto)]

theorem bw_roundB0 (hn : 2 ≤ n) (q : Fin n) :
    bw (roundB0 hn) q = if q.val ≤ n - 2 then 1 else 0 := by
  by_cases h3 : 3 ≤ n
  · rw [roundB0, dif_pos h3]
    show bw ((seedDn (n := n) (by omega)) :: dnChain (n - 3) (n - 2) (by omega) (by omega)) q = _
    rw [bw_cons, bw_dnChain]
    have hs : (seedDn (n := n) (by omega) : Action (Fin n)).eff.var
        = (⟨n - 2, by omega⟩ : Fin n) := by
      refine Fin.ext ?_
      show n - 2 = n - 2
      rfl
    rw [hs, ite_fin_eq (n - 2) (by omega) q]
    split_ifs with c1 c2
    all_goals omega
  · rw [roundB0, dif_neg h3, bw_cons]
    simp only [bw_nil, Nat.add_zero]
    have hs : (seedDn (n := n) (by omega) : Action (Fin n)).eff.var
        = (⟨n - 2, by omega⟩ : Fin n) := by
      refine Fin.ext ?_
      show n - 2 = n - 2
      rfl
    rw [hs, ite_fin_eq (n - 2) (by omega) q]
    split_ifs with c1 c2
    all_goals omega

/-! ### Arithmetic helpers -/

theorem min_succ_add (m b : ℕ) : min m b + (if m + 1 ≤ b then 1 else 0) = min (m + 1) b := by
  by_cases h : m + 1 ≤ b
  · rw [if_pos h]
    have h1 : min m b = m := by omega
    have h2 : min (m + 1) b = m + 1 := by omega
    rw [h1, h2]
  · rw [if_neg h]
    have h2 : min (m + 1) b = min m b := by omega
    rw [h2]
    omega

theorem tent_arith_aux (a b : ℕ) :
    min a b + min a (b - 1) + (if 1 ≤ b then 1 else 0) = min (2 * a + 1) (2 * b) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rw [if_neg (by omega)]
    have e3 : min (2 * a + 1) (2 * 0) = 0 := by omega
    rw [e3]
    omega
  · rw [if_pos (by omega)]
    by_cases h : a ≤ b - 1
    · have e1 : min a b = a := by omega
      have e2 : min a (b - 1) = a := by omega
      have e3 : min (2 * a + 1) (2 * b) = 2 * a + 1 := by omega
      rw [e1, e2, e3]
      ring
    · have e1 : min a b = b := by omega
      have e2 : min a (b - 1) = b - 1 := by omega
      have e3 : min (2 * a + 1) (2 * b) = 2 * b := by omega
      rw [e1, e2, e3]
      omega

/-- The tent arithmetic: `min q (n-1-q) + min q (n-2-q) + [q ≤ n-2] = tent n q`. -/
theorem tent_arith (a m : ℕ) (hm : 2 ≤ m) (ha : a < m) :
    min a (m - 1 - a) + min a (m - 2 - a) + (if a ≤ m - 2 then 1 else 0)
      = min (2 * a + 1) (2 * (m - 1 - a)) := by
  have h1 : m - 2 - a = (m - 1 - a) - 1 := by omega
  rw [h1]
  have h2 : (if a ≤ m - 2 then (1 : ℕ) else 0) = (if 1 ≤ m - 1 - a then 1 else 0) := by
    by_cases h : a ≤ m - 2
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [h2]
  exact tent_arith_aux a (m - 1 - a)
/-! ### The stages: the per-position profile of the shrinking rounds -/

theorem bw_stages (hn : 2 ≤ n) (m : ℕ) :
    ∀ (hm : m ≤ (n - 1) / 2) (q : Fin n),
      bw (stages hn m hm) q
        = min m (min q.val (n - 1 - q.val)) + min m (min q.val (n - 2 - q.val)) := by
  induction m with
  | zero =>
      intro hm q
      rw [show stages hn 0 hm = [] from rfl, bw_nil]
      omega
  | succ m ih =>
      intro hm q
      rw [show stages hn (m + 1) hm
            = stages hn m (by omega) ++ roundAj (m + 1) (by omega) (by omega)
              ++ roundBj' (m + 1) (by omega) from rfl]
      rw [bw_append, bw_append, ih (by omega) q,
        bw_roundAj hn (m + 1) (by omega) (by omega) q,
        bw_roundBj' hn (m + 1) (by omega) q]
      have e1 : (if m + 1 ≤ q.val ∧ q.val ≤ n - 1 - (m + 1) then (1 : ℕ) else 0)
          = (if m + 1 ≤ min q.val (n - 1 - q.val) then 1 else 0) := by
        by_cases h : m + 1 ≤ min q.val (n - 1 - q.val)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      have e2 : (if 2 * (m + 1) ≤ n - 2 ∧ m + 1 ≤ q.val ∧ q.val ≤ n - 2 - (m + 1)
            then (1 : ℕ) else 0)
          = (if m + 1 ≤ min q.val (n - 2 - q.val) then 1 else 0) := by
        by_cases h : m + 1 ≤ min q.val (n - 2 - q.val)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      rw [e1, e2, ← min_succ_add m (min q.val (n - 1 - q.val)),
        ← min_succ_add m (min q.val (n - 2 - q.val))]
      omega

/-! ### The profile of the canonical tail plan -/

theorem bw_tailPlan (hn : 2 ≤ n) (q : Fin n) : bw (tailPlan hn) q = tent n q := by
  have hst : tailPlan hn = roundB0 hn ++ stages hn ((n - 1) / 2) (by omega) := rfl
  rw [hst, bw_append, bw_roundB0, bw_stages hn ((n - 1) / 2) (by omega) q]
  have hb : min ((n - 1) / 2) (min q.val (n - 1 - q.val)) = min q.val (n - 1 - q.val) := by
    have h1 : min q.val (n - 1 - q.val) ≤ (n - 1) / 2 := by omega
    omega
  have hc : min ((n - 1) / 2) (min q.val (n - 2 - q.val)) = min q.val (n - 2 - q.val) := by
    have h1 : min q.val (n - 2 - q.val) ≤ min q.val (n - 1 - q.val) := by omega
    have h2 : min q.val (n - 1 - q.val) ≤ (n - 1) / 2 := by omega
    omega
  rw [hb, hc]
  show (if q.val ≤ n - 2 then (1 : ℕ) else 0)
      + (min q.val (n - 1 - q.val) + min q.val (n - 2 - q.val)) = tent n q
  have ht := tent_arith q.val n hn q.isLt
  rw [tent]
  calc (if q.val ≤ n - 2 then (1 : ℕ) else 0)
        + (min q.val (n - 1 - q.val) + min q.val (n - 2 - q.val))
      = min q.val (n - 1 - q.val) + min q.val (n - 2 - q.val)
        + (if q.val ≤ n - 2 then 1 else 0) := by ring
    _ = min (2 * q.val + 1) (2 * (n - 1 - q.val)) := ht

/-- **The tent profile is attained at every position simultaneously, for every `n`.** -/
theorem tent_attained (hn : 2 ≤ n) :
    ∃ π : List (Action (Fin n)), (Tail hn).Solves π ∧ ∀ q : Fin n, bw π q = tent n q :=
  ⟨tailPlan hn, tail_solves hn, bw_tailPlan hn⟩

/-- **The tent is the pointwise strongest per-position obligation that holds on `Tail n`.**
Any function `f` that every solving plan's write counts dominate pointwise is dominated by
`tent`; so no class hypothesis stated as a per-position write-count lower bound can demand
more of this family than the tent does. -/
theorem tent_sharp (hn : 2 ≤ n) (f : Fin n → ℕ)
    (hf : ∀ π : List (Action (Fin n)), (Tail hn).Solves π → ∀ q : Fin n, f q ≤ bw π q) :
    ∀ q : Fin n, f q ≤ tent n q := by
  intro q
  rw [← bw_tailPlan hn q]
  exact hf (tailPlan hn) (tail_solves hn) q

#print axioms Strips11.TentProfile.bw_upChain
#print axioms Strips11.TentProfile.bw_stages
#print axioms Strips11.TentProfile.bw_tailPlan
#print axioms Strips11.TentProfile.tent_attained
#print axioms Strips11.TentProfile.tent_sharp

end TentProfile
end Strips11
