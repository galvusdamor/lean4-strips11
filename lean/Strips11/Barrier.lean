/-
  THE BARRIER, AND A DEFECT IN `Provenance.Shaped` (swarm smw7y6qhk m4; addendum 188).

  DEFECT: `Provenance.Shaped` omits the jump side conditions and therefore admits the phantom
  action `jumpUp (n-1)`.  `Shaped2` redoes the membership induction with `2*eff <= n-1` and
  `n-2 <= 2*eff`, yielding `zero_write_guard2` and `last_one_only`.  Confirmed independently by two
  other members (a counterexample from 111000 at n = 6 exists for Shaped alone).  Use Shaped2.

  THE BARRIER: every state reachable from 0^n with x(n-1) = false is a 1-prefix (reach_pre, step_pre);
  no prefix state satisfies the goal (goal_last); hence EVERY solving plan passes through all-ones and
  its first phase is a walk on the prefix chain, cost >= n.  Consequences: zeros_last (the target's
  G(n-1) = 0 conjunct), sum_ones_ge, and minLen_ge_self : n <= minLen (T n) -- raising the lower bound
  from n/2+1 to n, i.e. the constant from 1/2 to 1.

  Reduces the target to ONE distance: every plan costs n + d(1^n, goal), and d(1^n, goal) = tri(n-1)
  (computed, n = 3..13).  Proving `d(1^n, goal) >= tri(n-1)` would close the two-goal law.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE ALL-ONES BARRIER FOR THE TWO-GOAL FAMILY (swarm smw7y6qhk, member m4).

  `Shaped2`: the six action shapes of `TwoGoalAll.T n` WITH the jump side conditions
  (`2 * j <= n - 1` for `jumpUp j`, and `n - 2 <= 2 * eff` for `jumpDn j`) that
  `Provenance.Shaped` leaves out.  Without them the relaxation admits the non-existent
  action `jumpUp (n-1)` -- guard at position 1, effect at `x (n-1)` -- which is exactly
  the shape that would refute the barrier below, so the side conditions are load-bearing.

  Main results.
    last_one_only  : the only 1-write of the last variable has guard `x (n-2) = 1`
    last_no_zero   : no action writes the last variable to `false`
    Pre            : `s` is `true` on `[0,k)` and `false` above
    step_pre       : from a prefix state every step lands in a prefix state or in all-ones
    reach_pre      : a reachable state with `x (n-1) = false` IS a prefix state
    first_all_ones : every plan reaching `x (n-1) = true` passes through all-ones
    goal_last      : no prefix state satisfies the goal, so EVERY solving plan passes
                     through all-ones
    zeros_last     : `G (n-1) = 0` (no plan ever writes the last variable to `0`)
    sum_ones_ge    : `n <= sum_i ones pi i`
    minLen_ge_self : `n <= minLen (T n)`

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Provenance

set_option maxHeartbeats 2000000

namespace Strips11
namespace M4B

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-! ### 1. The six shapes, with the jump side conditions -/

/-- The six action shapes of the family, stated on the literals only, with the side
conditions of `jumpUp` (`2 * eff <= n - 1`) and `jumpDn` (`n - 2 <= 2 * eff`). -/
def Shaped2 (a : Action (Fin n)) : Prop :=
  (a.pre.var = a.eff.var ∧ a.pre.val = false ∧ a.eff.val = true ∧ a.eff.var.val = 0) ∨
  (a.pre.var = a.eff.var ∧ a.pre.val = true ∧ a.eff.val = false ∧ a.eff.var.val = n - 2) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val = a.pre.var.val + 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.eff.var.val + 1 = a.pre.var.val) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.pre.var.val + a.eff.var.val = n ∧
    2 * a.eff.var.val ≤ n - 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.pre.var.val + a.eff.var.val + 3 = n ∧
    n - 2 ≤ 2 * a.eff.var.val)

theorem shaped2_up {i : ℕ} (h : i + 1 < n) : Shaped2 (up (n := n) i h) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem shaped2_dn {i : ℕ} (h : i < n) (h1 : 1 ≤ i) : Shaped2 (dn (n := n) i h) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)))
  show i - 1 + 1 = i
  omega

theorem shaped2_seedUp {h : 0 < n} : Shaped2 (seedUp (n := n) h) :=
  Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem shaped2_seedDn {h : 1 < n} : Shaped2 (seedDn (n := n) h) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

theorem shaped2_jumpUp {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    Shaped2 (jumpUp (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))))
  · show n - j + j = n
    omega
  · show 2 * j ≤ n - 1
    exact h2

theorem shaped2_jumpDn {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    Shaped2 (jumpDn (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))))
  · show j - 1 + (n - 2 - j) + 3 = n
    omega
  · show n - 2 ≤ 2 * (n - 2 - j)
    omega

/-- Every action of the list has one of the six shapes. -/
def AllShaped2 (L : List (Action (Fin n))) : Prop := ∀ a ∈ L, Shaped2 a

theorem allShaped2_upChain {a m : ℕ} (h : a + m < n) : AllShaped2 (n := n) (upChain a m h) := by
  induction m with
  | zero => intro x hx; simp [upChain] at hx
  | succ m ih =>
      intro x hx
      rw [upChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shaped2_up (by omega)

theorem allShaped2_dnChain {t m : ℕ} (h : t + 1 < n) (hm : m ≤ t + 1) :
    AllShaped2 (n := n) (dnChain t m h hm) := by
  induction m with
  | zero => intro x hx; simp [dnChain] at hx
  | succ m ih =>
      intro x hx
      rw [dnChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shaped2_dn (by omega) (by omega)

theorem allShaped2_roundA0 (hn : 2 ≤ n) : AllShaped2 (n := n) (roundA0 hn) := by
  intro a ha
  rw [roundA0] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_seedUp
  · exact allShaped2_upChain (by omega) a ha

theorem allShaped2_roundB0 (hn : 2 ≤ n) : AllShaped2 (n := n) (roundB0 hn) := by
  intro a ha
  rw [roundB0] at ha
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact shaped2_seedDn
    · exact allShaped2_dnChain (by omega) (by omega) a ha
  · rw [dif_neg h3] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact shaped2_seedDn
    · simp at ha

theorem allShaped2_roundAj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    AllShaped2 (n := n) (roundAj j h1 h) := by
  intro a ha
  rw [roundAj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_jumpUp h1 h
  · exact allShaped2_upChain (by omega) a ha

theorem allShaped2_roundBj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    AllShaped2 (n := n) (roundBj j h1 h) := by
  intro a ha
  rw [roundBj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_jumpDn h1 h
  · exact allShaped2_dnChain (by omega) (by omega) a ha

theorem allShaped2_roundBj' {j : ℕ} (h1 : 1 ≤ j) : AllShaped2 (n := n) (roundBj' j h1) := by
  intro a ha
  rw [roundBj'] at ha
  split at ha
  · exact allShaped2_roundBj h1 ‹2 * j ≤ n - 2› a ha
  · simp at ha

theorem allShaped2_stages (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), AllShaped2 (n := n) (stages hn m hm) := by
  intro m
  induction m with
  | zero => intro hm a ha; rw [stages] at ha; simp at ha
  | succ m ih =>
      intro hm a ha
      rw [stages] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact ih (by omega) a ha
        · exact allShaped2_roundAj (by omega) (by omega) a ha
      · exact allShaped2_roundBj' (by omega) a ha

theorem allShaped2_plan (hn : 2 ≤ n) : AllShaped2 (n := n) (plan hn) := by
  intro a ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact allShaped2_roundA0 hn a ha
    · exact allShaped2_roundB0 hn a ha
  · exact allShaped2_stages hn _ _ a ha

theorem shaped2_of_mem_acts (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts) :
    Shaped2 a := by
  rw [show (T hn).acts = (plan hn).toFinset from rfl, List.mem_toFinset] at ha
  exact allShaped2_plan hn a ha

/-! ### 2. Sharper guards -/

/-- A 0-write of `x t` with `t <= n-3` is guarded by `x (t+1) = 0`, or by
`x (n-3-t) = 0` together with the side condition `n-2 <= 2t` of `jumpDn`. -/
theorem zero_write_guard2 (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hb : a.eff.val = false) (ht : a.eff.var.val ≤ n - 3) :
    (a.pre.val = false ∧ a.pre.var.val = a.eff.var.val + 1) ∨
      (a.pre.val = false ∧ a.pre.var.val = n - 3 - a.eff.var.val ∧
        n - 2 ≤ 2 * a.eff.var.val) := by
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨_, _, he, _⟩ | ⟨_, _, _, hz⟩ | ⟨_, he, _⟩ | h | ⟨_, he, _⟩ | h
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · exact Or.inl ⟨h.1, by omega⟩
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · refine Or.inr ⟨h.1, by omega, h.2.2.2⟩

/-- The only 1-write of the last variable has guard `x (n-2) = 1`. -/
theorem last_one_only (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hb : a.eff.val = true) (hl : a.eff.var.val = n - 1) :
    a.pre.val = true ∧ a.pre.var.val = n - 2 := by
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨_, _, _, hz⟩ | ⟨_, _, he, _⟩ | h | ⟨_, he, _⟩ | h | ⟨_, he, _⟩
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · exact ⟨h.1, by omega⟩
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)

/-- No action of the family writes the last variable to `false`. -/
theorem last_no_zero (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hb : a.eff.val = false) : a.eff.var.val ≠ n - 1 := by
  intro hl
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨_, _, he, _⟩ | ⟨_, _, _, hz⟩ | ⟨_, he, _⟩ | h | ⟨_, he, _⟩ | h
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega

/-- The last variable. -/
def lastVar (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-! ### 3. Prefix states and the barrier -/

/-- `Pre k s`: `s` is `true` on the prefix `[0,k)` and `false` above it. -/
def Pre (k : ℕ) (s : State (Fin n)) : Prop := ∀ i : Fin n, (s i = true ↔ i.val < k)

theorem pre_init : Pre (n := n) 0 (fun _ => false) := by
  intro i
  constructor
  · intro h; exact absurd h (by simp)
  · intro h; omega

theorem pre_step_true_lt {k : ℕ} {s : State (Fin n)} (hs : Pre k s) {a : Action (Fin n)}
    (hb : a.eff.val = true) (ht : a.eff.var.val < k) : Pre k (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = true ↔ i.val < k
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    exact ⟨fun _ => ht, fun _ => rfl⟩
  · rw [if_neg hi]; exact hs i

theorem pre_step_true_eq {k : ℕ} {s : State (Fin n)} (hs : Pre k s) {a : Action (Fin n)}
    (hb : a.eff.val = true) (ht : a.eff.var.val = k) : Pre (k + 1) (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = true ↔ i.val < k + 1
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb, ht]
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [if_neg hi, hs i]
    have hne : i.val ≠ k := by intro hc; exact hi (Fin.ext (by rw [hc, ht]))
    omega

theorem pre_step_false_ge {k : ℕ} {s : State (Fin n)} (hs : Pre k s) {a : Action (Fin n)}
    (hb : a.eff.val = false) (ht : k ≤ a.eff.var.val) : Pre k (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = true ↔ i.val < k
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (by omega)⟩
  · rw [if_neg hi]; exact hs i

theorem pre_step_false_eq {k : ℕ} {s : State (Fin n)} (hs : Pre k s) {a : Action (Fin n)}
    (hb : a.eff.val = false) (ht : a.eff.var.val + 1 = k) : Pre (k - 1) (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = true ↔ i.val < k - 1
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    exact ⟨fun h => absurd h (by simp), fun h => by omega⟩
  · rw [if_neg hi, hs i]
    have hne : i.val ≠ k - 1 := by intro hc; exact hi (Fin.ext (by omega))
    omega

/-- **The barrier step**: from a prefix state, a valid step lands in a prefix state, or
in the all-ones state. -/
theorem step_pre (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n - 1) {s : State (Fin n)} (hs : Pre k s)
    {a : Action (Fin n)} (ha : a ∈ (T hn).acts) (hsat : s.Sat a.pre) :
    (∃ k', k' ≤ n - 1 ∧ Pre k' (step s a)) ∨ (∀ i, step s a i = true) := by
  have hs2 := shaped2_of_mem_acts hn ha
  have hsatv : s a.pre.var = a.pre.val := hsat
  rcases hs2 with ⟨hv, hp, hb, hz⟩ | ⟨hv, hp, hb, hz⟩ | ⟨hp, hb, hvv⟩ |
    ⟨hp, hb, hvv⟩ | ⟨hp, hb, hsum, hside⟩ | ⟨hp, hb, hsum, hside⟩
  · -- seedUp: `x 0 := 1`, so `k = 0` and the result is the prefix of length `1`
    rw [hp] at hsatv
    have hsv : s a.eff.var = false := by rw [← hv]; exact hsatv
    have hk0 : k = 0 := by
      have hnot : ¬ (a.eff.var.val < k) := by
        intro hlt
        have h2 := (hs a.eff.var).mpr hlt
        rw [hsv] at h2
        exact Bool.noConfusion h2
      omega
    subst hk0
    exact Or.inl ⟨1, by omega, pre_step_true_eq hs hb hz⟩
  · -- seedDn: `x (n-2) := 0`; from a prefix state this needs `k = n-1`
    rw [hp] at hsatv
    have hsv : s a.eff.var = true := by rw [← hv]; exact hsatv
    have hlt := (hs a.eff.var).mp hsv
    have hkn : k = n - 1 := by omega
    subst hkn
    have h2 := pre_step_false_eq (k := n - 1) hs hb (a := a) (by omega)
    rw [show n - 1 - 1 = n - 2 from by omega] at h2
    exact Or.inl ⟨n - 2, by omega, h2⟩
  · -- up: `x (pre+1) := 1`, and the guard says `eff <= k`
    rw [hp] at hsatv
    have hlt := (hs a.pre.var).mp hsatv
    by_cases hlast : a.eff.var.val = n - 1
    · refine Or.inr ?_
      intro i
      show (if i = a.eff.var then a.eff.val else s i) = true
      by_cases hi : i = a.eff.var
      · subst hi; rw [if_pos rfl, hb]
      · rw [if_neg hi]
        exact (hs i).mpr (by
          have hne : i.val ≠ n - 1 := by intro hc; exact hi (Fin.ext (by omega))
          omega)
    · rcases lt_or_eq_of_le (show a.eff.var.val ≤ k by omega) with hvk | hvk
      · exact Or.inl ⟨k, hk, pre_step_true_lt hs hb hvk⟩
      · exact Or.inl ⟨k + 1, by omega, pre_step_true_eq hs hb hvk⟩
  · -- dn: `x (pre-1) := 0`, and the guard says `eff + 1 >= k`
    rw [hp] at hsatv
    have hge : k ≤ a.pre.var.val := by
      by_contra hc
      have h2 := (hs a.pre.var).mpr (by omega)
      rw [hsatv] at h2
      exact Bool.noConfusion h2
    by_cases hvk : a.eff.var.val < k
    · exact Or.inl ⟨k - 1, by omega, pre_step_false_eq hs hb (by omega)⟩
    · exact Or.inl ⟨k, hk, pre_step_false_ge hs hb (by omega)⟩
  · -- jumpUp: `x eff := 1` with `2 eff <= n-1`, so `eff < k` and nothing changes
    rw [hp] at hsatv
    have hlt := (hs a.pre.var).mp hsatv
    have hvk : a.eff.var.val < k := by omega
    exact Or.inl ⟨k, hk, pre_step_true_lt hs hb hvk⟩
  · -- jumpDn: `x eff := 0` with `n - 2 <= 2 eff`, so `eff >= k - 1`
    rw [hp] at hsatv
    have hge : k ≤ a.pre.var.val := by
      by_contra hc
      have h2 := (hs a.pre.var).mpr (by omega)
      rw [hsatv] at h2
      exact Bool.noConfusion h2
    have hkey : k ≤ n - 2 - a.eff.var.val := by omega
    by_cases hvk : a.eff.var.val < k
    · exact Or.inl ⟨k - 1, by omega, pre_step_false_eq hs hb (by omega)⟩
    · exact Or.inl ⟨k, hk, pre_step_false_ge hs hb (by omega)⟩

/-! ### 4. Consequences -/

/-- `1` at the last variable is preserved by every step. -/
theorem last_stable (hn : 2 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)), (T hn).Valid s π → s (lastVar hn) = true →
      (run s π) (lastVar hn) = true := by
  induction π with
  | nil => intro s _ h; exact h
  | cons a t ih =>
      intro s hv h
      obtain ⟨ha, hsat, hv'⟩ := hv
      have hstep : step s a (lastVar hn) = true := by
        by_cases hvar : a.eff.var = lastVar hn
        · rw [step_of_eq s a hvar.symm]
          by_cases hval : a.eff.val = true
          · exact hval
          · have hf : a.eff.val = false := by cases h2 : a.eff.val <;> simp_all
            exact absurd hvar (fun hc => last_no_zero hn ha hf (by rw [hc]; rfl))
        · rw [step_of_ne s a (Ne.symm hvar)]; exact h
      exact ih (step s a) hv' hstep

/-- **The barrier**: a reachable state with the last variable `false` is a prefix state. -/
theorem reach_pre (hn : 2 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (k : ℕ), k ≤ n - 1 → Pre k s → (T hn).Valid s π →
      (run s π) (lastVar hn) = false → ∃ k', k' ≤ n - 1 ∧ Pre k' (run s π) := by
  induction π with
  | nil => intro s k hk hs _ _; exact ⟨k, hk, hs⟩
  | cons a t ih =>
      intro s k hk hs hv h
      obtain ⟨ha, hsat, hv'⟩ := hv
      rcases step_pre hn hk hs ha hsat with ⟨k', hk', hs'⟩ | hall
      · exact ih (step s a) k' hk' hs' hv' h
      · have h2 := last_stable hn t (step s a) hv' (hall (lastVar hn))
        have h3 : run (step s a) t (lastVar hn) = false := h
        rw [h2] at h3
        exact Bool.noConfusion h3

/-- **Every plan reaching the last variable passes through the all-ones state.** -/
theorem first_all_ones (hn : 2 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (k : ℕ), k ≤ n - 1 → Pre k s → (T hn).Valid s π →
      (run s π) (lastVar hn) = true →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ ∀ i, run s π₁ i = true := by
  induction π with
  | nil =>
      intro s k hk hs _ h
      rw [show (run s []) = s from rfl] at h
      have h2 := (hs (lastVar hn)).mp h
      have hv : (lastVar hn).val = n - 1 := rfl
      omega
  | cons a t ih =>
      intro s k hk hs hv h
      obtain ⟨ha, hsat, hv'⟩ := hv
      rcases step_pre hn hk hs ha hsat with ⟨k', hk', hs'⟩ | hall
      · obtain ⟨π₁, π₂, heq, hone⟩ := ih (step s a) k' hk' hs' hv' h
        exact ⟨a :: π₁, π₂, by rw [heq]; rfl, fun i => hone i⟩
      · exact ⟨[a], t, rfl, fun i => hall i⟩

/-- No prefix state satisfies the goal of `T n`. -/
theorem goal_last (hn : 2 ≤ n) {π : List (Action (Fin n))} (hsol : (T hn).Solves π) :
    (run (fun _ => false) π) (lastVar hn) = true := by
  obtain ⟨hv, hgoal⟩ := hsol
  by_contra h
  have hfalse : (run (fun _ => false) π) (lastVar hn) = false := by simpa using h
  obtain ⟨k', hk', hpre⟩ :=
    reach_pre hn π (fun _ => false) 0 (by omega) pre_init hv hfalse
  have h1mem : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ goalF hn
    simp [TwoGoalAll.goalF]
  have h2mem : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ goalF hn
    simp [TwoGoalAll.goalF]
  have h1 : (run (fun _ => false) π) ⟨n / 2 - 1, by omega⟩ = false := hgoal _ h1mem
  have h2 : (run (fun _ => false) π) ⟨n / 2, by omega⟩ = true := hgoal _ h2mem
  have h2' : (⟨n / 2, by omega⟩ : Fin n).val < k' := (hpre _).mp h2
  have h1' : ¬ ((⟨n / 2 - 1, by omega⟩ : Fin n).val < k') := by
    intro hlt
    have h3 := (hpre _).mpr hlt
    rw [h1] at h3
    exact Bool.noConfusion h3
  simp only at h2' h1'
  omega

/-- **`G (n-1) = 0`**: no plan ever writes the last variable to `false`. -/
theorem zeros_last (hn : 2 ≤ n) (π : List (Action (Fin n)))
    (hmem : ∀ a ∈ π, a ∈ (T hn).acts) : M6Count.zeros π (lastVar hn) = 0 := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      have ha : a ∈ (T hn).acts := hmem a (List.mem_cons_self ..)
      have htl : ∀ b ∈ t, b ∈ (T hn).acts := fun b hbm => hmem b (List.mem_cons_of_mem _ hbm)
      have h0 : (if a.eff.var = lastVar hn ∧ a.eff.val = false then (1 : ℕ) else 0) = 0 := by
        by_cases hb : a.eff.val = false
        · exact if_neg (fun hh => last_no_zero hn ha hb (by rw [hh.1]; rfl))
        · exact if_neg (fun hh => hb hh.2)
      rw [M6Count.zeros_cons, h0, Nat.zero_add]
      exact ih htl

/-! ### 5. Write counting -/

/-- `ones` splits over concatenation. -/
theorem ones_append (π₁ π₂ : List (Action (Fin n))) (i : Fin n) :
    M6Count.ones (π₁ ++ π₂) i = M6Count.ones π₁ i + M6Count.ones π₂ i := by
  induction π₁ with
  | nil => exact (Nat.zero_add (M6Count.ones π₂ i)).symm
  | cons a t ih => simp only [List.cons_append, M6Count.ones_cons, ih]; omega

/-- A position that is `false` and becomes `true` has been written to `1` at least once. -/
theorem ones_pos_of_run_true (hn : 2 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (i : Fin n), (T hn).Valid s π → s i = false →
      (run s π) i = true → 1 ≤ M6Count.ones π i := by
  induction π with
  | nil =>
      intro s i _ hs hr
      rw [show (run s []) = s from rfl] at hr
      rw [hs] at hr
      exact Bool.noConfusion hr
  | cons a t ih =>
      intro s i hv hs hr
      obtain ⟨ha, hsat, hv'⟩ := hv
      by_cases hvar : a.eff.var = i
      · by_cases hval : a.eff.val = true
        · rw [M6Count.ones_cons, if_pos ⟨hvar, hval⟩]; omega
        · have hval' : a.eff.val = false := by cases h2 : a.eff.val <;> simp_all
          have hsi : step s a i = false := by rw [step_of_eq s a hvar.symm]; exact hval'
          have hr' : run (step s a) t i = true := hr
          have h3 := ih (step s a) i hv' hsi hr'
          rw [M6Count.ones_cons, if_neg (fun hh => Bool.noConfusion (hval'.symm.trans hh.2))]
          omega
      · have hsi : step s a i = false := by
          rw [step_of_ne s a (Ne.symm hvar)]; exact hs
        have hr' : run (step s a) t i = true := hr
        have h3 := ih (step s a) i hv' hsi hr'
        rw [M6Count.ones_cons, if_neg (fun hh => hvar hh.1)]
        omega

/-- Every solving plan passes through the all-ones state. -/
theorem exists_all_ones (hn : 2 ≤ n) {π : List (Action (Fin n))} (hsol : (T hn).Solves π) :
    ∃ π₁ π₂, π = π₁ ++ π₂ ∧ ∀ i, run (fun _ => false) π₁ i = true :=
  first_all_ones hn π (fun _ => false) 0 (by omega) pre_init hsol.1 (goal_last hn hsol)

theorem valid_append_left (hn : 2 ≤ n) :
    ∀ {π₁ π₂ : List (Action (Fin n))} {s : State (Fin n)},
      (T hn).Valid s (π₁ ++ π₂) → (T hn).Valid s π₁ := by
  intro π₁
  induction π₁ with
  | nil => intro π₂ s _; exact trivial
  | cons a t ih =>
      intro π₂ s hv
      rw [List.cons_append] at hv
      obtain ⟨ha, hsat, hv'⟩ := hv
      exact ⟨ha, hsat, ih hv'⟩

/-- **`n <= sum_i ones pi i`**: every variable is written to `1` at least once. -/
theorem sum_ones_ge (hn : 2 ≤ n) {π : List (Action (Fin n))} (hsol : (T hn).Solves π) :
    n ≤ ∑ i : Fin n, M6Count.ones π i := by
  obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones hn hsol
  have hval : (T hn).Valid (fun _ => false) π₁ := by
    rw [heq] at hsol
    exact valid_append_left hn hsol.1
  have h1 : ∀ i : Fin n, 1 ≤ M6Count.ones π i := by
    intro i
    rw [heq, ones_append]
    have h2 : 1 ≤ M6Count.ones π₁ i :=
      ones_pos_of_run_true hn π₁ (fun _ => false) i hval rfl (hone i)
    omega
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, M6Count.ones π i := Finset.sum_le_sum (fun i _ => h1 i)

/-- **`n <= minLen (T n)`**, improving the recorded `n/2 + 1 <= minLen (T n)`. -/
theorem minLen_ge_self (hn : 2 ≤ n) : n ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h1 := sum_ones_ge hn hsol
  have h2 : (∑ i : Fin n, M6Count.ones π i) ≤ π.length := by
    calc (∑ i : Fin n, M6Count.ones π i)
        ≤ ∑ i : Fin n, (M6Count.ones π i + M6Count.zeros π i) :=
          Finset.sum_le_sum (fun i _ => Nat.le_add_right _ _)
      _ = π.length := M6Count.sum_counts π
  omega

#print axioms Strips11.M4B.step_pre
#print axioms Strips11.M4B.reach_pre
#print axioms Strips11.M4B.first_all_ones
#print axioms Strips11.M4B.goal_last
#print axioms Strips11.M4B.zeros_last
#print axioms Strips11.M4B.sum_ones_ge
#print axioms Strips11.M4B.minLen_ge_self

end M4B
end Strips11
