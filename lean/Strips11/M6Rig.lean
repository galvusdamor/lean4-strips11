/-
  A FORCED ACTION, AND THE ENDPOINT COUNTS (swarm smw7y6qhk m6; addendum 189).

  top_write_forced : every solving plan of T n contains up (n-2), writing x(n-1) to 1 -- and this is NOT
  implied by the goal.  A FORCED ACTION rather than a forced count, the first statement of that kind in
  this project, and exactly what a counts proof needs at its top end.  Mechanism: without up(n-2) every
  state of the run is 1^k 0^(n-k) with k <= n-1, a class CLOSED under the other five action shapes, while
  a goal state lies outside it.
  ones_last_ge_one : 1 <= ones pi (n-1), usable directly in TwoGoalCount.minLen_ge_of_counts.
  minLen_ge_n : n <= minLen (T n) -- superseded as a bound by TwoGoalPrefix (n+1), but reached
  independently, which is why the bracket n <= minLen is trusted.
  CShaped keeps the numeric jump constraints (eff.var < pre.var, pre.var < eff.var) that Provenance.Shaped
  drops -- the fourth independent confirmation of that defect.
  COMPUTATION: verify.c, exact 0-1 BFS, minima over ALL solving plans at n <= 19 (record was 12):
  minLen = tri(n) and the per-position minima equal the conjectured F, G exactly.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  RIGIDITY OF THE TWO-GOAL FAMILY: THE TOP VARIABLE IS ALWAYS WRITTEN TO `1`
  (swarm smw7y6qhk, member m6).

  For every `n >= 3` and every plan that solves `TwoGoalAll.T n`, the action `up (n-2)`
  occurs in the plan: the last variable `x (n-1)` is written to `true` at least once.

      top_write_forced :  (T n).Solves π ->  exists a in π, IsTopWrite a
      ones_last_ge_one :  1 <= M6Count.ones π ⟨n-1⟩

  WHY IT IS NOT OBVIOUS: the goal literals of `T n` sit at `n/2 - 1` and `n/2`, so nothing in
  the goal mentions `x (n-1)`, and `up (n-2)` is the ONLY action that writes `x (n-1)`.  The
  proof is an invariant: if `up (n-2)` never occurs then every state of the run is of the prefix
  form `1^k 0^(n-k)` with `k <= n-1`, a class that is closed under the other *five* action shapes
  (the two jump shapes need the numeric constraints `eff.var < pre.var` resp. `pre.var < eff.var`,
  which is why `CShaped` carries them and `M3P.Shaped` does not).  A goal state has a `0`
  immediately left of a `1`, so it is not of the prefix form.

  The consequence recorded here is one per-variable count lower bound of
  `TwoGoalCount.minLen_ge_of_counts`: `x (n-1)` gets at least one `1`-write in every solving plan.
  The same invariant also rules out any plan in which the `1`-chain stops below the top, which is
  the mechanism that forces the whole `1`-sweep in `TwoGoalAll.plan`.

  Computation (not proved here, exhaustive DP over the `2^n` states, `n <= 19`): deleting
  `up (n-2)` leaves exactly the `n+1` prefix states reachable, for every `n`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Provenance

set_option maxHeartbeats 2000000

namespace Strips11
namespace M6Rig

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-! ### 1  Action shapes, with the jump constraints that `M3P.Shaped` omits -/

/-- The six action shapes of the family, the two jump shapes carrying the extra constraint that
the guard variable sits strictly on the far side of the written variable. -/
def CShaped (a : Action (Fin n)) : Prop :=
  (a.pre.var = a.eff.var ∧ a.pre.val = false ∧ a.eff.val = true ∧ a.eff.var.val = 0) ∨
  (a.pre.var = a.eff.var ∧ a.pre.val = true ∧ a.eff.val = false ∧ a.eff.var.val = n - 2) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val = a.pre.var.val + 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.eff.var.val + 1 = a.pre.var.val) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.pre.var.val + a.eff.var.val = n ∧
    a.eff.var.val < a.pre.var.val) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.pre.var.val + a.eff.var.val + 3 = n ∧
    a.pre.var.val < a.eff.var.val)

theorem cshaped_up {i : ℕ} (h : i + 1 < n) : CShaped (up (n := n) i h) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem cshaped_dn {i : ℕ} (h : i < n) (h1 : 1 ≤ i) : CShaped (dn (n := n) i h) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)))
  show (i - 1) + 1 = i
  omega

theorem cshaped_seedUp {h : 0 < n} : CShaped (seedUp (n := n) h) :=
  Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem cshaped_seedDn {h : 1 < n} : CShaped (seedDn (n := n) h) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

theorem cshaped_jumpUp {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    CShaped (jumpUp (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))))
  · show n - j + j = n
    omega
  · show j < n - j
    omega

theorem cshaped_jumpDn {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    CShaped (jumpDn (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))))
  · show j - 1 + (n - 2 - j) + 3 = n
    omega
  · show j - 1 < n - 2 - j
    omega

/-! ### 2  Every action of the plan has one of the six shapes -/

theorem cshaped_upChain {a m : ℕ} (h : a + m < n) :
    ∀ x ∈ upChain (n := n) a m h, CShaped x := by
  induction m with
  | zero => intro x hx; simp [upChain] at hx
  | succ m ih =>
      intro x hx
      rw [upChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact cshaped_up (by omega)

theorem cshaped_dnChain {t m : ℕ} (h : t + 1 < n) (hm : m ≤ t + 1) :
    ∀ x ∈ dnChain (n := n) t m h hm, CShaped x := by
  induction m with
  | zero => intro x hx; simp [dnChain] at hx
  | succ m ih =>
      intro x hx
      rw [dnChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact cshaped_dn (by omega) (by omega)

theorem cshaped_roundA0 (hn : 2 ≤ n) : ∀ a ∈ roundA0 (n := n) hn, CShaped a := by
  intro a ha
  rw [roundA0] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact cshaped_seedUp
  · exact cshaped_upChain (by omega) a ha

theorem cshaped_roundB0 (hn : 2 ≤ n) (h3 : 3 ≤ n) : ∀ a ∈ roundB0 (n := n) hn, CShaped a := by
  intro a ha
  rw [roundB0, dif_pos h3] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact cshaped_seedDn
  · exact cshaped_dnChain (by omega) (by omega) a ha

theorem cshaped_roundAj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    ∀ a ∈ roundAj (n := n) j h1 h, CShaped a := by
  intro a ha
  rw [roundAj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact cshaped_jumpUp h1 h
  · exact cshaped_upChain (by omega) a ha

theorem cshaped_roundBj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    ∀ a ∈ roundBj (n := n) j h1 h, CShaped a := by
  intro a ha
  rw [roundBj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact cshaped_jumpDn h1 h
  · exact cshaped_dnChain (by omega) (by omega) a ha

theorem cshaped_roundBj' {j : ℕ} (h1 : 1 ≤ j) : ∀ a ∈ roundBj' (n := n) j h1, CShaped a := by
  intro a ha
  rw [roundBj'] at ha
  split at ha
  · exact cshaped_roundBj h1 ‹2 * j ≤ n - 2› a ha
  · simp at ha

theorem cshaped_stages (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), ∀ a ∈ stages (n := n) hn m hm, CShaped a := by
  intro m
  induction m with
  | zero => intro hm a ha; rw [stages] at ha; simp at ha
  | succ m ih =>
      intro hm a ha
      rw [stages] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact ih (by omega) a ha
        · exact cshaped_roundAj (by omega) (by omega) a ha
      · exact cshaped_roundBj' (by omega) a ha

theorem cshaped_plan (hn : 2 ≤ n) (h3 : 3 ≤ n) : ∀ a ∈ plan (n := n) hn, CShaped a := by
  intro a ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact cshaped_roundA0 hn a ha
    · exact cshaped_roundB0 hn h3 a ha
  · exact cshaped_stages hn _ _ a ha

/-- Every action available to the family has one of the six shapes. -/
theorem cshaped_acts (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) : CShaped a := by
  rw [show (T hn).acts = (plan hn).toFinset from rfl, List.mem_toFinset] at ha
  exact cshaped_plan hn h3 a ha

/-! ### 3  The prefix invariant -/

/-- `PrefK k s`: the `true` positions of `s` are exactly `{0, ..., k-1}`. -/
def PrefK (k : ℕ) (s : State (Fin n)) : Prop := ∀ i : Fin n, (s i = true ↔ i.val < k)

theorem prefK_init : PrefK (n := n) 0 (fun _ => false) := by
  intro i; simp

/-- `a` writes `x (n-1)` to `true`. -/
def IsTopWrite (a : Action (Fin n)) : Prop :=
  a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val = a.pre.var.val + 1 ∧
    a.eff.var.val = n - 1

/-- Writing `x e := true` with `e = k` extends the prefix by one. -/
theorem prefK_inc {k : ℕ} {s : State (Fin n)} (hs : PrefK k s) {a : Action (Fin n)}
    (hv : a.eff.val = true) (he : a.eff.var.val = k) : PrefK (k + 1) (step s a) := by
  intro i
  by_cases hi : i = a.eff.var
  · rw [hi, step_of_eq s a rfl, hv]
    simp [he]
  · rw [step_of_ne s a hi]
    have hiv : i.val ≠ k := by
      intro h; exact hi (Fin.ext (by omega))
    have h := hs i
    constructor
    · intro h1; have := h.mp h1; omega
    · intro h1; exact h.mpr (by omega)

/-- Writing `x e := false` with `e + 1 = k` shrinks the prefix by one. -/
theorem prefK_dec {k : ℕ} {s : State (Fin n)} (hs : PrefK k s) {a : Action (Fin n)}
    (hv : a.eff.val = false) (he : a.eff.var.val + 1 = k) : PrefK (k - 1) (step s a) := by
  intro i
  by_cases hi : i = a.eff.var
  · rw [hi, step_of_eq s a rfl, hv]
    simp [he]
  · rw [step_of_ne s a hi]
    have hiv : i.val ≠ k - 1 := by
      intro h; exact hi (Fin.ext (by omega))
    have h := hs i
    constructor
    · intro h1; have := h.mp h1; omega
    · intro h1; exact h.mpr (by omega)

/-- A write that does not change the state preserves the prefix form. -/
theorem prefK_noop {k : ℕ} {s : State (Fin n)} (hs : PrefK k s) {a : Action (Fin n)}
    (he : s.Sat a.eff) : PrefK k (step s a) := by
  rw [show step s a = s from State.set_eq_self he]
  exact hs

/-- **The class `PrefK k` (`k <= n-1`) is closed under every action of the family except the
`1`-write of the top variable.** -/
theorem pref_step (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hno : ¬ IsTopWrite a) {k : ℕ} (hk : k ≤ n - 1) {s : State (Fin n)} (hs : PrefK k s)
    (hg : s.Sat a.pre) : ∃ k' : ℕ, k' ≤ n - 1 ∧ k' ≤ k + 1 ∧ PrefK k' (step s a) := by
  have hs' : ∀ i : Fin n, (s i = true ↔ i.val < k) := hs
  have hgv : s a.pre.var = a.pre.val := hg
  rcases cshaped_acts hn h3 ha with ⟨hvv, hpv, hev, hz⟩ | ⟨hvv, hpv, hev, hz⟩ |
      ⟨hpv, hev, hinc⟩ | ⟨hpv, hev, hdec⟩ | ⟨hpv, hev, hsum, hlt⟩ | ⟨hpv, hev, hsum, hlt⟩
  · -- `x 0 := 1`
    have hfv : a.eff.var.val = 0 := hz
    have hfalse : s a.eff.var = false := by rw [← hvv, hgv, hpv]
    have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · exfalso
        have h1 : s a.eff.var = true := (hs' a.eff.var).mpr (by omega)
        rw [hfalse] at h1; exact Bool.noConfusion h1
    exact ⟨k + 1, by omega, by omega, prefK_inc hs hev (by omega)⟩
  · -- `x (n-2) := 0`
    have hfv : a.eff.var.val = n - 2 := hz
    have htrue : s a.eff.var = true := by rw [← hvv, hgv, hpv]
    have hkk : k = n - 1 := by
      have h1 := (hs' a.eff.var).mp htrue
      omega
    have he : a.eff.var.val + 1 = k := by omega
    exact ⟨k - 1, by omega, by omega, prefK_dec hs hev he⟩
  · -- `up`
    have hp : a.pre.var.val < k := (hs' a.pre.var).mp (by rw [hgv, hpv])
    have hle : a.eff.var.val ≤ k := by omega
    by_cases hc : a.eff.var.val = k
    · have hntop : a.eff.var.val ≠ n - 1 := by
        intro hz'; exact hno ⟨hpv, hev, hinc, hz'⟩
      have he : a.eff.var.val = k := hc
      exact ⟨k + 1, by omega, by omega, prefK_inc hs hev he⟩
    · have hlt2 : a.eff.var.val < k := by omega
      have hsat : s.Sat a.eff := by
        show s a.eff.var = a.eff.val
        rw [hev]
        exact (hs' a.eff.var).mpr hlt2
      exact ⟨k, hk, by omega, prefK_noop hs hsat⟩
  · -- `dn`
    have hpf : s a.pre.var = false := by rw [hgv, hpv]
    have hge : k ≤ a.pre.var.val := by
      by_contra hcon
      push_neg at hcon
      have h1 : s a.pre.var = true := (hs' a.pre.var).mpr hcon
      rw [hpf] at h1; exact Bool.noConfusion h1
    have heff : a.eff.var.val = a.pre.var.val - 1 := by omega
    by_cases hc : a.pre.var.val = k
    · have he : a.eff.var.val + 1 = k := by omega
      exact ⟨k - 1, by omega, by omega, prefK_dec hs hev he⟩
    · have hgt : k < a.pre.var.val := by omega
      have hsat : s.Sat a.eff := by
        show s a.eff.var = a.eff.val
        rw [hev]
        have hklt : ¬ (a.eff.var.val < k) := by omega
        rcases hb : s a.eff.var with _ | _
        · rfl
        · exact absurd ((hs' a.eff.var).mp hb) hklt
      exact ⟨k, hk, by omega, prefK_noop hs hsat⟩
  · -- `jumpUp`
    have hp : a.pre.var.val < k := (hs' a.pre.var).mp (by rw [hgv, hpv])
    have hsat : s.Sat a.eff := by
      show s a.eff.var = a.eff.val
      rw [hev]
      exact (hs' a.eff.var).mpr (by omega)
    exact ⟨k, hk, by omega, prefK_noop hs hsat⟩
  · -- `jumpDn`
    have hpf : s a.pre.var = false := by rw [hgv, hpv]
    have hge : k ≤ a.pre.var.val := by
      by_contra hcon
      push_neg at hcon
      have h1 : s a.pre.var = true := (hs' a.pre.var).mpr hcon
      rw [hpf] at h1; exact Bool.noConfusion h1
    have hsat : s.Sat a.eff := by
      show s a.eff.var = a.eff.val
      rw [hev]
      have hklt : ¬ (a.eff.var.val < k) := by omega
      rcases hb : s a.eff.var with _ | _
      · rfl
      · exact absurd ((hs' a.eff.var).mp hb) hklt
    exact ⟨k, hk, by omega, prefK_noop hs hsat⟩

/-! ### 4  Runs of `PrefK`-states -/

theorem validP_of_valid {T : Task (Fin n)} :
    ∀ {π : List (Action (Fin n))} {s : State (Fin n)}, T.Valid s π → ValidP s π
  | [], _, _ => trivial
  | _ :: t, _, hv => by
      obtain ⟨-, hsat, hrest⟩ := hv
      exact ⟨hsat, validP_of_valid hrest⟩

theorem valid_mem {T : Task (Fin n)} :
    ∀ {π : List (Action (Fin n))} {s : State (Fin n)}, T.Valid s π → ∀ a ∈ π, a ∈ T.acts
  | [], _, _, a, ha => by simp at ha
  | _ :: t, _, hv, a, ha => by
      obtain ⟨hacts, -, hrest⟩ := hv
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hacts
      · exact valid_mem hrest a ha

theorem pref_run (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∀ (π : List (Action (Fin n))), (∀ a ∈ π, a ∈ (T hn).acts) →
      (∀ a ∈ π, ¬ IsTopWrite a) → ∀ (s : State (Fin n)) (k : ℕ), k ≤ n - 1 → PrefK k s →
        ValidP s π → ∃ k', k' ≤ n - 1 ∧ k' ≤ k + π.length ∧ PrefK k' (run s π)
  | [], _, _, s, k, hk, hs, _ => ⟨k, hk, by omega, hs⟩
  | a :: t, hmem, hno, s, k, hk, hs, hv => by
      rw [ValidP] at hv
      obtain ⟨hsat, hvtail⟩ := hv
      obtain ⟨k1, hk1, hk1le, hs1⟩ := pref_step hn h3 (hmem a (by simp)) (hno a (by simp)) hk hs hsat
      obtain ⟨k2, hk2, hk2le, hs2⟩ := pref_run hn h3 t (fun b hb => hmem b (by simp [hb]))
        (fun b hb => hno b (by simp [hb])) (step s a) k1 hk1 hs1 hvtail
      exact ⟨k2, hk2, by simp only [List.length_cons] at *; omega, hs2⟩

/-! ### 5  The top write is forced -/

/-- **Every solving plan writes the top variable to `true`.** -/
theorem top_write_forced (hn : 2 ≤ n) (h3 : 3 ≤ n) (π : List (Action (Fin n)))
    (hπ : (T hn).Solves π) : ∃ a ∈ π, IsTopWrite a := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hv, hgoal⟩ := hπ
  have hmem : ∀ a ∈ π, a ∈ (T hn).acts := valid_mem hv
  have hvalidP : ValidP (fun _ => false) π := validP_of_valid (T := T hn) hv
  obtain ⟨k', hk', -, hpref⟩ :=
    pref_run hn h3 π hmem hcon (fun _ => false) 0 (by omega) prefK_init hvalidP
  have hmem1 : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    simp [T, TwoGoalAll.goalF]
  have hmem2 : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    simp [T, TwoGoalAll.goalF]
  have h1 : (run (fun _ => false) π) ⟨n / 2 - 1, by omega⟩ = false := hgoal _ hmem1
  have h2 : (run (fun _ => false) π) ⟨n / 2, by omega⟩ = true := hgoal _ hmem2
  have hle : k' ≤ n / 2 - 1 := by
    by_contra hc
    push_neg at hc
    have : (run (fun _ => false) π) ⟨n / 2 - 1, by omega⟩ = true :=
      (hpref ⟨n / 2 - 1, by omega⟩).mpr hc
    rw [h1] at this
    exact Bool.noConfusion this
  have hgt : n / 2 < k' := (hpref ⟨n / 2, by omega⟩).mp h2
  omega

theorem ones_pos_of_mem {i : Fin n} {π : List (Action (Fin n))} {a : Action (Fin n)}
    (ha : a ∈ π) (hv : a.eff.var = i) (hb : a.eff.val = true) : 1 ≤ M6Count.ones π i := by
  induction π with
  | nil => simp at ha
  | cons b t ih =>
      rw [M6Count.ones_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · have hz : (if a.eff.var = i ∧ a.eff.val = true then 1 else 0) = 1 := by
          rw [if_pos]; exact ⟨hv, hb⟩
        rw [hz]; omega
      · have := ih ha; omega

/-- **A per-variable count lower bound**: every solving plan writes `x (n-1)` to `true` at least
once.  This is the `(n-1)`-th `1`-count of the two-goal conjecture, in the form consumed by
`TwoGoalCount.minLen_ge_of_counts`. -/
theorem ones_last_ge_one (hn : 2 ≤ n) (h3 : 3 ≤ n) (π : List (Action (Fin n)))
    (hπ : (T hn).Solves π) {h : n - 1 < n} : 1 ≤ M6Count.ones π ⟨n - 1, h⟩ := by
  obtain ⟨a, ha, hpv, hev, _, hlast⟩ := top_write_forced hn h3 π hπ
  exact ones_pos_of_mem ha (Fin.ext hlast) hev

/-! ### 6  `minLen (T n) >= n`: the lower bracket is not `n/2` -/

/-- Split a list at its first `IsTopWrite` action. -/
theorem decomp_top (π : List (Action (Fin n))) (h : ∃ b ∈ π, IsTopWrite b) :
    ∃ (ρ σ : List (Action (Fin n))) (a : Action (Fin n)),
      π = ρ ++ a :: σ ∧ IsTopWrite a ∧ ∀ b ∈ ρ, ¬ IsTopWrite b := by
  induction π with
  | nil => simp at h
  | cons c t ih =>
      by_cases hc : IsTopWrite c
      · exact ⟨[], t, c, rfl, hc, by simp⟩
      · obtain ⟨b, hb, hbt⟩ := h
        have hb' : ∃ b ∈ t, IsTopWrite b := by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd hbt hc
          · exact ⟨b, hb, hbt⟩
        obtain ⟨ρ, σ, a, heq, htop, hno⟩ := ih hb'
        refine ⟨c :: ρ, σ, a, ?_, htop, ?_⟩
        · rw [heq]; rfl
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hc
          · exact hno b hb

/-- Before its first top write a solving plan has already run `n-1` steps: reaching
`x (n-2) = 1` from `0^n` inside the prefix class needs the whole chain. -/
theorem prefix_len_ge (hn : 2 ≤ n) (h3 : 3 ≤ n) (ρ : List (Action (Fin n)))
    (hmem : ∀ b ∈ ρ, b ∈ (T hn).acts) (hno : ∀ b ∈ ρ, ¬ IsTopWrite b)
    (a : Action (Fin n)) (σ : List (Action (Fin n)))
    (hv : ValidP (fun _ => false) (ρ ++ a :: σ)) (htop : IsTopWrite a) :
    n - 1 ≤ ρ.length := by
  have hv' := (validP_append (fun _ => false) ρ (a :: σ)).mp hv
  obtain ⟨hρ, hrest⟩ := hv'
  obtain ⟨k', hk'n, hk'le, hk'p⟩ :=
    pref_run hn h3 ρ hmem hno (fun _ => false) 0 (by omega) prefK_init hρ
  rw [ValidP] at hrest
  obtain ⟨hsat, -⟩ := hrest
  have hpre : a.pre.var = (⟨n - 2, by omega⟩ : Fin n) := by
    have h1 : a.pre.var.val = n - 2 := by
      have h2 := htop.2.2.1
      have h3' := htop.2.2.2
      omega
    exact Fin.ext h1
  have hguard : (run (fun _ => false) ρ) ⟨n - 2, by omega⟩ = true := by
    have h1 : (run (fun _ => false) ρ) a.pre.var = a.pre.val := hsat
    rw [show a.pre.val = true from htop.1] at h1
    rwa [hpre] at h1
  have hlt : n - 2 < k' := (hk'p ⟨n - 2, by omega⟩).mp hguard
  omega

/-- **The lower bracket of the two-goal family is at least `n`**, against the `n/2 + 1` of
`TwoGoalCap.window`: the plan must sweep the prefix class from `k = 0` to `k = n-1` before it
can write the top variable, and the top write itself is one more step. -/
theorem minLen_ge_n (hn : 2 ≤ n) (h3 : 3 ≤ n) : n ≤ minLen (T hn) := by
  obtain ⟨α, hα, hlen⟩ := minLen_spec (plan_solves_all hn)
  obtain ⟨ρ, σ, a, heq, htop, hno⟩ := decomp_top α (top_write_forced hn h3 α hα)
  have hmem : ∀ b ∈ ρ, b ∈ (T hn).acts := by
    intro b hb
    exact valid_mem hα.1 b (by rw [heq]; exact List.mem_append_left _ hb)
  have hvP : ValidP (fun _ => false) (ρ ++ a :: σ) := by
    rw [← heq]; exact validP_of_valid hα.1
  have h1 : n - 1 ≤ ρ.length := prefix_len_ge hn h3 ρ hmem hno a σ hvP htop
  have h2 : n ≤ α.length := by
    have hl : α.length = ρ.length + (a :: σ).length := by
      rw [heq]
      exact List.length_append
    rw [hl]
    simp only [List.length_cons]
    omega
  omega

#print axioms Strips11.M6Rig.minLen_ge_n
#print axioms Strips11.M6Rig.top_write_forced
#print axioms Strips11.M6Rig.ones_last_ge_one

end M6Rig
end Strips11
