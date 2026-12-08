/-
  THE 1-SUPPORT CHAIN: first count-based bound for T n (swarm smw7y6qhk m8; addendum 188).

  ones_ge_one_of_le_half, zeros_ge_one_goal, minLen_ge_half_add_two : n/2 + 2 <= minLen (T n) [3 <= n].
  Counts EVERY solving plan (not the tree's plan) and feeds TwoGoalCount.minLen_ge_of_counts.
  Mechanism: every 1 descends from seedUp; a 1-write of x t copies x(t-1) or is a jumpUp needing
  2t <= n-1, and that constraint forces the chain from n/2 down to 0 through every position <= n/2
  (Covered, covered_of_mem_acts, one_write_guard2 -- reusable).
  SUPERSEDED as a bound by Barrier.lean / Inv.lean (n <= minLen); kept for the method.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE FIRST COUNT-BASED LOWER BOUND FOR THE TWO-GOAL FAMILY, ALL `n`** (swarm smw7y6qhk, member m8).

      ones_ge_one_of_le_half :  (T hn).Solves π  ->  j <= n/2  ->  1 <= ones π j
      zeros_ge_one_goal      :  (T hn).Solves π  ->  1 <= zeros π (n/2 - 1)
      minLen_ge_half_add_two :  n/2 + 2 <= minLen (T hn)          [for 3 <= n]

  This is the first bound on `T n` obtained by the counting interface of `TwoGoalCount`
  (`minLen_ge_of_counts`) rather than from a state / literal potential, and it strictly improves the
  recorded `TwoGoalCap.window` (`n/2 + 1 <= minLen (T n)`).

  THE MECHANISM (why this is not a potential argument).  `T n`'s `1`-writes are: `up (t-1)` (copies a
  `1` from `t-1`), `jumpUp t` (copies a `1` from `n-t`) and the self-flip `seedUp` at `0`.  So every
  `1` in a run descends from `seedUp`, and a chain of `1`-writes from position `0` up to position
  `n/2` -- which the goal forces -- must pass through EVERY position below `n/2`, because a jump
  `n-t -> t` needs `2 t <= n - 1`, hence moves strictly downward and can only be undone by climbing
  the adjacent copies.  `chain_aux` is that argument: at the first time `x t` is `1`, the action is a
  `1`-write at `t` whose guard sits at `t-1` or at `n-t`, and the `2 t <= n-1` constraint of the jump
  is what makes the second case cover everything below `t`.  That constraint is NOT in
  `Provenance.Shaped` (which records only the literal equations), so `one_write_guard2` is proved
  against a strengthened shape predicate `Covered` carrying the index constraints.

  The second count is the `0`-side: `x (n/2 - 1)` is `1` at some time (first count) but holds `0` in
  the goal, so it is written to `0` at some time.

  WHAT THIS DOES NOT DO.  It does NOT prove the conjectured counts
  (`F i >= min i (n-1-i) + 1`, `G i >= min i (n-2-i) + 1`, summing to `tri n`): the bound above sums
  to `n/2 + 2`, not `n(n+1)/2`.  The computational picture and the mechanism of the missing
  staircase (the "bounce": the `1`-wave must be re-fed from the far end `n-k` once per round) is in
  `ANALYSIS.md` next to this file; the gap is the `+k` in `ones`, i.e. a proof that each position
  below `n/2` is `1`-written at least `j+1` times, not once.  Compare `TwoGoalSharp.counts_no_slack`:
  the counting interface is exactly tight, so only the full staircase closes the law.

  Axioms: propext, Classical.choice, Quot.sound (checked at the end).
-/
/-
  M8: the `1`-support chain and the first all-`n` count bound for the two-goal family.
-/
import Strips11.Provenance

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Strips11
namespace M8Flow

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-! ### Local infrastructure on `Valid`, `run`, `take` -/

theorem valid_mem' {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) {a : Action (Fin n)} (ha : a ∈ π) : a ∈ T.acts := by
  induction π generalizing s with
  | nil => exact absurd ha (by simp)
  | cons b t ih =>
      obtain ⟨hb, -, hrest⟩ := h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hb
      · exact ih hrest hmem

theorem valid_get' {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ (i : ℕ) (hi : i < π.length), (run s (π.take i)).Sat (π[i]).pre := by
  induction π generalizing s with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons x t ih =>
      intro i hi
      match i with
      | 0 => exact h.2.1
      | j + 1 =>
          have hj : j < t.length := by simpa using hi
          have h0 : (x :: t)[j + 1] = t[j] := List.getElem_cons_succ x t j hi
          have h1 : (x :: t).take (j + 1) = x :: t.take j := List.take_succ_cons
          rw [h0, h1]
          exact ih h.2.2 j hj

theorem run_append_m8 (s : State (Fin n)) :
    ∀ (π σ : List (Action (Fin n))), run s (π ++ σ) = run (run s π) σ
  | [], _ => rfl
  | a :: t, σ => run_append_m8 (step s a) t σ

theorem run_take_succ' (s : State (Fin n)) (σ : List (Action (Fin n))) (j : ℕ)
    (hj : j < σ.length) :
    run s (σ.take (j + 1)) = step (run s (σ.take j)) σ[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, run_append_m8]
  rfl

/-! ### The action shapes of the family, *with their constraints*

`Provenance.Shaped` records the literal equations but drops the index constraints
(`2 * j <= n - 1` for `jumpUp`, `2 * j <= n - 2` for `jumpDn`).  For the value-flow chain argument
below the constraint is load-bearing: without it one cannot conclude that a jump source `n - t`
lies at or above `t`.  Hence a shape predicate *with* the constraints. -/

/-- A member of `upChain a m` is `up i` for some `i`. -/
def IsUp (a : Action (Fin n)) : Prop := ∃ (i : ℕ) (h : i + 1 < n), a = up i h

/-- A member of a `dnChain` is `dn i` for some `i` (`i = 0` is the no-op copy of `x 0`). -/
def IsDn (a : Action (Fin n)) : Prop := ∃ (i : ℕ) (h : i < n), a = dn i h

/-- The `1`-seed. -/
def IsSeedUp (a : Action (Fin n)) : Prop := ∃ h : 0 < n, a = seedUp h

/-- The `0`-seed. -/
def IsSeedDn (a : Action (Fin n)) : Prop := ∃ h : 1 < n, a = seedDn h

/-- A `1`-jump, *with* its constraint `2 j <= n - 1`. -/
def IsJumpUp (a : Action (Fin n)) : Prop :=
  ∃ (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1), a = jumpUp j h1 h2

/-- A `0`-jump, *with* its constraint `2 j <= n - 2`. -/
def IsJumpDn (a : Action (Fin n)) : Prop :=
  ∃ (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2), a = jumpDn j h1 h2

/-- Every action of the family is one of the six constrained shapes. -/
def Covered (a : Action (Fin n)) : Prop :=
  IsUp a ∨ IsDn a ∨ IsSeedUp a ∨ IsSeedDn a ∨ IsJumpUp a ∨ IsJumpDn a

theorem covered_upChain {a m : ℕ} (h : a + m < n) :
    ∀ b ∈ upChain (n := n) a m h, IsUp b := by
  induction m with
  | zero => intro x hx; simp [upChain] at hx
  | succ m ih =>
      intro x hx
      rw [upChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨a + m, by omega, rfl⟩

theorem covered_dnChain {t m : ℕ} (h : t + 1 < n) (hm : m ≤ t + 1) :
    ∀ b ∈ dnChain (n := n) t m h hm, IsDn b := by
  induction m with
  | zero => intro x hx; simp [dnChain] at hx
  | succ m ih =>
      intro x hx
      rw [dnChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨t - m + 1, by omega, rfl⟩

theorem covered_roundA0 (hn : 2 ≤ n) : ∀ b ∈ roundA0 (n := n) hn, Covered b := by
  intro x hx
  rw [roundA0] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · exact Or.inl (covered_upChain (by omega) x hx)

theorem covered_roundB0 (hn : 2 ≤ n) : ∀ b ∈ roundB0 (n := n) hn, Covered b := by
  intro x hx
  rw [roundB0] at hx
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
    · exact Or.inr (Or.inl (covered_dnChain (by omega) (by omega) x hx))
  · rw [dif_neg h3] at hx
    rw [List.mem_singleton] at hx
    subst hx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))

theorem covered_roundAj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    ∀ b ∈ roundAj (n := n) j h1 h, Covered b := by
  intro x hx
  rw [roundAj] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h1, h, rfl⟩))))
  · exact Or.inl (covered_upChain (by omega) x hx)

theorem covered_roundBj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    ∀ b ∈ roundBj (n := n) j h1 h, Covered b := by
  intro x hx
  rw [roundBj] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1, h, rfl⟩))))
  · exact Or.inr (Or.inl (covered_dnChain (by omega) (by omega) x hx))

theorem covered_roundBj' {j : ℕ} (h1 : 1 ≤ j) :
    ∀ b ∈ roundBj' (n := n) j h1, Covered b := by
  intro x hx
  rw [roundBj'] at hx
  split at hx
  · exact covered_roundBj h1 ‹2 * j ≤ n - 2› x hx
  · simp at hx

theorem covered_stages (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), ∀ b ∈ stages (n := n) hn m hm, Covered b := by
  intro m
  induction m with
  | zero => intro hm x hx; rw [stages] at hx; simp at hx
  | succ m ih =>
      intro hm x hx
      rw [stages] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact ih (by omega) x hx
        · exact covered_roundAj (by omega) (by omega) x hx
      · exact covered_roundBj' (by omega) x hx

/-- **Every action of `T n` is one of the six constrained shapes.** -/
theorem covered_of_mem_acts (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) : Covered a := by
  rw [show (T hn).acts = (plan hn).toFinset from rfl, List.mem_toFinset] at ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact covered_roundA0 hn a ha
    · exact covered_roundB0 hn a ha
  · exact covered_stages hn _ _ a ha

/-- **The `1`-write guard, with the constraint.**  A `1`-write of `x t` (`t >= 1`) is either the
copy of `x (t-1)` (guard at `t-1`) or the jump from `x (n-t)`; in the second case the jump
constraint `2 t <= n - 1` holds, which is what puts the source at or above `t`. -/
theorem one_write_guard2 (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hb : a.eff.val = true) (ht : 1 ≤ a.eff.var.val) :
    (a.pre.val = true ∧ a.pre.var.val + 1 = a.eff.var.val) ∨
      (a.pre.val = true ∧ a.pre.var.val + a.eff.var.val = n ∧ 2 * a.eff.var.val ≤ n - 1) := by
  rcases covered_of_mem_acts hn h3 ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨hi, rfl⟩ |
    ⟨hi, rfl⟩ | ⟨j, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · simp [dn] at hb
  · simp [seedUp] at ht
  · simp [seedDn] at hb
  · exact Or.inr ⟨rfl, by simp [jumpUp]; omega, h2⟩
  · simp [jumpDn] at hb

/-! ### `1`s must be created: the support chain -/

/-- `v` holds `true` at some time along `π`, starting from the all-`false` initial state. -/
def EverOne (hn : 2 ≤ n) (π : List (Action (Fin n))) (v : Fin n) : Prop :=
  ∃ k, k ≤ π.length ∧ run (T hn).init (π.take k) v = true

/-- A `true` value at a later time than a `false` one is produced by a `1`-write. -/
theorem exists_one_write {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n} :
    ∀ {k : ℕ}, k ≤ π.length → run s (π.take k) v = true → s v = false →
      ∃ a ∈ π, a.eff.var = v ∧ a.eff.val = true := by
  intro k
  induction k with
  | zero =>
      intro _ h hs
      rw [show run s (π.take 0) v = s v from rfl] at h
      rw [h] at hs
      exact absurd hs (by simp)
  | succ k ih =>
      intro hk h hs
      have hk' : k < π.length := by simpa using hk
      have hstep : step (run s (π.take k)) π[k] v = true := by
        rw [← run_take_succ' s π k hk']; exact h
      by_cases hprev : run s (π.take k) v = true
      · obtain ⟨a, ha, hv, hval⟩ := ih (by omega) hprev hs
        exact ⟨a, ha, hv, hval⟩
      · have hne : run s (π.take k) v = false := by
          rcases hb : run s (π.take k) v with _ | _ <;> simp_all
        have hset : (if v = (π[k]).eff.var then (π[k]).eff.val else run s (π.take k) v) = true := by
          have hh := hstep; rw [step, State.set] at hh; exact hh
        by_cases hveq : v = (π[k]).eff.var
        · refine ⟨π[k], List.getElem_mem hk', hveq.symm, ?_⟩
          rw [if_pos hveq] at hset; exact hset
        · rw [if_neg hveq, hne] at hset
          exact absurd hset (by simp)

/-- A `1`-write of `x v` contributes to `ones`. -/
theorem ones_pos_of_mem : ∀ (π : List (Action (Fin n))) (v : Fin n),
    (∃ a ∈ π, a.eff.var = v ∧ a.eff.val = true) → 1 ≤ M6Count.ones π v
  | [], v, h => by obtain ⟨a, ha, _⟩ := h; exact absurd ha (by simp)
  | b :: t, v, h => by
      rw [M6Count.ones_cons]
      obtain ⟨a, ha, hv, hval⟩ := h
      rcases List.mem_cons.mp ha with rfl | hat
      · have h1 : (if a.eff.var = v ∧ a.eff.val = true then 1 else 0) = 1 := by
          rw [if_pos ⟨hv, hval⟩]
        omega
      · have h2 := ones_pos_of_mem t v ⟨a, hat, hv, hval⟩
        split <;> omega

/-- A `0`-write of `x v` contributes to `zeros`. -/
theorem zeros_pos_of_mem : ∀ (π : List (Action (Fin n))) (v : Fin n),
    (∃ a ∈ π, a.eff.var = v ∧ a.eff.val = false) → 1 ≤ M6Count.zeros π v
  | [], v, h => by obtain ⟨a, ha, _⟩ := h; exact absurd ha (by simp)
  | b :: t, v, h => by
      rw [M6Count.zeros_cons]
      obtain ⟨a, ha, hv, hval⟩ := h
      rcases List.mem_cons.mp ha with rfl | hat
      · have h1 : (if a.eff.var = v ∧ a.eff.val = false then 1 else 0) = 1 := by
          rw [if_pos ⟨hv, hval⟩]
        omega
      · have h2 := zeros_pos_of_mem t v ⟨a, hat, hv, hval⟩
        split <;> omega

/-- **The support chain.**  Every position in `[0, n/2]` is written to `1` at some time. -/
theorem chain_aux (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Valid (T hn).init π) :
    ∀ k : ℕ, ∀ t : Fin n,
      (∃ k' ≤ k, k' ≤ π.length ∧ run (T hn).init (π.take k') t = true) →
      ∀ j : Fin n, j.val ≤ t.val → EverOne hn π j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t hex j hj
    obtain ⟨k', hk', hklen, hval⟩ := hex
    rcases Nat.lt_or_ge k' k with hlt | hge
    · exact ih k' hlt t ⟨k', le_refl k', hklen, hval⟩ j hj
    · have hkk : k' = k := by omega
      rw [hkk] at hval
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hf : run (T hn).init (π.take 0) t = false := rfl
        rw [hf] at hval
        exact absurd hval (by simp)
      · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        by_cases hprev : run (T hn).init (π.take K) t = true
        · exact ih K (by omega) t ⟨K, le_refl K, by omega, hprev⟩ j hj
        · have hK : K < π.length := by omega
          have hfalse : run (T hn).init (π.take K) t = false := by
            rcases hb : run (T hn).init (π.take K) t with _ | _ <;> simp_all
          have hstep : step (run (T hn).init (π.take K)) π[K] t = true := by
            rw [← run_take_succ' (T hn).init π K hK]; exact hval
          have hset : (if t = (π[K]).eff.var then (π[K]).eff.val
              else run (T hn).init (π.take K) t) = true := by
            have hh := hstep; rw [step, State.set] at hh; exact hh
          have heff : (π[K]).eff.var = t := by
            by_contra hc
            rw [if_neg (fun hh : t = (π[K]).eff.var => hc hh.symm), hfalse] at hset
            exact absurd hset (by simp)
          have heffv : (π[K]).eff.var.val = t.val := congrArg Fin.val heff
          have hval1 : (π[K]).eff.val = true := by
            rwa [if_pos heff.symm] at hset
          have hmemK : π[K] ∈ (T hn).acts := valid_mem' hπ (List.getElem_mem hK)
          have hguard : run (T hn).init (π.take K) (π[K]).pre.var = (π[K]).pre.val :=
            valid_get' hπ K hK
          rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
          · have hjeq : j = t := Fin.ext (by omega)
            subst hjeq
            exact ⟨K + 1, by omega, hval⟩
          · rcases one_write_guard2 hn h3 hmemK hval1 (by rw [heff]; exact htpos) with
              ⟨hpv, hsum⟩ | ⟨hpv, hsum, hineq⟩
            · have hg : run (T hn).init (π.take K) (π[K]).pre.var = true := by rw [hguard, hpv]
              have hIH := ih K (by omega) (π[K]).pre.var ⟨K, le_refl K, by omega, hg⟩
              by_cases hle : j.val ≤ (π[K]).pre.var.val
              · exact hIH j hle
              · have hjeq : j = t := Fin.ext (by omega)
                subst hjeq
                exact ⟨K + 1, by omega, hval⟩
            · have hg : run (T hn).init (π.take K) (π[K]).pre.var = true := by rw [hguard, hpv]
              have hIH := ih K (by omega) (π[K]).pre.var ⟨K, le_refl K, by omega, hg⟩
              exact hIH j (by omega)

/-- **Every position in `[0, n/2]` is written to `1` at least once in every solving plan.** -/
theorem ones_ge_one_of_le_half (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) {j : Fin n} (hj : j.val ≤ n / 2) : 1 ≤ M6Count.ones π j := by
  have hgoal : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    simp [T, goalF]
  have hfin : run (T hn).init π (⟨n / 2, by omega⟩ : Fin n) = true := hπ.2 _ hgoal
  have htake : π.take π.length = π := List.take_length
  have hever : run (T hn).init (π.take π.length) (⟨n / 2, by omega⟩ : Fin n) = true := by
    rw [htake]; exact hfin
  have hchain := chain_aux hn h3 hπ.1 π.length (⟨n / 2, by omega⟩ : Fin n)
    ⟨π.length, le_refl _, le_refl _, hever⟩ j hj
  obtain ⟨k, hk, hval⟩ := hchain
  have hinit : (T hn).init j = false := rfl
  obtain ⟨a, ha, hv, hval'⟩ := exists_one_write (s := (T hn).init) hk hval hinit
  exact ones_pos_of_mem π j ⟨a, ha, hv, hval'⟩

/-- A `true` value at some time and a `false` value at the end give a `0`-write. -/
theorem exists_zero_write {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n} :
    ∀ {k : ℕ}, k ≤ π.length → run s (π.take k) v = true → run s π v = false →
      ∃ a ∈ π, a.eff.var = v ∧ a.eff.val = false := by
  intro k hk h1 h2
  have key : ∀ (σ : List (Action (Fin n))) (u : State (Fin n)),
      u v = true → run u σ v = false → ∃ a ∈ σ, a.eff.var = v ∧ a.eff.val = false := by
    intro σ
    induction σ with
    | nil =>
        intro u hu h
        rw [show run u ([] : List (Action (Fin n))) v = u v from rfl, hu] at h
        exact absurd h (by simp)
    | cons b t ih =>
        intro u hu h
        have hrun : run (step u b) t v = false := h
        rcases hb : step u b v with _ | _
        · have hset : (if v = b.eff.var then b.eff.val else u v) = false := by
            have hh := hb; rw [step, State.set] at hh; exact hh
          by_cases hveq : v = b.eff.var
          · refine ⟨b, by simp, hveq.symm, ?_⟩
            rwa [if_pos hveq] at hset
          · rw [if_neg hveq, hu] at hset
            exact absurd hset (by simp)
        · obtain ⟨a, ha, hv', hval⟩ := ih (step u b) hb hrun
          exact ⟨a, List.mem_cons_of_mem b ha, hv', hval⟩
  have hsplit : run s π = run (run s (π.take k)) (π.drop k) := by
    rw [← run_append_m8, List.take_append_drop]
  rw [hsplit] at h2
  obtain ⟨a, ha, hv', hval⟩ := key (π.drop k) (run s (π.take k)) h1 h2
  exact ⟨a, List.mem_of_mem_drop ha, hv', hval⟩

/-- A `1`-write of `x v` somewhere in `π` makes `x v` true at some time. -/
theorem exists_true_of_mem :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))) (a : Action (Fin n)),
      a ∈ π → a.eff.val = true → ∃ k, k ≤ π.length ∧ run s (π.take k) a.eff.var = true := by
  intro s π
  induction π generalizing s with
  | nil => intro a ha _; exact absurd ha (by simp)
  | cons b t ih =>
      intro a ha hv
      rcases List.mem_cons.mp ha with heq | hat
      · subst heq
        refine ⟨1, by simp, ?_⟩
        show step s a a.eff.var = true
        rw [step, State.set, if_pos rfl]; exact hv
      · obtain ⟨k, hk, hrun⟩ := ih (step s b) a hat hv
        refine ⟨k + 1, by simpa using hk, ?_⟩
        rw [List.take_succ_cons]
        exact hrun

/-- A positive `ones` count is witnessed by a `1`-write. -/
theorem exists_one_write_of_ones_pos : ∀ (π : List (Action (Fin n))) (v : Fin n),
    1 ≤ M6Count.ones π v → ∃ a ∈ π, a.eff.var = v ∧ a.eff.val = true
  | [], v, h => by rw [show M6Count.ones ([] : List (Action (Fin n))) v = 0 from rfl] at h; omega
  | b :: t, v, h => by
      rw [M6Count.ones_cons] at h
      by_cases hb : b.eff.var = v ∧ b.eff.val = true
      · exact ⟨b, by simp, hb.1, hb.2⟩
      · rw [if_neg hb] at h
        obtain ⟨a, ha, hv, hval⟩ := exists_one_write_of_ones_pos t v (by omega)
        exact ⟨a, List.mem_cons_of_mem b ha, hv, hval⟩

/-- **The `0`-write at the "`0`-goal" position is forced.** -/
theorem zeros_ge_one_goal (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) : 1 ≤ M6Count.zeros π ⟨n / 2 - 1, by omega⟩ := by
  let c : Fin n := ⟨n / 2 - 1, by omega⟩
  have hcv : c.val = n / 2 - 1 := rfl
  have hcle : c.val ≤ n / 2 := by omega
  have hone : 1 ≤ M6Count.ones π c := ones_ge_one_of_le_half hn h3 hπ hcle
  obtain ⟨a, ha, hv, hval⟩ := exists_one_write_of_ones_pos π c hone
  obtain ⟨k, hk, htrue⟩ := exists_true_of_mem (s := (T hn).init) π a ha hval
  have hgoal : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    simp [T, goalF]
  have hfin : run (T hn).init π c = false := by
    have h := hπ.2 _ hgoal
    simpa [c] using h
  have htrue' : run (T hn).init (π.take k) c = true := by rw [← hv]; exact htrue
  exact zeros_pos_of_mem π c (exists_zero_write hk htrue' hfin)

/-! ### The resulting bound -/

theorem sum_range_lt (N K : ℕ) :
    (∑ i ∈ Finset.range N, (if i < K then (1:ℕ) else 0)) = min N K := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : N < K
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega

theorem sum_half (hn : 1 ≤ n) :
    (∑ j : Fin n, (if j.val ≤ n / 2 then (1:ℕ) else 0)) = n / 2 + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ n / 2 then (1:ℕ) else 0)]
  have h : ∀ i, (if i ≤ n / 2 then (1:ℕ) else 0) = (if i < n / 2 + 1 then 1 else 0) := by
    intro i
    by_cases hh : i ≤ n / 2
    · rw [if_pos hh, if_pos (by omega)]
    · rw [if_neg hh, if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range n) => h i), sum_range_lt]
  omega

theorem sum_single {c : Fin n} : (∑ j : Fin n, (if j = c then (1:ℕ) else 0)) = 1 := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; rw [if_neg hb]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **A first count bound for the two-goal family, for every `n`:**  `n / 2 + 2 <= minLen (T n)`.
It is the sum of two counting facts that hold in EVERY solving plan (not just the tree's plan):
`x j` is written to `1` at least once for every `j <= n/2` (`ones_ge_one_of_le_half`), and
`x (n/2-1)` is written to `0` at least once (`zeros_ge_one_goal`). -/
theorem minLen_ge_half_add_two (hn : 2 ≤ n) (h3 : 3 ≤ n) : n / 2 + 2 ≤ minLen (T hn) := by
  have hF : ∀ (π : List (Action (Fin n))), (T hn).Solves π → ∀ i : Fin n,
      (if i.val ≤ n / 2 then 1 else 0) ≤ M6Count.ones π i := by
    intro π hπ i
    by_cases hi : i.val ≤ n / 2
    · rw [if_pos hi]
      exact ones_ge_one_of_le_half hn h3 hπ hi
    · rw [if_neg hi]; simp
  have hG : ∀ (π : List (Action (Fin n))), (T hn).Solves π → ∀ i : Fin n,
      (if i = (⟨n / 2 - 1, by omega⟩ : Fin n) then 1 else 0) ≤ M6Count.zeros π i := by
    intro π hπ i
    by_cases hi : i = (⟨n / 2 - 1, by omega⟩ : Fin n)
    · rw [if_pos hi]
      subst hi
      exact zeros_ge_one_goal hn h3 hπ
    · rw [if_neg hi]; simp
  have hbound := M6Count.minLen_ge_of_counts hn
    (fun i : Fin n => if i.val ≤ n / 2 then 1 else 0)
    (fun i : Fin n => if i = (⟨n / 2 - 1, by omega⟩ : Fin n) then 1 else 0) hF hG
  have h1 : (∑ i : Fin n, (if i.val ≤ n / 2 then (1:ℕ) else 0)) = n / 2 + 1 :=
    sum_half (by omega)
  have h2 : (∑ i : Fin n, (if i = (⟨n / 2 - 1, by omega⟩ : Fin n) then (1:ℕ) else 0)) = 1 :=
    sum_single
  omega

end M8Flow
end Strips11

#print axioms Strips11.M8Flow.ones_ge_one_of_le_half
#print axioms Strips11.M8Flow.zeros_ge_one_goal
#print axioms Strips11.M8Flow.minLen_ge_half_add_two
#print axioms Strips11.M8Flow.one_write_guard2
#print axioms Strips11.M8Flow.covered_of_mem_acts
#check @Strips11.M8Flow.ones_ge_one_of_le_half
#check @Strips11.M8Flow.minLen_ge_half_add_two
