/-
  **THE PER-POSITION PROFILE CHAIN ON A CLOSED TRACK**, machine-checked.

  For a closed track (`M8Ring.ClosedTrack T`: every action reads `u` and writes `u+1`
  cyclically) and `n >= 2`, some shortest plan `π` satisfies, for EVERY variable `u`,

      wcnt π u  <=  wcnt π (succ u)  +  1

  where `wcnt π u` is the number of steps of `π` writing `u`.  Iterating this around the
  cycle bounds every variable's write count by `min + n - 1`, so

      minLen T = sum_u (wcnt π u)  <=  n * (c + n - 1)

  whenever some variable is written at most `c` times in `π`; `c = 2` gives
  `minLen T <= n^2 + n <= 2 * n^2`.  An `O(n^2)` class bound is thereby reduced to a
  SINGLE per-position statement.

  PROVENANCE, stated carefully.  This is a specialization of two results already in the
  tree, not a new counting argument: `Strips11.writes_le_reloc_read` (per-variable
  write/relocation balance of a plan minimal in the (length, relocations) order) and
  `Strips11.exists_min_noOpFree` (such a plan exists).  On a closed track every read is a
  relocation, because the read and written variables differ when `n >= 2`, and an action
  reads `u` iff it writes `succ u`; the balance then becomes exactly the chain above.
  What is new here is the specialization: `M2Delta.wcnt_le_source`, the tree's other
  per-position re-feed inequality, carries a `NoGate` hypothesis that no non-trivial
  closed track satisfies (the gate actions share a precondition literal), so it cannot be
  instantiated on `gateT`, `flipT` or `ringT`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.RingMax
import Strips11.RelocSum
import Strips11.Elim

set_option maxHeartbeats 1000000

namespace Strips11

namespace M7Profile

open M8Ring

variable {n : ℕ}

/-- The successor position of the closed track. -/
def succ (u : Fin n) : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by have h := u.isLt; omega)⟩

/-- The number of steps of a plan that write the variable `u`. -/
def wcnt (π : List (Action (Fin n))) (u : Fin n) : ℕ := (π.filter (writesB u)).length

/-! ### Arithmetic of the closed track -/

/-- The successor of a variable is a different variable when `n >= 2`. -/
theorem succ_ne (hn : 2 ≤ n) (u : Fin n) : succ u ≠ u := by
  intro h
  have h' : (u.val + 1) % n = u.val := by
    have := congrArg Fin.val h
    simpa [succ] using this
  have hu := u.isLt
  have h2 : u.val + 1 ≤ n := by omega
  rcases Nat.lt_or_eq_of_le h2 with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h'; omega
  · rw [h3, Nat.mod_self] at h'; omega

/-- On a closed track the successor of the read variable is the written variable. -/
theorem succ_pre {T : Task (Fin n)} (hT : ClosedTrack T) {a : Action (Fin n)}
    (ha : a ∈ T.acts) : succ a.pre.var = a.eff.var := by
  refine Fin.ext ?_
  show (a.pre.var.val + 1) % n = a.eff.var.val
  rw [hT.1 a ha]

/-- `succ` is injective. -/
theorem succ_inj {u v : Fin n} (h : succ u = succ v) : u = v := by
  have h' : (u.val + 1) % n = (v.val + 1) % n := by
    have := congrArg Fin.val h
    simpa [succ] using this
  have hu := u.isLt
  have hv := v.isLt
  refine Fin.ext ?_
  have h1 : u.val + 1 ≤ n := by omega
  have h2 : v.val + 1 ≤ n := by omega
  rcases Nat.lt_or_eq_of_le h1 with h3 | h3 <;> rcases Nat.lt_or_eq_of_le h2 with h4 | h4
  · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h'; omega
  · rw [Nat.mod_eq_of_lt h3, h4, Nat.mod_self] at h'; omega
  · rw [h3, Nat.mod_self, Nat.mod_eq_of_lt h4] at h'; omega
  · omega

/-- An action of a closed track reads `u` iff it writes `succ u`. -/
theorem pre_eq_iff_eff_eq_succ {T : Task (Fin n)} (hT : ClosedTrack T)
    {a : Action (Fin n)} (ha : a ∈ T.acts) {u : Fin n} :
    a.pre.var = u ↔ a.eff.var = succ u := by
  constructor
  · intro h
    rw [← h]
    exact (succ_pre hT ha).symm
  · intro h
    exact succ_inj (by rw [succ_pre hT ha, h])

/-! ### The chain -/

/-- **Per-position profile chain on a closed track.**  Some shortest plan satisfies
`wcnt π u <= wcnt π (succ u) + 1` at every variable. -/
theorem exists_shortest_chain {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1 := by
  classical
  obtain ⟨π₀, hsol₀, hlen₀⟩ := Witness.minLen_spec hsol
  obtain ⟨π, hsolπ, hR, hmin, hnoop⟩ :=
    exists_min_noOpFree T (relocCount π₀) ⟨π₀, hsol₀, le_rfl⟩
  have hlen : π.length = Witness.minLen T := by
    refine le_antisymm ?_ (Witness.minLen_le hsolπ)
    rw [← hlen₀]
    exact hmin π₀ hsol₀ le_rfl
  refine ⟨π, hsolπ, hlen, fun u => ?_⟩
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => Elim.mem_acts_of_valid hsolπ.1 a ha
  have hbal := writes_le_reloc_read hsolπ hR hmin hnoop u
  have hconv : (π.filter (relocReadB u)).length = wcnt π (succ u) := by
    unfold wcnt
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_congr ?_
    intro a ha
    have ha' := hmem a ha
    have hiff := pre_eq_iff_eff_eq_succ hT ha' (u := u)
    rw [relocReadB_eq, writesB_eq]
    constructor
    · rintro ⟨h1, -⟩
      exact hiff.mp h1
    · intro h
      exact ⟨hiff.mpr h, fun hh => succ_ne hn u (h.symm.trans hh)⟩
  rw [hconv] at hbal
  exact hbal

/-! ### The cyclic corollary -/

/-- `(u + (v + n - u) % n) % n = v`: the modular distance from `u` forward to `v`. -/
theorem mod_add_dist (_hn : 1 ≤ n) (u v : Fin n) :
    (u.val + (v.val + n - u.val) % n) % n = v.val := by
  have h1 : Nat.ModEq n (u.val + (v.val + n - u.val) % n) (u.val + (v.val + n - u.val)) :=
    Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
  have h2 : u.val + (v.val + n - u.val) = v.val + n := by
    have := u.isLt; omega
  rw [h2] at h1
  rw [Nat.ModEq] at h1
  have h3 : (v.val + n) % n = v.val := by
    rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt v.isLt
  rw [h1, h3]

/-- The value of the `k`-th iterate of the successor map. -/
theorem succ_iterate_val (u : Fin n) (k : ℕ) :
    ((succ^[k]) u).val = (u.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt u.isLt]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      show (((succ^[k]) u).val + 1) % n = (u.val + (k + 1)) % n
      rw [ih]
      have h1 : ((u.val + k) % n + 1) % n = (u.val + k + 1) % n :=
        Nat.ModEq.add_right 1 (Nat.mod_modEq (u.val + k) n)
      rw [h1, Nat.add_assoc]

/-- **`succ` is a single `n`-cycle**: from any `u`, some iterate `k <= n-1` reaches `v`. -/
theorem exists_iterate_eq (hn : 1 ≤ n) (u v : Fin n) :
    ∃ k, k ≤ n - 1 ∧ (succ^[k]) u = v := by
  refine ⟨(v.val + n - u.val) % n, ?_, ?_⟩
  · have hlt : (v.val + n - u.val) % n < n := Nat.mod_lt _ (by omega)
    omega
  · refine Fin.ext ?_
    rw [succ_iterate_val]
    exact mod_add_dist hn u v

/-- Iterating the chain. -/
theorem wcnt_iterate {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) (u : Fin n) (k : ℕ) :
    wcnt π u ≤ wcnt π ((succ^[k]) u) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hchain ((succ^[k]) u)
      omega

/-- **The trade-off.**  If some variable is written at most `c` times in a plan satisfying the
chain, then the whole plan has length at most `n * (c + n - 1)`. -/
theorem length_le_of_wcnt_le (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) (c : ℕ) (u₀ : Fin n)
    (hu₀ : wcnt π u₀ ≤ c) :
    π.length ≤ n * (c + (n - 1)) := by
  have hu : ∀ u : Fin n, wcnt π u ≤ c + (n - 1) := by
    intro u
    obtain ⟨k, hk, heq⟩ := exists_iterate_eq (by omega : 1 ≤ n) u u₀
    have h := wcnt_iterate hchain u k
    rw [heq] at h
    omega
  have hsum : π.length = ∑ u : Fin n, wcnt π u := by
    rw [← sum_countP_writesB π]
    exact Finset.sum_congr rfl (fun u _ => by
      rw [wcnt, List.countP_eq_length_filter])
  rw [hsum]
  calc ∑ u : Fin n, wcnt π u ≤ ∑ _u : Fin n, (c + (n - 1)) :=
        Finset.sum_le_sum (fun u _ => hu u)
    _ = n * (c + (n - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Machine-checked form of the reduction.**  On a closed track, a plan that writes some
variable at most twice and satisfies the chain is no longer than `n^2 + n`. -/
theorem exists_plan_le_sq_add_of_wcnt_two {T : Task (Fin n)} (hn : 2 ≤ n)
    (hT : ClosedTrack T) (hsol : T.Solvable) (u₀ : Fin n) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      (wcnt π u₀ ≤ 2 → π.length ≤ n * (2 + (n - 1))) := by
  obtain ⟨π, hsolπ, hlen, hchain⟩ := exists_shortest_chain hn hT hsol
  exact ⟨π, hsolπ, hlen, fun hc => length_le_of_wcnt_le hn hchain 2 u₀ hc⟩

end M7Profile

end Strips11

#print axioms Strips11.M7Profile.exists_shortest_chain
#print axioms Strips11.M7Profile.length_le_of_wcnt_le
#print axioms Strips11.M7Profile.exists_plan_le_sq_add_of_wcnt_two
