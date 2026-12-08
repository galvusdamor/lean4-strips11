/-
  **THE CHAIN REDUCTION FOR THE WIDER `SrcMap` CLASS (single-cycle source map).**

  `M8Ring.ClosedTrack` is the special case `g = pred` of the following, wider class:

      hsrc  :  SrcMap T g          -- every action writing `v` reads the single variable `g v`
      hinj  :  g injective
      hcyc  :  every position is reached from every position by iterating `g`, in `≤ n-1` steps

  i.e. the read->write relation of the task is a FUNCTION whose graph is a single `n`-cycle.
  No `NoGate`, no `GateFree`, no gate charge, no literal rank: `GateScope`'s triviality says the
  gate-free mechanism can only give `n·B` when every position is a cycle point, which is exactly
  this class, so the per-position chain is the only route and it does go through with `succ ↦ g`.

  MAIN RESULTS (standard axioms only, no `sorry`)

      chain_le            : in a plan minimal in (length, relocations) and free of no-ops,
                            `wcnt π (g w) ≤ wcnt π w + 1` at every position
      wcnt_iterate_g      : `wcnt π ((g^[k]) u) ≤ wcnt π u + k`
      length_le_of_chain_g: `π.length ≤ n * (c + (n-1))` as soon as some `u₀` has `wcnt π u₀ ≤ c`
      exists_shortest_chain_srcMap :  every solvable task of the class HAS such a shortest plan
      minLen_le_srcMap_of_chain    :  `minLen T ≤ n * (c + (n-1))`
      closedTrack_srcCycle         :  `ClosedTrack T` is an instance, with `g = pred`
                                   (`n * (c + n - 1)` therefore holds in the whole closed track,
                                    which is `M7Profile.length_le_of_wcnt_le` re-derived through
                                    the wider class)

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.ChainProfile
import Strips11.M2Delta
import Strips11.GateExact

set_option maxHeartbeats 1000000

namespace Strips11

namespace SrcChain

open Strips11.M2Delta (SrcMap NoSelf)

variable {n : ℕ}

/-! ### Write counts -/

/-- The number of steps of the plan that write the variable `v`. -/
def wcnt (π : List (Action (Fin n))) (v : Fin n) : ℕ := (π.filter (writesB v)).length

theorem wcnt_eq_countP (π : List (Action (Fin n))) (v : Fin n) :
    wcnt π v = π.countP (writesB v) := by
  rw [wcnt, List.countP_eq_length_filter]

/-- The total of the write counts is the length of the plan. -/
theorem length_eq_sum_wcnt (π : List (Action (Fin n))) :
    π.length = ∑ v : Fin n, wcnt π v := by
  rw [← sum_countP_writesB π]
  exact Finset.sum_congr rfl (fun v _ => by rw [wcnt, List.countP_eq_length_filter])

/-! ### The predecessor of the closed track, and its two inverse laws -/

/-- The predecessor position `u - 1` on the `n`-cycle (the source map of a closed track). -/
def pred (u : Fin n) : Fin n := ⟨(u.val + n - 1) % n, Nat.mod_lt _ (by have h := u.isLt; omega)⟩

/-- The predecessor of the successor is the identity. -/
theorem pred_succ (u : Fin n) : pred (M7Profile.succ u) = u := by
  refine Fin.ext ?_
  show ((u.val + 1) % n + n - 1) % n = u.val
  have ha : u.val < n := u.isLt
  have h1 : u.val + 1 ≤ n := by omega
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · rw [Nat.mod_eq_of_lt h]
    have he : u.val + 1 + n - 1 = u.val + n := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h2 : (u.val + 1) % n = 0 := by rw [h, Nat.mod_self]
    rw [h2, Nat.zero_add]
    have he : n - 1 = u.val := by omega
    rw [he, Nat.mod_eq_of_lt ha]

/-- The successor of the predecessor is the identity. -/
theorem succ_pred (u : Fin n) : M7Profile.succ (pred u) = u := by
  refine Fin.ext ?_
  show ((u.val + n - 1) % n + 1) % n = u.val
  have ha : u.val < n := u.isLt
  have hn : 0 < n := by omega
  have hmod : ((u.val + n - 1) % n + 1) % n ≡ u.val [MOD n] := by
    have h1 : ((u.val + n - 1) % n + 1) % n ≡ (u.val + n - 1) % n + 1 [MOD n] :=
      Nat.mod_modEq _ _
    have h2 : (u.val + n - 1) % n + 1 ≡ (u.val + n - 1) + 1 [MOD n] :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
    have h3 : (u.val + n - 1) + 1 ≡ u.val [MOD n] := by
      have he : u.val + n - 1 + 1 = u.val + n := by omega
      rw [he]
      show (u.val + n) % n = u.val % n
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    exact h1.trans (h2.trans h3)
  have hmod' : ((u.val + n - 1) % n + 1) % n % n = u.val % n := hmod
  rwa [Nat.mod_mod, Nat.mod_eq_of_lt ha] at hmod'

/-- `pred` is injective. -/
theorem pred_injective : Function.Injective (@pred n) :=
  Function.LeftInverse.injective (g := @M7Profile.succ n) (fun u => succ_pred u)

/-- Every position is reached from every position by iterating `pred`, in at most `n-1` steps. -/
theorem pred_cycle (u v : Fin n) : ∃ k, k ≤ n - 1 ∧ ((@pred n)^[k]) u = v := by
  have hiter : ∀ (k : ℕ) (x : Fin n), ((@pred n)^[k]) ((M7Profile.succ^[k]) x) = x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          ih (M7Profile.succ x), pred_succ]
  have hn1 : 1 ≤ n := by have := u.isLt; omega
  obtain ⟨k, hk, hku⟩ := M7Profile.exists_iterate_eq hn1 v u
  exact ⟨k, hk, by rw [← hku]; exact hiter k v⟩

/-- **The chain in the wider class.**  In a plan that is shortest among those with at most `R`
relocations and free of no-op steps, every position is written at most once more often than the
position that sources it. -/
theorem chain_le (_hn : 2 ≤ n) {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hinj : Function.Injective g) (hself : NoSelf T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) {R : ℕ} (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π) (w : Fin n) :
    wcnt π (g w) ≤ wcnt π w + 1 := by
  have h := writes_le_reloc_read hsol hR hmin hnoop (g w)
  have hconv : (π.filter (relocReadB (g w))).length = wcnt π w := by
    rw [wcnt, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_congr ?_
    intro a ha
    have ha' : a ∈ T.acts := Elim.mem_acts_of_valid hsol.1 a ha
    rw [relocReadB_eq, writesB_eq]
    constructor
    · rintro ⟨h1, -⟩
      have h2 : g a.eff.var = g w := by rw [← hsrc a ha', h1]
      exact hinj h2
    · intro h1
      refine ⟨?_, ?_⟩
      · rw [hsrc a ha', h1]
      · intro h2
        have hns : g w ≠ w := by
          have h3 := hself a ha'
          rw [hsrc a ha', h1] at h3
          exact h3
        exact hns (h2.symm.trans h1)
  rw [hconv] at h
  exact h

/-- Iterating the chain forward along the source map. -/
theorem wcnt_iterate_g {π : List (Action (Fin n))} {g : Fin n → Fin n}
    (hchain : ∀ w : Fin n, wcnt π (g w) ≤ wcnt π w + 1) (u : Fin n) (k : ℕ) :
    wcnt π ((g^[k]) u) ≤ wcnt π u + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hchain ((g^[k]) u)
      omega

/-- **The class bound from one small write count.**  If a plan satisfies the chain and writes some
position at most `c` times, and the source map is a single `n`-cycle, then the plan is no longer
than `n * (c + n - 1)`. -/
theorem length_le_of_chain_g (_hn : 2 ≤ n) {g : Fin n → Fin n} {π : List (Action (Fin n))}
    (hcyc : ∀ u v : Fin n, ∃ k, k ≤ n - 1 ∧ (g^[k]) u = v)
    (hchain : ∀ w : Fin n, wcnt π (g w) ≤ wcnt π w + 1) (c : ℕ) (u₀ : Fin n)
    (hu₀ : wcnt π u₀ ≤ c) :
    π.length ≤ n * (c + (n - 1)) := by
  have hu : ∀ v : Fin n, wcnt π v ≤ c + (n - 1) := by
    intro v
    obtain ⟨k, hk, hkv⟩ := hcyc u₀ v
    have h := wcnt_iterate_g hchain u₀ k
    rw [hkv] at h
    omega
  rw [length_eq_sum_wcnt π]
  calc ∑ v : Fin n, wcnt π v ≤ ∑ _v : Fin n, (c + (n - 1)) :=
        Finset.sum_le_sum (fun v _ => hu v)
    _ = n * (c + (n - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Every solvable task of the wider class has a shortest plan satisfying the chain.** -/
theorem exists_shortest_chain_srcMap (hn : 2 ≤ n) {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hinj : Function.Injective g) (hself : NoSelf T) (hsol : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∀ w : Fin n, wcnt π (g w) ≤ wcnt π w + 1 := by
  classical
  obtain ⟨π₀, hsol₀, hlen₀⟩ := Witness.minLen_spec hsol
  obtain ⟨π, hsolπ, hR, hmin, hnoop⟩ :=
    exists_min_noOpFree T (relocCount π₀) ⟨π₀, hsol₀, le_rfl⟩
  have hlen : π.length = Witness.minLen T := by
    refine le_antisymm ?_ (Witness.minLen_le hsolπ)
    rw [← hlen₀]
    exact hmin π₀ hsol₀ le_rfl
  exact ⟨π, hsolπ, hlen,
    fun w => chain_le hn hsrc hinj hself hsolπ hR hmin hnoop w⟩

/-- **The reduction in the wider class**: a shortest plan with the chain, together with one
position written at most `c` times, bounds `minLen` by `n * (c + n - 1)`. -/
theorem minLen_le_srcMap_of_chain (hn : 2 ≤ n) {T : Task (Fin n)} {g : Fin n → Fin n}
    (hcyc : ∀ u v : Fin n, ∃ k, k ≤ n - 1 ∧ (g^[k]) u = v)
    {π : List (Action (Fin n))} (_hsolπ : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hchain : ∀ w : Fin n, wcnt π (g w) ≤ wcnt π w + 1) (c : ℕ) (u₀ : Fin n)
    (hu₀ : wcnt π u₀ ≤ c) :
    Witness.minLen T ≤ n * (c + (n - 1)) := by
  rw [← hlen]
  exact length_le_of_chain_g hn hcyc hchain c u₀ hu₀

/-- The machine-checked form of the reduction, in the shape used by `M7Profile`: a shortest plan
exists whose length obeys the class bound as soon as one of its write counts is at most `c`. -/
theorem exists_shortest_le_srcMap (hn : 2 ≤ n) {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hinj : Function.Injective g) (hself : NoSelf T)
    (hcyc : ∀ u v : Fin n, ∃ k, k ≤ n - 1 ∧ (g^[k]) u = v) (hsol : T.Solvable)
    (c : ℕ) (u₀ : Fin n) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      (wcnt π u₀ ≤ c → Witness.minLen T ≤ n * (c + (n - 1))) := by
  obtain ⟨π, hsolπ, hlen, hchain⟩ := exists_shortest_chain_srcMap hn hsrc hinj hself hsol
  exact ⟨π, hsolπ, hlen, fun hc => minLen_le_srcMap_of_chain hn hcyc hsolπ hlen hchain c u₀ hc⟩

/-! ### The closed track is an instance -/

/-- A closed track is a task of the wider class, with source map `pred`. -/
theorem closedTrack_srcMap {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) : SrcMap T (@pred n) := by
  intro a ha
  have h := M7Profile.succ_pre hT ha
  rw [← h, pred_succ]

/-- A closed track has no self-write: `pre.var ≠ eff.var` for every action, when `n ≥ 2`. -/
theorem closedTrack_noSelf (hn : 2 ≤ n) {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) :
    NoSelf T := by
  intro a ha hcon
  have h2 := M7Profile.succ_pre hT ha
  have h4 : M7Profile.succ a.eff.var = a.eff.var := by
    rw [← hcon] at h2 ⊢
    exact h2
  exact M7Profile.succ_ne hn a.eff.var h4

/-- **The wider class contains the whole closed track**, with an explicit single-cycle source map:
`g = pred`, injective, and transitive with period `≤ n-1`.  So the whole closed track inherits the
reduction `minLen T ≤ n * (c + n - 1)`, and `M4Gate.gateT` — a certified extremal family — is a
member of the class. -/
theorem closedTrack_srcCycle {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) :
    ∃ g : Fin n → Fin n, SrcMap T g ∧ Function.Injective g ∧
      (∀ u v : Fin n, ∃ k, k ≤ n - 1 ∧ (g^[k]) u = v) :=
  ⟨@pred n, closedTrack_srcMap hT, pred_injective, pred_cycle⟩

/-- **The closed track bound, re-derived through the wider class.**  For any solvable closed track
and any shortest plan carrying the chain, one position written at most `c` times bounds `minLen`
by `n * (c + n - 1)`; at `c = 2` that is `n^2 + n`. -/
theorem closedTrack_minLen_le_of_chain {T : Task (Fin n)} (hn : 2 ≤ n)
    (_hT : M8Ring.ClosedTrack T) {π : List (Action (Fin n))} (hsolπ : T.Solves π)
    (hlen : π.length = Witness.minLen T)
    (hchain : ∀ w : Fin n, wcnt π (@pred n w) ≤ wcnt π w + 1) (c : ℕ) (u₀ : Fin n)
    (hu₀ : wcnt π u₀ ≤ c) :
    Witness.minLen T ≤ n * (c + (n - 1)) :=
  minLen_le_srcMap_of_chain hn pred_cycle hsolπ hlen hchain c u₀ hu₀

/-! ### Where a counterexample to `c2` can live

`c2` needs no hypotheses about the class at all below `minLen = 3n`: if a plan is shorter than `3n`
then, by the write-count identity, some position is written at most twice in it. So a counterexample
to `c2` must be a task with `minLen ≥ 3n` — at `n = 4..7` those are `44, 810, 11898, 22992` of
`5308416, 254803968, 12230590464, 53381378565` tasks respectively (this member's exhaustive
computation, see `REPORT.md`), which is where a search has to look. -/

/-- **Pigeonhole localisation.**  A plan shorter than `3n` writes some position at most twice. -/
theorem exists_wcnt_le_two_of_length_lt {π : List (Action (Fin n))} (h : π.length < 3 * n) :
    ∃ v : Fin n, wcnt π v ≤ 2 := by
  by_contra hcon
  have h3 : ∀ v : Fin n, 3 ≤ wcnt π v := by
    intro v
    by_contra hc
    exact hcon ⟨v, by omega⟩
  have hsum : 3 * n ≤ π.length := by
    rw [length_eq_sum_wcnt π]
    calc 3 * n = ∑ _v : Fin n, 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
      _ ≤ ∑ v : Fin n, wcnt π v := Finset.sum_le_sum (fun v _ => h3 v)
  omega

/-- **`c2` only has to be proved for the tasks with `minLen ≥ 3n`.** -/
theorem c2_of_c2_big
    (hbig : ∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = Witness.minLen T → 3 * n ≤ π.length → ∃ v : Fin n, wcnt π v ≤ 2)
    {T : Task (Fin n)} {π : List (Action (Fin n))} (hsol : T.Solves π)
    (hlen : π.length = Witness.minLen T) :
    ∃ v : Fin n, wcnt π v ≤ 2 := by
  by_cases h : 3 * n ≤ π.length
  · exact hbig T π hsol hlen h
  · exact exists_wcnt_le_two_of_length_lt (by omega)

/-! ### The class contains the certified extremal family `gateT` -/

/-- `gateT L` — the certified extremal cyclic family (`M4Gate.gateT_closed_track_attains`:
one `D`-class, no action rank, `minLen = n(n+3)/2 - 1` at odd `n`) — is a task of the wider
class, with an explicit single-cycle source map.  So the class claimed by the transfer is not
empty of extremal members: `SrcMap T g` with `g` a single cycle is exactly the whole closed
track, `gateT` included. -/
theorem gateT_mem_srcChain (L : ℕ) :
    ∃ g : Fin (L + 1) → Fin (L + 1), SrcMap (M4Gate.gateT L) g ∧ Function.Injective g ∧
      (∀ u v : Fin (L + 1), ∃ k, k ≤ (L + 1) - 1 ∧ (g^[k]) u = v) :=
  closedTrack_srcCycle (M4Gate.gateT_closedTrack (L := L))

end SrcChain

end Strips11

#print axioms Strips11.SrcChain.chain_le
#print axioms Strips11.SrcChain.pred_succ
#print axioms Strips11.SrcChain.succ_pred
#print axioms Strips11.SrcChain.length_le_of_chain_g
#print axioms Strips11.SrcChain.exists_shortest_chain_srcMap
#print axioms Strips11.SrcChain.minLen_le_srcMap_of_chain
#print axioms Strips11.SrcChain.exists_shortest_le_srcMap
#print axioms Strips11.SrcChain.closedTrack_srcCycle

#check @Strips11.SrcChain.gateT_mem_srcChain
#print axioms Strips11.SrcChain.closedTrack_minLen_le_of_chain
#print axioms Strips11.SrcChain.gateT_mem_srcChain
#print axioms Strips11.SrcChain.exists_wcnt_le_two_of_length_lt
#print axioms Strips11.SrcChain.c2_of_c2_big
