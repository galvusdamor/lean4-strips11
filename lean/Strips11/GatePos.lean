/-
  DIRECTION 4 of swarm `smw9a82wy` (`m2`): the `k = 1` case, and more.

  `M2Delta.minLen_le_sq_add_cycle_writes` (8 hypotheses: `SrcMap T g`, `NoGate T`,
  `NoSelf T`, `T.Valid T.init pi`, `NoIdle T.init pi`, `pi.length = minLen T`,
  `B`, `hB`) bounds `minLen T` by `n^2 + n*B`.  `NoGate` is the hypothesis that fails
  on `ringT`, and the only failure it admits is a GATE PAIR: two distinct actions with
  one precondition literal.  This file replaces `NoGate` by a POSITIONAL hypothesis:

      GatePos T v0 :  every pair of distinct actions of T that share their precondition
                      literal writes the position v0

  (one "gate position", any number of gate pairs) and adds the requirement that `v0`
  lies on a `g`-cycle.  Under those the bound `minLen T <= n^2 + n*B` holds UNCHANGED:
  the gate charge is ZERO.  This strictly generalises `M2Delta` (`NoGate` implies
  `GatePos T v0` for every `v0`, and a self-map of `Fin n` always has a cycle point),
  and it covers `ringT`, whose single gate pair writes position `0` and whose source
  map `predV` is one `n`-cycle.  `ringT_in_class` below is the machine-checked
  statement that the class contains that certified extremal family.

  The reason the charge vanishes is exact: `wcnt pi u <= wcnt pi (g u) + 1` is needed
  only at the non-cycle points of the orbit of `u` up to its FIRST cycle point, and no
  iterate there can be the (cycle) gate position.  A gate position OFF the cycles
  keeps its excess; that case is not claimed here.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.M2Delta

set_option maxHeartbeats 1000000

namespace Strips11
namespace M2Gate

open Strips11.M2Delta
open Strips11.Witness
open scoped BigOperators

variable {n : ℕ}

/-! ### The positional gate hypothesis -/

/-- **The gate set**: every pair of DISTINCT actions of `T` sharing a precondition literal
writes a position in `S`.  There may be any number of gate pairs, one per literal and more
than one per position.  `NoGate T` implies this for every `S` (vacuously); `ringT L`
satisfies it with `S = {0}`. -/
def GateSet (T : Task (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → a.eff.var ∈ S

/-- The one-position form of `GateSet`. -/
def GatePos (T : Task (Fin n)) (v0 : Fin n) : Prop := GateSet T {v0}

/-- `GatePos` unfolded. -/
theorem gatePos_iff {T : Task (Fin n)} {v0 : Fin n} :
    GatePos T v0 ↔ ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → a.eff.var = v0 := by
  constructor
  · intro h a ha b hb hpre hne
    have := h a ha b hb hpre hne
    simpa using this
  · intro h a ha b hb hpre hne
    have := h a ha b hb hpre hne
    simpa using this

/-- `NoGate` is the special case "no gate position at all". -/
theorem gateSet_of_noGate {T : Task (Fin n)} (h : NoGate T) (S : Finset (Fin n)) :
    GateSet T S :=
  fun a ha b hb hpre hne => absurd (h a ha b hb hpre) hne

/-- `NoGate` implies the one-position form. -/
theorem gatePos_of_noGate {T : Task (Fin n)} (h : NoGate T) (v0 : Fin n) : GatePos T v0 :=
  gateSet_of_noGate h {v0}

/-! ### Idleness of a repeated write, with the gate hypothesis isolated -/

/-- A "dangling" write, restated so that the idleness lemma below can use it: the last
step of `rho` writing `v` or `g v` writes `v`. -/
theorem idle_of_eq {s : State (Fin n)} {α β : List (Action (Fin n))} {a b : Action (Fin n)}
    {v : Fin n} (hab : a = b) (hav : a.eff.var = v) (hβv : ∀ z ∈ β, z.eff.var ≠ v) :
    step (run s (α ++ a :: β)) b = run s (α ++ a :: β) := by
  have hvalEq : a.eff.val = b.eff.val := by rw [hab]
  have hbv : b.eff.var = v := by rw [← hab]; exact hav
  have hsame : run s (α ++ a :: β) b.eff.var = b.eff.val := by
    rw [hbv]
    have hunch : run s (α ++ a :: β) v = step (run s α) a v := by
      rw [Bounds.run_append]
      exact run_eq_of_forall_ne β (step (run s α) a) v hβv
    rw [hunch, ← hav, step, State.set_same, hvalEq]
  show (run s (α ++ a :: β)).set b.eff = run s (α ++ a :: β)
  exact State.set_eq_self (s := run s (α ++ a :: β)) (l := b.eff) hsame

/-! ### The re-feed inequality away from the gate position -/

/-- **The per-position re-feed inequality off the gate position.**  If all gate pairs of
`T` write `v0`, then for every `u ≠ v0` every no-idle plan writes `u` at most once more
often than its source `g u`.  This is `M2Delta.wcnt_le_source` with the two uses of
`NoGate` replaced by `GatePos`. -/
theorem wcnt_le_source_of_notMem {T : Task (Fin n)} {g : Fin n → Fin n} {S : Finset (Fin n)}
    (hsrc : SrcMap T g) (hgs : GateSet T S) (hself : NoSelf T)
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hv : T.Valid s π) (hid : NoIdle s π) {u : Fin n} (hu : u ∉ S) :
    wcnt π u ≤ wcnt π (g u) + 1 := by
  by_cases hgv : g u = u
  · rw [hgv]
    omega
  have key : ∀ (ρ : List (Action (Fin n))) (s : State (Fin n)), T.Valid s ρ → NoIdle s ρ →
      ((¬ Dangle g u ρ) → wcnt ρ u ≤ wcnt ρ (g u)) ∧
      (wcnt ρ u ≤ wcnt ρ (g u) + 1) := by
    intro ρ
    induction ρ using List.reverseRecOn with
    | nil =>
        intro s _ _
        refine ⟨?_, ?_⟩ <;> simp [wcnt_nil]
    | append_singleton p a ih =>
        intro s hvρ hidρ
        have hsplit := (Bounds.valid_append T s p [a]).mp (by simpa using hvρ)
        have hvp : T.Valid s p := hsplit.1
        have hvlast : T.Valid (run s p) [a] := hsplit.2
        have hmem : a ∈ T.acts := hvlast.1
        have hnid : NoIdle s p := M2Delta.noIdle_append_left p [a] s (by simpa using hidρ)
        obtain ⟨ih1, ih2⟩ := ih s hvp hnid
        have hcount : wcnt (p ++ [a]) u = wcnt p u + (if a.eff.var = u then 1 else 0) := by
          simp only [wcnt, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases h : a.eff.var = u <;> simp [h]
        have hcountg : wcnt (p ++ [a]) (g u) =
            wcnt p (g u) + (if a.eff.var = g u then 1 else 0) := by
          simp only [wcnt, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases h : a.eff.var = g u <;> simp [h]
        constructor
        · -- with no dangling write the two counts are matched
          intro hno
          rw [hcountg, hcount]
          by_cases hav : a.eff.var = u
          · exfalso
            exact hno ⟨p, a, [], by simp, hav, by simp, by simp⟩
          · by_cases hgw : a.eff.var = g u
            · rw [if_neg hav, if_pos hgw]
              omega
            · have hno' : ¬ Dangle g u p := by
                intro ⟨q, c, β, heq, hcv, h1, h2⟩
                refine hno ⟨q, c, β ++ [a], ?_, hcv, ?_, ?_⟩
                · simp [heq]
                · intro z hz
                  rcases List.mem_append.mp hz with hz | hz
                  · exact h1 z hz
                  · rw [List.mem_singleton.mp hz]; exact hav
                · intro z hz
                  rcases List.mem_append.mp hz with hz | hz
                  · exact h2 z hz
                  · rw [List.mem_singleton.mp hz]; exact hgw
              have hp := ih1 hno'
              rw [if_neg hav, if_neg hgw]
              omega
        · -- the sharp count: a dangling write must be a gate write, hence idle
          rw [hcountg, hcount]
          by_cases hav : a.eff.var = u
          · have hgw : ¬ (a.eff.var = g u) := by rw [hav]; exact fun h => hgv h.symm
            have hno' : ¬ Dangle g u p := by
              intro ⟨q, c, β, heq, hcv, h1, h2⟩
              have he : q ++ c :: β ++ a :: ([] : List (Action (Fin n))) = p ++ [a] := by
                simp [heq]
              have hV : T.Valid s (q ++ c :: β ++ a :: ([] : List (Action (Fin n)))) := by
                rw [he]; simpa using hvρ
              have hvρ' : T.Valid s (q ++ c :: β ++ [a]) := by rw [he]; exact hvρ
              have hsplit' : T.Valid s (q ++ c :: β) ∧ T.Valid (run s (q ++ c :: β)) [a] :=
                (Bounds.valid_append T s (q ++ c :: β) [a]).mp hvρ'
              have hcT : c ∈ T.acts :=
                ((Bounds.valid_append T s q (c :: β)).mp hsplit'.1).2.1
              have haT : a ∈ T.acts := hsplit'.2.1
              have hpre := between_writes_pre_eq hsrc hself hV hcv hav h1 h2
              have hca : c = a := by
                by_contra hne
                exact hu (by rw [← hcv]; exact hgs c hcT a haT hpre hne)
              have hidle : step (run s (q ++ c :: β)) a = run s (q ++ c :: β) :=
                idle_of_eq (v := u) hca hcv h1
              have hnid2 : NoIdle (run s (q ++ c :: β)) [a] := by
                apply M2Delta.noIdle_append_right (q ++ c :: β) [a] s
                rw [← heq]
                simpa using hidρ
              exact hnid2.1 hidle
            have hp := ih1 hno'
            rw [if_pos hav, if_neg hgw]
            omega
          · rw [if_neg hav]
            by_cases hgw : a.eff.var = g u
            · rw [if_pos hgw]; omega
            · rw [if_neg hgw]; omega
  exact (key π s hv hid).2

/-- **Iterating the re-feed inequality**, as long as the orbit avoids the gate position. -/
theorem wcnt_le_iterate_of_notMem {T : Task (Fin n)} {g : Fin n → Fin n} {S : Finset (Fin n)}
    (hsrc : SrcMap T g) (hgs : GateSet T S) (hself : NoSelf T)
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hv : T.Valid s π) (hid : NoIdle s π) {v : Fin n} :
    ∀ k, (∀ j, j < k → g^[j] v ∉ S) → wcnt π v ≤ wcnt π (g^[k] v) + k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hall
      have hstep := wcnt_le_source_of_notMem hsrc hgs hself hv hid
        (u := g^[k] v) (hall k (Nat.lt_succ_self k))
      have hg : g^[k+1] v = g (g^[k] v) :=
        ((by rw [Function.iterate_succ_apply'] : g (g^[k] v) = g^[k+1] v)).symm
      rw [hg]
      have := ih (fun j hj => hall j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      omega

variable {n : ℕ}

/-- The distance from a position to the `g`-cycles: the LEAST `k` with `g^[k] v` a cycle point. -/
noncomputable def cycleDepth (g : Fin n → Fin n) (v : Fin n) : ℕ := by
  classical
  exact Nat.find (exists_cycle_iterate g v)

theorem cycleDepth_le (g : Fin n → Fin n) (v : Fin n) : cycleDepth g v ≤ n - 1 := by
  classical
  exact (Nat.find_spec (exists_cycle_iterate g v)).1

theorem isCyclePoint_cycleDepth (g : Fin n → Fin n) (v : Fin n) :
    IsCyclePoint g (g^[cycleDepth g v] v) := by
  classical
  exact (Nat.find_spec (exists_cycle_iterate g v)).2

/-- Before `cycleDepth` no iterate is a cycle point. -/
theorem not_isCyclePoint_of_lt_cycleDepth (g : Fin n → Fin n) (v : Fin n) {j : ℕ}
    (hj : j < cycleDepth g v) : ¬ IsCyclePoint g (g^[j] v) := by
  classical
  intro hc
  have h1 : j ≤ n - 1 := by have h2 := cycleDepth_le g v; omega
  exact Nat.find_min (exists_cycle_iterate g v) hj ⟨h1, hc⟩

/-- **The excess** of a position: how much the re-feed inequality `wcnt u <= wcnt (g u) + 1`
over-counts at `u` on the plan `pi`.  It is `0` at every non-gate position (`excess_eq_zero`). -/
def excess (π : List (Action (Fin n))) (g : Fin n → Fin n) (u : Fin n) : ℕ :=
  wcnt π u - (wcnt π (g u) + 1)

theorem wcnt_le_source_add_excess (π : List (Action (Fin n))) (g : Fin n → Fin n)
    (u : Fin n) : wcnt π u ≤ wcnt π (g u) + 1 + excess π g u := by
  unfold excess
  omega

/-- **The excess vanishes off the gate positions.** -/
theorem excess_eq_zero {T : Task (Fin n)} {g : Fin n → Fin n} {S : Finset (Fin n)}
    (hsrc : SrcMap T g) (hgs : GateSet T S) (hself : NoSelf T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hv : T.Valid s π) (hid : NoIdle s π)
    {u : Fin n} (hu : u ∉ S) : excess π g u = 0 := by
  have h := wcnt_le_source_of_notMem hsrc hgs hself hv hid hu
  unfold excess
  omega

/-- **Iterating with the excess charged at every step**, for ANY task: the only inequality used
is `wcnt u <= wcnt (g u) + 1 + excess u`, which is arithmetic. -/
theorem wcnt_le_iterate_add_excess (π : List (Action (Fin n))) (g : Fin n → Fin n)
    (v : Fin n) : ∀ k, wcnt π v ≤
      wcnt π (g^[k] v) + k + (Finset.range k).sum (fun j => excess π g (g^[j] v)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := wcnt_le_source_add_excess π g (g^[k] v)
      have hg : g^[k+1] v = g (g^[k] v) :=
        ((by rw [Function.iterate_succ_apply'] : g (g^[k] v) = g^[k+1] v)).symm
      rw [hg, Finset.sum_range_succ]
      omega

/-- **THE ACCOUNTING THEOREM.**  The gate hypothesis does not have to be `NoGate` nor even
positional: the exact obstruction to `minLen <= n^2 + n*B` is the sum of the excesses over the
pre-cycle orbits.  With the excess supported on the gate positions (`excess_eq_zero`) the gate
charge is `sum over gate positions u of  excess u * #{v : u lies on the pre-cycle orbit of v}`. -/
theorem minLen_le_sq_add_cycle_writes_add_excess {T : Task (Fin n)} {g : Fin n → Fin n}
    {S : Finset (Fin n)} (hsrc : SrcMap T g) (hgs : GateSet T S) (hself : NoSelf T)
    {π : List (Action (Fin n))} (hval : T.Valid T.init π) (hno : NoIdle T.init π)
    (hlen : π.length = minLen T) (B : ℕ) (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * n + n * B +
      ∑ v : Fin n, (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v)) := by
  have hchain : ∀ v : Fin n, wcnt π v ≤ wcnt π (g^[cycleDepth g v] v) + cycleDepth g v +
      (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v)) :=
    fun v => wcnt_le_iterate_add_excess π g v (cycleDepth g v)
  have h1 : (∑ v : Fin n, wcnt π (g^[cycleDepth g v] v)) ≤ n * B := by
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) =>
      hB (g^[cycleDepth g v] v) (isCyclePoint_cycleDepth g v))
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using this
  have h2 : (∑ v : Fin n, cycleDepth g v) ≤ n * n := by
    have hK : ∀ v : Fin n, cycleDepth g v ≤ n := by
      intro v; have h3 := cycleDepth_le g v; omega
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hK v)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using this
  have hsum : (∑ v : Fin n, (wcnt π (g^[cycleDepth g v] v) + cycleDepth g v +
      (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v)))) =
      (∑ v : Fin n, wcnt π (g^[cycleDepth g v] v)) + (∑ v : Fin n, cycleDepth g v) +
      ∑ v : Fin n, (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc minLen T = ∑ v : Fin n, wcnt π v := by rw [← hlen, sum_wcnt]
    _ ≤ ∑ v : Fin n, (wcnt π (g^[cycleDepth g v] v) + cycleDepth g v +
          (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v))) :=
        Finset.sum_le_sum (fun v _ => hchain v)
    _ = _ := hsum
    _ ≤ n * B + n * n + ∑ v : Fin n,
          (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v)) := by omega
    _ = n * n + n * B + ∑ v : Fin n,
          (Finset.range (cycleDepth g v)).sum (fun j => excess π g (g^[j] v)) := by omega

/-- **THE CLASS BOUND WITHOUT `NoGate`.**  If all gate pairs of `T` write one position
`v0` that lies on a `g`-cycle, and `T` has one source per position and no self-read, then
a shortest no-idle plan is at most `n^2 + n*B`, where `B` bounds the write count at the
`g`-cycle points.  The gate charge is zero. -/
theorem minLen_le_sq_add_cycle_writes_of_gateSet {T : Task (Fin n)} {g : Fin n → Fin n}
    {S : Finset (Fin n)} (hsrc : SrcMap T g) (hgs : GateSet T S)
    (hcyc : ∀ u ∈ S, IsCyclePoint g u)
    (hself : NoSelf T) {π : List (Action (Fin n))} (hval : T.Valid T.init π)
    (hno : NoIdle T.init π) (hlen : π.length = minLen T) (B : ℕ)
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * n + n * B := by
  classical
  have hex : ∀ v : Fin n, ∃ k : ℕ, k ≤ n - 1 ∧ IsCyclePoint g (g^[k] v) :=
    fun v => exists_cycle_iterate g v
  let kk : Fin n → ℕ := fun v => Nat.find (hex v)
  have hspec : ∀ v : Fin n, kk v ≤ n - 1 ∧ IsCyclePoint g (g^[kk v] v) := by
    intro v
    exact Nat.find_spec (hex v)
  have hmin : ∀ (v : Fin n) (j : ℕ), j < kk v → ¬ IsCyclePoint g (g^[j] v) := by
    intro v j hj hc
    have h1 : j ≤ n - 1 := by have h2 := (hspec v).1; omega
    exact Nat.find_min (hex v) hj ⟨h1, hc⟩
  have hnotgate : ∀ (v : Fin n) (j : ℕ), j < kk v → g^[j] v ∉ S := by
    intro v j hj hmem
    exact hmin v j hj (hcyc (g^[j] v) hmem)
  have hchain : ∀ v : Fin n, wcnt π v ≤ wcnt π (g^[kk v] v) + kk v :=
    fun v => wcnt_le_iterate_of_notMem hsrc hgs hself hval hno (v := v) (kk v)
      (fun j hj => hnotgate v j hj)
  have h1 : (∑ v : Fin n, wcnt π (g^[kk v] v)) ≤ n * B := by
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) =>
      hB (g^[kk v] v) (hspec v).2)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using this
  have h2 : (∑ v : Fin n, kk v) ≤ n * n := by
    have hK : ∀ v : Fin n, kk v ≤ n := by
      intro v; have h3 := (hspec v).1; omega
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hK v)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using this
  calc minLen T = π.length := hlen.symm
    _ = ∑ v : Fin n, wcnt π v := (sum_wcnt π).symm
    _ ≤ ∑ v : Fin n, (wcnt π (g^[kk v] v) + kk v) := Finset.sum_le_sum (fun v _ => hchain v)
    _ = (∑ v : Fin n, wcnt π (g^[kk v] v)) + ∑ v : Fin n, kk v := Finset.sum_add_distrib
    _ ≤ n * B + n * n := by omega
    _ = n * n + n * B := by omega

/-- **The one-position corollary** of the gate-set bound. -/
theorem minLen_le_sq_add_cycle_writes_of_gatePos {T : Task (Fin n)} {g : Fin n → Fin n}
    {v0 : Fin n} (hsrc : SrcMap T g) (hgp : GatePos T v0) (hcyc : IsCyclePoint g v0)
    (hself : NoSelf T) {π : List (Action (Fin n))} (hval : T.Valid T.init π)
    (hno : NoIdle T.init π) (hlen : π.length = minLen T) (B : ℕ)
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * n + n * B :=
  minLen_le_sq_add_cycle_writes_of_gateSet (S := {v0}) hsrc
    (fun a ha b hb hpre hne => by
      have h := hgp a ha b hb hpre hne
      simpa using h)
    (fun u hu => by
      have h : u = v0 := by simpa using hu
      rwa [h])
    hself hval hno hlen B hB

#print axioms Strips11.M2Gate.gateSet_of_noGate
#print axioms Strips11.M2Gate.idle_of_eq
#print axioms Strips11.M2Gate.wcnt_le_source_of_notMem
#print axioms Strips11.M2Gate.wcnt_le_iterate_of_notMem
#print axioms Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gateSet
#print axioms Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gatePos

namespace RingInstance

open Strips11.M2Delta
open Strips11.Witness
open Strips11.M7Ring
open Strips11.M2Delta.RingObstruction

variable (L : ℕ)

/-! ### `ringT` satisfies the positional gate hypothesis -/

/-- Every action of `ringT` is `writeFrom v i` for some value and index. -/
theorem exists_writeFrom {a : Action (Fin (L+1))} (ha : a ∈ (ringT L).acts) :
    ∃ (v : Bool) (i : Fin (L+1)), a = writeFrom L v i := by
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact ⟨true, i, hi.symm⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact ⟨false, i, hi.symm⟩

/-- The value a positive-index write reads is the value it writes; the two gate actions
read `(lastV, false)` regardless. -/
theorem writeFrom_pre_val_pos {v : Bool} {i : Fin (L+1)} (h : i.val ≠ 0) :
    (writeFrom L v i).pre.val = v := by
  unfold writeFrom
  rw [if_neg h]

/-- **The gate pair is the only source of shared preconditions.**  Two distinct actions of
`ringT` with one precondition literal both write the position `0`. -/
theorem writeFrom_gate {va vb : Bool} {ia ib : Fin (L+1)}
    (hpre : (writeFrom L va ia).pre = (writeFrom L vb ib).pre)
    (hne : writeFrom L va ia ≠ writeFrom L vb ib) : ia.val = 0 := by
  by_contra h0
  have hvar : predV L ia = predV L ib := by
    rw [← writeFrom_pre_var L va ia, ← writeFrom_pre_var L vb ib]
    exact congrArg Lit.var hpre
  by_cases h1 : ib.val = 0
  · rw [show predV L ia = (⟨ia.val - 1, by omega⟩ : Fin (L+1)) from by
          unfold predV; rw [if_neg h0],
        show predV L ib = lastV L from by unfold predV; rw [if_pos h1]] at hvar
    have := congrArg Fin.val hvar
    simp only [lastV_val] at this
    omega
  · rw [show predV L ia = (⟨ia.val - 1, by omega⟩ : Fin (L+1)) from by
          unfold predV; rw [if_neg h0],
        show predV L ib = (⟨ib.val - 1, by omega⟩ : Fin (L+1)) from by
          unfold predV; rw [if_neg h1]] at hvar
    have hiv : ia.val = ib.val := by
      have := congrArg Fin.val hvar
      simp at this
      omega
    have hia : ia = ib := Fin.ext hiv
    have hva : va = vb := by
      have hv2 := congrArg Lit.val hpre
      rw [writeFrom_pre_val_pos (L := L) (v := va) (i := ia) h0,
        writeFrom_pre_val_pos (L := L) (v := vb) (i := ib) h1] at hv2
      exact hv2
    exact hne (by rw [hia, hva])

/-- Two distinct actions of `ringT` with one precondition literal BOTH write position `0`:
so the only gate pair is `{gateOne, gateZero}`. -/
theorem gate_pair_both {va vb : Bool} {ia ib : Fin (L+1)}
    (hpre : (writeFrom L va ia).pre = (writeFrom L vb ib).pre)
    (hne : writeFrom L va ia ≠ writeFrom L vb ib) : ia.val = 0 ∧ ib.val = 0 :=
  ⟨writeFrom_gate L hpre hne, writeFrom_gate L hpre.symm (fun h => hne h.symm)⟩

/-- **`ringT` is in the class with `v0 = 0`**: one gate pair, and it writes position `0`. -/
theorem gatePos_ringT : GatePos (ringT L) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) := by
  rw [gatePos_iff]
  intro a ha b hb hpre hne
  obtain ⟨va, ia, rfl⟩ := exists_writeFrom L ha
  obtain ⟨vb, ib, rfl⟩ := exists_writeFrom L hb
  have hia : ia.val = 0 := writeFrom_gate L hpre hne
  rw [writeFrom_eff]
  exact Fin.ext (by simpa using hia)

/-- **One source per position for `ringT`**, with the explicit source map `predV`. -/
theorem srcMap_ringT : SrcMap (ringT L) (predV L) := fun a ha => ringT_pre_eq L ha

/-! ### `0` is on a `predV`-cycle -/

/-- The `predV`-orbit of `0` walks the ring backwards: after `k+1` steps it is `L - k`. -/
theorem predV_iterate_zero : ∀ (k : ℕ), k ≤ L →
    (predV L)^[k+1] (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) = ⟨L - k, by omega⟩
  | 0, _ => by
      show predV L ⟨0, Nat.succ_pos L⟩ = (⟨L - 0, by omega⟩ : Fin (L+1))
      unfold predV
      rw [if_pos rfl]
      exact Fin.ext (by simp [lastV])
  | k + 1, hk => by
      have h1 : (predV L)^[k+1+1] (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) =
          predV L ((predV L)^[k+1] (⟨0, Nat.succ_pos L⟩)) :=
        Function.iterate_succ_apply' _ _ _
      rw [h1, predV_iterate_zero k (by omega)]
      show predV L (⟨L - k, by omega⟩ : Fin (L+1)) = (⟨L - (k+1), by omega⟩ : Fin (L+1))
      have hpos : (L - k) ≠ 0 := by omega
      unfold predV
      rw [if_neg hpos]
      exact Fin.ext (by simp; omega)

/-- The gate position of `ringT` lies on the source cycle. -/
theorem isCyclePoint_predV_zero :
    IsCyclePoint (predV L) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) := by
  refine ⟨L + 1, by omega, ?_⟩
  have h := predV_iterate_zero L L le_rfl
  simpa using h

/-! ### The certified shortest plan, and its write profile -/

/-- Counting writes of an appended list. -/
theorem wcnt_append {n : ℕ} (p q : List (Action (Fin n))) (v : Fin n) :
    wcnt (p ++ q) v = wcnt p v + wcnt q v := by
  simp only [wcnt, List.filter_append, List.length_append]

/-- Counting one appended step. -/
theorem wcnt_append_singleton {n : ℕ} (p : List (Action (Fin n))) (a : Action (Fin n))
    (v : Fin n) : wcnt (p ++ [a]) v = wcnt p v + (if a.eff.var = v then 1 else 0) := by
  simp only [wcnt, List.filter_append, List.filter_cons, List.filter_nil, List.length_append,
    List.length_cons]
  by_cases h : a.eff.var = v <;> simp [h]

/-- **The wave writes each of the positions `0, ..., m-1` exactly once.** -/
theorem wcnt_wave (v : Bool) : ∀ (m : ℕ) (hm : m ≤ L) (j : Fin (L+1)),
    wcnt (wave L v m hm) j = if j.val < m then 1 else 0
  | 0, _, j => by simp [wave, wcnt]
  | m + 1, hm, j => by
      show wcnt (wave L v m (by omega) ++ [writeFrom L v ⟨m, by omega⟩]) j = _
      rw [wcnt_append_singleton, writeFrom_eff, wcnt_wave v m (by omega) j]
      by_cases hj : j.val < m
      · have hne : ¬ ((⟨m, by omega⟩ : Fin (L+1)) = j) := by
          intro he
          have hv := congrArg Fin.val he
          simp at hv
          omega
        rw [if_pos hj, if_neg hne, if_pos (by omega)]
      · by_cases hje : j.val = m
        · have he : ((⟨m, by omega⟩ : Fin (L+1)) = j) := Fin.ext (by simp [hje])
          rw [if_neg hj, if_pos he, if_pos (by omega)]
        · have hne : ¬ ((⟨m, by omega⟩ : Fin (L+1)) = j) := by
            intro he
            have hv := congrArg Fin.val he
            simp at hv
            omega
          rw [if_neg hj, if_neg hne, if_neg (by omega)]

/-- **The write profile of the certified shortest plan of `ringT`**: position `j` is written
`m - j` times by `fullPlan L m`. -/
theorem wcnt_fullPlan : ∀ (m : ℕ) (hm : m ≤ L) (j : Fin (L+1)),
    wcnt (fullPlan L m hm) j = if j.val < m then m - j.val else 0
  | 0, _, j => by simp [fullPlan, wcnt]
  | m + 1, hm, j => by
      show wcnt (wave L (wv L (m+1)) (m+1) (by omega) ++ fullPlan L m (by omega)) j = _
      rw [wcnt_append, wcnt_wave, wcnt_fullPlan m (by omega) j]
      by_cases hj : j.val < m + 1
      · by_cases hj2 : j.val < m
        · rw [if_pos hj2, if_pos hj, if_pos hj]
          omega
        · rw [if_neg hj2, if_pos hj, if_pos hj]
          omega
      · rw [if_neg hj, if_neg (by omega), if_neg hj]

/-- Every step of a plan that changes the state at every index is a no-idle step, in the
recursive form used by `M2Delta`. -/
theorem noIdle_of_forall_eff {T : Task (Fin n)} {π : List (Action (Fin n))} (s : State (Fin n))
    (h : ∀ (i : ℕ) (hi : i < π.length), step (run s (π.take i)) π[i] ≠ run s (π.take i)) :
    NoIdle s π := by
  induction π generalizing s with
  | nil => trivial
  | cons a t ih =>
      refine ⟨?_, ih (step s a) ?_⟩
      · have h0 := h 0 (by simp)
        exact h0
      · intro i hi
        have h1 := h (i + 1) (by simpa using hi)
        simpa only [List.take_succ_cons, List.getElem_cons_succ, run] using h1

/-- **Padding control**, in the form used here: a shortest plan of any task has no idle step.
This is `Strips11.Bounds.shortest_plan_no_noop` (2 explicit hypotheses) converted to the
recursive predicate `M2Delta.NoIdle`. -/
theorem noIdle_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) : NoIdle T.init π :=
  noIdle_of_forall_eff (T := T) T.init (Bounds.shortest_plan_no_noop T hπ hlen)

/-- The certified shortest plan writes every position at most `L` times. -/
theorem wcnt_fullPlan_le (j : Fin (L+1)) :
    wcnt (fullPlan L L le_rfl) j ≤ L := by
  rw [wcnt_fullPlan L L le_rfl j]
  by_cases h : j.val < L
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

/-! ### The corollary: `ringT` obeys the bound with the gate charge zero -/

/-- `fullPlan L L` is a shortest plan of `ringT L`. -/
theorem fullPlan_len_eq_minLen (hL : 1 ≤ L) :
    (fullPlan L L le_rfl).length = minLen (ringT L) := by
  have h1 := fullPlan_len_two L L le_rfl
  have h2 := ringT_minLen L
  omega

/-- **The class contains `ringT`, machine-checked**: one source per position for `predV`, one
gate pair writing the cycle position `0`, no self-read, and a certified shortest plan whose
`g`-cycle write bound is `L`. -/
theorem ringT_in_class (hL : 1 ≤ L) :
    SrcMap (ringT L) (predV L) ∧ GatePos (ringT L) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) ∧
      IsCyclePoint (predV L) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) ∧ NoSelf (ringT L) ∧
      (ringT L).Solves (fullPlan L L le_rfl) ∧
      NoIdle (ringT L).init (fullPlan L L le_rfl) ∧
      (fullPlan L L le_rfl).length = minLen (ringT L) ∧
      ∀ j : Fin (L+1), IsCyclePoint (predV L) j → wcnt (fullPlan L L le_rfl) j ≤ L :=
  ⟨srcMap_ringT L, gatePos_ringT L, isCyclePoint_predV_zero L, noSelf_ringT L hL,
    ringT_solves L,
    noIdle_of_shortest (ringT_solves L) (fullPlan_len_eq_minLen L hL),
    fullPlan_len_eq_minLen L hL, fun j _ => wcnt_fullPlan_le L j⟩

/-- **The `n^2 + n*B` bound on `ringT`, `n = L+1`, `B = L`**: an `O(n^2)` bound on a
certified cyclic extremal family, with no `NoGate` hypothesis anywhere. -/
theorem minLen_ringT_le_sq_add (hL : 1 ≤ L) :
    minLen (ringT L) ≤ (L+1) * (L+1) + (L+1) * L := by
  have hclass := ringT_in_class L hL
  have h := minLen_le_sq_add_cycle_writes_of_gatePos
    (g := predV L) (v0 := (⟨0, Nat.succ_pos L⟩ : Fin (L+1)))
    hclass.1 hclass.2.1 hclass.2.2.1 hclass.2.2.2.1
    (π := fullPlan L L le_rfl) hclass.2.2.2.2.1.1 hclass.2.2.2.2.2.1
    hclass.2.2.2.2.2.2.1 L hclass.2.2.2.2.2.2.2
  simpa using h

/-- The certified shortest plan writes the gate position `0` exactly `L` times. -/
theorem wcnt_fullPlan_zero :
    wcnt (fullPlan L L le_rfl) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) = L := by
  rw [wcnt_fullPlan L L le_rfl]
  by_cases h : ((⟨0, Nat.succ_pos L⟩ : Fin (L+1))).val < L
  · rw [if_pos h]
    simp
  · rw [if_neg h]
    have h2 : ((⟨0, Nat.succ_pos L⟩ : Fin (L+1))).val = 0 := rfl
    omega

/-- The certified shortest plan never writes the source of the gate position. -/
theorem wcnt_fullPlan_last : wcnt (fullPlan L L le_rfl) (lastV L) = 0 := by
  rw [wcnt_fullPlan L L le_rfl]
  rw [if_neg (by simp [lastV])]

/-- The source of position `0` is the last position. -/
theorem predV_zero : predV L (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) = lastV L := by
  unfold predV
  rw [if_pos rfl]

/-- **The excess at `ringT`'s gate position is `L - 1 = n - 2`** on the certified shortest
plan: the gate position is written `L` times and its source not at all. -/
theorem excess_gate_ringT :
    excess (fullPlan L L le_rfl) (predV L) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) = L - 1 := by
  unfold excess
  rw [wcnt_fullPlan_zero, predV_zero L, wcnt_fullPlan_last]

/-- **The re-feed inequality fails on `ringT`'s certified shortest plan** at the gate position,
for every `L >= 2` — and, by `excess_gate_ringT`, it fails by exactly `n - 2`.  Compare
`M2Delta.RingObstruction.ringT_reFeed_fails`, which is the case `n = 3`. -/
theorem ringT_reFeed_fails_shortest (hL : 2 ≤ L) :
    ¬ (wcnt (fullPlan L L le_rfl) (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) ≤
        wcnt (fullPlan L L le_rfl) (predV L (⟨0, Nat.succ_pos L⟩ : Fin (L+1))) + 1) := by
  rw [wcnt_fullPlan_zero, predV_zero, wcnt_fullPlan_last]
  omega

#print axioms Strips11.M2Gate.cycleDepth_le
#print axioms Strips11.M2Gate.not_isCyclePoint_of_lt_cycleDepth
#print axioms Strips11.M2Gate.wcnt_le_iterate_add_excess
#print axioms Strips11.M2Gate.excess_eq_zero
#print axioms Strips11.M2Gate.minLen_le_sq_add_cycle_writes_add_excess
#print axioms Strips11.M2Gate.RingInstance.wcnt_fullPlan_zero
#print axioms Strips11.M2Gate.RingInstance.excess_gate_ringT
#print axioms Strips11.M2Gate.RingInstance.ringT_reFeed_fails_shortest
#print axioms Strips11.M2Gate.RingInstance.noIdle_of_shortest
#print axioms Strips11.M2Gate.RingInstance.gate_pair_both
#print axioms Strips11.M2Gate.RingInstance.exists_writeFrom
#print axioms Strips11.M2Gate.RingInstance.gatePos_ringT
#print axioms Strips11.M2Gate.RingInstance.isCyclePoint_predV_zero
#print axioms Strips11.M2Gate.RingInstance.wcnt_wave
#print axioms Strips11.M2Gate.RingInstance.wcnt_fullPlan
#print axioms Strips11.M2Gate.RingInstance.ringT_in_class
#print axioms Strips11.M2Gate.RingInstance.minLen_ringT_le_sq_add

end RingInstance
end M2Gate
end Strips11

/-! ### Ledger: hypothesis counts, for citation -/

#check @Strips11.M2Delta.minLen_le_sq_add_cycle_writes
#check @Strips11.M2Gate.minLen_le_sq_add_cycle_writes_of_gateSet
#check @Strips11.M2Gate.minLen_le_sq_add_cycle_writes_add_excess
#check @Strips11.M2Gate.wcnt_le_source_of_notMem
#check @Strips11.M2Gate.RingInstance.minLen_ringT_le_sq_add
