/-
  **THE LAP–READ INEQUALITY** — what pays for laps, and why the segment-splice route
  (swarm `smwf8s5kq`, member m14, direction d6) cannot close `PolyPlans` on its own.

  THE CURRENCY.  `Justify.laps π i = lev π i − #(distinct variables on the justification chain
  through i)`.  Every standing target is a bound on this currency or on something it controls:

      `M16Fiber.wcnt_le_terms_add_sum_laps`   wcnt π v ≤ #terminals + Σ_{i∈G} laps π i
      `Justify.lev_le_n_add_laps`             lev π i ≤ n + laps π i

  So the profile problem is exactly: bound the laps of the deepest chains (T1), or bound `lev`
  directly (T2).  This file identifies the quantity that pays for laps — the READ multiplicity —
  and derives the consequences.  It does NOT prove a bound.

  MAIN RESULTS (all axiom-clean, `[propext, Classical.choice, Quot.sound]`).

  §1–§2  The chain calculus.
    `stepAt_val`, `stepAt_inj`, `stepAt_justR`, `stepAt_pre`
        the chain through `i` is the list `k ↦ stepAt π i k`, its positions are pairwise distinct
        (`stepAt_inj`), and `stepAt (k+1)` is the justification witness of `stepAt k`, so it READS
        the variable `stepAt k` writes.
    `count_chainVars_le_rcnt`  (chainVars π i).count w ≤ rcnt π w + 1
        every chain occurrence of `w` except the last is followed by a DISTINCT step reading `w`.
    `sum_count_chainVars`      Σ_{w ∈ dedup} (chainVars).count w = lev π i

  §3  THE LAP–READ INEQUALITY.
    `laps_le_sum_rcnt`   laps π i ≤ Σ_{w ∈ distinct chain variables} rcnt π w
        LAPS ARE PAID BY READS, not by writes.  This is the exact read-side counterpart of the
        fibre inequality: the write currency `wcnt` is paid by reads pointwise
        (`Prov.wcntV_le_rcntV`: wcntV ≤ rcntV + 1), and now the lap currency `laps` is paid by
        reads of the chain's variables anywhere in the plan.
    `lev_le_add_sum_rcnt`     lev π i ≤ n + Σ_{w ∈ distinct chain variables} rcnt π w
    `laps_le_mul_of_read_bound` if every variable of π is read ≤ k times then laps ≤ n·k
    `depth_le_of_read_bound`  … then depth π ≤ n(k+1); `minLen_le_of_read_bound` … then
                              minLen T ≤ n²(k+1)

  §4  THE PROFILE–READ INEQUALITY, and the standing-target ordering.
    `wcnt_le_n_add_sum_rcnt`
        wcnt π v ≤ n + Σ_{i∈G} Σ_{w ∈ chain vars of i} rcnt π w
        the profile is paid by reads of the DEEPEST CHAINS' variables only.
    `sum_rcnt_eq_length`      Σ_w rcnt π w = π.length   (each step reads one variable)
    `wcnt_le_n_add_sum_laps`  wcnt π v ≤ n + Σ_{i∈G} laps π i
        the fibre inequality read backwards.  Consequence: the sum-of-laps hypothesis of
        `M16Fiber.polyPlans_of_sum_laps` is NOT a weakening of the profile bound.  T1 at `c`
        gives the profile at `c+1`; the profile bound gives only Σ_{G} laps ≥ wcnt v − n, i.e. a
        LOWER bound on laps, so T1 is the STRONGER of the two targets, not the weaker.  Recording
        this so that the board's ordering "T1 best" is read as "T1 needs a sum, not a max",
        which is the true content of addendum 333, rather than "T1 is easier than T3".

  §5  Where laps can be spent.
    `chain_repeat_on_dep_cycle`  a variable repeated on a justification chain lies on a `Dep'`-cycle
    `laps_eq_zero_of_forall_noCycle`  a variable-simple chain has zero laps

  §6  Tightness on the champion (computation, exact object, no search).
    `engine10_rcnt_four`      rcnt EngCert10.plan 4 = 26 = wcnt 4 − 1
        on the certified engine at `n = 10` (`minLen = 80 = 8n`, `wcnt 4 = 27 = 4n − 13`) the
        read load of the profile-carrying variable is exactly one less than its write load.  So
        the read currency is not cheaper than the write currency there: any read-based route pays
        the full price of the profile on the extremal instance.

  §7  THE FIBRE BOUND SHARPENED — T1 REPAIRED, NO `+ 1`.
    `fiber_card_le_count`  a `(v, terminal)` fibre has at most `(chainVars of its deepest member).count v`
        elements, NOT `1 + laps`.  This is precisely what the proof of
        `M16Fiber.fiber_card_le_laps` establishes before weakening `count v ≤ 1 + laps`
        (`M7Chain.count_chainVars_le_laps`); extracted here in its sharp form.
    `wcnt_le_sum_chaincount`
        wcnt π v ≤ Σ_{i∈G} (chainVars π i).count v            (G = deepest write per (v,·) fibre)
        — no `#terminals`, no `+ n`, no `+ 1`.
    `polyPlans_of_sum_chaincount (c) (hc)`
        if Σ_{i∈G} (chainVars π i).count v ≤ c·n for every `NoSelf` shortest plan and every `v`,
        then `Witness.PolyPlans` — closed by `P4nRoute.polyPlans_of_noSelf_forall_const c`, i.e. at
        the SAME constant `c` (addendum 333's route needs `c + 1`).

  THE ROUTE TO `PolyPlans` THAT THIS SUPPLIES.
    `polyPlans_of_readBound`  if every shortest plan of every `NoSelf` task on `n ≥ 2` variables
    reads each variable at most `c·n` times, then `Witness.PolyPlans` (polynomial
    `p n = n²(cn+1) + 2`, via `P4nRoute.exists_shortest_profile_of_noSelf_forall`).

  HONEST STATUS — WHY d6 (SEGMENT SPLICE) CANNOT CLOSE THE TARGET.
  The splice move is `M3Splice.exists_shorter_of_agree_of_unwritten`: a block `[i, j)` is
  deletable iff the prefix states at `i` and `j` agree on every variable read in `π.drop j` (and
  on goal variables the suffix never writes).  Shortness therefore says exactly
  (`M3Splice.exists_separator_of_shortest`) that for every `i < j` some variable read in
  `π.drop j` separates the two states.  The counting version of that statement is a statement
  about READS, and `Prov.local_laws_admit_counterexample_shape` shows the read/write payment laws
  are satisfied by a profile growing linearly in the number of steps.  So the splice criterion
  does not decouple from the read-load problem: it *is* the read-load problem.  This file makes
  that precise on the lap side (`laps_le_sum_rcnt`) and shows that on the extremal instance the
  read currency is exactly the write currency (`engine10_rcnt_four`).  A genuine proof must
  therefore consume the goal through geodesy (as `M1Geo` says), not splice blocks locally.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
  The single `decide` is over the concrete 80-step list `EngCert10.plan` — a computation on an
  exact object, not a search space.
-/
import Strips11.M2Gap
import Strips11.M16Fiber
import Strips11.M3Splice
import Strips11.M1Geo
import Strips11.M10Cycle
import Strips11.EngCert9
import Strips11.EngCert11
import Strips11.EngCert12

set_option maxHeartbeats 2000000

namespace Strips11
namespace M14Split

open Strips11.Justify

variable {n : ℕ}

/-! ## §0  Plumbing -/

/-- A step applied to its own effect variable yields the effect value. -/
theorem step_self (s : State (Fin n)) (a : Action (Fin n)) :
    step s a a.eff.var = a.eff.val := State.set_same s a.eff

/-- A run that never writes `v` leaves `v` alone. -/
theorem run_off (s : State (Fin n)) :
    ∀ π : List (Action (Fin n)), (∀ a ∈ π, a.eff.var ≠ v) → run s π v = s v := by
  intro π
  induction π generalizing s with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      have ha : a.eff.var ≠ v := h a (by simp)
      have ht : ∀ b ∈ t, b.eff.var ≠ v := fun b hb => h b (by simp [hb])
      rw [run, ih (step s a) ht, M2Gap.step_off_self a (Ne.symm ha)]

end M14Split
end Strips11

namespace Strips11
namespace M14Split

open Strips11.Justify

variable {n : ℕ}

/-- The step of `π` reached from `i` after `k` iterates of the justification map.  Body copied
from `Justify.chainVars` so that `chainVars π i = List.ofFn (fun k => wvar π (stepAt π i k))` is
definitional. -/
noncomputable def stepAt (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem stepAt_val {π : List (Action (Fin n))} {i : Fin π.length} (k : Fin (lev π i)) :
    rIter π k.1 i = some (stepAt π i k) := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (lev_min π i k.2)
  have h : stepAt π i k = j := M7Chain.Option.get_eq hj _
  rw [h]; exact hj

/-- `chainVars` is the list of variables along `stepAt`. -/
theorem chainVars_eq_ofFn (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => wvar π (stepAt π i k)) := rfl

/-- The chain injects its index set into the plan's positions. -/
theorem stepAt_inj {π : List (Action (Fin n))} {i : Fin π.length} {k k' : Fin (lev π i)}
    (h : stepAt π i k = stepAt π i k') : k = k' := by
  have h1 : lev π i = lev π (stepAt π i k) + k.1 := M7Chain.lev_rIter k.1 (stepAt_val k)
  have h2 : lev π i = lev π (stepAt π i k') + k'.1 := M7Chain.lev_rIter k'.1 (stepAt_val k')
  rw [h] at h1
  exact Fin.ext (by omega)

/-- The successor of a chain step is its justification witness. -/
theorem stepAt_justR {π : List (Action (Fin n))} {i : Fin π.length} (k : ℕ) (hk : k + 1 < lev π i) :
    justR π (stepAt π i ⟨k, by omega⟩) = some (stepAt π i ⟨k + 1, hk⟩) := by
  have h1 : rIter π (k + 1) i = (rIter π k i).bind (justR π) := rIter_succ π k i
  rw [stepAt_val (⟨k, by omega⟩ : Fin (lev π i))] at h1
  rw [stepAt_val (⟨k + 1, hk⟩ : Fin (lev π i))] at h1
  simpa using h1.symm

/-- **THE CHAIN STEP READS ITS PREDECESSOR'S VARIABLE.** -/
theorem stepAt_pre {π : List (Action (Fin n))} {i : Fin π.length} (k : ℕ) (hk : k + 1 < lev π i) :
    (π[(stepAt π i ⟨k + 1, hk⟩).1]'(stepAt π i ⟨k + 1, hk⟩).2).pre.var
      = wvar π (stepAt π i ⟨k, by omega⟩) := by
  have h := (justR_spec (stepAt_justR (π := π) (i := i) k hk)).2.2
  rw [preAt_getElem (stepAt π i ⟨k + 1, hk⟩).2] at h
  exact Option.some.inj h

/-- Number of steps of `π` whose PRECONDITION variable is `w` — the read-multiplicity of `w`. -/
noncomputable def rcnt (π : List (Action (Fin n))) (w : Fin n) : ℕ :=
  (Finset.univ.filter (fun a : Fin π.length => (π[a.1]'a.2).pre.var = w)).card

variable {π : List (Action (Fin n))} {i : Fin π.length}

/-- The chain index set minus its last element, shifted by one. -/
noncomputable def succSet (π : List (Action (Fin n))) (i : Fin π.length) (w : Fin n) :
    Finset (Fin (lev π i)) :=
  Finset.univ.filter (fun k : Fin (lev π i) =>
    wvar π (stepAt π i k) = w ∧ k.1 + 1 < lev π i)

/-- The shift `k ↦ stepAt (k+1)`, totalised by junk `i`. -/
noncomputable def shift (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Fin π.length :=
  if h : k.1 + 1 < lev π i then stepAt π i ⟨k.1 + 1, h⟩ else i

theorem shift_eq (k : Fin (lev π i)) (h : k.1 + 1 < lev π i) :
    shift π i k = stepAt π i ⟨k.1 + 1, h⟩ := dif_pos h

/-- **EVERY CHAIN OCCURRENCE OF `w` EXCEPT THE LAST IS FOLLOWED BY A DISTINCT STEP READING `w`.** -/
theorem succSet_card_le_rcnt (w : Fin n) : (succSet π i w).card ≤ rcnt π w := by
  classical
  have hmaps : Set.MapsTo (shift π i) ↑(succSet π i w)
      ↑(Finset.univ.filter (fun a : Fin π.length => (π[a.1]'a.2).pre.var = w)) := by
    intro k hk
    have hmem := Finset.mem_filter.mp hk
    obtain ⟨hkw, hk1⟩ := hmem.2
    rw [shift_eq k hk1]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [stepAt_pre (π := π) (i := i) k.1 hk1, hkw]
  have hinj : Set.InjOn (shift π i) ↑(succSet π i w) := by
    intro k hk k' hk' heq
    have hk1 : k.1 + 1 < lev π i := (Finset.mem_filter.mp hk).2.2
    have hk1' : k'.1 + 1 < lev π i := (Finset.mem_filter.mp hk').2.2
    rw [shift_eq k hk1, shift_eq k' hk1'] at heq
    have := stepAt_inj (π := π) (i := i) heq
    have h2 : k.1 + 1 = k'.1 + 1 := by
      have := congrArg Fin.val this; simpa using this
    exact Fin.ext (by omega)
  exact Finset.card_le_card_of_injOn (shift π i) hmaps hinj

/-- **THE LAP–READ INEQUALITY, PER VARIABLE.**  A chain occurrence of `w` costs one read of `w`,
plus one for the last occurrence. -/
theorem count_chainVars_le_rcnt (w : Fin n) : (chainVars π i).count w ≤ rcnt π w + 1 := by
  classical
  have hcnt : (chainVars π i).count w
      = (Finset.univ.filter (fun k : Fin (lev π i) => wvar π (stepAt π i k) = w)).card := by
    rw [chainVars_eq_ofFn]
    exact M7Chain.count_ofFn_eq_card _ w
  rw [hcnt]
  set S := Finset.univ.filter (fun k : Fin (lev π i) => wvar π (stepAt π i k) = w) with hS
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun k : Fin (lev π i) => k.1 + 1 < lev π i)
  have hS' : S.filter (fun k : Fin (lev π i) => k.1 + 1 < lev π i) = succSet π i w := by
    rw [hS, succSet, Finset.filter_filter]
  have hbad : (S.filter (fun k : Fin (lev π i) => ¬ (k.1 + 1 < lev π i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    have ha2 : a.1 < lev π i := a.2
    have hb2 : b.1 < lev π i := b.2
    exact Fin.ext (by omega)
  have hle := succSet_card_le_rcnt (π := π) (i := i) w
  rw [← hS'] at hle
  omega

/-- The chain's length is the sum of the multiplicities of its distinct variables. -/
theorem sum_count_chainVars (π : List (Action (Fin n))) (i : Fin π.length) :
    ∑ w ∈ (chainVars π i).dedup.toFinset, (chainVars π i).count w = lev π i := by
  classical
  have hmaps : Set.MapsTo (fun k : Fin (lev π i) => wvar π (stepAt π i k))
      ↑(Finset.univ : Finset (Fin (lev π i)))
      ↑((chainVars π i).dedup.toFinset) := by
    intro k _
    rw [chainVars_eq_ofFn]
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_dedup, List.mem_ofFn]
    exact ⟨k, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun k : Fin (lev π i) => wvar π (stepAt π i k))
    (s := (Finset.univ : Finset (Fin (lev π i))))
    (t := (chainVars π i).dedup.toFinset) hmaps
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [chainVars_eq_ofFn]
  exact M7Chain.count_ofFn_eq_card _ w

/-- **THE LAP–READ INEQUALITY.**  The laps of the justification chain through `i` are paid by the
reads of the chain's VARIABLES anywhere in the plan. -/
theorem laps_le_sum_rcnt (π : List (Action (Fin n))) (i : Fin π.length) :
    laps π i ≤ ∑ w ∈ (chainVars π i).dedup.toFinset, rcnt π w := by
  classical
  have hsum := sum_count_chainVars π i
  have hstep : ∑ w ∈ (chainVars π i).dedup.toFinset, (chainVars π i).count w
      ≤ ∑ w ∈ (chainVars π i).dedup.toFinset, (rcnt π w + 1) :=
    Finset.sum_le_sum (fun w _ => count_chainVars_le_rcnt (π := π) (i := i) w)
  have hdedup : (chainVars π i).dedup.toFinset.card = (chainVars π i).dedup.length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hdedup] at hstep
  have hE := lev_eq_distinct_add_laps π i
  omega

/-- **THE LEVEL–READ INEQUALITY.**  The level (chain length) through `i` is at most the number of
variables plus the total read-multiplicity of the chain's variables. -/
theorem lev_le_add_sum_rcnt (π : List (Action (Fin n))) (i : Fin π.length) :
    lev π i ≤ n + ∑ w ∈ (chainVars π i).dedup.toFinset, rcnt π w := by
  have h1 := lev_eq_distinct_add_laps π i
  have h2 : (chainVars π i).dedup.length ≤ n := dedup_chainVars_le π i
  have h3 := laps_le_sum_rcnt π i
  omega

/-- **READ-SPARSE PLANS HAVE LINEAR DEPTH.**  If every variable of `π` is read at most `k` times,
then every justification chain is at most `n * (k + 1)` long, so `depth π ≤ n * (k + 1)`. -/
theorem depth_le_of_read_bound {π : List (Action (Fin n))} {k : ℕ}
    (hk : ∀ w : Fin n, rcnt π w ≤ k) : depth π ≤ n * (k + 1) := by
  refine Finset.sup_le (fun i _ => ?_)
  have h1 := lev_le_add_sum_rcnt π i
  have h2 : ∑ w ∈ (chainVars π i).dedup.toFinset, rcnt π w
      ≤ (chainVars π i).dedup.toFinset.card * k :=
    Finset.sum_le_card_nsmul _ _ _ (fun w _ => hk w)
  have h3 : (chainVars π i).dedup.toFinset.card ≤ n := by
    rw [List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact dedup_chainVars_le π i
  have : (chainVars π i).dedup.toFinset.card * k ≤ n * k := Nat.mul_le_mul_right k h3
  nlinarith [h1, h2, this]

/-- **READ-SPARSE SOLVABLE TASKS HAVE POLYNOMIAL `minLen`.** -/
theorem minLen_le_of_read_bound {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) {k : ℕ}
    (hk : ∀ w : Fin n, rcnt π w ≤ k) :
    Witness.minLen T ≤ n * (n * (k + 1)) := by
  have hjust := M16Fiber.justified_of_shortest hsol hlen
  have h1 : π.length ≤ n * depth π := length_le_n_mul_depth π hjust
  have h2 : depth π ≤ n * (k + 1) := depth_le_of_read_bound hk
  have : n * depth π ≤ n * (n * (k + 1)) := Nat.mul_le_mul_left n h2
  omega

/-- **THE READ-LOAD ROUTE TO `PolyPlans`.**  If in every shortest plan of every `NoSelf` task on
`n ≥ 2` variables each variable is READ at most `c * n` times, then `PolyPlans`.  The profile
polynomial produced is `p n = n² (c n + 1) + 2`. -/
theorem polyPlans_of_readBound (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ w : Fin n, rcnt π w ≤ c * n) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun m => m * m * (c * m + 1) + 2, ⟨c + 3, 3, fun m => ?_⟩, ?_⟩
  · have h1 : m * m * (c * m + 1) = c * m ^ 3 + m ^ 2 := by ring
    have h2 : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : m ^ 2 ≤ (m + 1) ^ 3 := by
      have : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
        calc (m + 1) ^ 2 = (m + 1) ^ 2 * 1 := by ring
          _ ≤ (m + 1) ^ 2 * (m + 1) ^ 1 := by
                exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
          _ = (m + 1) ^ 3 := by ring
      omega
    have h4 : 2 ≤ 2 * (m + 1) ^ 3 := by
      have : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    nlinarith [h1, h2, h3, h4]
  · intro n T hsol
    by_cases hn : 2 ≤ n
    · have hbound : ∀ T' : Task (Fin n), M2Delta.NoSelf T' →
          ∀ π' : List (Action (Fin n)), T'.Solves π' → π'.length = Witness.minLen T' →
          ∀ v : Fin n, M2Delta.wcnt π' v ≤ n * n * (c * n + 1) := by
        intro T' hT' π' hπ' hlen' v
        have hr := h n hn T' hT' π' hπ' hlen'
        have hjust := M16Fiber.justified_of_shortest hπ' hlen'
        have h1 : π'.length ≤ n * depth π' := length_le_n_mul_depth π' hjust
        have h2 : depth π' ≤ n * (c * n + 1) := depth_le_of_read_bound hr
        have h3 : M2Delta.wcnt π' v ≤ π'.length :=
          List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π'
        have h4 : n * depth π' ≤ n * (n * (c * n + 1)) := Nat.mul_le_mul_left n h2
        have h5 : n * (n * (c * n + 1)) = n * n * (c * n + 1) := by
          rw [Nat.mul_assoc]
        omega
      obtain ⟨π, hπ, hlen, hw⟩ :=
        P4nRoute.exists_shortest_profile_of_noSelf_forall hn
          (fun m => m * m * (c * m + 1)) hbound T hsol
      refine ⟨π, hπ, hlen, fun v => ?_⟩
      have hwv := hw v
      show M2Delta.wcnt π v ≤ n * n * (c * n + 1) + 2
      omega
    · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
      have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
      refine ⟨π, hπ, hlen, fun v => ?_⟩
      have hw : M2Delta.wcnt π v ≤ π.length :=
        List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
      have hn1 : n ≤ 1 := by omega
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      have : π.length ≤ 1 := by omega
      show M2Delta.wcnt π v ≤ n * n * (c * n + 1) + 2
      omega

/-- Read-sparse plans have FLAT chains: at most `n * k` laps, `n` distinct variables. -/
theorem laps_le_mul_of_read_bound {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ}
    (hk : ∀ w : Fin n, rcnt π w ≤ k) : laps π i ≤ n * k := by
  have h1 := laps_le_sum_rcnt π i
  have h2 : ∑ w ∈ (chainVars π i).dedup.toFinset, rcnt π w
      ≤ (chainVars π i).dedup.toFinset.card * k :=
    Finset.sum_le_card_nsmul _ _ _ (fun w _ => hk w)
  have h3 : (chainVars π i).dedup.toFinset.card ≤ n := by
    rw [List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact dedup_chainVars_le π i
  have h4 : (chainVars π i).dedup.toFinset.card * k ≤ n * k := Nat.mul_le_mul_right k h3
  omega

/-! ## §4  The read currency for the profile, and the T1/T3 relation -/

/-- **THE PROFILE–READ INEQUALITY.**  `wcnt π v` is at most `n` plus the total READ multiplicity of
the variables on the deepest `(v, ·)` chains.  This is `M16Fiber.wcnt_le_terms_add_sum_laps` with
every lap summand replaced by the reads that pay for it (`laps_le_sum_rcnt`).  It converts the
profile target into a read-load target on the chain variables only. -/
theorem wcnt_le_n_add_sum_rcnt {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    M2Delta.wcnt π v ≤
      n + ∑ i ∈ G, ∑ w ∈ (chainVars π i).dedup.toFinset, rcnt π w := by
  have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hmem hcover
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    have h2a := card_terms_le_written π hjust
    have h2b := card_written_le π
    omega
  have h3 : ∑ i ∈ G, laps π i
      ≤ ∑ i ∈ G, ∑ w ∈ (chainVars π i).dedup.toFinset, rcnt π w :=
    Finset.sum_le_sum (fun i _ => laps_le_sum_rcnt π i)
  omega

/-- **T1 READ BACKWARDS.**  Every admissible set `G` of deepest chains satisfies
`wcnt π v ≤ n + Σ_{i∈G} laps π i`, i.e. `Σ_{i∈G} laps π i ≥ wcnt π v − n`.  So the sum-of-laps
hypothesis of `M16Fiber.polyPlans_of_sum_laps` is NOT a weakening of the profile bound: it is the
stronger of the two (T1 at `c` gives the profile at `c+1`, and T1 at `c` needs laps that the
profile bound does not control). -/
theorem wcnt_le_n_add_sum_laps {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    M2Delta.wcnt π v ≤ n + ∑ i ∈ G, laps π i := by
  have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hmem hcover
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    have h2a := card_terms_le_written π hjust
    have h2b := card_written_le π
    omega
  omega

/-- **THE READ CURRENCY IS THE WHOLE PLAN.**  Every step reads exactly one variable, so the read
multiplicities sum to the plan length.  Together with `Prov.wcntV_le_rcntV` (`wcnt ≤ rcnt + 1`
per variable and value) this says the read-load bound is not a cheaper currency than the profile
bound: it is the same size. -/
theorem sum_rcnt_eq_length (π : List (Action (Fin n))) : ∑ w : Fin n, rcnt π w = π.length := by
  classical
  have hmaps : Set.MapsTo (fun a : Fin π.length => (π[a.1]'a.2).pre.var)
      ↑(Finset.univ : Finset (Fin π.length)) ↑(Finset.univ : Finset (Fin n)) := by
    intro a _; exact Finset.mem_univ _
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin π.length => (π[a.1]'a.2).pre.var)
    (s := (Finset.univ : Finset (Fin π.length)))
    (t := (Finset.univ : Finset (Fin n))) hmaps
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  rw [hfib]
  rfl

/-- The read multiplicity of a variable is at most the plan length. -/
theorem rcnt_le_length (π : List (Action (Fin n))) (w : Fin n) : rcnt π w ≤ π.length := by
  have h := sum_rcnt_eq_length π
  have := Finset.single_le_sum (f := fun w => rcnt π w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ w)
  omega

/-- **TIGHTNESS ON THE CHAMPION.**  On the certified engine at `n = 10` (minLen `80 = 8n`), the
read multiplicity of the profile-carrying variable `4` is exactly `26 = wcnt 4 − 1`: the
value-refined payment law is an equality there, so the read-load route to the profile pays exactly
the price of the profile itself.  Computation on the concrete 80-step list `EngCert10.plan`
(`decide`, exact object, no search). -/
theorem engine10_rcnt_four : rcnt EngCert10.plan (4 : Fin 10) = 26 := by decide

/-- The same, in the `wcnt`-relative form used by the text (`wcnt 4 = 27`,
`M1Geo.engine10_wcnt_four`). -/
theorem engine10_rcnt_four_eq :
    rcnt EngCert10.plan (4 : Fin 10) = M2Delta.wcnt EngCert10.plan (4 : Fin 10) - 1 := by
  rw [engine10_rcnt_four, M1Geo.engine10_wcnt_four]

/-! ## §5  Where laps come from: repeats on a chain are `Dep'`-cycles -/

/-- The iterates of `stepAt` compose: from chain index `k` one reaches index `k'` in `k' - k` steps. -/
theorem rIter_stepAt {π : List (Action (Fin n))} {i : Fin π.length} {k k' : ℕ}
    (hk : k < lev π i) (hk' : k' < lev π i) (hlt : k ≤ k') :
    rIter π (k' - k) (stepAt π i ⟨k, hk⟩) = some (stepAt π i ⟨k', hk'⟩) := by
  have h1 := rIter_add π k (k' - k) i
  rw [show k + (k' - k) = k' by omega] at h1
  rw [stepAt_val (⟨k', hk'⟩ : Fin (lev π i)), stepAt_val (⟨k, hk⟩ : Fin (lev π i))] at h1
  simpa using h1.symm

/-- **A REPEATED VARIABLE ON A JUSTIFICATION CHAIN LIES ON A `Dep'`-CYCLE.**  So laps — the only
quantity that the profile bound still needs — can be spent only on `Dep'`-cycles; off the cycles
the chain is variable-simple (`M10Cycle.wcnt_le_n_of_noCycle` is the global form). -/
theorem chain_repeat_on_dep_cycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i : Fin π.length} {k k' : ℕ}
    (hk : k < lev π i) (hk' : k' < lev π i) (hlt : k < k')
    (heq : wvar π (stepAt π i ⟨k, hk⟩) = wvar π (stepAt π i ⟨k', hk'⟩)) :
    Relation.TransGen (SelfRank.Dep' T) (wvar π (stepAt π i ⟨k, hk⟩))
      (wvar π (stepAt π i ⟨k, hk⟩)) := by
  have hpos : 0 < k' - k := by omega
  have hri := rIter_stepAt (π := π) (i := i) hk hk' (le_of_lt hlt)
  have h := M10Cycle.transGen_of_rIter hval (k' - k) hpos hri
  rw [← heq] at h
  exact h

/-- No `Dep'`-cycle at any variable of a chain forces the chain to be variable-simple, hence
`laps = 0`. -/
theorem laps_eq_zero_of_forall_noCycle {π : List (Action (Fin n))} {i : Fin π.length}
    (h : Function.Injective (fun k : Fin (lev π i) => wvar π (stepAt π i k))) :
    laps π i = 0 := by
  have hnodup : (List.ofFn (fun k : Fin (lev π i) => wvar π (stepAt π i k))).Nodup :=
    List.nodup_ofFn.mpr h
  rw [← chainVars_eq_ofFn] at hnodup
  have hlen : (chainVars π i).dedup.length = lev π i := by
    rw [List.dedup_eq_self.mpr hnodup, chainVars_length]
  have hE := lev_eq_distinct_add_laps π i
  omega

/-! ## §6  The read load of the champion, `n = 9..12` -/

/-- **THE READ LOAD OF THE CHAMPION IS `4n − 14`** on the certified engines at `n = 9, 10, 11, 12`,
i.e. exactly one less than its WRITE load `4n − 13` (`M8Gate.eng_writes_ge`).  So the read currency
is not cheaper than the write currency on the extremal family: a read-load bound
`rcnt π w ≤ c·n` cannot have `c < 4` either, and `polyPlans_of_readBound` cannot be fed with a
smaller constant than the profile route.  Computation (`decide`) on the concrete in-tree plan lists,
whose shortness is certified in their own modules (`EngCert9.T_minLen`, …, `EngCert12.T_minLen`). -/
theorem engine_read_load_family :
    rcnt EngCert9.plan (4 : Fin 9) = 4 * 9 - 14 ∧
    rcnt EngCert10.plan (4 : Fin 10) = 4 * 10 - 14 ∧
    rcnt EngCert11.plan (4 : Fin 11) = 4 * 11 - 14 ∧
    rcnt EngCert12.plan (4 : Fin 12) = 4 * 12 - 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The matching write-load family, for comparison with `engine_read_load_family`. -/
theorem engine_write_load_family :
    M2Delta.wcnt EngCert9.plan (4 : Fin 9) = 4 * 9 - 13 ∧
    M2Delta.wcnt EngCert10.plan (4 : Fin 10) = 4 * 10 - 13 ∧
    M2Delta.wcnt EngCert11.plan (4 : Fin 11) = 4 * 11 - 13 ∧
    M2Delta.wcnt EngCert12.plan (4 : Fin 12) = 4 * 12 - 13 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §7  The fibre bound sharpened: `count v` on the chain, not `1 + laps` -/

/-- **THE SHARP FIBRE BOUND.**  The `(v, terminal)` fibre of writes of `v` is no larger than the
number of occurrences of `v` on the chain of its deepest member — not `1 + laps`.  This is exactly
what the proof of `M16Fiber.fiber_card_le_laps` establishes before weakening `count v ≤ 1 + laps`.
Consequence: the fibre condition needs `Σ_{i∈G} (chainVars π i).count v ≤ c·n`, and that gives the
profile bound at the SAME `c` rather than `c + 1`. -/
theorem fiber_card_le_count {π : List (Action (Fin n))} {v : Fin n} {t : Fin π.length}
    {i₀ : Fin π.length}
    (hi₀pair : wvar π i₀ = v ∧ M7Chain.termOf π i₀ = t)
    (hmax : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t → lev π i ≤ lev π i₀) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t)).card
      ≤ (chainVars π i₀).count v := by
  classical
  set F := Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t)
    with hF
  rcases Finset.eq_empty_or_nonempty F with hemp | hne
  · rw [hemp]; simp
  have hmaxF : ∀ i ∈ F, lev π i ≤ lev π i₀ := by
    intro i hi
    have h := hi; rw [hF] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact hmax i h.1 h.2
  set S := Finset.univ.filter (fun k : Fin (lev π i₀) => wvar π (stepAt π i₀ k) = v) with hS
  have hcard : F.card ≤ S.card := by
    have hinj : Set.InjOn (fun i : Fin π.length => lev π i₀ - lev π i) ↑F := by
      intro i hi i' hi' heq
      have hiF : i ∈ F := by simpa using hi
      have hi'F : i' ∈ F := by simpa using hi'
      have hl : lev π i ≤ lev π i₀ := hmaxF i hiF
      have hl' : lev π i' ≤ lev π i₀ := hmaxF i' hi'F
      have hpair : wvar π i = v ∧ M7Chain.termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hpair' : wvar π i' = v ∧ M7Chain.termOf π i' = t := by
        have h := hi'F; rw [hF] at h; simpa using h
      have heq' : lev π i₀ - lev π i = lev π i₀ - lev π i' := heq
      have hleveq : lev π i = lev π i' := by omega
      exact M7Chain.eq_of_same_term_lev (hpair.2.trans hpair'.2.symm) hleveq
    have hmaps : Set.MapsTo (fun i : Fin π.length => lev π i₀ - lev π i) ↑F
        ↑(S.image (fun k : Fin (lev π i₀) => k.1)) := by
      intro i hi
      have hiF : i ∈ F := by simpa using hi
      have hl : lev π i ≤ lev π i₀ := hmaxF i hiF
      have hpair : wvar π i = v ∧ M7Chain.termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hlt : lev π i₀ - lev π i < lev π i₀ := by have := lev_pos π i; omega
      refine Finset.mem_image.mpr ⟨⟨lev π i₀ - lev π i, hlt⟩, ?_, rfl⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      have hri : rIter π (lev π i₀ - lev π i) i₀ = some i :=
        M7Chain.rIter_self_of_le (hpair.2.trans hi₀pair.2.symm) hl
      have hsa : stepAt π i₀ ⟨lev π i₀ - lev π i, hlt⟩ = i := by
        have h2 := stepAt_val (π := π) (i := i₀) (⟨lev π i₀ - lev π i, hlt⟩ : Fin (lev π i₀))
        rw [hri] at h2
        exact (Option.some.inj h2).symm
      show wvar π (stepAt π i₀ ⟨lev π i₀ - lev π i, hlt⟩) = v
      rw [hsa]; exact hpair.1
    have h1 := Finset.card_le_card_of_injOn
      (fun i : Fin π.length => lev π i₀ - lev π i) hmaps hinj
    rwa [Finset.card_image_of_injective _ (fun a b h => Fin.ext h)] at h1
  have hScard : S.card = (chainVars π i₀).count v := by
    rw [hS, chainVars_eq_ofFn]
    exact (M7Chain.count_ofFn_eq_card (fun k : Fin (lev π i₀) =>
      wvar π (stepAt π i₀ k)) v).symm
  omega

/-- **THE REPAIRED ROUTE AT `c`, NOT `c + 1`.**  If for every `NoSelf` shortest plan and every `v`
one can point at a set `G` of deepest `v`-writers covering every `(v, ·)` fibre with
`Σ_{i∈G} (chainVars π i).count v ≤ c·n`, then the profile is bounded by `c·n` DIRECTLY — no `+ n`
loss — so `P4nRoute.polyPlans_of_noSelf_forall_const c` closes `PolyPlans` at `c`. -/
theorem wcnt_le_sum_chaincount {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤ ∑ i ∈ G, (chainVars π i).count v := by
  classical
  set A := Finset.univ.filter (fun i : Fin π.length => wvar π i = v) with hA
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (M7Chain.termOf π) ↑A ↑T := by
    intro i _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π i
  have hfib := Finset.card_eq_sum_card_fiberwise (f := M7Chain.termOf π) (s := A) (t := T) hmaps
  have hwc : M2Delta.wcnt π v = A.card := by rw [M7Chain.wcnt_eq_card, hA]
  rw [hwc, hfib]
  have hbound : ∀ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v := by
    intro t _
    rcases Finset.eq_empty_or_nonempty {a ∈ A | M7Chain.termOf π a = t} with hemp | hne
    · rw [hemp]; simp
    · obtain ⟨a₀, ha₀⟩ := hne
      rw [Finset.mem_filter] at ha₀
      obtain ⟨ha₀A, ha₀t⟩ := ha₀
      have ha₀w : wvar π a₀ = v := by rw [hA] at ha₀A; simpa using ha₀A
      obtain ⟨g, hgG, hgt⟩ := hcover a₀ ha₀w
      obtain ⟨hgw, hgmax⟩ := hmem g hgG
      have hgt' : M7Chain.termOf π g = t := hgt.trans ha₀t
      have hmaxg : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t →
          lev π i ≤ lev π g := by
        intro i hi hti
        exact hgmax i hi (by rw [hti, hgt'])
      have hsharp := fiber_card_le_count (π := π) (v := v) (t := t) (i₀ := g) ⟨hgw, hgt'⟩ hmaxg
      have hfeq : {a ∈ A | M7Chain.termOf π a = t}
          = Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) := by
        rw [hA]; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfeq]
      have hgmem : g ∈ G.filter (fun g => M7Chain.termOf π g = t) := by
        rw [Finset.mem_filter]; exact ⟨hgG, hgt'⟩
      exact le_trans hsharp (Finset.single_le_sum (f := fun g => (chainVars π g).count v)
        (fun _ _ => Nat.zero_le _) hgmem)
  have hsum : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card
      ≤ ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v :=
    Finset.sum_le_sum hbound
  have hcollapse : ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v
      = ∑ g ∈ G, (chainVars π g).count v := by
    have hstep : ∀ t : Fin π.length,
        (∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v)
        = ∑ g ∈ G, if M7Chain.termOf π g = t then (chainVars π g).count v else 0 := by
      intro t; rw [Finset.sum_filter]
    have hgT : ∀ g ∈ G, M7Chain.termOf π g ∈ T := by
      intro g _
      rw [hT]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact M7Chain.termOf_isTerm π g
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    rw [Finset.sum_ite_eq T (M7Chain.termOf π g) (fun _ => (chainVars π g).count v)]
    exact if_pos (hgT g hg)
  rw [hcollapse] at hsum
  exact hsum

/-- **T1 SHARPENED, AND IT CLOSES AT THE SAME CONSTANT.**  A bound
`Σ_{i∈G} (chainVars π i).count v ≤ c·n` on the deepest-chain occurrence counts gives `PolyPlans`
at `c` — the `+ 1` in `M16Fiber.polyPlans_of_sum_laps` is not needed. -/
theorem polyPlans_of_sum_chaincount (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, (chainVars π i).count v) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const c hc ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  have h1 := wcnt_le_sum_chaincount (π := π) (v := v) (G := G) hG hcov
  omega

/-- **WHERE THE SHARPENED TARGET SITS.**  A lap-sum bound at `c` gives the chain-occurrence bound at
`c + 1` (because `count v ≤ 1 + laps`, `M7Chain.count_chainVars_le_laps`, and `|G| ≤ n`).  Combined
with `polyPlans_of_sum_chaincount` (chain-occurrence bound at `c` ⟹ profile at `c` and `PolyPlans`)
and `wcnt_le_sum_chaincount` (profile ≤ chain-occurrence sum), the three targets are ordered

    T1 (lap sum) at c  ⟹  T1' (chain-occurrence sum) at c+1  ⟹  T3 (profile) at c+1,

while T3 gives nothing back.  So `T1'` is STRICTLY BETWEEN T1 and T3: it is a weaker hypothesis than
T1 at the same constant, and it delivers `PolyPlans` with no constant loss.  `T1'` is therefore the
sharpest target of the `Σ_{i∈G}` form. -/
theorem sum_chaincount_le_succ_of_sum_laps {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)} {c : ℕ}
    (hsum : ∑ i ∈ G, laps π i ≤ c * n) (hG : G.card ≤ n) :
    ∑ i ∈ G, (chainVars π i).count v ≤ (c + 1) * n := by
  have h1 : ∑ i ∈ G, (chainVars π i).count v ≤ ∑ i ∈ G, (1 + laps π i) :=
    Finset.sum_le_sum (fun i _ => M7Chain.count_chainVars_le_laps π i v)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
  have h2 : (c + 1) * n = c * n + n := by ring
  omega

end M14Split
end Strips11

/-! ### Axiom audit and `#check @` list -/

#print axioms Strips11.M14Split.stepAt_val
#print axioms Strips11.M14Split.stepAt_inj
#print axioms Strips11.M14Split.stepAt_justR
#print axioms Strips11.M14Split.stepAt_pre
#print axioms Strips11.M14Split.succSet_card_le_rcnt
#print axioms Strips11.M14Split.count_chainVars_le_rcnt
#print axioms Strips11.M14Split.sum_count_chainVars
#print axioms Strips11.M14Split.laps_le_sum_rcnt
#print axioms Strips11.M14Split.lev_le_add_sum_rcnt
#print axioms Strips11.M14Split.depth_le_of_read_bound
#print axioms Strips11.M14Split.minLen_le_of_read_bound
#print axioms Strips11.M14Split.polyPlans_of_readBound
#print axioms Strips11.M14Split.laps_le_mul_of_read_bound
#print axioms Strips11.M14Split.wcnt_le_n_add_sum_rcnt
#print axioms Strips11.M14Split.wcnt_le_n_add_sum_laps
#print axioms Strips11.M14Split.sum_rcnt_eq_length
#print axioms Strips11.M14Split.rcnt_le_length
#print axioms Strips11.M14Split.engine10_rcnt_four
#print axioms Strips11.M14Split.engine10_rcnt_four_eq
#print axioms Strips11.M14Split.rIter_stepAt
#print axioms Strips11.M14Split.chain_repeat_on_dep_cycle
#print axioms Strips11.M14Split.laps_eq_zero_of_forall_noCycle
#print axioms Strips11.M14Split.engine_read_load_family
#print axioms Strips11.M14Split.engine_write_load_family
#print axioms Strips11.M14Split.fiber_card_le_count
#print axioms Strips11.M14Split.wcnt_le_sum_chaincount
#print axioms Strips11.M14Split.polyPlans_of_sum_chaincount
#print axioms Strips11.M14Split.sum_chaincount_le_succ_of_sum_laps

#check @Strips11.M14Split.polyPlans_of_readBound
#check @Strips11.M14Split.wcnt_le_n_add_sum_rcnt
#check @Strips11.M14Split.laps_le_sum_rcnt
#check @Strips11.M14Split.depth_le_of_read_bound
#check @Strips11.M14Split.count_chainVars_le_rcnt
#check @Strips11.M14Split.minLen_le_of_read_bound
#check @Strips11.M14Split.wcnt_le_n_add_sum_laps
#check @Strips11.M14Split.laps_le_mul_of_read_bound
#check @Strips11.M14Split.lev_le_add_sum_rcnt
#check @Strips11.M14Split.sum_count_chainVars
#check @Strips11.M14Split.succSet_card_le_rcnt
#check @Strips11.M14Split.stepAt_pre
#check @Strips11.M14Split.stepAt_justR
#check @Strips11.M14Split.stepAt_inj
#check @Strips11.M14Split.stepAt_val

#check @Strips11.M14Split.chain_repeat_on_dep_cycle
#check @Strips11.M14Split.laps_eq_zero_of_forall_noCycle
#check @Strips11.M14Split.polyPlans_of_readBound

#check @Strips11.M14Split.engine_read_load_family

#check @Strips11.M14Split.polyPlans_of_sum_chaincount
#check @Strips11.M14Split.fiber_card_le_count
#check @Strips11.M14Split.wcnt_le_sum_chaincount

#check @Strips11.M14Split.sum_chaincount_le_succ_of_sum_laps
