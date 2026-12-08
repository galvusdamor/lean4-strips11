/-
  **THE ∃-PLAN INTERFACE FOR `PolyPlans`** (member m16, swarm smwdmdh36).

  Everything the campaign has packaged so far reduces `Witness.PolyPlans` to a **∀-plan** bound:
  *every* shortest plan of *every* `NoSelf` task must have `wcnt π v ≤ c·n`
  (`P4nRoute.polyPlans_of_noSelf_forall_const`).  But `PolyPlans` itself
  (`FlipProfile.polyPlans_iff_profile`) is an **∃-plan** statement: for every task *some* shortest
  plan has a bounded profile.  The two are not the same obligation, and the ∃-form is strictly
  weaker: it lets a proof *choose* the plan.

  This file closes that formal gap.  Main results.

  * `justified_of_shortest` — **every** shortest plan is justified (`justR` is defined on every
    step that has a next write).  The tree only had `exists_shortest_justified`; this makes
    `M7Chain.wcnt_le_mul_of_laps` applicable to an arbitrary shortest plan, i.e. turns a lap bound
    into a profile bound without an extra justification hypothesis.
  * `shortest_transfer` — a shortest plan of the self-free replacement `sfTask` transfers back to a
    shortest plan of the original task with the same effect list (hence the same profile).
  * `polyPlans_of_noSelf_exists_const` — **the ∃-form bridge**: if every `NoSelf` task on `n ≥ 2`
    variables has *some* shortest plan with `wcnt π v ≤ c·n`, then `PolyPlans`.  (Previously the
    only reduction used the ∀-form; `M6SelfFree.profile_selfFree` gives the ∀-form transfer.)
  * `polyPlans_of_laps` — the ∀-plan lap bound `laps π i ≤ D` on all shortest plans ⟹ `PolyPlans`,
    with `c = D + 1`, no extra hypotheses.
  * `polyPlans_of_exists_laps` — the ∃-plan lap bound (`some` shortest plan has all chains with
    `≤ D` laps) ⟹ `PolyPlans`.  A lap bound proved for a *chosen* plan is enough.

  Axioms: printed below, all `[propext, Classical.choice, Quot.sound]`.  No `sorry`, no
  `native_decide`, no `decide`.
-/
import Strips11.M7Chain
import Strips11.M6SelfFree
import Strips11.P4nRoute

namespace Strips11
namespace P4nFinal

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  Every shortest plan is justified -/

/-- **Every shortest plan is justified.**  The tree's `Justify.exists_shortest_justified` only
produced *one*; but pair deletion (`exists_read_between`) needs nothing beyond shortestness, so the
property holds for every shortest plan.  This is what lets `M7Chain.wcnt_le_mul_of_laps` be applied
to an arbitrary shortest plan without carrying a justification hypothesis. -/
theorem justified_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none := by
  intro i hn hj
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ relocCount π →
      π.length ≤ π'.length := by
    intro π' hπ' _
    rw [hlen]
    exact Witness.minLen_le hπ'
  obtain ⟨k, h1, h2, h3⟩ :=
    exists_read_between (R := relocCount π) hsol le_rfl hmin hnoop hn
  have hex : ∃ m, i.1 < m ∧ m < nxt π i ∧ preAt π m = some (wvar π i) := ⟨k.1, h1, h2, h3⟩
  have hsome : (justR π i).isSome := justR_isSome hex
  rw [hj] at hsome
  simp at hsome

/-! ### §2  Transporting a shortest plan out of the self-free class -/

/-- **A shortest plan of the self-free replacement is a shortest plan of the original task**, with
the same effect list and hence the same profile.  (`M6SelfFree.transfer` runs the other way in the
tree; this is the direction the ∃-form needs.) -/
theorem shortest_transfer (hn : 2 ≤ n) (T : Task (Fin n)) (π' : List (Action (Fin n)))
    (hsol' : (M6SelfFree.sfTask hn T).Solves π')
    (hlen' : π'.length = Witness.minLen (M6SelfFree.sfTask hn T)) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      π.map (fun a => a.eff) = π'.map (fun a => a.eff) := by
  have hnoop : NoOpFree (M6SelfFree.sfTask hn T).init π' :=
    DetEffect.noOpFree_of_shortest hsol' hlen'
  have hval : (M6SelfFree.sfTask hn T).Valid (M6SelfFree.sfTask hn T).init π' := hsol'.1
  have hvalT : (M6SelfFree.sfTask hn T).Valid T.init π' := by
    rwa [M6SelfFree.sfTask_init hn T] at hval
  obtain ⟨π, hvalπ, hlenπ, heffs, hrun⟩ :=
    M6SelfFree.transfer (T := M6SelfFree.sfTask hn T) (T' := T)
      (fun S e => (M6SelfFree.realTog_sfTask_iff hn T S e).symm) T.init π' hvalT hnoop
  have hsolπ : T.Solves π := by
    refine ⟨hvalπ, ?_⟩
    intro l hl
    have hl' : l ∈ (M6SelfFree.sfTask hn T).goal := by rwa [M6SelfFree.sfTask_goal hn T]
    have hs := hsol'.2 l hl'
    rw [hrun]
    exact hs
  refine ⟨π, hsolπ, ?_, heffs⟩
  rw [hlenπ, hlen', M6SelfFree.minLen_sfTask hn T]

/-! ### §3  The ∃-form bridge -/

/-- **`PolyPlans` from an ∃-plan profile bound on the `NoSelf` class.**  If for every `n ≥ 2` every
solvable self-free task has *some* shortest plan writing each variable at most `c·n` times, then
`PolyPlans` holds.  This is the ∃-form counterpart of
`P4nRoute.polyPlans_of_noSelf_forall_const`; its hypothesis is strictly weaker (an ∃ over shortest
plans instead of a ∀). -/
theorem polyPlans_of_noSelf_exists_const (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
        ∀ v : Fin n, M2Delta.wcnt π v ≤ c * n) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => c * n + 2, ⟨c + 2, 1, fun m => ?_⟩, ?_⟩
  · simp only [pow_one]; nlinarith
  intro n T hsol
  by_cases hn : 2 ≤ n
  · obtain ⟨π', hsol', hlen', hw⟩ :=
      h n hn (M6SelfFree.sfTask hn T) (M6SelfFree.noSelf_sfTask hn T)
        (M6SelfFree.solvable_sfTask hn T hsol)
    obtain ⟨π, hsolπ, hlenπ, heffs⟩ := shortest_transfer hn T π' hsol' hlen'
    exact ⟨π, hsolπ, hlenπ, fun v => by
      have h1 : M2Delta.wcnt π v = M2Delta.wcnt π' v := M6SelfFree.wcnt_congr heffs v
      have h2 := hw v
      show M2Delta.wcnt π v ≤ c * n + 2
      omega⟩
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
    have hn1 : n ≤ 1 := by omega
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hw : M2Delta.wcnt π v ≤ π.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
    show M2Delta.wcnt π v ≤ c * n + 2
    omega

/-! ### §4  The lap routes, ∀-form and ∃-form -/

/-- **`PolyPlans` from a ∀-plan lap bound.**  `D` is the constant of addendum 326: if every
justification chain of every shortest plan of every `NoSelf` task has at most `D` laps, then the
profile is bounded by `(D+1)·n` and `PolyPlans` follows.  No justification hypothesis is needed —
`justified_of_shortest` supplies it. -/
theorem polyPlans_of_laps (D : ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ i : Fin π.length, laps π i ≤ D) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (D + 1) (by omega) ?_
  intro n hn T hT π hπ hlen v
  have hjust := justified_of_shortest hπ hlen
  have h1 := M7Chain.wcnt_le_mul_of_laps π D (fun i => h n hn T hT π hπ hlen i) hjust v
  rw [Nat.mul_comm] at h1
  exact h1

/-- **`PolyPlans` from an ∃-plan lap bound.**  It is enough that *some* shortest plan of each
self-free task has all its justification chains with at most `D` laps — the ∃-form of the lap
target. -/
theorem polyPlans_of_exists_laps (D : ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
        ∀ i : Fin π.length, laps π i ≤ D) :
    Witness.PolyPlans := by
  refine polyPlans_of_noSelf_exists_const (D + 1) (by omega) ?_
  intro n hn T hT hsol
  obtain ⟨π, hπ, hlen, hl⟩ := h n hn T hT hsol
  refine ⟨π, hπ, hlen, fun v => ?_⟩
  have hjust := justified_of_shortest hπ hlen
  have h1 := M7Chain.wcnt_le_mul_of_laps π D hl hjust v
  rw [Nat.mul_comm] at h1
  exact h1

#print axioms justified_of_shortest
#print axioms shortest_transfer
#print axioms polyPlans_of_noSelf_exists_const
#print axioms polyPlans_of_laps
#print axioms polyPlans_of_exists_laps

end P4nFinal
end Strips11
