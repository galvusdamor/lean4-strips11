/-
  **THE ∃-FORM `NoSelf` REDUCTION, MADE FORMAL.**

  Gap closed (recorded as a formal gap in `HANDOFF.md`): `polyPlans_iff_profile`
  (`Strips11.FlipProfile`) states `PolyPlans` as the **∃-plan** profile form

      ∃ p, IsPoly p ∧ ∀ n T, T.Solvable → ∃ π, T.Solves π ∧ |π| = minLen T ∧
        ∀ v, wcnt π v ≤ p n ,

  while the only `NoSelf` reduction in the tree, `M6SelfFree.profile_selfFree`, is the
  **∀-plan** form.  This file supplies the missing bridge, in two theorems:

  * `exists_shortest_profile_of_noSelf_forall` — a ∀-plan `NoSelf` profile bound implies the
    ∃-plan form for EVERY task (n ≥ 2).  One line through `profile_selfFree` + `minLen_spec`:
    the ∀-plan bound for all tasks gives the bound on the particular shortest plan obtained
    from `minLen_spec`.

  * `polyPlans_of_noSelf_forall` — the packaged route: if for every `n ≥ 2` every `NoSelf` task
    has ALL shortest plans writing each variable at most `4n` times, then `PolyPlans` holds.
    The polynomial is `p n = 4n + 2`; the `+2` covers `n < 2` via the trivial bound
    `minLen ≤ 2ⁿ − 1 ≤ 1` (`ClassMax.minLen_le_two_pow_sub_one`).

  So the overall theorem now has exactly one mathematical input:

      max_v wcnt ≤ 4n  on every shortest plan of every NoSelf task, n ≥ 2   ⟹   PolyPlans.

  (The ∀-plan form is stronger than what `PolyPlans` needs; attacking the weaker ∃-form
  directly is not precluded, but this is the route the tree already supports.)

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.M6SelfFree
import Strips11.FlipProfile

namespace Strips11
namespace P4nRoute

open Strips11.Witness

variable {n : ℕ}

/-- **∃-form from the ∀-plan `NoSelf` bound.**  If every shortest plan of every self-free task
writes each variable at most `p n` times, then every solvable task (n ≥ 2) has a shortest plan
with the same bound — namely the one `minLen_spec` hands us, bounded via `profile_selfFree`. -/
theorem exists_shortest_profile_of_noSelf_forall (hn : 2 ≤ n) (p : ℕ → ℕ)
    (h : ∀ T : Task (Fin n), M2Delta.NoSelf T → ∀ π : List (Action (Fin n)), T.Solves π →
      π.length = Witness.minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ p n)
    (T : Task (Fin n)) (hsol : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∀ v : Fin n, M2Delta.wcnt π v ≤ p n := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  exact ⟨π, hπ, hlen,
    (M6SelfFree.profile_selfFree hn (fun _ => p n)).1 h T π hπ hlen⟩

/-- **THE ROUTE TO `PolyPlans`, packaged.**  If for every `n ≥ 2` every self-free task has all
shortest plans writing each variable at most `4n` times, then `PolyPlans` holds, via the
polynomial `p n = 4n + 2` (the `+ 2` covers `n < 2`, where `minLen ≤ 2ⁿ − 1 ≤ 1`). -/
theorem polyPlans_of_noSelf_forall
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, M2Delta.wcnt π v ≤ 4 * n) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => 4 * n + 2, ⟨6, 1, fun m => by simp only [pow_one]; omega⟩, ?_⟩
  intro n T hsol
  by_cases hn : 2 ≤ n
  · obtain ⟨π, hπ, hlen, hw⟩ :=
      exists_shortest_profile_of_noSelf_forall hn (fun n => 4 * n)
        (fun T hT π hπ' hlen' v => h n hn T hT π hπ' hlen' v) T hsol
    exact ⟨π, hπ, hlen, fun v => le_trans (hw v) (by show 4 * n ≤ 4 * n + 2; omega)⟩
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hw : M2Delta.wcnt π v ≤ π.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
    have hn1 : n ≤ 1 := by omega
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    show M2Delta.wcnt π v ≤ 4 * n + 2
    omega

#print axioms Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall

/-- **THE ROUTE, ANY CONSTANT.**  `polyPlans_of_noSelf_forall` is stated at `4n` only because 4 is the
sharp constant (the engine attains `4n−13`).  For closing `PolyPlans` ANY constant works: if every
self-free task has all shortest plans writing each variable at most `c·n` times (`c ≥ 1`, `n ≥ 2`),
then `PolyPlans` holds via `p n = c·n + 2`.  So the research target is: **∃ c, a linear profile
bound for `NoSelf` shortest plans** — not necessarily `c = 4`. -/
theorem polyPlans_of_noSelf_forall_const (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, M2Delta.wcnt π v ≤ c * n) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => c * n + 2, ⟨c + 2, 1, fun m => by simp only [pow_one]; nlinarith⟩, ?_⟩
  intro n T hsol
  by_cases hn : 2 ≤ n
  · obtain ⟨π, hπ, hlen, hw⟩ :=
      exists_shortest_profile_of_noSelf_forall hn (fun n => c * n)
        (fun T hT π hπ' hlen' v => h n hn T hT π hπ' hlen' v) T hsol
    exact ⟨π, hπ, hlen, fun v => le_trans (hw v) (by show c * n ≤ c * n + 2; omega)⟩
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hw : M2Delta.wcnt π v ≤ π.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
    have hn1 : n ≤ 1 := by omega
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    show M2Delta.wcnt π v ≤ c * n + 2
    omega

#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall_const

end P4nRoute
end Strips11
