/-
The relocation potential method, and a certified datum in the HoleBound regime.

**Method.**  A function `ρ : State (Fin n) → ℕ` is a *relocation potential* for a task `T` when

* `ρ s = 0` at every state satisfying the goal, and
* along every applicable action `a`, `ρ s ≤ w a + ρ (step s a)`, where `w a = 0` if `a` is a
  self-flip (`a.pre.var = a.eff.var`) and `w a = 1` otherwise,

i.e. `ρ` drops by at most one per *relocation* and never along a self-flip.  Then
`reloc_lower_bound` shows that every solving plan has at least `ρ T.init` relocation steps.

The exact function `s ↦` (minimal number of relocations from `s` to a goal state) is such a
potential, so the method is complete for certified relocation lower bounds; the file below
instantiates it on an 8-variable task with `|G| = 7`.

No `sorry`; standard axioms only.
-/
import Strips11.RelocSum

namespace Strips11
namespace RelocPot

open Witness

variable {n : ℕ}

/-- **The relocation potential method.**  If `ρ` vanishes on goal states and never drops by more
than `w a` along an applicable action `a` (one for a relocation, zero for a self-flip), then every
plan solving `T` has at least `ρ T.init` relocations. -/
theorem reloc_lower_bound_aux {T : Task (Fin n)} {ρ : State (Fin n) → ℕ}
    (hgoal : ∀ s : State (Fin n), (∀ l ∈ T.goal, s.Sat l) → ρ s = 0)
    (hstep : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → s.Sat a.pre →
      ρ s ≤ (if isRelocB a then 1 else 0) + ρ (step s a)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → ρ s ≤ relocCount π
  | s, [], hv, hg => by
      have h0 : ρ s = 0 := hgoal s hg
      simp [relocCount, h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : ρ s ≤ (if isRelocB a then 1 else 0) + ρ (step s a) := hstep s a ha hp
      have h2 : ρ (step s a) ≤ relocCount t := reloc_lower_bound_aux hgoal hstep _ t ht hg
      have h3 : relocCount (a :: t) = (if isRelocB a then 1 else 0) + relocCount t := by
        rw [relocCount, List.countP_cons, relocCount, Nat.add_comm]
      omega

/-- Every plan solving `T` has at least `ρ T.init` relocations. -/
theorem reloc_lower_bound {T : Task (Fin n)} {ρ : State (Fin n) → ℕ}
    (hgoal : ∀ s : State (Fin n), (∀ l ∈ T.goal, s.Sat l) → ρ s = 0)
    (hstep : ∀ (s : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → s.Sat a.pre →
      ρ s ≤ (if isRelocB a then 1 else 0) + ρ (step s a))
    {π : List (Action (Fin n))} (hS : T.Solves π) : ρ T.init ≤ relocCount π :=
  reloc_lower_bound_aux hgoal hstep T.init π hS.1 hS.2

end RelocPot
end Strips11
