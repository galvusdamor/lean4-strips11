/-
  WASTE ACCOUNTING FOR SHORTEST PLANS: THE PARITY LAW.
  (swarm smw86mlw7, member m1, direction d9.)

  A shortest plan is no-op-free (`DetEffect.noOpFree_of_shortest`): every step writes a value the
  variable does not already hold, so every step FLIPS its variable.  Hence the number of writes of a
  variable and its displacement from the initial state have the same parity:

      run_parity              :  run s pi v = s v  <->  #writes v pi  is even,
      writes_odd_iff_displaced:  #writes v pi odd  <->  run s pi v <> s v,
      two_le_writes_of_return :  a variable that is written at all and ends where it started is
                                 written at least TWICE,
      minLen_parity           :  minLen T = #{v : final v <> init v}   (mod 2).

  The third one is the "+1 for free" rule: a lower-bound argument that only proves "v is written at
  least once" is upgraded to "at least twice" whenever v must return to its initial value.  All of
  this is counting about plans; it needs no rank, no potential, and no hypothesis on D.

  No `sorry`; standard axioms only.
-/
import Strips11.DetEffect

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11
namespace ParityWaste

open Witness

variable {n : ℕ}

/-! ### The write counter -/

/-- Number of steps of `π` that write the variable `v`. -/
def wcv (v : Fin n) : List (Action (Fin n)) → ℕ
  | [] => 0
  | a :: t => (if a.eff.var = v then 1 else 0) + wcv v t

@[simp] theorem wcv_nil (v : Fin n) : wcv v ([] : List (Action (Fin n))) = 0 := rfl

theorem wcv_cons (v : Fin n) (a : Action (Fin n)) (t : List (Action (Fin n))) :
    wcv v (a :: t) = (if a.eff.var = v then 1 else 0) + wcv v t := rfl

theorem wcv_eq_filter (v : Fin n) (π : List (Action (Fin n))) :
    wcv v π = (π.filter (fun a => a.eff.var = v)).length := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      rw [wcv_cons, List.filter_cons, ih]
      by_cases h : a.eff.var = v
      · rw [if_pos h]; simp [h]; omega
      · rw [if_neg h]; simp [h]

/-! ### NoOpFree is inherited by the tail -/

theorem noOpFree_tail {s : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : NoOpFree s (a :: t)) : NoOpFree (step s a) t := by
  intro π₁ π₂ b hdec
  have h' : (a :: t) = (a :: π₁) ++ b :: π₂ := by rw [hdec]; rfl
  exact h (a :: π₁) π₂ b h'

/-- The value written by the first step of a no-op-free plan differs from the value held. -/
theorem ne_of_noOpFree_head {s : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : NoOpFree s (a :: t)) : s a.eff.var ≠ a.eff.val :=
  h [] t a rfl

/-- Boolean complement, in the two-element case. -/
theorem bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

theorem eq_of_ne_not {x y : Bool} (h : y ≠ !x) : y = x := by
  cases x <;> cases y <;> simp_all

/-! ### The parity invariant -/

/-- **THE PARITY LAW.**  In a no-op-free plan a variable ends where it started exactly when it is
written an even number of times. -/
theorem run_parity {s : State (Fin n)} {π : List (Action (Fin n))} (hnoop : NoOpFree s π)
    (v : Fin n) : (run s π v = s v) ↔ wcv v π % 2 = 0 := by
  induction π generalizing s with
  | nil => exact ⟨fun _ => by simp, fun _ => rfl⟩
  | cons a t ih =>
      have htail : NoOpFree (step s a) t := noOpFree_tail hnoop
      have hne : s a.eff.var ≠ a.eff.val := ne_of_noOpFree_head hnoop
      have ihv := ih htail
      rw [wcv_cons]
      show (run (step s a) t v = s v) ↔ _
      by_cases hv : v = a.eff.var
      · subst hv
        have hval : a.eff.val = !(s a.eff.var) := bool_eq_not_of_ne hne
        have hstep' : step s a a.eff.var = !(s a.eff.var) := by
          show (if a.eff.var = a.eff.var then a.eff.val else s a.eff.var) = _
          rw [if_pos rfl, hval]
        rw [if_pos rfl]
        by_cases hrun : run (step s a) t a.eff.var = !(s a.eff.var)
        · have hzero : wcv a.eff.var t % 2 = 0 := ihv.mp (by rw [hstep']; exact hrun)
          have hleft : ¬ (run (step s a) t a.eff.var = s a.eff.var) := by
            intro hc
            rw [hrun] at hc
            cases h1 : s a.eff.var <;> simp_all
          have hright : ¬ (1 + wcv a.eff.var t) % 2 = 0 := by omega
          exact iff_of_false hleft hright
        · have hleft : run (step s a) t a.eff.var = s a.eff.var := eq_of_ne_not hrun
          have hright : (1 + wcv a.eff.var t) % 2 = 0 := by
            have hone : wcv a.eff.var t % 2 = 1 := by
              by_contra hc
              have h0 : wcv a.eff.var t % 2 = 0 := by
                have := Nat.mod_lt (wcv a.eff.var t) (by norm_num : 0 < 2); omega
              have hcontra := ihv.mpr h0
              rw [hstep'] at hcontra
              exact hrun hcontra
            omega
          exact iff_of_true hleft hright
      · rw [if_neg (Ne.symm hv)]
        have hstep' : step s a v = s v := by
          show (if v = a.eff.var then a.eff.val else s v) = s v
          rw [if_neg hv]
        rw [Nat.zero_add, ← hstep']
        exact ihv

/-- Odd write counts are exactly the displaced variables. -/
theorem writes_odd_iff_displaced {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) (v : Fin n) :
    wcv v π % 2 = 1 ↔ run s π v ≠ s v := by
  have h2 : wcv v π % 2 < 2 := Nat.mod_lt _ (by norm_num)
  constructor
  · intro h1 hcon
    have h0 := (run_parity hnoop v).mp hcon
    omega
  · intro h1
    by_contra hc
    have h0 : wcv v π % 2 = 0 := by omega
    exact h1 ((run_parity hnoop v).mpr h0)

/-! ### The "+1 for free" rule -/

/-- A variable that is written at all and ends where it started is written at least twice. -/
theorem two_le_writes_of_return {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) (v : Fin n) (hpos : 0 < wcv v π) (hback : run s π v = s v) :
    2 ≤ wcv v π := by
  have h := (run_parity hnoop v).mp hback
  omega

/-! ### Summing: the parity of the plan length -/

theorem sum_mod_two {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [Nat.add_mod, ih]
      have h2 : ((f a) % 2) % 2 = (f a) % 2 := Nat.mod_mod ..
      have h3 : (f a % 2 + (∑ x ∈ s, f x % 2) % 2) % 2
          = ((f a % 2) % 2 + (∑ x ∈ s, f x % 2) % 2) % 2 := by rw [h2]
      rw [h3, ← Nat.add_mod]

/-- The number of variables whose value differs between two states. -/
noncomputable def displaced (s t : State (Fin n)) : ℕ :=
  (Finset.univ.filter (fun v => t v ≠ s v)).card

theorem displaced_eq_sum (s t : State (Fin n)) :
    displaced s t = ∑ v : Fin n, (if t v ≠ s v then 1 else 0) := by
  classical
  rw [displaced, Finset.card_filter]

/-- **THE LENGTH PARITY LAW.**  Every shortest plan of a solvable task has the length parity of the
number of displaced variables. -/
theorem minLen_parity {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) :
    minLen T % 2 = displaced T.init (run T.init π) % 2 := by
  classical
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hsum : π.length = ∑ v : Fin n, wcv v π := by
    rw [Bounds.plan_length_eq_sum_writes]
    exact Finset.sum_congr rfl (fun v _ => (wcv_eq_filter v π).symm)
  have hstep : ∀ v : Fin n, wcv v π % 2 = (if run T.init π v ≠ T.init v then 1 else 0) := by
    intro v
    have h := writes_odd_iff_displaced hnoop v
    by_cases hd : run T.init π v ≠ T.init v
    · rw [if_pos hd]; exact h.mpr hd
    · rw [if_neg hd]
      push_neg at hd
      have := (run_parity hnoop v).mp hd
      omega
  have h1 : minLen T % 2 = (∑ v : Fin n, wcv v π) % 2 := by rw [← hlen, hsum]
  rw [h1, sum_mod_two, displaced_eq_sum]
  rw [Finset.sum_congr rfl (fun v _ => hstep v)]

/-! ### Two consequences: the counting inequality and the total-goal form -/

/-- **THE WASTE INEQUALITY.**  A shortest plan that touches `k` variables displaces at most
`length - k` of them; equivalently `2 k <= length + displaced`. -/
theorem two_mul_touched_le {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) :
    2 * (Finset.univ.filter (fun v => 0 < wcv v π)).card
      ≤ π.length + displaced T.init (run T.init π) := by
  classical
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hsum : π.length = ∑ v : Fin n, wcv v π := by
    rw [Bounds.plan_length_eq_sum_writes]
    exact Finset.sum_congr rfl (fun v _ => (wcv_eq_filter v π).symm)
  have hkey : ∀ v : Fin n, (if 0 < wcv v π then 2 else 0) ≤
      wcv v π + (if run T.init π v ≠ T.init v then 1 else 0) := by
    intro v
    by_cases hw : 0 < wcv v π
    · rw [if_pos hw]
      by_cases hd : run T.init π v ≠ T.init v
      · rw [if_pos hd]; omega
      · rw [if_neg hd]; push_neg at hd
        have := two_le_writes_of_return hnoop v hw hd
        omega
    · rw [if_neg hw]; simp
  calc 2 * (Finset.univ.filter (fun v => 0 < wcv v π)).card
      = ∑ v : Fin n, (if 0 < wcv v π then 2 else 0) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, Nat.mul_comm]
    _ ≤ ∑ v : Fin n, (wcv v π + (if run T.init π v ≠ T.init v then 1 else 0)) :=
        Finset.sum_le_sum (fun v _ => hkey v)
    _ = π.length + displaced T.init (run T.init π) := by
        rw [Finset.sum_add_distrib, ← hsum, displaced_eq_sum]

/-- **THE TOTAL-GOAL PARITY LAW.**  For a total goal given by a target function, the parity of the
shortest plan length is the parity of the Hamming distance from the initial state to the target. -/
theorem minLen_parity_total {T : Task (Fin n)} {g : Fin n → Bool} (hsol : T.Solvable)
    (hgoals : T.goal = Finset.univ.image (fun v => (⟨v, g v⟩ : Lit (Fin n)))) :
    minLen T % 2 = (Finset.univ.filter (fun v => g v ≠ T.init v)).card % 2 := by
  classical
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hfinal : run T.init π = g := by
    funext v
    have hmem : (⟨v, g v⟩ : Lit (Fin n)) ∈ T.goal := by
      rw [hgoals]; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    exact hπ.2 _ hmem
  rw [minLen_parity hπ hlen, hfinal]
  congr 1

/-! ### Audit -/

#print axioms run_parity
#print axioms writes_odd_iff_displaced
#print axioms two_le_writes_of_return
#print axioms minLen_parity
#print axioms two_mul_touched_le
#print axioms minLen_parity_total

end ParityWaste
end Strips11
