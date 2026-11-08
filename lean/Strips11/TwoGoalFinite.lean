import Strips11.TwoGoalTail

/-!
# THE TWO-GOAL LAW AT FINITE `n`: `minLen (T n) = tri n`, MACHINE-CHECKED

`TwoGoalAll.T n` is the uniform two-goal family: `init = 0^n`, goal
`{x_{n/2-1} = 0, x_{n/2} = 1}`, actions `(plan n)`.  `TwoGoalTail` reduces the two-goal
law `minLen (T n) = n(n+1)/2` to `minLen (Tail n) = n(n-1)/2`, i.e. to ONE all-`n`
lower bound; the four-leg route to it is leg 1 (`SufCross`, proved), leg 2
(`wip/leg2_barrier.md`, the cut at `0 1^(n-1)`), leg 3 (the index shift).

This file is INDEPENDENT of legs 2 and 3.  For finitely many `n` it certifies the exact
value by a kernel-evaluated rank function, the method of `Cert6Two`, `TwoGoal9`,
`TwoGoal10` -- here applied for the first time to `TwoGoalAll.T n` itself rather than to
a hand-written task, which is what makes it the finite bottom of the all-`n` law.

For each `n`:

  * `rho : State (Fin n) -> Nat` is the EXACT distance from the state to the nearest
    goal state, written as a decision tree on the `n` bits (depth `n`, `2^n` leaves), so
    that kernel evaluation costs `n` steps per lookup.  The table was computed outside
    Lean by backward breadth-first search over the valid-step graph of `(plan n)`, and
    every entry is re-checked inside.
  * `rho_goal` and `rho_step` are the Bellman certificate; both are closed by `decide`
    and are the only place where the numbers are used.  `rho_step` is checked against
    the action LIST `plan n` (not the `Finset`), so the kernel does `|plan n| * 2^n`
    work.
  * `length_lower_aux` is the potential induction: `rho s <= pi.length` for EVERY valid
    plan from `s` that reaches a goal state.
  * `minLen_ge` instantiates it at the all-zero initial state, where `rho = tri n`.

Hence `minLen (T n) = tri n` and `minLen (Tail n) = n(n-1)/2`, UNCONDITIONALLY, at each
listed `n`; `minLen_Tail_two` restates the latter in the exact form
`2 * minLen (Tail n) = n * (n-1)` of `TwoGoalTail.tail_double_len`, and `tail_law` is the
target inequality `n(n-1)/2 <= minLen (Tail n)` of `wip/leg2_barrier.md` itself.
`no_short_plan` is the same statement plan-wise: no valid plan from `0^n` of length
`< tri n` reaches the goal.

Three by-products connect the file to the table of `wip/leg2_barrier.md`:

  * `rho_suf0`, `rho_z` : the states `Suf 0 = 0^(n-1) 1` and `z = 0 1^(n-1)` are at
    distance `tri (n-2)` and `tri (n-3)` from the goal;
  * `lower_suf0`, `lower_z` : EVERY valid plan from those states that reaches the goal
    has length at least `tri (n-2)` resp. `tri (n-3)` -- the two lower bounds that
    legs 2 and 3 of the four-leg route must supply.  (Only the lower bound is stated:
    the attaining plan is known but `decide` cannot unfold `(T n).acts` through `plan`,
    so its validity is not machine-checked here.)

Axioms: propext, Classical.choice, Quot.sound.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11
namespace TwoGoalFinite

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M9

/-! ## `n = 4` -/

namespace N4

theorem hn : 2 ≤ 4 := by omega

abbrev St := State (Fin 4)

/-- The exact distance from each state to the nearest goal state. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          6
         else
          7)
       else
        (if s ⟨3, by omega⟩ then
          5
         else
          8))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          0
         else
          0)
       else
        (if s ⟨3, by omega⟩ then
          4
         else
          9)))
   else
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          1
         else
          1)
       else
        (if s ⟨3, by omega⟩ then
          2
         else
          2))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          0
         else
          0)
       else
        (if s ⟨3, by omega⟩ then
          3
         else
          10))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (T hn).goal, s.Sat l) → rho s = 0 := by
  decide

theorem rho_step_aux :
    (plan hn).all (fun a => decide (∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 4)) (s : St),
    a ∈ plan hn → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a ∈ plan hn, ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha)
  exact h1 a ha s hs

/-- **The potential induction.** -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 4))), (T hn).Valid s π →
      (∀ l ∈ (T hn).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hmem : a ∈ plan hn := List.mem_toFinset.mp ha
      have h1 := rho_step a s hmem hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem rho_init : rho (fun _ => false) = 10 := by
  decide

theorem minLen_ge : 10 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h := length_lower_aux (fun _ => false) π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (T 4) = tri 4 = 10`** -/
theorem minLen_T : minLen (T hn) = 10 := by
  have h1 : minLen (T hn) ≤ 10 := by
    have := minLen_le_tri hn
    omega
  have h2 : 10 ≤ minLen (T hn) := minLen_ge
  omega

theorem minLen_T_tri : minLen (T hn) = 4 * (4 + 1) / 2 := by
  rw [minLen_T]

/-- **No valid plan from `0^4` of length `< 10` reaches the goal.** -/
theorem no_short_plan : ∀ π : List (Action (Fin 4)), (T hn).Solves π → 10 ≤ π.length := by
  intro π hπ
  have h1 := length_lower_aux (fun _ => false) π hπ.1 hπ.2
  rw [rho_init] at h1
  exact h1

/-- **`minLen (Tail 4) = 4*(4-1)/2 = 6`** -/
theorem minLen_Tail : minLen (Tail hn) = 6 := by
  have h := minLen_T_eq hn
  have hT : minLen (T hn) = 10 := minLen_T
  omega

theorem minLen_Tail_two : 2 * minLen (Tail hn) = 4 * (4 - 1) := by
  rw [minLen_Tail]

/-- The target inequality of `wip/leg2_barrier.md` at this `n`.** -/
theorem tail_law : 4 * (4 - 1) / 2 ≤ minLen (Tail hn) := by
  rw [minLen_Tail]

/-- The two states of the table of `wip/leg2_barrier.md`. -/
def sSuf0 : State (Fin 4) := fun v => v.val == 4 - 1

def sZ : State (Fin 4) := fun v => v.val != 0

theorem rho_suf0 : rho sSuf0 = 3 := by decide

theorem rho_z : rho sZ = 1 := by decide

/-- **Distance from `Suf 0 = 0^(n-1) 1`, the leg-2 start: at least `3`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_suf0 : ∀ π : List (Action (Fin 4)),
    (T hn).Valid sSuf0 π →
    (∀ l ∈ (T hn).goal, (run sSuf0 π).Sat l) → 3 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sSuf0 π hv hg
  rw [rho_suf0] at h
  exact h

/-- **Distance from `z = 0 1^(n-1)`, the leg-2 exit and the leg-3 start: at least `1`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_z : ∀ π : List (Action (Fin 4)),
    (T hn).Valid sZ π →
    (∀ l ∈ (T hn).goal, (run sZ π).Sat l) → 1 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sZ π hv hg
  rw [rho_z] at h
  exact h

end N4

/-! ## `n = 5` -/

namespace N5

theorem hn : 2 ≤ 5 := by omega

abbrev St := State (Fin 5)

/-- The exact distance from each state to the nearest goal state. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            10
           else
            11)
         else
          (if s ⟨4, by omega⟩ then
            9
           else
            12))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            2
           else
            2)
         else
          (if s ⟨4, by omega⟩ then
            8
           else
            13)))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            0
           else
            0)
         else
          (if s ⟨4, by omega⟩ then
            0
           else
            0))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            1
           else
            1)
         else
          (if s ⟨4, by omega⟩ then
            7
           else
            14))))
   else
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            3
           else
            3)
         else
          (if s ⟨4, by omega⟩ then
            4
           else
            4))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            2
           else
            2)
         else
          (if s ⟨4, by omega⟩ then
            5
           else
            5)))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            0
           else
            0)
         else
          (if s ⟨4, by omega⟩ then
            0
           else
            0))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            1
           else
            1)
         else
          (if s ⟨4, by omega⟩ then
            6
           else
            15)))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (T hn).goal, s.Sat l) → rho s = 0 := by
  decide

theorem rho_step_aux :
    (plan hn).all (fun a => decide (∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 5)) (s : St),
    a ∈ plan hn → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a ∈ plan hn, ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha)
  exact h1 a ha s hs

/-- **The potential induction.** -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 5))), (T hn).Valid s π →
      (∀ l ∈ (T hn).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hmem : a ∈ plan hn := List.mem_toFinset.mp ha
      have h1 := rho_step a s hmem hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem rho_init : rho (fun _ => false) = 15 := by
  decide

theorem minLen_ge : 15 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h := length_lower_aux (fun _ => false) π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (T 5) = tri 5 = 15`** -/
theorem minLen_T : minLen (T hn) = 15 := by
  have h1 : minLen (T hn) ≤ 15 := by
    have := minLen_le_tri hn
    omega
  have h2 : 15 ≤ minLen (T hn) := minLen_ge
  omega

theorem minLen_T_tri : minLen (T hn) = 5 * (5 + 1) / 2 := by
  rw [minLen_T]

/-- **No valid plan from `0^5` of length `< 15` reaches the goal.** -/
theorem no_short_plan : ∀ π : List (Action (Fin 5)), (T hn).Solves π → 15 ≤ π.length := by
  intro π hπ
  have h1 := length_lower_aux (fun _ => false) π hπ.1 hπ.2
  rw [rho_init] at h1
  exact h1

/-- **`minLen (Tail 5) = 5*(5-1)/2 = 10`** -/
theorem minLen_Tail : minLen (Tail hn) = 10 := by
  have h := minLen_T_eq hn
  have hT : minLen (T hn) = 15 := minLen_T
  omega

theorem minLen_Tail_two : 2 * minLen (Tail hn) = 5 * (5 - 1) := by
  rw [minLen_Tail]

/-- The target inequality of `wip/leg2_barrier.md` at this `n`.** -/
theorem tail_law : 5 * (5 - 1) / 2 ≤ minLen (Tail hn) := by
  rw [minLen_Tail]

/-- The two states of the table of `wip/leg2_barrier.md`. -/
def sSuf0 : State (Fin 5) := fun v => v.val == 5 - 1

def sZ : State (Fin 5) := fun v => v.val != 0

theorem rho_suf0 : rho sSuf0 = 6 := by decide

theorem rho_z : rho sZ = 3 := by decide

/-- **Distance from `Suf 0 = 0^(n-1) 1`, the leg-2 start: at least `6`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_suf0 : ∀ π : List (Action (Fin 5)),
    (T hn).Valid sSuf0 π →
    (∀ l ∈ (T hn).goal, (run sSuf0 π).Sat l) → 6 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sSuf0 π hv hg
  rw [rho_suf0] at h
  exact h

/-- **Distance from `z = 0 1^(n-1)`, the leg-2 exit and the leg-3 start: at least `3`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_z : ∀ π : List (Action (Fin 5)),
    (T hn).Valid sZ π →
    (∀ l ∈ (T hn).goal, (run sZ π).Sat l) → 3 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sZ π hv hg
  rw [rho_z] at h
  exact h

end N5

/-! ## `n = 6` -/

namespace N6

theorem hn : 2 ≤ 6 := by omega

abbrev St := State (Fin 6)

/-- The exact distance from each state to the nearest goal state. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              15
             else
              16)
           else
            (if s ⟨5, by omega⟩ then
              14
             else
              17))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              5
             else
              5)
           else
            (if s ⟨5, by omega⟩ then
              13
             else
              18)))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              0
             else
              0)
           else
            (if s ⟨5, by omega⟩ then
              0
             else
              0))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              4
             else
              4)
           else
            (if s ⟨5, by omega⟩ then
              12
             else
              19))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              1
             else
              1)
           else
            (if s ⟨5, by omega⟩ then
              1
             else
              1))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              2
             else
              2)
           else
            (if s ⟨5, by omega⟩ then
              2
             else
              2)))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              0
             else
              0)
           else
            (if s ⟨5, by omega⟩ then
              0
             else
              0))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              3
             else
              3)
           else
            (if s ⟨5, by omega⟩ then
              11
             else
              20)))))
   else
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              6
             else
              6)
           else
            (if s ⟨5, by omega⟩ then
              7
             else
              7))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              5
             else
              5)
           else
            (if s ⟨5, by omega⟩ then
              8
             else
              8)))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              0
             else
              0)
           else
            (if s ⟨5, by omega⟩ then
              0
             else
              0))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              4
             else
              4)
           else
            (if s ⟨5, by omega⟩ then
              9
             else
              9))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              1
             else
              1)
           else
            (if s ⟨5, by omega⟩ then
              1
             else
              1))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              2
             else
              2)
           else
            (if s ⟨5, by omega⟩ then
              2
             else
              2)))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              0
             else
              0)
           else
            (if s ⟨5, by omega⟩ then
              0
             else
              0))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              3
             else
              3)
           else
            (if s ⟨5, by omega⟩ then
              10
             else
              21))))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (T hn).goal, s.Sat l) → rho s = 0 := by
  decide

theorem rho_step_aux :
    (plan hn).all (fun a => decide (∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 6)) (s : St),
    a ∈ plan hn → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a ∈ plan hn, ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha)
  exact h1 a ha s hs

/-- **The potential induction.** -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 6))), (T hn).Valid s π →
      (∀ l ∈ (T hn).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hmem : a ∈ plan hn := List.mem_toFinset.mp ha
      have h1 := rho_step a s hmem hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem rho_init : rho (fun _ => false) = 21 := by
  decide

theorem minLen_ge : 21 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h := length_lower_aux (fun _ => false) π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (T 6) = tri 6 = 21`** -/
theorem minLen_T : minLen (T hn) = 21 := by
  have h1 : minLen (T hn) ≤ 21 := by
    have := minLen_le_tri hn
    omega
  have h2 : 21 ≤ minLen (T hn) := minLen_ge
  omega

theorem minLen_T_tri : minLen (T hn) = 6 * (6 + 1) / 2 := by
  rw [minLen_T]

/-- **No valid plan from `0^6` of length `< 21` reaches the goal.** -/
theorem no_short_plan : ∀ π : List (Action (Fin 6)), (T hn).Solves π → 21 ≤ π.length := by
  intro π hπ
  have h1 := length_lower_aux (fun _ => false) π hπ.1 hπ.2
  rw [rho_init] at h1
  exact h1

/-- **`minLen (Tail 6) = 6*(6-1)/2 = 15`** -/
theorem minLen_Tail : minLen (Tail hn) = 15 := by
  have h := minLen_T_eq hn
  have hT : minLen (T hn) = 21 := minLen_T
  omega

theorem minLen_Tail_two : 2 * minLen (Tail hn) = 6 * (6 - 1) := by
  rw [minLen_Tail]

/-- The target inequality of `wip/leg2_barrier.md` at this `n`.** -/
theorem tail_law : 6 * (6 - 1) / 2 ≤ minLen (Tail hn) := by
  rw [minLen_Tail]

/-- The two states of the table of `wip/leg2_barrier.md`. -/
def sSuf0 : State (Fin 6) := fun v => v.val == 6 - 1

def sZ : State (Fin 6) := fun v => v.val != 0

theorem rho_suf0 : rho sSuf0 = 10 := by decide

theorem rho_z : rho sZ = 6 := by decide

/-- **Distance from `Suf 0 = 0^(n-1) 1`, the leg-2 start: at least `10`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_suf0 : ∀ π : List (Action (Fin 6)),
    (T hn).Valid sSuf0 π →
    (∀ l ∈ (T hn).goal, (run sSuf0 π).Sat l) → 10 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sSuf0 π hv hg
  rw [rho_suf0] at h
  exact h

/-- **Distance from `z = 0 1^(n-1)`, the leg-2 exit and the leg-3 start: at least `6`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_z : ∀ π : List (Action (Fin 6)),
    (T hn).Valid sZ π →
    (∀ l ∈ (T hn).goal, (run sZ π).Sat l) → 6 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sZ π hv hg
  rw [rho_z] at h
  exact h

end N6

/-! ## `n = 7` -/

namespace N7

theorem hn : 2 ≤ 7 := by omega

abbrev St := State (Fin 7)

/-- The exact distance from each state to the nearest goal state. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                21
               else
                22)
             else
              (if s ⟨6, by omega⟩ then
                20
               else
                23))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                9
               else
                9)
             else
              (if s ⟨6, by omega⟩ then
                19
               else
                24)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                2
               else
                2)
             else
              (if s ⟨6, by omega⟩ then
                2
               else
                2))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                8
               else
                8)
             else
              (if s ⟨6, by omega⟩ then
                18
               else
                25))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                1
               else
                1)
             else
              (if s ⟨6, by omega⟩ then
                1
               else
                1))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                7
               else
                7)
             else
              (if s ⟨6, by omega⟩ then
                17
               else
                26)))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                3
               else
                3)
             else
              (if s ⟨6, by omega⟩ then
                3
               else
                3))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                4
               else
                4)
             else
              (if s ⟨6, by omega⟩ then
                4
               else
                4)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                2
               else
                2)
             else
              (if s ⟨6, by omega⟩ then
                2
               else
                2))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                5
               else
                5)
             else
              (if s ⟨6, by omega⟩ then
                5
               else
                5))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                1
               else
                1)
             else
              (if s ⟨6, by omega⟩ then
                1
               else
                1))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                6
               else
                6)
             else
              (if s ⟨6, by omega⟩ then
                16
               else
                27))))))
   else
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                10
               else
                10)
             else
              (if s ⟨6, by omega⟩ then
                11
               else
                11))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                9
               else
                9)
             else
              (if s ⟨6, by omega⟩ then
                12
               else
                12)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                2
               else
                2)
             else
              (if s ⟨6, by omega⟩ then
                2
               else
                2))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                8
               else
                8)
             else
              (if s ⟨6, by omega⟩ then
                13
               else
                13))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                1
               else
                1)
             else
              (if s ⟨6, by omega⟩ then
                1
               else
                1))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                7
               else
                7)
             else
              (if s ⟨6, by omega⟩ then
                14
               else
                14)))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                3
               else
                3)
             else
              (if s ⟨6, by omega⟩ then
                3
               else
                3))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                4
               else
                4)
             else
              (if s ⟨6, by omega⟩ then
                4
               else
                4)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                2
               else
                2)
             else
              (if s ⟨6, by omega⟩ then
                2
               else
                2))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                5
               else
                5)
             else
              (if s ⟨6, by omega⟩ then
                5
               else
                5))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                0
               else
                0)
             else
              (if s ⟨6, by omega⟩ then
                0
               else
                0)))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                1
               else
                1)
             else
              (if s ⟨6, by omega⟩ then
                1
               else
                1))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                6
               else
                6)
             else
              (if s ⟨6, by omega⟩ then
                15
               else
                28)))))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (T hn).goal, s.Sat l) → rho s = 0 := by
  decide

theorem rho_step_aux :
    (plan hn).all (fun a => decide (∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 7)) (s : St),
    a ∈ plan hn → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a ∈ plan hn, ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha)
  exact h1 a ha s hs

/-- **The potential induction.** -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 7))), (T hn).Valid s π →
      (∀ l ∈ (T hn).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hmem : a ∈ plan hn := List.mem_toFinset.mp ha
      have h1 := rho_step a s hmem hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem rho_init : rho (fun _ => false) = 28 := by
  decide

theorem minLen_ge : 28 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h := length_lower_aux (fun _ => false) π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (T 7) = tri 7 = 28`** -/
theorem minLen_T : minLen (T hn) = 28 := by
  have h1 : minLen (T hn) ≤ 28 := by
    have := minLen_le_tri hn
    omega
  have h2 : 28 ≤ minLen (T hn) := minLen_ge
  omega

theorem minLen_T_tri : minLen (T hn) = 7 * (7 + 1) / 2 := by
  rw [minLen_T]

/-- **No valid plan from `0^7` of length `< 28` reaches the goal.** -/
theorem no_short_plan : ∀ π : List (Action (Fin 7)), (T hn).Solves π → 28 ≤ π.length := by
  intro π hπ
  have h1 := length_lower_aux (fun _ => false) π hπ.1 hπ.2
  rw [rho_init] at h1
  exact h1

/-- **`minLen (Tail 7) = 7*(7-1)/2 = 21`** -/
theorem minLen_Tail : minLen (Tail hn) = 21 := by
  have h := minLen_T_eq hn
  have hT : minLen (T hn) = 28 := minLen_T
  omega

theorem minLen_Tail_two : 2 * minLen (Tail hn) = 7 * (7 - 1) := by
  rw [minLen_Tail]

/-- The target inequality of `wip/leg2_barrier.md` at this `n`.** -/
theorem tail_law : 7 * (7 - 1) / 2 ≤ minLen (Tail hn) := by
  rw [minLen_Tail]

/-- The two states of the table of `wip/leg2_barrier.md`. -/
def sSuf0 : State (Fin 7) := fun v => v.val == 7 - 1

def sZ : State (Fin 7) := fun v => v.val != 0

theorem rho_suf0 : rho sSuf0 = 15 := by decide

theorem rho_z : rho sZ = 10 := by decide

/-- **Distance from `Suf 0 = 0^(n-1) 1`, the leg-2 start: at least `15`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_suf0 : ∀ π : List (Action (Fin 7)),
    (T hn).Valid sSuf0 π →
    (∀ l ∈ (T hn).goal, (run sSuf0 π).Sat l) → 15 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sSuf0 π hv hg
  rw [rho_suf0] at h
  exact h

/-- **Distance from `z = 0 1^(n-1)`, the leg-2 exit and the leg-3 start: at least `10`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_z : ∀ π : List (Action (Fin 7)),
    (T hn).Valid sZ π →
    (∀ l ∈ (T hn).goal, (run sZ π).Sat l) → 10 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sZ π hv hg
  rw [rho_z] at h
  exact h

end N7

/-! ## `n = 8` -/

namespace N8

theorem hn : 2 ≤ 8 := by omega

abbrev St := State (Fin 8)

/-- The exact distance from each state to the nearest goal state. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  28
                 else
                  29)
               else
                (if s ⟨7, by omega⟩ then
                  27
                 else
                  30))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  14
                 else
                  14)
               else
                (if s ⟨7, by omega⟩ then
                  26
                 else
                  31)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5)
               else
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  13
                 else
                  13)
               else
                (if s ⟨7, by omega⟩ then
                  25
                 else
                  32))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4)
               else
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  12
                 else
                  12)
               else
                (if s ⟨7, by omega⟩ then
                  24
                 else
                  33)))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3)
               else
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  11
                 else
                  11)
               else
                (if s ⟨7, by omega⟩ then
                  23
                 else
                  34))))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  6
                 else
                  6)
               else
                (if s ⟨7, by omega⟩ then
                  6
                 else
                  6))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  7
                 else
                  7)
               else
                (if s ⟨7, by omega⟩ then
                  7
                 else
                  7)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5)
               else
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  8
                 else
                  8)
               else
                (if s ⟨7, by omega⟩ then
                  8
                 else
                  8))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4)
               else
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  9
                 else
                  9)
               else
                (if s ⟨7, by omega⟩ then
                  9
                 else
                  9)))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3)
               else
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  10
                 else
                  10)
               else
                (if s ⟨7, by omega⟩ then
                  22
                 else
                  35)))))))
   else
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  15
                 else
                  15)
               else
                (if s ⟨7, by omega⟩ then
                  16
                 else
                  16))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  14
                 else
                  14)
               else
                (if s ⟨7, by omega⟩ then
                  17
                 else
                  17)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5)
               else
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  13
                 else
                  13)
               else
                (if s ⟨7, by omega⟩ then
                  18
                 else
                  18))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4)
               else
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  12
                 else
                  12)
               else
                (if s ⟨7, by omega⟩ then
                  19
                 else
                  19)))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3)
               else
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  11
                 else
                  11)
               else
                (if s ⟨7, by omega⟩ then
                  20
                 else
                  20))))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  6
                 else
                  6)
               else
                (if s ⟨7, by omega⟩ then
                  6
                 else
                  6))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  7
                 else
                  7)
               else
                (if s ⟨7, by omega⟩ then
                  7
                 else
                  7)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5)
               else
                (if s ⟨7, by omega⟩ then
                  5
                 else
                  5))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  8
                 else
                  8)
               else
                (if s ⟨7, by omega⟩ then
                  8
                 else
                  8))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4)
               else
                (if s ⟨7, by omega⟩ then
                  4
                 else
                  4))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  9
                 else
                  9)
               else
                (if s ⟨7, by omega⟩ then
                  9
                 else
                  9)))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)
               else
                (if s ⟨7, by omega⟩ then
                  1
                 else
                  1)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2)
               else
                (if s ⟨7, by omega⟩ then
                  2
                 else
                  2))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)
               else
                (if s ⟨7, by omega⟩ then
                  0
                 else
                  0)))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3)
               else
                (if s ⟨7, by omega⟩ then
                  3
                 else
                  3))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  10
                 else
                  10)
               else
                (if s ⟨7, by omega⟩ then
                  21
                 else
                  36))))))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (T hn).goal, s.Sat l) → rho s = 0 := by
  decide

theorem rho_step_aux :
    (plan hn).all (fun a => decide (∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 8)) (s : St),
    a ∈ plan hn → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a ∈ plan hn, ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha)
  exact h1 a ha s hs

/-- **The potential induction.** -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 8))), (T hn).Valid s π →
      (∀ l ∈ (T hn).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hmem : a ∈ plan hn := List.mem_toFinset.mp ha
      have h1 := rho_step a s hmem hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem rho_init : rho (fun _ => false) = 36 := by
  decide

theorem minLen_ge : 36 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h := length_lower_aux (fun _ => false) π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (T 8) = tri 8 = 36`** -/
theorem minLen_T : minLen (T hn) = 36 := by
  have h1 : minLen (T hn) ≤ 36 := by
    have := minLen_le_tri hn
    omega
  have h2 : 36 ≤ minLen (T hn) := minLen_ge
  omega

theorem minLen_T_tri : minLen (T hn) = 8 * (8 + 1) / 2 := by
  rw [minLen_T]

/-- **No valid plan from `0^8` of length `< 36` reaches the goal.** -/
theorem no_short_plan : ∀ π : List (Action (Fin 8)), (T hn).Solves π → 36 ≤ π.length := by
  intro π hπ
  have h1 := length_lower_aux (fun _ => false) π hπ.1 hπ.2
  rw [rho_init] at h1
  exact h1

/-- **`minLen (Tail 8) = 8*(8-1)/2 = 28`** -/
theorem minLen_Tail : minLen (Tail hn) = 28 := by
  have h := minLen_T_eq hn
  have hT : minLen (T hn) = 36 := minLen_T
  omega

theorem minLen_Tail_two : 2 * minLen (Tail hn) = 8 * (8 - 1) := by
  rw [minLen_Tail]

/-- The target inequality of `wip/leg2_barrier.md` at this `n`.** -/
theorem tail_law : 8 * (8 - 1) / 2 ≤ minLen (Tail hn) := by
  rw [minLen_Tail]

/-- The two states of the table of `wip/leg2_barrier.md`. -/
def sSuf0 : State (Fin 8) := fun v => v.val == 8 - 1

def sZ : State (Fin 8) := fun v => v.val != 0

theorem rho_suf0 : rho sSuf0 = 21 := by decide

theorem rho_z : rho sZ = 15 := by decide

/-- **Distance from `Suf 0 = 0^(n-1) 1`, the leg-2 start: at least `21`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_suf0 : ∀ π : List (Action (Fin 8)),
    (T hn).Valid sSuf0 π →
    (∀ l ∈ (T hn).goal, (run sSuf0 π).Sat l) → 21 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sSuf0 π hv hg
  rw [rho_suf0] at h
  exact h

/-- **Distance from `z = 0 1^(n-1)`, the leg-2 exit and the leg-3 start: at least `15`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_z : ∀ π : List (Action (Fin 8)),
    (T hn).Valid sZ π →
    (∀ l ∈ (T hn).goal, (run sZ π).Sat l) → 15 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sZ π hv hg
  rw [rho_z] at h
  exact h

end N8

/-! ## `n = 9` -/

namespace N9

theorem hn : 2 ≤ 9 := by omega

abbrev St := State (Fin 9)

/-- The exact distance from each state to the nearest goal state. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    36
                   else
                    37)
                 else
                  (if s ⟨8, by omega⟩ then
                    35
                   else
                    38))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    20
                   else
                    20)
                 else
                  (if s ⟨8, by omega⟩ then
                    34
                   else
                    39)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9)
                 else
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    19
                   else
                    19)
                 else
                  (if s ⟨8, by omega⟩ then
                    33
                   else
                    40))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8)
                 else
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    18
                   else
                    18)
                 else
                  (if s ⟨8, by omega⟩ then
                    32
                   else
                    41)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7)
                 else
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    17
                   else
                    17)
                 else
                  (if s ⟨8, by omega⟩ then
                    31
                   else
                    42))))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6)
                 else
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    16
                   else
                    16)
                 else
                  (if s ⟨8, by omega⟩ then
                    30
                   else
                    43)))))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    10
                   else
                    10)
                 else
                  (if s ⟨8, by omega⟩ then
                    10
                   else
                    10))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    11
                   else
                    11)
                 else
                  (if s ⟨8, by omega⟩ then
                    11
                   else
                    11)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9)
                 else
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    12
                   else
                    12)
                 else
                  (if s ⟨8, by omega⟩ then
                    12
                   else
                    12))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8)
                 else
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    13
                   else
                    13)
                 else
                  (if s ⟨8, by omega⟩ then
                    13
                   else
                    13)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7)
                 else
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    14
                   else
                    14)
                 else
                  (if s ⟨8, by omega⟩ then
                    14
                   else
                    14))))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6)
                 else
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    15
                   else
                    15)
                 else
                  (if s ⟨8, by omega⟩ then
                    29
                   else
                    44))))))))
   else
    (if s ⟨1, by omega⟩ then
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    21
                   else
                    21)
                 else
                  (if s ⟨8, by omega⟩ then
                    22
                   else
                    22))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    20
                   else
                    20)
                 else
                  (if s ⟨8, by omega⟩ then
                    23
                   else
                    23)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9)
                 else
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    19
                   else
                    19)
                 else
                  (if s ⟨8, by omega⟩ then
                    24
                   else
                    24))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8)
                 else
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    18
                   else
                    18)
                 else
                  (if s ⟨8, by omega⟩ then
                    25
                   else
                    25)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7)
                 else
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    17
                   else
                    17)
                 else
                  (if s ⟨8, by omega⟩ then
                    26
                   else
                    26))))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6)
                 else
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    16
                   else
                    16)
                 else
                  (if s ⟨8, by omega⟩ then
                    27
                   else
                    27)))))))
     else
      (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    10
                   else
                    10)
                 else
                  (if s ⟨8, by omega⟩ then
                    10
                   else
                    10))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    11
                   else
                    11)
                 else
                  (if s ⟨8, by omega⟩ then
                    11
                   else
                    11)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9)
                 else
                  (if s ⟨8, by omega⟩ then
                    9
                   else
                    9))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    12
                   else
                    12)
                 else
                  (if s ⟨8, by omega⟩ then
                    12
                   else
                    12))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8)
                 else
                  (if s ⟨8, by omega⟩ then
                    8
                   else
                    8))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    13
                   else
                    13)
                 else
                  (if s ⟨8, by omega⟩ then
                    13
                   else
                    13)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7)
                 else
                  (if s ⟨8, by omega⟩ then
                    7
                   else
                    7))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    14
                   else
                    14)
                 else
                  (if s ⟨8, by omega⟩ then
                    14
                   else
                    14))))))
       else
        (if s ⟨3, by omega⟩ then
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)
                 else
                  (if s ⟨8, by omega⟩ then
                    3
                   else
                    3)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4)
                 else
                  (if s ⟨8, by omega⟩ then
                    4
                   else
                    4))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)
                 else
                  (if s ⟨8, by omega⟩ then
                    2
                   else
                    2)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)
                 else
                  (if s ⟨8, by omega⟩ then
                    5
                   else
                    5)))))
         else
          (if s ⟨4, by omega⟩ then
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0)
                 else
                  (if s ⟨8, by omega⟩ then
                    0
                   else
                    0))))
           else
            (if s ⟨5, by omega⟩ then
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)
                 else
                  (if s ⟨8, by omega⟩ then
                    1
                   else
                    1)))
             else
              (if s ⟨6, by omega⟩ then
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6)
                 else
                  (if s ⟨8, by omega⟩ then
                    6
                   else
                    6))
               else
                (if s ⟨7, by omega⟩ then
                  (if s ⟨8, by omega⟩ then
                    15
                   else
                    15)
                 else
                  (if s ⟨8, by omega⟩ then
                    28
                   else
                    45)))))))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (T hn).goal, s.Sat l) → rho s = 0 := by
  decide

theorem rho_step_aux :
    (plan hn).all (fun a => decide (∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 9)) (s : St),
    a ∈ plan hn → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a ∈ plan hn, ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha)
  exact h1 a ha s hs

/-- **The potential induction.** -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 9))), (T hn).Valid s π →
      (∀ l ∈ (T hn).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hmem : a ∈ plan hn := List.mem_toFinset.mp ha
      have h1 := rho_step a s hmem hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem rho_init : rho (fun _ => false) = 45 := by
  decide

theorem minLen_ge : 45 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  have h := length_lower_aux (fun _ => false) π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (T 9) = tri 9 = 45`** -/
theorem minLen_T : minLen (T hn) = 45 := by
  have h1 : minLen (T hn) ≤ 45 := by
    have := minLen_le_tri hn
    omega
  have h2 : 45 ≤ minLen (T hn) := minLen_ge
  omega

theorem minLen_T_tri : minLen (T hn) = 9 * (9 + 1) / 2 := by
  rw [minLen_T]

/-- **No valid plan from `0^9` of length `< 45` reaches the goal.** -/
theorem no_short_plan : ∀ π : List (Action (Fin 9)), (T hn).Solves π → 45 ≤ π.length := by
  intro π hπ
  have h1 := length_lower_aux (fun _ => false) π hπ.1 hπ.2
  rw [rho_init] at h1
  exact h1

/-- **`minLen (Tail 9) = 9*(9-1)/2 = 36`** -/
theorem minLen_Tail : minLen (Tail hn) = 36 := by
  have h := minLen_T_eq hn
  have hT : minLen (T hn) = 45 := minLen_T
  omega

theorem minLen_Tail_two : 2 * minLen (Tail hn) = 9 * (9 - 1) := by
  rw [minLen_Tail]

/-- The target inequality of `wip/leg2_barrier.md` at this `n`.** -/
theorem tail_law : 9 * (9 - 1) / 2 ≤ minLen (Tail hn) := by
  rw [minLen_Tail]

/-- The two states of the table of `wip/leg2_barrier.md`. -/
def sSuf0 : State (Fin 9) := fun v => v.val == 9 - 1

def sZ : State (Fin 9) := fun v => v.val != 0

theorem rho_suf0 : rho sSuf0 = 28 := by decide

theorem rho_z : rho sZ = 21 := by decide

/-- **Distance from `Suf 0 = 0^(n-1) 1`, the leg-2 start: at least `28`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_suf0 : ∀ π : List (Action (Fin 9)),
    (T hn).Valid sSuf0 π →
    (∀ l ∈ (T hn).goal, (run sSuf0 π).Sat l) → 28 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sSuf0 π hv hg
  rw [rho_suf0] at h
  exact h

/-- **Distance from `z = 0 1^(n-1)`, the leg-2 exit and the leg-3 start: at least `21`.**  The plan that attains it has
to be checked against `(T n).acts`, which `decide` cannot unfold through `plan`,
so only the lower bound -- the direction legs 2 and 3 need -- is stated. -/
theorem lower_z : ∀ π : List (Action (Fin 9)),
    (T hn).Valid sZ π →
    (∀ l ∈ (T hn).goal, (run sZ π).Sat l) → 21 ≤ π.length := by
  intro π hv hg
  have h := length_lower_aux sZ π hv hg
  rw [rho_z] at h
  exact h

end N9

/-! ## Axiom audit -/

#print axioms Strips11.TwoGoalFinite.N4.minLen_T
#print axioms Strips11.TwoGoalFinite.N4.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N4.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N4.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N4.tail_law
#print axioms Strips11.TwoGoalFinite.N4.no_short_plan
#print axioms Strips11.TwoGoalFinite.N4.rho_suf0
#print axioms Strips11.TwoGoalFinite.N4.rho_z
#print axioms Strips11.TwoGoalFinite.N4.lower_suf0
#print axioms Strips11.TwoGoalFinite.N4.lower_z
#print axioms Strips11.TwoGoalFinite.N5.minLen_T
#print axioms Strips11.TwoGoalFinite.N5.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N5.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N5.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N5.tail_law
#print axioms Strips11.TwoGoalFinite.N5.no_short_plan
#print axioms Strips11.TwoGoalFinite.N5.rho_suf0
#print axioms Strips11.TwoGoalFinite.N5.rho_z
#print axioms Strips11.TwoGoalFinite.N5.lower_suf0
#print axioms Strips11.TwoGoalFinite.N5.lower_z
#print axioms Strips11.TwoGoalFinite.N6.minLen_T
#print axioms Strips11.TwoGoalFinite.N6.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N6.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N6.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N6.tail_law
#print axioms Strips11.TwoGoalFinite.N6.no_short_plan
#print axioms Strips11.TwoGoalFinite.N6.rho_suf0
#print axioms Strips11.TwoGoalFinite.N6.rho_z
#print axioms Strips11.TwoGoalFinite.N6.lower_suf0
#print axioms Strips11.TwoGoalFinite.N6.lower_z
#print axioms Strips11.TwoGoalFinite.N7.minLen_T
#print axioms Strips11.TwoGoalFinite.N7.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N7.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N7.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N7.tail_law
#print axioms Strips11.TwoGoalFinite.N7.no_short_plan
#print axioms Strips11.TwoGoalFinite.N7.rho_suf0
#print axioms Strips11.TwoGoalFinite.N7.rho_z
#print axioms Strips11.TwoGoalFinite.N7.lower_suf0
#print axioms Strips11.TwoGoalFinite.N7.lower_z
#print axioms Strips11.TwoGoalFinite.N8.minLen_T
#print axioms Strips11.TwoGoalFinite.N8.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N8.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N8.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N8.tail_law
#print axioms Strips11.TwoGoalFinite.N8.no_short_plan
#print axioms Strips11.TwoGoalFinite.N8.rho_suf0
#print axioms Strips11.TwoGoalFinite.N8.rho_z
#print axioms Strips11.TwoGoalFinite.N8.lower_suf0
#print axioms Strips11.TwoGoalFinite.N8.lower_z
#print axioms Strips11.TwoGoalFinite.N9.minLen_T
#print axioms Strips11.TwoGoalFinite.N9.minLen_T_tri
#print axioms Strips11.TwoGoalFinite.N9.minLen_Tail
#print axioms Strips11.TwoGoalFinite.N9.minLen_Tail_two
#print axioms Strips11.TwoGoalFinite.N9.tail_law
#print axioms Strips11.TwoGoalFinite.N9.no_short_plan
#print axioms Strips11.TwoGoalFinite.N9.rho_suf0
#print axioms Strips11.TwoGoalFinite.N9.rho_z
#print axioms Strips11.TwoGoalFinite.N9.lower_suf0
#print axioms Strips11.TwoGoalFinite.N9.lower_z

end TwoGoalFinite
end Strips11
