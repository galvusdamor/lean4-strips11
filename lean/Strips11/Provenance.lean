/-
  EXACT WRITE PROVENANCE FOR THE TWO-GOAL FAMILY, ALL n (swarm smw7tde3s m3; addendum 185).

  allShaped_plan, one_write_guard, zero_write_guard, no_zero_last, one_zero_self: the exact
  write provenance for T n, previously computation only.  1-map t |-> n-t, 0-map t |-> n-3-t.
  Needed because TwoGoalAll proves the plan SOLVES but not how often it writes each variable;
  the next person should add provenance alongside the plan, not after it.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE PROVENANCE ('SHELL') STRUCTURE OF THE TWO-GOAL FAMILY (swarm smw7tde3s, member m3).

  Every action of `TwoGoalAll.T n` has one of five shapes, and those shapes give the exact
  provenance of every write:

      one_write_guard :  a 1-write of `x t` with `t >= 1` has its guard at `t-1` or at `n-t`, value `1`
      zero_write_guard:  a 0-write of `x t` with `t <= n-3` has its guard at `t+1` or at `n-3-t`, value `0`
      no_zero_last    :  no action writes `x (n-1)` to `false`
      one_zero_self   :  a 1-write of `x 0` is a self-flip (`seedUp`)

  The two provenance maps are `t |-> n-t` (for 1s) and `t |-> n-3-t` (for 0s): the 0-side is NOT a
  mirror image of the 1-side, so the two count families of `TwoGoalCount` are not related by a
  symmetry of the family.

  `allShaped_plan` proves that every action of the plan (hence of the task) has one of the five
  shapes, and the four guards above are consequences of that.  Provenance was a computation
  (n <= 40) before this file; it is a theorem for all n now.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalCount

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3P

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-- The five action shapes of the family, stated on the literals only. -/
def Shaped (a : Action (Fin n)) : Prop :=
  (a.pre.var = a.eff.var ∧ a.pre.val = false ∧ a.eff.val = true ∧ a.eff.var.val = 0) ∨
  (a.pre.var = a.eff.var ∧ a.pre.val = true ∧ a.eff.val = false ∧ a.eff.var.val = n - 2) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val = a.pre.var.val + 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.eff.var.val + 1 = a.pre.var.val) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.pre.var.val + a.eff.var.val = n) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.pre.var.val + a.eff.var.val + 3 = n)

theorem shaped_up {i : ℕ} (h : i + 1 < n) : Shaped (up (n := n) i h) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem shaped_dn {i : ℕ} (h : i < n) (h1 : 1 ≤ i) : Shaped (dn (n := n) i h) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)))
  show (i - 1) + 1 = i
  omega

theorem shaped_seedUp {h : 0 < n} : Shaped (seedUp (n := n) h) :=
  Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem shaped_seedDn {h : 1 < n} : Shaped (seedDn (n := n) h) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

theorem shaped_jumpUp {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    Shaped (jumpUp (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))))
  show n - j + j = n
  omega

theorem shaped_jumpDn {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    Shaped (jumpDn (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))))
  show j - 1 + (n - 2 - j) + 3 = n
  omega

/-- No docstring here. -/
def AllShaped (L : List (Action (Fin n))) : Prop := ∀ a ∈ L, Shaped a

theorem allShaped_nil : AllShaped (n := n) [] := by
  intro a ha; simp at ha

theorem allShaped_upChain {a m : ℕ} (h : a + m < n) : AllShaped (upChain (n := n) a m h) := by
  induction m with
  | zero => intro x hx; simp [upChain] at hx
  | succ m ih =>
      intro x hx
      rw [upChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shaped_up (by omega)

theorem allShaped_dnChain {t m : ℕ} (h : t + 1 < n) (hm : m ≤ t + 1) :
    AllShaped (dnChain (n := n) t m h hm) := by
  induction m with
  | zero => intro x hx; simp [dnChain] at hx
  | succ m ih =>
      intro x hx
      rw [dnChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shaped_dn (by omega) (by omega)

theorem allShaped_roundA0 (hn : 2 ≤ n) : AllShaped (roundA0 (n := n) hn) := by
  intro a ha
  rw [roundA0] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped_seedUp
  · exact allShaped_upChain (by omega) a ha

theorem allShaped_roundB0 (hn : 2 ≤ n) (h3 : 3 ≤ n) : AllShaped (roundB0 (n := n) hn) := by
  intro a ha
  rw [roundB0, dif_pos h3] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped_seedDn
  · exact allShaped_dnChain (by omega) (by omega) a ha

theorem allShaped_roundAj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    AllShaped (roundAj (n := n) j h1 h) := by
  intro a ha
  rw [roundAj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped_jumpUp h1 h
  · exact allShaped_upChain (by omega) a ha

theorem allShaped_roundBj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    AllShaped (roundBj (n := n) j h1 h) := by
  intro a ha
  rw [roundBj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped_jumpDn h1 h
  · exact allShaped_dnChain (by omega) (by omega) a ha

theorem allShaped_roundBj' {j : ℕ} (h1 : 1 ≤ j) : AllShaped (roundBj' (n := n) j h1) := by
  intro a ha
  rw [roundBj'] at ha
  split at ha
  · exact allShaped_roundBj h1 ‹2 * j ≤ n - 2› a ha
  · simp at ha

theorem allShaped_stages (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), AllShaped (stages (n := n) hn m hm) := by
  intro m
  induction m with
  | zero => intro hm a ha; rw [stages] at ha; simp at ha
  | succ m ih =>
      intro hm a ha
      rw [stages] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact ih (by omega) a ha
        · exact allShaped_roundAj (by omega) (by omega) a ha
      · exact allShaped_roundBj' (by omega) a ha

/-- Every action available to the family has one of the five shapes. -/
theorem allShaped_plan (hn : 2 ≤ n) (h3 : 3 ≤ n) : AllShaped (plan (n := n) hn) := by
  intro a ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact allShaped_roundA0 hn a ha
    · exact allShaped_roundB0 hn h3 a ha
  · exact allShaped_stages hn _ _ a ha

theorem shaped_of_mem_acts (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) : Shaped a := by
  rw [show (T hn).acts = (plan hn).toFinset from rfl, List.mem_toFinset] at ha
  exact allShaped_plan hn h3 a ha

/-- A 1-write of `x t` (`t >= 1`) is guarded by `x (t-1) = 1` or `x (n-t) = 1`. -/
theorem one_write_guard (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hb : a.eff.val = true) (ht : 1 ≤ a.eff.var.val) :
    (a.pre.val = true ∧ a.pre.var.val = a.eff.var.val - 1) ∨
      (a.pre.val = true ∧ a.pre.var.val = n - a.eff.var.val) := by
  have hs := shaped_of_mem_acts hn h3 ha
  rcases hs with ⟨_, _, _, hz⟩ | ⟨_, _, he, _⟩ | h | ⟨_, he, _⟩ | h | ⟨_, he, _⟩
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · exact Or.inl ⟨h.1, by omega⟩
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · exact Or.inr ⟨h.1, by omega⟩
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)

/-- A 0-write of `x t` (`t <= n-3`) is guarded by `x (t+1) = 0` or `x (n-3-t) = 0`. -/
theorem zero_write_guard (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hb : a.eff.val = false) (ht : a.eff.var.val ≤ n - 3) :
    (a.pre.val = false ∧ a.pre.var.val = a.eff.var.val + 1) ∨
      (a.pre.val = false ∧ a.pre.var.val = n - 3 - a.eff.var.val) := by
  have hs := shaped_of_mem_acts hn h3 ha
  rcases hs with ⟨_, _, he, _⟩ | ⟨_, _, _, hz⟩ | ⟨_, he, _⟩ | h | ⟨_, he, _⟩ | h
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · exact Or.inl ⟨h.1, by omega⟩
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · exact Or.inr ⟨h.1, by omega⟩

/-- No action of the family writes the last variable to `false`. -/
theorem no_zero_last (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hb : a.eff.val = false) : a.eff.var.val ≠ n - 1 := by
  intro hlast
  have hs := shaped_of_mem_acts hn h3 ha
  rcases hs with ⟨_, _, he, _⟩ | ⟨_, _, _, hz⟩ | ⟨_, he, _⟩ | h | ⟨_, he, _⟩ | h
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega

/-- A 1-write of `x 0` is a self-flip (the only source of `1`s). -/
theorem one_zero_self (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hb : a.eff.val = true) (h0 : a.eff.var.val = 0) :
    a.pre.var.val = 0 ∧ a.pre.val = false := by
  have hs := shaped_of_mem_acts hn h3 ha
  rcases hs with ⟨hv, hp, _, _⟩ | ⟨_, _, he, _⟩ | h | ⟨_, he, _⟩ | h | ⟨_, he, _⟩
  · refine ⟨?_, hp⟩
    rw [hv]
    exact h0
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)
  · omega
  · exact absurd hb (by rw [he]; exact Bool.noConfusion)

#print axioms Strips11.M3P.one_write_guard
#print axioms Strips11.M3P.zero_write_guard
#print axioms Strips11.M3P.no_zero_last
#print axioms Strips11.M3P.one_zero_self
#print axioms Strips11.M3P.allShaped_plan

end M3P
end Strips11
