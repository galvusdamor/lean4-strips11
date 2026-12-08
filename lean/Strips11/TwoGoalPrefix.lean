/-
  **n + 1 <= minLen (T n)** -- the best all-n lower bound for the two-goal family (swarm smw7y6qhk m10;
  addendum 189).

  minLen_ge_succ : n + 1 <= minLen (T n) for all n >= 2.  The chain of improvements in one round was
  n/2+1 (TwoGoalCap.window) -> n (Barrier.minLen_ge_self, Inv, M6Rig.minLen_ge_n) -> n+1 (here).
  last_true_of_solves : every solving plan ends with x(n-1) = 1.
  shape_acts : the action set of T n is exactly the six families, characterised numerically.
  PREFIX INVARIANT (shape_step, good_step, good_run): every state reachable from 0^n has x(n-1) = 1 or
  its 1-set an initial segment; shape_last: no action writes x(n-1) to 0.
  THE NEW IDEA is the crossing lemma: at the FIRST write of x(n-1) := 1 the state is 1^(n-1) 0 and the
  guard forces x i = 1 for all i <= n-2.  That buys the +1 over n.
  BYPRODUCT: F i >= 1 for all i and G (n/2-1) >= 1 are proved for EVERY solving plan -- the depth-0
  case of the conjectured counts; the second subsumes Barrier.zeros_last.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE PREFIX INVARIANT OF THE TWO-GOAL FAMILY, AND `n + 1 <= minLen (T n)`.
-/
import Strips11.TwoGoalCount
import Strips11.TwoGoalSharp

set_option maxHeartbeats 2000000

namespace Strips11
namespace TwoGoPre

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count
open Strips11.M3

variable {n : ℕ}

/-- The set of `1`-positions is downward closed. -/
def Down (s : State (Fin n)) : Prop := ∀ i j : Fin n, i.val ≤ j.val → s j = true → s i = true

/-- Every reachable state has `x (n-1) = 1` or downward closed ones. -/
def Good (hn : 2 ≤ n) (s : State (Fin n)) : Prop :=
  s ⟨n - 1, by omega⟩ = true ∨ Down s

theorem down_false {s : State (Fin n)} (h : Down s) {i j : Fin n} (hij : i.val ≤ j.val)
    (hi : s i = false) : s j = false := by
  cases hj : s j with
  | false => rfl
  | true => rw [h i j hij hj] at hi; exact absurd hi (by simp)

/-- The numeric shape shared by every action of `T n`. -/
def Shape (a : Action (Fin n)) : Prop :=
  (a.pre.var.val = 0 ∧ a.pre.val = false ∧ a.eff.var.val = 0 ∧ a.eff.val = true) ∨
  (a.pre.var.val = n - 2 ∧ a.pre.val = true ∧ a.eff.var.val = n - 2 ∧ a.eff.val = false) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val = a.pre.var.val + 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.eff.var.val + 1 = a.pre.var.val) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val ≤ a.pre.var.val) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.eff.var.val + a.pre.var.val = n - 3 ∧
    a.pre.var.val ≤ a.eff.var.val)

theorem shape_last (hn : 2 ≤ n) {a : Action (Fin n)} (h : Shape a) {s : State (Fin n)}
    (hs : step s a ⟨n - 1, by omega⟩ = false) : s ⟨n - 1, by omega⟩ = false := by
  have hev : a.eff.var.val < n := a.eff.var.isLt
  have hpv : a.pre.var.val < n := a.pre.var.isLt
  by_cases he : (⟨n - 1, by omega⟩ : Fin n) = a.eff.var
  · exfalso
    have hv : a.eff.val = false := by rw [step_of_eq s a he] at hs; exact hs
    have hve : a.eff.var.val = n - 1 := by rw [← he]
    rcases h with ⟨-, -, -, h4⟩ | ⟨-, -, h3, -⟩ | ⟨-, h4, -⟩ | ⟨h1, h4, h3⟩ | ⟨-, h4, -⟩ |
      ⟨h1, h4, h3, h5⟩
    · rw [h4] at hv; exact absurd hv (by simp)
    · omega
    · rw [h4] at hv; exact absurd hv (by simp)
    · omega
    · rw [h4] at hv; exact absurd hv (by simp)
    · omega
  · rw [step_of_ne s a he] at hs; exact hs

theorem shape_top_val (hn : 2 ≤ n) {a : Action (Fin n)} (h : Shape a)
    (he : a.eff.var = (⟨n - 1, by omega⟩ : Fin n)) : a.eff.val = true := by
  have hev : a.eff.var.val < n := a.eff.var.isLt
  have hpv : a.pre.var.val < n := a.pre.var.isLt
  have hve : a.eff.var.val = n - 1 := by rw [he]
  rcases h with ⟨-, -, -, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, h4, -⟩ | ⟨h1, h4, h3⟩ | ⟨-, h4, -⟩ |
    ⟨h1, h4, h3, h5⟩
  · omega
  · omega
  · exact h4
  · omega
  · exact h4
  · omega

theorem shape_top_pre (hn : 2 ≤ n) {a : Action (Fin n)} (h : Shape a) {s : State (Fin n)}
    (he : a.eff.var = (⟨n - 1, by omega⟩ : Fin n)) (hsat : s.Sat a.pre)
    (hl : s ⟨n - 1, by omega⟩ = false) :
    a.pre.var = (⟨n - 2, by omega⟩ : Fin n) ∧ a.pre.val = true := by
  have hev : a.eff.var.val < n := a.eff.var.isLt
  have hpv : a.pre.var.val < n := a.pre.var.isLt
  have hve : a.eff.var.val = n - 1 := by rw [he]
  rcases h with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨h1, h4, h3⟩ | ⟨h1, h4, h3⟩ | ⟨h1, h4, h3⟩ |
    ⟨h1, h4, h3, h5⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by show a.pre.var.val = n - 2; omega), h1⟩
  · omega
  · exfalso
    have hp : a.pre.var.val = n - 1 := by omega
    have hsv : s a.pre.var = true := by rw [show s a.pre.var = a.pre.val from hsat, h1]
    rw [show a.pre.var = (⟨n - 1, by omega⟩ : Fin n) from Fin.ext hp] at hsv
    rw [hsv] at hl; exact absurd hl (by simp)
  · omega

theorem shape_step (hn : 2 ≤ n) {a : Action (Fin n)} (h : Shape a) {s : State (Fin n)}
    (hs : Down s) (hsat : s.Sat a.pre) (hlast : s ⟨n - 1, by omega⟩ = false) :
    step s a ⟨n - 1, by omega⟩ = true ∨ Down (step s a) := by
  have hev : a.eff.var.val < n := a.eff.var.isLt
  have hpv : a.pre.var.val < n := a.pre.var.isLt
  have hnl : ((⟨n - 1, by omega⟩ : Fin n)).val = n - 1 := rfl
  by_cases he : a.eff.var = (⟨n - 1, by omega⟩ : Fin n)
  · left
    rw [step_of_eq s a he.symm]
    exact shape_top_val hn h he
  · right
    intro i j hij hj
    by_cases hje : j = a.eff.var
    · subst hje
      have hval : a.eff.val = true := by rw [step_of_eq s a rfl] at hj; exact hj
      by_cases hie : i = a.eff.var
      · subst hie; rw [step_of_eq s a rfl]; exact hval
      · rw [step_of_ne s a hie]
        rcases h with ⟨hp, h1, hee, h4⟩ | ⟨hp, h1, hee, h4⟩ | ⟨h1, h4, h3⟩ |
          ⟨h1, h4, h3⟩ | ⟨h1, h4, h3⟩ | ⟨h1, h4, h3, h5⟩
        · exact absurd (Fin.ext (by omega : i.val = a.eff.var.val)) hie
        · exact absurd (h4.symm.trans hval) (by simp)
        · exact hs _ _ (by omega) (hsat.trans h1)
        · exact absurd (h4.symm.trans hval) (by simp)
        · exact hs _ _ (by omega) (hsat.trans h1)
        · exact absurd (h4.symm.trans hval) (by simp)
    · rw [step_of_ne s a hje] at hj
      by_cases hie : i = a.eff.var
      · subst hie
        rcases h with ⟨hp, h1, hee, h4⟩ | ⟨hp, h1, hee, h4⟩ | ⟨h1, h4, h3⟩ |
          ⟨h1, h4, h3⟩ | ⟨h1, h4, h3⟩ | ⟨h1, h4, h3, h5⟩
        · rw [step_of_eq s a rfl]; exact h4
        · exfalso
          have hje' : j = (⟨n - 1, by omega⟩ : Fin n) := Fin.ext (by omega)
          rw [← hje'] at hlast
          rw [hlast] at hj
          exact absurd hj (by simp)
        · rw [step_of_eq s a rfl]; exact h4
        · exfalso
          rw [down_false hs (i := a.pre.var) (j := j) (by omega) (hsat.trans h1)] at hj
          exact absurd hj (by simp)
        · rw [step_of_eq s a rfl]; exact h4
        · exfalso
          rw [down_false hs (i := a.pre.var) (j := j) (by omega) (hsat.trans h1)] at hj
          exact absurd hj (by simp)
      · rw [step_of_ne s a hie]
        exact hs i j hij hj

theorem top_step_true (hn : 2 ≤ n) {a : Action (Fin n)} (h : Shape a) {s : State (Fin n)}
    (htop : s ⟨n - 1, by omega⟩ = true) : step s a ⟨n - 1, by omega⟩ = true := by
  by_contra hc
  have hc' : step s a ⟨n - 1, by omega⟩ = false := by
    cases hh : step s a ⟨n - 1, by omega⟩ <;> simp_all
  rw [shape_last hn h hc'] at htop
  exact absurd htop (by simp)

theorem good_step (hn : 2 ≤ n) {a : Action (Fin n)} {s : State (Fin n)}
    (h : Shape a) (hgood : Good hn s) (hsat : s.Sat a.pre) : Good hn (step s a) := by
  by_cases htop : s ⟨n - 1, by omega⟩ = true
  · exact Or.inl (top_step_true hn h htop)
  · have hd : Down s := by
      rcases hgood with hh | hh
      · exact absurd hh htop
      · exact hh
    have hfalse : s ⟨n - 1, by omega⟩ = false := by
      cases hh : s ⟨n - 1, by omega⟩ <;> simp_all
    rcases shape_step hn h hd hsat hfalse with hh | hh
    · exact Or.inl hh
    · exact Or.inr hh

theorem good_run (hn : 2 ≤ n) : ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
    (∀ a ∈ π, Shape a) → ValidP s π → Good hn s → Good hn (run s π)
  | [], _, _, _, hs => hs
  | a :: t, s, hsh, hv, hs => by
      obtain ⟨hsat, hv'⟩ := hv
      exact good_run hn t (step s a) (fun b hb => hsh b (List.mem_cons_of_mem a hb)) hv'
        (good_step hn (hsh a List.mem_cons_self) hs hsat)

/-! ### The action set of `T n` has the shape -/

theorem shape_seedUp (h : 0 < n) : Shape (seedUp (n := n) h) := Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem shape_seedDn (h : 1 < n) : Shape (seedDn (n := n) h) := Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

theorem shape_up (i : ℕ) (h : i + 1 < n) : Shape (up (n := n) i h) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem shape_dn (i : ℕ) (h : i < n) (hi : 1 ≤ i) : Shape (dn (n := n) i h) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)))
  show i - 1 + 1 = i
  omega

theorem shape_jumpUp (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    Shape (jumpUp (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))))
  show j ≤ n - j
  omega

theorem shape_jumpDn (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    Shape (jumpDn (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))))
  · show n - 2 - j + (j - 1) = n - 3
    omega
  · show j - 1 ≤ n - 2 - j
    omega

theorem shape_upChain : ∀ (a m : ℕ) (h : a + m < n), ∀ x ∈ upChain (n := n) a m h, Shape x
  | a, 0, h, x, hx => by simp [upChain] at hx
  | a, m + 1, h, x, hx => by
      rw [upChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact shape_upChain a m (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shape_up _ _

theorem shape_dnChain : ∀ (t m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1),
    ∀ x ∈ dnChain (n := n) t m h hm, Shape x
  | t, 0, h, hm, x, hx => by simp [dnChain] at hx
  | t, m + 1, h, hm, x, hx => by
      rw [dnChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact shape_dnChain t m (by omega) (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shape_dn _ _ (by omega)

theorem shape_roundA0 {hn : 2 ≤ n} : ∀ x ∈ roundA0 (n := n) hn, Shape x := by
  intro x hx
  rw [roundA0] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact shape_seedUp _
  · exact shape_upChain _ _ _ x hx

theorem shape_roundB0 {hn : 2 ≤ n} : ∀ x ∈ roundB0 (n := n) hn, Shape x := by
  intro x hx
  rw [roundB0] at hx
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact shape_seedDn _
    · exact shape_dnChain _ _ _ _ x hx
  · rw [dif_neg h3] at hx
    rcases List.mem_singleton.mp hx with rfl
    exact shape_seedDn _

theorem shape_roundAj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    ∀ x ∈ roundAj (n := n) j h1 h, Shape x := by
  intro x hx
  rw [roundAj] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact shape_jumpUp _ _ _
  · exact shape_upChain _ _ _ x hx

theorem shape_roundBj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    ∀ x ∈ roundBj (n := n) j h1 h, Shape x := by
  intro x hx
  rw [roundBj] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact shape_jumpDn _ _ _
  · exact shape_dnChain _ _ _ _ x hx

theorem shape_roundBj' (j : ℕ) (h1 : 1 ≤ j) :
    ∀ x ∈ roundBj' (n := n) j h1, Shape x := by
  intro x hx
  rw [roundBj'] at hx
  by_cases h : 2 * j ≤ n - 2
  · rw [dif_pos h] at hx
    exact shape_roundBj j h1 h x hx
  · rw [dif_neg h] at hx
    exact absurd hx (by simp)

theorem shape_stages {hn : 2 ≤ n} :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), ∀ x ∈ stages (n := n) hn m hm, Shape x
  | 0, _, x, hx => by simp [stages] at hx
  | m + 1, hm, x, hx => by
      have hm' : m ≤ (n - 1) / 2 := by omega
      rw [stages] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact shape_stages m hm' x hx
        · exact shape_roundAj _ _ _ x hx
      · exact shape_roundBj' _ _ x hx

theorem shape_plan {hn : 2 ≤ n} : ∀ a ∈ plan (n := n) hn, Shape a := by
  intro a ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact shape_roundA0 a ha
    · exact shape_roundB0 a ha
  · exact shape_stages _ _ a ha

theorem shape_acts {hn : 2 ≤ n} {a : Action (Fin n)} (ha : a ∈ (T hn).acts) : Shape a :=
  shape_plan a (by simpa [T] using ha)

/-! ### Counting consequences -/

theorem halfmem (hn : 2 ≤ n) : n / 2 - 1 < n := by omega

theorem half_sub_le (hn : 2 ≤ n) : n / 2 - 1 ≤ n - 2 := by omega

theorem validP_of_valid {T : Task (Fin n)} : ∀ {s : State (Fin n)} {π : List (Action (Fin n))},
    T.Valid s π → ValidP s π
  | s, [], _ => trivial
  | s, a :: t, h => by
      obtain ⟨-, hsat, hrest⟩ := h
      exact ⟨hsat, validP_of_valid hrest⟩

theorem mem_of_valid {T : Task (Fin n)} : ∀ {s : State (Fin n)} {π : List (Action (Fin n))},
    T.Valid s π → ∀ a ∈ π, a ∈ T.acts
  | s, [], _, a, ha => absurd ha (by simp)
  | s, a :: t, h, b, hb => by
      obtain ⟨hmem, -, hrest⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hmem
      · exact mem_of_valid hrest b hb

theorem ones_append_le (φ ρ : List (Action (Fin n))) (i : Fin n) :
    ones φ i ≤ ones (φ ++ ρ) i := by
  induction φ with
  | nil => exact Nat.zero_le _
  | cons a t ih => rw [List.cons_append, ones_cons, ones_cons]; omega

theorem zeros_append_le (φ ρ : List (Action (Fin n))) (i : Fin n) :
    zeros φ i ≤ zeros (φ ++ ρ) i := by
  induction φ with
  | nil => exact Nat.zero_le _
  | cons a t ih => rw [List.cons_append, zeros_cons, zeros_cons]; omega

theorem zeros_le_append (φ ρ : List (Action (Fin n))) (i : Fin n) :
    zeros ρ i ≤ zeros (φ ++ ρ) i := by
  induction φ with
  | nil => simp
  | cons a t ih => rw [List.cons_append, zeros_cons]; omega

theorem ones_pos {s : State (Fin n)} {π : List (Action (Fin n))} {i : Fin n}
    (h0 : s i = false) (h1 : (run s π) i = true) : 1 ≤ ones π i := by
  induction π generalizing s with
  | nil => rw [run] at h1; rw [h0] at h1; exact absurd h1 (by simp)
  | cons a t ih =>
      by_cases hw : a.eff.var = i ∧ a.eff.val = true
      · rw [ones_cons, if_pos hw]; omega
      · have h0' : (step s a) i = false := by
          by_cases hv : a.eff.var = i
          · have hfv : a.eff.val = false := by
              cases hh : a.eff.val with
              | false => rfl
              | true => exact absurd ⟨hv, hh⟩ hw
            rw [step_of_eq s a hv.symm]; exact hfv
          · rw [step_of_ne s a (Ne.symm hv)]; exact h0
        have hrec : 1 ≤ ones t i := ih h0' h1
        rw [ones_cons]
        by_cases hc : a.eff.var = i ∧ a.eff.val = true
        · rw [if_pos hc]; omega
        · rw [if_neg hc]; omega

theorem zeros_pos {s : State (Fin n)} {π : List (Action (Fin n))} {i : Fin n}
    (h0 : s i = true) (h1 : (run s π) i = false) : 1 ≤ zeros π i := by
  induction π generalizing s with
  | nil => rw [run] at h1; rw [h0] at h1; exact absurd h1 (by simp)
  | cons a t ih =>
      by_cases hw : a.eff.var = i ∧ a.eff.val = false
      · rw [zeros_cons, if_pos hw]; omega
      · have h0' : (step s a) i = true := by
          by_cases hv : a.eff.var = i
          · have htv : a.eff.val = true := by
              cases hh : a.eff.val with
              | false => exact absurd ⟨hv, hh⟩ hw
              | true => rfl
            rw [step_of_eq s a hv.symm]; exact htv
          · rw [step_of_ne s a (Ne.symm hv)]; exact h0
        have hrec : 1 ≤ zeros t i := ih h0' h1
        rw [zeros_cons]
        by_cases hc : a.eff.var = i ∧ a.eff.val = false
        · rw [if_pos hc]; omega
        · rw [if_neg hc]; omega

theorem init_good (hn : 2 ≤ n) : Good hn (T hn).init := by
  refine Or.inr ?_
  intro i j _ hj
  exact absurd hj (by simp [T])

theorem goal_lits (hn : 2 ≤ n) {s : State (Fin n)} (hs : ∀ l ∈ (T hn).goal, s.Sat l) :
    s ⟨n / 2, by omega⟩ = true ∧ s ⟨n / 2 - 1, by omega⟩ = false := by
  constructor
  · have h := hs ⟨⟨n / 2, by omega⟩, true⟩ (by simp [T, goalF])
    simpa using h
  · have h := hs ⟨⟨n / 2 - 1, by omega⟩, false⟩ (by simp [T, goalF])
    simpa using h

theorem not_down_goal (hn : 2 ≤ n) {s : State (Fin n)}
    (hs : ∀ l ∈ (T hn).goal, s.Sat l) : ¬ Down s := by
  intro hd
  obtain ⟨h1, h2⟩ := goal_lits hn hs
  have h3 : s ⟨n / 2 - 1, by omega⟩ = true := hd _ _ (by show n / 2 - 1 ≤ n / 2; omega) h1
  rw [h2] at h3
  exact absurd h3 (by simp)

theorem last_true_of_solves (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) : (run (T hn).init π) ⟨n - 1, by omega⟩ = true := by
  obtain ⟨hv, hg⟩ := hπ
  have hgood : Good hn (run (T hn).init π) :=
    good_run hn π _ (fun a ha => shape_acts (mem_of_valid hv a ha)) (validP_of_valid hv)
      (init_good hn)
  rcases hgood with h | h
  · exact h
  · exact absurd h (not_down_goal hn hg)

theorem crossing (hn : 2 ≤ n) : ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
    (∀ a ∈ π, Shape a) → ValidP s π → Good hn s → s ⟨n - 1, by omega⟩ = false →
    (run s π) ⟨n - 1, by omega⟩ = true →
    ∃ φ a ψ, π = φ ++ a :: ψ ∧ (run s φ) ⟨n - 1, by omega⟩ = false ∧
      a.eff.var = ⟨n - 1, by omega⟩ ∧ a.eff.val = true ∧
      a.pre.var = ⟨n - 2, by omega⟩ ∧ a.pre.val = true
  | [], s, _, _, _, h0, h1 => by rw [run] at h1; rw [h0] at h1; exact absurd h1 (by simp)
  | a :: t, s, hsh, hv, hgood, h0, h1 => by
      obtain ⟨hsat, hv'⟩ := hv
      have hsha : Shape a := hsh a List.mem_cons_self
      have hsh' : ∀ b ∈ t, Shape b := fun b hb => hsh b (List.mem_cons_of_mem a hb)
      have hgood' : Good hn (step s a) := good_step hn hsha hgood hsat
      by_cases hw : a.eff.var = (⟨n - 1, by omega⟩ : Fin n) ∧ a.eff.val = true
      · obtain ⟨he, hval⟩ := hw
        obtain ⟨hpv, hpval⟩ := shape_top_pre hn hsha he hsat h0
        exact ⟨[], a, t, rfl, h0, he, hval, hpv, hpval⟩
      · have h0' : step s a ⟨n - 1, by omega⟩ = false := by
          by_contra hc
          have hc' : step s a ⟨n - 1, by omega⟩ = true := by
            cases hh : step s a ⟨n - 1, by omega⟩ <;> simp_all
          by_cases he : a.eff.var = (⟨n - 1, by omega⟩ : Fin n)
          · exact hw ⟨he, by rw [step_of_eq s a he.symm] at hc'; exact hc'⟩
          · rw [step_of_ne s a (Ne.symm he)] at hc'
            rw [hc'] at h0; exact absurd h0 (by simp)
        obtain ⟨φ, a', ψ, heq, hφ, hev, hval, hprev, hpre⟩ :=
          crossing hn t (step s a) hsh' hv' hgood' h0' (by rw [run] at h1; exact h1)
        exact ⟨a :: φ, a', ψ, by rw [heq]; rfl, hφ, hev, hval, hprev, hpre⟩

theorem topmem (hn : 2 ≤ n) : n - 1 < n := by omega

theorem minLen_ge_succ (hn : 2 ≤ n) : n + 1 ≤ minLen (T hn) := by
  classical
  have key : ∀ π : List (Action (Fin n)), (T hn).Solves π →
      (∀ i : Fin n, 1 ≤ ones π i) ∧
      (∀ i : Fin n, i = (⟨n / 2 - 1, halfmem hn⟩ : Fin n) → 1 ≤ zeros π i) := by
    intro π hπ
    obtain ⟨hv, hg⟩ := hπ
    have hvalidP : ValidP (T hn).init π := validP_of_valid hv
    have hshape : ∀ a ∈ π, Shape a := fun a ha => shape_acts (mem_of_valid hv a ha)
    have hlast : (run (T hn).init π) ⟨n - 1, topmem hn⟩ = true :=
      last_true_of_solves hn ⟨hv, hg⟩
    have h0 : ∀ i : Fin n, (T hn).init i = false := by intro i; simp [T]
    obtain ⟨φ, a, ψ, heq, hφlast, heff, hval, hpre, hpreval⟩ :=
      crossing hn π (T hn).init hshape hvalidP (init_good hn) (h0 _) hlast
    have hgoodφ : Good hn (run (T hn).init φ) :=
      good_run hn φ _ (fun b hb => hshape b (by rw [heq]; exact List.mem_append_left _ hb))
        (((validP_append (T hn).init φ (a :: ψ)).mp (heq ▸ hvalidP)).1) (init_good hn)
    have hdownφ : Down (run (T hn).init φ) := by
      rcases hgoodφ with hh | hh
      · rw [hh] at hφlast; exact absurd hφlast (by simp)
      · exact hh
    have hvφ : ValidP (run (T hn).init φ) (a :: ψ) :=
      ((validP_append (T hn).init φ (a :: ψ)).mp (heq ▸ hvalidP)).2
    obtain ⟨hsat, -⟩ := hvφ
    have hpre' : (run (T hn).init φ) a.pre.var = true := by
      rw [show (run (T hn).init φ) a.pre.var = a.pre.val from hsat, hpreval]
    have hall : ∀ i : Fin n, i.val ≤ n - 2 → (run (T hn).init φ) i = true := by
      intro i hi
      exact hdownφ i a.pre.var (by rw [hpre]; exact hi) hpre'
    constructor
    · intro i
      by_cases hi : i.val ≤ n - 2
      · have h1 : (run (T hn).init φ) i = true := hall i hi
        have h2 : (T hn).init i = false := by simp [T]
        have h3 : 1 ≤ ones φ i := ones_pos h2 h1
        have h4 : ones φ i ≤ ones π i := heq ▸ ones_append_le φ (a :: ψ) i
        omega
      · have hiv : i.val = n - 1 := by have := i.isLt; omega
        have h1 : (run (T hn).init π) i = true := by
          rw [show i = (⟨n - 1, topmem hn⟩ : Fin n) from Fin.ext hiv]; exact hlast
        have h2 : (T hn).init i = false := by simp [T]
        exact ones_pos h2 h1
    · intro i hic
      subst hic
      have h1 : (run (T hn).init φ) (⟨n / 2 - 1, halfmem hn⟩ : Fin n) = true :=
        hall _ (half_sub_le hn)
      have h2 : (run (T hn).init π) (⟨n / 2 - 1, halfmem hn⟩ : Fin n) = false :=
        (goal_lits hn hg).2
      have h3 : (run (T hn).init (φ ++ a :: ψ)) (⟨n / 2 - 1, halfmem hn⟩ : Fin n) = false := by
        rw [← heq]; exact h2
      rw [run_append'] at h3
      have h4 : 1 ≤ zeros (a :: ψ) (⟨n / 2 - 1, halfmem hn⟩ : Fin n) :=
        zeros_pos (s := run (T hn).init φ) (π := a :: ψ)
          (i := (⟨n / 2 - 1, halfmem hn⟩ : Fin n)) h1 h3
      have h5 : zeros (a :: ψ) (⟨n / 2 - 1, halfmem hn⟩ : Fin n)
          ≤ zeros π (⟨n / 2 - 1, halfmem hn⟩ : Fin n) := by
        rw [heq]
        exact zeros_le_append φ (a :: ψ) _
      omega
  have hmain := minLen_ge_of_counts hn (fun _ => 1)
    (fun i => if i = (⟨n / 2 - 1, halfmem hn⟩ : Fin n) then 1 else 0)
    (fun π hπ i => (key π hπ).1 i)
    (fun π hπ i => by
      by_cases hic : i = (⟨n / 2 - 1, halfmem hn⟩ : Fin n)
      · rw [if_pos hic]; exact (key π hπ).2 i hic
      · rw [if_neg hic]; omega)
  have h2 : (∑ i : Fin n, (1:ℕ)) = n := by simp
  have h3 : (∑ i : Fin n,
      (if i = (⟨n / 2 - 1, halfmem hn⟩ : Fin n) then (1:ℕ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (⟨n / 2 - 1, halfmem hn⟩ : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  omega

end TwoGoPre
end Strips11

#print axioms Strips11.TwoGoPre.minLen_ge_succ
#print axioms Strips11.TwoGoPre.last_true_of_solves
#print axioms Strips11.TwoGoPre.shape_acts
