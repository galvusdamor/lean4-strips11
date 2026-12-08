/-
**A bidirectional-pair counting bound for geodesic Hamiltonian enumerations.**

Primary source: S. Edelkamp, J. Fink, P. Gregor, A. Jonsson, B. Nebel,
*Intermediate Results on the Complexity of STRIPS^1_1*, arXiv:2602.08708v1 (9 Feb 2026),
§"Shortest Plans in Good Tasks" (Definition 1, Lemmas 1-2, Theorem 1).

The source proves `minLen ≤ 3 * 2^(n-2)` for `n ≥ 16` on *good* instances from two lemmas:

* Lemma 1: for every variable `v` the state graph contains at least `2^(n-3)` bidirectional
  edges in coordinate `v`.  As stated this needs the two writers of `v` to have **distinct**
  guard variables, neither equal to `v`; the paper's Definition 1 only asks for non-complementary
  guards, and a self-guarded writer (`pre = eff` or `pre = ¬eff`) produces no bidirectional edge at
  all, so Lemma 1 is false as stated.  `card_three` below is the correct hypothesis-laden count.
* Lemma 2: "total incidence `n * 2^(n-2)`, each vertex at most `n`, hence `2^(n-2)` vertices of
  degree `≥ n/4`".  The average degree is *exactly* `n/4`, so this counting step yields only
  `2^(n-2)` vertices of degree `≥ 1`; no vertex of degree `n/4` is forced.  The theorem's proof
  therefore does not go through as published.

This file replaces the defective step by a sharp count that needs no degree-distribution lemma.
The mechanism (`posn_pair_consec`) is the *shortcut* argument: if both ends of a bidirectional
edge are visited by a shortest plan, they must be consecutive on it, because otherwise the edge
short-cuts the plan.  Writing `t⁺` for `t` with the written coordinate flipped, every `t` in a
`2^(n-3)`-sized subcube yields one bidirectional pair `{t, t⁺}`, and the assignment
`(v, t) ↦ min (posn t) (posn t⁺)` is injective (the pair `{t, t⁺}` determines `v` and `t`).
Hence, in a geodesic Hamiltonian enumeration of the `n`-cube, `8 * 2^(n-3) = 2^n` distinct
positions must fit into the `2^n - 1` steps: a contradiction for `n ≥ 8`.

**Result** (`no_rich_enum`, `not_rich_of_minLen_top`, `minLen_le_of_rich`): a task in which both
values of every variable are writable by actions whose preconditions read variables other than the
written one, with jointly satisfiable guards, has `minLen ≤ 2^n - 2` for every `n ≥ 8`: **no such
task admits a Hamiltonian plan**.  Equivalently (contrapositive): any task with `minLen = 2^n - 1`
and `n ≥ 8` must have a variable all of whose writer pairs are self-guarded or have complementary
guard literals — under `NoSelf`, some variable's two writers read the *same* variable with opposite
values.  The 8-variable threshold is sharp for the count (`n·2^(n-3) ≤ 2^n - 1` for `n ≤ 7`), and
the tree's `n = 4` extremal task `ClassMax.N4.T` is rich and Hamiltonian, as permitted.

Not a PolyPlans bound: this bounds `minLen` only for tasks with the stated richness hypothesis.
-/
import Strips11.HamCriterion

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Strips11
namespace BidirRich

open HamCrit
open Strips11.Witness

variable {n : ℕ}

/-! ### Counting states with fixed coordinates -/

/-- Setting a coordinate twice: the second wins. -/
theorem set_set (t : State (Fin n)) (w : Fin n) (b c : Bool) :
    (t.set ⟨w, c⟩).set ⟨w, b⟩ = t.set ⟨w, b⟩ := by
  funext x
  by_cases hx : x = w
  · subst hx; rw [State.set_same, State.set_same]
  · simp [State.set, hx]

/-- **Halving lemma.**  Flipping a single coordinate is a bijection between the two halves of any
coordinate-independent predicate. -/
theorem card_halves {P : State (Fin n) → Prop} [DecidablePred P] (w : Fin n) (b : Bool)
    (hP : ∀ t, P t → P (t.set ⟨w, b⟩) ∧ P (t.set ⟨w, !b⟩)) :
    (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = b)).card
      = (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = !b)).card := by
  classical
  have key : ∀ t : State (Fin n), t w = b → (t.set ⟨w, !b⟩).set ⟨w, b⟩ = t := by
    intro t ht
    rw [set_set]
    exact State.set_eq_self ht
  have key2 : ∀ t : State (Fin n), t w = !b → (t.set ⟨w, b⟩).set ⟨w, !b⟩ = t := by
    intro t ht
    rw [set_set]
    exact State.set_eq_self ht
  refine Finset.card_bij (fun t _ => t.set ⟨w, !b⟩) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨(hP t ht.1).2, State.set_same _ _⟩
  · intro t₁ h₁ t₂ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [← key t₁ h₁.2, ← key t₂ h₂.2, heq]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨t.set ⟨w, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hP t ht.1).1, State.set_same _ _⟩
    · exact key2 t ht.2

/-- The two halves of a coordinate-independent predicate add up: `2 * |P ∧ w = b| = |P|`. -/
theorem two_mul_card {P : State (Fin n) → Prop} [DecidablePred P] (w : Fin n) (b : Bool)
    (hP : ∀ t, P t → P (t.set ⟨w, b⟩) ∧ P (t.set ⟨w, !b⟩)) :
    2 * (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = b)).card
      = (Finset.univ.filter P).card := by
  classical
  have hhalf := card_halves (P := P) w b hP
  have hunion : (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = b))
      ∪ (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = !b))
      = (Finset.univ.filter P) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hw : t w = b
      · exact Or.inl ⟨h, hw⟩
      · refine Or.inr ⟨h, ?_⟩
        cases h1 : t w <;> cases h2 : b <;> simp_all
  have hdisj : Disjoint (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = b))
      (Finset.univ.filter (fun t : State (Fin n) => P t ∧ t w = !b)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hb2 : t w = !b := h2.2
    rw [h1.2] at hb2
    cases b
    · simp at hb2
    · simp at hb2
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hhalf]
  ring

/-- One coordinate constraint: exactly half of the `2 ^ n` states. -/
theorem card_coord (w : Fin n) (b : Bool) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun t : State (Fin n) => t w = b)).card = 2 ^ (n - 1) := by
  classical
  have h := two_mul_card (n := n) (P := fun _ : State (Fin n) => True) w b
    (by intro t _; exact ⟨trivial, trivial⟩)
  have h' : 2 * (Finset.univ.filter (fun t : State (Fin n) => t w = b)).card = 2 ^ n := by
    have h1 : (Finset.univ.filter (fun _ : State (Fin n) => True))
        = (Finset.univ : Finset (State (Fin n))) := Finset.filter_true _
    have hc : (Finset.univ : Finset (State (Fin n))).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun]
      simp
    rw [h1, hc] at h
    simpa using h
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, pow_succ']
  rw [hpow] at h'
  omega

/-- Two coordinate constraints: a quarter of the states. -/
theorem card_two (u₁ u₂ : Fin n) (h₁₂ : u₁ ≠ u₂) (b₁ b₂ : Bool) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun t : State (Fin n) => t u₁ = b₁ ∧ t u₂ = b₂)).card
      = 2 ^ (n - 2) := by
  classical
  have hP : ∀ t : State (Fin n), (t u₁ = b₁) →
      ((t.set ⟨u₂, b₂⟩) u₁ = b₁) ∧ ((t.set ⟨u₂, !b₂⟩) u₁ = b₁) := by
    intro t ht
    constructor
    · rw [State.set_other _ _ h₁₂]; exact ht
    · rw [State.set_other _ _ h₁₂]; exact ht
  have h := two_mul_card (n := n) (P := fun t : State (Fin n) => t u₁ = b₁) u₂ b₂ hP
  have hc := card_coord (n := n) u₁ b₁ (by omega)
  have h' : 2 * (Finset.univ.filter (fun t : State (Fin n) => t u₁ = b₁ ∧ t u₂ = b₂)).card
      = 2 ^ (n - 1) := by
    rw [← hc]; exact h
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, pow_succ']
  rw [hpow] at h'
  omega

/-- **Three coordinate constraints: an eighth of the states.**  This is the correct form of the
source's Lemma 1 count: it needs three *distinct* coordinates (the written variable and two
distinct guard variables). -/
theorem card_three (u₁ u₂ u₃ : Fin n) (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    (b₁ b₂ b₃ : Bool) (hn : 3 ≤ n) :
    (Finset.univ.filter (fun t : State (Fin n) =>
      t u₁ = b₁ ∧ t u₂ = b₂ ∧ t u₃ = b₃)).card = 2 ^ (n - 3) := by
  classical
  have hP : ∀ t : State (Fin n), (t u₁ = b₁ ∧ t u₂ = b₂) →
      ((t.set ⟨u₃, b₃⟩) u₁ = b₁ ∧ (t.set ⟨u₃, b₃⟩) u₂ = b₂) ∧
      ((t.set ⟨u₃, !b₃⟩) u₁ = b₁ ∧ (t.set ⟨u₃, !b₃⟩) u₂ = b₂) := by
    intro t ht
    constructor
    · exact ⟨by rw [State.set_other _ _ h₁₃]; exact ht.1,
             by rw [State.set_other _ _ h₂₃]; exact ht.2⟩
    · exact ⟨by rw [State.set_other _ _ h₁₃]; exact ht.1,
             by rw [State.set_other _ _ h₂₃]; exact ht.2⟩
  have h := two_mul_card (n := n)
    (P := fun t : State (Fin n) => t u₁ = b₁ ∧ t u₂ = b₂) u₃ b₃ hP
  have hc := card_two (n := n) u₁ u₂ h₁₂ b₁ b₂ (by omega)
  have h' : 2 * (Finset.univ.filter (fun t : State (Fin n) =>
      t u₁ = b₁ ∧ t u₂ = b₂ ∧ t u₃ = b₃)).card = 2 ^ (n - 2) := by
    rw [← hc]; simpa only [and_assoc] using h
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, pow_succ']
  rw [hpow] at h'
  omega

/-! ### The shortcut lemma for enumerated states -/

/-- **One enabled action cannot move more than one position forward.**  This is the shortcut
argument in the `NoShortcut` form used by `HamCriterion`. -/
theorem posn_step_le {A : Finset (Action (Fin n))} {s : Fin (2 ^ n) → State (Fin n)}
    (hb : Function.Bijective s) (hgeo : NoShortcut A s)
    {x : State (Fin n)} {a : Action (Fin n)} (ha : a ∈ A) (hpre : x.Sat a.pre) :
    (posn s hb (step x a) : ℕ) ≤ (posn s hb x : ℕ) + 1 := by
  obtain ⟨j, hj, hle⟩ := hgeo (posn s hb x) a ha (by rw [posn_spec s hb x]; exact hpre)
  have hjeq : j = posn s hb (step x a) := by
    apply hb.1
    rw [hj, posn_spec s hb x, posn_spec s hb (step x a)]
  rw [hjeq] at hle
  exact hle

/-- **The two ends of a bidirectional pair are consecutive in the enumeration.**  If `t` satisfies
both guard literals and `t` has the written coordinate false, the pair `{t, t⁺}` is bidirectional,
so the two positions differ by exactly one. -/
theorem posn_pair_consec {A : Finset (Action (Fin n))} {s : Fin (2 ^ n) → State (Fin n)}
    (hb : Function.Bijective s) (hgeo : NoShortcut A s)
    {v u₁ u₂ : Fin n} {b₁ b₂ : Bool} (h₁v : u₁ ≠ v) (h₂v : u₂ ≠ v)
    (ha₁ : (⟨⟨u₁, b₁⟩, ⟨v, true⟩⟩ : Action (Fin n)) ∈ A)
    (ha₂ : (⟨⟨u₂, b₂⟩, ⟨v, false⟩⟩ : Action (Fin n)) ∈ A)
    {t : State (Fin n)} (h₁ : t u₁ = b₁) (h₂ : t u₂ = b₂) (h₃ : t v = false) :
    (posn s hb (t.set ⟨v, true⟩) : ℕ) = (posn s hb t : ℕ) + 1 ∨
      (posn s hb t : ℕ) = (posn s hb (t.set ⟨v, true⟩) : ℕ) + 1 := by
  have hfwd : (posn s hb (t.set ⟨v, true⟩) : ℕ) ≤ (posn s hb t : ℕ) + 1 := by
    have hpre : t.Sat (⟨u₁, b₁⟩ : Lit (Fin n)) := h₁
    have hst : step t (⟨⟨u₁, b₁⟩, ⟨v, true⟩⟩ : Action (Fin n)) = t.set ⟨v, true⟩ := rfl
    have := posn_step_le hb hgeo ha₁ hpre
    rwa [hst] at this
  have hbwd : (posn s hb t : ℕ) ≤ (posn s hb (t.set ⟨v, true⟩) : ℕ) + 1 := by
    have hpre : (t.set ⟨v, true⟩).Sat (⟨u₂, b₂⟩ : Lit (Fin n)) := by
      show (t.set ⟨v, true⟩) u₂ = b₂
      rw [State.set_other _ _ h₂v]; exact h₂
    have hst : step (t.set ⟨v, true⟩) (⟨⟨u₂, b₂⟩, ⟨v, false⟩⟩ : Action (Fin n)) = t := by
      show (t.set ⟨v, true⟩).set ⟨v, false⟩ = t
      rw [set_set]
      exact State.set_eq_self h₃
    have := posn_step_le hb hgeo ha₂ hpre
    rwa [hst] at this
  have hne : posn s hb t ≠ posn s hb (t.set ⟨v, true⟩) := by
    intro heq
    have h1' : s (posn s hb t) = s (posn s hb (t.set ⟨v, true⟩)) := by rw [heq]
    rw [posn_spec s hb t, posn_spec s hb (t.set ⟨v, true⟩)] at h1'
    have h2' : (t.set ⟨v, true⟩) v = t v := by rw [← h1']
    rw [State.set_same, h₃] at h2'
    exact absurd h2' (by simp)
  rcases lt_or_gt_of_ne hne with h | h
  · left; omega
  · right; omega

/-! ### Richness -/

/-- A task is **rich** when, for every variable `v`, both values of `v` can be written by actions
whose precondition literals read variables *other than* `v`, and which are jointly satisfiable
(distinct guard variables, or the same literal).  This is exactly the source's *good* condition
(Definition 1 of arXiv:2602.08708) with the self-guarded case excluded. -/
def Rich (A : Finset (Action (Fin n))) : Prop :=
  ∀ v : Fin n, ∃ (u₁ u₂ : Fin n) (b₁ b₂ : Bool),
    u₁ ≠ v ∧ u₂ ≠ v ∧ (u₁ ≠ u₂ ∨ b₁ = b₂) ∧
      (⟨⟨u₁, b₁⟩, ⟨v, true⟩⟩ : Action (Fin n)) ∈ A ∧
      (⟨⟨u₂, b₂⟩, ⟨v, false⟩⟩ : Action (Fin n)) ∈ A


/-- A state is determined by its position. -/
theorem state_eq_of_posn_eq {s : Fin (2 ^ n) → State (Fin n)}
    (hb : Function.Bijective s) {x y : State (Fin n)}
    (h : (posn s hb x : ℕ) = (posn s hb y : ℕ)) : x = y := by
  rw [← posn_spec s hb x, ← posn_spec s hb y]
  congr 1
  exact Fin.ext h

/-- **Aligned pairs determine their coordinate and base point.** -/
theorem pair_aligned {v v' : Fin n} {t t' : State (Fin n)}
    (ht : t v = false) (ht' : t' v' = false)
    (e1 : t = t') (e2 : t.set ⟨v, true⟩ = t'.set ⟨v', true⟩) : v = v' ∧ t = t' := by
  refine ⟨?_, e1⟩
  by_contra hne
  have h4 : (t.set ⟨v, true⟩) v = (t'.set ⟨v', true⟩) v := by rw [e2]
  rw [State.set_same, State.set_other _ _ hne] at h4
  rw [← e1, ht] at h4
  exact absurd h4 (by simp)

/-- **Crossed pairs are impossible.** -/
theorem pair_crossed_false {v v' : Fin n} {t t' : State (Fin n)}
    (ht : t v = false) (ht' : t' v' = false)
    (e1 : t = t'.set ⟨v', true⟩) (e2 : t.set ⟨v, true⟩ = t') : False := by
  have h5 : t v' = true := by rw [e1]; exact State.set_same _ _
  by_cases hvv : v = v'
  · subst hvv
    rw [ht] at h5
    exact absurd h5 (by simp)
  · have h7 : (t.set ⟨v, true⟩) v' = t' v' := by rw [e2]
    rw [State.set_other _ _ (fun hh => hvv hh.symm), h5, ht'] at h7
    exact absurd h7 (by simp)

/-- **MAIN THEOREM.**  No geodesic Hamiltonian enumeration of the `n`-cube is rich, for `n ≥ 8`.

Proof: pick `8` distinct variables.  For each of them the states satisfying the two guard literals
with the written coordinate false form a subcube of `2^(n-3)` states, each giving one *bidirectional*
pair `{t, t⁺}`.  In an enumeration of all `2^n` states every such pair must be consecutive
(`posn_pair_consec`), so it contributes a step index; the pairs of different `t` are distinct and a
step flips a unique coordinate, so the `8 * 2^(n-3) = 2^n` pairs need `2^n` distinct step indices
while the enumeration has only `2^n - 1`. -/
theorem no_rich_enum {n : ℕ} (hn : 8 ≤ n) (A : Finset (Action (Fin n)))
    (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (hgeo : NoShortcut A s) (hrich : Rich A) : False := by
  classical
  choose u₁ u₂ b₁ b₂ hw using hrich
  -- the eight chosen variables
  set vv : Fin 8 → Fin n := fun i => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n) with hvvdef
  have hvv : Function.Injective vv := by
    intro i j hij
    apply Fin.ext
    have h2 : (vv i : ℕ) = (vv j : ℕ) := by rw [hij]
    simpa [hvvdef] using h2
  -- the pair sets
  set P : Fin 8 → Finset (State (Fin n)) := fun i => Finset.univ.filter (fun t : State (Fin n) =>
    t (u₁ (vv i)) = b₁ (vv i) ∧ t (u₂ (vv i)) = b₂ (vv i) ∧ t (vv i) = false) with hPdef
  have hPcard : ∀ i : Fin 8, 2 ^ (n - 3) ≤ (P i).card := by
    intro i
    by_cases huv : u₁ (vv i) = u₂ (vv i)
    · -- the two guards are the same variable: then they are the same literal, and the subcube is
      -- only two-constraint (hence `2^(n-2) >= 2^(n-3)`)
      have hb : b₁ (vv i) = b₂ (vv i) := by
        rcases (hw (vv i)).2.2.1 with h | h
        · exact absurd huv h
        · exact h
      have hset : (Finset.univ.filter (fun t : State (Fin n) =>
          t (u₁ (vv i)) = b₁ (vv i) ∧ t (u₂ (vv i)) = b₂ (vv i) ∧ t (vv i) = false))
          = (Finset.univ.filter (fun t : State (Fin n) =>
            t (u₁ (vv i)) = b₁ (vv i) ∧ t (vv i) = false)) := by
        refine Finset.filter_congr ?_
        intro t _
        rw [huv, hb]
        constructor
        · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, h1, h3⟩
      have h2 := card_two (n := n) (u₁ (vv i)) (vv i) (hw (vv i)).1 (b₁ (vv i)) false (by omega)
      simp only [hPdef]
      rw [hset, h2]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega, pow_succ]
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      omega
    · have h3 := card_three (n := n) (u₁ (vv i)) (u₂ (vv i)) (vv i) huv
        (hw (vv i)).1 (hw (vv i)).2.1 (b₁ (vv i)) (b₂ (vv i)) false (by omega)
      simp only [hPdef]
      rw [h3]
  -- membership in the pair set
  have hmem : ∀ p ∈ Finset.univ.sigma P,
      p.2 (u₁ (vv p.1)) = b₁ (vv p.1) ∧ p.2 (u₂ (vv p.1)) = b₂ (vv p.1) ∧
        p.2 (vv p.1) = false := by
    intro p hp
    obtain ⟨-, hp'⟩ := Finset.mem_sigma.1 hp
    simpa [hPdef] using hp'
  -- the position of the "false" end of the pair
  set f : (Σ _i : Fin 8, State (Fin n)) → ℕ := fun p =>
    min ((posn s hb p.2 : ℕ)) ((posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ)) with hfdef
  -- consecutiveness of the two positions
  have hconsec : ∀ p ∈ Finset.univ.sigma P,
      (posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ) = (posn s hb p.2 : ℕ) + 1 ∨
        (posn s hb p.2 : ℕ) = (posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ) + 1 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    exact posn_pair_consec hb hgeo (hw (vv p.1)).1 (hw (vv p.1)).2.1
      (hw (vv p.1)).2.2.2.1 (hw (vv p.1)).2.2.2.2 h1 h2 h3
  -- the image lies strictly below `2^n - 1`
  have hlt : ∀ p ∈ Finset.univ.sigma P, f p < 2 ^ n - 1 := by
    intro p hp
    have hc := hconsec p hp
    show min ((posn s hb p.2 : ℕ)) ((posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ)) < 2 ^ n - 1
    have e1 : (posn s hb p.2 : ℕ) < 2 ^ n := (posn s hb p.2).isLt
    have e2 : (posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ) < 2 ^ n :=
      (posn s hb (p.2.set ⟨vv p.1, true⟩)).isLt
    rcases hc with h | h
    · rw [Nat.min_eq_left (by omega)]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  -- injectivity on `Finset.univ.sigma P`
  have hinj : ∀ p ∈ Finset.univ.sigma P, ∀ q ∈ Finset.univ.sigma P, f p = f q → p = q := by
    intro p hp q hq heq
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    obtain ⟨h1', h2', h3'⟩ := hmem q hq
    have hcp := hconsec p hp
    have hcq := hconsec q hq
    have hkp : min ((posn s hb p.2 : ℕ)) ((posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ))
        = min ((posn s hb q.2 : ℕ)) ((posn s hb (q.2.set ⟨vv q.1, true⟩) : ℕ)) := heq
    -- both order facts in each direction
    have hple : (posn s hb p.2 : ℕ) ≤ (posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ) ∨
        (posn s hb (p.2.set ⟨vv p.1, true⟩) : ℕ) ≤ (posn s hb p.2 : ℕ) := by omega
    have hqle : (posn s hb q.2 : ℕ) ≤ (posn s hb (q.2.set ⟨vv q.1, true⟩) : ℕ) ∨
        (posn s hb (q.2.set ⟨vv q.1, true⟩) : ℕ) ≤ (posn s hb q.2 : ℕ) := by omega
    rcases hcp with hcpA | hcpA <;> rcases hcq with hcqA | hcqA
    · -- aligned
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hkp
      have e1 : p.2 = q.2 := state_eq_of_posn_eq hb hkp
      have e2 : p.2.set ⟨vv p.1, true⟩ = q.2.set ⟨vv q.1, true⟩ :=
        state_eq_of_posn_eq hb (by omega)
      obtain ⟨hv', ht⟩ := pair_aligned h3 h3' e1 e2
      have h1q : p.1 = q.1 := hvv hv'
      cases p with
      | mk p1 p2 =>
      cases q with
      | mk q1 q2 =>
      have h1q' : p1 = q1 := h1q
      have ht' : p2 = q2 := ht
      rw [h1q', ht']
    · -- crossed
      rw [Nat.min_eq_left (by omega), Nat.min_eq_right (by omega)] at hkp
      have e1 : p.2 = q.2.set ⟨vv q.1, true⟩ := state_eq_of_posn_eq hb hkp
      have e2 : p.2.set ⟨vv p.1, true⟩ = q.2 := state_eq_of_posn_eq hb (by omega)
      exact absurd (pair_crossed_false h3 h3' e1 e2) (fun h => h)
    · -- crossed
      rw [Nat.min_eq_right (by omega), Nat.min_eq_left (by omega)] at hkp
      have e1 : p.2.set ⟨vv p.1, true⟩ = q.2 := state_eq_of_posn_eq hb hkp
      have e2 : p.2 = q.2.set ⟨vv q.1, true⟩ := state_eq_of_posn_eq hb (by omega)
      exact absurd (pair_crossed_false h3 h3' e2 e1) (fun h => h)
    · -- aligned
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at hkp
      have e2 : p.2.set ⟨vv p.1, true⟩ = q.2.set ⟨vv q.1, true⟩ :=
        state_eq_of_posn_eq hb hkp
      have e1 : p.2 = q.2 := state_eq_of_posn_eq hb (by omega)
      obtain ⟨hv', ht⟩ := pair_aligned h3 h3' e1 e2
      have h1q : p.1 = q.1 := hvv hv'
      cases p with
      | mk p1 p2 =>
      cases q with
      | mk q1 q2 =>
      have h1q' : p1 = q1 := h1q
      have ht' : p2 = q2 := ht
      rw [h1q', ht']
  -- the counting contradiction
  have hle := Finset.card_le_card_of_injOn f
    (fun p hp => by
      show f p ∈ Finset.range (2 ^ n - 1)
      rw [Finset.mem_range]
      exact hlt p hp)
    (fun p hp q hq heq => hinj p hp q hq heq)
  have hS : 8 * 2 ^ (n - 3) ≤ (Finset.univ.sigma P).card := by
    rw [Finset.card_sigma]
    have h1 : (∑ _i : Fin 8, 2 ^ (n - 3)) ≤ ∑ i : Fin 8, (P i).card :=
      Finset.sum_le_sum (fun i _ => hPcard i)
    have h2 : (∑ _i : Fin 8, 2 ^ (n - 3)) = 8 * 2 ^ (n - 3) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    rw [← h2]
    exact h1
  have hle' : 8 * 2 ^ (n - 3) ≤ 2 ^ n - 1 := le_trans hS (by rw [Finset.card_range] at hle; exact hle)
  have hpow : 8 * 2 ^ (n - 3) = 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 3 = m by omega, pow_add]
    ring
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [hpow] at hle'
  omega


/-! ### Corollaries in `minLen` form -/

/-- **No rich task is extremal.**  A task in which both values of every variable are writable with
guards on two distinct other variables never has `minLen = 2^n - 1` for `n ≥ 8`. -/
theorem not_rich_of_minLen_top {n : ℕ} (hn : 8 ≤ n) {T : Task (Fin n)} (hsol : T.Solvable)
    (hmin : minLen T = 2 ^ n - 1) : ¬ Rich T.acts := by
  intro hrich
  obtain ⟨s, hb, -, hgeo, -⟩ := exists_geodesicEnum_of_minLen_top T hsol hmin
  exact no_rich_enum (n := n) hn T.acts s hb hgeo hrich

/-- **THE LENGTH BOUND.**  A rich task on `n ≥ 8` variables has a plan of length at most
`2^n - 2`: it is never Hamiltonian.  (Family statement in `n`; the hypothesis `Rich` is a
condition on the task, not on the plan.) -/
theorem minLen_le_of_rich {n : ℕ} (hn : 8 ≤ n) {T : Task (Fin n)} (hrich : Rich T.acts) :
    minLen T ≤ 2 ^ n - 2 := by
  rcases Classical.em T.Solvable with hsol | hnsol
  · have h1 : minLen T ≤ 2 ^ n - 1 := ClassMax.minLen_le_two_pow_sub_one T hsol
    have h2 : minLen T ≠ 2 ^ n - 1 := fun h => not_rich_of_minLen_top hn hsol h (hrich)
    omega
  · rw [minLen_eq_zero_of_not_solvable hnsol]
    have hpos : 2 ≤ 2 ^ n := by
      have h2 : 2 ^ 1 ≤ 2 ^ n :=
        Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ n)
      simpa using h2
    omega

/-- The `f`-map of the main proof is injective, in exportable form. -/
theorem rich_count_contradiction {n : ℕ} (hn : 8 ≤ n) (A : Finset (Action (Fin n)))
    (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (hgeo : NoShortcut A s) : ¬ Rich A :=
  fun hrich => no_rich_enum hn A s hb hgeo hrich

/-- **The hypothesis is satisfiable, and the threshold is real.**  At `n = 4` the tree's extremal
task `ClassMax.N4.T` is *rich* and has `minLen = 15 = 2^4 - 1`.  So `Rich` is not vacuous, and
`minLen_le_of_rich` genuinely needs `8 ≤ n`: the count gives `n * 2^(n-3) ≤ 2^n - 1` for `n ≤ 7`,
which is exactly why `n = 4` is not excluded.  (Machine-checked `decide`, not by hand.) -/
theorem N4_rich_and_extremal : Rich ClassMax.N4.T.acts ∧ minLen ClassMax.N4.T = 2 ^ 4 - 1 := by
  constructor
  · intro v
    fin_cases v
    · exact ⟨2, 1, true, false, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 0, false, false, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 0, true, true, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 1, true, true, by decide, by decide, by decide, by decide, by decide⟩
  · rw [ClassMax.N4.T_minLen]
    norm_num

end BidirRich
end Strips11

#print axioms Strips11.BidirRich.N4_rich_and_extremal
#print axioms Strips11.BidirRich.card_three
#print axioms Strips11.BidirRich.posn_pair_consec
#print axioms Strips11.BidirRich.no_rich_enum
#print axioms Strips11.BidirRich.not_rich_of_minLen_top
#print axioms Strips11.BidirRich.minLen_le_of_rich
