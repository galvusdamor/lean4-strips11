/-
  **THE WINDOW (FREEZE) BOUND: `PrefInj` plus a support restriction.**

  (swarm `smwdk3nah`, member m4, direction d4: lifetime/support accounting.)

  THE OBJECT.  A shortest plan is a *geodesic*: its prefix states are pairwise distinct
  (`FlipProfile.prefInj_of_shortest`).  Suppose a segment of the plan writes only variables from a
  finite set `S`.  Then the states of that segment all agree OUTSIDE `S` (the steps cannot touch
  them), and inside `S` there are only `2 ^ |S|` possibilities.  Distinctness therefore bounds the
  segment by the size of the subcube:

      window_length_le :  PrefInj s π → (∀ a ∈ π, a.eff.var ∈ S) →  |π| + 1 ≤ 2 ^ S.card

  This is the WINDOWED form of `Bounds`' `minLen ≤ 2 ^ card`, and it needs strictly less: only the
  EFFECT variables of the segment are restricted (`WindowBound.exists_short_block` needs both
  literals of every action inside `C` AND uses commutation, not geodesy).  For a geodesic the whole
  state space is visited injectively, so the subcube bound is available at every scale.

  WHAT IT GIVES.

  * `length_le_two_pow_support`  : `|π| + 1 ≤ 2 ^ s`, `s` = number of variables the plan WRITES.
    So a shortest plan of length `L` writes at least `log2 (L+1)` distinct variables.
  * `wcnt_le_two_pow_support`    : `2 * wcnt π v ≤ 2 ^ s` (with the pair bound
    `FlipProfile.two_mul_wcnt_le`).  The flip count of a variable is bounded by the SUBCUBE of the
    plan's own support.
  * `four_step_three`           : any four consecutive steps of a geodesic write at least three
    distinct variables (`5 ≤ 2 ^ s` forces `s ≥ 3`); the two-variable "alternation" that would carry
    a large flip count can therefore never persist longer than three steps.
  * `cex_needs_support`         : a P4n counterexample (`4n < wcnt π v`, `n ≥ 2`) forces
    `8n < 2 ^ s`: the offending plan must write more than `log2 (8n)` distinct variables.

  WHAT IT DOES NOT DO, stated so it is not overread.  It does NOT prove a `c·n` profile bound.  The
  `2 ^ s` scale is not linear in `n`, and the bound is compatible with the record's extremal engine,
  where a shortest plan writes all `n` variables and `wcnt = 4n - 13` (`2 ^ (n-1)` is astronomically
  larger).  So `wcnt ≤ 2 ^ (n-1)` (`FlipProfile.wcnt_le_two_pow_sub_one`) is not improved by this
  file; what is new is that the same geodesy argument is available for an ARBITRARY support `S`,
  i.e. it can be applied to windows of the plan and to plans whose support is restricted, without
  any task-level hypothesis.  In the record's language this is a GEODESY lemma, not a class bound.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`; the only `decide`s
  discharge `1 ≤ 2` inside `Nat.pow_le_pow_right`.
-/
import Strips11.FlipProfile
import Strips11.WindowBound

set_option maxHeartbeats 800000

namespace Strips11
namespace M4Freeze

open Strips11.FlipProfile

variable {n : ℕ}

/-! ### §1  The support of a plan -/

/-- The set of variables written by a plan. -/
def support (π : List (Action (Fin n))) : Finset (Fin n) :=
  (π.map (fun a => a.eff.var)).toFinset

@[simp] theorem mem_support {π : List (Action (Fin n))} {v : Fin n} :
    v ∈ support π ↔ ∃ a ∈ π, a.eff.var = v := by
  simp [support]

theorem support_le {π : List (Action (Fin n))} {S : Finset (Fin n)}
    (h : ∀ a ∈ π, a.eff.var ∈ S) : support π ⊆ S := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_support.1 hv
  exact h a ha

/-! ### §2  The window bound -/

/-- **THE WINDOW BOUND.**  A plan whose prefix states are pairwise distinct, all of whose steps write
inside `S`, visits at most `2 ^ |S|` states — so it has at most `2 ^ |S| - 1` steps.  The hypothesis
restricts only the EFFECT variables; the precondition variables are free. -/
theorem window_length_le (S : Finset (Fin n)) {s : State (Fin n)} {π : List (Action (Fin n))}
    (hinj : PrefInj s π) (hw : ∀ a ∈ π, a.eff.var ∈ S) : π.length + 1 ≤ 2 ^ S.card := by
  classical
  by_contra hcon
  push_neg at hcon
  let g : Fin (π.length + 1) → (↥S → Bool) := fun k v => run s (π.take (k : ℕ)) v.1
  have hcard : Fintype.card (↥S → Bool) < Fintype.card (Fin (π.length + 1)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨p, q, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hC : ∀ a ∈ π, a.eff.var ∉ (Finset.univ \ S : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact hw a ha
  have hstate : run s (π.take (p : ℕ)) = run s (π.take (q : ℕ)) := by
    funext v
    by_cases hv : v ∈ S
    · exact congrFun heq ⟨v, hv⟩
    · have hvC : v ∈ (Finset.univ \ S : Finset (Fin n)) := by simp [hv]
      rw [Window.run_outside (C := (Finset.univ \ S : Finset (Fin n)))
            (fun a ha => hC a (List.mem_of_mem_take ha)) s hvC,
          Window.run_outside (C := (Finset.univ \ S : Finset (Fin n)))
            (fun a ha => hC a (List.mem_of_mem_take ha)) s hvC]
  have hp : (p : ℕ) ≤ π.length := by have := p.2; omega
  have hq : (q : ℕ) ≤ π.length := by have := q.2; omega
  exact hne (Fin.ext (hinj (p : ℕ) (q : ℕ) hp hq hstate))

/-- **The support form.**  A geodesic writes at most `2 ^ s - 1` steps' worth of states, where `s`
is the number of variables it writes. -/
theorem length_le_two_pow_support {s : State (Fin n)} {π : List (Action (Fin n))}
    (hinj : PrefInj s π) : π.length + 1 ≤ 2 ^ (support π).card :=
  window_length_le (support π) hinj (fun _ ha => mem_support.2 ⟨_, ha, rfl⟩)

/-- **A plan of length `L` writes at least `log2 (L+1)` distinct variables.**  (Contrapositive of
`length_le_two_pow_support`, in the usable form.) -/
theorem support_ge_of_length {s : State (Fin n)} {π : List (Action (Fin n))}
    (hinj : PrefInj s π) {c : ℕ} (hc : 2 ^ c < π.length + 1) : c < (support π).card := by
  by_contra hle
  push_neg at hle
  have h1 := length_le_two_pow_support hinj
  have h2 : 2 ^ (support π).card ≤ 2 ^ c :=
    Nat.pow_le_pow_right (by decide) hle
  omega

/-! ### §3  Consequences for shortest plans -/

/-- **Shortest plans.**  The support bound with geodesy (`prefInj_of_shortest`). -/
theorem minLen_le_two_pow_support {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    Witness.minLen T + 1 ≤ 2 ^ (support π).card := by
  rw [← hlen]
  exact length_le_two_pow_support (prefInj_of_shortest hsol hlen)

/-- **The flip count against the support.**  In a shortest plan no variable is written more than
`2 ^ (s-1)` times, `s` being the number of distinct variables the plan writes. -/
theorem wcnt_le_two_pow_support {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (v : Fin n) :
    2 * M2Delta.wcnt π v ≤ 2 ^ (support π).card := by
  have h1 : 2 * M2Delta.wcnt π v ≤ π.length + 1 :=
    two_mul_wcnt_le (s := T.init) v (prefInj_of_shortest hsol hlen)
  have h2 := minLen_le_two_pow_support hsol hlen
  omega

/-- **Four steps need three variables.**  A geodesic segment of four steps writes at least three
distinct variables: with only two, the five states would live in a `2 × 2` subcube.  So the
two-variable alternation that a large flip count would need cannot run for four steps. -/
theorem four_step_three {s : State (Fin n)} {σ : List (Action (Fin n))} (hlen : σ.length = 4)
    (hinj : PrefInj s σ) : 3 ≤ (support σ).card := by
  have h1 := length_le_two_pow_support (s := s) hinj
  rw [hlen] at h1
  by_contra hcon
  push_neg at hcon
  have h2 : 2 ^ (support σ).card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **The support cost of a P4n counterexample.**  A shortest plan writing some variable more than
`4n` times has length more than `8n` (`two_mul_wcnt_le`), hence writes more than `log2 (8n)`
distinct variables.  Stated without logarithms: `2 ^ s > 8n`. -/
theorem cex_needs_support {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (hn : 2 ≤ n)
    (hw : 4 * n < M2Delta.wcnt π v) : 8 * n < 2 ^ (support π).card := by
  have h1 : 2 * M2Delta.wcnt π v ≤ π.length + 1 :=
    two_mul_wcnt_le (s := T.init) v (prefInj_of_shortest hsol hlen)
  have h2 := minLen_le_two_pow_support hsol hlen
  omega

/-- **Halving the subcube bound.**  If a shortest plan writes at most `s ≥ 1` distinct variables then
no variable is written more than `2 ^ (s - 1)` times. -/
theorem wcnt_le_two_pow_pred {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (v : Fin n) {s : ℕ}
    (hs : (support π).card ≤ s) (hs1 : 1 ≤ s) : M2Delta.wcnt π v ≤ 2 ^ (s - 1) := by
  have h1 := wcnt_le_two_pow_support hsol hlen v
  have h2 : 2 ^ (support π).card ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have h3 : 2 ^ (s - 1) * 2 = 2 ^ s := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  omega

/-- **The class form, ready for `P4nRoute`.**  If every shortest plan writes at most `s ≥ 1` distinct
variables and `2 ^ (s-1) ≤ c * n`, then every variable is written at most `c * n` times.  This is the
exact shape the route `P4nRoute.polyPlans_of_noSelf_forall_const` consumes; the hypothesis is a
SUPPORT restriction on the plan, not a dependency-structure restriction on the task, so it is not a
class bound in the record's sense — but it is the sharpest `c·n` statement the window bound yields.
(With `s ≤ 3 + log2 n` it gives `c = 4`; note that the trivial route
`wcnt ≤ |π| / 2 ≤ (2 ^ s - 1)/2` gives the same order, so the interest is the interface, not the
constant.) -/
theorem profile_of_small_support {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) {s c : ℕ}
    (hs : (support π).card ≤ s) (hs1 : 1 ≤ s) (hc : 2 ^ (s - 1) ≤ c * n) (v : Fin n) :
    M2Delta.wcnt π v ≤ c * n :=
  le_trans (wcnt_le_two_pow_pred hsol hlen v hs hs1) hc

#print axioms Strips11.M4Freeze.wcnt_le_two_pow_pred
#print axioms Strips11.M4Freeze.profile_of_small_support

/-! ### §2b  The WINDOW form: the argument is available at every scale of the plan

`window_length_le` is stated for an arbitrary `S`, so it applies to any SEGMENT of a geodesic, not
just to the whole plan.  The two list facts needed are that a geodesic's restriction to a prefix
concatenation is still injective, and that a segment of it is. -/

/-- A `PrefInj` plan's later part is `PrefInj` from the state reached by the earlier part. -/
theorem prefInj_append_left {s : State (Fin n)} :
    ∀ (p : List (Action (Fin n))) {ρ : List (Action (Fin n))},
      PrefInj s (p ++ ρ) → PrefInj (run s p) ρ
  | [], _, h => h
  | a :: t, ρ, h => by
      have h1 : PrefInj (step s a) (t ++ ρ) := FlipProfile.prefInj_tail (by simpa using h)
      exact prefInj_append_left t h1

/-- A `PrefInj` plan's EARLIER part is `PrefInj`. -/
theorem prefInj_append_right {s : State (Fin n)} {σ q : List (Action (Fin n))}
    (h : PrefInj s (σ ++ q)) : PrefInj s σ := by
  intro i j hi hj heq
  have hi' : i ≤ (σ ++ q).length := by simp; omega
  have hj' : j ≤ (σ ++ q).length := by simp; omega
  have hσi : (σ ++ q).take i = σ.take i := by
    rw [List.take_append_of_le_length (by omega : i ≤ σ.length)]
  have hσj : (σ ++ q).take j = σ.take j := by
    rw [List.take_append_of_le_length (by omega : j ≤ σ.length)]
  exact h i j hi' hj' (by rw [hσi, hσj]; exact heq)

/-- **THE WINDOW FORM.**  A contiguous segment `σ` of a geodesic, all of whose steps write inside
`S`, has at most `2 ^ |S| - 1` steps — irrespective of what the rest of the plan does. -/
theorem window_segment {s : State (Fin n)} (p σ q : List (Action (Fin n))) (S : Finset (Fin n))
    (hinj : PrefInj s (p ++ (σ ++ q))) (hw : ∀ a ∈ σ, a.eff.var ∈ S) :
    σ.length + 1 ≤ 2 ^ S.card := by
  have h1 : PrefInj (run s p) (σ ++ q) := prefInj_append_left p hinj
  have h2 : PrefInj (run s p) σ := prefInj_append_right h1
  exact window_length_le S h2 hw

/-- **Every window of a geodesic of length `ℓ` writes at least `log2 (ℓ+1)` distinct variables**,
in the usable contrapositive form. -/
theorem window_support_ge {s : State (Fin n)} (p σ q : List (Action (Fin n)))
    (hinj : PrefInj s (p ++ (σ ++ q))) {c : ℕ} (hc : 2 ^ c < σ.length + 1) :
    c < (support σ).card := by
  by_contra hle
  push_neg at hle
  have h1 := window_segment p σ q (support σ) hinj (fun _ ha => mem_support.2 ⟨_, ha, rfl⟩)
  have h2 : 2 ^ (support σ).card ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hle
  omega

#print axioms Strips11.M4Freeze.prefInj_append_left
#print axioms Strips11.M4Freeze.prefInj_append_right
#print axioms Strips11.M4Freeze.window_segment
#print axioms Strips11.M4Freeze.window_support_ge

#print axioms Strips11.M4Freeze.window_length_le
#print axioms Strips11.M4Freeze.length_le_two_pow_support
#print axioms Strips11.M4Freeze.support_ge_of_length
#print axioms Strips11.M4Freeze.minLen_le_two_pow_support
#print axioms Strips11.M4Freeze.wcnt_le_two_pow_support
#print axioms Strips11.M4Freeze.four_step_three
#print axioms Strips11.M4Freeze.cex_needs_support

end M4Freeze
end Strips11
