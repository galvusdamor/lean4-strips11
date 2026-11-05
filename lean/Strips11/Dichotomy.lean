/-
The trap dichotomy: statement and its arithmetic consequence.

Four swarm sessions reduced "STRIPS-1-1 has polynomial plan length" to the deletion increment
`GR C` (see `Strips11/Residual.lean`), and then to the cost of the *trap* configuration: after
m9's localisation the increment is `≤ 1` for every goal literal with a usable producer, and the
only expensive case is a closed trap strongly connected component, where the cost factors as

    increment  ~  (circulation length κ)  ×  (number of source-consuming goal variables σ).

The two extremal families saturate the two factors and nothing else:

* twisted cycle `P_n`:  κ = Θ(n) (the whole cycle) and σ = O(1);   increment `4n−3`;
* engine:              κ = O(1) (a fixed hub cycle) and σ = Θ(n) (one emission per split);
                       increment `10n−37`.

So the statement to prove — the **dichotomy** — is: in a closed trap SCC one always has either a
short circulation and many sources, or a long circulation and few sources.  Both cases give a
linear product, hence `GR C` for `C = max(c₁, c₂)`.

This file states the dichotomy and proves its arithmetic consequence.  The dichotomy itself is the
open combinatorial statement; nothing here assumes it.
-/
import Strips11.Residual

namespace Strips11

namespace Witness

/-- The two numbers attached to a closed trap SCC: `kappa` = the length of one circulation of the
trap, `sigma` = the number of source-consuming goal variables inside it. -/
structure TrapData where
  /-- Circulation length of the closed trap SCC. -/
  kappa : ℕ
  /-- Number of source-consuming goal variables in it. -/
  sigma : ℕ

/-- **The trap dichotomy** (the open statement, with explicit constants).  For every task on `n`
variables whose trap data is `d`, either the circulation is at most `n` long and the number of
source-consuming goal variables is absolutely bounded, or the circulation is absolutely bounded and
that number is at most `n`.

**Audit (A3): this statement is unsatisfiable.**  It quantifies over *arbitrary* `TrapData`, not over
the data a task realises, and `⟨n+1, n+1⟩` satisfies neither disjunct, so `Dichotomy c₁ c₂` is false
for every `c₁, c₂` (`Increment.not_Dichotomy`, `Strips11/Hamming.lean`).  The repaired statement is
`Increment.DichotomyOn Realises c₁ c₂`, restricted to the trap data a task realises, with the same
arithmetic consequence `Increment.dichotomy_product_bound_on`; the repaired form is satisfiable
(`Increment.dichotomyOn_nonvacuous`).  Cite those, never `Dichotomy`. -/
def Dichotomy (c₁ c₂ : ℕ) : Prop :=
  ∀ (n : ℕ) (d : TrapData), (d.kappa ≤ n ∧ d.sigma ≤ c₁) ∨ (d.kappa ≤ c₂ ∧ d.sigma ≤ n)

/-- **The arithmetic consequence**: the dichotomy makes the product linear.  (Hypothesis `Dichotomy`
is unsatisfiable -- see `Dichotomy`; the live form is `Increment.dichotomy_product_bound_on`.) -/
theorem dichotomy_product_bound {c₁ c₂ : ℕ} (h : Dichotomy c₁ c₂) (n : ℕ) (d : TrapData) :
    d.kappa * d.sigma ≤ max c₁ c₂ * n := by
  rcases h n d with ⟨hk, hs⟩ | ⟨hk, hs⟩
  · calc d.kappa * d.sigma ≤ n * c₁ := Nat.mul_le_mul hk hs
      _ = c₁ * n := by rw [mul_comm]
      _ ≤ max c₁ c₂ * n := Nat.mul_le_mul_right n (le_max_left c₁ c₂)
  · calc d.kappa * d.sigma ≤ c₂ * n := Nat.mul_le_mul hk hs
      _ ≤ max c₁ c₂ * n := Nat.mul_le_mul_right n (le_max_right c₁ c₂)

end Witness

end Strips11
