/-
The bridge that closes the "acyclicity of the causal graph" route to `PolyPlans`, machine-checked.

The planning literature's only structural restriction that is usually hoped to give short plans is
*acyclicity of the causal graph* (Jonsson-Jonsson-Loow 2014 refute the hope at two guards; at one
guard the hope survives but for a reason already in this tree).  Here: if the guard digraph of a
STRIPS-1-1 task is acyclic — i.e. some `rho : V -> Nat` strictly increases from `a.pre.var` to
`a.eff.var` for every action — then the task's literal digraph is *ranked* in the sense of
`Witness.IsRank`, by `rk <v,b> := n - rho v`.  Hence `Acyclic.exists_plan_length_le_two_n_sq`
applies verbatim and every solvable causal-acyclic task has a plan of length at most `2 n^2`.

Corollary: the causal-acyclic class is a *subclass* of the tree's ranked class, so no new plan-length
result can come from that hypothesis.

All declarations are inside `namespace Strips11` (as the audit gate requires).
-/
import Strips11.Acyclic

namespace Strips11
namespace M8Acyc

variable {n : ℕ}

/-- A causal order for the task: every action's guard variable is strictly below its effect variable.
This is acyclicity of the variable-level guard digraph, in the form of a potential `rho`. -/
def IsCausalOrder (T : Task (Fin n)) (rho : Fin n → ℕ) : Prop :=
  ∀ a ∈ T.acts, rho a.pre.var < rho a.eff.var

/-- **An acyclic guard digraph ranks the literal digraph.** -/
theorem exists_rank_of_causalOrder (T : Task (Fin n)) (rho : Fin n → ℕ)
    (hrho : ∀ v : Fin n, rho v ≤ n) (h : IsCausalOrder T rho) :
    ∃ rk : Lit (Fin n) → ℕ, Witness.IsRank T rk ∧ ∀ l : Lit (Fin n), rk l < 2 * n := by
  refine ⟨fun l => n - rho l.var, ?_, ?_⟩
  · intro a ha
    have hp : rho a.pre.var < rho a.eff.var := h a ha
    have h1 : rho a.eff.var ≤ n := hrho a.eff.var
    show n - rho a.eff.var < n - rho a.pre.var
    omega
  · intro l
    have h1 : rho l.var ≤ n := hrho l.var
    have hn : 0 < n := by have := (l.var).isLt; omega
    show n - rho l.var < 2 * n
    omega

/-- **Every solvable task with an acyclic guard digraph has a plan of length at most `2 n^2`.** -/
theorem exists_plan_length_le_two_n_sq_of_causalOrder (T : Task (Fin n)) (rho : Fin n → ℕ)
    (hrho : ∀ v : Fin n, rho v ≤ n) (h : IsCausalOrder T rho) :
    T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 2 * n ^ 2 := by
  obtain ⟨rk, hrank, hB⟩ := exists_rank_of_causalOrder T rho hrho h
  exact Witness.exists_plan_length_le_two_n_sq T rk hrank hB

/-- The same with an explicit order given as a bijection (the form in which the causal-graph
hypothesis is usually stated). -/
theorem exists_plan_length_le_two_n_sq_of_injective_order (T : Task (Fin n)) (sigma : Fin n → Fin n)
    (h : ∀ a ∈ T.acts, sigma a.pre.var < sigma a.eff.var) :
    T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 2 * n ^ 2 := by
  refine exists_plan_length_le_two_n_sq_of_causalOrder T (fun v => (sigma v : ℕ)) ?_ h
  intro v
  have := (sigma v).isLt
  omega

#print axioms M8Acyc.exists_rank_of_causalOrder
#print axioms M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder
#print axioms M8Acyc.exists_plan_length_le_two_n_sq_of_injective_order

end M8Acyc
end Strips11
