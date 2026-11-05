/-
The copy-rank class, restated without a rank parameter, and the *correct* necessary
condition for a counterexample to `PolyPlans`.

`FlipRank.lean` states its class as "some rank `rk` decreases along every non-copy action"
(`exists_plan_length_le_of_copyRank`), and paraphrases that hypothesis as

    "the literal digraph has no cycle through a copy action".

That paraphrase is FALSE (the Lean theorem itself is unaffected: it takes the rank as a
hypothesis).  A directed cycle *all* of whose edges are relocations already violates the
hypothesis, and it need not pass through any copy action at all; the two-literal task with
actions `(l, l')`, `(l', l)` on distinct variables is the smallest witness.  The correct
condition is the dual one:

    the relocation digraph is ACYCLIC, i.e. every directed cycle of the literal digraph
    contains a copy (self-flip) action.

This file machine-checks both directions of that equivalence:

* `hasRelCycle_of_rank` — a rank that decreases along every relocation forbids a
  relocation cycle;
* `exists_rank_of_no_relCycle` — conversely, if the relocation digraph has no directed
  cycle, the rank `rk l = #{l' : l ⟶* l'}` (the size of the forward reachability set)
  decreases along every relocation and is bounded by `2n`;
* `exists_rank_iff_no_relCycle` — the two formulations agree;
* `exists_plan_length_le_of_no_relCycle` — hence a class theorem with **no rank
  hypothesis**: a task whose relocation digraph is acyclic has plans of length
  `≤ 4n² + 2n`;
* `relCycle_of_long` — the contrapositive, i.e. the corrected necessary condition: a
  solvable task all of whose plans are longer than `4n² + 2n` must contain a directed
  cycle consisting entirely of relocations.

No `sorry`; standard axioms only.
-/
import Strips11.FlipRank

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace RelocCycle

open Witness

variable {n : ℕ}

/-! ### The relocation digraph -/

/-- The literal digraph edge: some action of the task has precondition `l` and effect `l'`. -/
def LitEdge (T : Task (Fin n)) (l l' : Lit (Fin n)) : Prop :=
  ∃ a ∈ T.acts, a.pre = l ∧ a.eff = l'

/-- The relocation digraph edge: some action with precondition `l`, effect `l'` and
`l.var ≠ l'.var`. -/
def RelEdge (T : Task (Fin n)) (l l' : Lit (Fin n)) : Prop :=
  ∃ a ∈ T.acts, a.pre = l ∧ a.eff = l' ∧ a.pre.var ≠ a.eff.var

theorem relEdge_litEdge {T : Task (Fin n)} {l l' : Lit (Fin n)} (h : RelEdge T l l') :
    LitEdge T l l' := by
  obtain ⟨a, ha, h1, h2, -⟩ := h
  exact ⟨a, ha, h1, h2⟩

theorem relEdge_var_ne {T : Task (Fin n)} {l l' : Lit (Fin n)} (h : RelEdge T l l') :
    l.var ≠ l'.var := by
  obtain ⟨a, ha, h1, h2, h3⟩ := h
  rw [← h1, ← h2]
  exact h3

/-- A directed cycle of the relocation digraph. -/
def HasRelCycle (T : Task (Fin n)) : Prop :=
  ∃ l l' : Lit (Fin n), RelEdge T l l' ∧ Relation.ReflTransGen (RelEdge T) l' l

/-- The forward reachability set of a literal in the relocation digraph. -/
noncomputable def reach (T : Task (Fin n)) (l : Lit (Fin n)) : Finset (Lit (Fin n)) := by
  classical
  exact Finset.univ.filter (fun l' => Relation.ReflTransGen (RelEdge T) l l')

theorem mem_reach {T : Task (Fin n)} {l l' : Lit (Fin n)} :
    l' ∈ reach T l ↔ Relation.ReflTransGen (RelEdge T) l l' := by
  classical
  simp [reach]

theorem reach_self (T : Task (Fin n)) (l : Lit (Fin n)) : l ∈ reach T l :=
  mem_reach.mpr Relation.ReflTransGen.refl

/-! ### A rank forbids a relocation cycle -/

/-- A relocation edge strictly decreases any admissible rank. -/
theorem relEdge_lt {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ}
    (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    {l l' : Lit (Fin n)} (he : RelEdge T l l') : rk l' < rk l := by
  obtain ⟨a, ha, hp, hf, hne⟩ := he
  rw [← hf, ← hp]
  exact h a ha hne

/-- Along a relocation path the rank strictly decreases. -/
theorem rank_anti {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ}
    (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    {l l' : Lit (Fin n)} (hp : Relation.ReflTransGen (RelEdge T) l l') :
    rk l' ≤ rk l := by
  induction hp with
  | refl => exact le_rfl
  | tail _ hbc ih =>
      have hstep : rk _ < rk _ := relEdge_lt h hbc
      omega

/-- **A rank that decreases along every relocation forbids a relocation cycle.** -/
theorem hasRelCycle_of_rank {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ}
    (h : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) :
    ¬ HasRelCycle T := by
  rintro ⟨l, l', he, hpath⟩
  have h1 : rk l ≤ rk l' := rank_anti h hpath
  have h2 : rk l' < rk l := relEdge_lt h he
  omega

/-! ### Acyclic relocation digraph gives a rank -/

/-- The reachability rank `l ↦ #{l' : l ⟶* l'}`. -/
noncomputable def rankOf (T : Task (Fin n)) (l : Lit (Fin n)) : ℕ := (reach T l).card

theorem reach_subset_of_edge {T : Task (Fin n)} {l l' : Lit (Fin n)} (he : RelEdge T l l') :
    reach T l' ⊆ reach T l := by
  intro x hx
  rw [mem_reach] at hx ⊢
  exact Relation.ReflTransGen.head he hx

theorem not_reach_of_no_cycle {T : Task (Fin n)} (h : ¬ HasRelCycle T)
    {l l' : Lit (Fin n)} (he : RelEdge T l l') : l ∉ reach T l' := by
  intro hl
  exact h ⟨l, l', he, mem_reach.mp hl⟩

theorem reach_ssubset {T : Task (Fin n)} (h : ¬ HasRelCycle T) {l l' : Lit (Fin n)}
    (he : RelEdge T l l') : reach T l' ⊂ reach T l := by
  have hsub := reach_subset_of_edge he
  have hlnot := not_reach_of_no_cycle h he
  have hself := reach_self T l
  have hne : reach T l' ≠ reach T l := by
    intro heq
    exact hlnot (heq ▸ hself)
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩

/-- **The reachability rank decreases along every relocation.** -/
theorem rankOf_lt {T : Task (Fin n)} (h : ¬ HasRelCycle T) {l l' : Lit (Fin n)}
    (he : RelEdge T l l') : rankOf T l' < rankOf T l :=
  Finset.card_lt_card (reach_ssubset h he)

/-- The literal type of `n` variables has `2n` elements. -/
theorem card_lit (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n := by
  have e : Lit (Fin n) ≃ Fin n × Bool :=
    { toFun := fun l => (l.var, l.val)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun l => by cases l; rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e]
  simp [Nat.mul_comm]

theorem rankOf_le (T : Task (Fin n)) (l : Lit (Fin n)) : rankOf T l ≤ 2 * n := by
  have h1 : (reach T l).card ≤ (Finset.univ : Finset (Lit (Fin n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ, card_lit] at h1
  exact h1

theorem rankOf_lt_bound (T : Task (Fin n)) (l : Lit (Fin n)) : rankOf T l < 2 * n + 1 := by
  have := rankOf_le T l
  omega

/-- **An acyclic relocation digraph admits a rank below `2n + 1` that decreases along every
relocation.** -/
theorem exists_rank_of_no_relCycle (T : Task (Fin n)) (h : ¬ HasRelCycle T) :
    ∃ rk : Lit (Fin n) → ℕ,
      (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) ∧ ∀ l, rk l < 2 * n + 1 := by
  refine ⟨rankOf T, ?_, rankOf_lt_bound T⟩
  intro a ha hne
  exact rankOf_lt h ⟨a, ha, rfl, rfl, hne⟩

/-- **The corrected characterisation of the copy-rank class.**  A rank decreasing along every
relocation exists (bounded by `2n + 1`) exactly when the relocation digraph has no directed
cycle — equivalently, exactly when every directed cycle of the literal digraph contains a
copy (self-flip) action. -/
theorem exists_rank_iff_no_relCycle (T : Task (Fin n)) :
    (∃ rk : Lit (Fin n) → ℕ,
        (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) ∧ ∀ l, rk l < 2 * n + 1)
      ↔ ¬ HasRelCycle T := by
  constructor
  · rintro ⟨rk, hrk, -⟩
    exact hasRelCycle_of_rank hrk
  · exact exists_rank_of_no_relCycle T

/-! ### The class theorem, with no rank hypothesis -/

/-- **A hypothesis-free class theorem.**  If the relocation digraph of a solvable task has no
directed cycle, its plans are bounded by `4n² + 2n`. -/
theorem exists_plan_length_le_of_no_relCycle (T : Task (Fin n)) (h : ¬ HasRelCycle T)
    (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 4 * n ^ 2 + 2 * n := by
  obtain ⟨rk, hrk, hb⟩ := exists_rank_of_no_relCycle T h
  obtain ⟨π, hπ, hlen⟩ := exists_plan_length_le_of_copyRank T rk (2 * n + 1) hrk hb hT
  refine ⟨π, hπ, ?_⟩
  have hcalc : n * (2 * n + 1) + (2 * n + 1) * n = 4 * n ^ 2 + 2 * n := by ring
  omega

/-- **The corrected necessary condition for a counterexample.**  A solvable task all of whose
plans are longer than `4n² + 2n` must contain a directed cycle consisting entirely of
relocations.  (The cycle condition of `FlipRank.lean`'s header — "a cycle through a copy
action" — is not what this gives, and cannot hold for the extremal families, which have no
self-flip action at all.) -/
theorem relCycle_of_long (T : Task (Fin n)) (hT : T.Solvable)
    (hlong : ∀ π : List (Action (Fin n)), T.Solves π → 4 * n ^ 2 + 2 * n < π.length) :
    HasRelCycle T := by
  by_contra h
  obtain ⟨π, hπ, hlen⟩ := exists_plan_length_le_of_no_relCycle T h hT
  exact absurd hlen (not_le.mpr (hlong π hπ))

/-! ### The class contains the earlier ones -/

/-- The ranked (acyclic literal digraph) class has an acyclic relocation digraph. -/
theorem no_relCycle_of_isRank {T : Task (Fin n)} {rk : Lit (Fin n) → ℕ} (h : IsRank T rk) :
    ¬ HasRelCycle T :=
  hasRelCycle_of_rank (fun a ha _ => h a ha)

/-- A task all of whose actions are self-flips has no relocation edge at all. -/
theorem no_relCycle_of_selfFlip {T : Task (Fin n)} (h : ∀ a ∈ T.acts, a.pre.var = a.eff.var) :
    ¬ HasRelCycle T := by
  rintro ⟨l, l', he, -⟩
  obtain ⟨a, ha, -, -, hne⟩ := he
  exact hne (h a ha)

end RelocCycle

end Strips11
