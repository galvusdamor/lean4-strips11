import StripsOneOne.Delay

/-!
# Re-interleaving token-game runs (HANDOFF.md §28a)

Steps on disjoint variables commute (`swap_steps`).  Hence a run can be re-interleaved: if every
step of a block that is not tagged is independent of every later tagged step, the tagged steps can
be moved to the front of the block (`run_partition`).

With the tag "lies in the causal past of `k`" the hypothesis holds automatically, because a step
that shares a variable with a later step of the causal past is itself in the causal past
(`run_partition_past`).  This is the re-interleaving that turns the causal hypotheses of
HANDOFF §28a/§28b into the positional hypotheses of `delay_arrival`, `delay_split` and `bypass`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- Two steps on disjoint variables. -/
def Step.Indep (a b : Step n) : Prop :=
  a.act.pre.var ≠ b.act.pre.var ∧ a.act.pre.var ≠ b.act.eff.var ∧
    a.act.eff.var ≠ b.act.pre.var ∧ a.act.eff.var ≠ b.act.eff.var

lemma Step.base_comm (a b : Step n) (P : Finset (Lit n)) : a.base (b.base P) = b.base (a.base P) := by
  unfold Step.base
  split <;> split <;> first | rfl | exact Finset.erase_right_comm

/-- **Steps on disjoint variables commute.** -/
theorem Step.swap {a b : Step n} {P : Finset (Lit n)} (hi : a.Indep b) (ha : a.Valid P)
    (hb : b.Valid (a.next P)) :
    b.Valid P ∧ a.Valid (b.next P) ∧ a.next (b.next P) = b.next (a.next P) := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hbpre_ne : b.act.pre ≠ a.act.eff := fun h => h3 (h ▸ rfl)
  have hapre_ne : a.act.pre ≠ b.act.pre := fun h => h1 (h ▸ rfl)
  have hbeff_ne : b.act.eff ≠ a.act.pre := fun h => h2 (h ▸ rfl)
  have haeff_ne : a.act.eff ≠ b.act.pre := fun h => h3 (h ▸ rfl)
  -- b's precondition is already in P
  have hbP : b.act.pre ∈ P := by
    have := hb.1
    simp only [Step.next, Finset.mem_insert] at this
    rcases this with h | h
    · exact absurd h hbpre_ne
    · exact a.base_subset P h
  refine ⟨⟨hbP, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- b's effect variable is free in its base of P
    intro l hl hlv
    by_cases hla : l = a.act.pre
    · exact h2 (hla ▸ hlv)
    · have hl' : l ∈ b.base (a.next P) := by
        rw [Step.next, Step.base_insert b _ (fun h => haeff_ne h)]
        refine Finset.mem_insert_of_mem ?_
        rw [Step.base_comm]
        exact a.mem_base_of_ne hla hl
      exact hb.2 l hl' hlv
  · -- a's precondition survives b
    exact Finset.mem_insert_of_mem (b.mem_base_of_ne hapre_ne ha.1)
  · -- a's effect variable is free after b
    rw [Step.next, Step.base_insert a _ (fun h => hbeff_ne h)]
    intro l hl hlv
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact h4 hlv.symm
    · rw [Step.base_comm] at hl
      exact ha.2 l (b.base_subset _ hl) hlv
  · rw [Step.next, Step.next, Step.next, Step.next,
      Step.base_insert a _ (fun h => hbeff_ne h), Step.base_insert b _ (fun h => haeff_ne h),
      Step.base_comm, Finset.insert_comm]

lemma tgRun_append {T : Task n} {P Q : Finset (Lit n)} :
    ∀ {l₁ l₂ : List (Step n)}, TGRun T P (l₁ ++ l₂) Q ↔ ∃ R, TGRun T P l₁ R ∧ TGRun T R l₂ Q
  | [], l₂ => ⟨fun h => ⟨P, .nil P, h⟩, fun ⟨R, h1, h2⟩ => by cases h1; exact h2⟩
  | st :: l₁, l₂ => by
    constructor
    · intro h
      cases h with
      | cons hact hval hrest =>
        obtain ⟨R, h1, h2⟩ := (tgRun_append (P := st.next P)).1 hrest
        exact ⟨R, .cons hact hval h1, h2⟩
    · rintro ⟨R, h1, h2⟩
      cases h1 with
      | cons hact hval hrest => exact .cons hact hval ((tgRun_append (P := st.next P)).2 ⟨R, hrest, h2⟩)

/-- Swapping two adjacent independent steps keeps a run valid with the same endpoints. -/
theorem swap_steps {T : Task n} {P Q : Finset (Lit n)} {a b : Step n} {l : List (Step n)}
    (hi : a.Indep b) (h : TGRun T P (a :: b :: l) Q) : TGRun T P (b :: a :: l) Q := by
  cases h with
  | cons hacta hvala hrest =>
    cases hrest with
    | cons hactb hvalb hrest =>
      obtain ⟨hb, ha, heq⟩ := Step.swap hi hvala hvalb
      exact .cons hactb hb (.cons hacta ha (by rw [heq]; exact hrest))

/-- A step independent of all steps of `l₁` can be moved behind them. -/
theorem move_behind {T : Task n} {a : Step n} :
    ∀ {l₁ l₂ : List (Step n)} {P Q : Finset (Lit n)}, (∀ b ∈ l₁, a.Indep b) →
      TGRun T P (a :: (l₁ ++ l₂)) Q → TGRun T P (l₁ ++ a :: l₂) Q
  | [], _, _, _, _, h => by simpa using h
  | b :: l₁, l₂, P, Q, hi, h => by
    have h' := swap_steps (hi b (by simp)) (by simpa using h)
    cases h' with
    | cons hact hval hrest =>
      exact .cons hact hval (move_behind (fun c hc => hi c (by simp [hc])) hrest)

/-- **Stable partition.**  In a block of tagged steps, if every untagged step is independent of
every later tagged step, the tagged steps can be moved to the front (keeping their order). -/
theorem run_partition {T : Task n} :
    ∀ {M : List (Step n × Bool)} {P Q : Finset (Lit n)},
      M.Pairwise (fun x y => x.2 = false → y.2 = true → x.1.Indep y.1) →
      TGRun T P (M.map Prod.fst) Q →
      TGRun T P ((M.filter (·.2)).map Prod.fst ++ (M.filter (fun x => !x.2)).map Prod.fst) Q
  | [], _, _, _, h => by simpa using h
  | x :: M, P, Q, hp, h => by
    obtain ⟨hx, hM⟩ := List.pairwise_cons.1 hp
    cases h with
    | cons hact hval hrest =>
      have ih := run_partition hM hrest
      cases hxt : x.2 with
      | true =>
        simp only [List.filter_cons, hxt, ite_true, List.map_cons, Bool.not_true, Bool.false_eq_true,
          ite_false, List.cons_append]
        exact .cons hact hval ih
      | false =>
        simp only [List.filter_cons, hxt, Bool.false_eq_true, ite_false, List.map_cons, Bool.not_false,
          ite_true]
        apply move_behind
        · intro b hb
          simp only [List.mem_map, List.mem_filter] at hb
          obtain ⟨y, ⟨hyM, hyt⟩, rfl⟩ := hb
          exact hx y hyM hxt hyt
        · exact .cons hact hval ih

/-- The block of steps `k₁ + 1, …, k₂`, each tagged by whether it lies in the causal past of `k₂`. -/
noncomputable def pastBlock (ss : List (Step n)) (k₁ k₂ : ℕ) (hk : k₂ < ss.length) :
    List (Step n × Bool) := by
  classical
  exact List.ofFn (fun i : Fin (k₂ - k₁) =>
    (ss[k₁ + 1 + i]'(by omega), decide (CLe ss (k₁ + 1 + i) k₂)))

lemma pastBlock_map_fst (ss : List (Step n)) {k₁ k₂ : ℕ} (_hk : k₁ < k₂) (hk₂ : k₂ < ss.length) :
    (pastBlock ss k₁ k₂ hk₂).map Prod.fst = (ss.drop (k₁ + 1)).take (k₂ - k₁) := by
  apply List.ext_getElem
  · simp [pastBlock]; omega
  · intro i h1 h2
    simp [pastBlock]

/-- **Re-interleaving by the causal past.**  The steps `k₁ + 1, …, k₂` of a run can be reordered so
that those in the causal past of `k₂` come first (in their order, ending with `k₂`), followed by
the others. -/
theorem run_partition_past {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)}
    (h : TGRun T P ss Q) {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ < ss.length) :
    TGRun T P (ss.take (k₁ + 1) ++
      (((pastBlock ss k₁ k₂ hk₂).filter (·.2)).map Prod.fst ++
        ((pastBlock ss k₁ k₂ hk₂).filter (fun x => !x.2)).map Prod.fst) ++
      ss.drop (k₂ + 1)) Q := by
  classical
  have hsplit : ss = ss.take (k₁ + 1) ++ ((ss.drop (k₁ + 1)).take (k₂ - k₁) ++ ss.drop (k₂ + 1)) := by
    have e1 : (ss.drop (k₁ + 1)).drop (k₂ - k₁) = ss.drop (k₂ + 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [← e1, List.take_append_drop, List.take_append_drop]
  rw [hsplit] at h
  obtain ⟨R₁, h1, h2⟩ := tgRun_append.1 h
  obtain ⟨R₂, h3, h4⟩ := tgRun_append.1 h2
  rw [← pastBlock_map_fst ss hk hk₂] at h3
  have hp : (pastBlock ss k₁ k₂ hk₂).Pairwise
      (fun x y => x.2 = false → y.2 = true → x.1.Indep y.1) := by
    unfold pastBlock
    rw [List.pairwise_ofFn]
    intro i j hij hx hy
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hx hy
    by_contra hdep
    apply hx
    refine Relation.ReflTransGen.head ?_ hy
    refine ⟨by simp only [Fin.lt_def] at hij; omega, by omega, by omega, ?_⟩
    simp only [Step.Indep, not_and_or, not_not] at hdep
    rcases hdep with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))
  rw [List.append_assoc]
  exact tgRun_append.2 ⟨R₁, h1, tgRun_append.2 ⟨R₂, run_partition hp h3, h4⟩⟩

end STRIPS.OneOne
