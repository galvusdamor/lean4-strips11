import StripsOneOne.Basic

/-!
# The token game TG and Theorem A

A configuration is a finite set of literals ("tokens").  A step uses an action `p → e` either as a
*move* (the token on `p` moves to `e`) or as a *split* (a new token appears on `e`, the token on
`p` stays).  In both cases the variable of `e` must be free afterwards except for the new token.

**Theorem A.**  A STRIPS-1-1 task has a plan of length `L` iff the token game has a run of length
`≤ L` from some `P₀ ⊆ lits(init)` to exactly the goal; conversely every TG run gives a plan of the
same length.  (`plan_of_tgSolution`, `tgSolution_of_plan`.)
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- The variable `v` carries no token of `Q`. -/
def Free (Q : Finset (Lit n)) (v : Fin n) : Prop := ∀ l ∈ Q, l.var ≠ v

/-- A token-game step: an action used as a move (`split = false`) or as a split. -/
structure Step (n : ℕ) where
  /-- The action. -/
  act : Act n
  /-- Whether the step is a split. -/
  split : Bool
  deriving DecidableEq

namespace Step

/-- The tokens that remain in place: all of them for a split, all but the moving one otherwise. -/
def base (st : Step n) (P : Finset (Lit n)) : Finset (Lit n) :=
  if st.split then P else P.erase st.act.pre

/-- A step is valid if its precondition carries a token and the effect variable is free in the
remaining tokens. -/
def Valid (st : Step n) (P : Finset (Lit n)) : Prop :=
  st.act.pre ∈ P ∧ Free (st.base P) st.act.eff.var

/-- The configuration after the step. -/
def next (st : Step n) (P : Finset (Lit n)) : Finset (Lit n) :=
  insert st.act.eff (st.base P)

lemma base_subset (st : Step n) (P : Finset (Lit n)) : st.base P ⊆ P := by
  unfold base; split <;> simp [Finset.erase_subset]

end Step

/-- `TGRun T P steps Q`: the steps are valid one after the other and lead from `P` to `Q`. -/
inductive TGRun (T : Task n) : Finset (Lit n) → List (Step n) → Finset (Lit n) → Prop
  | nil (P) : TGRun T P [] P
  | cons {st P rest Q} : st.act ∈ T.acts → st.Valid P → TGRun T (st.next P) rest Q →
      TGRun T P (st :: rest) Q

/-- A TG solution: starts from tokens on initially true literals and ends exactly at the goal. -/
def IsTGSolution (T : Task n) (P₀ : Finset (Lit n)) (steps : List (Step n)) : Prop :=
  (↑P₀ ⊆ lits T.init) ∧ TGRun T P₀ steps T.goal

/-! ### TG run ⇒ plan -/

/-- Forward direction: if all tokens hold in `s`, the actions of a TG run are applicable one after
the other, and all final tokens hold in the final state. -/
theorem exec_of_tgRun {T : Task n} {P : Finset (Lit n)} {steps : List (Step n)}
    {Q : Finset (Lit n)} (h : TGRun T P steps Q) :
    ∀ s : State n, ↑P ⊆ lits s → ∃ s', T.Exec s (steps.map Step.act) s' ∧ ↑Q ⊆ lits s' := by
  induction h with
  | nil P => exact fun s hs => ⟨s, .nil s, hs⟩
  | @cons st P rest Q hact hval _ ih =>
    intro s hs
    have hpre : st.act.pre.Holds s := hs hval.1
    obtain ⟨s', hex, hQ⟩ := ih (st.act.apply s) (by
      intro l hl
      simp only [Step.next, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hl
      rcases hl with rfl | hl
      · exact Act.eff_holds_apply _ _
      · have hne : l.var ≠ st.act.eff.var := hval.2 l hl
        exact (Act.holds_apply_of_var_ne hne).2 (hs (st.base_subset P hl)))
    exact ⟨s', .cons hact hpre hex, hQ⟩

/-- Theorem A, first half: a TG solution yields a plan of the same length. -/
theorem plan_of_tgSolution {T : Task n} {P₀ : Finset (Lit n)} {steps : List (Step n)}
    (h : IsTGSolution T P₀ steps) : T.IsPlan (steps.map Step.act) := by
  obtain ⟨s', hex, hG⟩ := exec_of_tgRun h.2 T.init h.1
  exact ⟨s', hex, fun l hl => hG hl⟩

/-! ### Plan ⇒ TG run (regression) -/

/-- Backward direction: regressing a set of literals that hold at the end of an execution gives a
TG run whose tokens hold at the start; irrelevant actions are dropped. -/
theorem tgRun_of_exec {T : Task n} {s : State n} {π : List (Act n)} {s' : State n}
    (h : T.Exec s π s') :
    ∀ Q : Finset (Lit n), ↑Q ⊆ lits s' →
      ∃ P steps, TGRun T P steps Q ∧ ↑P ⊆ lits s ∧ steps.length ≤ π.length := by
  induction h with
  | nil s => exact fun Q hQ => ⟨Q, [], .nil Q, hQ, le_refl _⟩
  | @cons a s as s' hact hpre _ ih =>
    intro Q hQ
    obtain ⟨P', steps', hrun, hP', hlen⟩ := ih Q hQ
    -- literals of `P'` other than `a.eff` hold in `s` and have another variable than `a.eff`
    have hother : ∀ l ∈ P', l ≠ a.eff → l.var ≠ a.eff.var ∧ l.Holds s := by
      intro l hl hne
      have hl' : l.Holds (a.apply s) := hP' hl
      have hvar : l.var ≠ a.eff.var := by
        intro hv
        rcases Lit.eq_or_eq_neg_of_var_eq hv.symm with h1 | h1
        · exact hne h1
        · subst h1
          exact (Lit.holds_neg_iff.1 hl') (Act.eff_holds_apply a s)
      exact ⟨hvar, (Act.holds_apply_of_var_ne hvar).1 hl'⟩
    by_cases heff : a.eff ∈ P'
    · -- relevant action: regress
      set B := P'.erase a.eff with hB
      have hfree : Free B a.eff.var := by
        intro l hl
        exact (hother l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)).1
      have hBs : ↑B ⊆ lits s := fun l hl =>
        (hother l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)).2
      have hP'eq : P' = insert a.eff B := by
        rw [hB, Finset.insert_erase heff]
      by_cases hpB : a.pre ∈ B
      · -- the precondition token stays: a split
        let st : Step n := ⟨a, true⟩
        refine ⟨B, st :: steps', .cons hact ⟨hpB, ?_⟩ ?_, hBs, by simp [hlen]⟩
        · simpa [st, Step.base] using hfree
        · have hnext : st.next B = P' := by simp [st, Step.next, Step.base, hP'eq]
          rw [hnext]; exact hrun
      · -- the precondition token moves: a move
        let st : Step n := ⟨a, false⟩
        have hbase : st.base (insert a.pre B) = B := by
          simp [st, Step.base, Finset.erase_insert hpB]
        refine ⟨insert a.pre B, st :: steps', .cons hact ⟨by simp [st], ?_⟩ ?_, ?_, by simp [hlen]⟩
        · rw [hbase]; exact hfree
        · have hnext : st.next (insert a.pre B) = P' := by
            rw [Step.next, hbase, hP'eq]
          rw [hnext]; exact hrun
        · intro l hl
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hl
          rcases hl with rfl | hl
          · exact hpre
          · exact hBs hl
    · -- irrelevant action: drop it
      refine ⟨P', steps', hrun, fun l hl => ?_, Nat.le_succ_of_le hlen⟩
      exact (hother l hl (fun h => heff (h ▸ hl))).2

/-- Theorem A, second half: a plan yields a TG solution that is not longer. -/
theorem tgSolution_of_plan {T : Task n} {π : List (Act n)} (h : T.IsPlan π) :
    ∃ P₀ steps, IsTGSolution T P₀ steps ∧ steps.length ≤ π.length := by
  obtain ⟨s', hex, hG⟩ := h
  obtain ⟨P, steps, hrun, hP, hlen⟩ := tgRun_of_exec hex T.goal (fun l hl => hG l hl)
  exact ⟨P, steps, ⟨hP, hrun⟩, hlen⟩

/-- **Theorem A.**  Plans of length `≤ L` exist iff TG solutions of length `≤ L` exist. -/
theorem theoremA (T : Task n) (L : ℕ) :
    (∃ π, T.IsPlan π ∧ π.length ≤ L) ↔ ∃ P₀ steps, IsTGSolution T P₀ steps ∧ steps.length ≤ L := by
  constructor
  · rintro ⟨π, hπ, hL⟩
    obtain ⟨P₀, steps, hsol, hlen⟩ := tgSolution_of_plan hπ
    exact ⟨P₀, steps, hsol, hlen.trans hL⟩
  · rintro ⟨P₀, steps, hsol, hL⟩
    exact ⟨_, plan_of_tgSolution hsol, by simpa using hL⟩

end STRIPS.OneOne
