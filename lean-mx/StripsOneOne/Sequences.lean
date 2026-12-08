import StripsOneOne.TokenGame
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Configuration sequences with stutter steps

For run surgery it is convenient to keep the time axis fixed: a modified run is a sequence of
configurations `C 0, …, C L` in which every transition is either a valid TG step or a *stutter*
(`C (k+1) = C k`).  Its cost is the number of transitions that change the configuration.
Every such sequence yields a TG run whose length is the cost (`tgRun_of_seq`), and every TG run
is such a sequence (`conf`).  Hence a shortest TG solution has length at most the cost of every
sequence from tokens on the initial state to the goal (`IsShortest.le_cost`).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- One transition of a configuration sequence: a stutter or a valid TG step. -/
def SeqStep (T : Task n) (C C' : Finset (Lit n)) : Prop :=
  C' = C ∨ ∃ st : Step n, st.act ∈ T.acts ∧ st.Valid C ∧ C' = st.next C

/-- All transitions `k → k+1` with `k < L` are `SeqStep`s. -/
def IsSeq (T : Task n) (C : ℕ → Finset (Lit n)) (L : ℕ) : Prop :=
  ∀ k < L, SeqStep T (C k) (C (k + 1))

open Classical in
/-- The cost of a sequence: the number of transitions that change the configuration. -/
noncomputable def cost (C : ℕ → Finset (Lit n)) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun k => C (k + 1) ≠ C k)).card

lemma cost_zero (C : ℕ → Finset (Lit n)) : cost C 0 = 0 := by
  simp [cost]

open Classical in
lemma cost_succ (C : ℕ → Finset (Lit n)) (L : ℕ) :
    cost C (L + 1) = cost C L + (if C (L + 1) ≠ C L then 1 else 0) := by
  unfold cost
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- A configuration sequence yields a TG run whose length is its cost. -/
theorem tgRun_of_seq {T : Task n} {C : ℕ → Finset (Lit n)} :
    ∀ {L : ℕ}, IsSeq T C L → ∃ steps, TGRun T (C 0) steps (C L) ∧ steps.length = cost C L := by
  intro L
  induction L with
  | zero => intro _; exact ⟨[], .nil _, by simp [cost_zero]⟩
  | succ L ih =>
    intro h
    obtain ⟨steps, hrun, hlen⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rcases h L (Nat.lt_succ_self L) with heq | ⟨st, hact, hval, hnext⟩
    · refine ⟨steps, heq ▸ hrun, ?_⟩
      rw [cost_succ, if_neg (by simp [heq]), hlen]; rfl
    · -- append the step at the end
      have happ : ∀ {P Q R : Finset (Lit n)} {ss : List (Step n)}, TGRun T P ss Q →
          TGRun T Q [st] R → TGRun T P (ss ++ [st]) R := by
        intro P Q R ss h1 h2
        induction h1 with
        | nil P => simpa using h2
        | cons ha hv _ ih' => exact .cons ha hv (ih' h2)
      by_cases hc : C (L + 1) = C L
      · refine ⟨steps, hc ▸ hrun, ?_⟩
        rw [cost_succ, if_neg (by simp [hc]), hlen]; rfl
      · refine ⟨steps ++ [st], happ hrun (.cons hact hval (hnext ▸ .nil _)), ?_⟩
        rw [cost_succ, if_pos hc, ← hlen]; simp

/-- The configuration after the first `k` steps of a step list (steps are applied blindly). -/
def conf (P : Finset (Lit n)) : List (Step n) → ℕ → Finset (Lit n)
  | _, 0 => P
  | [], _ + 1 => P
  | st :: rest, k + 1 => conf (st.next P) rest k

@[simp] lemma conf_zero (P : Finset (Lit n)) (ss : List (Step n)) : conf P ss 0 = P := by
  cases ss <;> rfl

/-- The configurations of a TG run form a sequence without stutters needed. -/
theorem isSeq_conf {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q) :
    IsSeq T (conf P ss) ss.length ∧ conf P ss ss.length = Q := by
  induction h with
  | nil P => exact ⟨fun k hk => by simp at hk, by simp⟩
  | @cons st P rest Q hact hval _ ih =>
    refine ⟨fun k hk => ?_, by simpa [conf] using ih.2⟩
    cases k with
    | zero => exact Or.inr ⟨st, hact, hval, by simp [conf]⟩
    | succ k =>
      have := ih.1 k (by simpa using hk)
      simpa [conf] using this

/-- A shortest TG solution. -/
def IsShortest (T : Task n) (P₀ : Finset (Lit n)) (steps : List (Step n)) : Prop :=
  IsTGSolution T P₀ steps ∧
    ∀ P₀' steps', IsTGSolution T P₀' steps' → steps.length ≤ steps'.length

/-- A shortest solution is not longer than the cost of any sequence from tokens on the initial
state to the goal. -/
theorem IsShortest.le_cost {T : Task n} {P₀ : Finset (Lit n)} {steps : List (Step n)}
    (h : IsShortest T P₀ steps) {C : ℕ → Finset (Lit n)} {L : ℕ} (hC : IsSeq T C L)
    (h0 : ↑(C 0) ⊆ lits T.init) (hL : C L = T.goal) : steps.length ≤ cost C L := by
  obtain ⟨steps', hrun, hlen⟩ := tgRun_of_seq hC
  rw [← hlen]
  exact h.2 _ _ ⟨h0, hL ▸ hrun⟩

end STRIPS.OneOne
