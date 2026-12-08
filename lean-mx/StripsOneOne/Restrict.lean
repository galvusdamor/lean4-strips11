import StripsOneOne.Reorder
import StripsOneOne.DelayCausal

/-!
# Prefixes of shortest solutions are shortest (HANDOFF.md §30, core reduction ★★)

If a shortest solution splits as `l₁ ++ l₂` and `l₁` ends in the configuration `Q`, then `l₁` is a
shortest solution of the task with goal `Q` (`isShortest_prefix`): a shorter run to `Q`, followed
by `l₂`, would beat the solution.  Together with `run_partition_past` this is the run-level half of
the reduction of a LapStar violation `(a, g)` to the case where the run is the causal past of `g`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- The task `T` with goal `Q`. -/
def Task.withGoal (T : Task n) (Q : Finset (Lit n)) (hQ : ∀ l ∈ Q, l.neg ∉ Q) : Task n :=
  { T with goal := Q, goal_consistent := hQ }

lemma tgRun_withGoal {T : Task n} {Q : Finset (Lit n)} {hQ : ∀ l ∈ Q, l.neg ∉ Q}
    {P R : Finset (Lit n)} {l : List (Step n)} :
    TGRun (T.withGoal Q hQ) P l R ↔ TGRun T P l R := by
  constructor
  · intro h
    induction h with
    | nil P => exact .nil P
    | cons hact hval _ ih => exact .cons hact hval ih
  · intro h
    induction h with
    | nil P => exact .nil P
    | cons hact hval _ ih => exact .cons hact hval ih

/-- TG runs are deterministic. -/
lemma TGRun.end_eq {T : Task n} {P Q R : Finset (Lit n)} {l : List (Step n)}
    (h₁ : TGRun T P l Q) (h₂ : TGRun T P l R) : Q = R := by
  induction h₁ generalizing R with
  | nil P => cases h₂; rfl
  | cons _ _ _ ih => cases h₂ with
    | cons _ _ hrest => exact ih hrest

/-- **A prefix of a shortest solution is a shortest solution for its end configuration.** -/
theorem isShortest_prefix {T : Task n} {P₀ Q : Finset (Lit n)} {l₁ l₂ : List (Step n)}
    (h : IsShortest T P₀ (l₁ ++ l₂)) (h₁ : TGRun T P₀ l₁ Q) (hQ : ∀ l ∈ Q, l.neg ∉ Q) :
    IsShortest (T.withGoal Q hQ) P₀ l₁ := by
  obtain ⟨R, hR₁, hR₂⟩ := tgRun_append.1 h.1.2
  rw [← h₁.end_eq hR₁] at hR₂
  refine ⟨⟨h.1.1, tgRun_withGoal.2 h₁⟩, fun P' l' hs => ?_⟩
  have hsol : IsTGSolution T P' (l' ++ l₂) :=
    ⟨hs.1, tgRun_append.2 ⟨Q, tgRun_withGoal.1 hs.2, hR₂⟩⟩
  have := h.2 _ _ hsol
  simp only [List.length_append] at this
  omega

lemma phi_cons (P : Finset (Lit n)) (st : Step n) (l : List (Step n)) :
    phi P (st :: l) = P.card + phi (st.next P) l := by
  unfold phi
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  rfl

lemma phi_append {T : Task n} {P Q : Finset (Lit n)} {l₁ : List (Step n)} (h : TGRun T P l₁ Q)
    (l₂ : List (Step n)) : phi P (l₁ ++ l₂) = phi P l₁ + phi Q l₂ := by
  induction h with
  | nil P => simp [phi]
  | cons _ _ _ ih => rw [List.cons_append, phi_cons, phi_cons, ih, add_assoc]

/-- **A prefix of a Φ-minimal solution is Φ-minimal for its end configuration.** -/
theorem phiMin_prefix {T : Task n} {P₀ Q : Finset (Lit n)} {l₁ l₂ : List (Step n)}
    (h : PhiMin T P₀ (l₁ ++ l₂)) (h₁ : TGRun T P₀ l₁ Q) (hQ : ∀ l ∈ Q, l.neg ∉ Q) :
    PhiMin (T.withGoal Q hQ) P₀ l₁ := by
  have hs := isShortest_prefix h.1 h₁ hQ
  refine ⟨hs, fun P' l' hs' => ?_⟩
  obtain ⟨R, hR₁, hR₂⟩ := tgRun_append.1 h.1.1.2
  rw [← h₁.end_eq hR₁] at hR₂
  have hrun' : TGRun T P' l' Q := tgRun_withGoal.1 hs'.1.2
  have hlen : l'.length = l₁.length :=
    le_antisymm (hs'.2 _ _ hs.1) (hs.2 _ _ hs'.1)
  have hsol : IsTGSolution T P' (l' ++ l₂) := ⟨hs'.1.1, tgRun_append.2 ⟨Q, hrun', hR₂⟩⟩
  have hsh : IsShortest T P' (l' ++ l₂) := ⟨hsol, fun P'' l'' h'' => by
    have := h.1.2 _ _ h''
    simp only [List.length_append] at this ⊢
    omega⟩
  have := h.2 _ _ hsh
  rw [phi_append h₁, phi_append hrun'] at this
  omega

end STRIPS.OneOne
