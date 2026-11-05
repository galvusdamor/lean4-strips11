/-
The reduction that turns the residual conjecture into the theorem.

Throughout four swarms the question "does some polynomial bound the shortest plan length?"
was reduced (four independent ways) to a single local statement.  The cleanest of them is
the **deletion increment**: deleting one goal literal can only make the task easier, and the
question is whether it can make it easier by more than a constant times `n`.

This file formalises that reduction: define the shortest plan length `minLen`, the task
`restrictTask T l` obtained by deleting the goal literal `l`, the hypothesis

    GR C :  minLen T ≤ minLen (restrictTask T l) + C * n     for every solvable T and l ∈ T.goal,

and prove  `GR C → PolyPlans`,  hence  `GR C → InNP`  (via `inNP_of_polyPlans`).  The proof
is the deletion chain: remove goal literals one at a time, each removal costing at most
`C * n`, and there are at most `n` literals because a goal is consistent.
-/
import Strips11.Cost

namespace Strips11

namespace Witness

open Classical

variable {n : ℕ}

/-- The shortest plan length of a task, or `0` if it is unsolvable. -/
noncomputable def minLen (T : Task (Fin n)) : ℕ :=
  if h : ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = m then Nat.find h else 0

theorem solvable_of_exists_len {T : Task (Fin n)}
    (h : ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = m) : T.Solvable := by
  obtain ⟨_, π, hπ, _⟩ := h
  exact ⟨π, hπ⟩

theorem exists_len_of_solvable {T : Task (Fin n)} (h : T.Solvable) :
    ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = m := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π.length, π, hπ, rfl⟩

/-- A shortest plan exists and has length `minLen T`. -/
theorem minLen_spec {T : Task (Fin n)} (h : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T := by
  have h' := exists_len_of_solvable h
  have hdef : minLen T = Nat.find h' := by
    simp only [minLen, dif_pos h']
  rw [hdef]
  obtain ⟨π, hπ, hlen⟩ := Nat.find_spec h'
  exact ⟨π, hπ, hlen⟩

/-- No plan is shorter than `minLen T`. -/
theorem minLen_le {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) :
    minLen T ≤ π.length := by
  have h' := exists_len_of_solvable ⟨π, h⟩
  have hdef : minLen T = Nat.find h' := by simp only [minLen, dif_pos h']
  rw [hdef]
  exact Nat.find_min' h' ⟨π, h, rfl⟩

theorem minLen_eq_zero_of_not_solvable {T : Task (Fin n)} (h : ¬ T.Solvable) : minLen T = 0 := by
  have h' : ¬ ∃ m : ℕ, ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = m := by
    intro hm
    exact h (solvable_of_exists_len hm)
  simp only [minLen, dif_neg h']

/-- Deleting a goal literal can only make a task easier. -/
def restrictTask (T : Task (Fin n)) (l : Lit (Fin n)) : Task (Fin n) :=
  { T with goal := T.goal.erase l }

theorem valid_restrict (T : Task (Fin n)) (l : Lit (Fin n)) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → (restrictTask T l).Valid s π
  | s, [], h => h
  | s, a :: t, h => ⟨h.1, h.2.1, valid_restrict T l h.2.2⟩

theorem restrict_solves {T : Task (Fin n)} {l : Lit (Fin n)} {π : List (Action (Fin n))}
    (h : T.Solves π) : (restrictTask T l).Solves π := by
  obtain ⟨hv, hg⟩ := h
  exact ⟨valid_restrict T l hv, fun x hx => hg x (Finset.mem_of_mem_erase hx)⟩

theorem minLen_restrict_le {T : Task (Fin n)} (hT : T.Solvable) (l : Lit (Fin n)) :
    minLen (restrictTask T l) ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  have h1 : minLen (restrictTask T l) ≤ π.length := minLen_le (restrict_solves hπ)
  omega

/-- **The residual hypothesis (existential form).**  Every solvable task has *some* goal literal
whose deletion shortens a shortest plan by at most `C * n`.  This is the form the mathematics needs:
at a total goal the increment is always `1` (delete the variable written by the last action of a
shortest plan), and the large increments live only at partial goals, where some literal is cheap.

**Audit (A3): this hypothesis is unsatisfiable.**  A solvable task with empty goal has no goal
literal, so `GR C` is false for every `C` (`Increment.not_GR`, `Strips11/Hamming.lean`); the
theorems below therefore have a vacuous hypothesis.  They are kept because the deletion chain is
the proof of the *repaired* statement, which is what the mathematics uses:

* `Increment.GRne C` -- the same statement with `T.goal.Nonempty` added,
* `Increment.minLen_le_of_GRne`, `Increment.polyPlans_of_GRne`, `Increment.inNP_of_GRne`.

Nothing in the tree may be cited as progress on the basis of `GR`; cite the `Increment` versions. -/
def GR (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + C * n

/-- **The deletion chain.**  A shortest plan is at most `C * n` longer per removed goal literal, and
there are at most `|goal|` literals, so `minLen T ≤ C * n * |goal|`.  (Hypothesis `GR C`, which is
unsatisfiable -- see `GR`; the live form is `Increment.minLen_le_of_GRne`.) -/
theorem minLen_le_of_GR (C : ℕ) (hGR : GR C) (n : ℕ) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → minLen T ≤ C * n * T.goal.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk
    by_cases hsol : T.Solvable
    · by_cases hemp : T.goal = ∅
      · have h0 : T.Solves [] := by
          refine ⟨trivial, ?_⟩
          intro l hl
          rw [hemp] at hl
          exact absurd hl (by simp)
        have h1 : minLen T ≤ 0 := by simpa using minLen_le h0
        rw [hemp]
        simp
        omega
      · obtain ⟨l, hl, hstep⟩ := hGR n T hsol
        have hcardeq : (restrictTask T l).goal.card = T.goal.card - 1 := by
          show (T.goal.erase l).card = T.goal.card - 1
          rw [Finset.card_erase_of_mem hl]
        have hpos : 1 ≤ T.goal.card := Finset.card_pos.mpr ⟨l, hl⟩
        have hlt : (restrictTask T l).goal.card < k := by omega
        have hT' : (restrictTask T l).Solvable := by
          obtain ⟨π, hπ, _⟩ := minLen_spec hsol
          exact ⟨π, restrict_solves hπ⟩
        have hih := ih _ hlt (restrictTask T l) rfl
        have hexp : C * n * T.goal.card = C * n * ((restrictTask T l).goal.card + 1) := by
          rw [hcardeq]
          have hone : T.goal.card - 1 + 1 = T.goal.card := by omega
          rw [hone]
        calc minLen T ≤ minLen (restrictTask T l) + C * n := hstep
          _ ≤ C * n * (restrictTask T l).goal.card + C * n := by linarith
          _ = C * n * ((restrictTask T l).goal.card + 1) := by ring
          _ = C * n * T.goal.card := hexp.symm
    · rw [minLen_eq_zero_of_not_solvable hsol]
      simp

/-- A consistent goal has at most `n` literals. -/
theorem goal_card_le_of_consistent (T : Task (Fin n))
    (hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') :
    T.goal.card ≤ n := by
  have hinj : ∀ x ∈ T.goal, ∀ y ∈ T.goal, Lit.var x = Lit.var y → x = y := hcons
  have hcard : (T.goal.image Lit.var).card = T.goal.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    exact hinj x hx y hy h
  calc T.goal.card = (T.goal.image Lit.var).card := hcard.symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- **The residual implies the small-solution hypothesis.**  (Hypothesis `GR C` is unsatisfiable,
see `GR`; the live form is `Increment.polyPlans_of_GRne`.) -/
theorem polyPlans_of_GR (C : ℕ) (hGR : GR C) : PolyPlans := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    have h1 : minLen T ≤ C * n * T.goal.card := minLen_le_of_GR C hGR n T.goal.card T rfl
    have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
      intro l hl l' hl' h
      obtain ⟨σ, hσ, _⟩ := minLen_spec hT
      have hsat := hσ.2
      have e1 : (run T.init σ) l.var = l.val := hsat l hl
      have e2 : (run T.init σ) l'.var = l'.val := hsat l' hl'
      rw [← h] at e2
      rw [e1] at e2
      cases l; cases l'
      simp_all
    have h2 : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
    rw [hlen]
    calc minLen T ≤ C * n * T.goal.card := h1
      _ ≤ C * n * n := Nat.mul_le_mul_left (C * n) h2

/-- **The residual implies NP membership.**  (Hypothesis `GR C` is unsatisfiable, see `GR`; the
live form is `Increment.inNP_of_GRne`.) -/
theorem inNP_of_GR (C : ℕ) (hGR : GR C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_GR C hGR)

end Witness

end Strips11
