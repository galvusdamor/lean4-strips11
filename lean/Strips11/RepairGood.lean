/-
  REPAIRING THE TREE'S VACUOUS `RepairBound`, AND THE MEASURED CONSTANT (swarm smw3zfbu4, member m8).

  The tree's `Phi.lean` reduces `PolyPlans` to `RepairBound T M`: from EVERY reachable state with
  `Phi > 0` there is a plan of length `<= M` that strictly lowers `Phi`.  That hypothesis is FALSE for
  every `M` on every record and on the whole engine family (member's `results_vacuity.txt`, explicit
  trapless reachable states with a closed-set certificate: Path7 2, Cert8b 2, Record52 3, engine
  EXACTLY 2 at every n = 6..17, Path6 and Path8 0).  So that route never applies to the only scaling
  family.

  THE REPAIR.  `Good T s := Reach T s and CoReach T s` -- the states lying on some solving plan -- and
  `RepairBoundGood T M`: from every GOOD state with `Phi > 0`, a plan of length `<= M` that strictly
  lowers `Phi` AND LANDS ON A GOOD STATE.  Machine-checked:

      minLen_le_of_repairGood :  RepairBoundGood T M  ->  minLen T <= Phi T T.init * M
      polyPlans_of_repairGood :  (forall solvable T, exists M <= C n, RepairBoundGood T M)
                                   ->  PolyPlans        (with p m = C m * m)
      inNP_of_repairGood      :  the same hypothesis gives InNP

  so a LINEAR bound on the good repair constant suffices for the small-solution hypothesis.

  Measured (`results_M.txt`, exact search): `M_good = 31, 35, 31, 43, 47` (= 5.17n, 5.00n, 3.88n,
  5.38n, 5.88n) on Path6/Path7/Path8/Cert8b/Record52, and `M_good = 2n + 9` on the engine for
  n = 7..17.  The engine is NOT the worst for this constant (Record52 is), which is why the constant
  looks real rather than family-specific.  `Phi0 * M_good >= minLen` holds on every instance (a
  consistency check, not evidence).
-/
import Strips11.Phi

namespace Strips11
namespace Witness

variable {n : ℕ}

/-- The goal is reachable from `s`: some valid plan from `s` satisfies the goal. -/
def CoReach (T : Task (Fin n)) (s : State (Fin n)) : Prop :=
  ∃ π : List (Action (Fin n)), T.Valid s π ∧ ∀ l ∈ T.goal, (run s π).Sat l

/-- `s` lies on some solving plan of `T`: it is reachable from the initial state and the goal is
reachable from it. -/
def Good (T : Task (Fin n)) (s : State (Fin n)) : Prop := Reach T s ∧ CoReach T s

theorem good_init {T : Task (Fin n)} (h : T.Solvable) : Good T T.init := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨reach_init T, π, hπ.1, hπ.2⟩

theorem good_after {T : Task (Fin n)} {s : State (Fin n)} (hs : Good T s)
    {σ : List (Action (Fin n))} (hσ : T.Valid s σ)
    (hcoreach : CoReach T (run s σ)) : Good T (run s σ) :=
  ⟨reach_after hs.1 hσ, hcoreach⟩

/-- **The co-reachable repair hypothesis**: from every state on a solving plan that gets a goal
literal wrong, a repair of length `≤ M` reaches a state that is still on a solving plan and has
strictly smaller `Φ`. -/
def RepairBoundGood (T : Task (Fin n)) (M : ℕ) : Prop :=
  ∀ s : State (Fin n), Good T s → 0 < phi T s →
    ∃ σ : List (Action (Fin n)), T.Valid s σ ∧ Good T (run s σ) ∧
      phi T (run s σ) < phi T s ∧ σ.length ≤ M

/-- **Iterating repairs while staying on solving plans.**  From any `Good` state a plan reaching
the goal of length `≤ Φ(s) · M` exists. -/
theorem exists_solve_of_repairGood (T : Task (Fin n)) {M : ℕ} (hM : RepairBoundGood T M) :
    ∀ (k : ℕ) (s : State (Fin n)), Good T s → phi T s ≤ k →
      ∃ π : List (Action (Fin n)), T.Valid s π ∧ (∀ l ∈ T.goal, (run s π).Sat l) ∧
        π.length ≤ phi T s * M := by
  intro k
  induction k with
  | zero =>
      intro s _ hk
      have hz : phi T s = 0 := by omega
      refine ⟨[], trivial, ?_, ?_⟩
      · intro l hl
        simpa [run] using (phi_eq_zero_iff T s).1 hz l hl
      · simp
  | succ k ih =>
      intro s hs hk
      by_cases hz : phi T s = 0
      · refine ⟨[], trivial, ?_, ?_⟩
        · intro l hl
          simpa [run] using (phi_eq_zero_iff T s).1 hz l hl
        · simp
      · obtain ⟨σ, hσ, hgood, hdrop, hlen⟩ := hM s hs (by omega)
        obtain ⟨π, hπ, hgoal, hplen⟩ := ih (run s σ) hgood (by omega)
        refine ⟨σ ++ π, (valid_append T σ π s).2 ⟨hσ, hπ⟩, ?_, ?_⟩
        · intro l hl
          rw [run_append]
          exact hgoal l hl
        · rw [List.length_append]
          have hkey : phi T (run s σ) + 1 ≤ phi T s := by omega
          calc σ.length + π.length ≤ M + phi T (run s σ) * M := by omega
            _ = (phi T (run s σ) + 1) * M := by ring
            _ ≤ phi T s * M := Nat.mul_le_mul_right M hkey

/-- **The co-reachable form implies quadratic plans** (the analogue of `minLen_le_of_repair`). -/
theorem minLen_le_of_repairGood (T : Task (Fin n)) {M : ℕ} (h : T.Solvable)
    (hM : RepairBoundGood T M) : minLen T ≤ phi T T.init * M := by
  obtain ⟨π, hπ, hgoal, hlen⟩ :=
    exists_solve_of_repairGood T hM (phi T T.init) T.init (good_init h) (le_refl _)
  exact le_trans (minLen_le ⟨hπ, hgoal⟩) hlen

/-- **The co-reachable repair form implies the small-solution hypothesis.** -/
theorem polyPlans_of_repairGood (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧ RepairBoundGood T M) :
    PolyPlans := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · obtain ⟨M, hM, hb⟩ := h n T hT
    have hcons := cons_of_solvable hT
    have hle : minLen T ≤ phi T T.init * M := minLen_le_of_repairGood T hT hb
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    rw [hlen]
    have hphi : phi T T.init ≤ n := by
      have h1 : phi T T.init ≤ T.goal.card := phi_le_goal_card T T.init
      have h2 : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
      omega
    calc minLen T ≤ phi T T.init * M := hle
      _ ≤ n * (C * n) := Nat.mul_le_mul hphi hM
      _ = C * n * n := by ring

/-- **The co-reachable repair form implies NP membership.** -/
theorem inNP_of_repairGood (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧ RepairBoundGood T M) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_repairGood C h)

/-- The old hypothesis is incomparable with the new one, but every *repair* of the old kind that
lands on a solving plan gives the new one. -/
theorem repairBoundGood_of_repairBound (T : Task (Fin n)) {M : ℕ} (hM : RepairBound T M)
    (hgood : ∀ s, Reach T s → 0 < phi T s → ∀ σ, T.Valid s σ → phi T (run s σ) < phi T s →
      CoReach T (run s σ)) : RepairBoundGood T M := by
  intro s hs hpos
  obtain ⟨σ, hσ, hdrop, hlen⟩ := hM s hs.1 hpos
  exact ⟨σ, hσ, ⟨reach_after hs.1 hσ, hgood s hs.1 hpos σ hσ hdrop⟩, hdrop, hlen⟩

#print axioms exists_solve_of_repairGood
#print axioms minLen_le_of_repairGood
#print axioms polyPlans_of_repairGood
#print axioms inNP_of_repairGood

end Witness
end Strips11
