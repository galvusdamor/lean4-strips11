/-
  THE REPAIR CURRENCY IS AN EQUIVALENT FORM, EXACTLY (swarm smw53onkt, member m4; addendum 166).

      polyRepairGood_iff_polyPlans       :  PolyPlans  <->  exists p poly, forall solvable T,
                                            RepairBoundGood T (p n)
      polyCoReachGood_iff_polyPlans      :  the same for the co-reach bound
      polyRepairGood_iff_polyCoReachGood :  the two currencies coincide
      minLen_le_n_mul_of_repairBoundGood :  M_good = M  ->  minLen T <= n * M
      valid_init_irrel                   :  validity does not depend on the initial state

  `RepairGood.lean` had only the SUFFICIENT direction (`RepairBoundGood -> PolyPlans`).  The missing
  direction is RE-INITIALISATION: a good state `s` makes `<s, goal, acts>` a solvable task, so a plan
  bound applied to the shifted start gives a repair step.  CONSEQUENCE, and it is the opposite of a
  gain: the repair currency is a REFORMULATION of the question, not a weaker handle on it.  No future
  work can get leverage by proving a repair bound without proving the whole question.  **The repair
  route is CLOSED as an approach.**

  It also identifies `M_good` as the directed eccentricity of the good set, and `minLen <= n * M_good`
  shows the route is intrinsically quadratic at best: the sharp `n^2/2` would need `M_good <= n/2`,
  against `6n-1` measured (records) and `2n+9` (engine).

  Measured (member's code, re-derived): `M_good = 35, 40, 47` at n = 6, 7, 8; 2*10^7 annealing trials
  at n = 6 never beat 35; `M_good <= 6n` is UNREFUTED, not proved.  Family-specific datum, to be
  quoted only with the qualifier: on the ENGINE's action set a 3-literal goal gives max
  `minLen = n + 12` exactly (n = 6..14) -- the goal budget is what pays there.  It is NOT general:
  `Cert6Two` and `TwoGoal8b` each have `|G| = 2` with `minLen = tri(6) = 21` and `tri(8) = 36`.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.RepairGood

namespace Strips11
namespace Witness

variable {n : ℕ}

/-- **The repair currency.**  Some polynomial bounds the good-repair constant of every solvable
task on `n` variables.  This is exactly the hypothesis `polyPlans_of_repairGoodPoly` consumes. -/
def PolyRepairGood : Prop :=
  ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → RepairBoundGood T (p n)

/-! ### Re-initialisation: validity does not see the initial state -/

theorem valid_init_irrel (T : Task (Fin n)) (s₀ s : State (Fin n))
    (π : List (Action (Fin n))) :
    (⟨s₀, T.goal, T.acts⟩ : Task (Fin n)).Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => simp [Task.Valid]
  | cons a t ih => simp [Task.Valid, ih]

theorem solvable_reinit (T : Task (Fin n)) (s : State (Fin n)) :
    (⟨s, T.goal, T.acts⟩ : Task (Fin n)).Solvable ↔ CoReach T s := by
  constructor
  · rintro ⟨π, hv, hg⟩
    exact ⟨π, (valid_init_irrel T s s π).1 hv, hg⟩
  · rintro ⟨π, hv, hg⟩
    exact ⟨π, (valid_init_irrel T s s π).2 hv, hg⟩

theorem phi_reinit (T : Task (Fin n)) (s₀ x : State (Fin n)) :
    phi (⟨s₀, T.goal, T.acts⟩ : Task (Fin n)) x = phi T x := rfl

/-! ### A prefix of a solving plan that lowers `Phi` -/

/-- **Prefix lemma.**  If `π` solves the goal from `s` and `0 < j ≤ Phi s`, some prefix `σ` of
`π` already has `Phi (run s σ) < j`.  (Every prefix of a solving plan is still co-reachable, so
the prefix gives a legal repair.) -/
theorem exists_phi_drop_prefix (T : Task (Fin n)) :
    ∀ (π : List (Action (Fin n))) (j : ℕ) (s : State (Fin n)), 0 < j → T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → j ≤ phi T s →
      ∃ σ : List (Action (Fin n)), (∃ τ, π = σ ++ τ) ∧ T.Valid s σ ∧ phi T (run s σ) < j
  | [], j, s, hj, _, hgoal, hle => by
      have h0 : phi T s = 0 := phi_eq_zero_of_sat T s hgoal
      omega
  | a :: t, j, s, hj, hv, hgoal, hle => by
      by_cases hstep : phi T (step s a) < j
      · exact ⟨[a], ⟨t, by simp⟩, ⟨hv.1, hv.2.1, trivial⟩, by simpa [run] using hstep⟩
      · obtain ⟨σ, hστ, hσ, hlt⟩ :=
          exists_phi_drop_prefix T t j (step s a) hj hv.2.2 hgoal (by omega)
        refine ⟨a :: σ, ?_, ⟨hv.1, hv.2.1, hσ⟩, hlt⟩
        obtain ⟨τ, hτ⟩ := hστ
        exact ⟨τ, by rw [hτ]; rfl⟩

/-! ### The converse direction: a plan-length bound bounds the repair radius -/

/-- **Re-initialisation.**  If `p` bounds the shortest plan of every solvable task, then every
solvable task has its good-repair constant bounded by `p n`: from a good state `s`, the task
`⟨s, goal, acts⟩` is solvable with a shortest plan of length `≤ p n`, and a prefix of that plan
lowers `Phi` while staying on a solving plan. -/
theorem repairBoundGood_of_planBound {p : ℕ → ℕ}
    (hb : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ p n)
    (T : Task (Fin n)) (hT : T.Solvable) : RepairBoundGood T (p n) := by
  intro s hs hpos
  let T' : Task (Fin n) := ⟨s, T.goal, T.acts⟩
  have hsol' : T'.Solvable := (solvable_reinit T s).2 hs.2
  obtain ⟨π, hπ, hlen⟩ := hb n T' hsol'
  obtain ⟨hv, hgoal⟩ := hπ
  obtain ⟨σ, ⟨τ, hστ⟩, hσ, hdrop⟩ :=
    exists_phi_drop_prefix T' π (phi T s) s hpos hv hgoal (le_refl _)
  have hσT : T.Valid s σ := (valid_init_irrel T s s σ).1 hσ
  have hτT : T.Valid (run s σ) τ := by
    have hvv : T'.Valid s (σ ++ τ) := by rw [← hστ]; exact hv
    exact (valid_init_irrel T s (run s σ) τ).1 ((valid_append T' σ τ s).1 hvv).2
  have hgoalτ : ∀ l ∈ T.goal, (run (run s σ) τ).Sat l := by
    intro l hl
    have h1 : (run s π).Sat l := hgoal l hl
    rw [hστ, run_append] at h1
    exact h1
  have hdropT : phi T (run s σ) < phi T s := hdrop
  refine ⟨σ, hσT, ⟨reach_after hs.1 hσT, τ, hτT, hgoalτ⟩, hdropT, ?_⟩
  have hlen2 : σ.length ≤ π.length := by
    rw [hστ, List.length_append]; exact Nat.le_add_right _ _
  exact le_trans hlen2 hlen

/-- **`PolyPlans` gives a polynomial repair bound.** -/
theorem polyRepairGood_of_polyPlans (h : PolyPlans) : PolyRepairGood := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun n T hT => repairBoundGood_of_planBound (fun m => hb m) T hT⟩

/-! ### The forward direction: a polynomial repair bound gives plans -/

/-- **A polynomial repair bound gives `PolyPlans`**, via `minLen ≤ Phi(init) * M_good ≤ n * M_good`. -/
theorem polyPlans_of_polyRepairGood (h : PolyRepairGood) : PolyPlans := by
  obtain ⟨p, ⟨C, k, hp⟩, hb⟩ := h
  refine ⟨fun m => m * (C * (m + 1) ^ k), ⟨C, k + 1, fun m => ?_⟩, fun n T hT => ?_⟩
  · calc m * (C * (m + 1) ^ k) = C * (m * (m + 1) ^ k) := by ring
      _ ≤ C * ((m + 1) * (m + 1) ^ k) :=
          Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ (Nat.le_succ m))
      _ = C * (m + 1) ^ (k + 1) := by ring
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    have hcons : Cons T := cons_of_solvable hT
    have hphi : phi T T.init ≤ n := le_trans (phi_le_goal_card T T.init)
      (goal_card_le_of_consistent T hcons)
    refine ⟨π, hπ, ?_⟩
    rw [hlen]
    calc minLen T ≤ phi T T.init * p n := minLen_le_of_repairGood T hT (hb n T hT)
      _ ≤ n * (C * (n + 1) ^ k) := Nat.mul_le_mul hphi (hp n)

/-- **The repair constant is an exact equivalent form of the small-solution hypothesis.** -/
theorem polyRepairGood_iff_polyPlans : PolyPlans ↔ PolyRepairGood :=
  ⟨polyRepairGood_of_polyPlans, polyPlans_of_polyRepairGood⟩

/-! ### The eccentricity form: `M_good` is the directed eccentricity of the good set -/

/-- **The eccentricity bound of the good set.**  Every state on a solving plan reaches the goal
within `M` steps.  (`M_good` is the least such `M` up to the `Phi > 0` restriction.) -/
def CoReachBound (T : Task (Fin n)) (M : ℕ) : Prop :=
  ∀ s : State (Fin n), Good T s →
    ∃ π : List (Action (Fin n)), T.Valid s π ∧
      (∀ l ∈ T.goal, (run s π).Sat l) ∧ π.length ≤ M

/-- **Eccentricity gives repair**: a bound on the distance from every good state to the goal is a
good-repair bound (via the prefix lemma). -/
theorem repairBoundGood_of_coReachBound {T : Task (Fin n)} {M : ℕ}
    (h : CoReachBound T M) : RepairBoundGood T M := by
  intro s hs hpos
  obtain ⟨π, hv, hg, hlen⟩ := h s hs
  obtain ⟨σ, ⟨τ, hστ⟩, hσ, hdrop⟩ :=
    exists_phi_drop_prefix T π (phi T s) s hpos hv hg (le_refl _)
  have hτ : T.Valid (run s σ) τ := ((valid_append T σ τ s).1 (hστ ▸ hv)).2
  have hgτ : ∀ l ∈ T.goal, (run (run s σ) τ).Sat l := by
    intro l hl
    have h1 : (run s π).Sat l := hg l hl
    rw [hστ, run_append] at h1
    exact h1
  refine ⟨σ, hσ, ⟨reach_after hs.1 hσ, τ, hτ, hgτ⟩, hdrop, ?_⟩
  have hlen2 : σ.length ≤ π.length := by
    rw [hστ, List.length_append]; exact Nat.le_add_right _ _
  exact le_trans hlen2 hlen

/-- **A plan-length bound gives the eccentricity bound** (re-initialisation again). -/
theorem coReachBound_of_planBound {p : ℕ → ℕ}
    (hb : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ p n)
    (T : Task (Fin n)) (hT : T.Solvable) : CoReachBound T (p n) := by
  intro s hs
  obtain ⟨π, hπ, hlen⟩ := hb n ⟨s, T.goal, T.acts⟩ ((solvable_reinit T s).2 hs.2)
  obtain ⟨hv, hg⟩ := hπ
  exact ⟨π, (valid_init_irrel T s s π).1 hv, hg, hlen⟩

/-- **The eccentricity currency**: the good set has polynomially bounded directed eccentricity. -/
def PolyCoReachGood : Prop :=
  ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → CoReachBound T (p n)

theorem polyCoReachGood_of_polyPlans (h : PolyPlans) : PolyCoReachGood := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun n T hT => coReachBound_of_planBound (fun m => hb m) T hT⟩

theorem polyPlans_of_polyCoReachGood (h : PolyCoReachGood) : PolyPlans := by
  obtain ⟨p, hp, hb⟩ := h
  refine polyPlans_of_polyRepairGood ⟨p, hp, fun n T hT => ?_⟩
  exact repairBoundGood_of_coReachBound (hb n T hT)

/-- **The good set's eccentricity is an exact equivalent form of the small-solution hypothesis.** -/
theorem polyCoReachGood_iff_polyPlans : PolyPlans ↔ PolyCoReachGood :=
  ⟨polyCoReachGood_of_polyPlans, polyPlans_of_polyCoReachGood⟩

/-- The repair currency and the eccentricity currency are the same currency. -/
theorem polyRepairGood_iff_polyCoReachGood : PolyRepairGood ↔ PolyCoReachGood := by
  constructor
  · intro h
    exact polyCoReachGood_of_polyPlans (polyPlans_of_polyRepairGood h)
  · intro h
    exact polyRepairGood_of_polyPlans (polyPlans_of_polyCoReachGood h)

/-! ### The limit of the repair route -/

/-- **The repair route can only give a quadratic plan bound.**  A repair constant `M` yields
`minLen ≤ n * M`: the reduction multiplies the constant by the number of variables.  So a
*linear* repair bound `M ≤ C n` gives `minLen ≤ C n²`, and reaching the sharp form `n²/2 + O(n)`
would need the repair constant itself to be `≤ n/2 + O(1)` — while the exact maxima measured at
`n = 6, 7, 8` are `6n-1, 6n-2, 6n-1`.  The currency is exact (equivalent), but its constant is
about twelve times too large for the sharp conjecture. -/
theorem minLen_le_n_mul_of_repairBoundGood {T : Task (Fin n)} {M : ℕ} (hT : T.Solvable)
    (h : RepairBoundGood T M) : minLen T ≤ n * M := by
  have hcons : Cons T := cons_of_solvable hT
  have hphi : phi T T.init ≤ n := le_trans (phi_le_goal_card T T.init)
    (goal_card_le_of_consistent T hcons)
  calc minLen T ≤ phi T T.init * M := minLen_le_of_repairGood T hT h
    _ ≤ n * M := Nat.mul_le_mul_right M hphi

/-- The plan-length consequence of a polynomial repair bound. -/
theorem minLen_le_of_polyRepairGood {p : ℕ → ℕ}
    (hb : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → RepairBoundGood T (p n))
    (T : Task (Fin n)) (hT : T.Solvable) :
    minLen T ≤ phi T T.init * p n :=
  minLen_le_of_repairGood T hT (hb n T hT)

#print axioms exists_phi_drop_prefix
#print axioms minLen_le_n_mul_of_repairBoundGood
#print axioms valid_init_irrel
#print axioms repairBoundGood_of_coReachBound
#print axioms coReachBound_of_planBound
#print axioms polyCoReachGood_of_polyPlans
#print axioms polyPlans_of_polyCoReachGood
#print axioms polyCoReachGood_iff_polyPlans
#print axioms polyRepairGood_iff_polyCoReachGood
#print axioms repairBoundGood_of_planBound
#print axioms polyRepairGood_of_polyPlans
#print axioms polyPlans_of_polyRepairGood
#print axioms polyRepairGood_iff_polyPlans
#print axioms minLen_le_of_polyRepairGood

end Witness
end Strips11
