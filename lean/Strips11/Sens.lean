/-
The one-coordinate sensitivity law for the deletion increment (HANDOFF §48 addendum 34).

For a *total* goal `t` and a variable `v`, deleting the goal literal `λ = (v, t v)` from a task
whose goal is `t` leaves the easier of the two tasks "reach `t`" and "reach `t` with `v` flipped":

    L(T − λ)  =  min ( L(T) , L(T with v flipped) ),

so the deletion increment `inc = L(T) − L(T − λ)` is exactly `max (0, L(T) − L(T^v))`: **the drop
in the distance when one coordinate of the target is flipped** ("T1 is exactly cube sensitivity",
addendum 34 — the sharpest characterisation of the question in the notes).  Equivalently, GR is a
statement about the one-coordinate sensitivity of the hypercube distance function.

What is proved here (no `sorry`, standard axioms only):

* `minLen_goalSet_le`: `L` is monotone in the goal (`G₁ ⊆ G₂`, `G₂` solvable ⇒ `L(G₁) ≤ L(G₂)`);
* `minLen_erase_goal_le`: unconditionally `min (L(T), L(T^v)) ≤ L(T − λ)`;
* `minLen_erase_goal`: the exact law, when both total goals `t` and `t^v` are reachable;
* `increment_eq`: the resulting formula for the increment.

The reachability hypothesis is not cosmetic: `minLen` is `0` on unsolvable tasks, and the equality
fails precisely when one of `t`, `t^v` is unreachable (then `minLen` reports `0` instead of `∞`).
`L` is `Witness.minLen`; `goalSet T G` is the same task with goal `G`.
-/
import Strips11.Phi

namespace Strips11

namespace Witness

namespace Sens

variable {n : ℕ}

/-! ### Changing the goal of a task -/

/-- The same task with a different goal. -/
def goalSet (T : Task (Fin n)) (G : Finset (Lit (Fin n))) : Task (Fin n) := { T with goal := G }

theorem valid_goalSet (T : Task (Fin n)) (G : Finset (Lit (Fin n))) (s : State (Fin n))
    (π : List (Action (Fin n))) : (goalSet T G).Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => simp [Task.Valid]
  | cons a t ih =>
      have h1 : (goalSet T G).Valid s (a :: t) ↔
          a ∈ T.acts ∧ s.Sat a.pre ∧ (goalSet T G).Valid (step s a) t := Iff.rfl
      have h2 : T.Valid s (a :: t) ↔
          a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t := Iff.rfl
      rw [h1, h2, ih (step s a)]

theorem solves_goalSet_of_subset {T : Task (Fin n)} {G₁ G₂ : Finset (Lit (Fin n))}
    (h : G₁ ⊆ G₂) {π : List (Action (Fin n))} (hπ : (goalSet T G₂).Solves π) :
    (goalSet T G₁).Solves π :=
  ⟨(valid_goalSet T G₁ T.init π).2 ((valid_goalSet T G₂ T.init π).1 hπ.1),
   fun l hl => hπ.2 l (h hl)⟩

/-- **`L` is monotone in the goal** (the stronger goal solvable). -/
theorem minLen_goalSet_le {T : Task (Fin n)} {G₁ G₂ : Finset (Lit (Fin n))} (h : G₁ ⊆ G₂)
    (hs : (goalSet T G₂).Solvable) : minLen (goalSet T G₁) ≤ minLen (goalSet T G₂) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hs
  calc minLen (goalSet T G₁) ≤ π.length := minLen_le (solves_goalSet_of_subset h hπ)
    _ = minLen (goalSet T G₂) := hlen

/-- A plan whose result satisfies the goal set solves the corresponding task. -/
theorem solves_goalSet_of_sat {T : Task (Fin n)} {G : Finset (Lit (Fin n))}
    {π : List (Action (Fin n))} (hv : T.Valid T.init π)
    (hg : ∀ l ∈ G, (run T.init π).Sat l) : (goalSet T G).Solves π :=
  ⟨(valid_goalSet T G T.init π).2 hv, hg⟩

theorem solvable_goalSet {T : Task (Fin n)} {G : Finset (Lit (Fin n))}
    {π : List (Action (Fin n))} (hv : T.Valid T.init π)
    (hg : ∀ l ∈ G, (run T.init π).Sat l) : (goalSet T G).Solvable :=
  ⟨π, solves_goalSet_of_sat hv hg⟩

/-! ### Total goals and single flips -/

/-- The total goal that fixes every variable to `t`. -/
def fullGoal (t : State (Fin n)) : Finset (Lit (Fin n)) :=
  Finset.univ.image (fun v => (⟨v, t v⟩ : Lit (Fin n)))

/-- `t` with the coordinate `v` flipped. -/
def flipState (t : State (Fin n)) (v : Fin n) : State (Fin n) :=
  fun u => if u = v then !t u else t u

theorem mem_fullGoal {t : State (Fin n)} {l : Lit (Fin n)} :
    l ∈ fullGoal t ↔ t l.var = l.val := by
  constructor
  · intro h
    simp only [fullGoal, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨w, hw⟩ := h
    rw [← hw]
  · intro h
    refine Finset.mem_image.2 ⟨l.var, Finset.mem_univ _, ?_⟩
    cases l with
    | mk w b => simpa using h

theorem mem_fullGoal_self (t : State (Fin n)) (u : Fin n) :
    (⟨u, t u⟩ : Lit (Fin n)) ∈ fullGoal t :=
  mem_fullGoal.2 rfl

theorem sat_fullGoal {t z : State (Fin n)} : (∀ l ∈ fullGoal t, z.Sat l) ↔ z = t := by
  refine ⟨?_, ?_⟩
  · intro h
    funext u
    exact h _ (mem_fullGoal_self t u)
  · intro h l hl
    rw [h]
    exact mem_fullGoal.1 hl

theorem flipState_self (t : State (Fin n)) (v : Fin n) : flipState t v v = !t v := by
  simp [flipState]

theorem flipState_of_ne (t : State (Fin n)) {v u : Fin n} (h : u ≠ v) :
    flipState t v u = t u := by
  simp [flipState, h]

theorem not_mem_fullGoal_flip (t : State (Fin n)) (v : Fin n) :
    (⟨v, t v⟩ : Lit (Fin n)) ∉ fullGoal (flipState t v) := by
  rw [mem_fullGoal]
  cases h : t v <;> simp [flipState, h]

theorem erase_subset_flip (t : State (Fin n)) (v : Fin n) :
    (fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)) ⊆ fullGoal (flipState t v) := by
  intro l hl
  rw [Finset.mem_erase] at hl
  obtain ⟨hne, hmem⟩ := hl
  rw [mem_fullGoal] at hmem ⊢
  by_cases hvar : l.var = v
  · exfalso
    apply hne
    cases l with
    | mk w b =>
      simp only at hvar hmem
      subst hvar
      simp_all
  · rw [flipState_of_ne t hvar]
    exact hmem

/-- A state that satisfies the total goal `t` except possibly at `v` is `t` or its `v`-flip. -/
theorem state_eq_or_flip {t z : State (Fin n)} {v : Fin n}
    (h : ∀ l ∈ (fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)), z.Sat l) :
    z = t ∨ z = flipState t v := by
  have key : ∀ u : Fin n, u ≠ v → z u = t u := by
    intro u hu
    have hmem : (⟨u, t u⟩ : Lit (Fin n)) ∈ (fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)) := by
      rw [Finset.mem_erase]
      refine ⟨?_, mem_fullGoal_self t u⟩
      intro heq
      exact hu (by simpa using congrArg Lit.var heq)
    have h2 := h _ hmem
    simpa using h2
  by_cases hv : z v = t v
  · left
    funext u
    by_cases hu : u = v
    · rw [hu]; exact hv
    · exact key u hu
  · right
    funext u
    by_cases hu : u = v
    · rw [hu, flipState_self]
      cases ht : t v <;> cases hz : z v <;> simp_all
    · rw [flipState_of_ne t hu]
      exact key u hu

/-! ### The exact law -/

/-- **T1, unconditional half**: the easier of the two total goals is no harder than the deleted
goal. -/
theorem minLen_erase_goal_le (T : Task (Fin n)) (t : State (Fin n)) (v : Fin n) :
    min (minLen (goalSet T (fullGoal t)))
        (minLen (goalSet T (fullGoal (flipState t v))))
      ≤ minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)))) := by
  set G : Finset (Lit (Fin n)) := (fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)) with hG
  by_cases hs : (goalSet T G).Solvable
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hs
    have hsat : ∀ l ∈ G, (run T.init π).Sat l := hπ.2
    have hvalid : T.Valid T.init π := (valid_goalSet T G T.init π).1 hπ.1
    rcases state_eq_or_flip (t := t) (z := run T.init π) (v := v) hsat with hz | hz
    · have h1 : minLen (goalSet T (fullGoal t)) ≤ π.length :=
        minLen_le (solves_goalSet_of_sat hvalid (by rw [sat_fullGoal]; exact hz))
      rw [← hlen]
      exact le_trans (min_le_left _ _) h1
    · have h1 : minLen (goalSet T (fullGoal (flipState t v))) ≤ π.length :=
        minLen_le (solves_goalSet_of_sat hvalid (by rw [sat_fullGoal]; exact hz))
      rw [← hlen]
      exact le_trans (min_le_right _ _) h1
  · rw [minLen_eq_zero_of_not_solvable hs]
    have h1 : minLen (goalSet T (fullGoal t)) = 0 := by
      apply minLen_eq_zero_of_not_solvable
      intro hc
      obtain ⟨π, hπ⟩ := hc
      exact hs ⟨π, solves_goalSet_of_subset (Finset.erase_subset _ _) hπ⟩
    have h2 : minLen (goalSet T (fullGoal (flipState t v))) = 0 := by
      apply minLen_eq_zero_of_not_solvable
      intro hc
      obtain ⟨π, hπ⟩ := hc
      exact hs ⟨π, solves_goalSet_of_subset (erase_subset_flip t v) hπ⟩
    rw [h1, h2]
    simp

/-- **T1: the deletion increment is one-coordinate sensitivity of the distance.**  For a task whose
goal is the total assignment `t`, deleting the goal literal `(v, t v)` leaves the easier of the two
tasks "reach `t`" and "reach `t` with `v` flipped". -/
theorem minLen_erase_goal (T : Task (Fin n)) (t : State (Fin n)) (v : Fin n)
    (h1 : (goalSet T (fullGoal t)).Solvable)
    (h2 : (goalSet T (fullGoal (flipState t v))).Solvable) :
    minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n))))
      = min (minLen (goalSet T (fullGoal t)))
          (minLen (goalSet T (fullGoal (flipState t v)))) := by
  refine le_antisymm ?_ (minLen_erase_goal_le T t v)
  · have ha : minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n))))
        ≤ minLen (goalSet T (fullGoal t)) :=
      minLen_goalSet_le (Finset.erase_subset _ _) h1
    have hb : minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n))))
        ≤ minLen (goalSet T (fullGoal (flipState t v))) :=
      minLen_goalSet_le (erase_subset_flip t v) h2
    exact le_min ha hb

/-- **The increment is the drop in distance under one flip**: with `T` total-goal at `t` and
`λ = (v, t v)`, `L(T) − L(T − λ) = max (0, L(T) − L(T with v flipped))`. -/
theorem increment_eq (T : Task (Fin n)) (t : State (Fin n)) (v : Fin n)
    (h1 : (goalSet T (fullGoal t)).Solvable)
    (h2 : (goalSet T (fullGoal (flipState t v))).Solvable) :
    minLen (goalSet T (fullGoal t)) - minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n))))
      = max 0 (minLen (goalSet T (fullGoal t))
          - minLen (goalSet T (fullGoal (flipState t v)))) := by
  rw [minLen_erase_goal T t v h1 h2]
  omega

/-! ### The total-goal level of the deletion chain is free (addendum 41)

For a task whose goal is the total assignment `t`, some single goal literal can be deleted at cost
at most one: take the variable written by the last action of a shortest plan.  So the deletion
increment `GR C` only has to be proved at **partial** goals. -/

/-- **The total-goal level costs one.**  For a solvable task with total goal `t` and `L > 0` there is
a variable `v` with `L(T) ≤ L(T − (v, t v)) + 1`: take the variable written by the last action of a
shortest plan.  Two facts make it work — the prefix of a shortest plan reaches `t` with `v` flipped,
and the last action is still applicable there, so *every* optimal plan of the reduced task extends
to `T` in at most one step. -/
theorem exists_erase_minLen_le_succ_of_total (T : Task (Fin n)) (t : State (Fin n))
    (hT : T.goal = fullGoal t)
    (hD : 0 < minLen T) :
    ∃ v : Fin n,
      minLen T ≤ minLen (goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n)))) + 1 := by
  have hsol : T.Solvable := by
    by_contra h
    rw [minLen_eq_zero_of_not_solvable h] at hD
    exact absurd hD (lt_irrefl 0)
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hgoalπ : ∀ l ∈ fullGoal t, (run T.init π).Sat l := by
    obtain ⟨_, hg⟩ := hπ
    intro l hl
    rw [← hT] at hl
    exact hg l hl
  have hπend : run T.init π = t := sat_fullGoal.1 hgoalπ
  obtain hnil | ⟨ρ, a, hπeq⟩ := List.eq_nil_or_concat π
  · rw [hnil] at hlen
    simp at hlen
    omega
  · rw [List.concat_eq_append] at hπeq
    subst hπeq
    set w : Fin n := a.eff.var with hw
    obtain ⟨hvρ, hva⟩ := (valid_append T ρ [a] T.init).1 hπ.1
    have hstep : run T.init (ρ ++ [a]) = step (run T.init ρ) a := by
      rw [run_append]; rfl
    have hzend : step (run T.init ρ) a = t := by
      rw [← hstep]; exact hπend
    have hlen' : ρ.length + 1 = minLen T := by
      rw [← hlen]; simp
    -- the prefix agrees with `t` off the last action's variable
    have hzoff : ∀ u : Fin n, u ≠ w → run T.init ρ u = t u := by
      intro u hu
      have h1 : step (run T.init ρ) a u = run T.init ρ u := State.set_other _ _ hu
      rw [← h1, hzend]
    set G : Finset (Lit (Fin n)) := (fullGoal t).erase (⟨w, t w⟩ : Lit (Fin n)) with hG
    -- the prefix satisfies the reduced goal
    have hzG : ∀ l ∈ G, (run T.init ρ).Sat l := by
      intro l hl
      have hlmem : l ∈ fullGoal t := Finset.mem_of_mem_erase hl
      rw [Finset.mem_erase, mem_fullGoal] at hl
      obtain ⟨hne, hmem⟩ := hl
      have hvar : l.var ≠ w := by
        intro hc
        apply hne
        have hv : l.val = t w := by rw [← hc]; exact hmem.symm
        cases l with
        | mk u b => simp_all
      show run T.init ρ l.var = l.val
      rw [hzoff l.var hvar]
      exact hmem
    -- but it is not `t` (else the prefix would be a shorter plan)
    have hzne : run T.init ρ ≠ t := by
      intro hc
      have hsat : ∀ l ∈ fullGoal t, (run T.init ρ).Sat l := by
        rw [sat_fullGoal]; exact hc
      have hsolves : T.Solves ρ := ⟨hvρ, by rw [hT]; exact hsat⟩
      have := minLen_le hsolves
      omega
    have hzflip : run T.init ρ = flipState t w := by
      rcases state_eq_or_flip (t := t) (z := run T.init ρ) (v := w) hzG with h | h
      · exact absurd h hzne
      · exact h
    have hsolG : (goalSet T G).Solvable := ⟨ρ, solves_goalSet_of_sat hvρ hzG⟩
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsolG
    have hσvalid : T.Valid T.init σ := (valid_goalSet T G T.init σ).1 hσ.1
    refine ⟨w, ?_⟩
    change minLen T ≤ minLen (goalSet T G) + 1
    rcases state_eq_or_flip (t := t) (z := run T.init σ) (v := w) hσ.2 with hcase | hcase
    · -- the optimal plan of the reduced task already reaches `t`
      have hsolves : T.Solves σ := ⟨hσvalid, by rw [hT, sat_fullGoal]; exact hcase⟩
      have hmin := minLen_le hsolves
      omega
    · -- it reaches `t` with `w` flipped, where the last action of `π` still applies
      have hzσ : run T.init σ = run T.init ρ := by rw [hcase, hzflip]
      have hvapp : T.Valid (run T.init σ) [a] := by rw [hzσ]; exact hva
      have hrun : run (run T.init σ) [a] = t := by
        rw [hzσ]
        exact hzend
      have hsolves : T.Solves (σ ++ [a]) := by
        refine ⟨(valid_append T σ [a] T.init).2 ⟨hσvalid, hvapp⟩, ?_⟩
        intro l hl
        rw [hT] at hl
        rw [run_append, hrun]
        exact mem_fullGoal.1 hl
      have hmin := minLen_le hsolves
      have hlen2 : (σ ++ [a]).length = σ.length + 1 := by simp
      omega

/-- **In the vocabulary of `restrictTask`**: at a total goal with `L > 0` some goal literal is cheap
— the deletion increment is at most one.  So the deletion-chain hypothesis (`Increment.GRne C`, the
non-empty-goal form of the residual) only has to be verified at *partial* goals. -/
theorem exists_restrictTask_le_succ_of_total (T : Task (Fin n)) (t : State (Fin n))
    (hT : T.goal = fullGoal t) (hD : 0 < minLen T) :
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1 := by
  obtain ⟨v, hv⟩ := exists_erase_minLen_le_succ_of_total T t hT hD
  refine ⟨⟨v, t v⟩, ?_, ?_⟩
  · rw [hT]
    exact mem_fullGoal_self t v
  · have hset : restrictTask T (⟨v, t v⟩ : Lit (Fin n))
        = goalSet T ((fullGoal t).erase (⟨v, t v⟩ : Lit (Fin n))) := by
      unfold restrictTask goalSet
      rw [hT]
    rwa [hset]

end Sens

end Witness

end Strips11

/-! ### Axiom check -/

#print axioms Strips11.Witness.Sens.minLen_goalSet_le
#print axioms Strips11.Witness.Sens.minLen_erase_goal_le
#print axioms Strips11.Witness.Sens.minLen_erase_goal
#print axioms Strips11.Witness.Sens.increment_eq
#print axioms Strips11.Witness.Sens.exists_erase_minLen_le_succ_of_total
#print axioms Strips11.Witness.Sens.exists_restrictTask_le_succ_of_total
