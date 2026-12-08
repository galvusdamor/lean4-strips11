/-
The distance DP over the cube (HANDOFF §48 addendum 38), machine-checked.

For a task `T` and a total target state `z`, `dp T z` is the length of a shortest plan from
`T.init` to `z` (equivalently `minLen (padTask T z)`).  A variable `w` is *legal* at `z` when some
action of `T` can write `w` last and arrive at `z` from `z` with `w` flipped.  Then

  `dp_le_succ_of_legal : dp T z ≤ 1 + dp T (flipAt z w)` for every legal `w`, and
  `exists_legal_of_dp_pos : dp T z > 0` and `(padTask T z)` solvable give a legal `w` attaining
  `dp T z = 1 + dp T (flipAt z w)`.

So `dp` is exactly the least solution of `d(z) = 1 + min {d(z^w) : w legal at z}`, the object on
which the cliff analysis (addendum 38: `GRne C` = no cliffs of height `> Cn`) runs.
-/
import Strips11.NoFlip
import Strips11.TotalGoal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### Flipping one coordinate -/

/-- The state obtained from `z` by flipping the value of `w`. -/
def flipAt (z : State (Fin n)) (w : Fin n) : State (Fin n) := fun v => if v = w then !(z v) else z v

@[simp] theorem flipAt_same (z : State (Fin n)) (w : Fin n) : flipAt z w w = !(z w) := by
  simp [flipAt]

theorem flipAt_other (z : State (Fin n)) {v w : Fin n} (h : v ≠ w) : flipAt z w v = z v := by
  simp [flipAt, h]

theorem flipAt_flipAt (z : State (Fin n)) (w : Fin n) : flipAt (flipAt z w) w = z := by
  funext v
  by_cases h : v = w
  · rw [h, flipAt_same, flipAt_same]
    cases z w <;> rfl
  · rw [flipAt_other _ h, flipAt_other _ h]

/-- Setting a coordinate to the value `z` has there, where `y` agrees with `z` elsewhere, gives
`z`. -/
theorem set_of_eq {z y : State (Fin n)} {w : Fin n} {b : Bool} (h : z w = b)
    (h2 : ∀ v, v ≠ w → y v = z v) : y.set (⟨w, b⟩ : Lit (Fin n)) = z := by
  funext v
  by_cases hv : v = w
  · subst hv
    rw [State.set_same, h]
  · rw [State.set_other _ _ hv, h2 v hv]

/-! ### Distance to a total target -/

/-- The shortest plan length from `T.init` to the total goal at `z`. -/
noncomputable def dp (T : Task (Fin n)) (z : State (Fin n)) : ℕ := minLen (padTask T z)

/-- `w` can be written last, arriving at `z`, with an action of `T`. -/
def Legal (T : Task (Fin n)) (z : State (Fin n)) (w : Fin n) : Prop :=
  ∃ a ∈ T.acts, a.eff.var = w ∧ z w = a.eff.val ∧
    (a.pre.var = a.eff.var → z a.eff.var = !a.pre.val) ∧
    (a.pre.var ≠ a.eff.var → z a.pre.var = a.pre.val)

/-- Validity of `padTask` is validity of the task. -/
theorem valid_padTask {T : Task (Fin n)} {z : State (Fin n)} {π : List (Action (Fin n))}
    (h : (padTask T z).Valid T.init π) : T.Valid T.init π :=
  (Sens.valid_goalSet T (Sens.fullGoal z) T.init π).1 h

/-- A plan of `padTask` reaching `z` solves `padTask`. -/
theorem solves_padTask {T : Task (Fin n)} {z : State (Fin n)} {π : List (Action (Fin n))}
    (hv : T.Valid T.init π) (hx : run T.init π = z) : (padTask T z).Solves π := by
  refine ⟨(Sens.valid_goalSet T (Sens.fullGoal z) T.init π).2 hv, ?_⟩
  show ∀ l ∈ Sens.fullGoal z, (run T.init π).Sat l
  rw [hx]
  exact Sens.sat_fullGoal.2 rfl

/-- **One legal write is one step.**  From `z` with `w` flipped, the action arrives at `z`. -/
theorem legal_step {T : Task (Fin n)} {z : State (Fin n)} {w : Fin n} (h : Legal T z w) :
    ∃ a ∈ T.acts, (flipAt z w).Sat a.pre ∧ step (flipAt z w) a = z := by
  obtain ⟨a, ha, hw, hval, hflip, hcopy⟩ := h
  have haeff : a.eff = (⟨w, a.eff.val⟩ : Lit (Fin n)) := by rw [← hw]
  refine ⟨a, ha, ?_, ?_⟩
  · by_cases hcase : a.pre.var = a.eff.var
    · rw [State.Sat]
      have hzw : z w = !a.pre.val := by rw [← hw]; exact hflip hcase
      rw [hcase, hw, flipAt_same, hzw]
      cases a.pre.val <;> rfl
    · rw [State.Sat]
      have hne : a.pre.var ≠ w := fun hh => hcase (by rw [hh, hw])
      rw [flipAt_other z hne]
      exact hcopy hcase
  · show (flipAt z w).set a.eff = z
    rw [haeff]
    exact set_of_eq hval (fun v hv => flipAt_other z hv)

/-- **The upper half of the recurrence** (with the flip target reachable, which is the case in
every application here). -/
theorem dp_le_succ_of_legal {T : Task (Fin n)} {z : State (Fin n)} {w : Fin n}
    (h : Legal T z w) (hsol : (padTask T (flipAt z w)).Solvable) :
    dp T z ≤ 1 + dp T (flipAt z w) := by
  obtain ⟨a, ha, hpre, hstep⟩ := legal_step h
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  obtain ⟨hv, hx⟩ := (padTask_solves_iff T (flipAt z w) π).1 hπ
  have hvalid : T.Valid T.init (π ++ [a]) :=
    (valid_append_singleton T T.init π a).2 ⟨hv, ha, by rw [hx]; exact hpre⟩
  have hrun : run T.init (π ++ [a]) = z := by
    rw [run_append_singleton, hx]
    exact hstep
  have hsolves : (padTask T z).Solves (π ++ [a]) :=
    (padTask_solves_iff T z (π ++ [a])).2 ⟨hvalid, hrun⟩
  have h1 : minLen (padTask T z) ≤ (π ++ [a]).length := minLen_le hsolves
  have h2 : (π ++ [a]).length = minLen (padTask T (flipAt z w)) + 1 := by
    rw [List.length_append, List.length_singleton, hlen]
  show minLen (padTask T z) ≤ 1 + minLen (padTask T (flipAt z w))
  calc minLen (padTask T z) ≤ (π ++ [a]).length := h1
    _ = minLen (padTask T (flipAt z w)) + 1 := h2
    _ = 1 + minLen (padTask T (flipAt z w)) := Nat.add_comm _ _

/-- **The lower half: a legal step attains the distance.** -/
theorem exists_legal_of_dp_pos {T : Task (Fin n)} {z : State (Fin n)}
    (hsol : (padTask T z).Solvable) (hpos : 0 < dp T z) :
    ∃ w : Fin n, Legal T z w ∧ dp T z = 1 + dp T (flipAt z w) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  obtain ⟨σ, a, hπ'⟩ : ∃ σ a, π = σ ++ [a] := by
    rcases List.eq_nil_or_concat π with h | ⟨σ, a, h⟩
    · rw [h] at hlen
      simp only [List.length_nil] at hlen
      unfold dp at hpos
      omega
    · exact ⟨σ, a, by rw [h, List.concat_eq_append]⟩
  subst hπ'
  obtain ⟨hv, hx⟩ := (padTask_solves_iff T z (σ ++ [a])).1 hπ
  obtain ⟨hvσ, ha, hpre⟩ := (valid_append_singleton T T.init σ a).1 hv
  have hlast : step (run T.init σ) a = z := by
    rw [run_append_singleton] at hx
    exact hx
  have hstepform : step (run T.init σ) a = (run T.init σ).set a.eff := rfl
  have hzw : z a.eff.var = a.eff.val := by
    rw [hstepform] at hlast
    rw [← hlast, State.set_same]
  have hoff : ∀ u, u ≠ a.eff.var → (run T.init σ) u = z u := by
    intro u hu
    rw [hstepform] at hlast
    rw [← hlast, State.set_other _ _ hu]
  -- the state before the last step is `z` with `a.eff.var` flipped
  have hkey : run T.init σ = flipAt z a.eff.var := by
    funext u
    by_cases hu : u = a.eff.var
    · rw [hu, flipAt_same, hzw]
      have hne : (run T.init σ) a.eff.var ≠ a.eff.val := by
        intro hh
        have hfix : step (run T.init σ) a = run T.init σ := by
          rw [hstepform]
          exact State.set_eq_self hh
        have hlast' : run T.init σ = z := by rw [← hlast]; exact hfix.symm
        have hsolves : (padTask T z).Solves σ := solves_padTask hvσ hlast'
        have h1' : minLen (padTask T z) ≤ σ.length := minLen_le hsolves
        have h2' : (σ ++ [a]).length = σ.length + 1 := by simp
        unfold dp at hpos
        omega
      cases hb : a.eff.val <;> simp_all
    · rw [flipAt_other _ hu]
      exact hoff u hu
  have hlegal : Legal T z a.eff.var := by
    refine ⟨a, ha, rfl, hzw, ?_, ?_⟩
    · intro hcase
      have hpre' : State.Sat (flipAt z a.eff.var) a.pre := by rw [← hkey]; exact hpre
      rw [State.Sat, hcase, flipAt_same, hzw] at hpre'
      rw [hzw]
      cases hb : a.eff.val
      · rw [hb] at hpre'
        rw [← hpre']
        rfl
      · rw [hb] at hpre'
        rw [← hpre']
        rfl
    · intro hcase
      have hpre' : State.Sat (flipAt z a.eff.var) a.pre := by rw [← hkey]; exact hpre
      rw [State.Sat, flipAt_other _ hcase] at hpre'
      exact hpre'
  refine ⟨a.eff.var, hlegal, ?_⟩
  have hsolflip : (padTask T (flipAt z a.eff.var)).Solvable :=
    ⟨σ, solves_padTask hvσ hkey⟩
  have hle := dp_le_succ_of_legal hlegal hsolflip
  have hge : 1 + dp T (flipAt z a.eff.var) ≤ dp T z := by
    have hsolves : (padTask T (flipAt z a.eff.var)).Solves σ := solves_padTask hvσ hkey
    have h1 : minLen (padTask T (flipAt z a.eff.var)) ≤ σ.length := minLen_le hsolves
    have h2 : (σ ++ [a]).length = σ.length + 1 := by simp
    show 1 + minLen (padTask T (flipAt z a.eff.var)) ≤ minLen (padTask T z)
    omega
  omega

end Witness

end Strips11
