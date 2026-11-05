/-
The relocation calculus, global form: the number of steps of a shortest plan exceeds its number of
relocations by at most the number of variables.

This closes the counting argument of `Strips11/Reloc.lean`: summing the per-variable balance
`writes_le_reloc_read` over all variables and double counting.
-/
import Strips11.Reloc

namespace Strips11

variable {n : ℕ}

/-- **Double counting over variables.**  Every step writes exactly one variable. -/
theorem sum_countP_writesB (l : List (Action (Fin n))) :
    (∑ v : Fin n, l.countP (writesB v)) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hterm : ∀ v : Fin n, (a :: t).countP (writesB v)
        = t.countP (writesB v) + (if a.eff.var = v then 1 else 0) := by
      intro v
      rw [List.countP_cons]
      by_cases h : writesB v a = true
      · rw [if_pos h, if_pos (writesB_eq.mp h)]
      · rw [if_neg h, if_neg (fun hh => h (writesB_eq.mpr hh))]
    have hone : (∑ v : Fin n, (if a.eff.var = v then (1:ℕ) else 0)) = 1 := by
      rw [Finset.sum_eq_single a.eff.var]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (fun hh => hb hh.symm)]
      · intro hh
        exact absurd (Finset.mem_univ a.eff.var) hh
    calc (∑ v : Fin n, (a :: t).countP (writesB v))
        = ∑ v : Fin n, (t.countP (writesB v) + (if a.eff.var = v then 1 else 0)) :=
          Finset.sum_congr rfl (fun v _ => hterm v)
      _ = (∑ v : Fin n, t.countP (writesB v))
            + ∑ v : Fin n, (if a.eff.var = v then 1 else 0) := Finset.sum_add_distrib
      _ = t.length + 1 := by rw [ih, hone]
      _ = (a :: t).length := by simp

/-- **Double counting over variables, relocations.**  Every relocation reads exactly one variable. -/
theorem sum_countP_relocReadB (l : List (Action (Fin n))) :
    (∑ v : Fin n, l.countP (relocReadB v)) = relocCount l := by
  induction l with
  | nil => simp [relocCount]
  | cons a t ih =>
    have hterm : ∀ v : Fin n, (a :: t).countP (relocReadB v)
        = t.countP (relocReadB v)
          + (if a.pre.var = v ∧ a.eff.var ≠ v then 1 else 0) := by
      intro v
      rw [List.countP_cons]
      by_cases h : relocReadB v a = true
      · rw [if_pos h, if_pos (relocReadB_eq.mp h)]
      · rw [if_neg h, if_neg (fun hh => h (relocReadB_eq.mpr hh))]
    have hstep : (∑ v : Fin n, (if a.pre.var = v ∧ a.eff.var ≠ v then (1:ℕ) else 0))
        = (if isRelocB a = true then 1 else 0) := by
      by_cases hne : a.pre.var ≠ a.eff.var
      · rw [Finset.sum_eq_single a.pre.var]
        · rw [if_pos ⟨rfl, Ne.symm hne⟩, if_pos ((isRelocB_eq a).mpr hne)]
        · intro b _ hb
          rw [if_neg]
          rintro ⟨h1, -⟩
          exact hb h1.symm
        · intro hh
          exact absurd (Finset.mem_univ a.pre.var) hh
      · rw [if_neg (fun hh => hne ((isRelocB_eq a).mp hh))]
        refine Finset.sum_eq_zero (fun b _ => ?_)
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hne (by rw [h1]; intro hh; exact h2 hh.symm)
    calc (∑ v : Fin n, (a :: t).countP (relocReadB v))
        = ∑ v : Fin n, (t.countP (relocReadB v)
            + (if a.pre.var = v ∧ a.eff.var ≠ v then 1 else 0)) :=
          Finset.sum_congr rfl (fun v _ => hterm v)
      _ = (∑ v : Fin n, t.countP (relocReadB v))
            + ∑ v : Fin n, (if a.pre.var = v ∧ a.eff.var ≠ v then 1 else 0) :=
          Finset.sum_add_distrib
      _ = relocCount t + (if isRelocB a = true then 1 else 0) := by rw [ih, hstep]
      _ = relocCount (a :: t) := by
        unfold relocCount
        rw [List.countP_cons]

/-- **The relocation calculus.**  For a plan that is shortest among those with at most `R`
relocations and free of no-op steps: length ≤ relocations + number of variables. -/
theorem length_le_relocCount_add (T : Task (Fin n)) {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π) :
    π.length ≤ relocCount π + n := by
  have hstep : ∀ v : Fin n, (π.filter (writesB v)).length
      ≤ (π.filter (relocReadB v)).length + 1 := fun v =>
    writes_le_reloc_read hsol hR hmin hnoop v
  have hsum : (∑ v : Fin n, (π.filter (writesB v)).length)
      ≤ ∑ v : Fin n, ((π.filter (relocReadB v)).length + 1) :=
    Finset.sum_le_sum (fun v _ => hstep v)
  have hw : (∑ v : Fin n, (π.filter (writesB v)).length) = π.length := by
    have : ∀ v : Fin n, (π.filter (writesB v)).length = π.countP (writesB v) :=
      fun v => (List.countP_eq_length_filter).symm
    simp only [this]
    exact sum_countP_writesB π
  have hr : (∑ v : Fin n, (π.filter (relocReadB v)).length) = relocCount π := by
    have : ∀ v : Fin n, (π.filter (relocReadB v)).length = π.countP (relocReadB v) :=
      fun v => (List.countP_eq_length_filter).symm
    simp only [this]
    exact sum_countP_relocReadB π
  have hcard : (∑ _v : Fin n, (1:ℕ)) = n := by simp
  rw [Finset.sum_add_distrib, hr, hcard] at hsum
  omega

/-- If some solving plan uses at most `R` relocations, some solving plan has length ≤ `R + n`. -/
theorem exists_solve_length_le (T : Task (Fin n)) (R : ℕ)
    (h : ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ R) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ R + n := by
  obtain ⟨π, hsol, hR, hmin, hnoop⟩ := exists_min_noOpFree T R h
  exact ⟨π, hsol, le_trans (length_le_relocCount_add T hsol hR hmin hnoop) (by omega)⟩

end Strips11
