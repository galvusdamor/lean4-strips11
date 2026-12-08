import Strips11.DelFirst

namespace Strips11
namespace M4Audit
namespace Boundary

open M7Profile

variable {eps : Fin 1 → Bool} {T : Task (Fin 1)}

theorem nxt_fin_one (u : Fin 1) : M4Chip.nxt u = u := by
  apply Fin.ext
  show (u.val + 1) % 1 = u.val
  have := u.isLt
  omega

/-- On one variable every step of an all-bijective track is a toggle. -/
theorem eff_val_step {eps : Fin 1 → Bool} {T : Task (Fin 1)} (hB : M4Chip.BijLicence eps T)
    {s : State (Fin 1)} {a : Action (Fin 1)} (ha : a ∈ T.acts) (hpre : s.Sat a.pre) :
    (step s a) 0 = if eps 0 then !(s 0) else s 0 := by
  obtain ⟨h1, h2⟩ := hB.2 a ha
  have hpre' : s a.pre.var = a.pre.val := hpre
  have hv : a.pre.var = 0 := Subsingleton.elim _ _
  have he : a.eff.var = 0 := by rw [h1, nxt_fin_one]; exact Subsingleton.elim _ _
  have hstep : (step s a) 0 = a.eff.val := by
    show (s.set a.eff) 0 = a.eff.val
    rw [← he]
    exact State.set_same s a.eff
  have hs0 : s 0 = a.pre.val := by rw [← hv]; exact hpre'
  rw [hstep, h2, hs0, hv]
  cases eps 0 <;> cases a.pre.val <;> rfl

/-- The run value is the initial value or its negation, and a negation forces `eps 0 = true`. -/
theorem run_val {eps : Fin 1 → Bool} {T : Task (Fin 1)} (hB : M4Chip.BijLicence eps T) :
    ∀ (s : State (Fin 1)) (π : List (Action (Fin 1))), T.Valid s π →
      (run s π) 0 = s 0 ∨ ((run s π) 0 = !(s 0) ∧ eps 0 = true) := by
  intro s π
  induction π generalizing s with
  | nil => intro _; exact Or.inl rfl
  | cons a t ih =>
      intro hv
      obtain ⟨ha, hpre, hrest⟩ := hv
      have hstep := eff_val_step hB ha hpre
      have hrec := ih (s := step s a) hrest
      show (run (step s a) t) 0 = s 0 ∨ ((run (step s a) t) 0 = !(s 0) ∧ eps 0 = true)
      rcases hrec with h | ⟨h, heps⟩
      · rw [h, hstep]
        by_cases he : eps 0
        · exact Or.inr ⟨if_pos he, he⟩
        · exact Or.inl (if_neg he)
      · refine Or.inl ?_
        rw [h, hstep, if_pos heps]
        cases s 0 <;> rfl

/-- **`minLen ≤ 1` on one variable** — the `n ≤ 1` boundary of `minLen_le_of_bij`. -/
theorem minLen_le_one {eps : Fin 1 → Bool} {T : Task (Fin 1)} (hB : M4Chip.BijLicence eps T)
    (hsol : T.Solvable) : Witness.minLen T ≤ 1 := by
  obtain ⟨π, hval, hgoal⟩ := hsol
  by_cases hinit : ∀ l ∈ T.goal, T.init.Sat l
  · have hs : T.Solves [] := ⟨trivial, fun l hl => hinit l hl⟩
    have h0 : Witness.minLen T ≤ 0 := by simpa using Witness.minLen_le hs
    omega
  · push Not at hinit
    obtain ⟨l, hl, hlne⟩ := hinit
    have hvar : l.var = 0 := Subsingleton.elim _ _
    have hrunl : (run T.init π) 0 = l.val := by
      have h2 : (run T.init π) l.var = l.val := hgoal l hl
      rwa [hvar] at h2
    have hne : l.val ≠ T.init 0 := by
      intro h
      apply hlne
      show T.init l.var = l.val
      rw [hvar, h]
    -- the goal literal seen at variable 0
    have hl0 : (⟨(0 : Fin 1), l.val⟩ : Lit (Fin 1)) ∈ T.goal := by
      have hleq : (⟨l.var, l.val⟩ : Lit (Fin 1)) = ⟨(0 : Fin 1), l.val⟩ := by rw [hvar]
      exact hleq ▸ hl
    rcases run_val hB T.init π hval with h | ⟨h, he⟩
    · exact absurd (hrunl.symm.trans h) hne
    · -- the value changed, so `eps 0 = true` and the flip action is in the task
      have heps : eps 0 = true := he
      have hflip : (⟨⟨(0 : Fin 1), T.init 0⟩, ⟨(0 : Fin 1), !(T.init 0)⟩⟩ : Action (Fin 1)) ∈ T.acts := by
        have hh := hB.1 (0 : Fin 1) (T.init 0)
        rw [nxt_fin_one, heps, Bool.xor_true] at hh
        simpa using hh
      have hsolves : T.Solves [⟨⟨(0 : Fin 1), T.init 0⟩, ⟨(0 : Fin 1), !(T.init 0)⟩⟩] := by
        refine ⟨⟨hflip, ?_, trivial⟩, ?_⟩
        · exact rfl
        · intro l' hl'
          show (step T.init ⟨⟨(0 : Fin 1), T.init 0⟩, ⟨(0 : Fin 1), !(T.init 0)⟩⟩) l'.var = l'.val
          have hv' : l'.var = 0 := Subsingleton.elim _ _
          have hl0' : (⟨(0 : Fin 1), l'.val⟩ : Lit (Fin 1)) ∈ T.goal := by
            have hleq : (⟨l'.var, l'.val⟩ : Lit (Fin 1)) = ⟨(0 : Fin 1), l'.val⟩ := by rw [hv']
            exact hleq ▸ hl'
          have hcons : l'.val = l.val := Task.goal_consistent hgoal 0 l'.val l.val hl0' hl0
          have hstepv : (step T.init ⟨⟨(0 : Fin 1), T.init 0⟩, ⟨(0 : Fin 1), !(T.init 0)⟩⟩) (0 : Fin 1)
              = !(T.init 0) := by
            show (T.init.set ⟨(0 : Fin 1), !(T.init 0)⟩) 0 = !(T.init 0)
            exact State.set_same _ _
          rw [hv', hstepv, hcons, ← hrunl]
          exact h.symm
      have hfin := Witness.minLen_le hsolves
      simpa using hfin


/-- `minLen = 0` when there are no variables (the goal is empty). -/
theorem minLen_le_zero {T : Task (Fin 0)} (hsol : T.Solvable) : Witness.minLen T ≤ 0 := by
  have hs : T.Solves [] := by
    refine ⟨trivial, ?_⟩
    intro l hl
    exact Fin.elim0 l.var
  have h := Witness.minLen_le hs
  simpa using h

/-- **`minLen_le_of_bij` FOR EVERY `n`** — the `2 ≤ n` hypothesis is removable; the cases `n = 0`
and `n = 1` are handled separately (`minLen_le_zero`, `minLen_le_one`). -/
theorem minLen_le_of_bij_all {n : ℕ} {T : Task (Fin n)} {eps : Fin n → Bool}
    (hT : M8Ring.ClosedTrack T) (hB : M4Chip.BijLicence eps T) (hsol : T.Solvable) :
    Witness.minLen T ≤ n * (n + 1) / 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · have h0 := minLen_le_zero (T := T) hsol
      simpa using h0
    · have h1 := minLen_le_one (T := T) hB hsol
      simpa using h1
  · exact M4Del.minLen_le_of_bij h hT hB hsol

end Boundary
end M4Audit
end Strips11

#print axioms Strips11.M4Audit.Boundary.minLen_le_one
#print axioms Strips11.M4Audit.Boundary.minLen_le_zero
#print axioms Strips11.M4Audit.Boundary.minLen_le_of_bij_all
#print axioms Strips11.M4Audit.Boundary.eff_val_step
#print axioms Strips11.M4Audit.Boundary.run_val
