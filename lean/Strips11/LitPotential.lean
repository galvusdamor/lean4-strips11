/-
**A literal potential bounds plan length from below.**  A **literal potential** `ρ : Lit → ℕ` that vanishes on the literals
true initially and grows by at most one along actions (`ρ a.eff ≤ ρ a.pre + 1`) bounds plan
length from below, `ρ l ≤ |π|` for every literal `l` satisfied at the end of a valid plan `π`.
This is the exact mirror of the state rank `IsRank` (which gives upper bounds).  It is the
dual of the tree's state-potential method and of `RelocPot`: `IsRank` bounds plans above,
`ρ` bounds them below; `Psi` below is the state-level quantity that grows by at most one per
step, exactly the negation of the decreasing potential used for upper bounds.

No `sorry`; standard axioms only.
-/
import Strips11.SingleGoal

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### A literal potential bounds plan length from below -/

/-- The largest `ρ`-value of a literal true at `s`. -/
noncomputable def psi (ρ : Lit (Fin n) → ℕ) (s : State (Fin n)) : ℕ :=
  Finset.univ.sup (fun v : Fin n => ρ (⟨v, s v⟩ : Lit (Fin n)))

theorem le_psi (ρ : Lit (Fin n) → ℕ) {s : State (Fin n)} {l : Lit (Fin n)}
    (h : s.Sat l) : ρ l ≤ psi ρ s := by
  have hl : (⟨l.var, s l.var⟩ : Lit (Fin n)) = l := by
    obtain ⟨v, b⟩ := l
    simp only [State.Sat] at h
    simp only [h]
  calc ρ l = ρ (⟨l.var, s l.var⟩ : Lit (Fin n)) := by rw [hl]
    _ ≤ psi ρ s := Finset.le_sup (f := fun v : Fin n => ρ (⟨v, s v⟩ : Lit (Fin n)))
        (Finset.mem_univ l.var)

theorem psi_init (ρ : Lit (Fin n) → ℕ) (s : State (Fin n))
    (h : ∀ l : Lit (Fin n), s.Sat l → ρ l = 0) : psi ρ s = 0 := by
  apply Nat.le_zero.1
  apply Finset.sup_le
  intro v _
  exact Nat.le_of_eq (h _ (by simp [State.Sat]))

/-- The potential grows by at most one per step. -/
theorem psi_step (ρ : Lit (Fin n) → ℕ) (T : Task (Fin n))
    (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) {a : Action (Fin n)}
    (ha : a ∈ T.acts) {s : State (Fin n)} (hp : s.Sat a.pre) :
    psi ρ (step s a) ≤ psi ρ s + 1 := by
  have hpre : ρ a.pre ≤ psi ρ s := le_psi ρ hp
  have hkey : ρ a.eff ≤ psi ρ s + 1 :=
    le_trans (hstep a ha) (Nat.add_le_add_right hpre 1)
  apply Finset.sup_le
  intro v _
  show ρ (⟨v, (step s a) v⟩ : Lit (Fin n)) ≤ psi ρ s + 1
  by_cases hv : v = a.eff.var
  · subst hv
    have heq : (⟨a.eff.var, (step s a) a.eff.var⟩ : Lit (Fin n)) = a.eff := by
      simp only [step, State.set_same]
    rw [heq]
    exact hkey
  · have h2 : (step s a) v = s v := by
      simp only [step]
      exact State.set_other s a.eff hv
    rw [h2]
    exact le_trans (Finset.le_sup (f := fun w : Fin n => ρ (⟨w, s w⟩ : Lit (Fin n)))
      (Finset.mem_univ v)) (Nat.le_succ _)

/-- The potential of the running state grows by at most one per step. -/
theorem psi_run_le (ρ : Lit (Fin n) → ℕ) (T : Task (Fin n))
    (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π →
      psi ρ (run s π) ≤ psi ρ s + π.length := by
  intro s π
  induction π generalizing s with
  | nil => intro _; exact Nat.le_refl _
  | cons a t ih =>
    intro hv
    obtain ⟨ha, hp, hv'⟩ := hv
    have h1 : psi ρ (run (step s a) t) ≤ psi ρ (step s a) + t.length := ih hv'
    have h2 : psi ρ (step s a) ≤ psi ρ s + 1 := psi_step ρ T hstep ha hp
    simp only [run, List.length_cons]
    omega

/-- **The literal-potential lower bound.**  A literal potential that vanishes on the literals
true initially and grows by at most one along every action bounds from below every plan ending
with `l` by `ρ l`.  The mirror image of `IsRank`, which gives upper bounds. -/
theorem litPotential_le_length (ρ : Lit (Fin n) → ℕ) (T : Task (Fin n))
    (hinit : ∀ l : Lit (Fin n), T.init.Sat l → ρ l = 0)
    (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) :
    ∀ (π : List (Action (Fin n))), T.Valid T.init π →
      ∀ l : Lit (Fin n), (run T.init π).Sat l → ρ l ≤ π.length := by
  intro π hv l hl
  have h1 : ρ l ≤ psi ρ (run T.init π) := le_psi ρ hl
  have h2 : psi ρ (run T.init π) ≤ psi ρ T.init + π.length := psi_run_le ρ T hstep hv
  have h3 : psi ρ T.init = 0 := psi_init ρ T.init hinit
  omega


end Witness

end Strips11
