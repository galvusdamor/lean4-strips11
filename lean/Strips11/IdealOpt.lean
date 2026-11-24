/-
IDEAL OPTIMALITY.

For a valid plan `π` and an ideal `I` of `π` (downward closed under `Dep`), the plan `πI` keeping
exactly the steps of `I` is valid, the plan `πR` keeping the other steps is valid from `run πI`, and
`run (run s πI) πR = run s π`.  Hence in a shortest plan `π`, `πI` is a shortest plan reaching the
state `run πI`: every plan `σ` reaching that state has `πI.length ≤ σ.length`.
-/
import Strips11.IdealDelete

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify
open Strips11.PairAlt
open Strips11.WindowParity
open Strips11.IdealDelete

namespace IdealOpt

variable {n : ℕ}

section Defs

variable (π : List (Action (Fin n))) (I : Fin π.length → Prop)

/-- Indices deleted to obtain the projection onto `I`. -/
def delC (k : ℕ) : Prop := ∃ h : k < π.length, ¬ I ⟨k, h⟩

/-- Indices of `I`. -/
def delI (k : ℕ) : Prop := ∃ h : k < π.length, I ⟨k, h⟩

/-- The steps of `I`, in order. -/
noncomputable def projI : List (Action (Fin n)) := delIdx (delC π I) 0 π

/-- The steps outside `I`, in order. -/
noncomputable def projR : List (Action (Fin n)) := delIdx (delI π I) 0 π

end Defs

variable {π : List (Action (Fin n))} {I : Fin π.length → Prop}

theorem mem_delIdx (p : ℕ → Prop) :
    ∀ (L : List (Action (Fin n))) (k : ℕ), L = π.drop k → ∀ b ∈ delIdx p k L,
      ∃ (i : ℕ) (h : i < π.length), k ≤ i ∧ ¬ p i ∧ b = π[i] := by
  intro L
  induction L with
  | nil => intro k _ b hb; simp [delIdx] at hb
  | cons a t ih =>
      intro k hL b hb
      have hk : π[k]? = some a := by
        have := congrArg (fun l => l[0]?) hL
        simpa [List.getElem?_drop] using this.symm
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have ht : t = π.drop (k + 1) := by
        have := congrArg List.tail hL
        simpa [List.tail_drop] using this
      by_cases hd : p k
      · have e : delIdx p k (π[k] :: t) = delIdx p (k + 1) t := by simp [delIdx, hd]
        rw [e] at hb
        obtain ⟨i, h, h1, h2, h3⟩ := ih (k + 1) ht b hb
        exact ⟨i, h, by omega, h2, h3⟩
      · have e : delIdx p k (π[k] :: t) = π[k] :: delIdx p (k + 1) t := by simp [delIdx, hd]
        rw [e] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨k, hlt, le_refl _, hd, rfl⟩
        · obtain ⟨i, h, h1, h2, h3⟩ := ih (k + 1) ht b hb
          exact ⟨i, h, by omega, h2, h3⟩

theorem run_noWrite (X : State (Fin n)) (y : Fin n) :
    ∀ J : List (Action (Fin n)), (∀ b ∈ J, y ≠ b.eff.var) → run X J y = X y := by
  intro J
  induction J generalizing X with
  | nil => intro _; rfl
  | cons b t ih =>
      intro h
      show run (step X b) t y = X y
      rw [ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc)), step_other X b (h b (List.mem_cons_self))]

theorem step_comm (X : State (Fin n)) (a b : Action (Fin n)) (h : a.eff.var ≠ b.eff.var) :
    step (step X a) b = step (step X b) a := by
  funext y
  simp only [step, State.set]
  by_cases h1 : y = b.eff.var <;> by_cases h2 : y = a.eff.var
  · exact absurd (h2.symm.trans h1) h
  · simp [h1, h2]; intro hh; exact absurd hh.symm h
  · simp [h1, h2]; intro hh; exact absurd hh h
  · simp [h1, h2]

theorem run_step_comm (a : Action (Fin n)) :
    ∀ (J : List (Action (Fin n))) (X : State (Fin n)), (∀ b ∈ J, a.eff.var ≠ b.eff.var) →
      run (step X a) J = step (run X J) a := by
  intro J
  induction J with
  | nil => intro X _; rfl
  | cons b t ih =>
      intro X h
      show run (step (step X a) b) t = step (run (step X b) t) a
      rw [step_comm X a b (h b List.mem_cons_self)]
      exact ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem indep (hI : IsIdeal π I) {j i : Fin π.length} (hj : ¬ I j) (hi : I i) (hlt : j < i) :
    wvar π j ≠ wvar π i ∧ wvar π j ≠ rvar π i ∧ rvar π j ≠ wvar π i :=
  ⟨fun h => hj (hI i j ⟨hlt, Or.inl h⟩ hi), fun h => hj (hI i j ⟨hlt, Or.inr (Or.inl h)⟩ hi),
    fun h => hj (hI i j ⟨hlt, Or.inr (Or.inr h)⟩ hi)⟩

/-- Steps of `I` after a non-`I` step `k` neither write what `k` reads or writes. -/
theorem kept_indep (hI : IsIdeal π I) {k : ℕ} (hlt : k < π.length) (hnI : ¬ I ⟨k, hlt⟩) :
    ∀ b ∈ delIdx (delC π I) k (π.drop k),
      rvar π ⟨k, hlt⟩ ≠ b.eff.var ∧ wvar π ⟨k, hlt⟩ ≠ b.eff.var := by
  intro b hb
  obtain ⟨i, h, hki, hnd, rfl⟩ := mem_delIdx (delC π I) _ k rfl b hb
  have hi : I ⟨i, h⟩ := by
    by_contra h'; exact hnd ⟨h, h'⟩
  have hne : k ≠ i := by
    rintro rfl; exact hnI hi
  have hlt' : (⟨k, hlt⟩ : Fin π.length) < ⟨i, h⟩ := by
    show k < i; omega
  obtain ⟨h1, _, h3⟩ := indep hI hnI hi hlt'
  exact ⟨h3, h1⟩

/-- **Projection validity.** -/
theorem projI_valid {T : Task (Fin n)} (hI : IsIdeal π I) (hv : T.Valid T.init π) :
    T.Valid T.init (projI π I) := by
  let P : ℕ → State (Fin n) → State (Fin n) → Prop := fun k X Y =>
    ∀ y, (∃ i : Fin π.length, I i ∧ k ≤ i.1 ∧ (wvar π i = y ∨ rvar π i = y)) → Y y = X y
  have H1 : ∀ k a, π[k]? = some a → ¬ delC π I k → a ∈ T.acts → ∀ X Y, P k X Y → X.Sat a.pre →
      Y.Sat a.pre ∧ P (k + 1) (step X a) (step Y a) := by
    intro k a hk hnd _ X Y hY hsat
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have hIk : I ⟨k, hlt⟩ := by
      by_contra h; exact hnd ⟨hlt, h⟩
    refine ⟨(hY (rvar π ⟨k, hlt⟩) ⟨⟨k, hlt⟩, hIk, le_refl _, Or.inr rfl⟩).trans hsat, ?_⟩
    intro y ⟨i, hi, hki, hy⟩
    by_cases hyw : y = wvar π ⟨k, hlt⟩
    · subst hyw
      exact (step_at_eff Y _).trans (step_at_eff X _).symm
    · rw [step_other Y _ hyw, step_other X _ hyw]
      exact hY y ⟨i, hi, by omega, hy⟩
  have H2 : ∀ k a, π[k]? = some a → delC π I k → ∀ X Y, P k X Y →
      P (k + 1) (step X a) Y := by
    intro k a hk hd X Y hY
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨_, hnI⟩ := hd
    intro y ⟨i, hi, hki, hy⟩
    have hlt' : (⟨k, hlt⟩ : Fin π.length) < i := by
      show k < i.1; omega
    obtain ⟨h1, h2, _⟩ := indep hI hnI hi hlt'
    have hyw : y ≠ wvar π ⟨k, hlt⟩ := by
      rintro rfl
      rcases hy with h | h
      · exact h1 h.symm
      · exact h2 h.symm
    rw [step_other X _ hyw]
    exact hY y ⟨i, hi, by omega, hy⟩
  exact (valid_delIdx (T := T) π (delC π I) P H1 H2 π 0 T.init T.init (by simp)
    (fun y _ => rfl) hv).1

/-- **Suffix validity.** -/
theorem projR_valid {T : Task (Fin n)} (hI : IsIdeal π I) (hv : T.Valid T.init π) :
    T.Valid (run T.init (projI π I)) (projR π I) ∧
      run (run T.init (projI π I)) (projR π I) = run T.init π := by
  let P : ℕ → State (Fin n) → State (Fin n) → Prop := fun k X Y =>
    Y = run X (delIdx (delC π I) k (π.drop k))
  have H1 : ∀ k a, π[k]? = some a → ¬ delI π I k → a ∈ T.acts → ∀ X Y, P k X Y → X.Sat a.pre →
      Y.Sat a.pre ∧ P (k + 1) (step X a) (step Y a) := by
    intro k a hk hnd _ X Y hY hsat
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have hnI : ¬ I ⟨k, hlt⟩ := fun h => hnd ⟨hlt, h⟩
    have hdk : delC π I k := ⟨hlt, hnI⟩
    have e : delIdx (delC π I) k (π.drop k) = delIdx (delC π I) (k + 1) (π.drop (k + 1)) := by
      rw [List.drop_eq_getElem_cons hlt]; simp [delIdx, hdk]
    have hind := kept_indep hI hlt hnI
    refine ⟨?_, ?_⟩
    · have := run_noWrite X (rvar π ⟨k, hlt⟩) _ (fun b hb => (hind b hb).1)
      show Y (rvar π ⟨k, hlt⟩) = _
      rw [hY, this]; exact hsat
    · show step Y _ = run (step X _) (delIdx (delC π I) (k + 1) (π.drop (k + 1)))
      rw [← e, hY, run_step_comm _ _ _ (fun b hb => (hind b hb).2)]
  have H2 : ∀ k a, π[k]? = some a → delI π I k → ∀ X Y, P k X Y →
      P (k + 1) (step X a) Y := by
    intro k a hk hd X Y hY
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨_, hI'⟩ := hd
    have hdk : ¬ delC π I k := fun ⟨_, h⟩ => h hI'
    show Y = run (step X _) _
    rw [hY, List.drop_eq_getElem_cons hlt]
    simp [delIdx, hdk, run]
  obtain ⟨h1, h2⟩ := valid_delIdx (T := T) π (delI π I) P H1 H2 π 0 T.init
    (run T.init (projI π I)) (by simp) (by
      show _ = run T.init (delIdx (delC π I) 0 (π.drop 0))
      rw [List.drop_zero]; rfl) hv
  refine ⟨h1, ?_⟩
  have h2' : run (run T.init (projI π I)) (projR π I) =
      run (run T.init π) (delIdx (delC π I) (0 + π.length) (π.drop (0 + π.length))) := h2
  rw [h2']
  simp [delIdx, run]

theorem delIdx_length_add (p q : ℕ → Prop) :
    ∀ (L : List (Action (Fin n))) (k : ℕ), (∀ m < L.length, q (k + m) ↔ ¬ p (k + m)) →
      (delIdx p k L).length + (delIdx q k L).length = L.length := by
  intro L
  induction L with
  | nil => intro k _; simp [delIdx]
  | cons a t ih =>
      intro k h
      have h0 := h 0 (by simp)
      have h' := ih (k + 1) (fun m hm => by
        have := h (m + 1) (by simp; omega)
        rwa [show k + (m + 1) = k + 1 + m by omega] at this)
      by_cases hp : p k
      · have hq : ¬ q k := fun hq => (h0.mp (by simpa using hq)) (by simpa using hp)
        simp only [delIdx, if_pos hp, if_neg hq, List.length_cons]; omega
      · have hq : q k := by simpa using h0.mpr (by simpa using hp)
        simp only [delIdx, if_neg hp, if_pos hq, List.length_cons]; omega

theorem projI_length_add : (projI π I).length + (projR π I).length = π.length := by
  refine delIdx_length_add _ _ π 0 (fun m hm => ?_)
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨_, hI⟩ ⟨_, hI'⟩; exact hI' hI
  · intro h
    exact ⟨hm, by_contra fun hn => h ⟨hm, hn⟩⟩

/-- **Ideal optimality.**  In a shortest plan `π`, the projection `πI` onto an ideal `I` is a
shortest plan reaching `run πI`. -/
theorem ideal_opt {T : Task (Fin n)} {π : List (Action (Fin n))} {I : Fin π.length → Prop}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (hI : IsIdeal π I) :
    ∀ σ, T.Valid T.init σ → run T.init σ = run T.init (projI π I) →
      (projI π I).length ≤ σ.length := by
  intro σ hσ hrun
  obtain ⟨hv, hr⟩ := projR_valid hI hsol.1
  have hsol' : T.Solves (σ ++ projR π I) := by
    refine ⟨(Bounds.valid_append T _ _ _).2 ⟨hσ, by rw [hrun]; exact hv⟩, fun l hl => ?_⟩
    rw [Bounds.run_append, hrun, hr]
    exact hsol.2 l hl
  have := Witness.minLen_le hsol'
  have h2 := projI_length_add (π := π) (I := I)
  simp only [List.length_append] at this
  omega

/-- Corollary: the projection is valid and the lengths add up. -/
theorem ideal_opt_cor {T : Task (Fin n)} {π : List (Action (Fin n))} {I : Fin π.length → Prop}
    (hsol : T.Solves π) (hI : IsIdeal π I) :
    T.Valid T.init (projI π I) ∧ (projI π I).length + (projR π I).length = π.length :=
  ⟨projI_valid hI hsol.1, projI_length_add⟩

end IdealOpt

end Strips11
