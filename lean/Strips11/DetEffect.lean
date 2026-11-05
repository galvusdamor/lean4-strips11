/-
A new linear class for STRIPS-1-1: tasks whose effects are *determined by their variable*.

If for every variable `v` all actions with `eff.var = v` write the same value, then in a shortest
plan each variable is written at most once — consecutive writes of a variable must alternate in
value, and here they cannot — hence `|π| ≤ n` and `minLen T ≤ n`.  The bound is attained by the
chain task (`minLen = n` exactly), so the class is sharp.

The new structural lemma is **`val_ne_of_block`**: consecutive writes of a variable alternate.  It
follows from no-op-freeness of shortest plans together with "a variable that is never written keeps
its value".

No `sorry`; standard axioms only.
-/
import Strips11.Bounds
import Strips11.Reloc
import Strips11.RelocNP

namespace Strips11
namespace DetEffect

variable {n : ℕ}

/-! ### Shortest plans are no-op-free, in decomposition form -/

/-- A shortest plan has no step whose effect already holds.  (Decomposition form of
`Bounds.shortest_plan_no_noop`.) -/
theorem noOpFree_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) : NoOpFree T.init π := by
  intro π₁ π₂ a hdec hsat
  subst hdec
  have hrun : run T.init (π₁ ++ a :: π₂) = run T.init (π₁ ++ π₂) := (run_erase_noop hsat).symm
  have hsol' : T.Solves (π₁ ++ π₂) := by
    refine ⟨valid_erase_noop hπ.1 hsat, ?_⟩
    intro l hl
    rw [← hrun]
    exact hπ.2 l hl
  have hmin := Witness.minLen_le hsol'
  simp only [List.length_append, List.length_cons] at hlen hmin
  omega

/-! ### Consecutive writes of a variable alternate -/

/-- **Consecutive writes alternate.**  In a no-op-free plan, if `a` and `b` are two consecutive
writes of a variable (nothing between them writes it), then they write different values. -/
theorem val_ne_of_block {s : State (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree s π) {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)}
    (hdec : π = π₁ ++ a :: σ ++ b :: π₂) (hvar : a.eff.var = b.eff.var)
    (hσ : ∀ c ∈ σ, c.eff.var ≠ b.eff.var) :
    a.eff.val ≠ b.eff.val := by
  intro hval
  have hval₂ : (run s (π₁ ++ a :: σ)) b.eff.var = a.eff.val := by
    rw [run_append]
    show run (run (run s π₁) [a]) σ b.eff.var = a.eff.val
    rw [run_apply_of_no_write (v := b.eff.var) (s := (run (run s π₁) [a])) (π := σ) hσ]
    show step (run s π₁) a b.eff.var = a.eff.val
    rw [← hvar]
    exact State.set_same (run s π₁) a.eff
  have hdec' : π = (π₁ ++ a :: σ) ++ b :: π₂ := by
    rw [hdec, List.append_assoc]
  have hsat : ¬ (run s (π₁ ++ a :: σ)).Sat b.eff :=
    hnoop (π₁ ++ a :: σ) π₂ b hdec'
  exact hsat (by show (run s (π₁ ++ a :: σ)) b.eff.var = b.eff.val; rw [hval₂, hval])

/-! ### Effects determined by their variable -/

/-- The hypothesis of the class: two actions of the task with the same effect variable write the
same value. -/
def EffectsDetermined (T : Task (Fin n)) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.eff.var = b.eff.var → a.eff.val = b.eff.val

/-- A list of length at least two splits as `L₁ ++ a :: b :: L₂`. -/
theorem exists_two_cons {α : Type} : ∀ {l : List α}, 2 ≤ l.length →
    ∃ (L₁ : List α) (a b : α) (L₂ : List α), l = L₁ ++ a :: b :: L₂
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: rest, _ => ⟨[], x, y, rest, rfl⟩

/-- **Each variable is written at most once** in a shortest plan of a determined-effect task. -/
theorem writes_card_le_one {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hdet : EffectsDetermined T) (hval : T.Valid T.init π) (hnoop : NoOpFree T.init π) (v : Fin n) :
    (π.filter (fun a => a.eff.var = v)).length ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  set L := π.filter (fun a => a.eff.var = v) with hL
  have h2 : 2 ≤ L.length := by omega
  obtain ⟨L₁, a, b, L₂, hf⟩ := exists_two_cons (α := Action (Fin n)) h2
  have hf' : π.filter (fun a => a.eff.var = v) = L₁ ++ a :: b :: L₂ := by rw [← hL, hf]
  obtain ⟨π₁, ρ, hπ, _h1f, h2f⟩ := filter_eq_append_cons (p := fun a => a.eff.var = v) hf'
  obtain ⟨σ, π₂, hρ, h3f, _h4f⟩ :=
    filter_eq_append_cons (p := fun a => a.eff.var = v) (L₁ := []) h2f
  have hσnil := List.filter_eq_nil_iff.mp h3f
  have hσW : ∀ c ∈ σ, c.eff.var ≠ v := by
    intro c hc hcv
    exact hσnil c hc (by simpa using hcv)
  have hdec : π = (π₁ ++ a :: σ) ++ b :: π₂ := by
    rw [hπ, hρ]
    exact (List.append_assoc π₁ (a :: σ) (b :: π₂)).symm
  have haπ : a ∈ π := by rw [hπ]; simp
  have hbπ : b ∈ π := by rw [hπ, hρ]; simp
  have haW : a.eff.var = v := by
    have h1 : a ∈ π.filter (fun a => a.eff.var = v) := by rw [hf']; simp
    have := (List.mem_filter.mp h1).2
    simpa using this
  have hbW : b.eff.var = v := by
    have h1 : b ∈ π.filter (fun a => a.eff.var = v) := by rw [hf']; simp
    have := (List.mem_filter.mp h1).2
    simpa using this
  have hσW' : ∀ c ∈ σ, c.eff.var ≠ b.eff.var := by
    intro c hc hcb
    rw [hbW] at hcb
    exact hσW c hc hcb
  have hne := val_ne_of_block hnoop hdec (by rw [haW, hbW]) hσW'
  exact hne (hdet a (Witness.valid_imp_mem_acts hval a haπ) b
    (Witness.valid_imp_mem_acts hval b hbπ) (by rw [haW, hbW]))

/-- **The class bound**: a determined-effect task has a plan of length at most `n`. -/
theorem length_le_card {T : Task (Fin n)} {π : List (Action (Fin n))} (hdet : EffectsDetermined T)
    (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) : π.length ≤ n := by
  have hnoop := noOpFree_of_shortest hπ hlen
  have hsum : π.length = ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length :=
    Bounds.plan_length_eq_sum_writes π
  rw [hsum]
  calc ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length
      ≤ ∑ _v : Fin n, 1 :=
        Finset.sum_le_sum (fun v _ => writes_card_le_one hdet hπ.1 hnoop v)
    _ = n := by simp

/-- **`minLen T ≤ n` for every determined-effect task.** -/
theorem minLen_le_card {T : Task (Fin n)} (hdet : EffectsDetermined T) (hT : T.Solvable) :
    Witness.minLen T ≤ n := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
  rw [← hlen]
  exact length_le_card hdet hπ hlen

end DetEffect
end Strips11
