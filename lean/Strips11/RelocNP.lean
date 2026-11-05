/-
Consequences of the relocation calculus for the small-solution hypothesis.

* `polyPlans_iff_polyReloc` : the open question (is every solvable `n`-variable task solvable by a
  plan of polynomial length?) is *exactly* the question whether some polynomial bounds the number
  of relocation steps of a solving plan.  A non-relocation step reads and writes the same variable;
  a relocation reads one variable and writes another.  So "super-polynomial plan length" is
  equivalent to "super-polynomially many relocations", which is the form in which the residual of
  the four swarm sessions is stated in the notes.

* `inNP_of_polyReloc` : a polynomial bound on relocations gives NP membership of plan existence.

* `minLen_le_card_of_selfFlip` : a new unconditional polynomial class: a task in which every action
  reads the variable it writes has plans of length at most `n`.
-/
import Strips11.RelocSum
import Strips11.Cost

namespace Strips11

namespace Witness

variable {n : ℕ}

/-- A polynomial bound on the number of relocations of a solving plan. -/
def PolyReloc : Prop :=
  ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ p n

theorem isPoly_id : IsPoly (fun m => m) := by
  refine ⟨1, 1, fun m => ?_⟩
  simp

theorem IsPoly.add_id {p : ℕ → ℕ} (hp : IsPoly p) : IsPoly (fun m => p m + m) := by
  obtain ⟨C, k, hC⟩ := hp
  refine ⟨C + 1, k + 1, fun m => ?_⟩
  have h1 : p m ≤ C * (m + 1) ^ k := hC m
  have hpos : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : m ≤ (m + 1) ^ (k + 1) := by
    have hEq : (m + 1) ^ (k + 1) = (m + 1) ^ k * (m + 1) := by rw [pow_succ]
    rw [hEq]
    calc m ≤ m + 1 := Nat.le_succ m
      _ = 1 * (m + 1) := (Nat.one_mul _).symm
      _ ≤ (m + 1) ^ k * (m + 1) := Nat.mul_le_mul_right _ hpos
  have h6 : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h7 : C * (m + 1) ^ k ≤ C * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left C h6
  have hX : (C + 1) * (m + 1) ^ (k + 1) = C * (m + 1) ^ (k + 1) + (m + 1) ^ (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hX]
  exact Nat.add_le_add (le_trans h1 h7) h2

theorem valid_imp_mem_acts {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ a ∈ π, a ∈ T.acts := by
  induction π generalizing s with
  | nil => simp
  | cons b t ih =>
    intro a ha
    rw [valid_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h.1
    · exact ih h.2.2 a ha'

/-- A polynomial bound on relocations yields polynomial plan length. -/
theorem polyPlans_of_polyReloc (h : PolyReloc) : PolyPlans := by
  obtain ⟨q, hq, hbound⟩ := h
  refine ⟨fun m => q m + m, hq.add_id, fun n T hT => ?_⟩
  obtain ⟨π, hsol, hR⟩ := hbound n T hT
  obtain ⟨π', hsol', hlen'⟩ := exists_solve_length_le T (q n) ⟨π, hsol, hR⟩
  exact ⟨π', hsol', hlen'⟩

/-- Polynomial plan length yields a polynomial bound on relocations. -/
theorem polyReloc_of_polyPlans (h : PolyPlans) : PolyReloc := by
  obtain ⟨p, hp, hbound⟩ := h
  refine ⟨p, hp, fun n T hT => ?_⟩
  obtain ⟨π, hsol, hlen⟩ := hbound n T hT
  exact ⟨π, hsol, le_trans (relocCount_le_length π) hlen⟩

/-- **The open question is exactly a bound on relocations.** -/
theorem polyPlans_iff_polyReloc : PolyPlans ↔ PolyReloc :=
  ⟨polyReloc_of_polyPlans, polyPlans_of_polyReloc⟩

/-- A polynomial relocation bound places plan existence in NP. -/
theorem inNP_of_polyReloc (h : PolyReloc) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_polyReloc h)

/-- **A new unconditional polynomial class.**  If every action reads the variable it writes, every
solvable task has a plan of length at most `n`. -/
theorem minLen_le_card_of_selfFlip (T : Task (Fin n))
    (hself : ∀ a ∈ T.acts, a.pre.var = a.eff.var) (hsol : T.Solvable) :
    minLen T ≤ n := by
  obtain ⟨π, hπ, -⟩ := minLen_spec hsol
  have hR : relocCount π = 0 := by
    unfold relocCount
    rw [List.countP_eq_zero]
    intro a ha
    rw [isRelocB_eq]
    exact fun hh => hh (hself a (valid_imp_mem_acts hπ.1 a ha))
  obtain ⟨π', hsol', hlen'⟩ := exists_solve_length_le T 0 ⟨π, hπ, by rw [hR]⟩
  exact le_trans (minLen_le hsol') (by omega)

end Witness

end Strips11
