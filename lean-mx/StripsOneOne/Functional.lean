import StripsOneOne.SegmentBound

/-!
# Partial exit functions: cycles and tails

`F : Lit n → Option (Lit n)` assigns to some literals an exit.  A literal is *on a cycle* if some
positive iterate of `F` returns to it.  We show that `F` maps cycle literals to cycle literals
injectively, and that the number of non-cycle literals reachable from a literal strictly drops
along a tail step (the potential that bounds tail moves).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- Iterating a partial function. -/
def iterF (F : Lit n → Option (Lit n)) : ℕ → Lit n → Option (Lit n)
  | 0, l => some l
  | i + 1, l => (F l).bind (iterF F i)

lemma iterF_succ' (F : Lit n → Option (Lit n)) (i : ℕ) (l : Lit n) :
    iterF F (i + 1) l = (iterF F i l).bind F := by
  induction i generalizing l with
  | zero => simp [iterF]
  | succ i ih =>
    simp only [iterF] at ih ⊢
    cases F l with
    | none => rfl
    | some m => simpa [iterF] using ih m

lemma iterF_add (F : Lit n → Option (Lit n)) (i j : ℕ) (l : Lit n) :
    iterF F (i + j) l = (iterF F i l).bind (iterF F j) := by
  induction i generalizing l with
  | zero => simp [iterF]
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [iterF]
    cases F l with
    | none => rfl
    | some m => simpa using ih m

/-- `l` lies on a cycle of `F`. -/
def OnCycle (F : Lit n → Option (Lit n)) (l : Lit n) : Prop := ∃ i, 0 < i ∧ iterF F i l = some l

/-- `x` is reachable from `l`. -/
def Reach (F : Lit n → Option (Lit n)) (l x : Lit n) : Prop := ∃ i, iterF F i l = some x

lemma OnCycle.iter_mul {F : Lit n → Option (Lit n)} {l : Lit n} {i : ℕ} (h : iterF F i l = some l) :
    ∀ k, iterF F (i * k) l = some l := by
  intro k
  induction k with
  | zero => simp [iterF]
  | succ k ih => rw [Nat.mul_succ, iterF_add, ih]; simpa using h

/-- A cycle literal has an exit, and the exit lies on a cycle. -/
lemma OnCycle.exit {F : Lit n → Option (Lit n)} {l : Lit n} (h : OnCycle F l) :
    ∃ m, F l = some m ∧ OnCycle F m := by
  obtain ⟨i, hi, hl⟩ := h
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  simp only [iterF] at hl
  cases hF : F l with
  | none => rw [hF] at hl; simp at hl
  | some m =>
    refine ⟨m, rfl, i' + 1, by omega, ?_⟩
    rw [hF] at hl
    simp only [Option.bind_some] at hl
    rw [iterF_succ', hl]; simpa using hF

/-- `F` is injective on cycle literals. -/
lemma OnCycle.inj {F : Lit n → Option (Lit n)} {l l' m : Lit n} (h : OnCycle F l) (h' : OnCycle F l')
    (hm : F l = some m) (hm' : F l' = some m) : l = l' := by
  obtain ⟨i, hi, hl⟩ := h
  obtain ⟨i', hi', hl'⟩ := h'
  have e1 := OnCycle.iter_mul hl i'
  have e2 := OnCycle.iter_mul hl' i
  obtain ⟨p, hp⟩ : ∃ p, i * i' = p + 1 := ⟨i * i' - 1, by
    have := Nat.mul_pos hi hi'; omega⟩
  rw [hp] at e1
  rw [Nat.mul_comm, hp] at e2
  simp only [iterF, hm, Option.bind_some] at e1
  simp only [iterF, hm', Option.bind_some] at e2
  rw [e1] at e2
  exact Option.some_injective _ e2

lemma reach_of_step {F : Lit n → Option (Lit n)} {l m x : Lit n} (hm : F l = some m)
    (h : Reach F m x) : Reach F l x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by simp [iterF, hm, hi]⟩

lemma not_reach_of_not_onCycle {F : Lit n → Option (Lit n)} {l m : Lit n} (hm : F l = some m)
    (hl : ¬ OnCycle F l) : ¬ Reach F m l := by
  rintro ⟨i, hi⟩
  exact hl ⟨i + 1, by omega, by simp [iterF, hm, hi]⟩

open Classical in
/-- The tail potential of a literal: the number of non-cycle literals reachable from it. -/
noncomputable def tailPot (F : Lit n → Option (Lit n)) (l : Lit n) : ℕ :=
  (Finset.univ.filter (fun x => Reach F l x ∧ ¬ OnCycle F x)).card

lemma tailPot_le (F : Lit n → Option (Lit n)) (l : Lit n) : tailPot F l ≤ 2 * n := by
  classical
  unfold tailPot
  calc _ ≤ (Finset.univ : Finset (Lit n)).card := Finset.card_filter_le _ _
    _ = 2 * n := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

/-- Along a tail step the potential strictly drops. -/
lemma tailPot_lt {F : Lit n → Option (Lit n)} {l m : Lit n} (hm : F l = some m)
    (hl : ¬ OnCycle F l) : tailPot F m < tailPot F l := by
  classical
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨reach_of_step hm hx.1, hx.2⟩
  · have : l ∈ Finset.univ.filter (fun x => Reach F l x ∧ ¬ OnCycle F x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨0, rfl⟩, hl⟩
    have := hsub this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact not_reach_of_not_onCycle hm hl this.1

/-- Along a cycle step the potential stays zero. -/
lemma tailPot_cycle {F : Lit n → Option (Lit n)} {l : Lit n} (hl : OnCycle F l) :
    tailPot F l = 0 := by
  classical
  unfold tailPot
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x - ⟨⟨i, hi⟩, hx⟩
  apply hx
  obtain ⟨j, hj, hlj⟩ := hl
  set P := j * (i + 1) with hPdef
  have hPge : P ≥ i + 1 := Nat.le_mul_of_pos_left _ hj
  have e : iterF F P l = some l := OnCycle.iter_mul hlj (i + 1)
  have h2 := iterF_add F i (P - i) l
  rw [show i + (P - i) = P by omega, e, hi] at h2
  simp only [Option.bind_some] at h2
  have h3 := iterF_add F (P - i) i x
  rw [← h2] at h3
  simp only [Option.bind_some, hi] at h3
  exact ⟨P - i + i, by omega, h3⟩

end STRIPS.OneOne
