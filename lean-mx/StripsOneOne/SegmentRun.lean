import StripsOneOne.Segment

/-!
# The turn polarities of a run

For a step list `ss`, time `k` and variable `x`, `turnPol ss k x` is the polarity entered next on
`x` (if `x` is entered again), otherwise the twin of the last literal that left `x`.  Its step
lemmas use the convoy lemma: after `l` is left, the next entry into its variable is `¬l`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- `j` is a step entering the variable `x`. -/
def EntersAt (ss : List (Step n)) (x : Fin n) (j : ℕ) : Prop :=
  ∃ st, ss[j]? = some st ∧ st.act.eff.var = x

/-- `j` is a move leaving the variable `x`. -/
def LeavesAt (ss : List (Step n)) (x : Fin n) (j : ℕ) : Prop :=
  ∃ st, ss[j]? = some st ∧ st.split = false ∧ st.act.pre.var = x

open Classical in
/-- The polarity entered next on `x` at or after time `k`, otherwise the twin polarity of the last
departure from `x` before `k`, otherwise `true`. -/
noncomputable def turnPol (ss : List (Step n)) (k : ℕ) (x : Fin n) : Bool :=
  if h : ∃ j, k ≤ j ∧ EntersAt ss x j then
    match ss[Nat.find h]? with
    | some st => st.act.eff.2
    | none => true
  else if h' : ∃ j, j < k ∧ LeavesAt ss x j then
    match ss[Nat.findGreatest (fun j => j < k ∧ LeavesAt ss x j) k]? with
    | some st => !st.act.pre.2
    | none => true
  else true

lemma getElem?_some {ss : List (Step n)} {k : ℕ} (hk : k < ss.length) : ss[k]? = some ss[k] := by
  simp [hk]

/-- At an entry, the turn polarity is the polarity entered. -/
lemma turnPol_eff {ss : List (Step n)} {k : ℕ} (hk : k < ss.length) :
    turnPol ss k ss[k].act.eff.var = ss[k].act.eff.2 := by
  classical
  have hex : ∃ j, k ≤ j ∧ EntersAt ss ss[k].act.eff.var j := ⟨k, le_rfl, ss[k], getElem?_some hk, rfl⟩
  have hfind : Nat.find hex = k := by
    apply le_antisymm (Nat.find_min' hex ⟨le_rfl, ss[k], getElem?_some hk, rfl⟩)
    exact (Nat.find_spec hex).1
  simp only [turnPol, dif_pos hex, hfind, getElem?_some hk]

/-- A step that neither enters nor leaves `x` does not change the turn polarity of `x`. -/
lemma turnPol_succ_other {ss : List (Step n)} {k : ℕ} (hk : k < ss.length) {x : Fin n}
    (he : ss[k].act.eff.var ≠ x) (hl : ss[k].split = false → ss[k].act.pre.var ≠ x) :
    turnPol ss (k + 1) x = turnPol ss k x := by
  classical
  have hnotE : ¬ EntersAt ss x k := by
    rintro ⟨st, hst, hv⟩
    rw [getElem?_some hk] at hst; cases hst; exact he hv
  have hnotL : ¬ LeavesAt ss x k := by
    rintro ⟨st, hst, hs, hv⟩
    rw [getElem?_some hk] at hst; cases hst; exact hl hs hv
  have hE : (∃ j, k + 1 ≤ j ∧ EntersAt ss x j) ↔ (∃ j, k ≤ j ∧ EntersAt ss x j) := by
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      refine ⟨j, ?_, h⟩
      rcases Nat.lt_or_ge k j with h' | h'
      · omega
      · have : j = k := by omega
        subst this; exact absurd h hnotE
  have hL : (∃ j, j < k + 1 ∧ LeavesAt ss x j) ↔ (∃ j, j < k ∧ LeavesAt ss x j) := by
    constructor
    · rintro ⟨j, hj, h⟩
      refine ⟨j, ?_, h⟩
      rcases Nat.lt_or_ge j k with h' | h'
      · exact h'
      · have : j = k := by omega
        subst this; exact absurd h hnotL
    · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
  unfold turnPol
  by_cases h1 : ∃ j, k ≤ j ∧ EntersAt ss x j
  · have h1' := hE.2 h1
    rw [dif_pos h1', dif_pos h1]
    have : Nat.find h1' = Nat.find h1 := by
      apply le_antisymm
      · apply Nat.find_min' h1'
        refine ⟨?_, (Nat.find_spec h1).2⟩
        rcases Nat.lt_or_ge k (Nat.find h1) with h' | h'
        · omega
        · have : Nat.find h1 = k := le_antisymm h' (Nat.find_spec h1).1
          exact absurd (this ▸ (Nat.find_spec h1).2) hnotE
      · exact Nat.find_min' h1 ⟨by have := (Nat.find_spec h1').1; omega, (Nat.find_spec h1').2⟩
    rw [this]
  · have h1' : ¬ ∃ j, k + 1 ≤ j ∧ EntersAt ss x j := fun h => h1 (hE.1 h)
    rw [dif_neg h1', dif_neg h1]
    by_cases h2 : ∃ j, j < k ∧ LeavesAt ss x j
    · have h2' := hL.2 h2
      rw [dif_pos h2', dif_pos h2]
      have hpt : ∀ j, (j < k + 1 ∧ LeavesAt ss x j) ↔ (j < k ∧ LeavesAt ss x j) := by
        intro j
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          rcases Nat.lt_or_ge j k with hjk | hjk
          · exact hjk
          · have : j = k := by omega
            subst this; exact absurd h' hnotL
        · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
      have hgen : ∀ m, Nat.findGreatest (fun j => j < k + 1 ∧ LeavesAt ss x j) m =
          Nat.findGreatest (fun j => j < k ∧ LeavesAt ss x j) m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih]
          by_cases hm : m + 1 < k ∧ LeavesAt ss x (m + 1)
          · rw [if_pos ((hpt _).2 hm), if_pos hm]
          · rw [if_neg (fun h => hm ((hpt _).1 h)), if_neg hm]
      have : Nat.findGreatest (fun j => j < k + 1 ∧ LeavesAt ss x j) (k + 1) =
          Nat.findGreatest (fun j => j < k ∧ LeavesAt ss x j) k := by
        rw [hgen, Nat.findGreatest_succ, if_neg (by omega)]
      rw [this]
    · have h2' : ¬ ∃ j, j < k + 1 ∧ LeavesAt ss x j := fun h => h2 (hL.1 h)
      rw [dif_neg h2', dif_neg h2]

/-- After the token on `l` leaves by a move at step `k` of a shortest solution, the turn polarity
of its variable is that of `¬l` (convoy lemma). -/
lemma turnPol_succ_pre {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {k : ℕ} (hk : k < ss.length) (hmove : ss[k].split = false)
    (hvar : ss[k].act.pre.var ≠ ss[k].act.eff.var) :
    turnPol ss (k + 1) ss[k].act.pre.var = !ss[k].act.pre.2 := by
  classical
  set x := ss[k].act.pre.var with hx
  have hpreC : ss[k].act.pre ∈ conf P₀ ss k := (valid_conf h.1.2 k hk).2.1
  unfold turnPol
  by_cases h1 : ∃ j, k + 1 ≤ j ∧ EntersAt ss x j
  · rw [dif_pos h1]
    obtain ⟨hj1, st, hst, hstv⟩ := Nat.find_spec h1
    set j := Nat.find h1
    have hjL : j < ss.length := by
      by_contra hcon; simp only [not_lt] at hcon
      rw [List.getElem?_eq_none hcon] at hst; cases hst
    rw [getElem?_some hjL] at hst ⊢
    cases hst
    dsimp only
    -- the convoy lemma with `a = k`
    have hne : ss[j].act.eff ≠ ss[k].act.pre := by
      intro heq
      apply convoy h (a := k) (j := j) (by omega) hjL hpreC _ heq
      intro i hi hki hij hiv
      rcases Nat.lt_or_ge k i with h' | h'
      · exact Nat.find_min h1 (show i < j by omega) ⟨by omega, ss[i], getElem?_some hi, hiv⟩
      · have : i = k := by omega
        subst this; exact hvar hiv.symm
    rcases Lit.eq_or_eq_neg_of_var_eq hstv.symm with h2 | h2
    · exact absurd (by rw [h2] : ss[j].act.eff = ss[k].act.pre) hne
    · rw [h2]; rfl
  · rw [dif_neg h1]
    have h2 : ∃ j, j < k + 1 ∧ LeavesAt ss x j := ⟨k, by omega, ss[k], getElem?_some hk, hmove, rfl⟩
    rw [dif_pos h2]
    have : Nat.findGreatest (fun j => j < k + 1 ∧ LeavesAt ss x j) (k + 1) = k := by
      rw [Nat.findGreatest_succ, if_neg (by omega)]
      exact Nat.findGreatest_eq ⟨by omega, ss[k], getElem?_some hk, hmove, rfl⟩
    rw [this, getElem?_some hk]

end STRIPS.OneOne
