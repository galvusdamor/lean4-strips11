import StripsOneOne.PrivateTrack

/-!
# Literal counts in the token game (PLAN.md WP5a)

`entIdx ss l` is the set of steps of `ss` that enter the literal `l` (moves and splits); its size is
`litEnt ss l` (`card_entIdx`).

**Twin alternation for literal counts** (`litEnt_le_neg`): in a shortest TG solution, between two
entries into `l` there is an entry into `¬l` (the convoy lemma, `alternation`), so `l` is entered at
most once more than `¬l`.  This holds for the whole solution, splits included; it is the
literal-level form of `MX.nEnt_twin_le` and the Lipschitz step of the token-game counting route.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

open Classical in
/-- The steps of `ss` that enter `l`. -/
noncomputable def entIdx (ss : List (Step n)) (l : Lit n) : Finset ℕ :=
  (Finset.range ss.length).filter (fun i => ∃ hi : i < ss.length, ss[i].act.eff = l)

lemma card_entIdx (ss : List (Step n)) (l : Lit n) : (entIdx ss l).card = litEnt ss l := by
  classical
  induction ss with
  | nil => simp [entIdx, litEnt]
  | cons st ss ih =>
    unfold litEnt at ih ⊢
    rw [List.countP_cons]
    -- split off index 0 and shift the rest
    have hsplit : entIdx (st :: ss) l =
        (if st.act.eff = l then {0} else ∅) ∪ (entIdx ss l).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext i
      simp only [entIdx, Finset.mem_filter, Finset.mem_range, List.length_cons, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hi, hi', he⟩
        cases i with
        | zero => left; simp only [List.getElem_cons_zero] at he; simp [he]
        | succ i =>
          right
          exact ⟨i, ⟨by omega, by omega, by simpa using he⟩, rfl⟩
      · rintro (h | ⟨j, ⟨hj, hj', he⟩, rfl⟩)
        · split_ifs at h with hst
          · simp only [Finset.mem_singleton] at h; subst h; exact ⟨by omega, by simp, by simpa using hst⟩
          · simp at h
        · exact ⟨by omega, by simp; omega, by simpa using he⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_map, ih]
      by_cases h : st.act.eff = l <;> simp [h, add_comm]
    · rw [Finset.disjoint_left]
      intro a ha hb
      split_ifs at ha
      · simp only [Finset.mem_singleton] at ha; subst ha; simp at hb
      · simp at ha

/-- **Twin alternation for literal counts.**  In a shortest TG solution, `l` is entered at most once
more than `¬l`. -/
theorem litEnt_le_neg {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (l : Lit n) : litEnt ss l ≤ litEnt ss l.neg + 1 := by
  classical
  rw [← card_entIdx, ← card_entIdx]
  apply MX.card_le_of_between
  intro i hi j hj hij
  simp only [entIdx, Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨hi1, hi2, hie⟩ := hi
  obtain ⟨hj1, hj2, hje⟩ := hj
  -- the first entry into the variable of `l` after `i`
  have hex : ∃ k, i < k ∧ ∃ hk : k < ss.length, ss[k].act.eff.var = l.var :=
    ⟨j, hij, hj2, by rw [hje]⟩
  let k := Nat.find hex
  obtain ⟨hik, hk, hkv⟩ := Nat.find_spec hex
  have hmin : ∀ k', i < k' → k' < k → ∀ hk' : k' < ss.length, ss[k'].act.eff.var ≠ l.var :=
    fun k' h1 h2 hk' he => Nat.find_min hex h2 ⟨h1, hk', he⟩
  have halt := alternation h (i := i) (j := k) hik hk (by rw [hkv, hie]) (fun k' hk' h1 h2 => by
    rw [hie]; exact hmin k' h1 h2 hk')
  rw [hie] at halt
  have hkj : k ≤ j := Nat.find_min' hex ⟨hij, hj2, by rw [hje]⟩
  have hkj' : k ≠ j := by
    intro he
    have : ss[k].act.eff = l := by simp only [he]; exact hje
    rw [this] at halt
    exact Lit.neg_ne l halt.symm
  exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hk, halt⟩, by omega, by omega⟩

/-- Twin counts differ by at most one. -/
theorem litEnt_neg_le {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (l : Lit n) : litEnt ss l.neg ≤ litEnt ss l + 1 := by
  have := litEnt_le_neg h l.neg
  rwa [Lit.neg_neg] at this

end STRIPS.OneOne
