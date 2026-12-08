import StripsOneOne.MXStarCycle
import StripsOneOne.MXComponent

/-!
# Almost-cyclic instances (HANDOFF.md §45)

Give every token `z` a set `St z` of *live* states on which it moves cyclically (a cycle or a single
state).  A move is *special* if it leaves or enters a non-live state.

* `nMoves_le_of_special`: a cheapest run has at most `(S + 1)·(m(2k − 1) + 1)` moves, where `S` is
  the number of special moves.  Between special moves every token stays on its live cycle or stands
  still, so Theorem E on live states (`segment_bound`) bounds each segment.
* `nEnt_le_bd`: let `Bd` be a set of states off `St z` such that every walk of `z` that leaves
  `St z` and returns, or returns to a non-live state, passes `Bd`.  In rank form, `ρ` is constant
  on `St z` and grows strictly along every other arc between states outside `Bd`.  Then every
  non-live state outside `Bd` is entered at most `Σ_{d ∈ Bd} V(d) + 1` times.
* `special_le`: the special moves of `z` are at most `2·Σ_{s ∉ St z} V(s) + 1`.
* **`almostCyclic_bound`**: if the states of every `Bd z` are entered at most `B` times, a cheapest
  run has polynomially many moves.

With `B` from `component_bound` (ports of private components) and `nEnt_le_one_of` (untwinned
states), this covers every instance in which each token has at most one cycle that avoids its
bounded states.
-/

namespace MX

variable {k m : ℕ}

/-! ### Special moves and segments -/

/-- A move that leaves or enters a non-live state. -/
def Special (St : Fin k → Set (Fin m)) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (t : ℕ) : Prop :=
  ∃ i s, o t = some (i, s) ∧ (conf t i ∉ St i ∨ s ∉ St i)

open Classical in
/-- Special moves at times in `[a, b)`. -/
noncomputable def spMoves (St : Fin k → Set (Fin m)) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (Special St conf o)).card

lemma spMoves_split {St : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    spMoves St conf o a b + spMoves St conf o b c = spMoves St conf o a c := by
  classical
  unfold spMoves
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma spMoves_one {St : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} (a : ℕ) : spMoves St conf o a (a + 1) ≤ 1 := by
  classical
  unfold spMoves
  calc _ ≤ (Finset.Ico a (a + 1)).card := Finset.card_filter_le _ _
    _ = 1 := by simp

section Seg

variable {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
  {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
  (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
  (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
  (hstO : ∀ z, ∀ s ∈ St z, I.owner s = z)
  (hfol : ∀ z s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z → s' = nxt z s)
  (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
include hI h hown hval hstO hfol hcyc

/-- **A segment without special moves costs at most `m(2k − 1)`.** -/
theorem seg_le_of_special_free {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L)
    (h0 : spMoves St conf o a b = 0) : segMoves o a b ≤ m * (2 * k - 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have hns : ∀ r, a ≤ r → r < b → ¬ Special St conf o r := by
    intro r h1 h2 hsp
    unfold spMoves at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_Ico.2 ⟨h1, h2⟩) hsp
  -- live tokens stay live, the others stand still
  have hinv : ∀ r, a ≤ r → r ≤ b → ∀ z,
      (conf a z ∈ St z → conf r z ∈ St z) ∧ (conf a z ∉ St z → conf r z = conf a z) := by
    intro r h1 h2
    induction r with
    | zero =>
      intro z
      have : a = 0 := by omega
      subst this
      exact ⟨id, fun _ => rfl⟩
    | succ r ih =>
      intro z
      rcases Nat.eq_or_lt_of_le h1 with e | hlt
      · rw [← e]; exact ⟨id, fun _ => rfl⟩
      obtain ⟨i1, i2⟩ := ih (by omega) (by omega) z
      have hst := h.1 r (by omega)
      cases hot : o r with
      | none => rw [hot] at hst; rw [hst]; exact ⟨i1, i2⟩
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hst
        have hnot := hns r (by omega) (by omega)
        by_cases hiz : i = z
        · subst hiz
          have hlive : conf r i ∈ St i ∧ s ∈ St i := by
            by_contra hc
            apply hnot
            refine ⟨i, s, hot, ?_⟩
            by_cases h1 : conf r i ∈ St i
            · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
            · exact Or.inl h1
          have hc1 : conf (r + 1) i = s := by rw [hst.2, Function.update_self]
          refine ⟨fun _ => hc1 ▸ hlive.2, fun hna => ?_⟩
          exact absurd (i2 hna ▸ hlive.1) hna
        · rw [hst.2, Function.update_of_ne (Ne.symm hiz)]; exact ⟨i1, i2⟩
  let St' : Fin k → Set (Fin m) := fun z => if conf a z ∈ St z then St z else {conf a z}
  let nx : Fin k → Fin m → Fin m := fun z => if conf a z ∈ St z then nxt z else fun _ => conf a z
  obtain ⟨N, hN, hr⟩ := segment_bound hI h.1 hownt hvalt St' nx
    (fun z s hs => by
      simp only [St'] at hs
      split_ifs at hs with e
      · exact hstO z s hs
      · rw [hs]; exact hownt a (by omega) z)
    (fun z s s' hs hs' he hos => by
      simp only [St'] at hs hs'
      simp only [nx]
      split_ifs at hs hs' ⊢ with e
      · exact hfol z s s' hs hs' he hos
      · exact hs')
    (fun z s hs s' hs' hne => by
      simp only [St'] at hs hs'
      simp only [nx]
      split_ifs at hs hs' ⊢ with e
      · exact hcyc z s hs s' hs' hne
      · exact absurd (hs.trans hs'.symm) hne)
    hab hbL
    (fun r h1 h2 z => by
      simp only [St']
      split_ifs with e
      · exact (hinv r h1 h2 z).1 e
      · exact (hinv r h1 h2 z).2 e)
  exact le_trans (segMoves_le_of_reach h hab hbL hr) hN

/-- **Theorem E with exceptions.**  A cheapest run has at most `(S + 1)·(m(2k − 1) + 1)` moves,
where `S` is the number of special moves. -/
theorem nMoves_le_of_special :
    nMoves o L ≤ (spMoves St conf o 0 L + 1) * (m * (2 * k - 1) + 1) := by
  classical
  have key : ∀ n a, a ≤ L → spMoves St conf o a L ≤ n →
      segMoves o a L ≤ (n + 1) * (m * (2 * k - 1) + 1) := by
    intro n
    induction n with
    | zero =>
      intro a ha hc
      have := seg_le_of_special_free hI h hown hval St nxt hstO hfol hcyc ha le_rfl (by omega)
      nlinarith
    | succ n ih =>
      intro a ha hc
      by_cases h0 : spMoves St conf o a L = 0
      · have := seg_le_of_special_free hI h hown hval St nxt hstO hfol hcyc ha le_rfl h0
        nlinarith
      · set F := (Finset.Ico a L).filter (Special St conf o)
        have hne : F.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro e; apply h0; show F.card = 0; rw [e]; rfl
        obtain ⟨r, hrF, hrmin⟩ : ∃ r ∈ F, ∀ u ∈ F, r ≤ u :=
          ⟨F.min' hne, F.min'_mem hne, fun u hu => F.min'_le u hu⟩
        obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hrF
        rw [Finset.mem_Ico] at hr1
        have hbefore : spMoves St conf o a r = 0 := by
          unfold spMoves
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hP
          rw [Finset.mem_Ico] at hu
          have := hrmin u (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hu.1, by omega⟩, hP⟩)
          omega
        have hat : spMoves St conf o r (r + 1) = 1 := by
          have := spMoves_one (St := St) (conf := conf) (o := o) r
          have hpos : 0 < spMoves St conf o r (r + 1) := by
            unfold spMoves
            exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, hr2⟩⟩
          omega
        have s1 := spMoves_split (St := St) (conf := conf) (o := o) hr1.1 (show r ≤ r + 1 by omega)
        have s2 := spMoves_split (St := St) (conf := conf) (o := o) (show a ≤ r + 1 by omega)
          (show r + 1 ≤ L by omega)
        have e1 := seg_le_of_special_free hI h hown hval St nxt hstO hfol hcyc hr1.1 (by omega)
          hbefore
        have e2 := segMoves_one (o := o) r
        have e3 := ih (r + 1) (by omega) (by omega)
        have g1 := segMoves_split (o := o) hr1.1 (show r ≤ r + 1 by omega)
        have g2 := segMoves_split (o := o) (show a ≤ r + 1 by omega) (show r + 1 ≤ L by omega)
        nlinarith
  have := key _ 0 (Nat.zero_le L) le_rfl
  have e : nMoves o L = segMoves o 0 L := by
    unfold nMoves segMoves; rw [Finset.range_eq_Ico]
  rw [e]; exact this

end Seg

/-! ### Excursions pass the bounded states -/

section Exc

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j) {z : Fin k}
  {Sz : Set (Fin m)} {Bd : Finset (Fin m)} {ρ : Fin m → ℕ}
  (hρc : ∀ s s', s ∈ Sz → s' ∈ Sz → ρ s = ρ s')
  (hρ : ∀ s s', I.owner s = z → I.edge s s' → s ∉ Bd → s' ∉ Bd → ¬ (s ∈ Sz ∧ s' ∈ Sz) →
    ρ s < ρ s')
include h hown hρc hρ

/-- While `z` avoids `Bd`, its rank does not decrease. -/
lemma rank_mono_bd {a b : ℕ} (hb : b ≤ L) (hd : conf a z ∉ Bd)
    (hno : ∀ t, a ≤ t → t < b → ∀ d ∈ Bd, o t ≠ some (z, d)) :
    ∀ u, a ≤ u → u ≤ b → ρ (conf a z) ≤ ρ (conf u z) ∧ conf u z ∉ Bd := by
  have howt := owner_conf h hown
  intro u hau hub
  induction u with
  | zero => have : a = 0 := by omega
            subst this; exact ⟨le_rfl, hd⟩
  | succ u ih =>
    rcases Nat.eq_or_lt_of_le hau with e | hlt
    · rw [← e]; exact ⟨le_rfl, hd⟩
    obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
    have hst := h u (by omega)
    cases hot : o u with
    | none => rw [hot] at hst; rw [hst]; exact ⟨ih1, ih2⟩
    | some p =>
      obtain ⟨j, s⟩ := p
      rw [hot] at hst
      by_cases hjz : j = z
      · subst hjz
        have hsd : s ∉ Bd := fun e => hno u (by omega) (by omega) s e hot
        rw [hst.2, Function.update_self]
        refine ⟨?_, hsd⟩
        by_cases hboth : conf u j ∈ Sz ∧ s ∈ Sz
        · rw [← hρc _ _ hboth.1 hboth.2]; exact ih1
        · exact le_trans ih1 (le_of_lt (hρ _ _ (howt u (by omega) j) hst.1.1 ih2 hsd hboth))
      · rw [hst.2, Function.update_of_ne (Ne.symm hjz)]; exact ⟨ih1, ih2⟩

/-- **A non-live state outside `Bd` is entered at most once more than `Bd`.** -/
theorem nEnt_le_bd {s : Fin m} (hsS : s ∉ Sz) (hsB : s ∉ Bd) {a b : ℕ} (hb : b ≤ L) :
    nEnt o z s a b ≤ ∑ d ∈ Bd, nEnt o z d a b + 1 := by
  classical
  have howt := owner_conf h hown
  have hcard : (Bd.biUnion (fun d => entSet o z d a b)).card ≤ ∑ d ∈ Bd, nEnt o z d a b :=
    Finset.card_biUnion_le
  refine le_trans (card_le_of_between _ (Bd.biUnion (fun d => entSet o z d a b)) ?_) (by omega)
  intro t ht t' ht' htt
  obtain ⟨ht1, hot⟩ := Finset.mem_filter.1 ht
  obtain ⟨ht1', hot'⟩ := Finset.mem_filter.1 ht'
  rw [Finset.mem_Ico] at ht1 ht1'
  by_contra hno
  push Not at hno
  have hno' : ∀ u, t + 1 ≤ u → u < t' → ∀ d ∈ Bd, o u ≠ some (z, d) := by
    intro u h1 h2 d hd hu
    have := hno u (Finset.mem_biUnion.2 ⟨d, hd, Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hu⟩⟩) (by omega)
    omega
  have hs1 : conf (t + 1) z = s := by
    have := h t (by omega); rw [hot] at this; rw [this.2, Function.update_self]
  obtain ⟨hr1, hr2⟩ := rank_mono_bd h hown hρc hρ (a := t + 1) (b := t') (by omega)
    (by rw [hs1]; exact hsB) hno' t' (by omega) le_rfl
  have hst := h t' (by omega)
  rw [hot'] at hst
  have hlt := hρ _ _ (howt t' (by omega) z) hst.1.1 hr2 hsB (fun hh => hsS hh.2)
  rw [hs1] at hr1
  omega

end Exc

section SpecialCount

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- Special moves of `z` at times in `[a, b)`. -/
noncomputable def zSp (St : Fin k → Set (Fin m)) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun t => ∃ s, o t = some (z, s) ∧ (conf t z ∉ St z ∨ s ∉ St z))).card

open Classical in
/-- **The special moves of `z` are at most twice its entries into non-live states, plus one.** -/
theorem zSp_le (h : IsRun I conf o L) (St : Fin k → Set (Fin m)) (z : Fin k) :
    zSp St conf o z 0 L ≤
      2 * ((Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ St z)).sum
        (fun s => nEnt o z s 0 L)) + 1 := by
  classical
  set Out := Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ St z)
  set E := Out.biUnion (fun s => entSet o z s 0 L)
  have hE : E.card ≤ Out.sum (fun s => nEnt o z s 0 L) := Finset.card_biUnion_le
  set R := (Finset.range L).filter (fun t => ∃ s, o t = some (z, s) ∧ conf t z ∉ St z ∧ s ∈ St z)
  have hcz : ∀ t, t < L → ∀ s, o t = some (z, s) → conf (t + 1) z = s := by
    intro t ht s hot; have := h t ht; rw [hot] at this; rw [this.2, Function.update_self]
  have hos : ∀ t, t < L → ∀ s, o t = some (z, s) → I.owner s = z := by
    intro t ht s hot; have := h t ht; rw [hot] at this; exact this.1.2.1
  -- between two returns to the live set, `z` enters a non-live state
  have hR : R.card ≤ E.card + 1 := by
    apply card_le_of_between
    intro t ht t' ht' htt
    obtain ⟨ht1, s, hot, _, hsS⟩ := Finset.mem_filter.1 ht
    obtain ⟨ht1', s', hot', hout', _⟩ := Finset.mem_filter.1 ht'
    rw [Finset.mem_range] at ht1 ht1'
    have hin : conf (t + 1) z ∈ St z := by rw [hcz t ht1 s hot]; exact hsS
    -- the last time before `t'` at which `z` enters a non-live state
    by_contra hno
    push Not at hno
    have hstay : ∀ u, t + 1 ≤ u → u ≤ t' → conf u z ∈ St z := by
      intro u h1 h2
      induction u with
      | zero => omega
      | succ u ih =>
        rcases Nat.eq_or_lt_of_le h1 with e | hlt
        · rw [← e]; exact hin
        have hu := ih (by omega) (by omega)
        have hst := h u (by omega)
        cases hou : o u with
        | none => rw [hou] at hst; rw [hst]; exact hu
        | some p =>
          obtain ⟨j, q⟩ := p
          rw [hou] at hst
          by_cases hjz : j = z
          · subst hjz
            rw [hst.2, Function.update_self]
            by_contra hq
            have hmem : u ∈ E := Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              hos u (by omega) q hou, hq⟩, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,
              by omega⟩, hou⟩⟩
            have := hno u hmem (by omega)
            omega
          · rw [hst.2, Function.update_of_ne (Ne.symm hjz)]; exact hu
    exact hout' (hstay t' (by omega) le_rfl)
  -- special moves split into entries into non-live states and returns
  have hsub : (Finset.Ico 0 L).filter (fun t => ∃ s, o t = some (z, s) ∧
      (conf t z ∉ St z ∨ s ∉ St z)) ⊆ E ∪ R := by
    intro t ht
    obtain ⟨ht1, s, hot, hor⟩ := Finset.mem_filter.1 ht
    rw [Finset.mem_Ico] at ht1
    by_cases hs : s ∈ St z
    · apply Finset.mem_union_right
      rcases hor with h1 | h1
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ht1.2, s, hot, h1, hs⟩
      · exact absurd hs h1
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hos t ht1.2 s hot, hs⟩, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, ht1.2⟩, hot⟩⟩
  have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le E R)
  unfold zSp
  omega

/-- All special moves are special moves of some token. -/
lemma spMoves_le_sum (St : Fin k → Set (Fin m)) :
    spMoves St conf o 0 L ≤ ∑ z, zSp St conf o z 0 L := by
  classical
  unfold spMoves zSp
  calc _ ≤ (Finset.univ.biUnion (fun z => (Finset.Ico 0 L).filter (fun t => ∃ s,
        o t = some (z, s) ∧ (conf t z ∉ St z ∨ s ∉ St z)))).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨ht1, i, s, hot, hor⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨ht1, s, hot, hor⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

end SpecialCount

/-! ### The theorem -/

/-- **Almost-cyclic instances are polynomial.**  Every token `z` has a live set `St z` on which it
moves cyclically, a set `Bd z` of states entered at most `B` times, and a rank `ρ z` that is constant
on `St z` and grows strictly along every other arc between states outside `Bd z`.  Then a cheapest
run has at most `(k(2m(mB + 1) + 1) + 1)(m(2k − 1) + 1)` moves. -/
theorem almostCyclic_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hstO : ∀ z, ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z → s' = nxt z s)
    (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Bd : Fin k → Finset (Fin m)) (ρ : Fin k → Fin m → ℕ)
    (hρc : ∀ z s s', s ∈ St z → s' ∈ St z → ρ z s = ρ z s')
    (hρ : ∀ z s s', I.owner s = z → I.edge s s' → s ∉ Bd z → s' ∉ Bd z →
      ¬ (s ∈ St z ∧ s' ∈ St z) → ρ z s < ρ z s')
    {B : ℕ} (hB : ∀ z, ∀ d ∈ Bd z, nEnt o z d 0 L ≤ B) :
    nMoves o L ≤ (k * (2 * (m * (m * B + 1)) + 1) + 1) * (m * (2 * k - 1) + 1) := by
  classical
  have hz : ∀ z, zSp St conf o z 0 L ≤ 2 * (m * (m * B + 1)) + 1 := by
    intro z
    have e1 := zSp_le h.1 St z
    have e2 : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ St z)).sum
        (fun s => nEnt o z s 0 L) ≤ m * (m * B + 1) := by
      calc _ ≤ ∑ _s ∈ Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ St z), (m * B + 1) := by
            apply Finset.sum_le_sum
            intro s hs
            obtain ⟨_, hsS⟩ := (Finset.mem_filter.1 hs).2
            by_cases hsB : s ∈ Bd z
            · have := hB z s hsB
              have : B ≤ m * B := Nat.le_mul_of_pos_left B (Fin.pos s)
              omega
            · have e := nEnt_le_bd h.1 hown (hρc z) (hρ z) hsS hsB (a := 0) (b := L) le_rfl
              have e' : ∑ d ∈ Bd z, nEnt o z d 0 L ≤ ∑ _d ∈ Bd z, B := Finset.sum_le_sum (hB z)
              rw [Finset.sum_const, smul_eq_mul] at e'
              have hc : (Bd z).card ≤ m := by
                calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
                  _ = m := by simp
              have : (Bd z).card * B ≤ m * B := Nat.mul_le_mul_right B hc
              omega
        _ ≤ m * (m * B + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
            apply Nat.mul_le_mul_right
            calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := by simp
    omega
  have hS : spMoves St conf o 0 L ≤ k * (2 * (m * (m * B + 1)) + 1) := by
    calc _ ≤ ∑ z, zSp St conf o z 0 L := spMoves_le_sum St
      _ ≤ ∑ _z : Fin k, (2 * (m * (m * B + 1)) + 1) := Finset.sum_le_sum (fun z _ => hz z)
      _ = k * (2 * (m * (m * B + 1)) + 1) := by simp
  have := nMoves_le_of_special hI h hown hval St nxt hstO hfol hcyc
  calc nMoves o L ≤ (spMoves St conf o 0 L + 1) * (m * (2 * k - 1) + 1) := this
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **Almost-cyclic instances with private bounded states.**  As `almostCyclic_bound`, but the
bounded states are untwinned states and ports of cycle components private to their token, so no
bound has to be supplied. -/
theorem almostCyclic_private {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hstO : ∀ z, ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z → s' = nxt z s)
    (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Bd : Fin k → Finset (Fin m)) (ρ : Fin k → Fin m → ℕ)
    (hρc : ∀ z s s', s ∈ St z → s' ∈ St z → ρ z s = ρ z s')
    (hρ : ∀ z s s', I.owner s = z → I.edge s s' → s ∉ Bd z → s' ∉ Bd z →
      ¬ (s ∈ St z ∧ s' ∈ St z) → ρ z s < ρ z s')
    {cnxt : Fin k → Fin m → Fin m} {δ : ℕ}
    (hBd : ∀ z, ∀ d ∈ Bd z, I.twin d = none ∨ ∃ C : Finset (Fin k), z ∉ C ∧
      (∀ u ∈ C, I.CycleTok u (cnxt u)) ∧
      (∀ a ∈ C, ∀ u ∈ C, ∃ e ≤ δ, Within I (ownStates I) C a u e) ∧
      (∀ s s', I.owner s ∈ C → I.twin s = some s' → I.owner s' ∈ C ∨ I.owner s' = z) ∧
      IsPort I z C d) :
    nMoves o L ≤ (k * (2 * (m * (m * ((m + 1) * (m * (2 * δ + 3) + 1)) + 1)) + 1) + 1) *
      (m * (2 * k - 1) + 1) := by
  classical
  have h' := isShortest_trunc h
  have hownt : ∀ t z, I.owner (conf (min t L) z) = z := fun t z =>
    owner_conf h.1 hown _ (min_le_right _ _) z
  have hvalt : ∀ t z z', z ≠ z' → I.twin (conf (min t L) z) ≠ some (conf (min t L) z') :=
    fun t => valid_run hI h.1 hval _ (min_le_right _ _)
  refine almostCyclic_bound hI h hown hval St nxt hstO hfol hcyc Bd ρ hρc hρ (fun z d hd => ?_)
  rcases hBd z d hd with hnone | ⟨C, hzC, hS, hconn, hcl, hp⟩
  · have := nEnt_untwinned hI h hnone (X := z) (a := 0) (b := L) le_rfl
    have : 1 ≤ (m + 1) * (m * (2 * δ + 3) + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _)
    omega
  · obtain ⟨hoz, s', _, hs'C⟩ := id hp
    have hb := component_bound hI hzC ⟨_, hs'C⟩ hS hconn hcl m L (fun t => conf (min t L)) o h'
      hownt hvalt (by
        calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := by simp)
    have := nEnt_le_cEnt (I := I) o z C (s := d) (Or.inr hp) 0 L
    rw [hoz] at this
    exact le_trans this hb

end MX
