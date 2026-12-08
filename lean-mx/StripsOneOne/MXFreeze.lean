import StripsOneOne.MXSmall
import StripsOneOne.MXMTB

/-!
# Freezing returning tokens; blocks with few branching tokens (HANDOFF.md §37)

* `proj_gen`: in a run between conflict-free configurations `c` and `c'`, in which every token on
  which they differ only enters `c i` or `c' i` ("shuttles"), freezing the tokens on which they
  agree gives a run with the same end points (coordinatewise majority `maj(c, u, c')`).
* **`freeze`**: hence, in a cheapest run, if the tokens that differ between times `t₁ ≤ t₂` only
  shuttle between their two states, no token that is in the same state at both times moves in
  between.  (`move_changes`: no move of a cheapest run is a loop.)
* **Shuttle bound** (`shuttle_bound`): suppose every token outside a set `F` moves only between
  the states of a set `T i` of at most two states.  Then in a cheapest run the configurations of
  `F` at the times of `F`-moves are pairwise distinct (`F_distinct`), between two moves of a
  shuttle there is an `F`-move (`shuttle_between`), and so the run has at most
  `(k + 1) · (∏_{i ∈ F} (|T i| + 1) + 1)` moves.
* **`block_bound_few`**: in the block reduction, a region whose tokens with three or more region
  states are `F_r` contributes `(k + 1) · (∏_{i ∈ F_r} (n_{r,i} + 1) + 1)`.  So MX is polynomial as
  soon as every block has a bounded number of tokens with three or more states in it: the open
  core consists of blocks with unboundedly many branching tokens.
-/

namespace MX

variable {k m q : ℕ}

/-! ### The general projection -/

lemma projC_start (c' : Conf k m) (conf : ℕ → Conf k m) : projC (conf 0) c' conf 0 = conf 0 := by
  funext j; unfold projC; split_ifs <;> rfl

lemma projC_end (c : Conf k m) (conf : ℕ → Conf k m) (L : ℕ) :
    projC c (conf L) conf L = conf L := by
  funext j; unfold projC; split_ifs with hj
  · exact hj
  · rfl

/-- **Projection, general form.**  In a run between conflict-free configurations `conf 0` and
`conf L`, in which every token on which they differ only enters these two states, freezing the
agreeing tokens gives a run with the same end points. -/
lemma proj_gen {I : Inst k m}
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hv : Valid I (conf 0)) (hvL : Valid I (conf L))
    (hshut : ∀ t < L, ∀ i s, o t = some (i, s) → conf 0 i ≠ conf L i →
      s = conf 0 i ∨ s = conf L i) :
    IsRun I (projC (conf 0) (conf L) conf) (projO (conf 0) (conf L) o) L := by
  classical
  intro t ht
  have hst := h t ht
  unfold projO
  cases hot : o t with
  | none =>
    rw [hot] at hst
    simp only
    funext j; unfold projC; rw [hst]
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hst
    obtain ⟨hcm, hcu⟩ := hst
    simp only
    by_cases hi : conf 0 i = conf L i
    · simp only [hi, ↓reduceIte]
      funext j; unfold projC
      by_cases hj : conf 0 j = conf L j
      · simp [hj]
      · have hji : j ≠ i := fun e => hj (e ▸ hi)
        simp only [hj, ↓reduceIte]; rw [hcu, Function.update_of_ne hji]
    · simp only [hi, ↓reduceIte]
      refine ⟨⟨?_, hcm.2.1, fun j hji => ?_⟩, ?_⟩
      · unfold projC; simp only [hi, ↓reduceIte]; exact hcm.1
      · unfold projC
        by_cases hj : conf 0 j = conf L j
        · simp only [hj, ↓reduceIte]
          rcases hshut t ht i s hot hi with rfl | rfl
          · rw [← hj]; exact hv _ _ (Ne.symm hji)
          · exact hvL _ _ (Ne.symm hji)
        · simp only [hj, ↓reduceIte]; exact hcm.2.2 j hji
      · funext j; unfold projC
        by_cases hji : j = i
        · subst hji; simp only [hi, ↓reduceIte, Function.update_self]
          rw [hcu, Function.update_self]
        · rw [Function.update_of_ne hji]
          by_cases hj : conf 0 j = conf L j
          · simp [hj]
          · simp only [hj, ↓reduceIte]; rw [hcu, Function.update_of_ne hji]

lemma projO_some {c c' : Conf k m} {o : ℕ → Option (Fin k × Fin m)} {t : ℕ} {i : Fin k}
    {s : Fin m} (hp : projO c c' o t = some (i, s)) : o t = some (i, s) ∧ c i ≠ c' i := by
  unfold projO at hp
  cases hot : o t with
  | none => rw [hot] at hp; exact absurd hp (by simp)
  | some p =>
    obtain ⟨i', s'⟩ := p
    rw [hot] at hp
    simp only at hp
    by_cases hi : c i' = c' i'
    · simp [hi] at hp
    · simp only [hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨rfl, hi⟩

/-- Freezing an agreeing token that moves saves a move. -/
lemma nMoves_projO_lt (c c' : Conf k m) (o : ℕ → Option (Fin k × Fin m)) {L t : ℕ} {i : Fin k}
    {s : Fin m} (ht : t < L) (hot : o t = some (i, s)) (hi : c i = c' i) :
    nMoves (projO c c' o) L < nMoves o L := by
  classical
  rw [nMoves_eq_sum, nMoves_eq_sum]
  apply Finset.sum_lt_sum
  · intro u _
    by_cases hp : projO c c' o u = none
    · simp [hp]
    · obtain ⟨⟨i', s'⟩, hp'⟩ := Option.ne_none_iff_exists'.1 hp
      have := (projO_some hp').1
      simp [hp', this]
  · refine ⟨t, Finset.mem_range.2 ht, ?_⟩
    simp [projO, hot, hi]

/-! ### The freeze lemma -/

/-- **Freeze lemma.**  In a cheapest run from a conflict-free configuration, suppose every token
that is in different states at times `t₁ ≤ t₂` only enters those two states in between.  Then every
token that moves in between is in different states at the two times. -/
theorem freeze {I : Inst k m} (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hval : Valid I (conf 0)) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L)
    (hshut : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → conf t₁ i ≠ conf t₂ i →
      s = conf t₁ i ∨ s = conf t₂ i)
    {t : ℕ} {i : Fin k} {s : Fin m} (ht1 : t₁ ≤ t) (ht2 : t < t₂) (hot : o t = some (i, s)) :
    conf t₁ i ≠ conf t₂ i := by
  intro hag
  set n := t₂ - t₁ with hn
  set cf : ℕ → Conf k m := fun u => conf (t₁ + u) with hcf
  set of : ℕ → Option (Fin k × Fin m) := fun u => o (t₁ + u) with hof
  have e0 : cf 0 = conf t₁ := by simp [hcf]
  have en : cf n = conf t₂ := by simp only [hcf]; rw [show t₁ + n = t₂ by omega]
  have hseg : IsRun I cf of n := by
    intro u hu
    have := h.1 (t₁ + u) (by omega)
    simp only [hcf, hof]
    rw [show t₁ + (u + 1) = t₁ + u + 1 by omega]
    exact this
  have hv1 := valid_run hsym h.1 hval t₁ (by omega)
  have hv2 := valid_run hsym h.1 hval t₂ h2L
  have hP := proj_gen hseg (by rw [e0]; exact hv1) (by rw [en]; exact hv2) (by
    intro u hu j s' hou hj
    rw [e0, en] at hj ⊢
    exact hshut (t₁ + u) (by omega) (by omega) j s' hou hj)
  have r2 : Reach I (cf 0) (cf n) (nMoves (projO (cf 0) (cf n) of) n) :=
    ⟨_, _, n, hP, projC_start _ _, projC_end _ _ _, rfl⟩
  rw [e0, en] at r2
  have r1 := reach_prefix h.1 (a := t₁) (by omega)
  have r3 := reach_suffix h.1 (a := t₂) h2L
  have hmin := h.2 _ (reach_trans (reach_trans r1 r2) r3)
  have hlt := nMoves_projO_lt (cf 0) (cf n) of (L := n) (t := t - t₁) (by omega)
    (by simp only [hof]; rw [show t₁ + (t - t₁) = t by omega]; exact hot)
    (by rw [e0, en]; exact hag)
  rw [e0, en] at hlt
  have c1 : nMoves o L = nMoves o t₂ + nMoves (fun u => o (t₂ + u)) (L - t₂) := by
    have := nMoves_split o t₂ (L - t₂); rwa [show t₂ + (L - t₂) = L by omega] at this
  have c2 : nMoves o t₂ = nMoves o t₁ + nMoves of n := by
    have := nMoves_split o t₁ n; rwa [show t₁ + n = t₂ by omega] at this
  omega

/-- **No loops.**  Every move of a cheapest run from a conflict-free configuration changes the
state of its token. -/
theorem move_changes {I : Inst k m} (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hval : Valid I (conf 0)) {t : ℕ} {i : Fin k} {s : Fin m} (ht : t < L)
    (hot : o t = some (i, s)) : s ≠ conf t i := by
  intro hs
  have hc : conf (t + 1) = conf t := by
    have := h.1 t ht; rw [hot] at this; rw [this.2, hs, Function.update_eq_self]
  refine freeze hsym h hval (t₁ := t) (t₂ := t + 1) (by omega) (by omega) ?_ le_rfl (by omega) hot
    (by rw [hc])
  intro u _ _ j s' _ hj; rw [hc] at hj; exact absurd rfl hj

/-! ### Shuttles and few branching tokens -/

section Shuttle

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  (F : Finset (Fin k)) (T : Fin k → Finset (Fin m))

/-- Every token stays on its state or moves inside `T`. -/
lemma box_gen (h : IsRun I conf o L)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i) {t₁ : ℕ} :
    ∀ d, t₁ + d ≤ L → ∀ i, conf (t₁ + d) i = conf t₁ i ∨
      (conf t₁ i ∈ T i ∧ conf (t₁ + d) i ∈ T i) := by
  intro d
  induction d with
  | zero => intro _ i; exact Or.inl rfl
  | succ d ih =>
    intro hd i
    have hst := h (t₁ + d) (by omega)
    have ih' := ih (by omega) i
    rw [show t₁ + (d + 1) = t₁ + d + 1 by omega]
    cases hot : o (t₁ + d) with
    | none => rw [hot] at hst; rw [show conf (t₁ + d + 1) = conf (t₁ + d) from hst]; exact ih'
    | some p =>
      obtain ⟨j, s⟩ := p
      rw [hot] at hst
      rw [hst.2]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        have hm := hmv (t₁ + d) (by omega) i s hot
        rcases ih' with h1 | h1
        · exact Or.inr ⟨h1 ▸ hm.1, hm.2⟩
        · exact Or.inr ⟨h1.1, hm.2⟩
      · rw [Function.update_of_ne hij]; exact ih'

include F T in
/-- The shuttle condition of the freeze lemma, when `F` agrees at both times. -/
lemma shut_of_agree (h : IsRun I conf o L) (hT : ∀ i ∉ F, (T i).card ≤ 2)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (hF : ∀ i ∈ F, conf t₁ i = conf t₂ i) :
    ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → conf t₁ i ≠ conf t₂ i →
      s = conf t₁ i ∨ s = conf t₂ i := by
  classical
  intro t _ ht2 i s hot hi
  have hiF : i ∉ F := fun hiF => hi (hF i hiF)
  have hb := box_gen T h hmv (t₁ := t₁) (t₂ - t₁) (by omega) i
  rw [show t₁ + (t₂ - t₁) = t₂ by omega] at hb
  rcases hb with h1 | h1
  · exact absurd h1.symm hi
  · exact eq_or_eq_of_card_le_two hi h1.1 h1.2 (hmv t (by omega) i s hot).2 (hT i hiF)

include F T in
/-- **The configuration of `F` does not repeat across an `F`-move.** -/
theorem F_distinct (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h : IsShortest I conf o L) (hval : Valid I (conf 0)) (hT : ∀ i ∉ F, (T i).card ≤ 2)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (hF : ∀ i ∈ F, conf t₁ i = conf t₂ i)
    {t : ℕ} {i : Fin k} {s : Fin m} (ht1 : t₁ ≤ t) (ht2 : t < t₂) (hot : o t = some (i, s))
    (hiF : i ∈ F) : False :=
  freeze hsym h hval h12 h2L (shut_of_agree F T h.1 hT hmv h12 h2L hF) ht1 ht2 hot (hF i hiF)

include F T in
/-- **Between two moves of a shuttle there is an `F`-move.** -/
theorem shuttle_between (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h : IsShortest I conf o L) (hval : Valid I (conf 0)) (hT : ∀ i ∉ F, (T i).card ≤ 2)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i)
    {i : Fin k} (hiF : i ∉ F) {a b : ℕ} (hab : a < b) (hbL : b < L) {sa sb : Fin m}
    (hoa : o a = some (i, sa)) (hob : o b = some (i, sb)) :
    ∃ t, a < t ∧ t < b ∧ ∃ j ∈ F, ∃ s, o t = some (j, s) := by
  classical
  by_contra hno
  push Not at hno
  -- `F` does not move in `[a, b]`
  have hFfix : ∀ j ∈ F, ∀ u, a ≤ u → u ≤ b + 1 → conf u j = conf a j := by
    intro j hj u h1 h2
    apply conf_frozen h.1 (by omega) _ h1
    intro t' ht1 ht2 s' hot'
    by_cases hta : t' = a
    · subst hta; rw [hoa] at hot'; exact hiF ((Prod.mk.inj (Option.some.inj hot')).1 ▸ hj)
    · by_cases htb : t' = b
      · subst htb; rw [hob] at hot'; exact hiF ((Prod.mk.inj (Option.some.inj hot')).1 ▸ hj)
      · exact hno t' (by omega) (by omega) j hj s' hot'
  have hsb : conf (b + 1) i = sb := by
    have := h.1 b hbL; rw [hob] at this; rw [this.2, Function.update_self]
  have hma := hmv a (by omega) i sa hoa
  have hmb := hmv b hbL i sb hob
  by_cases hret : conf (b + 1) i = conf a i
  · exact freeze hsym h hval (t₁ := a) (t₂ := b + 1) (by omega) (by omega)
      (shut_of_agree F T h.1 hT hmv (by omega) (by omega)
        (fun j hj => (hFfix j hj (b + 1) (by omega) le_rfl).symm)) le_rfl (by omega) hoa hret.symm
  · have hcb : conf b i = conf a i := by
      have h3 := eq_or_eq_of_card_le_two (Ne.symm hret) hma.1 (hsb ▸ hmb.2) hmb.1 (hT i hiF)
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd (hsb ▸ h3).symm (move_changes hsym h hval hbL hob)
    exact freeze hsym h hval (t₁ := a) (t₂ := b) (by omega) (by omega)
      (shut_of_agree F T h.1 hT hmv (by omega) (by omega)
        (fun j hj => (hFfix j hj b (by omega) (by omega)).symm)) le_rfl hab hoa hcb.symm

end Shuttle

/-! ### Counting -/

section Count

open Classical

/-- The steps among the first `n` that move a token of `F`. -/
noncomputable def fMoves (F : Finset (Fin k)) (o : ℕ → Option (Fin k × Fin m)) (n : ℕ) :
    Finset ℕ :=
  (Finset.range n).filter (fun t => ∃ j ∈ F, ∃ s, o t = some (j, s))

/-- The steps among the first `n` that move token `i`. -/
noncomputable def tMoves (i : Fin k) (o : ℕ → Option (Fin k × Fin m)) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun t => ∃ s, o t = some (i, s))

lemma nMoves_le_parts (F : Finset (Fin k)) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    nMoves o L ≤ (fMoves F o L).card + ∑ i ∈ Finset.univ \ F, (tMoves i o L).card := by
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      fMoves F o L ∪ (Finset.univ \ F).biUnion (fun i => tMoves i o L) := by
    intro t ht
    obtain ⟨htL, hne⟩ := Finset.mem_filter.1 ht
    obtain ⟨⟨j, s⟩, hjs⟩ := Option.ne_none_iff_exists'.1 hne
    by_cases hj : j ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨htL, j, hj, s, hjs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨j, by simp [hj], Finset.mem_filter.2 ⟨htL, s, hjs⟩⟩)
  have h1 : nMoves o L = ((Finset.range L).filter (fun t => o t ≠ none)).card := by
    unfold nMoves; congr 1
  rw [h1]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  (F : Finset (Fin k)) (T : Fin k → Finset (Fin m))

include F T in
/-- **Few `F`-moves**: at most `∏_{i ∈ F} (|T i| + 1)`. -/
theorem card_fMoves_le (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h : IsShortest I conf o L) (hval : Valid I (conf 0)) (hT : ∀ i ∉ F, (T i).card ≤ 2)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i) :
    (fMoves F o L).card ≤ ∏ i, (if i ∈ F then (T i).card + 1 else 1) := by
  set A : ∀ _ : Fin k, Finset (Fin m) :=
    fun i => if i ∈ F then insert (conf 0 i) (T i) else {conf 0 i} with hA
  set g : ℕ → Conf k m := fun t i => if i ∈ F then conf t i else conf 0 i with hg
  have hmap : ∀ t ∈ fMoves F o L, g t ∈ Fintype.piFinset A := by
    intro t ht
    have htL := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    refine Fintype.mem_piFinset.2 (fun i => ?_)
    simp only [hg, hA]
    split_ifs with hi
    · rcases box_gen T h.1 hmv (t₁ := 0) t (by omega) i with h1 | h1
      · rw [Nat.zero_add] at h1; rw [h1]; exact Finset.mem_insert_self _ _
      · rw [Nat.zero_add] at h1; exact Finset.mem_insert_of_mem h1.2
    · exact Finset.mem_singleton_self _
  have hinj : Set.InjOn g (fMoves F o L) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.1 ha; have hb' := Finset.mem_filter.1 hb
    rw [Finset.mem_range] at ha' hb'
    have hagree : ∀ i ∈ F, conf a i = conf b i := by
      intro i hi
      have := congrFun hab i
      simp only [hg, hi, ↓reduceIte] at this
      exact this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨j, hj, s, hjs⟩ := ha'.2
      exact F_distinct F T hsym h hval hT hmv hlt.le hb'.1.le hagree le_rfl hlt hjs hj
    · obtain ⟨j, hj, s, hjs⟩ := hb'.2
      exact F_distinct F T hsym h hval hT hmv hlt.le ha'.1.le
        (fun i hi => (hagree i hi).symm) le_rfl hlt hjs hj
  refine (Finset.card_le_card_of_injOn g hmap hinj).trans ?_
  rw [Fintype.card_piFinset]
  apply Finset.prod_le_prod
  intro i _
  simp only [hA]
  split_ifs
  · exact Finset.card_insert_le _ _
  · simp

include F T in
/-- **A shuttle moves at most once more than `F`.** -/
theorem card_tMoves_le (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h : IsShortest I conf o L) (hval : Valid I (conf 0)) (hT : ∀ i ∉ F, (T i).card ≤ 2)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i)
    {i : Fin k} (hiF : i ∉ F) : (tMoves i o L).card ≤ (fMoves F o L).card + 1 := by
  set φ : ℕ → ℕ := fun t => (fMoves F o t).card with hφ
  have hmono : ∀ a b, a ≤ b → fMoves F o a ⊆ fMoves F o b := by
    intro a b hab t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by rw [Finset.mem_range] at h1; omega), h2⟩
  have hmap : ∀ t ∈ tMoves i o L, φ t ∈ Finset.range ((fMoves F o L).card + 1) := by
    intro t ht
    have htL := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (hmono t L htL.le)))
  have hlt : ∀ a ∈ tMoves i o L, ∀ b ∈ tMoves i o L, a < b → φ a < φ b := by
    intro a ha b hb hab
    obtain ⟨haL, sa, hsa⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbL, sb, hsb⟩ := Finset.mem_filter.1 hb
    rw [Finset.mem_range] at haL hbL
    obtain ⟨f, hf1, hf2, j, hj, s, hjs⟩ :=
      shuttle_between F T hsym h hval hT hmv hiF hab hbL hsa hsb
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨hmono a b hab.le, fun he => ?_⟩
    have hfb : f ∈ fMoves F o b := Finset.mem_filter.2 ⟨Finset.mem_range.2 hf2, j, hj, s, hjs⟩
    rw [← he] at hfb
    have := Finset.mem_range.1 (Finset.mem_filter.1 hfb).1
    omega
  have hinj : Set.InjOn φ (tMoves i o L) := by
    intro a ha b hb he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd he (hlt a ha b hb h1).ne
    · exact absurd he (hlt b hb a ha h1).ne'
  have := Finset.card_le_card_of_injOn φ hmap hinj
  rwa [Finset.card_range] at this

include F T in
/-- **Shuttle bound.**  If every token outside `F` moves only inside a set `T i` of at most two
states, a cheapest run from a conflict-free configuration has at most
`(k + 1) · (∏_{i ∈ F} (|T i| + 1) + 1)` moves. -/
theorem shuttle_bound (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h : IsShortest I conf o L) (hval : Valid I (conf 0)) (hT : ∀ i ∉ F, (T i).card ≤ 2)
    (hmv : ∀ t < L, ∀ i s, o t = some (i, s) → conf t i ∈ T i ∧ s ∈ T i) :
    nMoves o L ≤ (k + 1) * (∏ i, (if i ∈ F then (T i).card + 1 else 1) + 1) := by
  set D := (fMoves F o L).card with hD
  set P := ∏ i, (if i ∈ F then (T i).card + 1 else 1) with hP
  have hDP : D ≤ P := card_fMoves_le F T hsym h hval hT hmv
  have hparts := nMoves_le_parts F o L
  have hsum : ∑ i ∈ Finset.univ \ F, (tMoves i o L).card ≤ (Finset.univ \ F).card * (D + 1) := by
    rw [← Finset.sum_const_nat (m := D + 1) (fun _ _ => rfl)]
    exact Finset.sum_le_sum (fun i hi =>
      card_tMoves_le F T hsym h hval hT hmv (Finset.mem_sdiff.1 hi).2)
  have hcard : (Finset.univ \ F).card ≤ k :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have h1 : (Finset.univ \ F).card * (D + 1) ≤ k * (D + 1) := Nat.mul_le_mul_right _ hcard
  have h2 : (k + 1) * (D + 1) ≤ (k + 1) * (P + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (k + 1) * (D + 1) = k * (D + 1) + (D + 1) := Nat.succ_mul _ _
  omega

end Count

/-! ### Blocks with few branching tokens -/

/-- The instance restricted to region-`r` moves. -/
def Inst.restr (I : Inst k m) (reg : Fin m → Fin q) (r : Fin q) : Inst k m where
  owner := I.owner
  twin := I.twin
  edge g h := I.edge g h ∧ RegMove I reg r g h

lemma reach_of_restr {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q} {c c' : Conf k m}
    {N : ℕ} (hR : Reach (I.restr reg r) c c' N) : Reach I c c' N := by
  obtain ⟨conf, o, L, hr, h0, hL, hN⟩ := hR
  refine ⟨conf, o, L, fun t ht => ?_, h0, hL, hN⟩
  have := hr t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    exact ⟨⟨this.1.1.1, this.1.2.1, this.1.2.2⟩, this.2⟩

lemma restr_of_regReach {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q} {c c' : Conf k m}
    {N : ℕ} (hR : RegReach I reg r c c' N) : Reach (I.restr reg r) c c' N := by
  obtain ⟨conf, o, L, hr, h0, hL, hN, hreg⟩ := hR
  refine ⟨conf, o, L, fun t ht => ?_, h0, hL, hN⟩
  have := hr t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    exact ⟨⟨⟨this.1.1, hreg t ht i s hot⟩, this.1.2.1, this.1.2.2⟩, this.2⟩

/-- A reachable configuration is reachable by a cheapest run. -/
lemma exists_shortest {I : Inst k m} {c c' : Conf k m} {N : ℕ} (hR : Reach I c c' N) :
    ∃ conf o L, IsShortest I conf o L ∧ conf 0 = c ∧ conf L = c' ∧ nMoves o L ≤ N := by
  classical
  have hex : ∃ n, Reach I c c' n := ⟨N, hR⟩
  obtain ⟨conf, o, L, hr, h0, hL, hN⟩ := Nat.find_spec hex
  refine ⟨conf, o, L, ⟨hr, fun n hn => ?_⟩, h0, hL, hN ▸ Nat.find_min' hex hR⟩
  rw [h0, hL] at hn
  exact hN ▸ Nat.find_min' hex hn

/-- **Region questions with few branching tokens.** -/
theorem regReach_few {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q}
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s) {c c' : Conf k m} {N : ℕ}
    (hR : RegReach I reg r c c' N) (hv : Valid I c) (hown : ∀ j, I.owner (c j) = j)
    (F : Finset (Fin k)) (hT : ∀ i ∉ F, (regStates I reg r i).card ≤ 2) :
    ∃ N', N' ≤ (k + 1) * (∏ i, (if i ∈ F then (regStates I reg r i).card + 1 else 1) + 1) ∧
      Reach I c c' N' := by
  obtain ⟨conf, o, L, h, h0, hL, -⟩ := exists_shortest (restr_of_regReach hR)
  subst h0; subst hL
  have hsym' : ∀ s s', (I.restr reg r).twin s = some s' → (I.restr reg r).twin s' = some s :=
    hsym
  have hval : Valid (I.restr reg r) (conf 0) := hv
  have howt := owner_conf (I := I.restr reg r) h.1 hown
  have hmv : ∀ t < L, ∀ i s, o t = some (i, s) →
      conf t i ∈ regStates I reg r i ∧ s ∈ regStates I reg r i := by
    intro t ht i s hot
    have hst := h.1 t ht
    rw [hot] at hst
    have hrm := hst.1.1.2
    exact ⟨mem_regStates.2 ⟨hrm.1, hrm.2.2.1, howt t ht.le i⟩,
      mem_regStates.2 ⟨hrm.2.1, hrm.2.2.2, hst.1.2.1⟩⟩
  exact ⟨_, shuttle_bound F (regStates I reg r) hsym' h hval hT hmv,
    reach_of_restr ⟨conf, o, L, h.1, rfl, rfl, rfl⟩⟩

/-- **Block reduction with few branching tokens.**  A region contributes
`(k + 1) · (∏_{i branching} (n_{r,i} + 1) + 1)`, where a token is branching in region `r` if it
owns more than two region-`r` states. -/
theorem block_bound_few {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (hsep : Separated I reg) (hval : Valid I (conf 0)) :
    nMoves o L ≤ m + (m + 1) * ∑ r, (k + 1) * (∏ i, (if 2 < (regStates I reg r i).card then
      (regStates I reg r i).card + 1 else 1) + 1) := by
  classical
  refine block_bound_run h hown hsym hreg hsep _ (fun r a ha c' N hR => ?_)
  set F : Finset (Fin k) := Finset.univ.filter (fun i => 2 < (regStates I reg r i).card) with hF
  obtain ⟨N', hN', hR'⟩ := regReach_few hsym hR (valid_run hsym h.1 hval a ha)
    (owner_conf h.1 hown a ha) F (fun i hi => by
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi)
  refine ⟨N', le_trans hN' (le_of_eq ?_), hR'⟩
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  simp [hF]

end MX
