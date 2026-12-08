import StripsOneOne.MXLive
import StripsOneOne.Targets

/-!
# Theorem F: cheapest MX runs are polynomial in their new moves (HANDOFF.md §21)

Fix a run.  A move at time `t` (`o t = some (z, s)`) leaves `p := conf t z`.  It is **new**
(`NewMove`) unless it repeats `z`'s latest earlier departure from `p` (`Repeats`): it is the first
departure of `z` from `p`, or the latest earlier departure of `z` from `p` went to a state `≠ s`
(a *choice change*).  `newMoves conf o L` counts the new moves at times `< L`.

* `nMoves_le_of_pred`: the segmentation of `nMoves_le_of_seg` at the times of an arbitrary
  predicate.
* **`functional_bound`**: if every token's digraph is functional (`Inst.Functional`), a cheapest
  run has at most `(m + 1)·(m(2k − 1) + 1)` moves.  A state is *cyclic* if it lies on a cycle of the
  successor function `Inst.fsucc`, else a *tail* state.  A token leaves each tail state at most once
  (`cyc_of_return`), so there are at most `m` moves out of tail states.  Between two of them every
  token on a cyclic state runs around its cycle and every token on a tail state stands still, so
  Theorem E on live states (`segment_bound`) bounds each segment.
* **`theoremF`**: a cheapest run has at most
  `(newMoves + 1)·((m + 1)·(m(2k − 1) + 1) + 1)` moves.  Inside a segment without new moves all
  departures of a token from one state go to the same target, so restricting the arcs to those used
  in the segment (`Inst.restrictEdges`) gives a functional instance in which the segment is a
  cheapest run.
* **`polyBound_of_newMoveBound`**: a polynomial bound on the new moves of cheapest runs
  (`NewMoveBound`) gives the MX target `PolyBound`.  So bounding choice changes is the formal core
  of MX.
-/

namespace MX

variable {k m : ℕ}

/-! ### Functional instances -/

/-- Every token's digraph is functional: a state has at most one successor among the states of its
own token. -/
def Inst.Functional (I : Inst k m) : Prop :=
  ∀ s s₁ s₂, I.edge s s₁ → I.edge s s₂ → I.owner s₁ = I.owner s → I.owner s₂ = I.owner s →
    s₁ = s₂

open Classical in
/-- The successor of a state in its token's digraph (the state itself if there is none). -/
noncomputable def Inst.fsucc (I : Inst k m) (s : Fin m) : Fin m :=
  if h : ∃ s', I.edge s s' ∧ I.owner s' = I.owner s then h.choose else s

lemma Inst.owner_fsucc (I : Inst k m) (s : Fin m) : I.owner (I.fsucc s) = I.owner s := by
  unfold Inst.fsucc
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

lemma Inst.owner_iterate_fsucc (I : Inst k m) (n : ℕ) (s : Fin m) :
    I.owner (I.fsucc^[n] s) = I.owner s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', I.owner_fsucc, ih]

lemma Inst.fsucc_eq {I : Inst k m} (hF : I.Functional) {s s' : Fin m} (he : I.edge s s')
    (ho : I.owner s' = I.owner s) : s' = I.fsucc s := by
  unfold Inst.fsucc
  split_ifs with h
  · exact hF _ _ _ he h.choose_spec.1 ho h.choose_spec.2
  · exact absurd ⟨s', he, ho⟩ h

/-- `s` lies on a cycle of `f`. -/
def IsCyc (f : Fin m → Fin m) (s : Fin m) : Prop := ∃ j, 0 < j ∧ f^[j] s = s

/-- Iterating along a cycle of length `j` only matters modulo `j`. -/
lemma iterate_mod_of_fixed {f : Fin m → Fin m} {x : Fin m} {j : ℕ} (hj : f^[j] x = x) (d : ℕ) :
    f^[d % j] x = f^[d] x := by
  conv_rhs => rw [← Nat.mod_add_div d j, Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_fixed hj]

/-- Two different states on the cycle of `p` lie on every return to each other. -/
lemma onEveryReturn_of_orbit {f : Fin m → Fin m} {p : Fin m} (hp : IsCyc f p) {x y : ℕ}
    (hne : f^[x] p ≠ f^[y] p) : OnEveryReturn f (f^[y] p) (f^[x] p) := by
  obtain ⟨ℓ, hℓ, hpℓ⟩ := hp
  have hper : f^[ℓ * y] p = p := by
    rw [Function.iterate_mul, Function.iterate_fixed hpℓ]
  have hback : f^[ℓ * y - y] (f^[y] p) = p := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left y hℓ)]
    exact hper
  have hs : f^[x] p = f^[x + (ℓ * y - y)] (f^[y] p) := by
    rw [Function.iterate_add_apply, hback]
  intro j hj hjs
  refine ⟨(x + (ℓ * y - y)) % j, ?_, Nat.mod_lt _ hj, ?_⟩
  · rcases Nat.eq_zero_or_pos ((x + (ℓ * y - y)) % j) with h0 | h0
    · exfalso
      apply hne
      rw [hs, ← iterate_mod_of_fixed hjs (x + (ℓ * y - y)), h0, Function.iterate_zero_apply]
    · exact h0
  · rw [iterate_mod_of_fixed hjs, ← hs]

/-- Along a run of a functional instance, a token is at `fsucc^[j] (conf a z)` after `j` moves. -/
theorem run_iter {I : Inst k m} (hF : I.Functional) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (z : Fin k) {a : ℕ} :
    ∀ t, a ≤ t → t ≤ L → conf t z = I.fsucc^[zMoves o z a t] (conf a z) := by
  intro t hat htL
  induction t, hat using Nat.le_induction with
  | base => simp [zMoves]
  | succ t hat ih =>
    rw [zMoves_succ o z hat]
    have hmv := h t (by omega)
    have ih := ih (by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hmv
      simp only [reduceCtorEq, exists_false, ite_false, add_zero]
      rw [hmv, ih]
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hmv
      by_cases hiz : i = z
      · subst hiz
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq', ite_true]
        rw [hmv.2, Function.update_self, Function.iterate_succ_apply', ← ih]
        exact I.fsucc_eq hF hmv.1.1 (by rw [hmv.1.2.1, hown t (by omega)])
      · have : ¬ ∃ s', some (i, s) = some (z, s') := by
          rintro ⟨s', hs'⟩
          exact hiz (Prod.ext_iff.1 (Option.some_inj.1 hs')).1
        rw [ite_eq_right_iff.2 (fun h => absurd h this), hmv.2,
          Function.update_of_ne (Ne.symm hiz), ih]
        rfl

/-- A token that leaves a state and later is on it again has gone around a cycle. -/
lemma cyc_of_return {I : Inst k m} (hF : I.Functional) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {z : Fin k} {t₁ t₂ : ℕ} (h12 : t₁ < t₂)
    (ht₂ : t₂ ≤ L) {s : Fin m} (hot : o t₁ = some (z, s)) (hc : conf t₂ z = conf t₁ z) :
    IsCyc I.fsucc (conf t₁ z) := by
  classical
  refine ⟨zMoves o z t₁ t₂, ?_, ?_⟩
  · unfold zMoves
    exact Finset.card_pos.2 ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, h12⟩, s, hot⟩⟩
  · rw [← run_iter hF h hown z t₂ h12.le ht₂, hc]

/-! ### Segmentation at an arbitrary predicate -/

/-- If every segment free of `P`-times costs at most `E`, a run costs at most
`(#P-times + 1)·(E + 1)`. -/
theorem nMoves_le_of_pred (P : ℕ → Prop) [DecidablePred P] {o : ℕ → Option (Fin k × Fin m)}
    {L E : ℕ}
    (hseg : ∀ a b, a ≤ b → b ≤ L → (∀ r, a ≤ r → r < b → ¬ P r) → segMoves o a b ≤ E) :
    nMoves o L ≤ (((Finset.range L).filter P).card + 1) * (E + 1) := by
  have key : ∀ n a, a ≤ L → ((Finset.Ico a L).filter P).card ≤ n →
      segMoves o a L ≤ (n + 1) * (E + 1) := by
    intro n
    induction n with
    | zero =>
      intro a ha hc
      have h0 : ∀ r, a ≤ r → r < L → ¬ P r := by
        intro r h1 h2 hP
        have : 0 < ((Finset.Ico a L).filter P).card :=
          Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hP⟩⟩
        omega
      have := hseg a L ha le_rfl h0
      nlinarith
    | succ n ih =>
      intro a ha hc
      by_cases hall : ∀ r, a ≤ r → r < L → ¬ P r
      · have := hseg a L ha le_rfl hall; nlinarith
      · push Not at hall
        set F := (Finset.Ico a L).filter P with hF
        have hne : F.Nonempty := by
          obtain ⟨r, h1, h2, hP⟩ := hall
          exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hP⟩⟩
        obtain ⟨r, hrF, hrmin⟩ : ∃ r ∈ F, ∀ u ∈ F, r ≤ u :=
          ⟨F.min' hne, F.min'_mem hne, fun u hu => F.min'_le u hu⟩
        obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hrF
        rw [Finset.mem_Ico] at hr1
        have hbefore : ∀ u, a ≤ u → u < r → ¬ P u := by
          intro u h1 h2 hP
          have := hrmin u (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, hP⟩)
          omega
        have hlt : ((Finset.Ico (r + 1) L).filter P).card < F.card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨r, hrF, ?_⟩
          · intro u hu
            simp only [hF, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
            exact ⟨⟨by omega, hu.1.2⟩, hu.2⟩
          · simp
        have e1 := hseg a r hr1.1 (by omega) hbefore
        have e2 := segMoves_one (o := o) r
        have e3 := ih (r + 1) (by omega) (by omega)
        have g1 := segMoves_split (o := o) hr1.1 (show r ≤ r + 1 by omega)
        have g2 := segMoves_split (o := o) (show a ≤ r + 1 by omega) (show r + 1 ≤ L by omega)
        nlinarith
  have := key ((Finset.range L).filter P).card 0 (Nat.zero_le L)
    (le_of_eq (by rw [Finset.range_eq_Ico]))
  have e : nMoves o L = segMoves o 0 L := by
    unfold nMoves segMoves; rw [Finset.range_eq_Ico]
  rw [e]; exact this

/-! ### Functional instances are polynomial -/

/-- **Functional instances.**  If every token's digraph is functional, a cheapest run has at most
`(m + 1)·(m(2k − 1) + 1)` moves. -/
theorem functional_bound {I : Inst k m} (hI : I.SymmTwin) (hF : I.Functional)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ (m + 1) * (m * (2 * k - 1) + 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  -- the moves out of tail states
  set P : ℕ → Prop := fun t => ∃ i s, o t = some (i, s) ∧ ¬ IsCyc I.fsucc (conf t i) with hP
  have hcount : ((Finset.range L).filter P).card ≤ m := by
    calc ((Finset.range L).filter P).card
        ≤ ((Finset.univ : Finset (Fin m)).image some).card := by
          apply Finset.card_le_card_of_injOn (fun t => (o t).map (fun x => conf t x.1))
          · intro t ht
            obtain ⟨_, i, s, hot, _⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
            exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨conf t i, Finset.mem_univ _, by simp [hot]⟩)
          · intro t₁ ht₁ t₂ ht₂ heq
            obtain ⟨ht₁L, i₁, s₁, hot₁, hc₁⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht₁)
            obtain ⟨ht₂L, i₂, s₂, hot₂, hc₂⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht₂)
            rw [Finset.mem_range] at ht₁L ht₂L
            simp only [hot₁, hot₂, Option.map_some, Option.some.injEq] at heq
            have hi : i₁ = i₂ := by
              rw [← hownt t₁ (by omega) i₁, ← hownt t₂ (by omega) i₂, heq]
            subst hi
            rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
            · exact absurd (cyc_of_return hF h.1 hownt hlt (by omega) hot₁ heq.symm) hc₁
            · exact heq'
            · exact absurd (cyc_of_return hF h.1 hownt hgt (by omega) hot₂ heq) hc₂
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  refine le_trans (nMoves_le_of_pred P (E := m * (2 * k - 1)) ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro a b hab hbL hno
  -- tokens on tail states stand still
  have hstay : ∀ z, ¬ IsCyc I.fsucc (conf a z) → ∀ r, a ≤ r → r ≤ b → conf r z = conf a z := by
    intro z hz r har hrb
    induction r, har using Nat.le_induction with
    | base => rfl
    | succ r har ih =>
      have ih := ih (by omega)
      have hst := h.1 r (by omega)
      cases hot : o r with
      | none => rw [hot] at hst; rw [hst, ih]
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hst
        by_cases hiz : i = z
        · exact (hno r har (by omega) ⟨i, s, hot, by rw [hiz, ih]; exact hz⟩).elim
        · rw [hst.2, Function.update_of_ne (Ne.symm hiz), ih]
  -- live sets: the cycle of a token on a cyclic state, the state of a token on a tail state
  set St' : Fin k → Set (Fin m) := fun z => if IsCyc I.fsucc (conf a z) then
    {s | ∃ n, I.fsucc^[n] (conf a z) = s} else {conf a z} with hSt'
  have hin : ∀ r, a ≤ r → r ≤ b → ∀ z, conf r z ∈ St' z := by
    intro r h1 h2 z
    by_cases hc : IsCyc I.fsucc (conf a z)
    · simp only [hSt', hc, ite_true, Set.mem_ofPred_eq]
      exact ⟨zMoves o z a r, (run_iter hF h.1 hownt z r h1 (by omega)).symm⟩
    · simp only [hSt', hc, ite_false, Set.mem_singleton_iff]
      exact hstay z hc r h1 h2
  have hstO : ∀ z, ∀ s ∈ St' z, I.owner s = z := by
    intro z s hs
    by_cases hc : IsCyc I.fsucc (conf a z)
    · simp only [hSt', hc, ite_true, Set.mem_ofPred_eq] at hs
      obtain ⟨n, rfl⟩ := hs
      rw [I.owner_iterate_fsucc, hownt a (by omega) z]
    · simp only [hSt', hc, ite_false, Set.mem_singleton_iff] at hs
      rw [hs]; exact hownt a (by omega) z
  have hfol : ∀ z s s', s ∈ St' z → s' ∈ St' z → I.edge s s' → I.owner s = z →
      s' = (fun _ => I.fsucc) z s := by
    intro z s s' _ hs' he hos
    exact I.fsucc_eq hF he (by rw [hstO z s' hs', hos])
  have hcyc : ∀ z, ∀ s ∈ St' z, ∀ s' ∈ St' z, s ≠ s' →
      OnEveryReturn ((fun _ => I.fsucc) z) s' s := by
    intro z s hs s' hs' hne
    by_cases hc : IsCyc I.fsucc (conf a z)
    · simp only [hSt', hc, ite_true, Set.mem_ofPred_eq] at hs hs'
      obtain ⟨x, rfl⟩ := hs
      obtain ⟨y, rfl⟩ := hs'
      exact onEveryReturn_of_orbit hc hne
    · simp only [hSt', hc, ite_false, Set.mem_singleton_iff] at hs hs'
      exact absurd (hs.trans hs'.symm) hne
  obtain ⟨N, hN, hr⟩ := segment_bound hI h.1 hownt hvalt St' (fun _ => I.fsucc) hstO hfol hcyc
    hab hbL hin
  exact le_trans (segMoves_le_of_reach h hab hbL hr) hN

/-! ### New moves -/

/-- The move `(z, s)` at time `t` repeats `z`'s latest earlier departure from `conf t z`: some
earlier move of `z` left that state for `s`, and `z` did not leave it in between. -/
def Repeats (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) (z : Fin k)
    (s : Fin m) : Prop :=
  ∃ u < t, o u = some (z, s) ∧ conf u z = conf t z ∧
    ∀ v, u < v → v < t → ∀ s', o v = some (z, s') → conf v z ≠ conf t z

/-- A *new* move: the first departure of its token from its state, or a choice change (the latest
earlier departure from that state went elsewhere). -/
def NewMove (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : Prop :=
  ∃ z s, o t = some (z, s) ∧ ¬ Repeats conf o t z s

open Classical in
/-- The number of new moves among the first `L` steps. -/
noncomputable def newMoves (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (NewMove conf o)).card

/-- Keep only the arcs satisfying `E`. -/
def Inst.restrictEdges (I : Inst k m) (E : Fin m → Fin m → Prop) : Inst k m :=
  { owner := I.owner, twin := I.twin, edge := fun s s' => I.edge s s' ∧ E s s' }

lemma isRun_of_restrictEdges {I : Inst k m} {E : Fin m → Fin m → Prop} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun (I.restrictEdges E) conf o L) :
    IsRun I conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    exact ⟨⟨this.1.1.1, this.1.2.1, this.1.2.2⟩, this.2⟩

lemma isRun_restrictEdges {I : Inst k m} {E : Fin m → Fin m → Prop} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hE : ∀ t < L, ∀ i s, o t = some (i, s) → E (conf t i) s) :
    IsRun (I.restrictEdges E) conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    obtain ⟨⟨he, ho, htw⟩, hnext⟩ := this
    exact ⟨⟨⟨he, hE t ht i s hot⟩, ho, htw⟩, hnext⟩

/-- **Theorem F.**  A cheapest run has at most `(N + 1)·((m + 1)·(m(2k − 1) + 1) + 1)` moves, where
`N` is the number of its new moves (first departures and choice changes). -/
theorem theoremF {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ (newMoves conf o L + 1) * ((m + 1) * (m * (2 * k - 1) + 1) + 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  apply nMoves_le_of_pred (NewMove conf o)
  intro a b hab hbL hno
  -- inside the segment all departures of a token from one state go to the same target
  have hsame : ∀ r₂ r₁ z s₁ s₂, a ≤ r₁ → r₁ < r₂ → r₂ < b → o r₁ = some (z, s₁) →
      o r₂ = some (z, s₂) → conf r₁ z = conf r₂ z → s₁ = s₂ := by
    intro r₂
    induction r₂ using Nat.strong_induction_on with
    | _ r₂ ih =>
    intro r₁ z s₁ s₂ h1 h2 h3 ho1 ho2 hc
    have hrep : Repeats conf o r₂ z s₂ := by
      by_contra hc'
      exact hno r₂ (by omega) h3 ⟨z, s₂, ho2, hc'⟩
    obtain ⟨u, hu, hou, hcu, hbet⟩ := hrep
    rcases lt_trichotomy r₁ u with hlt | heq | hgt
    · exact ih u hu r₁ z s₁ s₂ h1 hlt (by omega) ho1 hou (hc.trans hcu.symm)
    · subst heq
      rw [ho1] at hou
      exact (Prod.ext_iff.1 (Option.some_inj.1 hou)).2
    · exact absurd hc (hbet r₁ hgt h2 s₁ ho1)
  -- the arcs used in the segment
  set E : Fin m → Fin m → Prop := fun s s' =>
    ∃ r, a ≤ r ∧ r < b ∧ conf r (I.owner s) = s ∧ o r = some (I.owner s, s') with hE
  set I' := I.restrictEdges E with hI'
  have hF : I'.Functional := by
    intro s s₁ s₂ he₁ he₂ _ _
    obtain ⟨_, r₁, h11, h12, hc1, ho1⟩ := he₁
    obtain ⟨_, r₂, h21, h22, hc2, ho2⟩ := he₂
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact hsame r₂ r₁ _ s₁ s₂ h11 hlt h22 ho1 ho2 (hc1.trans hc2.symm)
    · subst heq
      rw [ho1] at ho2
      exact (Prod.ext_iff.1 (Option.some_inj.1 ho2)).2
    · exact (hsame r₁ r₂ _ s₂ s₁ h21 hgt h12 ho2 ho1 (hc2.trans hc1.symm)).symm
  -- the shifted segment is a cheapest run of the restricted instance
  set len := b - a
  have hrun : IsRun I (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    intro r hr
    have := h.1 (a + r) (by omega)
    simp only [show a + (r + 1) = a + r + 1 by omega]
    exact this
  have hrun' : IsRun I' (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    refine isRun_restrictEdges hrun (fun r hr i s hot => ?_)
    have ho : I.owner (conf (a + r) i) = i := hownt (a + r) (by omega) i
    refine ⟨a + r, by omega, by omega, ?_, ?_⟩
    · simp only [ho]
    · simp only [ho]; exact hot
  have hsh' : IsShortest I' (fun r => conf (a + r)) (fun r => o (a + r)) len := by
    refine ⟨hrun', fun N hN => ?_⟩
    obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := hN
    have hR : Reach I (conf a) (conf b) N := by
      refine ⟨cf, of, Lf, isRun_of_restrictEdges hrf, ?_, ?_, hNf⟩
      · rw [h0f]; simp
      · rw [hLf]; simp only [len]; rw [show a + (b - a) = b by omega]
    have := segMoves_le_of_reach h hab hbL hR
    rw [nMoves_shift o a b hab]
    exact this
  have hb := functional_bound (I := I') hI hF hsh'
    (fun z => by show I.owner (conf (a + 0) z) = z; rw [Nat.add_zero]; exact hownt a (by omega) z)
    (by show Valid I (conf (a + 0)); rw [Nat.add_zero]; exact hvalt a (by omega))
  rw [← nMoves_shift o a b hab]
  exact hb

/-! ### The core of MX: bounding choice changes -/

/-- Cheapest runs (from valid configurations, tokens on their own states) have at most `q m k` new
moves. -/
def NewMoveBound (q : ℕ → ℕ → ℕ) : Prop :=
  ∀ k m (I : Inst k m), I.SymmTwin → ∀ (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (L : ℕ), IsShortest I conf o L → Valid I (conf 0) → (∀ j, I.owner (conf 0 j) = j) →
    newMoves conf o L ≤ q m k

/-- **Bounding new moves bounds MX.**  A bound `q` on the new moves of cheapest runs gives the MX
target `PolyBound` with `(q m k + 1)·((m + 1)·(m(2k − 1) + 1) + 1)`. -/
theorem polyBound_of_newMoveBound {q : ℕ → ℕ → ℕ} (hq : NewMoveBound q) :
    PolyBound (fun m k => (q m k + 1) * ((m + 1) * (m * (2 * k - 1) + 1) + 1)) := by
  intro k m I hI conf o L h hv h0
  exact le_trans (theoremF hI h h0 hv)
    (Nat.mul_le_mul_right _ (by have := hq k m I hI conf o L h hv h0; omega))

end MX
