import StripsOneOne.Targets

/-!
# Private tracks: Theorem C′, token-game side (HANDOFF.md §12)

The *literal graph* of a task has an arc `p → e` for every action `p → e`.  A task has *private
tracks* (`Task.PrivateTrack`) if no weak component of the literal graph contains two goal literals.

Moves keep a token inside its weak component, and splits add one (`ccount_next`).  So the number of
tokens in a component never decreases (`ccount_mono`), and a split leaves at least two tokens in its
component (`split_two`).  With private tracks the goal has at most one literal per component, hence
(**Theorem C′**, token-game side):
* `no_split`: a TG solution of a private-track task has no splits;
* `ccount_conf`: every configuration of it holds exactly as many tokens in each component as the
  goal, i.e. one token in each goal component and none elsewhere.

So a private-track TG solution is a run of one token per goal component, each moving inside its own
component, and two tokens interact only through twin literals: an MX run (HANDOFF §13).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- An arc `p → e` of the literal graph: some action has precondition `p` and effect `e`. -/
def Task.Arc (T : Task n) (l l' : Lit n) : Prop := ∃ a ∈ T.acts, a.pre = l ∧ a.eff = l'

/-- Weak connectivity in the literal graph. -/
def Task.Conn (T : Task n) : Lit n → Lit n → Prop := Relation.EqvGen T.Arc

/-- **Private tracks**: no weak component of the literal graph contains two goal literals. -/
def Task.PrivateTrack (T : Task n) : Prop :=
  ∀ g ∈ T.goal, ∀ g' ∈ T.goal, T.Conn g g' → g = g'

lemma Task.conn_refl (T : Task n) (l : Lit n) : T.Conn l l := Relation.EqvGen.refl l

lemma Task.conn_trans {T : Task n} {a b c : Lit n} (h₁ : T.Conn a b) (h₂ : T.Conn b c) :
    T.Conn a c := Relation.EqvGen.trans _ _ _ h₁ h₂

lemma Task.conn_symm {T : Task n} {a b : Lit n} (h : T.Conn a b) : T.Conn b a :=
  Relation.EqvGen.symm _ _ h

/-- The precondition and the effect of an action lie in one component. -/
lemma Task.conn_act {T : Task n} {a : Act n} (ha : a ∈ T.acts) : T.Conn a.pre a.eff :=
  Relation.EqvGen.rel _ _ ⟨a, ha, rfl, rfl⟩

open Classical in
/-- The number of tokens of `P` in the component of `l`. -/
noncomputable def ccount (T : Task n) (P : Finset (Lit n)) (l : Lit n) : ℕ :=
  (P.filter (T.Conn l)).card

lemma eff_not_mem_base {st : Step n} {P : Finset (Lit n)} (hv : st.Valid P) :
    st.act.eff ∉ st.base P := fun h => hv.2 _ h rfl

open Classical in
/-- **A step changes the component counts only by a split.** -/
lemma ccount_next {T : Task n} {st : Step n} {P : Finset (Lit n)} (hact : st.act ∈ T.acts)
    (hv : st.Valid P) (l : Lit n) :
    ccount T (st.next P) l =
      ccount T P l + (if st.split = true ∧ T.Conn l st.act.pre then 1 else 0) := by
  have hce : T.Conn l st.act.eff ↔ T.Conn l st.act.pre :=
    ⟨fun h => T.conn_trans h (T.conn_symm (T.conn_act hact)),
      fun h => T.conn_trans h (T.conn_act hact)⟩
  have hnb := eff_not_mem_base hv
  unfold ccount Step.next
  rw [Finset.filter_insert]
  cases hs : st.split
  · -- a move
    have hbase : st.base P = P.erase st.act.pre := by simp [Step.base, hs]
    rw [hbase] at hnb ⊢
    rw [Finset.filter_erase]
    by_cases hc : T.Conn l st.act.pre
    · have hmem : st.act.pre ∈ P.filter (T.Conn l) := Finset.mem_filter.2 ⟨hv.1, hc⟩
      have hni : st.act.eff ∉ (P.filter (T.Conn l)).erase st.act.pre := by
        rw [← Finset.filter_erase]; exact fun h => hnb (Finset.mem_filter.1 h).1
      simp only [hce.2 hc, ite_true, Finset.card_insert_of_notMem hni,
        Finset.card_erase_of_mem hmem]
      have := Finset.card_pos.2 ⟨_, hmem⟩
      simp; omega
    · have hnm : st.act.pre ∉ P.filter (T.Conn l) := fun h => hc (Finset.mem_filter.1 h).2
      have hne : ¬ T.Conn l st.act.eff := fun h => hc (hce.1 h)
      simp [hne, hc]
  · -- a split
    have hbase : st.base P = P := by simp [Step.base, hs]
    rw [hbase] at hnb ⊢
    by_cases hc : T.Conn l st.act.pre
    · have hni : st.act.eff ∉ P.filter (T.Conn l) := fun h => hnb (Finset.mem_filter.1 h).1
      simp [hce.2 hc, hc, Finset.card_insert_of_notMem hni]
    · have hne : ¬ T.Conn l st.act.eff := fun h => hc (hce.1 h)
      simp [hne, hc]

/-- Component counts never decrease along a run. -/
lemma ccount_mono {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q)
    (l : Lit n) : ccount T P l ≤ ccount T Q l := by
  induction h with
  | nil => exact le_refl _
  | @cons st P rest Q hact hval _ ih =>
    have := ccount_next hact hval l
    omega

/-- After a split, its component holds at least two tokens until the end. -/
lemma split_two {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q) :
    ∀ st ∈ ss, st.split = true → 2 ≤ ccount T Q st.act.pre := by
  classical
  induction h with
  | nil => intro st hst; simp at hst
  | @cons st₀ P rest Q hact hval hrest ih =>
    intro st hst hs
    rcases List.mem_cons.1 hst with rfl | hst
    · have h1 := ccount_next hact hval st.act.pre
      simp only [hs, T.conn_refl, and_self, ↓reduceIte] at h1
      have h2 : 1 ≤ ccount T P st.act.pre :=
        Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hval.1, T.conn_refl _⟩⟩
      have := ccount_mono hrest st.act.pre
      omega
    · exact ih st hst hs

/-- With private tracks the goal holds at most one token per component. -/
lemma ccount_goal_le {T : Task n} (hpt : T.PrivateTrack) (l : Lit n) : ccount T T.goal l ≤ 1 := by
  classical
  unfold ccount
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' := Finset.mem_filter.1 ha
  have hb' := Finset.mem_filter.1 hb
  exact hpt a ha'.1 b hb'.1 (T.conn_trans (T.conn_symm ha'.2) hb'.2)

/-- **Theorem C′, no splits**: a TG solution of a private-track task consists of moves. -/
theorem no_split {T : Task n} (hpt : T.PrivateTrack) {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsTGSolution T P₀ ss) : ∀ st ∈ ss, st.split = false := by
  intro st hst
  cases hs : st.split
  · rfl
  · have h1 := split_two h.2 st hst hs
    have h2 := ccount_goal_le hpt st.act.pre
    omega

/-- **Theorem C′, one token per goal component**: every configuration of a TG solution of a
private-track task has the component counts of the goal. -/
theorem ccount_conf {T : Task n} (hpt : T.PrivateTrack) {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsTGSolution T P₀ ss) {t : ℕ} (ht : t ≤ ss.length) (l : Lit n) :
    ccount T (conf P₀ ss t) l = ccount T T.goal l := by
  have hstep : ∀ u (hu : u < ss.length), ccount T (conf P₀ ss (u + 1)) l = ccount T (conf P₀ ss u) l := by
    intro u hu
    obtain ⟨hact, hval⟩ := valid_conf h.2 u hu
    rw [conf_succ P₀ ss u hu, ccount_next hact hval l,
      no_split hpt h _ (List.getElem_mem hu)]
    simp
  have hall : ∀ u, u ≤ ss.length → ccount T (conf P₀ ss u) l = ccount T P₀ l := by
    intro u
    induction u with
    | zero => intro _; simp
    | succ u ih => intro hu; rw [hstep u (by omega), ih (by omega)]
  rw [hall t ht, ← hall ss.length le_rfl, conf_length h.2]

/-- In particular each goal literal's component holds exactly one token, and a component without
goal literals holds none. -/
theorem ccount_conf_goal {T : Task n} (hpt : T.PrivateTrack) {P₀ : Finset (Lit n)}
    {ss : List (Step n)} (h : IsTGSolution T P₀ ss) {t : ℕ} (ht : t ≤ ss.length) {g : Lit n}
    (hg : g ∈ T.goal) : ccount T (conf P₀ ss t) g = 1 := by
  classical
  rw [ccount_conf hpt h ht]
  refine le_antisymm (ccount_goal_le hpt g) ?_
  exact Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨hg, T.conn_refl g⟩⟩

theorem ccount_conf_free {T : Task n} (hpt : T.PrivateTrack) {P₀ : Finset (Lit n)}
    {ss : List (Step n)} (h : IsTGSolution T P₀ ss) {t : ℕ} (ht : t ≤ ss.length) {l : Lit n}
    (hl : ∀ g ∈ T.goal, ¬ T.Conn l g) : ccount T (conf P₀ ss t) l = 0 := by
  classical
  rw [ccount_conf hpt h ht]
  unfold ccount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun g hg => hl g hg

/-! ### The MX encoding -/

section Encode

variable {T : Task n}

open Classical in
/-- The goal literal in the component of `l` (`g₀` if there is none). -/
noncomputable def goalOf (T : Task n) (g₀ : Lit n) (l : Lit n) : Lit n :=
  if h : ∃ g ∈ T.goal, T.Conn l g then Classical.choose h else g₀

lemma goalOf_spec {g₀ l : Lit n} (h : ∃ g ∈ T.goal, T.Conn l g) :
    goalOf T g₀ l ∈ T.goal ∧ T.Conn l (goalOf T g₀ l) := by
  classical
  unfold goalOf; rw [dif_pos h]; exact Classical.choose_spec h

lemma goalOf_mem {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) (l : Lit n) : goalOf T g₀ l ∈ T.goal := by
  classical
  by_cases h : ∃ g ∈ T.goal, T.Conn l g
  · exact (goalOf_spec h).1
  · unfold goalOf; rw [dif_neg h]; exact hg₀

lemma goalOf_eq (hpt : T.PrivateTrack) {g₀ l g : Lit n} (hg : g ∈ T.goal) (hc : T.Conn l g) :
    goalOf T g₀ l = g := by
  obtain ⟨h1, h2⟩ := goalOf_spec (g₀ := g₀) ⟨g, hg, hc⟩
  exact hpt _ h1 _ hg (T.conn_trans (T.conn_symm h2) hc)

/-- States: the literals. -/
noncomputable abbrev eL (n : ℕ) : Lit n ≃ Fin (Fintype.card (Lit n)) := Fintype.equivFin _

/-- The goal literal of a token. -/
noncomputable def gOf (T : Task n) (i : Fin T.goal.card) : Lit n := (T.goal.equivFin.symm i).1

lemma gOf_mem (i : Fin T.goal.card) : gOf T i ∈ T.goal := (T.goal.equivFin.symm i).2

lemma gOf_inj {i j : Fin T.goal.card} (h : gOf T i = gOf T j) : i = j := by
  have : T.goal.equivFin.symm i = T.goal.equivFin.symm j := Subtype.ext h
  exact T.goal.equivFin.symm.injective this

/-- The token of a literal: the token of its goal literal. -/
noncomputable def tok (T : Task n) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) (l : Lit n) :
    Fin T.goal.card :=
  T.goal.equivFin ⟨goalOf T g₀ l, goalOf_mem hg₀ l⟩

lemma tok_eq (hpt : T.PrivateTrack) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) {l : Lit n}
    {i : Fin T.goal.card} (hc : T.Conn l (gOf T i)) : tok T hg₀ l = i := by
  unfold tok
  have : (⟨goalOf T g₀ l, goalOf_mem hg₀ l⟩ : {x // x ∈ T.goal}) = T.goal.equivFin.symm i :=
    Subtype.ext (goalOf_eq hpt (gOf_mem i) hc)
  rw [this, Equiv.apply_symm_apply]

/-- **The MX instance of a task**: one token per goal literal, the literals as states, twins
`l ~ ¬l`, and the arcs of the literal graph that start in a goal component (the other literals are
never occupied, and without arcs they are inert). -/
noncomputable def mxInst (T : Task n) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) :
    MX.Inst T.goal.card (Fintype.card (Lit n)) where
  owner s := tok T hg₀ ((eL n).symm s)
  twin s := some (eL n ((eL n).symm s).neg)
  edge s s' := T.Arc ((eL n).symm s) ((eL n).symm s') ∧ ∃ g ∈ T.goal, T.Conn ((eL n).symm s) g

lemma mxInst_symm {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) : (mxInst T hg₀).SymmTwin := by
  intro a b h
  simp only [mxInst, Option.some.injEq] at h ⊢
  rw [← h]; simp

open Classical in
/-- The literal of `P` in the component of `g` (`g` if there is none). -/
noncomputable def litIn (T : Task n) (P : Finset (Lit n)) (g : Lit n) : Lit n :=
  if h : ∃ l ∈ P, T.Conn g l then Classical.choose h else g

lemma litIn_spec {P : Finset (Lit n)} {g : Lit n} (h : ∃ l ∈ P, T.Conn g l) :
    litIn T P g ∈ P ∧ T.Conn g (litIn T P g) := by
  classical
  unfold litIn; rw [dif_pos h]; exact Classical.choose_spec h

lemma litIn_eq {P : Finset (Lit n)} {g l : Lit n} (hcnt : ccount T P g = 1) (hl : l ∈ P)
    (hc : T.Conn g l) : litIn T P g = l := by
  classical
  obtain ⟨h1, h2⟩ := litIn_spec ⟨l, hl, hc⟩
  unfold ccount at hcnt
  exact Finset.card_le_one.1 hcnt.le _ (Finset.mem_filter.2 ⟨h1, h2⟩) _ (Finset.mem_filter.2 ⟨hl, hc⟩)

lemma litIn_mem {P : Finset (Lit n)} {g : Lit n} (hcnt : ccount T P g = 1) :
    litIn T P g ∈ P ∧ T.Conn g (litIn T P g) := by
  classical
  apply litIn_spec
  unfold ccount at hcnt
  obtain ⟨l, hl⟩ := Finset.card_pos.1 (by omega : 0 < (P.filter (T.Conn g)).card)
  exact ⟨l, (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2⟩

/-- The MX configuration of a TG configuration. -/
noncomputable def mxConf (T : Task n) (P : Finset (Lit n)) :
    MX.Conf T.goal.card (Fintype.card (Lit n)) :=
  fun i => eL n (litIn T P (gOf T i))

/-- The MX steps of a list of TG moves. -/
noncomputable def mxStep (T : Task n) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) (ss : List (Step n))
    (t : ℕ) : Option (Fin T.goal.card × Fin (Fintype.card (Lit n))) :=
  if ht : t < ss.length then some (tok T hg₀ ss[t].act.eff, eL n ss[t].act.eff) else none

/-- Every token of a TG solution of a private-track task sits in its goal component. -/
lemma conf_litIn (hpt : T.PrivateTrack) {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsTGSolution T P₀ ss) {t : ℕ} (ht : t ≤ ss.length) (i : Fin T.goal.card) :
    litIn T (conf P₀ ss t) (gOf T i) ∈ conf P₀ ss t ∧
      T.Conn (gOf T i) (litIn T (conf P₀ ss t) (gOf T i)) :=
  litIn_mem (ccount_conf_goal hpt h ht (gOf_mem i))

/-- Every token of a configuration lies in a goal component. -/
lemma conn_goal_of_mem (hpt : T.PrivateTrack) {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsTGSolution T P₀ ss) {t : ℕ} (ht : t ≤ ss.length) {l : Lit n}
    (hl : l ∈ conf P₀ ss t) : ∃ i : Fin T.goal.card, T.Conn (gOf T i) l := by
  classical
  by_contra hno
  push Not at hno
  have : ccount T (conf P₀ ss t) l = 0 := ccount_conf_free hpt h ht (fun g hg hc => by
    have := hno (T.goal.equivFin ⟨g, hg⟩)
    simp only [gOf, Equiv.symm_apply_apply] at this
    exact this (T.conn_symm hc))
  unfold ccount at this
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this hl (T.conn_refl l)

/-- **Theorem C′, run form**: a TG solution of a private-track task is an MX run. -/
theorem mx_isRun (hpt : T.PrivateTrack) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) {P₀ : Finset (Lit n)}
    {ss : List (Step n)} (h : IsTGSolution T P₀ ss) :
    MX.IsRun (mxInst T hg₀) (fun t => mxConf T (conf P₀ ss t)) (mxStep T hg₀ ss) ss.length := by
  intro t ht
  obtain ⟨hact, hval⟩ := valid_conf h.2 t ht
  have hsplit := no_split hpt h _ (List.getElem_mem ht)
  set st := ss[t] with hst
  set C := conf P₀ ss t with hC
  have hpre : st.act.pre ∈ C := hval.1
  obtain ⟨i, hi⟩ := conn_goal_of_mem hpt h (le_of_lt ht) hpre
  have hie : T.Conn (gOf T i) st.act.eff := T.conn_trans hi (T.conn_act hact)
  have htok : tok T hg₀ st.act.eff = i := tok_eq hpt hg₀ (T.conn_symm hie)
  have hlitC : ∀ j, ccount T C (gOf T j) = 1 := fun j => ccount_conf_goal hpt h ht.le (gOf_mem j)
  have hpreI : litIn T C (gOf T i) = st.act.pre := litIn_eq (hlitC i) hpre hi
  -- the other tokens are not on the precondition
  have hother : ∀ j, j ≠ i → litIn T C (gOf T j) ≠ st.act.pre := by
    intro j hji he
    have hj := (litIn_mem (hlitC j)).2
    rw [he] at hj
    exact hji (gOf_inj (hpt _ (gOf_mem j) _ (gOf_mem i) (T.conn_trans hj (T.conn_symm hi))))
  have hbase : st.base C = C.erase st.act.pre := by simp [Step.base, hsplit]
  simp only [mxStep, ht, dite_true]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- the arc
    show T.Arc ((eL n).symm (eL n (litIn T C (gOf T (tok T hg₀ st.act.eff))))) ((eL n).symm (eL n st.act.eff)) ∧
      ∃ g ∈ T.goal, T.Conn ((eL n).symm (eL n (litIn T C (gOf T (tok T hg₀ st.act.eff))))) g
    rw [htok, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hpreI]
    exact ⟨⟨st.act, hact, rfl, rfl⟩, gOf T i, gOf_mem i, T.conn_symm hi⟩
  · show tok T hg₀ ((eL n).symm (eL n st.act.eff)) = tok T hg₀ st.act.eff
    rw [Equiv.symm_apply_apply]
  · -- no other token on the twin
    intro j hji htw
    simp only [mxInst, mxConf, Option.some.injEq, Equiv.symm_apply_apply] at htw
    have hl := (eL n).injective htw
    have hj := (litIn_mem (hlitC j)).1
    rw [htok] at hji
    have hmem : litIn T C (gOf T j) ∈ st.base C := by
      rw [hbase]; exact Finset.mem_erase.2 ⟨hother j hji, hj⟩
    exact hval.2 _ hmem (by rw [← hl]; rfl)
  · -- the update
    funext j
    have hnext : conf P₀ ss (t + 1) = st.next C := conf_succ P₀ ss t ht
    have hcnt1 : ccount T (st.next C) (gOf T j) = 1 := by
      rw [← hnext]; exact ccount_conf_goal hpt h (by omega) (gOf_mem j)
    simp only [mxConf]
    rw [hnext]
    by_cases hji : j = tok T hg₀ st.act.eff
    · subst hji
      rw [Function.update_self, htok]
      congr 1
      exact litIn_eq (by rw [← htok]; exact hcnt1) (Finset.mem_insert_self st.act.eff (st.base C)) hie
    · rw [Function.update_of_ne hji]
      congr 1
      rw [htok] at hji
      apply litIn_eq hcnt1 _ (litIn_mem (hlitC j)).2
      simp only [Step.next, hbase]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hother j hji, (litIn_mem (hlitC j)).1⟩)

lemma nMoves_mxStep {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) (ss : List (Step n)) :
    MX.nMoves (mxStep T hg₀ ss) ss.length = ss.length := by
  classical
  unfold MX.nMoves
  rw [Finset.filter_true_of_mem (fun t ht => by
    simp only [mxStep, Finset.mem_range.1 ht, dite_true]; simp), Finset.card_range]

end Encode

/-! ### MX runs are TG runs -/

section Decode

variable {T : Task n}

/-- The TG configuration of an MX configuration. -/
noncomputable def tgConf (T : Task n) (c : MX.Conf T.goal.card (Fintype.card (Lit n))) :
    Finset (Lit n) :=
  Finset.univ.image (fun i => (eL n).symm (c i))

/-- **An MX move is a TG move.** -/
lemma tg_step_of_mx {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal)
    {c : MX.Conf T.goal.card (Fintype.card (Lit n))} {i : Fin T.goal.card}
    {s : Fin (Fintype.card (Lit n))} (hown : ∀ j, (mxInst T hg₀).owner (c j) = j)
    (hm : (mxInst T hg₀).CanMove c i s) :
    ∃ a ∈ T.acts, (⟨a, false⟩ : Step n).Valid (tgConf T c) ∧
      (⟨a, false⟩ : Step n).next (tgConf T c) = tgConf T (Function.update c i s) := by
  classical
  obtain ⟨⟨⟨a, hact, hpre, heff⟩, -⟩, hos, hfree⟩ := hm
  have hinj : ∀ j j', c j = c j' → j = j' := fun j j' he => by
    rw [← hown j, ← hown j', he]
  refine ⟨a, hact, ⟨?_, ?_⟩, ?_⟩
  · rw [hpre]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  · intro l hl hv
    simp only [Step.base, Bool.false_eq_true, ite_false] at hl
    obtain ⟨hlp, hl⟩ := Finset.mem_erase.1 hl
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hl
    have hji : j ≠ i := fun e => hlp (by rw [e, hpre])
    rcases Lit.eq_or_eq_neg_of_var_eq hv with h1 | h1
    · -- the same literal: then `c j = s`, so `j = i`
      rw [heff] at h1
      have : c j = s := by
        have := congrArg (eL n) h1; simpa using this.symm
      exact hji (by rw [← hown j, this]; exact hos)
    · rw [heff] at h1
      apply hfree j hji
      simp only [mxInst, Option.some.injEq]
      rw [h1]; simp
  · ext x
    simp only [Step.next, Step.base, Bool.false_eq_true, ite_false, tgConf, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨hx, j, rfl⟩)
      · exact ⟨i, by rw [Function.update_self, heff]⟩
      · have hji : j ≠ i := fun e => hx (by rw [e, hpre])
        exact ⟨j, by rw [Function.update_of_ne hji]⟩
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; left; rw [Function.update_self, heff]
      · right
        rw [Function.update_of_ne hji]
        refine ⟨fun he => hji (hinj _ _ ((eL n).symm.injective (he.trans hpre))), j, rfl⟩

lemma nMoves_succ (o : ℕ → Option (Fin T.goal.card × Fin (Fintype.card (Lit n)))) (L : ℕ) :
    MX.nMoves o (L + 1) = MX.nMoves o L + (if o L = none then 0 else 1) := by
  classical
  unfold MX.nMoves
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h1 : o L = none
  · simp [h1]
  · rw [if_pos h1, Finset.card_insert_of_notMem (by simp), if_neg h1]

/-- **An MX run of `mxInst` is a TG run with as many steps as moves.** -/
theorem tg_of_mx {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal)
    {cf : ℕ → MX.Conf T.goal.card (Fintype.card (Lit n))}
    {o : ℕ → Option (Fin T.goal.card × Fin (Fintype.card (Lit n)))}
    (hown : ∀ j, (mxInst T hg₀).owner (cf 0 j) = j) :
    ∀ L, MX.IsRun (mxInst T hg₀) cf o L →
      ∃ ss, TGRun T (tgConf T (cf 0)) ss (tgConf T (cf L)) ∧ ss.length = MX.nMoves o L := by
  intro L
  induction L with
  | zero => intro _; exact ⟨[], .nil _, by simp [MX.nMoves]⟩
  | succ L ih =>
    intro h
    obtain ⟨ss, hss, hlen⟩ := ih (fun t ht => h t (by omega))
    have hst := h L (by omega)
    rw [nMoves_succ]
    cases hoL : o L with
    | none =>
      rw [hoL] at hst
      exact ⟨ss, by rw [show cf (L + 1) = cf L from hst]; exact hss, by simpa using hlen⟩
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hoL] at hst
      have hownL := MX.owner_conf h hown L (by omega)
      obtain ⟨a, hact, hval, hnext⟩ := tg_step_of_mx hg₀ hownL hst.1
      refine ⟨ss ++ [⟨a, false⟩], ?_, by simp [hlen]⟩
      rw [hst.2, ← hnext]
      exact tgRun_append.2 ⟨_, hss, .cons hact hval (.nil _)⟩

/-- Decoding the encoding of a configuration with one token per goal component. -/
lemma tgConf_mxConf {Q : Finset (Lit n)} (hcnt : ∀ i, ccount T Q (gOf T i) = 1)
    (hcov : ∀ l ∈ Q, ∃ i, T.Conn (gOf T i) l) : tgConf T (mxConf T Q) = Q := by
  classical
  ext x
  simp only [tgConf, mxConf, Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact (litIn_mem (hcnt i)).1
  · intro hx
    obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨i, litIn_eq (hcnt i) hx hi⟩

lemma ccount_goal_gOf (hpt : T.PrivateTrack) (i : Fin T.goal.card) :
    ccount T T.goal (gOf T i) = 1 := by
  classical
  refine le_antisymm (ccount_goal_le hpt _) ?_
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨gOf_mem i, T.conn_refl _⟩⟩

lemma goal_cov (l : Lit n) (hl : l ∈ T.goal) : ∃ i, T.Conn (gOf T i) l :=
  ⟨T.goal.equivFin ⟨l, hl⟩, by simp only [gOf, Equiv.symm_apply_apply]; exact T.conn_refl l⟩

/-- The start sets of the encoding: initially true literals of the token's component. -/
def mxStart (T : Task n) (i : Fin T.goal.card) : Set (Fin (Fintype.card (Lit n))) :=
  {s | (eL n).symm s ∈ lits T.init ∧ T.Conn (gOf T i) ((eL n).symm s)}

/-- **Theorem C′**: a shortest TG solution of a private-track task is a cheapest MX run over the
start sets `mxStart`. -/
theorem mx_isShortestFrom (hpt : T.PrivateTrack) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal)
    {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    MX.IsShortestFrom (mxInst T hg₀) (mxStart T) (fun t => mxConf T (conf P₀ ss t))
      (mxStep T hg₀ ss) ss.length := by
  refine ⟨mx_isRun hpt hg₀ h.1, fun j => ?_, fun c₀ N hc₀ hR => ?_⟩
  · obtain ⟨h1, h2⟩ := conf_litIn hpt h.1 (Nat.zero_le _) j
    exact ⟨by simp only [mxConf, Equiv.symm_apply_apply]; exact h.1.1 (by simpa using h1),
      by simp only [mxConf, Equiv.symm_apply_apply]; exact h2⟩
  · obtain ⟨cf, o, L, hrun, h0, hL, hN⟩ := hR
    have hown : ∀ j, (mxInst T hg₀).owner (cf 0 j) = j := fun j => by
      rw [h0]; exact tok_eq hpt hg₀ (T.conn_symm (hc₀ j).2)
    obtain ⟨ss', hss', hlen'⟩ := tg_of_mx hg₀ hown L hrun
    have hgoal : tgConf T (cf L) = T.goal := by
      rw [hL]
      show tgConf T (mxConf T (conf P₀ ss ss.length)) = T.goal
      rw [conf_length h.1.2]
      exact tgConf_mxConf (ccount_goal_gOf hpt) goal_cov
    have hsub : ↑(tgConf T (cf 0)) ⊆ lits T.init := by
      intro x hx
      simp only [tgConf, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨j, rfl⟩ := hx
      rw [h0]; exact (hc₀ j).1
    have := h.2 _ ss' ⟨hsub, hgoal ▸ hss'⟩
    rw [nMoves_mxStep hg₀]
    omega

/-- **Private-track STRIPS-1-1 from MX**: a polynomial bound for MX gives a bound for shortest TG
solutions of private-track tasks. -/
theorem private_track_bound {q : ℕ → ℕ → ℕ} (hq : MX.PolyBound q) (hpt : T.PrivateTrack)
    {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    ss.length ≤ q (Fintype.card (Lit n)) T.goal.card := by
  classical
  by_cases hG : T.goal.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    have hsf := mx_isShortestFrom hpt hg₀ h
    have hcons : Consistent P₀ := consistent_of_subset_lits h.1.1
    have hv : MX.Valid (mxInst T hg₀) (mxConf T (conf P₀ ss 0)) := by
      intro i j hij htw
      simp only [mxConf, mxInst, conf_zero, Equiv.symm_apply_apply, Option.some.injEq] at htw
      have he := (eL n).injective htw
      obtain ⟨hi, _⟩ := conf_litIn hpt h.1 (Nat.zero_le _) i
      obtain ⟨hj, hjc⟩ := conf_litIn hpt h.1 (Nat.zero_le _) j
      simp only [conf_zero] at hi hj hjc
      have hvar := hcons _ hi _ hj (by rw [← he]; rfl)
      rw [← he] at hvar
      exact Lit.neg_ne _ hvar.symm
    have hown : ∀ j, (mxInst T hg₀).owner (mxConf T (conf P₀ ss 0) j) = j := fun j => by
      show tok T hg₀ ((eL n).symm (eL n _)) = j
      rw [Equiv.symm_apply_apply]
      exact tok_eq hpt hg₀ (T.conn_symm (conf_litIn hpt h.1 (Nat.zero_le _) j).2)
    have := MX.PolyBound.from hq (mxInst_symm hg₀) hsf hv hown
    rwa [nMoves_mxStep] at this
  · -- an empty goal: no token can ever move
    rw [Finset.not_nonempty_iff_eq_empty] at hG
    cases hss : ss with
    | nil => simp
    | cons st rest =>
      exfalso
      have h0 : 0 < ss.length := by rw [hss]; simp
      obtain ⟨_, hval⟩ := valid_conf h.1.2 0 h0
      have hc := ccount_conf hpt h.1 (Nat.zero_le ss.length) (ss[0].act.pre)
      rw [hG] at hc
      unfold ccount at hc
      simp only [Finset.filter_empty, Finset.card_empty, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hc
      exact hc hval.1 (T.conn_refl _)

/-- **Private-track plans from MX** (milestone M7 modulo `MX.PolyBound`). -/
theorem private_track_plan {q : ℕ → ℕ → ℕ} (hq : MX.PolyBound q) (hpt : T.PrivateTrack)
    {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ q (Fintype.card (Lit n)) T.goal.card := by
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  exact ⟨_, plan_of_tgSolution h.1, by simpa using private_track_bound hq hpt h⟩

end Decode

end STRIPS.OneOne
