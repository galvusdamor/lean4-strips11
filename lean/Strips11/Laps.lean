/-
  The lap / excess accounting of the token game, and the route `PolyExc -> PolyPlans`.

  `INTUITIONS.md` section 4 records the target

      (L')  L - (number of distinct (token, variable) incidences) <= C * n

  and states that it is not formalised (`grep laps lean/Strips11/*.lean` is empty; addendum 83
  of `HANDOFF.md` flags that even the identity behind it is not machine-checked).  This file
  supplies the missing objects -- token identities along a token-game run and the set of
  (token, variable) incidences of the run -- and the two facts the implication needs:

  * a configuration has at most `n` incidences and at most `n` tokens, so the incidences of a
    whole run number at most `n * n`;
  * hence a run of length `<= (incidences) + C * n` yields a plan of length `<= n^2 + C n`,
    i.e. `PolyPlans`.

  Nothing here proves (L'); it makes (L') a *formal* statement together with its consequence,
  so that a proof of the excess bound plugs in.

  Model.  A token-labelled configuration is a partial assignment together with a label (a
  natural number, the token's identity) on every assigned variable.  A step is a *move* (the
  token at the precondition's variable carries to the effect's variable) or a *split* (a fresh
  token appears at the effect's variable while the token at the precondition's variable stays).
  Forgetting the labels gives the token game of `Strips11/TG.lean`, and a legal labelled run
  projects to a `TGRun` of the same length.
-/
import Strips11.TG
import Strips11.Cost
import Strips11.Residual

namespace Strips11
namespace M4Laps

open Strips11

universe u

variable {V : Type u} [DecidableEq V]

/-! ### Labelled configurations -/

/-- A token-labelled configuration: at each variable either nothing, or a value together
with the identity of the token standing there. -/
abbrev LConf (V : Type u) := V → Option (Bool × ℕ)

namespace LConf

/-- The underlying configuration (forget the labels). -/
def val (L : LConf V) : Cfg V := fun v => (L v).map Prod.fst

/-- The configuration holds the literal. -/
abbrev holds (L : LConf V) (l : Lit V) : Prop := L.val l.var = some l.val

/-- The `(token, variable)` incidences of a configuration. -/
noncomputable def pairs [Fintype V] (L : LConf V) : Finset (ℕ × V) :=
  Finset.univ.biUnion (fun v => match L v with
    | some (_, t) => {(t, v)}
    | none => (∅ : Finset (ℕ × V)))

/-- The tokens present in a configuration. -/
noncomputable def labels [Fintype V] (L : LConf V) : Finset ℕ :=
  (pairs L).image Prod.fst

/-- A canonically fresh token identity for a configuration. -/
noncomputable def fresh [Fintype V] (L : LConf V) : ℕ :=
  1 + Finset.univ.sum (fun v => ((L v).map Prod.snd).getD 0)

/-- The labelling after a move of the token at the precondition's variable to the effect's
variable. -/
noncomputable def nxtMove [Fintype V] (L : LConf V) (a : Action V) : LConf V :=
  match L a.pre.var with
  | none => L
  | some (_, t) => fun x =>
      if x = a.eff.var then some (a.eff.val, t)
      else if x = a.pre.var then none else L x

/-- The labelling after a split onto the effect's variable. -/
noncomputable def nxtSplit [Fintype V] (L : LConf V) (a : Action V) : LConf V :=
  match L a.pre.var with
  | none => L
  | some _ => fun x =>
      if x = a.eff.var then some (a.eff.val, fresh L) else L x

/-- The labelling after one labelled step. -/
noncomputable def nxt [Fintype V] (L : LConf V) (a : Action V) (sp : Bool) : LConf V :=
  if sp then nxtSplit L a else nxtMove L a

theorem nxt_false [Fintype V] (L : LConf V) (a : Action V) : nxt L a false = nxtMove L a := rfl

theorem nxt_true [Fintype V] (L : LConf V) (a : Action V) : nxt L a true = nxtSplit L a := rfl

theorem val_eq_none {L : LConf V} {v : V} : L.val v = none ↔ L v = none := by
  unfold val
  cases L v <;> simp

theorem nxtMove_of_some [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) :
    nxtMove L a = fun x =>
      if x = a.eff.var then some (a.eff.val, t)
      else if x = a.pre.var then none else L x := by
  unfold nxtMove
  rw [h]

theorem nxtSplit_of_some [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) :
    nxtSplit L a = fun x =>
      if x = a.eff.var then some (a.eff.val, fresh L) else L x := by
  unfold nxtSplit
  rw [h]

theorem nxtMove_apply [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) (x : V) :
    nxtMove L a x =
      if x = a.eff.var then some (a.eff.val, t)
      else if x = a.pre.var then none else L x := by
  simp only [nxtMove_of_some h]

theorem nxtSplit_apply [Fintype V] {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) (x : V) :
    nxtSplit L a x = if x = a.eff.var then some (a.eff.val, fresh L) else L x := by
  simp only [nxtSplit_of_some h]

end LConf

open LConf

theorem has_some_of_holds {L : LConf V} {l : Lit V} (h : L.holds l) :
    ∃ (b : Bool) (t : ℕ), L l.var = some (b, t) := by
  have h2 : (L l.var).map Prod.fst = some l.val := h
  cases hh : L l.var with
  | none => rw [hh] at h2; simp at h2
  | some p => obtain ⟨b, t⟩ := p; exact ⟨b, t, rfl⟩

/-! ### The legality predicate, scripts, and the produced sequence -/

/-- `StepOk T L a sp` : applying `a` from the labelling `L` is legal, as a move (`sp = false`)
or as a split (`sp = true`). -/
def StepOk [Fintype V] (T : Strips11.Task V) (L : LConf V) (a : Action V) (sp : Bool) : Prop :=
  a ∈ T.acts ∧ L.holds a.pre ∧
    (sp = false → (a.pre.var = a.eff.var ∨ L.val a.eff.var = none)) ∧
    (sp = true → L.val a.eff.var = none)

/-- A script: the actions of a run, each annotated with its kind (`true` = split). -/
abbrev Script (V : Type u) := List (Action V × Bool)

/-- The last labelling reached by a script. -/
noncomputable def lfinal [Fintype V] (L : LConf V) : Script V → LConf V
  | [] => L
  | (a, sp) :: rest => lfinal (LConf.nxt L a sp) rest

/-- All `(token, variable)` incidences occurring along a script. -/
noncomputable def pairsAll [Fintype V] (L : LConf V) : Script V → Finset (ℕ × V)
  | [] => LConf.pairs L
  | (a, sp) :: rest => LConf.pairs L ∪ pairsAll (LConf.nxt L a sp) rest

/-- The script is legal: every step is a legal labelled step. -/
noncomputable def RunOk [Fintype V] (T : Strips11.Task V) (L : LConf V) : Script V → Prop
  | [] => True
  | (a, sp) :: rest => StepOk T L a sp ∧ RunOk T (LConf.nxt L a sp) rest

/-! ### Projection to the token game -/

section Step

variable [Fintype V]

theorem nxtMove_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) :
    (LConf.nxtMove L a).val = (L.val.clear a.pre.var).set a.eff := by
  funext x
  simp only [LConf.val]
  rw [LConf.nxtMove_apply h]
  by_cases hx : x = a.eff.var
  · subst hx
    simp [LConf.val, Cfg.set, Cfg.clear]
  · by_cases hx2 : x = a.pre.var
    · subst hx2
      simp [LConf.val, Cfg.set, Cfg.clear, hx]
    · simp [LConf.val, Cfg.set, Cfg.clear, hx, hx2]

theorem nxtSplit_val {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) :
    (LConf.nxtSplit L a).val = L.val.set a.eff := by
  funext x
  simp only [LConf.val]
  rw [LConf.nxtSplit_apply h]
  by_cases hx : x = a.eff.var
  · subst hx
    simp [LConf.val, Cfg.set]
  · simp [LConf.val, Cfg.set, hx]

/-- A legal labelled step projects to a token-game step. -/
theorem stepOk_toStep {T : Strips11.Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) : TGStep T L.val a (LConf.nxt L a sp).val := by
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  obtain ⟨b, t, hb⟩ := has_some_of_holds hp
  have hbpre : b = a.pre.val := by
    have h2 : (L a.pre.var).map Prod.fst = some a.pre.val := hp
    rw [hb] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    exact h2
  subst hbpre
  cases sp with
  | false =>
      rw [LConf.nxt_false]
      exact TGStep.move ha hp (hmove rfl) (nxtMove_val hb)
  | true =>
      rw [LConf.nxt_true]
      exact TGStep.split ha hp (hsplit rfl) (nxtSplit_val hb)

/-- A legal labelled script projects to a token-game run of the same length. -/
theorem runOk_toRun (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) : TGRun T L.val (s.map Prod.fst) (lfinal L s).val := by
  induction s generalizing L with
  | nil =>
      simp only [RunOk] at h
      simp only [List.map_nil, lfinal]
      exact TGRun.nil L.val
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      simp only [List.map_cons, lfinal]
      exact TGRun.cons (stepOk_toStep hstep) (ih (LConf.nxt L a sp) hrest)

end Step

/-! ### The counting lemmas -/

section Count

variable [Fintype V]

theorem mem_pairs {L : LConf V} {t : ℕ} {v : V} :
    (t, v) ∈ LConf.pairs L ↔ ∃ b : Bool, L v = some (b, t) := by
  constructor
  · intro hp
    unfold LConf.pairs at hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨w, -, hw⟩ := hp
    by_cases hL : L w = none
    · rw [hL] at hw; simp at hw
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hL
      obtain ⟨b', t'⟩ := q
      rw [hq] at hw
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨b', hq⟩
  · rintro ⟨b, hb⟩
    unfold LConf.pairs
    rw [Finset.mem_biUnion]
    exact ⟨v, Finset.mem_univ v, by rw [hb]; simp⟩

theorem mem_labels {L : LConf V} {t : ℕ} :
    t ∈ LConf.labels L ↔ ∃ (v : V) (b : Bool), L v = some (b, t) := by
  constructor
  · intro ht
    unfold LConf.labels at ht
    rw [Finset.mem_image] at ht
    obtain ⟨p, hp, hpv⟩ := ht
    obtain ⟨t', v⟩ := p
    rw [mem_pairs] at hp
    obtain ⟨b, hb⟩ := hp
    simp only [Prod.fst] at hpv
    subst hpv
    exact ⟨v, b, hb⟩
  · rintro ⟨v, b, hb⟩
    unfold LConf.labels
    rw [Finset.mem_image]
    exact ⟨(t, v), (mem_pairs).2 ⟨b, hb⟩, rfl⟩

/-- A move does not change the token set. -/
theorem labels_nxtMove {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none) :
    LConf.labels (LConf.nxtMove L a) = LConf.labels L := by
  ext u
  rw [mem_labels, mem_labels]
  constructor
  · rintro ⟨v, c, hv⟩
    rw [LConf.nxtMove_apply hb] at hv
    by_cases hve : v = a.eff.var
    · rw [if_pos hve] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      exact ⟨a.pre.var, b, by rw [← hv.2]; exact hb⟩
    · rw [if_neg hve] at hv
      by_cases hvp : v = a.pre.var
      · rw [if_pos hvp] at hv; simp at hv
      · rw [if_neg hvp] at hv
        exact ⟨v, c, hv⟩
  · rintro ⟨v, c, hv⟩
    by_cases hvp : v = a.pre.var
    · subst hvp
      have hu : t = u := by
        rw [hb] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        exact hv.2
      exact ⟨a.eff.var, a.eff.val, by rw [LConf.nxtMove_apply hb, if_pos rfl, ← hu]⟩
    · refine ⟨v, c, ?_⟩
      rw [LConf.nxtMove_apply hb]
      by_cases hvv : v = a.eff.var
      · exfalso
        subst hvv
        rcases hfree with h | h
        · exact hvp h.symm
        · rw [h] at hv; simp at hv
      · rw [if_neg hvv, if_neg hvp, hv]

/-- A split adds exactly the fresh token. -/
theorem labels_nxtSplit {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hfree : L a.eff.var = none) :
    LConf.labels (LConf.nxtSplit L a) = insert (LConf.fresh L) (LConf.labels L) := by
  ext u
  rw [mem_labels, Finset.mem_insert, mem_labels]
  constructor
  · rintro ⟨v, c, hv⟩
    rw [LConf.nxtSplit_apply hb] at hv
    by_cases hve : v = a.eff.var
    · rw [if_pos hve] at hv
      exact Or.inl ((congrArg Prod.snd (Option.some.inj hv)).symm)
    · rw [if_neg hve] at hv
      exact Or.inr ⟨v, c, hv⟩
  · rintro (rfl | ⟨v, c, hv⟩)
    · exact ⟨a.eff.var, a.eff.val, by rw [LConf.nxtSplit_apply hb, if_pos rfl]⟩
    · refine ⟨v, c, ?_⟩
      rw [LConf.nxtSplit_apply hb]
      by_cases hvv : v = a.eff.var
      · exfalso
        subst hvv
        rw [hfree] at hv; simp at hv
      · rw [if_neg hvv, hv]

/-- One legal step: the token set can only grow. -/
theorem labels_step {T : Strips11.Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) :
    LConf.labels L ⊆ LConf.labels (LConf.nxt L a sp) := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  obtain ⟨-, -, hmove, hsplit⟩ := h
  cases sp with
  | false =>
      rw [LConf.nxt_false]
      rcases hmove rfl with h | h
      · rw [labels_nxtMove hb (Or.inl h)]
      · rw [labels_nxtMove hb (Or.inr (LConf.val_eq_none.1 h))]
  | true =>
      rw [LConf.nxt_true, labels_nxtSplit hb (LConf.val_eq_none.1 (hsplit rfl))]
      exact Finset.subset_insert _ _

/-- Along a legal script the token set only grows. -/
theorem labels_mono (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) : LConf.labels L ⊆ LConf.labels (lfinal L s) := by
  induction s generalizing L with
  | nil => simp [lfinal]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      simp only [lfinal]
      exact Finset.Subset.trans (labels_step hstep) (ih (LConf.nxt L a sp) hrest)

/-- Every incidence of the run is an incidence of a token alive at the end. -/
theorem pairsAll_subset (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) :
    pairsAll L s ⊆ (LConf.labels (lfinal L s)) ×ˢ (Finset.univ : Finset V) := by
  induction s generalizing L with
  | nil =>
      intro p hp
      obtain ⟨t, v⟩ := p
      rw [pairsAll] at hp
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ v⟩
      exact mem_labels.2 (by
        rw [mem_pairs] at hp
        obtain ⟨b, hb⟩ := hp
        exact ⟨v, b, hb⟩)
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      intro p hp
      obtain ⟨t, v⟩ := p
      rw [pairsAll, Finset.mem_union] at hp
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ v⟩
      rcases hp with hp | hp
      · rw [mem_pairs] at hp
        obtain ⟨b, hb⟩ := hp
        exact labels_mono T L ((a, sp) :: rest) ⟨hstep, hrest⟩ (mem_labels.2 ⟨v, b, hb⟩)
      · exact (Finset.mem_product.1 (ih (LConf.nxt L a sp) hrest hp)).1

/-- A configuration has at most `n` incidences. -/
theorem pairs_card_le (L : LConf V) : (LConf.pairs L).card ≤ Fintype.card V := by
  have hinj : ∀ p ∈ LConf.pairs L, ∀ q ∈ LConf.pairs L, p.2 = q.2 → p = q := by
    intro p hp q hq hpq
    obtain ⟨t1, v1⟩ := p
    obtain ⟨t2, v2⟩ := q
    simp only at hpq
    rw [hpq] at hp
    rw [mem_pairs] at hp hq
    obtain ⟨b1, hb1⟩ := hp
    obtain ⟨b2, hb2⟩ := hq
    rw [hb1] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    subst hpq
    rw [hb2.2]
  calc (LConf.pairs L).card = ((LConf.pairs L).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- A configuration has at most `n` tokens. -/
theorem labels_card_le (L : LConf V) : (LConf.labels L).card ≤ Fintype.card V := by
  unfold LConf.labels
  exact le_trans Finset.card_image_le (pairs_card_le L)

/-- **The counting bound.**  A run has at most `n * n` distinct (token, variable)
incidences. -/
theorem pairsAll_card_le (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) :
    (pairsAll L s).card ≤ Fintype.card V * Fintype.card V := by
  have hsub := pairsAll_subset T L s h
  have h1 : (pairsAll L s).card ≤ ((LConf.labels (lfinal L s)) ×ˢ (Finset.univ : Finset V)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_product] at h1
  simp only [Finset.card_univ] at h1
  calc (pairsAll L s).card ≤ (LConf.labels (lfinal L s)).card * Fintype.card V := h1
    _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_right _ (labels_card_le _)

end Count

section Lift

variable [Fintype V]

/-- The canonical labelling of a bare configuration (every token gets the label `0`; used only
as a starting point, the labels are refreshed by the steps that need them). -/
def ofCfg (P : Cfg V) : LConf V := fun v => (P v).map (fun b => (b, 0))

theorem ofCfg_val (P : Cfg V) : (ofCfg P).val = P := by
  funext v
  simp only [ofCfg, LConf.val]
  cases P v <;> rfl

/-- Every token-game step can be labelled: the move carries the label already standing at the
precondition's variable, the split uses the canonical fresh label. -/
theorem exists_labelled_step {T : Strips11.Task V} {P P' : Cfg V} {a : Action V}
    {L : LConf V} (hL : L.val = P) (h : TGStep T P a P') :
    ∃ (sp : Bool) (M : LConf V), M = LConf.nxt L a sp ∧ M.val = P' ∧ StepOk T L a sp := by
  subst hL
  cases h with
  | move ha hp hfree hP' =>
      obtain ⟨b, t, hb⟩ := has_some_of_holds hp
      refine ⟨false, LConf.nxtMove L a, rfl, ?_, ha, hp, ?_, ?_⟩
      · rw [nxtMove_val hb, hP']
      · intro _
        exact hfree
      · intro hc
        exact absurd hc (by simp)
  | split ha hp hfree hP' =>
      obtain ⟨b, t, hb⟩ := has_some_of_holds hp
      refine ⟨true, LConf.nxtSplit L a, rfl, ?_, ha, hp, ?_, ?_⟩
      · rw [nxtSplit_val hb, hP']
      · intro hc
        exact absurd hc (by simp)
      · intro _
        exact hfree

/-- **Lifting.**  Every token-game run from `P` to `P'` is the projection of a legal labelled
run with the same action list and any labelling of `P` as its start.  So the labelled runs of
this file are exactly the token-game runs with a bookkeeping device added: `PolyExc` is not
artificially strong. -/
theorem exists_labelled_run (T : Strips11.Task V) :
    ∀ (s : List (Action V)) (P P' : Cfg V) (L : LConf V), L.val = P →
      TGRun T P s P' →
      ∃ (sc : Script V) (M : LConf V), M.val = P' ∧
        sc.map Prod.fst = s ∧ RunOk T L sc ∧ lfinal L sc = M := by
  intro s
  induction s with
  | nil =>
      intro P P' L hL hrun
      cases hrun with
      | nil => exact ⟨[], L, hL, rfl, trivial, rfl⟩
  | cons a rest ih =>
      intro P P' L hL hrun
      cases hrun with
      | cons hstep hrest =>
          obtain ⟨sp, M, hM, hMval, hok⟩ := exists_labelled_step hL hstep
          obtain ⟨sc, M', hM', hmap, hok', hfin⟩ := ih _ P' M hMval hrest
          refine ⟨(a, sp) :: sc, M', hM', by simp [hmap], ⟨hok, ?_⟩, ?_⟩
          · rw [show LConf.nxt L a sp = M from hM.symm]
            exact hok'
          · show lfinal (LConf.nxt L a sp) sc = M'
            rw [show LConf.nxt L a sp = M from hM.symm]
            exact hfin

end Lift

/-! ### The route to `PolyPlans` -/

/-- `(L')`, as a formal hypothesis: every solvable `n`-variable task has a legal token-labelled
run whose length exceeds its number of distinct (token, variable) incidences by at most
`C * n`. -/
def PolyExc (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Strips11.Task (Fin n)), T.Solvable →
    ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
      RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
        s.length ≤ (pairsAll L s).card + C * n

/-- **The route.**  A linear bound on the excess `L - (incidences)` gives `PolyPlans`. -/
theorem polyPlans_of_polyExc (C : ℕ) (h : PolyExc C) : Witness.PolyPlans := by
  refine ⟨fun n => n * n + C * n, ?_, ?_⟩
  · refine ⟨C + 1, 2, fun m => ?_⟩
    have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    have h2 : C * m ≤ C * (m + 1) ^ 2 := by nlinarith
    calc m * m + C * m ≤ (m + 1) ^ 2 + C * (m + 1) ^ 2 := Nat.add_le_add h1 h2
      _ = (C + 1) * (m + 1) ^ 2 := by ring
  · intro n T hT
    obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T hT
    refine ⟨s.map Prod.fst, solves_of_tgRun hstart (runOk_toRun T L s hrun) hgoal, ?_⟩
    rw [List.length_map]
    have hcard := pairsAll_card_le T L s hrun
    have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hfin] at hcard
    calc s.length ≤ (pairsAll L s).card + C * n := hlen
      _ ≤ n * n + C * n := Nat.add_le_add_right hcard _

/-- **`(L')` gives NP membership.**  Composing the route with the tree's `inNP_of_polyPlans`. -/
theorem inNP_of_polyExc (C : ℕ) (h : PolyExc C) :
    Witness.InNP (fun n => {T : Strips11.Task (Fin n) | T.Solvable}) :=
  Witness.inNP_of_polyPlans (polyPlans_of_polyExc C h)

/-! ### Audit -/

#print axioms M4Laps.polyPlans_of_polyExc
#print axioms M4Laps.pairsAll_card_le
#print axioms M4Laps.exists_labelled_run
#print axioms M4Laps.runOk_toRun
#print axioms M4Laps.inNP_of_polyExc

/-- The counting bound at `Fin n`, as the interface promises it. -/
example (n : ℕ) (T : Strips11.Task (Fin n)) (L : LConf (Fin n)) (s : Script (Fin n))
    (h : RunOk T L s) : (pairsAll L s).card ≤ n * n := by
  simpa using pairsAll_card_le T L s h

end M4Laps

end Strips11
