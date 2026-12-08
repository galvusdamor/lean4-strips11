/-
  A3 (swarm smw3svo6y, member m1): the counting anatomy of the lap/excess target `PolyExc`.

  Two machine-checked facts about legal labelled runs:

  * `nsplit_add_labels_le_pairsAll` / `length_add_labels_le_pairsAll_add_moves`: a split is FREE
    in the incidence currency -- every split contributes a distinct, never-before-used token,
    hence a brand-new `(token, variable)` incidence.  Consequently the excess
    `length s - #(pairsAll L s)` can only be produced by MOVEs:
      `length s + #(labels L) <= #(pairsAll L s) + #(moves of s)`,
    i.e. `excess <= #moves - #(tokens at the start)`.  Any proof of `PolyExc C` therefore has to
    bound the number of moves (relocations); splits cannot produce excess at all.

  * `step_determined`: a legal labelled step is determined by its action and by its *conclusion*
    configuration (a move leaves the precondition's variable free, a split leaves it occupied).
    `lfinal_determines_start`: hence two legal labelled runs with the same script (action list
    together with the move/split flags) and the same end configuration are the same run.

  CORRECTION to `HANDOFF.md` addenda 88/92/94/95, recorded as addendum 97: `step_determined`
  gives more than the two theorems below state.  Peeling a run from its END, the flag of the last
  step is determined by the end configuration, and so is the configuration before it.  So for a
  fixed ACTION LIST and a fixed end configuration there is at most one legal labelled run at all
  -- not merely one per script.  `Strips11/RegUnique.lean` proves that form (`run_unique`) and
  draws the consequence: the "(Reg-min) the regression minimises the number of SPLITs" lemma,
  which quantifies over a fixed plan and a fixed goal configuration, is an optimisation over a
  set with at most one element.  The 200,000-run spread of addendum 92 (min 6, max 21 incidences)
  cannot have come from legal runs: the backward process behind it did not re-check that the
  configuration it produced still satisfies the precondition of the action it undid, and when the
  precondition's variable holds the WRONG value neither undo is legal (addendum 95's erratum
  claims such a step "can only be undone as a SPLIT"; that is also wrong).

  Everything lives under `namespace Strips11`, per the project's audit rule.
-/
import Strips11.Laps

namespace Strips11
namespace A3Count

open Strips11 M4Laps M4Laps.LConf

universe u

variable {V : Type u} [DecidableEq V]

/-! ### 1. `fresh` really is a fresh token identity -/

theorem fresh_gt [Fintype V] (L : LConf V) {t : ℕ} (ht : t ∈ LConf.labels L) :
    t < LConf.fresh L := by
  rw [mem_labels] at ht
  obtain ⟨v, b, hv⟩ := ht
  have hsum : ((L v).map Prod.snd).getD 0 ≤
      Finset.univ.sum (fun w => ((L w).map Prod.snd).getD 0) :=
    Finset.single_le_sum (f := fun w => ((L w).map Prod.snd).getD 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
  have htv : ((L v).map Prod.snd).getD 0 = t := by rw [hv]; rfl
  have hfresh : LConf.fresh L =
      1 + Finset.univ.sum (fun w => ((L w).map Prod.snd).getD 0) := rfl
  omega

theorem fresh_not_mem_labels [Fintype V] (L : LConf V) :
    LConf.fresh L ∉ LConf.labels L :=
  fun h => absurd (fresh_gt L h) (Nat.lt_irrefl _)

/-! ### 2. The number of splits of a script -/

/-- The number of steps of a script that are annotated as splits. -/
def nsplit : Script V → ℕ
  | [] => 0
  | (_, sp) :: rest => (if sp then 1 else 0) + nsplit rest

@[simp] theorem nsplit_nil : nsplit ([] : Script V) = 0 := rfl

@[simp] theorem nsplit_cons_true (a : Action V) (rest : Script V) :
    nsplit ((a, true) :: rest) = 1 + nsplit rest := by simp [nsplit]

@[simp] theorem nsplit_cons_false (a : Action V) (rest : Script V) :
    nsplit ((a, false) :: rest) = nsplit rest := by simp [nsplit]

theorem nsplit_le_length (s : Script V) : nsplit s ≤ s.length := by
  induction s with
  | nil => simp [nsplit]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      cases sp with
      | false => simpa using Nat.le_trans ih (Nat.le_succ _)
      | true =>
          simp only [nsplit_cons_true, List.length_cons]
          omega

/-! ### 3. Splits are free: the token set grows by one at every split -/

theorem labels_lfinal_card_ge [Fintype V] (T : Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) :
    (LConf.labels L).card + nsplit s ≤ (LConf.labels (lfinal L s)).card := by
  induction s generalizing L with
  | nil => simp [lfinal]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      obtain ⟨ha, hp, hmove, hsplit⟩ := hstep
      obtain ⟨b, t, hb⟩ := has_some_of_holds hp
      have ih' := ih (LConf.nxt L a sp) hrest
      cases sp with
      | false =>
          have hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none :=
            (hmove rfl).imp id LConf.val_eq_none.1
          have hlab : LConf.labels (LConf.nxt L a false) = LConf.labels L := by
            rw [LConf.nxt_false]
            exact labels_nxtMove hb hfree
          have hgoal : (LConf.labels (lfinal L ((a, false) :: rest))).card =
              (LConf.labels (lfinal (LConf.nxt L a false) rest)).card := rfl
          rw [hgoal, nsplit_cons_false, ← hlab]
          exact ih'
      | true =>
          have hfree : L a.eff.var = none := LConf.val_eq_none.1 (hsplit rfl)
          have hlab : LConf.labels (LConf.nxt L a true) =
              insert (LConf.fresh L) (LConf.labels L) := by
            rw [LConf.nxt_true]
            exact labels_nxtSplit hb hfree
          have hcard : (LConf.labels (LConf.nxt L a true)).card =
              (LConf.labels L).card + 1 := by
            rw [hlab]
            exact Finset.card_insert_of_notMem (fresh_not_mem_labels L)
          have hgoal : (LConf.labels (lfinal L ((a, true) :: rest))).card =
              (LConf.labels (lfinal (LConf.nxt L a true) rest)).card := rfl
          rw [hgoal, nsplit_cons_true]
          omega

/-! ### 4. The final configuration's incidences occur in the run -/

theorem pairs_lfinal_subset_pairsAll [Fintype V] (L : LConf V) (s : Script V) :
    LConf.pairs (lfinal L s) ⊆ pairsAll L s := by
  induction s generalizing L with
  | nil => simp [lfinal, pairsAll]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      show LConf.pairs (lfinal (LConf.nxt L a sp) rest) ⊆
        LConf.pairs L ∪ pairsAll (LConf.nxt L a sp) rest
      intro x hx
      exact Finset.mem_union_right _ (ih (LConf.nxt L a sp) hx)

/-! ### 5. The main counting theorem: excess <= number of moves -/

/-- **Splits are free.**  The incidences of a legal labelled run are at least the tokens it
started with plus one per split. -/
theorem nsplit_add_labels_le_pairsAll [Fintype V] (T : Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) :
    nsplit s + (LConf.labels L).card ≤ (pairsAll L s).card := by
  have h1 : (LConf.labels (lfinal L s)).card ≤ (LConf.pairs (lfinal L s)).card :=
    Finset.card_image_le
  have h2 : (LConf.pairs (lfinal L s)).card ≤ (pairsAll L s).card :=
    Finset.card_le_card (pairs_lfinal_subset_pairsAll L s)
  have h3 := labels_lfinal_card_ge T L s h
  omega

/-- **The excess is paid by moves.**  Every unit of excess (`length` beyond the number of
distinct `(token, variable)` incidences) needs a step that is not a split. -/
theorem length_add_labels_le_pairsAll_add_moves [Fintype V] (T : Task V) (L : LConf V)
    (s : Script V) (h : RunOk T L s) :
    s.length + (LConf.labels L).card ≤ (pairsAll L s).card + (s.length - nsplit s) := by
  have h3 := nsplit_add_labels_le_pairsAll T L s h
  have h4 := nsplit_le_length s
  omega

/-- The `PolyExc`-shaped corollary: a run all of whose steps are splits has no excess. -/
theorem length_le_pairsAll_of_nsplit [Fintype V] (T : Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) (hs : nsplit s = s.length) :
    s.length ≤ (pairsAll L s).card := by
  have h3 := nsplit_add_labels_le_pairsAll T L s h
  omega

/-! ### 6. The run is unique given its script and its end configuration -/

theorem holds_of_pre {L : LConf V} {a : Action V} (h : L.holds a.pre) :
    ∃ t : ℕ, L a.pre.var = some (a.pre.val, t) := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h
  have hb' : b = a.pre.val := by
    have h2 : (L a.pre.var).map Prod.fst = some a.pre.val := h
    rw [hb] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    exact h2
  subst hb'
  exact ⟨t, hb⟩

/-- A move is injective on the configurations it is legal from. -/
theorem nxtMove_inj [Fintype V] {L L' : LConf V} {a : Action V}
    (h1 : L.holds a.pre) (h2 : L'.holds a.pre)
    (hf : a.pre.var = a.eff.var ∨ L.val a.eff.var = none)
    (hf' : a.pre.var = a.eff.var ∨ L'.val a.eff.var = none)
    (heq : LConf.nxtMove L a = LConf.nxtMove L' a) : L = L' := by
  obtain ⟨t, hb⟩ := holds_of_pre h1
  obtain ⟨t', hb'⟩ := holds_of_pre h2
  have hpt : ∀ x, LConf.nxtMove L a x =
      (if x = a.eff.var then some (a.eff.val, t) else if x = a.pre.var then none else L x) :=
    fun x => LConf.nxtMove_apply hb x
  have hpt' : ∀ x, LConf.nxtMove L' a x =
      (if x = a.eff.var then some (a.eff.val, t') else if x = a.pre.var then none else L' x) :=
    fun x => LConf.nxtMove_apply hb' x
  have hlab : t = t' := by
    have h2' := congrFun heq a.eff.var
    rw [hpt, hpt', if_pos rfl, if_pos rfl] at h2'
    simp only [Option.some.injEq, Prod.mk.injEq] at h2'
    exact h2'.2
  funext x
  have hx := congrFun heq x
  rw [hpt, hpt'] at hx
  by_cases hxe : x = a.eff.var
  · subst hxe
    by_cases hxp : a.eff.var = a.pre.var
    · rw [hxp, hb, hb', hlab]
    · have hn : L a.eff.var = none :=
        LConf.val_eq_none.1 (hf.resolve_left (fun hc => hxp hc.symm))
      have hn' : L' a.eff.var = none :=
        LConf.val_eq_none.1 (hf'.resolve_left (fun hc => hxp hc.symm))
      rw [hn, hn']
  · by_cases hxp : x = a.pre.var
    · subst hxp
      rw [hb, hb', hlab]
    · rw [if_neg hxe, if_neg hxp] at hx
      rw [if_neg hxe, if_neg hxp] at hx
      exact hx

/-- A split is injective on the configurations it is legal from. -/
theorem nxtSplit_inj [Fintype V] {L L' : LConf V} {a : Action V}
    (h1 : L.holds a.pre) (h2 : L'.holds a.pre)
    (hf : L.val a.eff.var = none) (hf' : L'.val a.eff.var = none)
    (heq : LConf.nxtSplit L a = LConf.nxtSplit L' a) :
    L = L' := by
  obtain ⟨t, hb⟩ := holds_of_pre h1
  obtain ⟨t', hb'⟩ := holds_of_pre h2
  funext x
  by_cases hxe : x = a.eff.var
  · subst hxe
    rw [LConf.val_eq_none.1 hf, LConf.val_eq_none.1 hf']
  · have hx := congrFun heq x
    rw [LConf.nxtSplit_apply hb, LConf.nxtSplit_apply hb', if_neg hxe, if_neg hxe] at hx
    exact hx

/-- One labelled step is determined by its action, its flag and its result. -/
theorem nxt_inj [Fintype V] {T : Task V} {L L' : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) (h' : StepOk T L' a sp)
    (heq : LConf.nxt L a sp = LConf.nxt L' a sp) : L = L' := by
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  obtain ⟨ha', hp', hmove', hsplit'⟩ := h'
  cases sp with
  | false =>
      have e1 : LConf.nxt L a false = LConf.nxtMove L a := rfl
      have e2 : LConf.nxt L' a false = LConf.nxtMove L' a := rfl
      rw [e1, e2] at heq
      exact nxtMove_inj hp hp' (hmove rfl) (hmove' rfl) heq
  | true =>
      have e1 : LConf.nxt L a true = LConf.nxtSplit L a := rfl
      have e2 : LConf.nxt L' a true = LConf.nxtSplit L' a := rfl
      rw [e1, e2] at heq
      exact nxtSplit_inj hp hp' (hsplit rfl) (hsplit' rfl) heq


/-- **The flag is forced too.**  A legal labelled step is determined by its action and its result,
including whether it is a move or a split.  (A self-flip cannot be a split -- the precondition's
variable would be occupied -- and a non-flip split leaves the precondition's variable occupied,
while a move empties it.) -/
theorem step_determined [Fintype V] {T : Task V} {L L' : LConf V} {a : Action V} {sp sp' : Bool}
    (h : StepOk T L a sp) (h' : StepOk T L' a sp')
    (heq : LConf.nxt L a sp = LConf.nxt L' a sp') : sp = sp' ∧ L = L' := by
  cases sp with
  | false =>
      cases sp' with
      | false => exact ⟨rfl, nxt_inj h h' heq⟩
      | true =>
          exfalso
          obtain ⟨ha, hp, hmove, -⟩ := h
          obtain ⟨-, hp', -, hsplit'⟩ := h'
          obtain ⟨t, hb⟩ := holds_of_pre hp
          obtain ⟨t', hb'⟩ := holds_of_pre hp'
          have hne : a.pre.var ≠ a.eff.var := by
            intro hc
            have h2 : L'.val a.eff.var = some a.pre.val := by
              rw [← hc]; exact hp'
            rw [hsplit' rfl] at h2
            exact absurd h2 (by simp)
          have e1 : LConf.nxt L a false = LConf.nxtMove L a := rfl
          have e2 : LConf.nxt L' a true = LConf.nxtSplit L' a := rfl
          rw [e1, e2] at heq
          have hc := congrFun heq a.pre.var
          rw [LConf.nxtMove_apply hb a.pre.var, LConf.nxtSplit_apply hb' a.pre.var,
            if_neg hne, if_pos rfl, if_neg hne] at hc
          rw [hb'] at hc
          exact absurd hc (by simp)
  | true =>
      cases sp' with
      | false =>
          exfalso
          obtain ⟨-, hp, -, hsplit⟩ := h
          obtain ⟨-, hp', hmove', -⟩ := h'
          obtain ⟨t, hb⟩ := holds_of_pre hp
          obtain ⟨t', hb'⟩ := holds_of_pre hp'
          have hne : a.pre.var ≠ a.eff.var := by
            intro hc
            have h2 : L.val a.eff.var = some a.pre.val := by
              rw [← hc]; exact hp
            rw [hsplit rfl] at h2
            exact absurd h2 (by simp)
          have e1 : LConf.nxt L a true = LConf.nxtSplit L a := rfl
          have e2 : LConf.nxt L' a false = LConf.nxtMove L' a := rfl
          rw [e1, e2] at heq
          have hc := congrFun heq a.pre.var
          rw [LConf.nxtSplit_apply hb a.pre.var, LConf.nxtMove_apply hb' a.pre.var,
            if_neg hne, if_neg hne, if_pos rfl] at hc
          rw [hb] at hc
          exact absurd hc (by simp)
      | true => exact ⟨rfl, nxt_inj h h' heq⟩

/-- **The labelled run is unique.**  Two legal labelled runs with the same script and the same
end configuration are the same run: there is no space of "decompositions" to optimise over. -/
theorem lfinal_determines_start [Fintype V] (T : Task V) :
    ∀ (s : Script V) (L L' : LConf V), RunOk T L s → RunOk T L' s →
      lfinal L s = lfinal L' s → L = L' := by
  intro s
  induction s with
  | nil =>
      intro L L' _ _ heq
      simpa [lfinal] using heq
  | cons hd rest ih =>
      intro L L' h h' heq
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      obtain ⟨hstep', hrest'⟩ := h'
      have heq' : lfinal (LConf.nxt L a sp) rest = lfinal (LConf.nxt L' a sp) rest := heq
      have hnxt : LConf.nxt L a sp = LConf.nxt L' a sp := ih _ _ hrest hrest' heq'
      exact nxt_inj hstep hstep' hnxt

/-- Hence the incidence set -- and with it the excess -- is a function of the script and the end
configuration, not a choice. -/
theorem pairsAll_unique [Fintype V] (T : Task V) (s : Script V) (L L' : LConf V)
    (h : RunOk T L s) (h' : RunOk T L' s) (heq : lfinal L s = lfinal L' s) :
    pairsAll L s = pairsAll L' s := by
  rw [lfinal_determines_start T s L L' h h' heq]


/-! ### 7. The currency is generalised: any polynomial excess or relocation bound suffices -/

/-- **The excess only has to be polynomial.**  If every solvable `n`-variable task has a legal
labelled run whose length exceeds its number of distinct `(token, variable)` incidences by at most
`q n`, for any polynomial `q`, then `PolyPlans` holds.  (The tree's `PolyExc C` is the linear case
`q n = C * n`; a quadratic or cubic bound is just as good, so nothing is lost by working with a
weaker estimate.) -/
theorem polyPlans_of_excess_poly (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
          s.length ≤ (pairsAll L s).card + q n) :
    Witness.PolyPlans := by
  have hsq : Witness.IsPoly (fun m => m * m) :=
    ⟨1, 2, fun m => by rw [Nat.one_mul, Nat.pow_two]; nlinarith⟩
  refine ⟨fun n => n * n + q n, hsq.add hq, ?_⟩
  intro n T hT
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T hT
  refine ⟨s.map Prod.fst, solves_of_tgRun hstart (runOk_toRun T L s hrun) hgoal, ?_⟩
  rw [List.length_map]
  have hcard := pairsAll_card_le T L s hrun
  have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hfin] at hcard
  calc s.length ≤ (pairsAll L s).card + q n := hlen
    _ ≤ n * n + q n := Nat.add_le_add_right hcard _

/-- **`PolyExc C` is the linear case** (re-derived through the generalised route). -/
theorem polyPlans_of_polyExc' (C : ℕ) (h : M4Laps.PolyExc C) : Witness.PolyPlans :=
  polyPlans_of_excess_poly (fun n => C * n)
    ⟨C, 1, fun m => by rw [Nat.pow_one]; exact Nat.mul_le_mul_left C (Nat.le_succ m)⟩ (by
    intro n T hT
    obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T hT
    exact ⟨s, L, hrun, hstart, hgoal, hlen⟩)

/-- **Polynomially many relocations suffice.**  By `length_add_labels_le_pairsAll_add_moves` the
excess is at most the number of moves, so a polynomial bound on the number of MOVE steps of a
solving labelled run gives `PolyPlans`.  This is the A3 conclusion in one line: the target is a
bound on relocations, and splits are free. -/
theorem polyPlans_of_poly_moves (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
          s.length - nsplit s ≤ q n) :
    Witness.PolyPlans := by
  refine polyPlans_of_excess_poly q hq (fun n T hT => ?_)
  obtain ⟨s, L, hrun, hstart, hgoal, hmoves⟩ := h n T hT
  have h1 : nsplit s + (LConf.labels L).card ≤ (pairsAll L s).card :=
    nsplit_add_labels_le_pairsAll T L s hrun
  have h2 : nsplit s ≤ s.length := nsplit_le_length s
  exact ⟨s, L, hrun, hstart, hgoal, by omega⟩

/-! ### Audit -/

#print axioms A3Count.fresh_not_mem_labels
#print axioms A3Count.nsplit_add_labels_le_pairsAll
#print axioms A3Count.length_add_labels_le_pairsAll_add_moves
#print axioms A3Count.lfinal_determines_start
#print axioms A3Count.pairsAll_unique
#print axioms A3Count.step_determined
#print axioms A3Count.polyPlans_of_excess_poly
#print axioms A3Count.polyPlans_of_poly_moves
#print axioms A3Count.polyPlans_of_polyExc'

end A3Count
end Strips11
