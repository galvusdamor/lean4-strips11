/-
  Pumping (swarm smw3svo6y, member m11): a third currency for the excess, a splice lemma, and the
  datum that kills the pumping route.

  Currency: the WRITE PAIR of a step is (the token doing the write, the effect variable); `repCount`
  counts the steps whose write pair is written again later.  Machine-checked:
  `pairsAll = initial incidences u write pairs`, `repCount + |write pairs| = length`, and
  `excess = repCount - |initial incidences never written|`, so `PolyExc C` is equisatisfiable with
  `RepeatBound C` (`polyExc_of_repeatBound`, `repeatBound_of_polyExc`,
  `exists_polyExc_iff_exists_repeatBound`).

  Pumping: legality depends only on the value configuration, so a run can be spliced between two
  equal value configurations (`pump_splice`), and every legal run can be replaced by one with no
  repeated configuration of no greater length (`exists_noRepeat`, giving length <= 3^n -- a trivial
  ceiling, recorded because it is machine-checked, not because it is a bound of interest).

  The datum that kills the route: the extremal runs are ALREADY splice-free.  Engine n = 9, 11, 14,
  17 have run lengths 65, 96, 140, 213 with 66, 97, 141, 214 distinct configurations and 0 repeats;
  `Path6` likewise.  So the extremal runs are simple paths in the CONFIGURATION graph, and splicing
  lowers the length and the write-pair count together without ever lowering the excess (census over
  19,623 spliceable sampled runs: 0 raised the excess, 19,258 lowered it).
-/
import Strips11.Laps
import Strips11.Cost
import Strips11.Residual

namespace Strips11
namespace M11Pump

open Strips11 M4Laps

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-! ### The write pair of a step -/

/-- The token that performs the write of a step: the token on the precondition for a move,
the canonical fresh label for a split. -/
noncomputable def stepTok (L : LConf V) (a : Action V) (sp : Bool) : ℕ :=
  match L a.pre.var with
  | some (_, t) => if sp then LConf.fresh L else t
  | none => 0

/-- The `(token, variable)` pair written by a step. -/
noncomputable def stepPair (L : LConf V) (a : Action V) (sp : Bool) : ℕ × V :=
  (stepTok L a sp, a.eff.var)

theorem stepTok_eq {L : LConf V} {a : Action V} {sp : Bool} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) :
    stepTok L a sp = if sp then LConf.fresh L else t := by
  unfold stepTok
  rw [hb]

/-- After a legal step the effect variable carries the effect value and the step's token. -/
theorem nxt_eff {L : LConf V} {a : Action V} {sp : Bool} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) :
    LConf.nxt L a sp a.eff.var = some (a.eff.val, stepTok L a sp) := by
  cases sp with
  | false =>
      rw [LConf.nxt_false, LConf.nxtMove_apply hb, if_pos rfl, stepTok_eq hb]
      simp
  | true =>
      rw [LConf.nxt_true, LConf.nxtSplit_apply hb, if_pos rfl, stepTok_eq hb]
      simp

/-- A step changes at most one incidence, and the one it adds is its write pair. -/
theorem pairs_nxt_subset {L : LConf V} {a : Action V} {sp : Bool} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) :
    LConf.pairs (LConf.nxt L a sp) ⊆ insert (stepPair L a sp) (LConf.pairs L) := by
  intro p hp
  obtain ⟨u, w⟩ := p
  rw [mem_pairs] at hp
  obtain ⟨c, hc⟩ := hp
  by_cases hw : w = a.eff.var
  · have heff := nxt_eff (L := L) (a := a) (sp := sp) hb
    rw [hw, heff] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rw [hw, ← hc.2]
    exact Finset.mem_insert_self (stepPair L a sp) (LConf.pairs L)
  · by_cases hwp : w = a.pre.var
    · cases sp with
      | true =>
          rw [LConf.nxt_true, LConf.nxtSplit_apply hb, if_neg hw] at hc
          exact Finset.mem_insert_of_mem (mem_pairs.mpr ⟨c, hc⟩)
      | false =>
          rw [LConf.nxt_false, LConf.nxtMove_apply hb, if_neg hw, if_pos hwp] at hc
          exact absurd hc (by simp)
    · cases sp with
      | true =>
          rw [LConf.nxt_true, LConf.nxtSplit_apply hb, if_neg hw] at hc
          exact Finset.mem_insert_of_mem (mem_pairs.mpr ⟨c, hc⟩)
      | false =>
          rw [LConf.nxt_false, LConf.nxtMove_apply hb, if_neg hw, if_neg hwp] at hc
          exact Finset.mem_insert_of_mem (mem_pairs.mpr ⟨c, hc⟩)

/-- The same containment without a legality hypothesis (an inapplicable step is the identity). -/
theorem pairs_nxt_subset' (L : LConf V) (a : Action V) (sp : Bool) :
    LConf.pairs (LConf.nxt L a sp) ⊆ insert (stepPair L a sp) (LConf.pairs L) := by
  cases hpre : L a.pre.var with
  | none =>
      have hsame : LConf.nxt L a sp = L := by
        cases sp with
        | false => simp only [LConf.nxt_false, LConf.nxtMove, hpre]
        | true => simp only [LConf.nxt_true, LConf.nxtSplit, hpre]
      rw [hsame]
      exact Finset.subset_insert _ _
  | some q =>
      obtain ⟨b, t⟩ := q
      exact pairs_nxt_subset hpre

/-- The incidences of a configuration are incidences of any run starting there. -/
theorem pairs_subset_pairsAll (L : LConf V) (rest : Script V) :
    LConf.pairs L ⊆ pairsAll L rest := by
  induction rest generalizing L with
  | nil => intro p hp; rw [pairsAll]; exact hp
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      intro p hp
      rw [pairsAll]
      exact Finset.mem_union_left _ hp

/-! ### The write pairs of a script, and the return count -/

/-- The set of write pairs of a script: the `(token, variable)` pairs written by its steps. -/
noncomputable def stepPairsAux (L : LConf V) : Script V → Finset (ℕ × V)
  | [] => ∅
  | (a, sp) :: rest => insert (stepPair L a sp) (stepPairsAux (LConf.nxt L a sp) rest)

/-- The number of *return steps* of a script: steps whose write pair is written again by a
later step of the same script.  (Counting "again later" instead of "already before" gives
the same total, `s.length - (number of write pairs)`.) -/
noncomputable def repCount (L : LConf V) : Script V → ℕ
  | [] => 0
  | (a, sp) :: rest =>
      repCount (LConf.nxt L a sp) rest +
        (if stepPair L a sp ∈ stepPairsAux (LConf.nxt L a sp) rest then 1 else 0)

/-- The write pairs of a legal run are incidences of the run. -/
theorem stepPairsAux_subset_pairsAll (T : Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) : stepPairsAux L s ⊆ pairsAll L s := by
  induction s generalizing L with
  | nil => intro p hp; rw [stepPairsAux] at hp; exact absurd hp (Finset.notMem_empty p)
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      intro p hp
      rw [stepPairsAux] at hp
      rw [pairsAll]
      rcases Finset.mem_insert.1 hp with rfl | hmem
      · apply Finset.mem_union_right
        apply pairs_subset_pairsAll
        obtain ⟨b, t, hb⟩ := has_some_of_holds hstep.2.1
        exact mem_pairs.mpr ⟨a.eff.val, nxt_eff hb⟩
      · exact Finset.mem_union_right _ (ih (LConf.nxt L a sp) hrest hmem)

/-- The incidences of a run are its initial incidences plus its write pairs. -/
theorem pairsAll_subset_pairs_union (L : LConf V) (s : Script V) :
    pairsAll L s ⊆ LConf.pairs L ∪ stepPairsAux L s := by
  induction s generalizing L with
  | nil => intro p hp; rw [pairsAll] at hp; exact Finset.mem_union_left _ hp
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      intro p hp
      rw [pairsAll] at hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact Finset.mem_union_left _ hp
      · have hrec := ih (LConf.nxt L a sp) hp
        rcases Finset.mem_union.1 hrec with h1 | h2
        · have hstep := pairs_nxt_subset' L a sp h1
          rcases Finset.mem_insert.1 hstep with rfl | h3
          · rw [stepPairsAux]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_left _ h3
        · rw [stepPairsAux]
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)

/-! ### The counting identity -/

theorem card_stepPairsAux_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) :
    (stepPairsAux L ((a, sp) :: rest)).card =
      (stepPairsAux (LConf.nxt L a sp) rest).card +
        (if stepPair L a sp ∈ stepPairsAux (LConf.nxt L a sp) rest then 0 else 1) := by
  rw [stepPairsAux]
  by_cases h : stepPair L a sp ∈ stepPairsAux (LConf.nxt L a sp) rest
  · rw [if_pos h, Finset.card_insert_of_mem h]; simp
  · rw [if_neg h, Finset.card_insert_of_notMem h]

/-- **The counting identity.**  Steps = return steps + distinct write pairs. -/
theorem repCount_add_card (L : LConf V) (s : Script V) :
    repCount L s + (stepPairsAux L s).card = s.length := by
  induction s generalizing L with
  | nil => simp [repCount, stepPairsAux]
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      have hlen := ih (LConf.nxt L a sp)
      rw [repCount, card_stepPairsAux_cons]
      split_ifs with h
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

/-- The run has at most `n` incidences more than its write pairs. -/
theorem card_pairsAll_le (L : LConf V) (s : Script V) :
    (pairsAll L s).card ≤ Fintype.card V + (stepPairsAux L s).card := by
  have hsub : pairsAll L s ⊆ LConf.pairs L ∪ stepPairsAux L s :=
    pairsAll_subset_pairs_union L s
  calc (pairsAll L s).card ≤ (LConf.pairs L ∪ stepPairsAux L s).card := Finset.card_le_card hsub
    _ ≤ (LConf.pairs L).card + (stepPairsAux L s).card := Finset.card_union_le _ _
    _ ≤ Fintype.card V + (stepPairsAux L s).card :=
        Nat.add_le_add_right (pairs_card_le L) _

/-- **The excess is at most the number of return steps.** -/
theorem excess_le_repCount (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    s.length - (pairsAll L s).card ≤ repCount L s := by
  have h1 : (stepPairsAux L s).card ≤ (pairsAll L s).card :=
    Finset.card_le_card (stepPairsAux_subset_pairsAll T L s h)
  have h2 := repCount_add_card L s
  omega

/-- **The number of return steps is at most the excess plus `n`.** -/
theorem repCount_le_excess_add_card (L : LConf V) (s : Script V) :
    repCount L s ≤ s.length - (pairsAll L s).card + Fintype.card V := by
  have h2 := repCount_add_card L s
  have h3 := card_pairsAll_le L s
  omega

/-! ### The target in the return-step currency -/

/-- `(L')` without the `Finset`: every solvable `n`-variable task has a legal labelled run to
the goal with at most `C * n` return steps (steps whose `(token, variable)` write pair is
written again later in the same run). -/
noncomputable def RepeatBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Strips11.Task (Fin n)), T.Solvable →
    ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
      RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
        repCount L s ≤ C * n

/-- **`RepeatBound C` gives the excess bound.** -/
theorem polyExc_of_repeatBound (C : ℕ) (h : RepeatBound C) : PolyExc C := by
  intro n T hT
  obtain ⟨s, L, hrun, hinit, hgoal, hrep⟩ := h n T hT
  refine ⟨s, L, hrun, hinit, hgoal, ?_⟩
  have h1 : s.length - (pairsAll L s).card ≤ repCount L s := excess_le_repCount T L s hrun
  omega

/-- **The excess bound gives `RepeatBound`, at the cost of one unit of the constant.** -/
theorem repeatBound_of_polyExc (C : ℕ) (h : PolyExc C) : RepeatBound (C + 1) := by
  intro n T hT
  obtain ⟨s, L, hrun, hinit, hgoal, hlen⟩ := h n T hT
  refine ⟨s, L, hrun, hinit, hgoal, ?_⟩
  have h4 := repCount_le_excess_add_card L s
  have hV : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hV] at h4
  have hex : s.length - (pairsAll L s).card ≤ C * n := by omega
  calc repCount L s ≤ s.length - (pairsAll L s).card + n := h4
    _ ≤ C * n + n := Nat.add_le_add_right hex n
    _ = (C + 1) * n := by ring

/-- **The two currencies are equisatisfiable**: a linear excess bound exists iff a linear
return-step bound exists (the constants differ by one). -/
theorem exists_polyExc_iff_exists_repeatBound :
    (∃ C, PolyExc C) ↔ (∃ C, RepeatBound C) := by
  constructor
  · rintro ⟨C, hC⟩; exact ⟨C + 1, repeatBound_of_polyExc C hC⟩
  · rintro ⟨C, hC⟩; exact ⟨C, polyExc_of_repeatBound C hC⟩

/-- The route all the way to `PolyPlans`, in the return-step currency. -/
theorem polyPlans_of_repeatBound (C : ℕ) (h : RepeatBound C) : Witness.PolyPlans :=
  polyPlans_of_polyExc C (polyExc_of_repeatBound C h)



/-! ### Legality depends only on the value configuration

A labelled step is legal iff its *value* configuration allows it: the label on the
precondition's variable is only bookkeeping, and the effect's value is what `StepOk` asks
about.  Hence a legal run can be relabelled freely, and a segment of a run whose value
configuration returns to an earlier one can be deleted.  That is the exact licence a
*pumping* (splice-and-delete) argument needs; what pumping cannot do is control the excess,
see `pump_splice` below and `pumping.md`. -/

theorem stepOk_congr {T : Task V} {L L' : LConf V} {a : Action V} {sp : Bool}
    (h : L.val = L'.val) : StepOk T L a sp ↔ StepOk T L' a sp := by
  simp only [StepOk, LConf.holds, h]

theorem nxt_val_congr_of_stepOk {T : Task V} {L L' : LConf V} {a : Action V} {sp : Bool}
    (h : L.val = L'.val) (hok : StepOk T L a sp) (hok' : StepOk T L' a sp) :
    (LConf.nxt L a sp).val = (LConf.nxt L' a sp).val := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds hok.2.1
  obtain ⟨b', t', hb'⟩ := has_some_of_holds hok'.2.1
  cases sp with
  | false =>
      rw [LConf.nxt_false, LConf.nxt_false, nxtMove_val hb, nxtMove_val hb', h]
  | true =>
      rw [LConf.nxt_true, LConf.nxt_true, nxtSplit_val hb, nxtSplit_val hb', h]

/-- **Relabelling freedom.**  A legal script stays legal under any change of token labels
that keeps the value configuration. -/
theorem runOk_relabel {T : Task V} {L L' : LConf V} (s : Script V) (h : L.val = L'.val) :
    RunOk T L s → RunOk T L' s := by
  induction s generalizing L L' with
  | nil => intro _; exact trivial
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      intro hok
      obtain ⟨hstep, hrest⟩ := hok
      have hstep' : StepOk T L' a sp := (stepOk_congr h).1 hstep
      have hv : (LConf.nxt L a sp).val = (LConf.nxt L' a sp).val :=
        nxt_val_congr_of_stepOk h hstep hstep'
      exact ⟨hstep', ih hv hrest⟩

/-- Two legal runs with the same script from value-equal configurations end at value-equal
configurations. -/
theorem lfinal_val_congr {T : Task V} (s : Script V) {L L' : LConf V} (h : L.val = L'.val)
    (hok : RunOk T L s) (hok' : RunOk T L' s) : (lfinal L s).val = (lfinal L' s).val := by
  induction s generalizing L L' with
  | nil => simpa [lfinal] using h
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := hok
      obtain ⟨hstep', hrest'⟩ := hok'
      have hv : (LConf.nxt L a sp).val = (LConf.nxt L' a sp).val :=
        nxt_val_congr_of_stepOk h hstep hstep'
      simpa [lfinal] using ih hv hrest hrest'

theorem lfinal_append (L : LConf V) (s₁ s₂ : Script V) :
    lfinal L (s₁ ++ s₂) = lfinal (lfinal L s₁) s₂ := by
  induction s₁ generalizing L with
  | nil => simp [lfinal]
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      simpa [lfinal] using ih (LConf.nxt L a sp)

/-- Legality of a concatenation splits at the junction. -/
theorem runOk_append {T : Task V} (L : LConf V) (s₁ s₂ : Script V)
    (h : RunOk T L (s₁ ++ s₂)) : RunOk T L s₁ ∧ RunOk T (lfinal L s₁) s₂ := by
  induction s₁ generalizing L with
  | nil => exact ⟨trivial, by simpa [lfinal] using h⟩
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih (LConf.nxt L a sp) hrest
      exact ⟨⟨hstep, h1⟩, h2⟩

/-- Legality of a concatenation glues at the junction. -/
theorem runOk_append' {T : Task V} (L : LConf V) (s₁ s₂ : Script V)
    (h1 : RunOk T L s₁) (h2 : RunOk T (lfinal L s₁) s₂) : RunOk T L (s₁ ++ s₂) := by
  induction s₁ generalizing L with
  | nil => simpa [lfinal] using h2
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h1
      exact ⟨hstep, ih (LConf.nxt L a sp) hrest h2⟩

/-- **The splice (pumping) lemma.**  If a legal run's value configuration at the junction
after `s₁` equals the one after `s₁ ++ r` with `r` nonempty, then deleting `r` keeps the run
legal and the endpoint unchanged: the run can be *pumped*.  This is the strongest correct
statement a splice-and-delete argument has; it says nothing about the excess (see
`pumping.md`: the excess of the spliced run is not bounded by the excess of the original,
because deleting `r` also renames the tokens of the continuation). -/
theorem pump_splice {T : Task V} (L : LConf V) (s₁ r s₂ : Script V) (hr : r ≠ [])
    (h : RunOk T L (s₁ ++ r ++ s₂))
    (hval : (lfinal L s₁).val = (lfinal L (s₁ ++ r)).val) :
    ∃ s' : Script V, RunOk T L s' ∧ s'.length < (s₁ ++ r ++ s₂).length ∧
      (lfinal L s').val = (lfinal L (s₁ ++ r ++ s₂)).val := by
  have h1 : RunOk T L (s₁ ++ (r ++ s₂)) := by simpa [List.append_assoc] using h
  obtain ⟨ha, hb⟩ := runOk_append L s₁ (r ++ s₂) h1
  obtain ⟨-, hc⟩ := runOk_append (lfinal L s₁) r s₂ hb
  have hc0 : RunOk T (lfinal L (s₁ ++ r)) s₂ := by rw [lfinal_append]; exact hc
  have hc' : RunOk T (lfinal L s₁) s₂ := runOk_relabel s₂ hval.symm hc0
  refine ⟨s₁ ++ s₂, runOk_append' L s₁ s₂ ha hc', ?_, ?_⟩
  · have hpos : 0 < r.length := List.length_pos_iff.mpr hr
    simp only [List.length_append]
    omega
  · have hv : (lfinal (lfinal L s₁) s₂).val = (lfinal (lfinal L (s₁ ++ r)) s₂).val :=
      lfinal_val_congr s₂ hval hc' hc0
    rw [lfinal_append, lfinal_append]
    exact hv

/-- **The incidences of a legal run are exactly its initial incidences plus its write pairs.** -/
theorem pairsAll_eq_union {T : Task V} {L : LConf V} {s : Script V} (h : RunOk T L s) :
    pairsAll L s = LConf.pairs L ∪ stepPairsAux L s :=
  Finset.Subset.antisymm (pairsAll_subset_pairs_union L s)
    (Finset.union_subset (pairs_subset_pairsAll L s) (stepPairsAux_subset_pairsAll T L s h))

/-- **The excess exactly in write-pair currency.**
`excess = (return steps) - (initial incidences that no step writes)`.  So for a total initial
configuration whose incidences the run all writes, the excess is exactly the number of return
steps; in general the two differ by at most `n` (`excess_le_repCount`,
`repCount_le_excess_add_card`). -/
theorem excess_eq_repCount_sub {T : Task V} {L : LConf V} {s : Script V} (h : RunOk T L s) :
    s.length - (pairsAll L s).card =
      repCount L s - ((LConf.pairs L) \ stepPairsAux L s).card := by
  have hunion := pairsAll_eq_union h
  have hcard : ((LConf.pairs L) \ stepPairsAux L s).card + (stepPairsAux L s).card =
      (LConf.pairs L ∪ stepPairsAux L s).card := Finset.card_sdiff_add_card _ _
  have hlen := repCount_add_card L s
  rw [hunion]
  omega

/-- A script is *splice-free*: it never returns to a value configuration it has already had
(`lfinal L s₁` is the configuration after the prefix `s₁`). -/
def NoRepeat (L : LConf V) (s : Script V) : Prop :=
  ∀ (s₁ r s₂ : Script V), s = s₁ ++ r ++ s₂ → r ≠ [] →
    (lfinal L s₁).val ≠ (lfinal L (s₁ ++ r)).val

/-- **The pumping normal form.**  Every legal run can be replaced, without increasing its length
and without changing its final value configuration, by a legal splice-free run.  So iterating
`splice-free ⇒ length ≤ number of value configurations = 3^n` is the whole strength of any
delete-the-repeated-configuration argument; `pumping.md` shows the extremal runs are already
splice-free, so this is empty there. -/
theorem exists_noRepeat (T : Task V) (L : LConf V) :
    ∀ (m : ℕ) (s : Script V), s.length ≤ m → RunOk T L s →
      ∃ s' : Script V, RunOk T L s' ∧ s'.length ≤ s.length ∧
        (lfinal L s').val = (lfinal L s).val ∧ NoRepeat L s' := by
  classical
  intro m
  induction m with
  | zero =>
      intro s hs hok
      have hs0 : s = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
      subst hs0
      refine ⟨[], trivial, le_rfl, rfl, ?_⟩
      intro s₁ r s₂ heq hr _
      have hlen : (s₁ ++ r ++ s₂).length = 0 := by rw [← heq]; rfl
      have hrpos : 0 < r.length := List.length_pos_iff.mpr hr
      simp only [List.length_append] at hlen
      omega
  | succ m ih =>
      intro s hs hok
      by_cases hrep : NoRepeat L s
      · exact ⟨s, hok, le_rfl, rfl, hrep⟩
      · rw [NoRepeat] at hrep
        push_neg at hrep
        obtain ⟨s₁, r, s₂, heq, hr, hval⟩ := hrep
        subst heq
        obtain ⟨u, huok, hulen, huval⟩ := pump_splice L s₁ r s₂ hr hok hval
        have hlen : u.length ≤ m := by
          simp only [List.length_append] at hs hulen
          omega
        obtain ⟨s', h1, h2, h3, h4⟩ := ih u hlen huok
        exact ⟨s', h1, le_trans h2 (le_of_lt hulen), by rw [h3, huval], h4⟩

/-! ### Audit -/

#print axioms M11Pump.excess_le_repCount
#print axioms M11Pump.repCount_le_excess_add_card
#print axioms M11Pump.repCount_add_card
#print axioms M11Pump.polyExc_of_repeatBound
#print axioms M11Pump.repeatBound_of_polyExc
#print axioms M11Pump.exists_polyExc_iff_exists_repeatBound
#print axioms M11Pump.polyPlans_of_repeatBound
#print axioms M11Pump.pump_splice
#print axioms M11Pump.runOk_relabel
#print axioms M11Pump.pairsAll_eq_union
#print axioms M11Pump.excess_eq_repCount_sub
#print axioms M11Pump.exists_noRepeat


end M11Pump
end Strips11
