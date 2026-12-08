/-
  m13 / swarm smw3svo6y.

  Local accounting of the excess `L - (number of distinct (token, variable) incidences)`.

  `Strips11/M4Laps.lean` makes `PolyExc C` a formal statement but leaves the excess as a global
  property of the whole run.  This file makes it *local*:

  * a legal step changes the incidence set by at most one pair (`pairs_nxtMove_subset`,
    `pairs_nxtSplit`);
  * a SPLIT step always contributes a genuinely new incidence, because the fresh label is not the
    label of any token that is still alive (`fresh_not_mem_labels`, `fresh_gt`) and no token ever
    dies (`labels_step`);
  * hence, with `acc` accumulating the union of the incidences and counting the steps that add
    nothing new, the exact identity
    `length + #(initial incidences) = #(all incidences) + #(repeat steps)`
    holds for every legal labelled run.

  Consequently the excess of a run equals `#(repeat steps) - #(initial tokens)`, and every repeat
  step is a MOVE.  `PolyExc C` is therefore equivalent to a statement about MOVE steps only: there
  is a legal run with at most `C * n` more move-steps than initial tokens, above the number of
  incidences it creates.  That is the sharpest local form of the target.

  Everything is inside `namespace Strips11`, as `lean/check.sh` requires.
-/
import Strips11.Laps

namespace Strips11
namespace M13

open Strips11 M4Laps

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### The fresh label -/

/-- Every live label is strictly smaller than the fresh one. -/
theorem fresh_gt {L : LConf V} {t : ℕ} (h : t ∈ LConf.labels L) : t < LConf.fresh L := by
  obtain ⟨v, b, hv⟩ := mem_labels.1 h
  have hterm : ((L v).map Prod.snd).getD 0 = t := by rw [hv]; rfl
  have hle : ((L v).map Prod.snd).getD 0
      ≤ Finset.univ.sum (fun w => ((L w).map Prod.snd).getD 0) := by
    refine Finset.single_le_sum (f := fun w => ((L w).map Prod.snd).getD 0) ?_ (Finset.mem_univ v)
    intro i _
    exact Nat.zero_le _
  unfold LConf.fresh
  omega

/-- The fresh label is not live. -/
theorem fresh_not_mem_labels (L : LConf V) : LConf.fresh L ∉ LConf.labels L := by
  intro h
  have := fresh_gt h
  omega

/-- No configuration carries the pair `(fresh L, v)`. -/
theorem fresh_pair_not_mem_pairs (L : LConf V) (v : V) :
    (LConf.fresh L, v) ∉ LConf.pairs L := by
  intro h
  obtain ⟨c, hc⟩ := mem_pairs.1 h
  exact fresh_not_mem_labels L (mem_labels.2 ⟨v, c, hc⟩)

/-! ### What one step does to the incidence set -/

/-- A MOVE changes the incidence set by at most the single pair of the moving token at the
effect's variable. -/
theorem pairs_nxtMove_subset {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) :
    LConf.pairs (LConf.nxtMove L a) ⊆ insert (t, a.eff.var) (LConf.pairs L) := by
  intro p hp
  obtain ⟨u, w⟩ := p
  rw [Finset.mem_insert, mem_pairs]
  obtain ⟨c, hc⟩ := mem_pairs.1 hp
  rw [LConf.nxtMove_apply hb] at hc
  by_cases hw : w = a.eff.var
  · rw [if_pos hw] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    exact Or.inl (by rw [← hc.2, hw])
  · rw [if_neg hw] at hc
    by_cases hw2 : w = a.pre.var
    · rw [if_pos hw2] at hc
      exact absurd hc (by simp)
    · rw [if_neg hw2] at hc
      exact Or.inr ⟨c, hc⟩

/-- A SPLIT replaces the (empty) incidence set of the effect's variable by the fresh token. -/
theorem pairs_nxtSplit {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hfree : L a.eff.var = none) :
    LConf.pairs (LConf.nxtSplit L a)
      = insert (LConf.fresh L, a.eff.var) (LConf.pairs L) := by
  ext p
  obtain ⟨u, w⟩ := p
  rw [Finset.mem_insert, mem_pairs, mem_pairs]
  constructor
  · rintro ⟨c, hc⟩
    rw [LConf.nxtSplit_apply hb] at hc
    by_cases hw : w = a.eff.var
    · rw [if_pos hw] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact Or.inl (by rw [← hc.2, hw])
    · rw [if_neg hw] at hc
      exact Or.inr ⟨c, hc⟩
  · rintro (h | ⟨c, hc⟩)
    · have h' : u = LConf.fresh L ∧ w = a.eff.var := Prod.mk.injEq .. ▸ h
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨a.eff.val, by rw [LConf.nxtSplit_apply hb, if_pos rfl]⟩
    · refine ⟨c, ?_⟩
      rw [LConf.nxtSplit_apply hb]
      by_cases hw : w = a.eff.var
      · rw [hw] at hc
        rw [hfree] at hc
        exact absurd hc (by simp)
      · rw [if_neg hw]
        exact hc


/-! ### The accumulator: incidences and repeat steps -/

/-- The pairs a single step can add to the incidence set.  It has at most one element. -/
noncomputable def stepNew (L : LConf V) (a : Action V) (sp : Bool) : Finset (ℕ × V) :=
  LConf.pairs (LConf.nxt L a sp) \ LConf.pairs L

/-- A legal step always produces incidences inside `insert c P` for a single `c`, provided `P`
contains the current incidences. -/
theorem exists_cand {T : Strips11.Task V} {L : LConf V} {a : Action V} {sp : Bool}
    {P : Finset (ℕ × V)} (hstep : StepOk T L a sp) (hmono : LConf.pairs L ⊆ P) :
    ∃ c : ℕ × V, LConf.pairs (LConf.nxt L a sp) ⊆ insert c P := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds hstep.2.1
  obtain ⟨-, -, hmove, hsplit⟩ := hstep
  cases sp with
  | false =>
      refine ⟨(t, a.eff.var), ?_⟩
      rw [LConf.nxt_false]
      intro p hp
      have h1 := pairs_nxtMove_subset (L := L) (a := a) hb hp
      rcases Finset.mem_insert.1 h1 with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hmono h)
  | true =>
      have hfree : L a.eff.var = none := LConf.val_eq_none.1 (hsplit rfl)
      refine ⟨(LConf.fresh L, a.eff.var), ?_⟩
      rw [LConf.nxt_true, pairs_nxtSplit hb hfree]
      intro p hp
      rcases Finset.mem_insert.1 hp with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hmono h)

/-- A set that lies in `insert c P` increases the cardinality of `P` by at most one, and by
exactly one unless it lies in `P`. -/
theorem card_union_self_add {P S : Finset (ℕ × V)} {c : ℕ × V} (hS : S ⊆ insert c P) :
    (P ∪ S).card + (if S ⊆ P then 1 else 0) = P.card + 1 := by
  by_cases hsub : S ⊆ P
  · have hunion : P ∪ S = P := by
      refine Finset.Subset.antisymm ?_ Finset.subset_union_left
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact h
      · exact hsub h
    rw [if_pos hsub, hunion]
  · rw [if_neg hsub]
    obtain ⟨x, hxS, hxP⟩ : ∃ x, x ∈ S ∧ x ∉ P := by
      by_contra h
      push_neg at h
      exact hsub h
    have hcS : c ∈ S := by
      have hx := hS hxS
      rcases Finset.mem_insert.1 hx with h | h
      · exact h ▸ hxS
      · exact absurd h hxP
    have hcP : c ∉ P := by
      intro hc
      exact hsub (fun y hy => by
        rcases Finset.mem_insert.1 (hS hy) with h | h
        · rw [h]; exact hc
        · exact h)
    have hunion : P ∪ S = insert c P := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro y hy
        rcases Finset.mem_union.1 hy with h | h
        · exact Finset.mem_insert_of_mem h
        · exact hS h
      · intro y hy
        rcases Finset.mem_insert.1 hy with h | h
        · rw [h]
          exact Finset.mem_union_right _ hcS
        · exact Finset.mem_union_left _ h
    rw [hunion, Finset.card_insert_of_notMem hcP]

/-- The token of an incidence is a live label. -/
theorem label_mem_of_mem_pairs {L : LConf V} {p : ℕ × V} (hp : p ∈ LConf.pairs L) :
    p.1 ∈ LConf.labels L := by
  obtain ⟨u, w⟩ := p
  obtain ⟨b, hb⟩ := mem_pairs.1 hp
  exact mem_labels.2 ⟨w, b, hb⟩

/-- The incidences of a configuration are part of the incidences of any run from it. -/
theorem pairs_subset_pairsAll (L : LConf V) (s : Script V) :
    LConf.pairs L ⊆ pairsAll L s := by
  cases s with
  | nil => exact Finset.Subset.refl _
  | cons hd rest => exact Finset.subset_union_left

/-- The deterministic walk that accumulates the incidence set and counts the steps that add no
new incidence.  Component `.1` is the final labelling, `.2.1` the accumulated incidences and
`.2.2` the number of *repeat steps*. -/
noncomputable def acc (L : LConf V) (P : Finset (ℕ × V)) (r : ℕ) :
    Script V → LConf V × Finset (ℕ × V) × ℕ
  | [] => (L, P, r)
  | (a, sp) :: rest =>
      acc (LConf.nxt L a sp) (P ∪ LConf.pairs (LConf.nxt L a sp))
        (if LConf.pairs (LConf.nxt L a sp) ⊆ P then r + 1 else r) rest

/-- The number of MOVE steps of a script. -/
def countMoves (s : Script V) : ℕ := (s.filter (fun q => !q.2)).length

theorem countMoves_cons_true (a : Action V) (rest : Script V) :
    countMoves ((a, true) :: rest) = countMoves rest := rfl

theorem countMoves_cons_false (a : Action V) (rest : Script V) :
    countMoves ((a, false) :: rest) = countMoves rest + 1 := rfl

/-! ### The invariant -/

theorem acc_spec (T : Strips11.Task V) :
    ∀ (s : Script V) (L : LConf V) (P : Finset (ℕ × V)) (r : ℕ),
      LConf.pairs L ⊆ P →
      (∀ p ∈ P, p.1 ∈ LConf.labels L) →
      RunOk T L s →
      pairsAll L s ⊆ (acc L P r s).2.1 ∧
      (acc L P r s).2.1 ⊆ P ∪ pairsAll L s ∧
      (acc L P r s).2.1.card + (acc L P r s).2.2 = P.card + r + s.length ∧
      (∀ p ∈ (acc L P r s).2.1, p.1 ∈ LConf.labels (acc L P r s).1) ∧
      (acc L P r s).2.2 ≤ r + countMoves s ∧
      P ⊆ (acc L P r s).2.1 := by
  intro s
  induction s with
  | nil =>
      intro L P r hmono halive _
      exact ⟨hmono, Finset.subset_union_left, by simp [acc], halive, by simp [acc, countMoves],
        by simp [acc]⟩
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      intro L P r hmono halive hok
      obtain ⟨hstep, hrest⟩ := hok
      obtain ⟨c, hc⟩ := exists_cand hstep hmono
      have hcard := card_union_self_add (P := P) (S := LConf.pairs (LConf.nxt L a sp)) hc
      have halive' : ∀ p ∈ P ∪ LConf.pairs (LConf.nxt L a sp),
          p.1 ∈ LConf.labels (LConf.nxt L a sp) := by
        intro p hp
        rcases Finset.mem_union.1 hp with h | h
        · exact labels_step hstep (halive p h)
        · exact label_mem_of_mem_pairs h
      have hIH := ih (LConf.nxt L a sp) (P ∪ LConf.pairs (LConf.nxt L a sp))
        (if LConf.pairs (LConf.nxt L a sp) ⊆ P then r + 1 else r) Finset.subset_union_right
        halive' hrest
      obtain ⟨hIH1, hIH2, hIH3, hIH4, hIH5, hIH6⟩ := hIH
      have hunf : acc L P r ((a, sp) :: rest)
          = acc (LConf.nxt L a sp) (P ∪ LConf.pairs (LConf.nxt L a sp))
              (if LConf.pairs (LConf.nxt L a sp) ⊆ P then r + 1 else r) rest := rfl
      rw [hunf]
      refine ⟨?_, ?_, ?_, hIH4, ?_, ?_⟩
      · -- every incidence of the run is accumulated
        rw [pairsAll]
        intro p hp
        rcases Finset.mem_union.1 hp with h | h
        · exact hIH6 (Finset.mem_union_left _ (hmono h))
        · exact hIH1 h
      · -- the accumulation stays inside `P` plus the run's incidences
        intro p hp
        have h1 := hIH2 hp
        rw [pairsAll]
        rcases Finset.mem_union.1 h1 with h | h
        · rcases Finset.mem_union.1 h with h' | h'
          · exact Finset.mem_union_left _ h'
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (pairs_subset_pairsAll _ _ h'))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
      · -- the cardinality identity
        have hr' : (if LConf.pairs (LConf.nxt L a sp) ⊆ P then r + 1 else r)
            = r + (if LConf.pairs (LConf.nxt L a sp) ⊆ P then 1 else 0) := by
          by_cases h : LConf.pairs (LConf.nxt L a sp) ⊆ P <;> simp [h]
        have hlen : ((a, sp) :: rest).length = rest.length + 1 := rfl
        rw [hlen]
        omega
      · -- the repeat count only counts MOVE steps
        cases sp with
        | false =>
            have hrle : (if LConf.pairs (LConf.nxt L a false) ⊆ P then r + 1 else r) ≤ r + 1 := by
              by_cases h : LConf.pairs (LConf.nxt L a false) ⊆ P <;> simp [h]
            simp only [countMoves_cons_false]
            omega
        | true =>
            have hfree : L a.eff.var = none := LConf.val_eq_none.1 (hstep.2.2.2 rfl)
            obtain ⟨b, t, hb⟩ := has_some_of_holds hstep.2.1
            have hnotsub : ¬ LConf.pairs (LConf.nxt L a true) ⊆ P := by
              intro hsub
              have h1 : (LConf.fresh L, a.eff.var) ∈ LConf.pairs (LConf.nxt L a true) := by
                rw [LConf.nxt_true, pairs_nxtSplit hb hfree]
                exact Finset.mem_insert_self _ _
              exact fresh_not_mem_labels L (halive _ (hsub h1))
            have hzero : (if LConf.pairs (LConf.nxt L a true) ⊆ P then r + 1 else r) = r := by
              simp [hnotsub]
            simp only [countMoves_cons_true]
            exact le_trans hIH5 (by rw [hzero])
      · -- the accumulator contains the seed
        exact Finset.Subset.trans Finset.subset_union_left hIH6

/-- The accumulator's incidence set is the incidence set of the run. -/
theorem acc_pairs_eq (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (hok : RunOk T L s) :
    (acc L (LConf.pairs L) 0 s).2.1 = pairsAll L s := by
  have hspec := acc_spec T s L (LConf.pairs L) 0 (Finset.Subset.refl _)
    (fun p hp => label_mem_of_mem_pairs hp) hok
  obtain ⟨h1, h2, -⟩ := hspec
  have h3 : LConf.pairs L ∪ pairsAll L s = pairsAll L s := by
    refine Finset.Subset.antisymm ?_ Finset.subset_union_right
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact pairs_subset_pairsAll L s h
    · exact h
  refine Finset.Subset.antisymm ?_ h1
  intro x hx
  have hx2 := h2 hx
  rwa [h3] at hx2

/-- **The local accounting identity.**  For every legal labelled run, the length plus the number
of incidences of the start configuration equals the number of distinct incidences of the run plus
the number of *repeat steps* (steps that create no new incidence).  Equivalently, the excess
`length - #incidences` is `#repeat steps - #(tokens at the start)`. -/
theorem excess_identity (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (hok : RunOk T L s) :
    (pairsAll L s).card + (acc L (LConf.pairs L) 0 s).2.2
      = (LConf.pairs L).card + s.length := by
  have h := (acc_spec T s L (LConf.pairs L) 0 (Finset.Subset.refl _)
    (fun p hp => label_mem_of_mem_pairs hp) hok).2.2.1
  rw [acc_pairs_eq T L s hok] at h
  exact h

/-- **The excess is produced by MOVE steps only.**  Every SPLIT creates a genuinely new
incidence, so the excess `length - (#incidences)` is bounded by the number of MOVE steps above the
number of tokens the run starts with. -/
theorem excess_le_moves (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (hok : RunOk T L s) :
    s.length + (LConf.pairs L).card ≤ (pairsAll L s).card + countMoves s := by
  have hspec := acc_spec T s L (LConf.pairs L) 0 (Finset.Subset.refl _)
    (fun p hp => label_mem_of_mem_pairs hp) hok
  have hid := hspec.2.2.1
  rw [acc_pairs_eq T L s hok] at hid
  have hbound := hspec.2.2.2.2.1
  omega

/-! ### The target, restated locally -/

/-- A run made only of SPLIT steps has no excess at all. -/
theorem split_only_no_excess (T : Strips11.Task V) (L : LConf V) (s : Script V)
    (hok : RunOk T L s) (hmoves : countMoves s = 0) :
    s.length ≤ (pairsAll L s).card := by
  have := excess_le_moves T L s hok
  omega

/-- **`PolyExc C`, restated.**  The excess of a run is `#(repeat steps) - #(tokens at the
start)`, so the target hypothesis is exactly a bound on the number of steps that add no new
(token, variable) incidence.  Every such step is a MOVE, and the count is above the number of
tokens the run starts with. -/
theorem polyExc_iff_repeat (C : ℕ) :
    PolyExc C ↔
      ∀ (n : ℕ) (T : Strips11.Task (Fin n)), T.Solvable →
        ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
          RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
            (acc L (LConf.pairs L) 0 s).2.2 ≤ (LConf.pairs L).card + C * n := by
  constructor
  · rintro h n T hT
    obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := h n T hT
    exact ⟨s, L, hrun, hstart, hgoal, by have := excess_identity T L s hrun; omega⟩
  · rintro h n T hT
    obtain ⟨s, L, hrun, hstart, hgoal, hrep⟩ := h n T hT
    exact ⟨s, L, hrun, hstart, hgoal, by have := excess_identity T L s hrun; omega⟩

/-! ### Audit -/

#print axioms excess_identity
#print axioms polyExc_iff_repeat
#print axioms split_only_no_excess
#print axioms excess_le_moves
#print axioms acc_pairs_eq
#print axioms pairs_nxtSplit
#print axioms pairs_nxtMove_subset

end M13
end Strips11
