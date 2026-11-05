/-
  The asymmetry of the excess under extending a plan (swarm smw3u181o, member m3).

  `excess_append_ge` (machine-checked): for a legal run of `p ++ q`,
  `excess (lfinal L p) q <= excess L (p ++ q)` -- a SUFFIX of one fixed run never has a larger excess
  than the whole run, because `pairsAll` of the whole contains `pairsAll` of the suffix and each step
  of `p` adds at most one incidence.  Read exactly: this compares the two halves of ONE run, so it
  says nothing about two different plans; in particular it is not "the excess of `q` from the initial
  configuration".

  The other direction is FALSE: appending an action to a plan CAN lower the excess, from `n = 3`
  on.  Minimal witness (addendum 105; brute-forced here, `cert3.py` in the member's directory):
  `n = 3`, `init = 0^3`, `goal = {x0 = 1, x2 = 0}`, `A0 = (x1=0 -> x2=0)`, `A1 = (x2=0 -> x0=1)`;
  `[A1]` has length 1 and excess `-1`, `[A1, A0]` has length 2 and excess `-2`.  Exhaustive: no
  `n = 2` task and no `n = 3` task with one action exhibits it; 246 of the 80,260 tasks with at most
  3 actions do.  So "the excess-minimising plan may be taken shortest" is false from `n = 3` on --
  the sharpest form of the failure of that reading.  (`PolyExc` allows any plan, so this costs the
  target nothing, but any proof must range over all plans.)
-/
import Strips11.ExcessLocal

namespace Strips11
namespace M3Append

open Strips11 M4Laps M4Laps.LConf M13

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Splitting a script -/

theorem lfinal_append (L : LConf V) (p q : Script V) :
    lfinal L (p ++ q) = lfinal (lfinal L p) q := by
  induction p generalizing L with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      exact ih (LConf.nxt L a sp)

/-- The incidences of a concatenated run are those of the first part together with those of the
second part. -/
theorem pairsAll_append (L : LConf V) (p q : Script V) :
    pairsAll L (p ++ q) = pairsAll L p ∪ pairsAll (lfinal L p) q := by
  induction p generalizing L with
  | nil =>
      apply Finset.ext
      intro x
      simp only [List.nil_append, lfinal, pairsAll, Finset.mem_union]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact pairs_subset_pairsAll L q h
        · exact h
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      simp only [List.cons_append, pairsAll, lfinal]
      rw [ih (LConf.nxt L a sp), Finset.union_assoc]

/-- The incidences of the last configuration of a run are incidences of the run. -/
theorem pairs_lfinal_subset_pairsAll (L : LConf V) (p : Script V) :
    LConf.pairs (lfinal L p) ⊆ pairsAll L p := by
  induction p generalizing L with
  | nil => exact Finset.Subset.refl _
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      exact Finset.Subset.trans (ih (LConf.nxt L a sp)) Finset.subset_union_right

theorem runOk_append (T : Task V) (L : LConf V) (p q : Script V) :
    RunOk T L (p ++ q) ↔ RunOk T L p ∧ RunOk T (lfinal L p) q := by
  induction p generalizing L with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      exact ⟨fun h => ⟨⟨h.1, ((ih (LConf.nxt L a sp)).1 h.2).1⟩,
                     ((ih (LConf.nxt L a sp)).1 h.2).2⟩,
             fun h => ⟨h.1.1, ((ih (LConf.nxt L a sp)).2 ⟨h.1.2, h.2⟩)⟩⟩

/-! ### No token ever dies -/

theorem pairs_nxtSplit_card {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hfree : L a.eff.var = none) :
    (LConf.pairs (LConf.nxtSplit L a)).card = (LConf.pairs L).card + 1 := by
  rw [pairs_nxtSplit hb hfree, Finset.card_insert_of_notMem (fresh_pair_not_mem_pairs L a.eff.var)]

/-- A one-variable pair existential, normal form for the `mem_pairs` computations below. -/
theorem exists_some_pair {x : Bool} {t u : ℕ} :
    (∃ c : Bool, (some (x, t) : Option (Bool × ℕ)) = some (c, u)) ↔ u = t := by
  constructor
  · rintro ⟨c, hc⟩
    exact (congrArg Prod.snd (Option.some.inj hc)).symm
  · intro h
    subst h
    exact ⟨x, rfl⟩

/-- The exact effect of a MOVE on the incidence set: only the moving token's pair moves, and a
token keeps its label, so the pair `(label, variable)` follows the token. -/
theorem pairs_nxtMove_eq {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none) :
    LConf.pairs (LConf.nxtMove L a)
      = insert (t, a.eff.var) ((LConf.pairs L).erase (t, a.pre.var)) := by
  classical
  ext p
  obtain ⟨u, w⟩ := p
  rw [mem_pairs, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, mem_pairs,
    LConf.nxtMove_apply hb]
  by_cases hw : w = a.eff.var
  · subst hw
    rw [if_pos rfl]
    simp only [exists_some_pair]
    constructor
    · intro h
      exact Or.inl ⟨h, trivial⟩
    · rintro (⟨hu, -⟩ | ⟨-, ⟨c, hc⟩⟩)
      · exact hu
      · rcases hfree with h | h
        · rw [h.symm, hb] at hc
          exact (congrArg Prod.snd (Option.some.inj hc)).symm
        · rw [h] at hc
          exact absurd hc (by simp)
  · rw [if_neg hw]
    by_cases hw2 : w = a.pre.var
    · rw [if_pos hw2]
      constructor
      · rintro ⟨c, hc⟩
        exact absurd hc (by simp)
      · rintro (h1 | ⟨hne, ⟨c, hc⟩⟩)
        · exfalso
          simp_all
        · exfalso
          rw [hw2, hb] at hc
          simp_all
    · rw [if_neg hw2]
      constructor
      · rintro ⟨c, hc⟩
        exact Or.inr ⟨fun hcon => hw2 (congrArg Prod.snd hcon), ⟨c, hc⟩⟩
      · rintro (⟨-, hwv⟩ | ⟨-, ⟨c, hc⟩⟩)
        · exfalso
          exact hw hwv
        · exact ⟨c, hc⟩

theorem pairs_nxtMove_card {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t))
    (hfree : a.pre.var = a.eff.var ∨ L a.eff.var = none) :
    (LConf.pairs (LConf.nxtMove L a)).card = (LConf.pairs L).card := by
  classical
  have hmem : (t, a.pre.var) ∈ LConf.pairs L := mem_pairs.2 ⟨b, hb⟩
  rw [pairs_nxtMove_eq hb hfree]
  by_cases hsame : a.pre.var = a.eff.var
  · rw [← hsame, Finset.insert_erase hmem]
  · have hnot : (t, a.eff.var) ∉ LConf.pairs L := by
      rintro h
      obtain ⟨c, hc⟩ := mem_pairs.1 h
      rcases hfree with h | h
      · exact hsame h
      · rw [h] at hc
        exact absurd hc (by simp)
    have hpos : 0 < (LConf.pairs L).card := Finset.card_pos.2 ⟨_, hmem⟩
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_erase]; exact fun h => hnot h.2),
      Finset.card_erase_of_mem hmem]
    omega

/-- **No token ever dies.**  A legal step never decreases the number of (token, variable)
incidences, and a SPLIT raises it by exactly one. -/
theorem pairs_card_step {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) :
    (LConf.pairs (LConf.nxt L a sp)).card
      = (LConf.pairs L).card + (if sp then 1 else 0) := by
  obtain ⟨-, hpre, hmove, hsplit⟩ := h
  obtain ⟨b, t, hb⟩ := has_some_of_holds hpre
  cases sp with
  | false =>
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      refine pairs_nxtMove_card hb ?_
      rcases hmove rfl with h' | h'
      · exact Or.inl h'
      · exact Or.inr (LConf.val_eq_none.1 h')
  | true =>
      simp only [if_true]
      exact pairs_nxtSplit_card hb (LConf.val_eq_none.1 (hsplit rfl))

theorem pairs_card_mono (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (LConf.pairs L).card ≤ (LConf.pairs (lfinal L s)).card := by
  induction s generalizing L with
  | nil => exact Nat.le_refl _
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      have h1 := pairs_card_step (T := T) hstep
      have h2 := ih (LConf.nxt L a sp) hrest
      simp only [lfinal]
      omega

/-! ### Prepending an action cannot lower the excess -/

theorem pairsAll_append_card_le (T : Task V) (L : LConf V) (p q : Script V)
    (h : RunOk T L (p ++ q)) :
    (pairsAll L (p ++ q)).card ≤ (pairsAll (lfinal L p) q).card + p.length := by
  classical
  have hsplit := (runOk_append T L p q).1 h
  have hsub : LConf.pairs (lfinal L p) ⊆ pairsAll L p ∩ pairsAll (lfinal L p) q := by
    intro x hx
    exact Finset.mem_inter.2 ⟨pairs_lfinal_subset_pairsAll L p hx,
      pairs_subset_pairsAll (lfinal L p) q hx⟩
  have hcard_union : (pairsAll L p ∪ pairsAll (lfinal L p) q).card
      ≤ (pairsAll L p).card + (pairsAll (lfinal L p) q).card - (LConf.pairs (lfinal L p)).card := by
    have hunion := Finset.card_union_add_card_inter (pairsAll L p) (pairsAll (lfinal L p) q)
    have hle : (LConf.pairs (lfinal L p)).card ≤ (pairsAll L p ∩ pairsAll (lfinal L p) q).card :=
      Finset.card_le_card hsub
    omega
  have hpref : (pairsAll L p).card ≤ (LConf.pairs (lfinal L p)).card + p.length := by
    have hid := excess_identity T L p hsplit.1
    have hmono := pairs_card_mono T L p hsplit.1
    omega
  rw [pairsAll_append]
  calc (pairsAll L p ∪ pairsAll (lfinal L p) q).card
      ≤ (pairsAll L p).card + (pairsAll (lfinal L p) q).card - (LConf.pairs (lfinal L p)).card := hcard_union
    _ ≤ ((LConf.pairs (lfinal L p)).card + p.length) + (pairsAll (lfinal L p) q).card
          - (LConf.pairs (lfinal L p)).card := by
        apply Nat.sub_le_sub_right
        omega
    _ = (pairsAll (lfinal L p) q).card + p.length := by omega

/-- The excess of a script run from a labelling: `length - #(incidences)`. -/
noncomputable def excess (L : LConf V) (s : Script V) : ℤ :=
  (s.length : ℤ) - ((pairsAll L s).card : ℤ)

/-- **Prepending never lowers the excess.**  For every legal run of `p ++ q`, the excess of the
suffix run (from the configuration that `p` reaches) is at most the excess of the whole run.
Because the labelled run of a plan is unique given the plan and the goal configuration
(`M15.run_unique`), this is a statement about plans: if `π` and `extra ++ π` both solve a task,
then `excess (extra ++ π) ≥ excess π`.  `cert3.py` shows the corresponding statement for
APPENDING is false. -/
theorem excess_append_ge (T : Task V) (L : LConf V) (p q : Script V)
    (h : RunOk T L (p ++ q)) :
    excess (lfinal L p) q ≤ excess L (p ++ q) := by
  have hmain := pairsAll_append_card_le T L p q h
  unfold excess
  have hcast : ((pairsAll L (p ++ q)).card : ℤ)
      ≤ ((pairsAll (lfinal L p) q).card : ℤ) + (p.length : ℤ) := by
    exact_mod_cast hmain
  simp only [List.length_append]
  omega

/-! ### Audit -/

#print axioms pairs_nxtMove_eq
#print axioms pairs_nxtMove_card
#print axioms pairs_nxtSplit_card
#print axioms pairs_card_step
#print axioms pairs_card_mono
#print axioms pairsAll_append
#print axioms pairsAll_append_card_le
#print axioms excess_append_ge

end M3Append
end Strips11
