/-
  L2 (swarm smw3svo6y, member m6): pebble motion, the diMAPF comparison, and the one thing that
  does transfer -- the condensation localisation of repeats.

  CORRECTION to `RESULTS.md` (recorded as addendum 102).  The old motivation said that `PolyPlans`
  would settle the small-solution hypothesis for general diMAPF and that this is open.  It is not:
  Nebel (ICAPS 2023, arXiv:2210.04590) Theorem 18 proves the small-solution hypothesis for strongly
  connected digraphs, the passage after his Hypothesis 1 carries it to arbitrary digraphs by
  condensation, and Theorem 19 states diMAPF is NP-complete -- NP membership IS the small-solution
  statement.  So every solvable diMAPF instance has a polynomial-length plan, and nothing about
  STRIPS-1-1 is inherited from it: diMAPF compiles into STRIPS-1-1 length-preservingly (so
  `PolyPlans` implies the diMAPF theorem, vacuously as evidence), while the token game is diMAPF
  minus the condition "at most one literal per variable is occupied" and the gap is Theta(n)
  (relaxed optimum `|G|` against 39 at `Path6`).

  What does transfer is a technique, not a theorem: `run_mono` -- a token's literals form a walk in
  the literal digraph, hence its SCC is monotone in the condensation -- and
  `repeated_literal_confined` -- a token that occupies a literal both before and after occupying
  another one keeps both inside a single SCC.  So every repeat is intra-SCC circulation: the excess
  is an intra-SCC quantity.
-/
import Strips11.Laps

set_option linter.unusedSectionVars false

namespace Strips11
namespace M6

open Strips11
open Strips11.M4Laps

universe u

variable {V : Type u} [DecidableEq V]

/-! ### The literal digraph -/

/-- An arc of the literal digraph: some action of the task has `l` as precondition and `l'`
as effect.  (Written componentwise so that it can be introduced from field equations.) -/
def Arc (T : Task V) (l l' : Lit V) : Prop :=
  ∃ a ∈ T.acts, a.pre.var = l.var ∧ a.pre.val = l.val ∧ a.eff.var = l'.var ∧ a.eff.val = l'.val

/-- The componentwise form agrees with "some action takes `l` to `l'`". -/
theorem arc_def {T : Task V} {l l' : Lit V} :
    Arc T l l' ↔ ∃ a ∈ T.acts, a.pre.var = l.var ∧ a.pre.val = l.val ∧
      a.eff.var = l'.var ∧ a.eff.val = l'.val := Iff.rfl

/-- Reachability in the literal digraph. -/
def Reach (T : Task V) (l l' : Lit V) : Prop := Relation.ReflTransGen (Arc T) l l'

theorem reach_single {T : Task V} {l l' : Lit V} (h : Arc T l l') : Reach T l l' :=
  Relation.ReflTransGen.single h

theorem reach_refl {T : Task V} (l : Lit V) : Reach T l l := Relation.ReflTransGen.refl

theorem reach_trans {T : Task V} {l m l' : Lit V} (h : Reach T l m) (h2 : Reach T m l') :
    Reach T l l' := Relation.ReflTransGen.trans h h2

/-! ### Labels -/

/-- The labelling is injective: no label occurs on two different variables.  A legal run
preserves this, and `PolyExc` may assume it, since the prover chooses the start labelling. -/
def Distinct (L : LConf V) : Prop :=
  ∀ (v w : V) (t : ℕ) (b b' : Bool), L v = some (b, t) → L w = some (b', t) → v = w

variable [Fintype V]

/-- The canonical fresh label is not yet used. -/
theorem fresh_notin (L : LConf V) : LConf.fresh L ∉ LConf.labels L := by
  rw [mem_labels]
  rintro ⟨v, b, hv⟩
  have hle : ((L v).map Prod.snd).getD 0 ≤
      Finset.univ.sum (fun x => ((L x).map Prod.snd).getD 0) :=
    Finset.single_le_sum (f := fun x => ((L x).map Prod.snd).getD 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [hv] at hle
  simp only [Option.map_some, Option.getD_some] at hle
  have hf : LConf.fresh L = 1 + Finset.univ.sum (fun x => ((L x).map Prod.snd).getD 0) := rfl
  omega

/-! ### What one step does to a single variable -/

theorem nxtMove_cases {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ}
    (hb : L a.pre.var = some (b, t0)) {v : V} {c : Bool} {t : ℕ}
    (hv : LConf.nxtMove L a v = some (c, t)) :
    (v = a.eff.var ∧ a.eff.val = c ∧ t0 = t) ∨
      (v ≠ a.eff.var ∧ v ≠ a.pre.var ∧ L v = some (c, t)) := by
  rw [LConf.nxtMove_apply hb] at hv
  by_cases h1 : v = a.eff.var
  · rw [if_pos h1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    exact Or.inl ⟨h1, hv.1, hv.2⟩
  · rw [if_neg h1] at hv
    by_cases h2 : v = a.pre.var
    · rw [if_pos h2] at hv; exact absurd hv (by simp)
    · rw [if_neg h2] at hv
      exact Or.inr ⟨h1, h2, hv⟩

theorem nxtSplit_cases {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ}
    (hb : L a.pre.var = some (b, t0)) {v : V} {c : Bool} {t : ℕ}
    (hv : LConf.nxtSplit L a v = some (c, t)) :
    (v = a.eff.var ∧ a.eff.val = c ∧ LConf.fresh L = t) ∨
      (v ≠ a.eff.var ∧ L v = some (c, t)) := by
  rw [LConf.nxtSplit_apply hb] at hv
  by_cases h1 : v = a.eff.var
  · rw [if_pos h1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    exact Or.inl ⟨h1, hv.1, hv.2⟩
  · rw [if_neg h1] at hv
    exact Or.inr ⟨h1, hv⟩

/-! ### Distinctness is preserved -/

theorem distinct_nxtMove {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ}
    (hd : Distinct L) (hb : L a.pre.var = some (b, t0)) :
    Distinct (LConf.nxtMove L a) := by
  intro v w t c c' hv hw
  rcases nxtMove_cases hb hv with ⟨hve, -, ht⟩ | ⟨hve, hvp, hl⟩
  · rcases nxtMove_cases hb hw with ⟨hwe, -, -⟩ | ⟨hwe, hwp, hlw⟩
    · exact hve.trans hwe.symm
    · exfalso
      exact hwp (hd w a.pre.var t0 c' b (by rw [ht]; exact hlw) hb)
  · rcases nxtMove_cases hb hw with ⟨hwe, -, ht⟩ | ⟨hwe, hwp, hlw⟩
    · exfalso
      exact hvp (hd v a.pre.var t0 c b (by rw [ht]; exact hl) hb)
    · exact hd v w t c c' hl hlw

theorem distinct_nxtSplit {L : LConf V} {a : Action V} {b : Bool} {t0 : ℕ}
    (hd : Distinct L) (hb : L a.pre.var = some (b, t0)) :
    Distinct (LConf.nxtSplit L a) := by
  intro v w t c c' hv hw
  rcases nxtSplit_cases hb hv with ⟨hve, -, ht⟩ | ⟨hve, hl⟩
  · rcases nxtSplit_cases hb hw with ⟨hwe, -, -⟩ | ⟨hwe, hlw⟩
    · exact hve.trans hwe.symm
    · exfalso
      refine fresh_notin L (mem_labels.2 ⟨w, c', ?_⟩)
      rw [ht]; exact hlw
  · rcases nxtSplit_cases hb hw with ⟨hwe, -, ht⟩ | ⟨hwe, hlw⟩
    · exfalso
      refine fresh_notin L (mem_labels.2 ⟨v, c, ?_⟩)
      rw [ht]; exact hl
    · exact hd v w t c c' hl hlw

theorem distinct_nxt {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) (hd : Distinct L) : Distinct (LConf.nxt L a sp) := by
  obtain ⟨ha, hp, -, -⟩ := h
  obtain ⟨b, t0, hb⟩ := has_some_of_holds hp
  cases sp with
  | false => rw [LConf.nxt_false]; exact distinct_nxtMove hd hb
  | true => rw [LConf.nxt_true]; exact distinct_nxtSplit hd hb

theorem distinct_lfinal (T : Task V) (s : Script V) (L : LConf V)
    (h : RunOk T L s) (hd : Distinct L) : Distinct (lfinal L s) := by
  induction s generalizing L with
  | nil => exact hd
  | cons hd' rest ih =>
      obtain ⟨a, sp⟩ := hd'
      obtain ⟨hstep, hrest⟩ := h
      exact ih (LConf.nxt L a sp) hrest (distinct_nxt hstep hd)

/-! ### One step moves a token along an arc -/

theorem step_tok {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) (hd : Distinct L) {v w : V} {c c' : Bool} {t : ℕ}
    (h1 : L v = some (c, t)) (h2 : LConf.nxt L a sp w = some (c', t)) :
    (w = v ∧ c' = c) ∨ Arc T ⟨v, c⟩ ⟨w, c'⟩ := by
  obtain ⟨ha, hp, hmove, hsplit⟩ := h
  obtain ⟨b, t0, hb⟩ := has_some_of_holds hp
  have hbval : b = a.pre.val := by
    have h2' : (L a.pre.var).map Prod.fst = some a.pre.val := hp
    rw [hb] at h2'
    simpa using h2'
  cases sp with
  | false =>
      rw [LConf.nxt_false] at h2
      rcases nxtMove_cases hb h2 with ⟨hw, hc', ht⟩ | ⟨hwe, hwp, hlw⟩
      · have hv : v = a.pre.var := hd v a.pre.var t c b h1 (by rw [ht] at hb; exact hb)
        have hcb : c = b := by
          have e1 : L a.pre.var = some (c, t) := by rw [← hv]; exact h1
          have e2 : (c, t) = (b, t0) := Option.some.inj (by rw [e1] at hb; exact hb)
          exact (Prod.mk.inj e2).1
        exact Or.inr ⟨a, ha, by rw [hv], hbval.symm.trans hcb.symm, by rw [hw],
          hc'⟩
      · have hvw : v = w := hd v w t c c' h1 hlw
        subst hvw
        rw [h1] at hlw
        simp only [Option.some.injEq, Prod.mk.injEq] at hlw
        exact Or.inl ⟨rfl, hlw.1.symm⟩
  | true =>
      rw [LConf.nxt_true] at h2
      rcases nxtSplit_cases hb h2 with ⟨hw, hc', ht⟩ | ⟨hwe, hlw⟩
      · exfalso
        refine fresh_notin L (mem_labels.2 ⟨v, c, ?_⟩)
        rw [ht]; exact h1
      · have hvw : v = w := hd v w t c c' h1 hlw
        subst hvw
        rw [h1] at hlw
        simp only [Option.some.injEq, Prod.mk.injEq] at hlw
        exact Or.inl ⟨rfl, hlw.1.symm⟩

/-! ### The run-level statement: a token's walk is monotone in the condensation -/

/-- **Condensation monotonicity.**  Along a legal labelled run, if the token `t` stands on
the literal `⟨v,c⟩` at the start and on `⟨w,c'⟩` at the end, then either it never moved
(same literal) or `⟨w,c'⟩` is reachable from `⟨v,c⟩` in the literal digraph. -/
theorem run_mono (T : Task V) : ∀ (s : Script V) (L : LConf V), RunOk T L s → Distinct L →
    ∀ {v w : V} {c c' : Bool} {t : ℕ}, L v = some (c, t) → lfinal L s w = some (c', t) →
      (w = v ∧ c' = c) ∨ Reach T ⟨v, c⟩ ⟨w, c'⟩ := by
  intro s
  induction s with
  | nil =>
      intro L hrun hd v w c c' t h1 h2
      simp only [lfinal] at h2
      have hvw : v = w := hd v w t c c' h1 h2
      subst hvw
      rw [h1] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      exact Or.inl ⟨rfl, h2.1.symm⟩
  | cons hd' rest ih =>
      intro L hrun hd v w c c' t h1 h2
      obtain ⟨a, sp⟩ := hd'
      obtain ⟨hstep, hrest⟩ := hrun
      have hdist' : Distinct (LConf.nxt L a sp) := distinct_nxt hstep hd
      have htmem : t ∈ LConf.labels (LConf.nxt L a sp) :=
        labels_step hstep (mem_labels.2 ⟨v, c, h1⟩)
      obtain ⟨m, c'', hm⟩ := mem_labels.1 htmem
      have h3 := ih (LConf.nxt L a sp) hrest hdist' hm h2
      have h4 := step_tok hstep hd h1 hm
      rcases h4 with ⟨rfl, rfl⟩ | harc
      · rcases h3 with ⟨rfl, rfl⟩ | hR
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr hR
      · rcases h3 with ⟨rfl, rfl⟩ | hR
        · exact Or.inr (reach_single harc)
        · exact Or.inr (reach_trans (reach_single harc) hR)

/-! ### Splitting a run at a time -/

theorem lfinal_append (L : LConf V) (s1 : Script V) :
    ∀ s2 : Script V, lfinal L (s1 ++ s2) = lfinal (lfinal L s1) s2 := by
  induction s1 generalizing L with
  | nil => intro s2; rfl
  | cons hd' rest ih =>
      obtain ⟨a, sp⟩ := hd'
      intro s2
      exact ih (LConf.nxt L a sp) s2

theorem runOk_append (T : Task V) (s1 s2 : Script V) (L : LConf V)
    (h : RunOk T L (s1 ++ s2)) : RunOk T L s1 ∧ RunOk T (lfinal L s1) s2 := by
  induction s1 generalizing L with
  | nil => exact ⟨trivial, h⟩
  | cons hd' rest ih =>
      obtain ⟨a, sp⟩ := hd'
      obtain ⟨hstep, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih (LConf.nxt L a sp) hrest
      exact ⟨⟨hstep, h1⟩, h2⟩

/-- **A repeated literal confines a token to one strongly connected component.**  If the token
`t` stands on the literal `⟨v,c⟩` both at the start and at the end of a legal labelled run,
every literal it holds in between is mutually reachable with `⟨v,c⟩`. -/
theorem repeated_literal_confined (T : Task V) (s1 s2 : Script V) (L : LConf V)
    (hrun : RunOk T L (s1 ++ s2)) (hd : Distinct L) {v w : V} {c c' : Bool} {t : ℕ}
    (h1 : L v = some (c, t)) (hend : lfinal L (s1 ++ s2) v = some (c, t))
    (hmid : lfinal L s1 w = some (c', t)) :
    Reach T ⟨v, c⟩ ⟨w, c'⟩ ∧ Reach T ⟨w, c'⟩ ⟨v, c⟩ := by
  obtain ⟨hA, hB⟩ := runOk_append T s1 s2 L hrun
  have hpre : lfinal L (s1 ++ s2) = lfinal (lfinal L s1) s2 := lfinal_append L s1 s2
  have hdist1 : Distinct (lfinal L s1) := distinct_lfinal T s1 L hA hd
  refine ⟨?_, ?_⟩
  · rcases run_mono T s1 L hA hd h1 hmid with ⟨rfl, rfl⟩ | hR
    · exact reach_refl _
    · exact hR
  · rcases run_mono T s2 (lfinal L s1) hB hdist1 hmid (by rw [← hpre]; exact hend) with
      ⟨rfl, rfl⟩ | hR
    · exact reach_refl _
    · exact hR

#print axioms M6.run_mono
#print axioms M6.repeated_literal_confined
#print axioms M6.fresh_notin

end M6
end Strips11
