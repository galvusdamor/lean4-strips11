/-
  THE COUNTING NORMAL FORM OF THE MISSING LEMMA (swarm smw3zfbu4, member m2).

  `excess_decomp` (in Z, since the excess can be negative): for every legal labelled run,

      length - |pairsAll|  =  sum over tokens of (moves_t - #distinct variables of t)  +  #splits

  i.e. the excess is the total "self-intersection" of the token walks plus the number of splits --
  a token's walk is FREE on its first visit to each variable and costs 1 on every later visit, and a
  SPLIT is free.  `pairsAll_eq` is the underlying identity (the run's incidences are the start
  incidences together with one pair per step).

  With `excess_le_repeats` and `repeats_le_excess_add_card` (REPEATS <= excess + n), the missing lemma
  (`PolyPlans`) has the counting form

      PolyPlans  <=>  RepeatBound  <=>  exists poly q: every solvable n-variable task has a
                                       goal-reaching legal run with #REPEATS <= q(n),

  where #REPEATS = the number of steps re-entering an already-occupied (token,variable) pair
  (`polyPlans_iff_repeatBound`).  This is a better statement of the target than `PolyExc`: one integer
  per run, no incidences, no start-token count, no constant.  `polyPlans_iff_excessPoly_reference`
  pins down that the LINEAR constant of `PolyExc` is irrelevant (a polynomial budget is equivalent).

  Also `decide`-checked on the `Engine7` run (n = 7, 38 steps, 24 incidences, excess 14): token 2 makes
  14 moves over 3 variables, 11 of them among those 3, 5 splits -- a sanity check of both identities
  on a real instance, not a bound.
-/
import Strips11.LapsAppend
import Strips11.Relax
import Strips11.Engine7

namespace Strips11
namespace M2Exc

open Strips11 M4Laps

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### The token responsible for a step -/

/-- The token that makes a step: the token standing on the precondition's variable for a move,
and the canonically fresh token for a split. -/
noncomputable def stepTok (L : LConf V) (a : Action V) (sp : Bool) : ℕ :=
  if sp then LConf.fresh L else ((L a.pre.var).map Prod.snd).getD 0

theorem stepTok_false {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) : stepTok L a false = t := by
  simp [stepTok, h]

theorem stepTok_true (L : LConf V) (a : Action V) : stepTok L a true = LConf.fresh L := by
  simp [stepTok]

/-- The token sequence of a script (one entry per step). -/
noncomputable def stepToks : LConf V → Script V → List ℕ
  | _, [] => []
  | L, (a, sp) :: rest => stepTok L a sp :: stepToks (LConf.nxt L a sp) rest

/-- The token sequence of the *moves* of a script. -/
noncomputable def moveToks : LConf V → Script V → List ℕ
  | _, [] => []
  | L, (a, sp) :: rest =>
      (if sp then [] else [stepTok L a sp]) ++ moveToks (LConf.nxt L a sp) rest

/-- The target variable of each step (it depends only on the action). -/
def stepVars (s : Script V) : List V := s.map (fun q => q.1.eff.var)

/-- The `(token, variable)` incidence of each step. -/
noncomputable def stepPairs (L : LConf V) (s : Script V) : Finset (ℕ × V) :=
  ((stepToks L s).zip (stepVars s)).toFinset

@[simp] theorem pairsAll_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) :
    pairsAll L ((a, sp) :: rest) = LConf.pairs L ∪ pairsAll (LConf.nxt L a sp) rest := rfl

theorem stepToks_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) :
    stepToks L ((a, sp) :: rest) = stepTok L a sp :: stepToks (LConf.nxt L a sp) rest := rfl

theorem moveToks_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) :
    moveToks L ((a, sp) :: rest)
      = (if sp then [] else [stepTok L a sp]) ++ moveToks (LConf.nxt L a sp) rest := rfl

theorem stepPairs_cons (L : LConf V) (a : Action V) (sp : Bool) (rest : Script V) :
    stepPairs L ((a, sp) :: rest)
      = insert (stepTok L a sp, a.eff.var) (stepPairs (LConf.nxt L a sp) rest) := by
  simp [stepPairs, stepToks_cons, stepVars]

theorem stepToks_length (L : LConf V) (s : Script V) : (stepToks L s).length = s.length := by
  induction s generalizing L with
  | nil => rfl
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      rw [stepToks_cons, List.length_cons, ih]
      rfl

theorem stepVars_length (s : Script V) : (stepVars s).length = s.length := by
  simp [stepVars]

theorem zip_length (L : LConf V) (s : Script V) :
    ((stepToks L s).zip (stepVars s)).length = s.length := by
  rw [List.length_zip, stepToks_length, stepVars_length, Nat.min_self]

/-- The incidence of a step, as a `(token, variable)` pair. -/
theorem stepTok_incidence {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) :
    (stepTok L a sp, a.eff.var) ∈ LConf.pairs (LConf.nxt L a sp) := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  refine mem_pairs.2 ⟨a.eff.val, ?_⟩
  cases sp with
  | false =>
      rw [LConf.nxt_false, stepTok_false hb, LConf.nxtMove_apply hb, if_pos rfl]
  | true =>
      rw [LConf.nxt_true, stepTok_true, LConf.nxtSplit_apply hb, if_pos rfl]

/-! ### What one step does to the incidences -/

theorem pairs_nxtMove_subset {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) :
    LConf.pairs (LConf.nxtMove L a) ⊆ LConf.pairs L ∪ {(t, a.eff.var)} := by
  intro p hp
  obtain ⟨t', x⟩ := p
  rw [mem_pairs] at hp
  obtain ⟨c, hc⟩ := hp
  rw [LConf.nxtMove_apply h] at hc
  by_cases hx : x = a.eff.var
  · rw [if_pos hx] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rw [hx, ← hc.2]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · rw [if_neg hx] at hc
    by_cases hx2 : x = a.pre.var
    · rw [if_pos hx2] at hc
      exact absurd hc (by simp)
    · rw [if_neg hx2] at hc
      exact Finset.mem_union_left _ (mem_pairs.2 ⟨c, hc⟩)

theorem pairs_nxtSplit_subset {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (h : L a.pre.var = some (b, t)) :
    LConf.pairs (LConf.nxtSplit L a) ⊆ LConf.pairs L ∪ {(LConf.fresh L, a.eff.var)} := by
  intro p hp
  obtain ⟨t', x⟩ := p
  rw [mem_pairs] at hp
  obtain ⟨c, hc⟩ := hp
  rw [LConf.nxtSplit_apply h] at hc
  by_cases hx : x = a.eff.var
  · rw [if_pos hx] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rw [hx, ← hc.2]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · rw [if_neg hx] at hc
    exact Finset.mem_union_left _ (mem_pairs.2 ⟨c, hc⟩)

theorem pairs_nxt_subset {T : Task V} {L : LConf V} {a : Action V} {sp : Bool}
    (h : StepOk T L a sp) :
    LConf.pairs (LConf.nxt L a sp) ⊆ LConf.pairs L ∪ {(stepTok L a sp, a.eff.var)} := by
  obtain ⟨b, t, hb⟩ := has_some_of_holds h.2.1
  cases sp with
  | false =>
      rw [LConf.nxt_false, stepTok_false hb]
      exact pairs_nxtMove_subset hb
  | true =>
      rw [LConf.nxt_true, stepTok_true]
      exact pairs_nxtSplit_subset hb

/-- The incidences of a configuration are incidences of the whole run. -/
theorem pairs_subset_pairsAll (L : LConf V) (s : Script V) :
    LConf.pairs L ⊆ pairsAll L s := by
  induction s generalizing L with
  | nil => intro p hp; exact hp
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      intro p hp
      rw [pairsAll_cons]
      exact Finset.mem_union_left _ hp

/-- Every incidence of the run that is not an incidence of the start configuration is the
incidence of some step. -/
theorem pairsAll_subset (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    pairsAll L s ⊆ LConf.pairs L ∪ stepPairs L s := by
  induction s generalizing L with
  | nil => intro p hp; exact Finset.mem_union_left _ hp
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      intro p hp
      rw [pairsAll_cons] at hp
      rw [Finset.mem_union] at hp
      rw [stepPairs_cons]
      rw [Finset.mem_union]
      rcases hp with hp | hp
      · exact Or.inl hp
      · have h2 := ih (L := LConf.nxt L a sp) hrest hp
        rw [Finset.mem_union] at h2
        rcases h2 with h2 | h2
        · have h3 := pairs_nxt_subset hstep h2
          rw [Finset.mem_union] at h3
          rcases h3 with h3 | h3
          · exact Or.inl h3
          · rw [Finset.mem_singleton] at h3
            exact Or.inr (h3 ▸ Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_of_mem h2)

/-- Each step's incidence is an incidence of the run. -/
theorem stepPairs_subset_pairsAll (T : Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) : stepPairs L s ⊆ pairsAll L s := by
  induction s generalizing L with
  | nil =>
      intro p hp
      simp [stepPairs, stepToks, stepVars] at hp
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      intro p hp
      rw [stepPairs_cons] at hp
      rw [Finset.mem_insert] at hp
      rw [pairsAll_cons]
      rw [Finset.mem_union]
      rcases hp with rfl | hp
      · exact Or.inr (Finset.mem_of_subset (pairs_subset_pairsAll (LConf.nxt L a sp) rest)
          (stepTok_incidence hstep))
      · exact Or.inr (Finset.mem_of_subset (ih (L := LConf.nxt L a sp) hrest) hp)

/-- **The incidence identity.**  The incidences of a legal run are exactly the incidences of its
start configuration together with the `(token, variable)` incidence of each of its steps. -/
theorem pairsAll_eq (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    pairsAll L s = LConf.pairs L ∪ stepPairs L s :=
  Finset.Subset.antisymm (pairsAll_subset T L s h) (Finset.union_subset (pairs_subset_pairsAll L s)
    (stepPairs_subset_pairsAll T L s h))


/-! ### Counting: every step token is a token of the run -/

theorem stepTok_mem_stepPairs (L : LConf V) :
    ∀ (s : Script V) {t : ℕ}, t ∈ stepToks L s → ∃ v, (t, v) ∈ stepPairs L s
  | [], t, ht => by simp [stepToks] at ht
  | (a, sp) :: rest, t, ht => by
      rw [stepToks_cons] at ht
      rw [stepPairs_cons]
      rcases List.mem_cons.1 ht with h1 | h1
      · exact ⟨a.eff.var, h1 ▸ Finset.mem_insert_self _ _⟩
      · obtain ⟨v, hv⟩ := stepTok_mem_stepPairs (LConf.nxt L a sp) rest h1
        exact ⟨v, Finset.mem_insert_of_mem hv⟩

theorem stepToks_toFinset_subset (T : Task V) (L : LConf V) (s : Script V)
    (h : RunOk T L s) :
    (stepToks L s : Multiset ℕ).toFinset ⊆ (pairsAll L s).image Prod.fst := by
  intro t ht
  rw [Multiset.mem_toFinset, Multiset.mem_coe] at ht
  obtain ⟨v, hv⟩ := stepTok_mem_stepPairs L s ht
  exact Finset.mem_image.2 ⟨(t, v), stepPairs_subset_pairsAll T L s h hv, rfl⟩

theorem mem_moveToks_imp (L : LConf V) :
    ∀ (s : Script V) {t : ℕ}, t ∈ moveToks L s → t ∈ stepToks L s
  | [], t, ht => by simp [moveToks] at ht
  | (a, sp) :: rest, t, ht => by
      rw [moveToks_cons] at ht
      rw [stepToks_cons]
      rcases List.mem_append.1 ht with h1 | h1
      · cases sp with
        | true => rw [if_pos rfl] at h1; simp at h1
        | false =>
            rw [if_neg (by simp)] at h1
            rw [List.mem_singleton] at h1
            subst h1
            exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_moveToks_imp (LConf.nxt L a sp) rest h1)

theorem moveToks_toFinset_subset (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (moveToks L s : Multiset ℕ).toFinset ⊆ (pairsAll L s).image Prod.fst := by
  intro t ht
  rw [Multiset.mem_toFinset, Multiset.mem_coe] at ht
  have h2 : t ∈ stepToks L s := mem_moveToks_imp L s ht
  exact stepToks_toFinset_subset T L s h (by rw [Multiset.mem_toFinset, Multiset.mem_coe]; exact h2)

/-- Sums of multiplicities over a superset of the support give the length. -/
theorem sum_count_eq_length (P : List ℕ) (S : Finset ℕ) (h : (P : Multiset ℕ).toFinset ⊆ S) :
    (∑ t ∈ S, (P : Multiset ℕ).count t) = P.length := by
  have h1 : (∑ t ∈ (P : Multiset ℕ).toFinset, (P : Multiset ℕ).count t) = P.length :=
    Multiset.toFinset_sum_count_eq (P : Multiset ℕ)
  have h3 : (∑ t ∈ (P : Multiset ℕ).toFinset, (P : Multiset ℕ).count t)
      = ∑ t ∈ S, (P : Multiset ℕ).count t := by
    refine Finset.sum_subset h ?_
    intro x _ hxS
    rw [Multiset.count_eq_zero]
    intro hmem
    exact hxS (Multiset.mem_toFinset.2 hmem)
  rw [← h3, h1]

/-- The `(token, variable)` incidences of the run, counted by token. -/
theorem sum_dcount (L : LConf V) (s : Script V) :
    (pairsAll L s).card
      = ∑ t ∈ (pairsAll L s).image Prod.fst,
          ((pairsAll L s).filter (fun p => p.1 = t)).card :=
  Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem Prod.fst hp)

/-! ### Moves and splits -/

/-- The number of moves of a script. -/
def movesCount (s : Script V) : ℕ := (s.filter (fun q => q.2 = false)).length

/-- The number of splits of a script. -/
def splitsCount (s : Script V) : ℕ := (s.filter (fun q => q.2 = true)).length

theorem moves_add_splits (s : Script V) : movesCount s + splitsCount s = s.length := by
  induction s with
  | nil => simp [movesCount, splitsCount]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      cases sp <;>
        simp [movesCount, splitsCount] at ih ⊢ <;>
        omega

theorem moveToks_length (L : LConf V) (s : Script V) :
    (moveToks L s).length = movesCount s := by
  induction s generalizing L with
  | nil => simp [moveToks, movesCount]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      rw [moveToks_cons]
      cases sp <;> simp [movesCount, ih]

/-! ### The decomposition -/

/-- **The token-walk decomposition of the excess.**  For a legal labelled run,

`|script| - |incidences| = sum over tokens t of (moves of t - distinct variables of t) + #splits`.

The last term is the number of split steps, `d_t` counts the variables the token occupies
anywhere in the run (the start configuration included), and `m_t` counts its moves. -/
theorem excess_decomp (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    ((s.length : ℤ) - ((pairsAll L s).card : ℤ))
      = (∑ t ∈ (pairsAll L s).image Prod.fst,
            (((moveToks L s : Multiset ℕ).count t : ℤ) -
              (((pairsAll L s).filter (fun p => p.1 = t)).card : ℤ)))
        + (splitsCount s : ℤ) := by
  set S := (pairsAll L s).image Prod.fst with hSdef
  have hstep := stepToks_toFinset_subset T L s h
  have hmove := moveToks_toFinset_subset T L s h
  have hSlen : (∑ t ∈ S, (stepToks L s : Multiset ℕ).count t) = s.length := by
    have h0 := sum_count_eq_length (stepToks L s) S hstep
    rwa [stepToks_length] at h0
  have hSmove : (∑ t ∈ S, (moveToks L s : Multiset ℕ).count t) = movesCount s := by
    rw [sum_count_eq_length _ _ hmove, moveToks_length]
  have hms := moves_add_splits s
  have hmsZ : (movesCount s : ℤ) + (splitsCount s : ℤ) = (s.length : ℤ) := by
    exact_mod_cast hms
  have hcard := sum_dcount L s
  have hcardS : (∑ t ∈ S, (((pairsAll L s).filter (fun p => p.1 = t)).card : ℤ))
      = ((pairsAll L s).card : ℤ) := by
    rw [← Nat.cast_sum, hSdef, ← hcard]
  have hlenS : (∑ t ∈ S, ((stepToks L s : Multiset ℕ).count t : ℤ)) = (s.length : ℤ) := by
    rw [← Nat.cast_sum, hSlen]
  have hmoveS : (∑ t ∈ S, ((moveToks L s : Multiset ℕ).count t : ℤ)) = (movesCount s : ℤ) := by
    rw [← Nat.cast_sum, hSmove]
  calc ((s.length : ℤ) - ((pairsAll L s).card : ℤ))
      = (∑ t ∈ S, ((stepToks L s : Multiset ℕ).count t : ℤ)) - (∑ t ∈ S, (((pairsAll L s).filter
          (fun p => p.1 = t)).card : ℤ)) := by rw [hlenS, hcardS]
    _ = ∑ t ∈ S, (((stepToks L s : Multiset ℕ).count t : ℤ) - (((pairsAll L s).filter
          (fun p => p.1 = t)).card : ℤ)) := (Finset.sum_sub_distrib _ _).symm
    _ = ∑ t ∈ S, ((((moveToks L s : Multiset ℕ).count t : ℤ) - (((pairsAll L s).filter
          (fun p => p.1 = t)).card : ℤ))
          + (((stepToks L s : Multiset ℕ).count t : ℤ) - ((moveToks L s : Multiset ℕ).count t : ℤ))) :=
        Finset.sum_congr rfl (fun t _ => by ring)
    _ = (∑ t ∈ S, (((moveToks L s : Multiset ℕ).count t : ℤ) - (((pairsAll L s).filter
          (fun p => p.1 = t)).card : ℤ)))
          + (∑ t ∈ S, (((stepToks L s : Multiset ℕ).count t : ℤ) - ((moveToks L s : Multiset ℕ).count t : ℤ))) :=
        Finset.sum_add_distrib
    _ = (∑ t ∈ S, (((moveToks L s : Multiset ℕ).count t : ℤ) - (((pairsAll L s).filter
          (fun p => p.1 = t)).card : ℤ))) + ((s.length : ℤ) - (movesCount s : ℤ)) := by
        rw [Finset.sum_sub_distrib (f := fun t => ((stepToks L s : Multiset ℕ).count t : ℤ))
          (g := fun t => ((moveToks L s : Multiset ℕ).count t : ℤ)), hlenS, hmoveS]
    _ = (∑ t ∈ S, (((moveToks L s : Multiset ℕ).count t : ℤ) - (((pairsAll L s).filter
          (fun p => p.1 = t)).card : ℤ))) + (splitsCount s : ℤ) := by
        have : ((s.length : ℤ) - (movesCount s : ℤ)) = (splitsCount s : ℤ) := by linarith
        rw [this]


/-! ### Free on the first visit, paid on every later one -/

/-- **The excess is the repeat count, corrected by the incidences of the start configuration.**
`|script| - |distinct step incidences|` counts how many steps re-enter a `(token, variable)`
pair that the same token already occupied *during the run*; each start incidence that no step
ever repeats is counted once too much, and is subtracted here. -/
theorem excess_eq_repeats_sub (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    ((s.length : ℤ) - ((stepPairs L s).card : ℤ))
        - (((LConf.pairs L) \ (stepPairs L s)).card : ℤ)
      = (s.length : ℤ) - ((pairsAll L s).card : ℤ) := by
  have hunion : (LConf.pairs L \ stepPairs L s) ∪ stepPairs L s = LConf.pairs L ∪ stepPairs L s := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hcard' : (LConf.pairs L ∪ stepPairs L s).card
      = ((LConf.pairs L) \ (stepPairs L s)).card + (stepPairs L s).card := by
    rw [← hunion]
    exact Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm
  have hcard : ((pairsAll L s).card : ℤ)
      = (((LConf.pairs L) \ (stepPairs L s)).card : ℤ) + ((stepPairs L s).card : ℤ) := by
    rw [pairsAll_eq T L s h, hcard', Nat.cast_add]
  rw [hcard]
  ring

/-- One side: the excess never exceeds the repeat count. -/
theorem excess_le_repeats (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (s.length : ℤ) - ((pairsAll L s).card : ℤ)
      ≤ (s.length : ℤ) - ((stepPairs L s).card : ℤ) := by
  have h1 := excess_eq_repeats_sub T L s h
  have h2 : (0 : ℤ) ≤ (((LConf.pairs L) \ (stepPairs L s)).card : ℤ) := Nat.cast_nonneg _
  linarith

/-- The other side: the repeat count exceeds the excess only by start incidences that are never
repeated, at most `|pairs (start)|` of them -- the `k0` of the token-walk account. -/
theorem repeats_le_excess_add (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (s.length : ℤ) - ((stepPairs L s).card : ℤ)
      ≤ ((s.length : ℤ) - ((pairsAll L s).card : ℤ)) + (((LConf.pairs L).card : ℕ) : ℤ) := by
  have h1 := excess_eq_repeats_sub T L s h
  have h2 : (((LConf.pairs L) \ (stepPairs L s)).card : ℤ) ≤ (((LConf.pairs L).card : ℕ) : ℤ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
  linarith

/-- The same with the variable count: at most `n` start incidences. -/
theorem repeats_le_excess_add_card (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (s.length : ℤ) - ((stepPairs L s).card : ℤ)
      ≤ ((s.length : ℤ) - ((pairsAll L s).card : ℤ)) + (Fintype.card V : ℤ) := by
  have h1 := repeats_le_excess_add T L s h
  have h2 : (((LConf.pairs L).card : ℕ) : ℤ) ≤ (Fintype.card V : ℤ) := by
    exact_mod_cast pairs_card_le L
  linarith

#print axioms excess_decomp
#print axioms excess_eq_repeats_sub
#print axioms repeats_le_excess_add_card
#print axioms pairsAll_eq
#print axioms excess_le_repeats


/-! ### The missing lemma, in repeat-count form -/

/-- `RepeatBound q`: every solvable `n`-variable task has a legal labelled run to the goal in
which at most `q n` steps re-enter a `(token, variable)` pair already occupied by that token.
(By `excess_le_repeats` and `repeats_le_excess_add_card` this is the excess up to an additive
`n`.)  -/
def RepeatBound : Prop :=
  ∃ q : ℕ → ℕ, Witness.IsPoly q ∧
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ (s : Script (Fin n)) (L : LConf (Fin n)),
        RunOk T L s ∧ L.val.agrees T.init ∧ IsGoal T (lfinal L s).val ∧
          (s.length : ℤ) - ((stepPairs L s).card : ℤ) ≤ (q n : ℤ)

/-- A polynomial repeat bound gives `PolyPlans`: the excess is at most the repeat count. -/
theorem polyPlans_of_repeatBound (h : RepeatBound) : Witness.PolyPlans := by
  obtain ⟨q, hq, hq'⟩ := h
  refine M4Relax.polyPlans_iff_excessPoly.2 ⟨q, hq, fun n T hT => ?_⟩
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := hq' n T hT
  refine ⟨s, L, hrun, hstart, hgoal, ?_⟩
  have h1 := excess_le_repeats T L s hrun
  omega

/-- `PolyPlans` gives a polynomial repeat bound: the repeat count is at most the excess plus `n`,
and the excess is at most the plan length. -/
theorem repeatBound_of_polyPlans (h : Witness.PolyPlans) : RepeatBound := by
  obtain ⟨q, hq, hq'⟩ := M4Relax.excessPoly_of_polyPlans h
  have hid : Witness.IsPoly (fun m => m) := ⟨1, 1, fun m => by simp⟩
  refine ⟨fun m => q m + m, hq.add hid, fun n T hT => ?_⟩
  obtain ⟨s, L, hrun, hstart, hgoal, hlen⟩ := hq' n T hT
  refine ⟨s, L, hrun, hstart, hgoal, ?_⟩
  have h1 : (s.length : ℤ) - ((pairsAll L s).card : ℤ) ≤ (q n : ℤ) := by
    have hlen' : s.length ≤ (pairsAll L s).card + q n := hlen
    omega
  have h2 : (s.length : ℤ) - ((stepPairs L s).card : ℤ)
      ≤ ((s.length : ℤ) - ((pairsAll L s).card : ℤ)) + (n : ℤ) := by
    simpa using repeats_le_excess_add_card T L s hrun
  push_cast
  linarith

/-- **The missing lemma is exactly a polynomial bound on the number of REPEATS of token walks**:
a step that re-enters a variable its token already occupied.  First visits are free, so the
whole question is whether the repeats can be kept polynomial. -/
theorem polyPlans_iff_repeatBound : Witness.PolyPlans ↔ RepeatBound :=
  ⟨repeatBound_of_polyPlans, polyPlans_of_repeatBound⟩

/-- Job 9(a), as it stands in the tree: the LINEAR constant of `PolyExc` is irrelevant, an
arbitrary polynomial budget is equivalent to it and to `PolyPlans`. -/
theorem polyPlans_iff_excessPoly_reference : Witness.PolyPlans ↔ M4Relax.ExcessPoly :=
  M4Relax.polyPlans_iff_excessPoly

#print axioms polyPlans_iff_excessPoly_reference
#print axioms polyPlans_iff_repeatBound
#print axioms polyPlans_of_repeatBound
#print axioms repeatBound_of_polyPlans
#print axioms polyPlans_iff_excessPoly_reference



/-! ### The identity on the tree's extremal engine run at `n = 7` (`Strips11/Engine7.lean`)

`M1A3Engine.s2` is a machine-checked legal run of the engine task `E2` with `length = 38`,
`|pairsAll| = 24` and excess `14 = 6*7 - 28`.  The numbers below locate the 14: **one token does
almost all of it.**  Token `2` makes 14 moves over 3 distinct variables, i.e. it alone carries
`14 - 3 = 11` of the 14; the 5 splits carry the rest (and the six other tokens contribute -2
between them, since their start incidences are counted in `d_t` but not reached by a move). -/

section Engine7

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

open M1A3Engine
open M2Exc

/-- The run has 23 distinct `(token, variable)` incidences among its steps, so 15 of its 38 steps
re-enter a pair the token already occupied. -/
theorem engine7_stepPairs : (M2Exc.stepPairs L0 s2).card = 23 := by decide

/-- Exactly one incidence of the start configuration is never re-entered.  (So the run's repeats
and the excess differ by 1: `15 - 1 = 14`.) -/
theorem engine7_start_unrepeated :
    ((LConf.pairs L0) \ (M2Exc.stepPairs L0 s2)).card = 1 := by decide

/-- The run has 5 splits. -/
theorem engine7_splits : M2Exc.splitsCount s2 = 5 := by decide

/-- **One token carries 11 of the 14**: token `2` makes 14 moves. -/
theorem engine7_moves_token2 : (M2Exc.moveToks L0 s2).count 2 = 14 := by decide

/-- ... over only 3 distinct variables. -/
theorem engine7_dvars_token2 :
    ((pairsAll L0 s2).filter (fun p => p.1 = 2)).card = 3 := by decide

/-- The decomposition, with numbers: one token contributes `11`, the splits `5`, the rest `-2`. -/
theorem engine7_identity :
    ((s2.length : ℤ) - ((M2Exc.stepPairs L0 s2).card : ℤ))
        - (((LConf.pairs L0) \ (M2Exc.stepPairs L0 s2)).card : ℤ) = 14 := by
  have h := M2Exc.excess_eq_repeats_sub (T := E2) L0 s2 run2
  have h24 : (s2.length : ℤ) - ((pairsAll L0 s2).card : ℤ) = 14 := by
    have h1 : s2.length - (pairsAll L0 s2).card = 14 := M1A3Engine.excess2
    omega
  rw [h24] at h
  rw [h]

#print axioms engine7_identity
#print axioms engine7_moves_token2

end Engine7

end M2Exc
end Strips11
