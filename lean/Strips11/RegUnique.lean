/-
  The regression is not an optimisation: a fixed action list and a fixed goal configuration
  determine the labelled run.

  `HANDOFF.md` addendum 92 states the target "among ALL legal labelled runs with action list `pi`
  ending at the goal configuration `G` -- over all initial `L0` and all MOVE/SPLIT decompositions
  -- the regression maximises `sum_v D_v`", and addenda 94/95 build a proof strategy on it.
  The set it quantifies over has at most one element, so there is nothing to maximise: the
  statement is true for the trivial reason.  This file proves that (machine-checked, standard
  axioms), and records where the freedom actually is: with the START fixed there are genuinely
  several runs of one action list, with different END configurations (`two_runs_same_start`), and
  the excess is a function of the end configuration one picks.

  The engine of the proof is `Strips11.A3Count.step_determined` (member m1, swarm smw3svo6y): a
  legal labelled step is determined by its action and its conclusion -- a MOVE makes the
  precondition's variable free, a SPLIT leaves the precondition's literal standing there, so the
  flag is read off the conclusion and the premise is then forced.  Peeling a run at its last step
  turns that into uniqueness over the whole run.

  Everything is inside `namespace Strips11`, as `lean/check.sh` requires.
-/
import Strips11.CountA3

namespace Strips11
namespace M15

open Strips11 M4Laps M4Laps.LConf A3Count

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Peeling a script at its last step -/

theorem lfinal_append (L : LConf V) (p q : Script V) :
    lfinal L (p ++ q) = lfinal (lfinal L p) q := by
  induction p generalizing L with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      exact ih (LConf.nxt L a sp)

theorem runOk_append (T : Task V) (L : LConf V) (p q : Script V) :
    RunOk T L (p ++ q) ↔ RunOk T L p ∧ RunOk T (lfinal L p) q := by
  induction p generalizing L with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons hd tl ih =>
      obtain ⟨a, sp⟩ := hd
      refine ⟨fun h => ⟨⟨h.1, ((ih (LConf.nxt L a sp)).1 h.2).1⟩,
                      ((ih (LConf.nxt L a sp)).1 h.2).2⟩,
              fun h => ⟨h.1.1, ((ih (LConf.nxt L a sp)).2 ⟨h.1.2, h.2⟩)⟩⟩

/-- A one-step script is legal exactly when its step is. -/
theorem runOk_singleton (T : Task V) (L : LConf V) (a : Action V) (sp : Bool) :
    RunOk T L [(a, sp)] ↔ StepOk T L a sp :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-! ### The number of SPLIT steps -/

/-- The number of SPLIT steps of a script. -/
def nSplit : Script V → ℕ
  | [] => 0
  | (_, sp) :: rest => (if sp then 1 else 0) + nSplit rest

@[simp] theorem nSplit_nil : nSplit ([] : Script V) = 0 := rfl

@[simp] theorem nSplit_cons_true (a : Action V) (rest : Script V) :
    nSplit ((a, true) :: rest) = 1 + nSplit rest := rfl

@[simp] theorem nSplit_cons_false (a : Action V) (rest : Script V) :
    nSplit ((a, false) :: rest) = nSplit rest := by simp [nSplit]

/-! ### Uniqueness -/

/-- **The run is unique.**  Two legal labelled runs with the same action list and the same end
configuration coincide -- same flags, same start.  (`A3Count.step_determined` gives this one step
at a time; this is the induction that peels a script at its last step.) -/
theorem run_unique (T : Task V) :
    ∀ (s s' : Script V) (L L' : LConf V), s.map Prod.fst = s'.map Prod.fst →
      RunOk T L s → RunOk T L' s' → lfinal L s = lfinal L' s' → s = s' ∧ L = L' := by
  intro s
  induction s using List.reverseRecOn with
  | nil =>
      intro s' L L' hmap _ _ heq
      have hs' : s' = [] := List.map_eq_nil_iff.1 hmap.symm
      subst hs'
      exact ⟨rfl, heq⟩
  | append_singleton init last ih =>
      intro s' L L' hmap hok hok' heq
      obtain ⟨a, sp⟩ := last
      have hne : s'.map Prod.fst ≠ [] := by rw [← hmap]; simp
      rcases List.eq_nil_or_concat s' with hs' | ⟨init', last', hs'⟩
      · exact absurd (show s'.map Prod.fst = [] by rw [hs']; rfl) hne
      · obtain ⟨a', sp'⟩ := last'
        rw [hs', List.concat_eq_append] at hmap hok' heq
        -- the action lists agree step by step
        have hmap' : init.map Prod.fst ++ [a] = init'.map Prod.fst ++ [a'] := by
          simpa using hmap
        have ha : a = a' := by
          have h1 : (init.map Prod.fst ++ [a]).getLast? = some a := by simp
          have h2 : (init'.map Prod.fst ++ [a']).getLast? = some a' := by simp
          rw [hmap'] at h1
          rw [h2] at h1
          exact (Option.some.inj h1).symm
        have hin : init.map Prod.fst = init'.map Prod.fst := by
          rw [ha] at hmap'
          exact List.append_cancel_right hmap'
        rw [← ha] at hok' heq
        -- peel the last step
        have hok1 : RunOk T L init ∧ RunOk T (lfinal L init) [(a, sp)] :=
          (runOk_append T L init [(a, sp)]).1 hok
        have hok2 : RunOk T L' init' ∧ RunOk T (lfinal L' init') [(a, sp')] :=
          (runOk_append T L' init' [(a, sp')]).1 hok'
        have hstep1 : StepOk T (lfinal L init) a sp :=
          (runOk_singleton T (lfinal L init) a sp).1 hok1.2
        have hstep2 : StepOk T (lfinal L' init') a sp' :=
          (runOk_singleton T (lfinal L' init') a sp').1 hok2.2
        have hend : LConf.nxt (lfinal L init) a sp = LConf.nxt (lfinal L' init') a sp' := by
          have e1 : lfinal L (init ++ [(a, sp)]) = LConf.nxt (lfinal L init) a sp := by
            rw [lfinal_append]; rfl
          have e2 : lfinal L' (init' ++ [(a, sp')]) = LConf.nxt (lfinal L' init') a sp' := by
            rw [lfinal_append]; rfl
          rw [e1, e2] at heq
          exact heq
        obtain ⟨hsp, hcfg⟩ := step_determined hstep1 hstep2 hend
        obtain ⟨hinit, hL⟩ := ih init' L L' hin hok1.1 hok2.1 hcfg
        refine ⟨?_, hL⟩
        rw [hinit, hsp, hs', List.concat_eq_append, ← ha]

/-- **There is no space of decompositions to optimise over.**  Any two legal labelled runs with
the same action list and the same end configuration have the same number of SPLIT steps, the same
number of steps and the same incidence count.  This is the exact form of `HANDOFF.md` addendum
92's set of competitors: it is a subsingleton, so "(Reg-min) the regression minimises the number
of SPLITs" holds for the trivial reason. -/
theorem no_decomposition_space (T : Task V) (s s' : Script V) (L L' : LConf V)
    (hmap : s.map Prod.fst = s'.map Prod.fst)
    (hok : RunOk T L s) (hok' : RunOk T L' s')
    (hend : lfinal L s = lfinal L' s') :
    nSplit s = nSplit s' ∧ s.length = s'.length ∧
      (pairsAll L s).card = (pairsAll L' s').card := by
  obtain ⟨rfl, rfl⟩ := run_unique T s s' L L' hmap hok hok' hend
  exact ⟨rfl, rfl, rfl⟩

/-- The same statement for the excess `length - #(incidences)` itself. -/
theorem excess_determined (T : Task V) (s s' : Script V) (L L' : LConf V)
    (hmap : s.map Prod.fst = s'.map Prod.fst)
    (hok : RunOk T L s) (hok' : RunOk T L' s')
    (hend : lfinal L s = lfinal L' s') :
    s.length - (pairsAll L s).card = s'.length - (pairsAll L' s').card := by
  obtain ⟨-, hlen, hcard⟩ := no_decomposition_space T s s' L L' hmap hok hok' hend
  rw [hlen, hcard]

/-! ### Where the freedom actually is

  The uniqueness above is in the END configuration.  With the START fixed there are genuinely
  several runs of one action list, with different end configurations -- a MOVE and a SPLIT of the
  same action differ exactly by whether the precondition's token survives.  That is the freedom
  `PolyExc` quantifies over, and it is a freedom over end configurations, not over decompositions
  of a fixed plan to a fixed goal. -/

/-- On two variables, one action, one start: a MOVE and a SPLIT, both legal, different ends. -/
theorem two_runs_same_start :
    ∃ (L : LConf (Fin 2)) (a : Action (Fin 2)),
      LConf.nxt L a false ≠ LConf.nxt L a true ∧
        RunOk (⟨fun _ => false, ∅, {a}⟩ : Task (Fin 2)) L [(a, false)] ∧
        RunOk (⟨fun _ => false, ∅, {a}⟩ : Task (Fin 2)) L [(a, true)] := by
  classical
  refine ⟨fun i => if (i : ℕ) = 0 then some (false, 0) else none, ⟨⟨0, false⟩, ⟨1, false⟩⟩, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [LConf.nxt, LConf.nxtMove, LConf.nxtSplit, LConf.fresh] at h0 h1
  · exact ⟨⟨by simp, by simp [LConf.holds, LConf.val], by simp [LConf.val], by simp⟩, trivial⟩
  · exact ⟨⟨by simp, by simp [LConf.holds, LConf.val], by simp, by simp [LConf.val]⟩, trivial⟩

/-! ### Audit -/

#print axioms run_unique
#print axioms no_decomposition_space
#print axioms excess_determined
#print axioms lfinal_append
#print axioms runOk_append
#print axioms two_runs_same_start

end M15
end Strips11
