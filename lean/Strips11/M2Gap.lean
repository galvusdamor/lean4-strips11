/-
  **NEUTRAL-PAIR DELETION AND THE PER-GAP READ LAW**
  (swarm smwdmdh36, member m2, direction d13: first/last-write interval algebra.)

  THE OBJECT.  A STRIPS-1-1 action is `(p,b) -> (e,c)`: it needs `x_p = b` and it SETS
  `x_e := c`.  In a shortest plan every applied step changes its variable
  (`DetEffect.noOpFree_of_shortest`), hence every applied step also needs `x_e = !c` BEFORE it.
  So a shortest plan's steps are *flips*, and consecutive writes of one variable alternate.

  THE KEY OBSERVATION.  Take two CONSECUTIVE writes `a`, `c` of the same variable `v` in a solving
  plan (`β` between them, and `β` writes `v` nowhere).  A single write is never deletable (its
  successor's flip condition needs the value it produced), but the PAIR is NEUTRAL: `a` sets
  `v := a.val` and `c` sets `v := !a.val`, so after the pair `v` holds the value it held before
  `a`.  Deleting `a` and `c` *together* therefore leaves the final state literally unchanged, and
  the plan's validity changes only inside `β` - exactly at the steps of `β` that READ `v`.  Hence:

    * `step_pair_eq`, `run_drop_pair`, `valid_drop_pair` : the pair is deletable when no step of
      `β` reads `v`;
    * `exists_shorter_of_gap_unread` : such a deletion shortens a solving plan;
    * `read_between_writes`          : so in an OPTIMAL plan every gap between two consecutive
      writes of `v` contains a step READING `v`.

  The last statement is the LOCAL (per-gap) form of the record's value-resolved payment law
  `M5Gate.wcnt_le_rcnt` / `Prov.wcntV_le_rcntV_aux`: summing it over the gaps of `v` gives
  `wcnt v <= rcnt v + 1`, so it is a refinement rather than a re-derivation - the readers are
  pinned into DISJOINT intervals, one per gap.  On the record's engine family (`ro/engine.py`,
  `n = 5 + L`) the local form is TIGHT: for the profile-carrying variable `4` the write counts are
  `7, 15, 15, 23, 23, 31, 31` at `L = 1..7` and EVERY gap between consecutive writes of `4` carries
  exactly one reader (`rcnt 4 = wcnt 4 - 1`), so no slack is left in the gap law there - see
  `check_gap_laws.py`.

  SECTION §4 (new, quantitative).  `exists_local_gap`: in ANY plan (no hypothesis on the task) in
  which some variable is written twice, there is a gap between two consecutive writes of one
  variable whose interior has at most `n` steps - i.e. the minimal gap is LOCAL.  Proof: the
  minimising gap has pairwise distinct interior write variables (otherwise the repeated variable
  gives a strictly shorter gap inside), and there are only `n` variables.  Combined with §3 this
  is the localisation statement a counterexample argument has to face: a shortest plan with a
  repeated write always contains a `write, read, write` pattern of one variable inside a window of
  `n + 2` consecutive steps.

  SECTION §5 (the two halves together).  `local_write_read_write`: a shortest plan that writes some
  variable twice contains positions `i < k < j` with `i`, `j` writing one and the same variable
  (nothing writing it in between), `k` READING it, and `j <= i + n + 1` - a `write, read, write`
  inside a window of `n + 2` steps.  (`decomp_of_gap`, `list_decomp_two` are the plumbing that
  turns the positional gap into the decomposition `read_between_writes` consumes.)

  WHAT THIS FILE DOES NOT DO.  It does not bound `wcnt v` by `c * n`: by the gap law the profile
  is bounded by the READ load, and `Prov.local_laws_admit_counterexample_shape` already shows the
  read/write payment laws are consistent with a profile growing linearly in the number of steps.
  This is a splicing tool plus a localisation lemma, not a class bound.

  Axioms: propext, Classical.choice, Quot.sound (printed at the end).  No `sorry`, no
  `native_decide`, no `decide`.
-/
import Strips11.M6Geo
import Strips11.M1Geo
import Strips11.DetEffect
import Strips11.M2Last
import Strips11.M7Chain

set_option maxHeartbeats 800000

namespace Strips11
namespace M2Gap

open Strips11.Witness

variable {n : ℕ}


/-! ## §1  Congruence off a single variable -/

/-- A step writing a variable other than `w` does not move `w`. -/
theorem step_off_self {s : State (Fin n)} (a : Action (Fin n)) {w : Fin n}
    (hw : w ≠ a.eff.var) : step s a w = s w := by
  simpa [step] using State.set_other s a.eff (v := w) hw

/-- A step writing `w` sets `w`. -/
theorem step_on_self {s : State (Fin n)} (a : Action (Fin n)) :
    step s a a.eff.var = a.eff.val := State.set_same s a.eff

theorem step_off {s : State (Fin n)} {a : Action (Fin n)} {v w : Fin n}
    (hav : a.eff.var = v) (hw : w ≠ v) : step s a w = s w :=
  step_off_self a (by rw [hav]; exact hw)

theorem step_on {s : State (Fin n)} {a : Action (Fin n)} {v : Fin n} (hav : a.eff.var = v) :
    step s a v = a.eff.val := by
  rw [← hav]; exact step_on_self a

/-- Two states agreeing off `v` stay in agreement off `v` after a step writing elsewhere. -/
theorem step_congr_off {X Y : State (Fin n)} {v : Fin n} (h : ∀ u, u ≠ v → X u = Y u)
    {z : Action (Fin n)} (hz : z.eff.var ≠ v) : ∀ u, u ≠ v → step X z u = step Y z u := by
  intro u hu
  by_cases hzu : u = z.eff.var
  · subst hzu; rw [step_on_self, step_on_self]
  · rw [step_off_self z hzu, step_off_self z hzu]; exact h u hu

/-- Running a plan that never writes `v` preserves agreement off `v`. -/
theorem run_congr_off {X Y : State (Fin n)} {v : Fin n} (h : ∀ u, u ≠ v → X u = Y u)
    (β : List (Action (Fin n))) (hβ : ∀ z ∈ β, z.eff.var ≠ v) :
    ∀ u, u ≠ v → run X β u = run Y β u := by
  induction β generalizing X Y with
  | nil => intro u hu; exact h u hu
  | cons z t ih =>
      have hz : z.eff.var ≠ v := hβ z (by simp)
      have hβt : ∀ w ∈ t, w.eff.var ≠ v := fun w hw => hβ w (by simp [hw])
      exact ih (step_congr_off h hz) hβt

/-- **Validity transfers across agreement off `v`** when no step of the plan reads or writes `v`. -/
theorem valid_of_agree_off {T : Task (Fin n)} {X Y : State (Fin n)} {v : Fin n}
    (hXY : ∀ u, u ≠ v → X u = Y u) (β : List (Action (Fin n)))
    (hβr : ∀ z ∈ β, z.pre.var ≠ v) (hβw : ∀ z ∈ β, z.eff.var ≠ v)
    (h : T.Valid X β) : T.Valid Y β := by
  induction β generalizing X Y with
  | nil => exact trivial
  | cons z t ih =>
      obtain ⟨hmem, hsat, hrest⟩ := h
      have hzr : z.pre.var ≠ v := hβr z (by simp)
      have hzw : z.eff.var ≠ v := hβw z (by simp)
      have hβr' : ∀ w ∈ t, w.pre.var ≠ v := fun w hw => hβr w (by simp [hw])
      have hβw' : ∀ w ∈ t, w.eff.var ≠ v := fun w hw => hβw w (by simp [hw])
      have hsatY : Y.Sat z.pre := by
        show Y z.pre.var = z.pre.val
        rw [← hXY z.pre.var hzr]
        exact hsat
      exact ⟨hmem, hsatY, ih (X := step X z) (Y := step Y z)
        (step_congr_off hXY hzw) hβr' hβw' hrest⟩

/-! ## §2  The neutral pair: state identity, validity, deletion -/

/-- **THE NEUTRAL PAIR REPRODUCES THE PRE-PAIR STATE.**  If `a` and `c` write the same variable `v`,
no step of `β` writes `v`, and both writes are genuine flips, then `a`, then `β`, then `c` has the
same effect as `β` alone. -/
theorem step_pair_eq {s : State (Fin n)} {v : Fin n} {a c : Action (Fin n)}
    {β : List (Action (Fin n))}
    (hav : a.eff.var = v) (hcv : c.eff.var = v)
    (hsav : s v ≠ a.eff.val)
    (hac : a.eff.val ≠ c.eff.val)
    (hβw : ∀ z ∈ β, z.eff.var ≠ v) :
    step (run (step s a) β) c = run s β := by
  have hsvc : s v = c.eff.val := by
    revert hsav hac
    cases a.eff.val <;> cases c.eff.val <;> cases h : s v <;> simp_all
  funext u
  by_cases huv : u = v
  · rw [huv, step_on hcv, M1Geo.run_const_of_nowrite β s v hβw, hsvc]
  · rw [step_off hcv huv]
    exact run_congr_off (v := v) (fun w hw => step_off hav hw) β hβw u huv

/-- **FINAL STATE AFTER DELETING A NEUTRAL PAIR.** -/
theorem run_drop_pair {s : State (Fin n)} {v : Fin n} {a c : Action (Fin n)}
    {β γ : List (Action (Fin n))}
    (hav : a.eff.var = v) (hcv : c.eff.var = v)
    (hnoop : NoOpFree s (a :: (β ++ c :: γ)))
    (hβw : ∀ z ∈ β, z.eff.var ≠ v) :
    run s (β ++ γ) = run s (a :: (β ++ c :: γ)) := by
  have hsav : s v ≠ a.eff.val := by
    have h := hnoop [] (β ++ c :: γ) a rfl
    rw [State.Sat, hav] at h
    exact h
  have hβv : run (step s a) β v = a.eff.val := by
    rw [M1Geo.run_const_of_nowrite β (step s a) v hβw, step_on hav]
  have hscv : run s (a :: β) v ≠ c.eff.val := by
    have h := hnoop (a :: β) γ c rfl
    rw [State.Sat, hcv] at h
    exact h
  have hac : a.eff.val ≠ c.eff.val := by rw [← hβv]; exact hscv
  have hstep : step (run (step s a) β) c = run s β := step_pair_eq hav hcv hsav hac hβw
  have key : run s (a :: (β ++ c :: γ)) = run (step (run (step s a) β) c) γ := by
    rw [show a :: (β ++ c :: γ) = (a :: β) ++ (c :: γ) from rfl, Bounds.run_append]
    rw [show (c :: γ) = [c] ++ γ from rfl, Bounds.run_append]
    rfl
  rw [key, hstep]
  exact Bounds.run_append s β γ

/-- **VALIDITY OF THE DELETED-PAIR PLAN.** -/
theorem valid_drop_pair {T : Task (Fin n)} {s : State (Fin n)} {v : Fin n} {a c : Action (Fin n)}
    {β γ : List (Action (Fin n))}
    (hav : a.eff.var = v) (hcv : c.eff.var = v)
    (hnoop : NoOpFree s (a :: (β ++ c :: γ)))
    (hβw : ∀ z ∈ β, z.eff.var ≠ v) (hβr : ∀ z ∈ β, z.pre.var ≠ v)
    (h : T.Valid s (a :: (β ++ c :: γ))) : T.Valid s (β ++ γ) := by
  have hsav : s v ≠ a.eff.val := by
    have h' := hnoop [] (β ++ c :: γ) a rfl
    rw [State.Sat, hav] at h'
    exact h'
  have hβv : run (step s a) β v = a.eff.val := by
    rw [M1Geo.run_const_of_nowrite β (step s a) v hβw, step_on hav]
  have hac : a.eff.val ≠ c.eff.val := by
    have h' := hnoop (a :: β) γ c rfl
    rw [State.Sat, hcv] at h'
    rw [← hβv]; exact h'
  have hstep : step (run (step s a) β) c = run s β := step_pair_eq hav hcv hsav hac hβw
  rw [show a :: (β ++ c :: γ) = (a :: β) ++ (c :: γ) from rfl, Bounds.valid_append] at h
  obtain ⟨hleft, hright⟩ := h
  have hβ : T.Valid (step s a) β := by
    have h' : T.Valid s ([a] ++ β) := by simpa using hleft
    exact ((Bounds.valid_append T s [a] β).1 h').2
  have hβs : T.Valid s β :=
    valid_of_agree_off (X := step s a) (Y := s) (fun w hw => step_off hav hw) β hβr hβw hβ
  obtain ⟨-, -, hγ⟩ := hright
  rw [Bounds.valid_append]
  refine ⟨hβs, ?_⟩
  rw [← hstep]
  exact hγ

/-- **THE DELETION COROLLARY.**  In a solving plan, two consecutive writes of `v` with nothing that
reads `v` between them can both be deleted, giving a strictly shorter solving plan. -/
theorem exists_shorter_of_gap_unread {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) {α β γ : List (Action (Fin n))} {a c : Action (Fin n)} {v : Fin n}
    (hdec : π = α ++ a :: (β ++ c :: γ))
    (hav : a.eff.var = v) (hcv : c.eff.var = v)
    (hnoop : NoOpFree T.init π)
    (hβw : ∀ z ∈ β, z.eff.var ≠ v) (hβr : ∀ z ∈ β, z.pre.var ≠ v) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length := by
  obtain ⟨hval, hgoal⟩ := hπ
  rw [hdec] at hval hgoal hnoop ⊢
  rw [Bounds.valid_append] at hval
  obtain ⟨hvalα, hvalrest⟩ := hval
  have hnoopR : NoOpFree (run T.init α) (a :: (β ++ c :: γ)) := by
    intro π₁ π₂ b hd hs
    rw [← Bounds.run_append] at hs
    exact hnoop (α ++ π₁) π₂ b (by rw [hd]; simp [List.append_assoc]) hs
  have hval' : T.Valid (run T.init α) (β ++ γ) :=
    valid_drop_pair hav hcv hnoopR hβw hβr hvalrest
  refine ⟨α ++ (β ++ γ), ⟨?_, ?_⟩, ?_⟩
  · exact (Bounds.valid_append T T.init α (β ++ γ)).2 ⟨hvalα, hval'⟩
  · intro l hl
    rw [Bounds.run_append, run_drop_pair hav hcv hnoopR hβw, ← Bounds.run_append]
    exact hgoal l hl
  · simp only [List.length_append, List.length_cons]
    omega

/-! ## §3  The per-gap read law for shortest plans -/

/-- **EVERY GAP BETWEEN TWO CONSECUTIVE WRITES OF A SHORTEST PLAN IS READ.**  Local (per-gap)
refinement of `M5Gate.wcnt_le_rcnt`: the reader of `v` is confined to the interval strictly between
the two writes. -/
theorem read_between_writes {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T)
    {α β γ : List (Action (Fin n))} {a c : Action (Fin n)} {v : Fin n}
    (hdec : π = α ++ a :: (β ++ c :: γ))
    (hav : a.eff.var = v) (hcv : c.eff.var = v)
    (hβw : ∀ z ∈ β, z.eff.var ≠ v) :
    ∃ z ∈ β, z.pre.var = v := by
  by_contra hcon
  push_neg at hcon
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hπ hlen
  obtain ⟨π', hπ', hlen'⟩ :=
    exists_shorter_of_gap_unread hπ hdec hav hcv hnoop hβw hcon
  have := minLen_le hπ'
  omega

#print axioms Strips11.M2Gap.step_pair_eq
#print axioms Strips11.M2Gap.run_drop_pair
#print axioms Strips11.M2Gap.valid_drop_pair
#print axioms Strips11.M2Gap.exists_shorter_of_gap_unread
#print axioms Strips11.M2Gap.read_between_writes
#print axioms Strips11.M2Gap.valid_of_agree_off
#print axioms Strips11.M2Gap.run_congr_off


/-! ## §4  The minimising gap is LOCAL: it spans at most `n + 1` steps -/

/-- `i`, `j` are positions of two CONSECUTIVE writes of one variable. -/
def IsGap (π : List (Action (Fin n))) (i j : Fin π.length) : Prop :=
  i < j ∧ (π.get i).eff.var = (π.get j).eff.var ∧
    ∀ k : Fin π.length, i < k → k < j → (π.get k).eff.var ≠ (π.get i).eff.var

/-- The interior of a gap. -/
def interior {π : List (Action (Fin n))} (i j : Fin π.length) : Finset (Fin π.length) :=
  Finset.univ.filter (fun k => i < k ∧ k < j)

theorem interior_mem {π : List (Action (Fin n))} {i j k : Fin π.length} :
    k ∈ interior i j ↔ (i < k ∧ k < j) := by
  simp [interior]

/-- The interior has at least `j - i - 1` elements. -/
theorem interior_card_lower {π : List (Action (Fin n))} (i j : Fin π.length) :
    (j : ℕ) - (i : ℕ) - 1 ≤ (interior i j).card := by
  classical
  by_cases h : (i : ℕ) < (j : ℕ)
  · have hmaps : ∀ t : Fin ((j : ℕ) - (i : ℕ) - 1), (i : ℕ) + 1 + (t : ℕ) < π.length := by
      intro t
      have ht := t.isLt
      have hj := j.isLt
      omega
    have hinj : Set.InjOn (fun t : Fin ((j : ℕ) - (i : ℕ) - 1) =>
        (⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length))
        ↑(Finset.univ : Finset (Fin ((j : ℕ) - (i : ℕ) - 1))) := by
      intro a _ b _ hab
      have hab' : (i : ℕ) + 1 + (a : ℕ) = (i : ℕ) + 1 + (b : ℕ) := by
        have := congrArg Fin.val hab
        simpa using this
      exact Fin.ext (by omega)
    have hmto : Set.MapsTo (fun t : Fin ((j : ℕ) - (i : ℕ) - 1) =>
        (⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length))
        ↑(Finset.univ : Finset (Fin ((j : ℕ) - (i : ℕ) - 1))) ↑(interior i j) := by
      intro t _
      change (⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length) ∈ interior i j
      rw [interior_mem]
      have ht : (t : ℕ) < (j : ℕ) - (i : ℕ) - 1 := t.isLt
      have hv : ((⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length) : ℕ)
          = (i : ℕ) + 1 + (t : ℕ) := rfl
      constructor
      · show (i : ℕ) < ((⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length) : ℕ)
        rw [hv]; omega
      · show ((⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length) : ℕ) < (j : ℕ)
        rw [hv]; omega
    have h1 := Finset.card_le_card_of_injOn (f := fun t : Fin ((j : ℕ) - (i : ℕ) - 1) =>
        (⟨(i : ℕ) + 1 + (t : ℕ), hmaps t⟩ : Fin π.length)) hmto hinj
    simpa using h1
  · have h0 : (j : ℕ) - (i : ℕ) - 1 = 0 := by omega
    rw [h0]; exact Nat.zero_le _

/-- **THE MINIMAL GAP HAS A SMALL INTERIOR.** -/
theorem short_gap_of_gap {π : List (Action (Fin n))}
    (i j : Fin π.length) (h : IsGap π i j) :
    ∃ i' j' : Fin π.length, IsGap π i' j' ∧ (j' : ℕ) ≤ (i' : ℕ) + n + 1 := by
  classical
  suffices H : ∀ d, ∀ (i j : Fin π.length), (j : ℕ) - (i : ℕ) = d → IsGap π i j →
      ∃ i' j' : Fin π.length, IsGap π i' j' ∧ (j' : ℕ) ≤ (i' : ℕ) + n + 1 from H _ i j rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j hd hij
    by_cases hsmall : (interior i j).card ≤ n
    · exact ⟨i, j, hij, by have h2 := interior_card_lower i j; omega⟩
    · push Not at hsmall
      -- two interior positions carry the same effect variable
      have hcard : Fintype.card (Fin n) < Fintype.card (interior i j) := by
        rw [Fintype.card_fin, Fintype.card_coe]; exact hsmall
      set g : (interior i j) → Fin n := fun k => (π.get (k : Fin π.length)).eff.var with hg
      obtain ⟨p, q, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
      -- order them
      obtain ⟨k1, k2, hk1lt, hk1mem, hk2mem, hvar⟩ :
          ∃ k1 k2 : Fin π.length, k1 < k2 ∧ k1 ∈ interior i j ∧ k2 ∈ interior i j ∧
            (π.get k1).eff.var = (π.get k2).eff.var := by
        rcases lt_or_gt_of_ne (show (p : Fin π.length) ≠ (q : Fin π.length) from
          fun hh => hne (Subtype.ext hh)) with hlt | hlt
        · exact ⟨p, q, hlt, p.2, q.2, by simpa [hg] using heq⟩
        · exact ⟨q, p, hlt, q.2, p.2, by simpa [hg] using heq.symm⟩
      -- the second occurrence of that variable's first write inside the gap
      obtain ⟨hi1, hjk1⟩ := interior_mem.1 hk1mem
      obtain ⟨hi2, hjk2⟩ := interior_mem.1 hk2mem
      set u : Fin n := (π.get k1).eff.var with hu
      have hSne : ((interior i j).filter (fun k => (π.get k).eff.var = u)).Nonempty :=
        ⟨k1, Finset.mem_filter.2 ⟨hk1mem, rfl⟩⟩
      obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image
        ((interior i j).filter (fun k => (π.get k).eff.var = u))
        (fun k : Fin π.length => (k : ℕ)) hSne
      have hamem : a ∈ interior i j ∧ (π.get a).eff.var = u := Finset.mem_filter.1 ha
      set S2 : Finset (Fin π.length) :=
        ((interior i j).filter (fun k => (π.get k).eff.var = u)).filter (fun k => a < k) with hS2
      have hS2ne : S2.Nonempty := by
        refine ⟨k2, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk2mem, ?_⟩, ?_⟩⟩
        · show (π.get k2).eff.var = u; rw [hu]; exact hvar.symm
        · show a < k2
          have := hamin k1 (Finset.mem_filter.2 ⟨hk1mem, rfl⟩)
          omega
      obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image S2 (fun k : Fin π.length => (k : ℕ)) hS2ne
      have hbmem : b ∈ (interior i j).filter (fun k => (π.get k).eff.var = u) ∧ a < b :=
        Finset.mem_filter.1 hb
      have hbint : b ∈ interior i j := (Finset.mem_filter.1 hbmem.1).1
      have hbvar : (π.get b).eff.var = u := (Finset.mem_filter.1 hbmem.1).2
      have hbgt : a < b := hbmem.2
      -- `(a, b)` is a gap
      have hgap : IsGap π a b := by
        refine ⟨hbgt, by rw [hbvar, hamem.2], ?_⟩
        intro k hak hkb hkeq
        have hk_int : k ∈ interior i j := by
          rw [interior_mem]
          have h1 := (interior_mem.1 hamem.1)
          have h2 := (interior_mem.1 hbint)
          omega
        have hk_var : (π.get k).eff.var = u := by rw [hkeq, hamem.2]
        have hkS2 : k ∈ S2 := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk_int, hk_var⟩, hak⟩
        have := hbmin k hkS2
        omega
      have hdlt : (b : ℕ) - (a : ℕ) < d := by
        have := (interior_mem.1 hamem.1)
        have := (interior_mem.1 hbint)
        omega
      exact ih ((b : ℕ) - (a : ℕ)) hdlt a b rfl hgap


/-- **EVERY SHORTEST PLAN WITH A REPEATED WRITE HAS A LOCAL GAP.**  Concretely: some variable is
written at two positions `i < j` with nothing writing it in between, at most `n` steps apart in
the interior.  So the "write, read, write" pattern forced by `read_between_writes` can always be
found inside a window of `n + 2` consecutive steps. -/
theorem exists_local_gap {π : List (Action (Fin n))} {v : Fin n}
    (h2 : 2 ≤ M2Delta.wcnt π v) :
    ∃ i j : Fin π.length, IsGap π i j ∧ (j : ℕ) ≤ (i : ℕ) + n + 1 := by
  classical
  set S : Finset (Fin π.length) :=
    Finset.univ.filter (fun k : Fin π.length => (π.get k).eff.var = v) with hS
  have hScard : S.card = M2Delta.wcnt π v := by
    rw [M7Chain.wcnt_eq_card]
    rfl
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hScard
    simp at hScard
    omega
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image S (fun k : Fin π.length => (k : ℕ)) hSne
  have hA : (π.get a).eff.var = v := (Finset.mem_filter.1 ha).2
  -- at least two elements, so there is one above the minimum
  have hErase : (S.erase a).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : S.card ≤ 1 := by
      rw [← Finset.insert_erase ha, hemp]
      simp
    omega
  obtain ⟨b0, hb0⟩ := hErase
  have hb0S : b0 ∈ S := Finset.mem_of_mem_erase hb0
  have hb0ne : b0 ≠ a := Finset.ne_of_mem_erase hb0
  have hlt : a < b0 := by
    have := hamin b0 hb0S
    omega
  set S2 : Finset (Fin π.length) := S.filter (fun k => a < k) with hS2
  have hS2ne : S2.Nonempty := ⟨b0, Finset.mem_filter.2 ⟨hb0S, hlt⟩⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image S2 (fun k : Fin π.length => (k : ℕ)) hS2ne
  have hbS : b ∈ S := (Finset.mem_filter.1 hb).1
  have hab : a < b := (Finset.mem_filter.1 hb).2
  have hgap : IsGap π a b := by
    refine ⟨hab, by rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hbS).2], ?_⟩
    intro k hak hkb hkeq
    have hkS : k ∈ S := by
      rw [hS]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ k, by rw [hkeq, hA]⟩
    exact absurd (hbmin k (Finset.mem_filter.2 ⟨hkS, hak⟩)) (by omega)
  exact short_gap_of_gap a b hgap

#print axioms Strips11.M2Gap.interior_card_lower
#print axioms Strips11.M2Gap.short_gap_of_gap
#print axioms Strips11.M2Gap.exists_local_gap
/-! ## §5  A local `write, read, write` in every shortest plan with a repeated write -/

/-- Split a list at two positions. -/
theorem list_decomp_two {α : Type} (l : List α) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l = l.take i ++ l[i] :: ((l.drop (i+1)).take (j - i - 1) ++ l[j] :: l.drop (j + 1)) := by
  have hi : i < l.length := by omega
  have h3 : l.drop (i + 1) = (l.drop (i + 1)).take (j - i - 1) ++ l.drop j := by
    conv_lhs => rw [← List.take_append_drop (j - i - 1) (l.drop (i + 1))]
    congr 1
    rw [List.drop_drop, show i + 1 + (j - i - 1) = j by omega]
  conv_lhs => rw [← List.take_append_drop i l]
  rw [show l.drop i = l[i] :: l.drop (i + 1) from List.drop_eq_getElem_cons hi]
  conv_lhs => rw [h3]
  conv_lhs => rw [show l.drop j = l[j] :: l.drop (j + 1) from List.drop_eq_getElem_cons hj]

/-- **THE DECOMPOSITION OF A POSITIONAL GAP** (explicit interior, for `read_between_writes`). -/
theorem decomp_of_gap {π : List (Action (Fin n))} {i j : Fin π.length} (h : IsGap π i j) :
    (π = π.take (i : ℕ) ++ (π.get i) ::
        ((π.drop ((i : ℕ) + 1)).take ((j : ℕ) - (i : ℕ) - 1) ++ (π.get j) :: π.drop ((j : ℕ) + 1))) ∧
      (∀ z ∈ (π.drop ((i : ℕ) + 1)).take ((j : ℕ) - (i : ℕ) - 1),
        z.eff.var ≠ (π.get i).eff.var) := by
  have hlt : (i : ℕ) < (j : ℕ) := h.1
  have hj : (j : ℕ) < π.length := j.isLt
  refine ⟨?_, ?_⟩
  · simpa using list_decomp_two π hlt hj
  · intro z hz
    obtain ⟨t, ht, htz⟩ := List.mem_iff_getElem.1 hz
    have hm : (List.take ((j : ℕ) - (i : ℕ) - 1) (List.drop ((i : ℕ) + 1) π)).length
        = (List.take ((j : ℕ) - (i : ℕ) - 1) (List.drop ((i : ℕ) + 1) π)).length := rfl
    have hle : (List.take ((j : ℕ) - (i : ℕ) - 1) (List.drop ((i : ℕ) + 1) π)).length
        ≤ (j : ℕ) - (i : ℕ) - 1 := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have ht' : t < (j : ℕ) - (i : ℕ) - 1 := by omega
    have hbnd : (i : ℕ) + 1 + t < π.length := by
      have := j.isLt
      omega
    have hzt : z = π[(i : ℕ) + 1 + t]'hbnd := by
      rw [← htz, List.getElem_take, List.getElem_drop]
    have hk1 : (i : ℕ) < (i : ℕ) + 1 + t := by omega
    have hk2 : (i : ℕ) + 1 + t < (j : ℕ) := by omega
    have := h.2.2 ⟨(i : ℕ) + 1 + t, hbnd⟩ hk1 hk2
    rw [hzt]
    exact this

/-- **THE LOCALISED WRITE-READ-WRITE.**  If a shortest plan writes some variable `v` at least twice,
it contains positions `i < k < j` with `i` and `j` writing the SAME variable (nothing writing it in
between) and `k` READING it, all inside a window of `n + 2` consecutive steps (`j ≤ i + n + 1`).
The two halves are `read_between_writes` (the reader) and `exists_local_gap` (the small window). -/
theorem local_write_read_write {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) {v : Fin n} (h2 : 2 ≤ M2Delta.wcnt π v) :
    ∃ i k j : Fin π.length, i < k ∧ k < j ∧ (j : ℕ) ≤ (i : ℕ) + n + 1 ∧
      (π.get i).eff.var = (π.get j).eff.var ∧ (π.get k).pre.var = (π.get i).eff.var := by
  classical
  obtain ⟨i, j, hgap, hle⟩ := exists_local_gap h2
  obtain ⟨hdec, hβ⟩ := decomp_of_gap hgap
  have hveq : (π.get i).eff.var = (π.get j).eff.var := hgap.2.1
  obtain ⟨z, hzβ, hzpre⟩ := read_between_writes hπ hlen hdec rfl hveq.symm hβ
  obtain ⟨t, ht, htz⟩ := List.mem_iff_getElem.1 hzβ
  have hle2 : (List.take ((j : ℕ) - (i : ℕ) - 1) (List.drop ((i : ℕ) + 1) π)).length
      ≤ (j : ℕ) - (i : ℕ) - 1 := by
    rw [List.length_take]; exact Nat.min_le_left _ _
  have ht' : t < (j : ℕ) - (i : ℕ) - 1 := by omega
  have hbnd : (i : ℕ) + 1 + t < π.length := by
    have := j.isLt
    omega
  have hzt : z = π[(i : ℕ) + 1 + t]'hbnd := by
    rw [← htz, List.getElem_take, List.getElem_drop]
  refine ⟨i, ⟨(i : ℕ) + 1 + t, hbnd⟩, j, ?_, ?_, hle, hveq, ?_⟩
  · show (i : ℕ) < (i : ℕ) + 1 + t; omega
  · show (i : ℕ) + 1 + t < (j : ℕ); omega
  · rw [show (π.get ⟨(i : ℕ) + 1 + t, hbnd⟩) = π[(i : ℕ) + 1 + t]'hbnd from rfl, ← hzt]
    exact hzpre

#print axioms Strips11.M2Gap.list_decomp_two
#print axioms Strips11.M2Gap.decomp_of_gap
#print axioms Strips11.M2Gap.local_write_read_write

end M2Gap
end Strips11
