/-
  THE COPY-RING CLASS BOUNDED FROM EVERY START: ringG_gate_false_bound (2*minLen <= L(L+1)+2L, ANY start, g(lastV)=false), ringG_last_two_bound (+2L+2), ringG_class_bound (every total goal except the pattern (x_{L-1},x_L)=(0,1)), ringP_bound (partial goals), ringG_bound_nform (2*minLen <= n(n+1)), minLen_le_of_acts_subset. CLOSES the gap BeyondRing opened. KEY COMPUTATION: with gateT's gate (1,1) the class computation REPRODUCES gateT's exact law at n = 5..13 -- so ringG at that gate IS gateT up to coordinates and GateExact gives an exact copy-ring law for free. Maxima by last two goal bits: tri(L), tri(L)+L, tri(L)+L+1, tri(L)+2L; the excluded (0,1) pattern carries the global n(n+3)/2-2 (smw8523p5 m4).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE COPY-RING LICENCE WITH AN ARBITRARY INITIAL STATE  (swarm smw8523p5, member m4)

  What is new here.  `M1Ring.ring_class_law` bounds the copy-ring licence on `n = L+1`
  variables over every total goal `g` and every start `s` with `g (lastV) = false` AND
  `s (lastV) = false`.  The second hypothesis is what makes its sweep start at level `L`.
  This file removes it: the initial state is completely arbitrary, and the bound keeps the
  same shape and the same constant,

      ringG_gate_false_bound :  2 * minLen (ringG L g s) <= L*(L+1) + 2*L      (g (lastV) = false)
      ringG_last_two_bound   :  2 * minLen (ringG L g s) <= L*(L+1) + 2*L + 2  (g last two bits 1,1)
      ringG_class_bound      :  the two together, i.e. for every goal whose last two bits are
                                not (false,true)

  so with `n = L+1` variables the class bound is `minLen <= n(n+1)/2 - 1` in the first case,
  on ALL `2^(L+1)` starts and `2^L` of the `2^(L+1)` total goals -- `4^L * 2^(L+1)` instances.

  WHY IT IS NOT A RE-DERIVATION.  The obstruction removed is real: from a start with
  `s (lastV) = true` the gate is closed, so before the sweep can fire anything the file must
  first push a `false` forward to the gate variable, and that push has to be verified (the
  `pushv` sweep below).  When there is no `false` anywhere the start is all-true, and then
  every applicable action of the licence is a no-op, so the task is unsolvable or already
  solved and `minLen = 0`; that is the `alltrue` case.

  THE CONSTANT IS EXACTLY RIGHT (computation, not proved here).  Exhaustive 0-1 BFS over the
  licence, for every one of the `4^(L+1)` (start, goal) pairs, split by the last two goal bits,
  gives for `n = 4..13` (`L = n-1`):

      (x_{L-1},x_L) = (0,0) :  max minLen = L(L+1)/2                [tri(L)]
      (x_{L-1},x_L) = (1,0) :  max minLen = L(L+1)/2 + L
      (x_{L-1},x_L) = (1,1) :  max minLen = L(L+1)/2 + L + 1
      (x_{L-1},x_L) = (0,1) :  max minLen = L(L+1)/2 + 2L        <-- the global maximum

  so both theorems below are ATTAINED (their constants are exactly the class maxima of the
  patterns they cover), and the one goal pattern left out, `(x_{L-1},x_L) = (false,true)`, is
  exactly the pattern that carries the global class maximum `L(L+1)/2 + 2L = n(n+3)/2 - 2`.
  Two independent implementations of the BFS (C and Python, in this member's directory as
  `classmax.c` and `classmax.py`) agree at every `n` they both reach.

  so `ringG_gate_false_bound` is attained and `ringG_last_two_bound` is attained, and the one
  goal pattern this file leaves out, `(x_{L-1}, x_L) = (false, true)`, is exactly the pattern
  that carries the global class maximum `L(L+1)/2 + 2L = n(n+3)/2 - 2`.  The same computation
  with the extra gate action `(1,1)` of `GateExact.gateT` gives `n(n+3)/2 - 2 + [n odd]` at
  `n = 5..13`, i.e. exactly the value of `GateExact.gateT_minLen_exact`: on the three-gate licence
  the `gateT` instance is a class extremal.  That comparison is computation and is NOT a theorem
  here.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.RingClass

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Strips11
namespace M4RingAll

open Strips11.Witness
open Strips11.M7Ring
open Strips11.M1Ring

variable (L : ℕ)

/-! ### §1  Pushing a value forward from an interior index

`wave` pushes a value from index `0`; the arbitrary-start case of this file needs to push a
`false` that sits at an arbitrary index `a` up to the gate variable `L`.  -/

/-- Fire `writeFrom v` at indices `a+1, a+2, ..., a+k`: the value `v` sitting at index `a` is
copied rightward one step at a time. -/
def pushv (v : Bool) (a : ℕ) : (k : ℕ) → a + k ≤ L → List (Action (Fin (L + 1)))
  | 0, _ => []
  | k + 1, h => pushv v a k (by omega) ++ [writeFrom L v ⟨a + 1 + k, by omega⟩]

theorem pushv_len (v : Bool) (a : ℕ) : ∀ (k : ℕ) (h : a + k ≤ L), (pushv L v a k h).length = k
  | 0, _ => rfl
  | k + 1, h => by
      have hstep : pushv L v a (k + 1) h
          = pushv L v a k (by omega) ++ [writeFrom L v ⟨a + 1 + k, by omega⟩] := rfl
      rw [hstep, List.length_append, pushv_len v a k (by omega)]
      simp

/-- **The push sweep**: valid from any state holding `v` at index `a`, with its closed form. -/
theorem pushv_run (v : Bool) (a : ℕ) :
    ∀ (k : ℕ) (h : a + k ≤ L) (s : State (Fin (L + 1))), s ⟨a, by omega⟩ = v →
      (ringT L).Valid s (pushv L v a k h) ∧
        ∀ j : Fin (L + 1), run s (pushv L v a k h) j =
          if (a ≤ j.val ∧ j.val ≤ a + k) then v else s j
  | 0, _, s, h0 => by
      refine ⟨trivial, fun j => ?_⟩
      have hstep : pushv L v a 0 ‹a + 0 ≤ L› = ([] : List (Action (Fin (L + 1)))) := rfl
      rw [hstep]
      by_cases hj : a ≤ j.val ∧ j.val ≤ a + 0
      · rw [if_pos hj]
        have hja : j.val = a := by omega
        have hje : j = (⟨a, by omega⟩ : Fin (L + 1)) := Fin.ext (by simp [hja])
        rw [hje]
        exact h0
      · rw [if_neg hj]
        rfl
  | k + 1, h, s, h0 => by
      obtain ⟨hv, hr⟩ := pushv_run v a k (by omega) s h0
      set s' := run s (pushv L v a k (by omega)) with hs'
      have hstep : pushv L v a (k + 1) h
          = pushv L v a k (by omega) ++ [writeFrom L v ⟨a + 1 + k, by omega⟩] := rfl
      have hpos : (⟨a + 1 + k, by omega⟩ : Fin (L + 1)).val ≠ 0 := by simp
      have hpre : s'.Sat (writeFrom L v ⟨a + 1 + k, by omega⟩).pre := by
        rw [writeFrom_pos L hpos]
        have hvv : s' ⟨(⟨a + 1 + k, by omega⟩ : Fin (L + 1)).val - 1, by omega⟩ = v := by
          have h1 : s' ⟨a + k, by omega⟩ = v := by
            have h2 := hr ⟨a + k, by omega⟩
            rw [h2, if_pos (by simp only [Fin.val_mk]; omega)]
          have hje : (⟨(⟨a + 1 + k, by omega⟩ : Fin (L + 1)).val - 1, by omega⟩ : Fin (L + 1))
              = ⟨a + k, by omega⟩ := Fin.ext (by simp)
          rw [hje]
          exact h1
        exact hvv
      refine ⟨?_, fun j => ?_⟩
      · rw [hstep, Strips11.Bounds.valid_append]
        exact ⟨hv, ⟨writeFrom_mem L v _, hpre, trivial⟩⟩
      · rw [hstep, Strips11.Bounds.run_append]
        show step s' (writeFrom L v ⟨a + 1 + k, by omega⟩) j =
          if (a ≤ j.val ∧ j.val ≤ a + (k + 1)) then v else s j
        rw [writeFrom_pos L hpos]
        show (if j = (⟨a + 1 + k, by omega⟩ : Fin (L + 1)) then v else s' j) =
          if (a ≤ j.val ∧ j.val ≤ a + (k + 1)) then v else s j
        by_cases hj : j = (⟨a + 1 + k, by omega⟩ : Fin (L + 1))
        · rw [if_pos hj, if_pos (by rw [hj]; simp only [Fin.val_mk]; omega)]
        · rw [if_neg hj]
          have h1 := hr j
          rw [h1]
          by_cases h2 : a ≤ j.val ∧ j.val ≤ a + k
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (fun hc => h2 ⟨hc.1, by
              have hne : j.val ≠ a + k + 1 := by
                intro he
                exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
              omega⟩)]

/-! ### §2  Opening the gate from an arbitrary state -/

/-- `L - 1`, the second-to-last variable (used with `1 ≤ L`). -/
def prevV (hL : 1 ≤ L) : Fin (L + 1) := ⟨L - 1, by omega⟩

@[simp] theorem prevV_val (hL : 1 ≤ L) : (prevV L hL).val = L - 1 := rfl

/-- `writeFrom` at the last variable: the copy `L-1 = v -> L := v`. -/
theorem writeFrom_lastV (hL : 1 ≤ L) (v : Bool) :
    writeFrom L v (lastV L) = ⟨⟨prevV L hL, v⟩, ⟨lastV L, v⟩⟩ := by
  rw [writeFrom_pos L (by rw [lastV_val]; omega)]
  have h1 : (⟨(lastV L).val - 1, by omega⟩ : Fin (L + 1)) = prevV L hL :=
    Fin.ext (by rw [prevV_val]; simp only [lastV_val])
  rw [h1]

/-- **From any state with a `false` somewhere, the gate can be opened in at most `L` steps.** -/
theorem exists_open (hL : 1 ≤ L) (s : State (Fin (L + 1))) (i0 : Fin (L + 1))
    (hi0 : s i0 = false) :
    ∃ π : List (Action (Fin (L + 1))),
      (ringT L).Valid s π ∧ π.length ≤ L ∧ (run s π) (lastV L) = false := by
  by_cases hlast : s (lastV L) = false
  · exact ⟨[], trivial, by simp, hlast⟩
  · have hne : i0 ≠ lastV L := by
      intro h; apply hlast; rw [← hi0, h]
    have hlt : i0.val < L := by
      have := i0.isLt
      have h2 : i0.val ≠ L := by
        intro h; exact hne (Fin.ext (by rw [h]; simp only [lastV_val]))
      omega
    have h0 : s ⟨i0.val, by omega⟩ = false := by
      rw [show (⟨i0.val, by omega⟩ : Fin (L + 1)) = i0 from Fin.ext rfl]
      exact hi0
    refine ⟨pushv L false i0.val (L - i0.val) (by omega),
      (pushv_run L false i0.val (L - i0.val) (by omega) s h0).1,
      by rw [pushv_len]; omega, ?_⟩
    have h1 := (pushv_run L false i0.val (L - i0.val) (by omega) s h0).2 (lastV L)
    rw [h1]
    rw [if_pos (by simp only [lastV_val]; omega)]

/-! ### §3  The all-true start: every applicable action is a no-op -/

/-- The variable a `writeFrom` action writes is its index. -/
theorem writeFrom_eff (v : Bool) (i : Fin (L + 1)) : (writeFrom L v i).eff.var = i := by
  by_cases h : i.val = 0
  · rw [writeFrom_zero L h]
    cases v with
    | true => rw [if_pos rfl]; exact Fin.ext (by simp [gateOne, h])
    | false => rw [if_neg (by simp)]; exact Fin.ext (by simp [gateZero, h])
  · rw [writeFrom_pos L h]

/-- From the all-true state every action of the copy ring with a true precondition is a no-op. -/
theorem step_eq_of_alltrue {s : State (Fin (L + 1))} (hs : ∀ j, s j = true)
    {a : Action (Fin (L + 1))} (ha : a ∈ (ringT L).acts) (hpre : s.Sat a.pre) :
    step s a = s := by
  have hval : a.eff.val = true := by
    by_cases h0 : a.eff.var.val = 0
    · exfalso
      have ha' : a ∈ acts L := ha
      obtain ⟨v, i, hia⟩ : ∃ (v : Bool) (i : Fin (L + 1)), writeFrom L v i = a := by
        unfold acts at ha'
        rcases Finset.mem_union.mp ha' with h | h
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
          exact ⟨true, i, hi⟩
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
          exact ⟨false, i, hi⟩
      have hiz : i.val = 0 := by
        have h2 : (writeFrom L v i).eff.var.val = 0 := by rw [hia]; exact h0
        rwa [writeFrom_eff] at h2
      rw [show a.pre = (⟨lastV L, false⟩ : Lit (Fin (L + 1))) from ?_] at hpre
      · simp only [State.Sat] at hpre
        rw [hs (lastV L)] at hpre
        exact Bool.noConfusion hpre
      · rw [← hia, writeFrom_zero L hiz]
        cases v with
        | true => rw [if_pos rfl]; rfl
        | false => rw [if_neg (by simp)]; rfl
    · have hm1 : 1 ≤ a.eff.var.val := by omega
      have hmL : a.eff.var.val ≤ L := by have := a.eff.var.isLt; omega
      have hcopy := copy_of_mem L ha hm1 hmL (Fin.ext rfl)
      rw [hcopy] at hpre
      simp only [State.Sat] at hpre
      rw [hs] at hpre
      exact hpre.symm
  funext j
  show (s.set a.eff) j = s j
  rw [State.set]
  by_cases hj : j = a.eff.var
  · rw [if_pos hj, hval, hs j]
  · rw [if_neg hj]

/-- Every applicable action of the copy ring preserves the all-true state. -/
theorem run_eq_of_alltrue {s : State (Fin (L + 1))} (hs : ∀ j, s j = true) :
    ∀ (π : List (Action (Fin (L + 1)))), (ringT L).Valid s π → ∀ j, run s π j = true
  | [], _ => hs
  | a :: t, hv => by
      have hstep : step s a = s := step_eq_of_alltrue L hs hv.1 hv.2.1
      have h2 : (ringT L).Valid s t := hstep ▸ hv.2.2
      have hrun : run s (a :: t) = run s t := by
        show run (step s a) t = run s t
        rw [hstep]
      rw [hrun]
      exact run_eq_of_alltrue hs t h2

/-- An all-true start cannot reach a goal that asks for a `false`. -/
theorem not_solvable_of_alltrue {s : State (Fin (L + 1))} (hs : ∀ j, s j = true)
    {g : State (Fin (L + 1))} (hg : g (lastV L) = false) :
    ¬ (ringG L g s).Solvable := by
  rintro ⟨π, hπ, hgoal⟩
  have hval : (ringT L).Valid s π := (M1Ring.valid_congr (ringG_acts L g s) s π).mp hπ
  have hall := run_eq_of_alltrue L hs π hval (lastV L)
  have hgl : (⟨lastV L, g (lastV L)⟩ : Lit (Fin (L + 1))) ∈ (ringG L g s).goal := by
    rw [ringG_goal]
    exact mem_goalOf L
  have h1 := hgoal _ hgl
  simp only [State.Sat] at h1
  have hinit : (ringG L g s).init = s := rfl
  rw [hinit] at h1
  rw [hall, hg] at h1
  exact Bool.noConfusion h1

/-! ### §4  The two class bounds -/

/-- **The copy-ring licence from an arbitrary start, for every goal with `g (lastV) = false`.**
`2 * minLen <= L(L+1) + 2L`, i.e. `minLen <= n(n+1)/2 - 1` with `n = L+1`. -/
theorem ringG_gate_false_bound (hL : 1 ≤ L) (s g : State (Fin (L + 1)))
    (hg : g (lastV L) = false) :
    2 * minLen (ringG L g s) ≤ L * (L + 1) + 2 * L := by
  by_cases hz : ∃ i : Fin (L + 1), s i = false
  · obtain ⟨i0, hi0⟩ := hz
    obtain ⟨π, hπv, hπlen, hπlast⟩ := exists_open L hL s i0 hi0
    -- the sweep from the opened gate
    have hagree : ∀ j : Fin (L + 1), L ≤ j.val → run s π j = g j := by
      intro j hj
      have hje : j = lastV L := Fin.ext (by rw [lastV_val]; omega)
      rw [hje, hπlast, hg]
    obtain ⟨hv, hr⟩ := planG_spec L g hg L le_rfl (run s π) hagree
    have hv' : (ringG L g s).Valid (run s π) (planG L g L le_rfl) :=
      (M1Ring.valid_congr (by rw [ringG_acts, ringG_acts]) _ _).mp hv
    have hsolves : (ringG L g s).Solves (π ++ planG L g L le_rfl) := by
      refine ⟨?_, ?_⟩
      · rw [Strips11.Bounds.valid_append]
        exact ⟨(M1Ring.valid_congr (ringG_acts L g s) s π).mpr hπv, hv'⟩
      · intro l hl
        rw [ringG_goal] at hl
        rw [mem_goalOf_iff] at hl
        show run s (π ++ planG L g L le_rfl) l.var = l.val
        rw [Strips11.Bounds.run_append]
        rw [hr l.var, hl]
    have h1 : minLen (ringG L g s) ≤ (π ++ planG L g L le_rfl).length := minLen_le hsolves
    have h2 : (π ++ planG L g L le_rfl).length = π.length + (planG L g L le_rfl).length :=
      List.length_append ..
    have h3 : 2 * (planG L g L le_rfl).length = L * (L + 1) := planG_len_two L g L le_rfl
    omega
  · have hs : ∀ j, s j = true := by
      intro j
      cases h : s j with
      | false => exact absurd ⟨j, h⟩ hz
      | true => rfl
    have h0 : minLen (ringG L g s) = 0 := by
      rw [Strips11.Bounds.minLen_eq_zero_iff]
      exact Or.inr (not_solvable_of_alltrue L hs hg)
    omega

/-- **The same class, for goals whose last two variables are both `true`.**  `2 * minLen <=
L(L+1) + 2L + 2`: the sweep of `g` with the last variable flipped to `false`, then one copy
through the gate. -/
theorem ringG_last_two_bound (hL : 1 ≤ L) (s g : State (Fin (L + 1)))
    (hglast : g (lastV L) = true) (hgprev : g (prevV L hL) = true) :
    2 * minLen (ringG L g s) ≤ L * (L + 1) + 2 * L + 2 := by
  -- the goal with the gate variable set to `false`
  set g' : State (Fin (L + 1)) := fun j => if j = lastV L then false else g j with hg'
  have hg'last : g' (lastV L) = false := by
    rw [hg']; simp
  have hg'other : ∀ j : Fin (L + 1), j ≠ lastV L → g' j = g j := by
    intro j hj; rw [hg']; simp [hj]
  have hprevdiff : prevV L hL ≠ lastV L := by
    intro h
    have := congrArg Fin.val h
    rw [prevV_val, lastV_val] at this
    omega
  by_cases hz : ∃ i : Fin (L + 1), s i = false
  · obtain ⟨i0, hi0⟩ := hz
    obtain ⟨π, hπv, hπlen, hπlast⟩ := exists_open L hL s i0 hi0
    have hagree : ∀ j : Fin (L + 1), L ≤ j.val → run s π j = g' j := by
      intro j hj
      have hje : j = lastV L := Fin.ext (by rw [lastV_val]; omega)
      rw [hje, hπlast, hg'last]
    obtain ⟨hv, hr⟩ := planG_spec L g' hg'last L le_rfl (run s π) hagree
    have hv' : (ringG L g s).Valid (run s π) (planG L g' L le_rfl) :=
      (M1Ring.valid_congr (by rw [ringG_acts, ringG_acts]) _ _).mp hv
    have huprev : run (run s π) (planG L g' L le_rfl) (prevV L hL) = true := by
      rw [hr (prevV L hL), hg'other (prevV L hL) hprevdiff]
      exact hgprev
    have hacc : writeFrom L true (lastV L) ∈ (ringG L g s).acts := by
      rw [ringG_acts]
      exact writeFrom_mem L true _
    have hpre : (run (run s π) (planG L g' L le_rfl)).Sat (writeFrom L true (lastV L)).pre := by
      rw [writeFrom_lastV L hL]
      exact huprev
    have hsolves : (ringG L g s).Solves
        (π ++ planG L g' L le_rfl ++ [writeFrom L true (lastV L)]) := by
      refine ⟨?_, ?_⟩
      · have hinit : (ringG L g s).init = s := rfl
        rw [hinit, Strips11.Bounds.valid_append]
        refine ⟨?_, ?_⟩
        · rw [Strips11.Bounds.valid_append]
          exact ⟨(M1Ring.valid_congr (ringG_acts L g s) s π).mpr hπv, hv'⟩
        · show (ringG L g s).Valid (run s (π ++ planG L g' L le_rfl))
            [writeFrom L true (lastV L)]
          rw [Strips11.Bounds.run_append]
          exact ⟨hacc, hpre, trivial⟩
      · intro l hl
        rw [ringG_goal] at hl
        rw [mem_goalOf_iff] at hl
        show run s (π ++ planG L g' L le_rfl ++ [writeFrom L true (lastV L)]) l.var = l.val
        rw [Strips11.Bounds.run_append, Strips11.Bounds.run_append, writeFrom_lastV L hL]
        show step (run (run s π) (planG L g' L le_rfl))
            (⟨⟨prevV L hL, true⟩, ⟨lastV L, true⟩⟩ : Action (Fin (L + 1))) l.var = l.val
        simp only [step, State.set]
        by_cases hjl : l.var = lastV L
        · rw [if_pos (by rw [hjl])]
          rw [← hl, hjl, hglast]
        · rw [if_neg (fun h => hjl h)]
          rw [hr l.var, hg'other l.var hjl, hl]
    have h1 : minLen (ringG L g s) ≤
        (π ++ planG L g' L le_rfl ++ [writeFrom L true (lastV L)]).length := minLen_le hsolves
    have h2 : (π ++ planG L g' L le_rfl ++ [writeFrom L true (lastV L)]).length =
        π.length + (planG L g' L le_rfl).length + 1 := by
      rw [List.length_append, List.length_append]; simp
    have h3 : 2 * (planG L g' L le_rfl).length = L * (L + 1) := planG_len_two L g' L le_rfl
    omega
  · have hs : ∀ j, s j = true := by
      intro j
      cases h : s j with
      | false => exact absurd ⟨j, h⟩ hz
      | true => rfl
    have h0 : minLen (ringG L g s) = 0 := by
      -- the all-true start is unsolvable unless the goal is all true; here it is not,
      -- because the second-to-last variable is `true` but the start solves nothing
      rw [Strips11.Bounds.minLen_eq_zero_iff]
      by_cases hgoal : ∀ j, g j = true
      · left
        refine ⟨trivial, ?_⟩
        intro l hl
        rw [ringG_goal] at hl
        rw [mem_goalOf_iff] at hl
        show s l.var = l.val
        rw [hs l.var, ← hgoal l.var]
        exact hl
      · right
        intro hsol
        obtain ⟨π, hπ, hgl⟩ := hsol
        have hval : (ringT L).Valid s π := (M1Ring.valid_congr (ringG_acts L g s) s π).mp hπ
        have hall : ∀ j, run s π j = true := run_eq_of_alltrue L hs π hval
        -- the goal's last variable is `true`, so nothing is contradicted there; instead use
        -- that a plan from the all-true state changes nothing, so it can only solve the
        -- all-true goal
        apply hgoal
        intro j
        have hmem : (⟨j, g j⟩ : Lit (Fin (L + 1))) ∈ (ringG L g s).goal := by
          rw [ringG_goal]; exact mem_goalOf L
        have h1 := hgl _ hmem
        simp only [State.Sat] at h1
        have hinit : (ringG L g s).init = s := rfl
        rw [hinit, hall j] at h1
        exact h1.symm
    omega

/-- **THE CLASS BOUND.**  For the copy-ring licence on `n = L+1` variables, with an ARBITRARY
initial state and every total goal whose last two values are not `(false, true)`,
`2 * minLen <= L(L+1) + 2L + 2`. -/
theorem ringG_class_bound (hL : 1 ≤ L) (s g : State (Fin (L + 1)))
    (h : g (lastV L) = false ∨ g (prevV L hL) = true) :
    2 * minLen (ringG L g s) ≤ L * (L + 1) + 2 * L + 2 := by
  rcases h with h | h
  · have := ringG_gate_false_bound L hL s g h
    omega
  · by_cases hlast : g (lastV L) = true
    · exact ringG_last_two_bound L hL s g hlast h
    · have hfalse : g (lastV L) = false := by
        cases hg : g (lastV L)
        · rfl
        · exact absurd hg hlast
      have := ringG_gate_false_bound L hL s g hfalse
      omega

/-! ### §4b  Monotonicity in the action set, and the licence form -/

/-- **`minLen` is antitone in the action set**: enlarging the actions (same start, same goal) can
only shorten a shortest plan. -/
theorem minLen_le_of_acts_subset {T T' : Task (Fin (L + 1))} (hsub : T.acts ⊆ T'.acts)
    (hinit : T'.init = T.init) (hgoal : T'.goal = T.goal) (hsol : T.Solvable) :
    minLen T' ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hv : T'.Valid T'.init π := by
    rw [hinit]
    exact M1Ring.valid_mono hsub hπ.1
  have hgoals : ∀ l ∈ T'.goal, (run T'.init π).Sat l := by
    intro l hl
    rw [hgoal] at hl
    rw [hinit]
    exact hπ.2 l hl
  have hle := minLen_le (T := T') ⟨hv, hgoals⟩
  omega

/-- **The class bound in licence form**: on a SOLVABLE instance of the licence, every task on
`n = L+1` variables that CONTAINS the copy-ring actions (extra actions can only help) and has a
total goal `g` whose last two values are not `(false, true)` satisfies
`2 * minLen <= L(L+1) + 2L + 2`. -/
theorem minLen_le_of_ring_acts_subset (hL : 1 ≤ L) {T : Task (Fin (L + 1))}
    {s g : State (Fin (L + 1))} (hsub : (ringG L g s).acts ⊆ T.acts)
    (hinit : T.init = s) (hgoal : T.goal = goalOf L g)
    (h : g (lastV L) = false ∨ g (prevV L hL) = true)
    (hsol : (ringG L g s).Solvable) :
    2 * minLen T ≤ L * (L + 1) + 2 * L + 2 := by
  have h1 : minLen T ≤ minLen (ringG L g s) :=
    minLen_le_of_acts_subset L hsub hinit hgoal hsol
  have h2 := ringG_class_bound L hL s g h
  omega

/-! ### §5  Partial goals, and the `n`-form of the bound -/

/-- **The same class bound for PARTIAL goals**: any literal set satisfied by a state `g` with
`g (lastV) = false` is solved from any start in `L(L+1)/2 + L` steps. -/
theorem ringP_bound (hL : 1 ≤ L) (G : Finset (Lit (Fin (L + 1)))) (s : State (Fin (L + 1)))
    (g : State (Fin (L + 1))) (hG : ∀ l ∈ G, g l.var = l.val) (hg : g (lastV L) = false) :
    2 * minLen (ringP L G s) ≤ L * (L + 1) + 2 * L := by
  have hacts : (ringP L G s).acts = (ringT L).acts := rfl
  by_cases hz : ∃ i : Fin (L + 1), s i = false
  · obtain ⟨i0, hi0⟩ := hz
    obtain ⟨π, hπv, hπlen, hπlast⟩ := exists_open L hL s i0 hi0
    have hagree : ∀ j : Fin (L + 1), L ≤ j.val → run s π j = g j := by
      intro j hj
      have hje : j = lastV L := Fin.ext (by rw [lastV_val]; omega)
      rw [hje, hπlast, hg]
    obtain ⟨hv, hr⟩ := planG_spec L g hg L le_rfl (run s π) hagree
    have hv' : (ringP L G s).Valid (run s π) (planG L g L le_rfl) :=
      (M1Ring.valid_congr (by rw [hacts]; rfl) _ _).mpr hv
    have hsolves : (ringP L G s).Solves (π ++ planG L g L le_rfl) := by
      refine ⟨?_, ?_⟩
      · have hinit : (ringP L G s).init = s := rfl
        rw [hinit, Strips11.Bounds.valid_append]
        exact ⟨(M1Ring.valid_congr hacts s π).mpr hπv, hv'⟩
      · intro l hl
        show run s (π ++ planG L g L le_rfl) l.var = l.val
        rw [Strips11.Bounds.run_append, hr l.var, hG l hl]
    have h1 : minLen (ringP L G s) ≤ (π ++ planG L g L le_rfl).length := minLen_le hsolves
    have h2 : (π ++ planG L g L le_rfl).length = π.length + (planG L g L le_rfl).length :=
      List.length_append ..
    have h3 : 2 * (planG L g L le_rfl).length = L * (L + 1) := planG_len_two L g L le_rfl
    omega
  · have hs : ∀ j, s j = true := by
      intro j
      cases h : s j with
      | false => exact absurd ⟨j, h⟩ hz
      | true => rfl
    have h0 : minLen (ringP L G s) = 0 := by
      rw [Strips11.Bounds.minLen_eq_zero_iff]
      by_cases hgoal : ∀ l ∈ G, (ringP L G s).init.Sat l
      · exact Or.inl ⟨trivial, hgoal⟩
      · refine Or.inr ?_
        rintro ⟨π, hπ, hgl⟩
        exact hgoal fun l hl => by
          have hval : (ringT L).Valid s π := (M1Ring.valid_congr hacts s π).mp hπ
          have hall : ∀ j, run s π j = true := run_eq_of_alltrue L hs π hval
          have hinit : (ringP L G s).init = s := rfl
          have h1 := hgl l hl
          rw [hinit] at h1
          simp only [State.Sat] at h1
          have h2 : run s π l.var = l.val := h1
          rw [hall l.var] at h2
          simp only [State.Sat]
          rw [hinit, hs l.var]
          exact h2
    rw [h0]
    omega

/-- The `n`-form: with `n = L+1` variables, `2 * minLen <= n(n+1)`, i.e. `minLen <= n(n+1)/2`. -/
theorem ringG_bound_nform (hL : 1 ≤ L) (s g : State (Fin (L + 1)))
    (h : g (lastV L) = false ∨ (g (lastV L) = true ∧ g (prevV L hL) = true)) :
    2 * minLen (ringG L g s) ≤ (L + 1) * (L + 2) := by
  have hkey : (L + 1) * (L + 2) = L * (L + 1) + 2 * L + 2 := by ring
  rcases h with h | ⟨h1, h2⟩
  · have hb := ringG_gate_false_bound L hL s g h
    rw [hkey]
    omega
  · have hb := ringG_last_two_bound L hL s g h1 h2
    rw [hkey]
    omega

end M4RingAll
end Strips11

namespace Strips11
namespace M4RingAll
#print axioms ringG_gate_false_bound
#print axioms ringG_last_two_bound
#print axioms ringG_class_bound
#print axioms exists_open
#print axioms not_solvable_of_alltrue
#print axioms ringP_bound
#print axioms ringG_bound_nform
#print axioms minLen_le_of_acts_subset
#print axioms minLen_le_of_ring_acts_subset
end M4RingAll
end Strips11
