/-
  **DIRECTION 9: THE TWO-SIDED PROFILE LAW ON A GENERAL `D`-EDGE, AND ITS EXACT REACH.**

  `TwoGate.wcnt_succ_le_wcnt_add_one` proves the reverse chain

      wcnt π (succ u) ≤ wcnt π u + 1

  for a CLOSED TRACK, at a FUNCTIONAL edge, in a valid no-op-free plan (addendum 266).  This file
  answers the direction-9 question: what is the law on an ARBITRARY edge `u → v` of an arbitrary
  STRIPS-1-1 task, and what does it buy?

  THE ANSWER, in three machine-checked blocks.

  (1) THE GENERAL TWO-SIDED LAW (`lip_at_edge`).  For any task, any `u ≠ v`, any plan of length
      `minLen`: with

        `SrcAt T u v`   every action writing `v` reads `u`   (the edge is single-sourced),
        `TgtAt T u v`   every action reading `u` writes `v`,
        `FunSrc T u v`  the value written to `v` is a function of the value read from `u`,
        `NoSelf T`      no action writes the variable it reads,

      the two write counts differ by at most one:
      `wcnt π v ≤ wcnt π u + 1` (`wcnt_le_of_srcAt_funSrc`, for ANY valid no-op-free plan — this
      half needs no shortestness, no `NoSelf`, no `TgtAt`) and `wcnt π u ≤ wcnt π v + 1`
      (`wcnt_le_of_tgtAt`, the forward half, from `M5Gate.wcnt_le_rcnt`, and this half is the one
      that needs shortest + `NoSelf`).  No ring, no successor, no `ClosedTrack`, no `NoGate`.
      `two_gate_recovered` checks that `M3TG.wcnt_succ_le_wcnt_add_one` is the special case.

  (2) ALL THREE STRUCTURAL HYPOTHESES ARE NECESSARY, on CERTIFIED SHORTEST plans:

        `sharp6_funSrc_needed` : the two-gate track `M3TG.Sharp6.T` (minLen = 22 certified) has a
            shortest plan whose write counts at the NON-functional edge `1` differ by 3 > 1, while
            at the functional edge `0` they differ by 1.  `SrcAt`/`TgtAt` hold at both edges (it is
            a closed track), so functionality is the whole difference.
        `tn5_srcAt_needed` : the two-goal family `TwoGoalAll.T 5` (minLen = 15 = tri 5, by
            `M2B.two_goal_law`) has a shortest plan whose counts at the edge `0 → 1` differ by 2,
            `TgtAt` and `FunSrc` HOLD there, and `SrcAt` fails.  So the second source of `x 1` is
            the obstruction, not functionality.  `tn_family_gap` repeats the failure at `n = 6, 7`.

  (3) WHAT THIS DOES AND DOES NOT BUY.  `SrcAt` makes the read-variable of the writes of `v` a
      FUNCTION of `v`, i.e. exactly `M2Delta.SrcMap`/`SrcUniq` (path multiplicity `Delta ≤ 1`,
      in-degree one).  Hence in a single-`D`-SCC task a variable with two sources is outside the
      reach of any two-sided profile control, and `T n` is such a task at every variable but the
      last.  The Lipschitz technique therefore stops exactly where the frontier begins.  THERE IS
      NO `PolyPlans` BOUND IN THIS FILE, and nothing here covers `P n`, the engine or any gate
      family beyond what `TwoGate` already does.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.GateFree
import Strips11.TwoGate
import Strips11.DetEffect
import Strips11.TwoGoalLaw

set_option maxHeartbeats 1000000

namespace Strips11
namespace M4Lip

open Strips11.M2Delta
open Strips11.Witness

variable {n : ℕ}

/-! ### The three structural hypotheses, edge-local -/

/-- **Single-sourced edge.**  Every action writing `v` reads the one variable `u`.  This is the
local form of `M2Delta.SrcMap`: `SrcMap T g` gives `SrcAt T (g v) v`. -/
def SrcAt (T : Task (Fin n)) (u v : Fin n) : Prop :=
  ∀ a ∈ T.acts, a.eff.var = v → a.pre.var = u

/-- **Single-target edge.**  Every action reading `u` writes `v`. -/
def TgtAt (T : Task (Fin n)) (u v : Fin n) : Prop :=
  ∀ a ∈ T.acts, a.pre.var = u → a.eff.var = v

/-- **Functionality at the edge.**  The value written to `v` is determined by the value read from
`u`, among the actions that write `v` reading `u`.  This is `M3TG.Functional` localised to one
edge (and relativised to one source, which under `SrcAt` is no weakening). -/
def FunSrc (T : Task (Fin n)) (u v : Fin n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.eff.var = v → b.eff.var = v →
    a.pre.var = u → b.pre.var = u → a.pre.val = b.pre.val → a.eff.val = b.eff.val

/-! ### The scanning invariant for the reverse half -/

/-- `Match2` says: the current values of `u` and `v` are what some action of `T` reading `u`
would produce from the current value of `u`.  Then no action writing `v` can be effective. -/
def Match2 (T : Task (Fin n)) (u v : Fin n) (s : State (Fin n)) : Prop :=
  ∃ b ∈ T.acts, b.eff.var = v ∧ b.pre.var = u ∧ b.pre.val = s u ∧ b.eff.val = s v

/-- The scanning invariant: the writes of `v` seen so far exceed the writes of `u` by at most
one, and equality can hold only while `Match2` holds. -/
def Inv2 (T : Task (Fin n)) (u v : Fin n) (s : State (Fin n)) (cu cs : ℕ) : Prop :=
  cs ≤ cu + 1 ∧ (cs = cu + 1 → Match2 T u v s)

/-! ### Reading a state after one step -/

theorem step_other {s : State (Fin n)} {a : Action (Fin n)} {w : Fin n}
    (h : a.eff.var ≠ w) : step s a w = s w := by
  have h' : w ≠ a.eff.var := fun hh => h hh.symm
  simpa [step] using State.set_other s a.eff h'

theorem step_own {s : State (Fin n)} {a : Action (Fin n)} :
    step s a a.eff.var = a.eff.val := by
  simp [step, State.set]

/-! ### The invariant is preserved by one step -/

theorem inv2_step {T : Task (Fin n)} {u v : Fin n} (hsrc : SrcAt T u v) (hfun : FunSrc T u v)
    (huv : u ≠ v) {s : State (Fin n)} {a : Action (Fin n)} {cu cs : ℕ}
    (ha : a ∈ T.acts) (hsat : s.Sat a.pre) (hnoop : ¬ s.Sat a.eff)
    (hInv : Inv2 T u v s cu cs) :
    Inv2 T u v (step s a) (cu + (if a.eff.var = u then 1 else 0))
      (cs + (if a.eff.var = v then 1 else 0)) := by
  obtain ⟨hle, hmatch⟩ := hInv
  by_cases h1 : a.eff.var = v
  · -- the step writes `v`; it cannot make a maximal gap wider
    have h2 : a.eff.var ≠ u := by rw [h1]; exact fun h => huv h.symm
    have hpa : a.pre.var = u := hsrc a ha h1
    have hval : a.pre.val = s u := by rw [← hsat, hpa]
    have hcsle : cs ≤ cu := by
      rcases Nat.lt_or_ge cs (cu + 1) with h | h
      · omega
      · exfalso
        have heq : cs = cu + 1 := le_antisymm hle h
        obtain ⟨b, hb, hbv, hbpu, hbp, hbe⟩ := hmatch heq
        have hpb : a.pre.val = b.pre.val := by rw [hval]; exact hbp.symm
        have heff : a.eff.val = b.eff.val := hfun a ha b hb h1 hbv hpa hbpu hpb
        have hsatEff : s.Sat a.eff := by
          show s a.eff.var = a.eff.val
          rw [h1, ← hbe, ← heff]
        exact hnoop hsatEff
    rw [if_neg h2, if_pos h1, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    intro hcon
    refine ⟨a, ha, h1, hpa, ?_, ?_⟩
    · show a.pre.val = step s a u
      rw [step_other h2]; exact hval
    · show a.eff.val = step s a v
      rw [← h1]; exact step_own.symm
  · by_cases h2 : a.eff.var = u
    · -- the step writes `u`: the gap can only shrink
      rw [if_pos h2, if_neg h1, Nat.add_zero]
      refine ⟨by omega, by omega⟩
    · -- the step writes neither: `Match2` only looks at `u` and `v`
      rw [if_neg h2, if_neg h1, Nat.add_zero, Nat.add_zero]
      refine ⟨hle, ?_⟩
      intro hcon
      obtain ⟨b, hb, hbv, hbpu, hbp, hbe⟩ := hmatch hcon
      exact ⟨b, hb, hbv, hbpu, by rw [step_other h2]; exact hbp,
        by rw [step_other h1]; exact hbe⟩

/-! ### Scanning a plan -/

theorem inv2_run {T : Task (Fin n)} {u v : Fin n} (hsrc : SrcAt T u v) (hfun : FunSrc T u v)
    (huv : u ≠ v) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))) (cu cs : ℕ),
      T.Valid s π → NoOpFree s π → Inv2 T u v s cu cs →
      Inv2 T u v (run s π) (cu + wcnt π u) (cs + wcnt π v) := by
  intro s π
  induction π generalizing s with
  | nil =>
      intro cu cs _ _ h
      rw [wcnt_nil, wcnt_nil]
      exact h
  | cons a t ih =>
      intro cu cs hvalid hnoop hInv
      obtain ⟨ha, hsat, hvalid'⟩ := hvalid
      have hhead : ¬ s.Sat a.eff := hnoop [] t a rfl
      have htail : NoOpFree (step s a) t := by
        intro π₁ π₂ b hb
        exact hnoop (a :: π₁) π₂ b (by simp [hb])
      have hstep := inv2_step hsrc hfun huv ha hsat hhead hInv
      have hkey := ih (step s a) (cu + (if a.eff.var = u then 1 else 0))
        (cs + (if a.eff.var = v then 1 else 0)) hvalid' htail hstep
      have hu : wcnt (a :: t) u = (if a.eff.var = u then 1 else 0) + wcnt t u :=
        M5Gate.wcnt_cons'' a t u
      have hv : wcnt (a :: t) v = (if a.eff.var = v then 1 else 0) + wcnt t v :=
        M5Gate.wcnt_cons'' a t v
      rw [hu, hv]
      have e1 : cu + ((if a.eff.var = u then 1 else 0) + wcnt t u)
          = (cu + (if a.eff.var = u then 1 else 0)) + wcnt t u := by omega
      have e2 : cs + ((if a.eff.var = v then 1 else 0) + wcnt t v)
          = (cs + (if a.eff.var = v then 1 else 0)) + wcnt t v := by omega
      rw [e1, e2]
      exact hkey

/-- **THE REVERSE HALF OF THE TWO-SIDED LAW, ON A GENERAL `D`-EDGE.**  In an arbitrary
STRIPS-1-1 task: if every action writing `v` reads the single variable `u` and the value written
to `v` is a function of the value read from `u`, then in EVERY valid no-op-free plan the writes
of `v` exceed the writes of `u` by at most one. -/
theorem wcnt_le_of_srcAt_funSrc {T : Task (Fin n)} {u v : Fin n} (hsrc : SrcAt T u v)
    (hfun : FunSrc T u v) (huv : u ≠ v) {s : State (Fin n)} {π : List (Action (Fin n))}
    (hvalid : T.Valid s π) (hnoop : NoOpFree s π) :
    wcnt π v ≤ wcnt π u + 1 := by
  have h := inv2_run hsrc hfun huv s π 0 0 hvalid hnoop ⟨by omega, by omega⟩
  obtain ⟨hle, -⟩ := h
  simpa using hle

/-! ### The forward half, on a general `D`-edge -/

/-- Monotonicity of `filter` length under a pointwise implication. -/
theorem filter_length_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have h' : ∀ b ∈ t, p b = true → q b = true := fun b hb => h b (List.mem_cons_of_mem _ hb)
      have hat : p a = true → q a = true := h a (by simp)
      have key := ih h'
      rw [List.filter_cons, List.filter_cons]
      by_cases hp : p a = true
      · rw [if_pos hp, if_pos (hat hp)]; simp only [List.length_cons]; omega
      · by_cases hq : q a = true
        · rw [if_pos hq, if_neg hp]; simp only [List.length_cons]; omega
        · rw [if_neg hp, if_neg hq]; exact key

/-- **THE FORWARD HALF OF THE TWO-SIDED LAW, ON A GENERAL `D`-EDGE.**  If every action reading
`u` writes `v` and the task has no self-writes, then in a plan of minimal length the writes of
`u` exceed the writes of `v` by at most one: every write of `u` except the last is followed by a
step that reads `u`, and each such step writes `v`. -/
theorem wcnt_le_of_tgtAt {T : Task (Fin n)} {u v : Fin n} (htgt : TgtAt T u v) (huv : u ≠ v)
    (hself : NoSelf T) {π : List (Action (Fin n))} (hsol : T.Solves π)
    (hlen : π.length = Witness.minLen T) :
    wcnt π u ≤ wcnt π v + 1 := by
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => M5Gate.mem_acts_of_valid hsol.1 a ha
  have hnb : ¬ M5Gate.BadPair u π := M5Gate.noBadPair_of_minLen hself hsol hlen u
  have h1 : wcnt π u ≤ M5Gate.rcnt π u + 1 := M5Gate.wcnt_le_rcnt hnb
  have h2 : M5Gate.rcnt π u ≤ wcnt π v := by
    have hmono := filter_length_mono π (fun a : Action (Fin n) => decide (a.pre.var = u))
      (fun a : Action (Fin n) => decide (a.eff.var = v)) (fun a ha hpa => by
        have hpu : a.pre.var = u := of_decide_eq_true hpa
        exact decide_eq_true (htgt a (hmem a ha) hpu))
    simpa [M5Gate.rcnt, wcnt] using hmono
  omega

/-- **THE TWO-SIDED PROFILE LAW ON A GENERAL `D`-EDGE.**  In an arbitrary STRIPS-1-1 task, at an
edge that is single-sourced, single-targeted and functional, with no self-writes, the write
counts of the two endpoints of every shortest plan differ by at most one. -/
theorem lip_at_edge {T : Task (Fin n)} {u v : Fin n} (hsrc : SrcAt T u v) (htgt : TgtAt T u v)
    (hfun : FunSrc T u v) (huv : u ≠ v) (hself : NoSelf T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wcnt π v ≤ wcnt π u + 1 ∧ wcnt π u ≤ wcnt π v + 1 :=
  ⟨wcnt_le_of_srcAt_funSrc hsrc hfun huv hsol.1
      (DetEffect.noOpFree_of_shortest hsol hlen),
    wcnt_le_of_tgtAt htgt huv hself hsol hlen⟩

/-! ### Corollary: the `SrcMap` form, which drops `NoGate`

`M2Delta.wcnt_le_source` needs `NoGate T`, `NoSelf T` and a no-idle plan.  `NoGate` says no two
task actions share a precondition literal, which no non-trivial closed track satisfies (the gate
actions do), so that theorem cannot be instantiated on `gateT`, `flipT`, `ringT`.  Replacing it
by functionality of the write target makes the reverse chain available there. -/

theorem srcAt_of_srcMap {T : Task (Fin n)} {g : Fin n → Fin n} (h : SrcMap T g) (v : Fin n) :
    SrcAt T (g v) v := fun a ha heff => h a ha ▸ (by rw [heff])

/-- **The reverse chain in the single-source class, with `NoGate` dropped.** -/
theorem wcnt_le_source_of_fun {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hfun : ∀ v : Fin n, FunSrc T (g v) v) (hs : ∀ v : Fin n, g v ≠ v)
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hvalid : T.Valid s π) (hnoop : NoOpFree s π) (v : Fin n) :
    wcnt π v ≤ wcnt π (g v) + 1 :=
  wcnt_le_of_srcAt_funSrc (srcAt_of_srcMap hsrc v) (hfun v) (hs v) hvalid hnoop

/-! ### Corollary: `TwoGate.wcnt_succ_le_wcnt_add_one` is the closed-track case

A closed track is single-sourced and single-targeted (an action reads `u` iff it writes
`succ u`), its `NoSelf` holds as soon as `n ≥ 2`, and `M3TG.Functional T u` is exactly
`FunSrc T u (succ u)` there.  So the general law recovers the existing theorem, which is the
consistency check that the hypotheses are not stronger on that class. -/

theorem srcAt_closedTrack {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) (u : Fin n) :
    SrcAt T u (M7Profile.succ u) := by
  intro a ha hEff
  exact (M7Profile.pre_eq_iff_eff_eq_succ hT ha).mpr hEff

theorem tgtAt_closedTrack {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) (u : Fin n) :
    TgtAt T u (M7Profile.succ u) := by
  intro a ha hPre
  exact (M7Profile.succ_pre hT ha).symm.trans (congrArg M7Profile.succ hPre)

theorem functional_iff_funSrc {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) (u : Fin n) :
    M3TG.Functional T u ↔ FunSrc T u (M7Profile.succ u) := by
  constructor
  · intro hfun a ha b hb hae hbe hpa hpb hval
    exact hfun a ha b hb hpa hpb hval
  · intro hfun a ha b hb hpa hpb hval
    exact hfun a ha b hb ((M7Profile.pre_eq_iff_eff_eq_succ hT ha).mp hpa)
      ((M7Profile.pre_eq_iff_eff_eq_succ hT hb).mp hpb) hpa hpb hval

theorem two_gate_recovered {T : Task (Fin n)} {u : Fin n} (hn : 2 ≤ n)
    (hT : M8Ring.ClosedTrack T) (hfun : M3TG.Functional T u) {s : State (Fin n)}
    {π : List (Action (Fin n))} (hvalid : T.Valid s π) (hnoop : NoOpFree s π) :
    M2Delta.wcnt π (M7Profile.succ u) ≤ M2Delta.wcnt π u + 1 :=
  wcnt_le_of_srcAt_funSrc (srcAt_closedTrack hT u) ((functional_iff_funSrc hT u).mp hfun)
    (fun h => M7Profile.succ_ne hn u h.symm) hvalid hnoop



/-! ### The `D`-path form: the profile drops by at most one per step down a `g`-orbit

This is the "arbitrary `D`-PATH" half of direction 9, and it is `M2Delta.wcnt_le_iterate` with
`NoGate` + `NoSelf` replaced by edge-functionality and `NoIdle` dropped.  Along the orbit
`v, g v, g (g v), ...` the write count of `v` is at most the write count `k` steps along plus `k`,
so a `k`-step `D`-path can account for at most `k` extra writes.  This is the direction that
feeds `SharpChain.length_le_sharp_at`; the MATCHING (increase) direction needs the forward half
plus injectivity of `g`, i.e. a single `g`-cycle — the closed-track setting of `TwoGate`. -/

theorem wcnt_le_iterate {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hfun : ∀ v : Fin n, FunSrc T (g v) v) (hs : ∀ v : Fin n, g v ≠ v)
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hvalid : T.Valid s π) (hnoop : NoOpFree s π) (v : Fin n) :
    ∀ k : ℕ, wcnt π v ≤ wcnt π ((g^[k]) v) + k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
      have hstep : wcnt π ((g^[m]) v) ≤ wcnt π ((g^[m + 1]) v) + 1 := by
        have heq : (g^[m + 1]) v = g ((g^[m]) v) := Function.iterate_succ_apply' g m v
        rw [heq]
        exact wcnt_le_source_of_fun hsrc hfun hs hvalid hnoop ((g^[m]) v)
      omega


/-! ### The class bound the law yields: `n(n+3)/2` for any single-source arc task

`TwoGate.minLen_le_one_arc` gets `minLen ≤ n(n+3)/2` from a numeric list whose consecutive
entries differ by at most one and whose head is at most `2`.  Supplying that step condition was
`ClosedTrack`-specific (`step_of_arc`).  With the general law it needs no closed track, no
successor, no ring: an ARC of the single-source structure suffices.  So the class is

    SrcMap T g, FunSrc at every edge, no `g`-fixed point, and a Nodup arc `v₀, v₁, …, v_{n−1}`
    of all `n` variables with `g v_{i+1} = v_i` and `wcnt π v₀ ≤ 2` in a shortest plan

— strictly weaker hypotheses than `GateFree`'s (which needs EVERY cycle position written `≤ B`)
and a strictly better constant there (`n(n+3)/2` against `n² + 2n`).  This is the analogue, in
the single-source class, of the improvement `TwoGate` made over `GateFree` on closed tracks. -/

/-- The numeric step condition of a `g`-arc, from the general reverse law. -/
theorem step_of_arc_lip {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hfun : ∀ v : Fin n, FunSrc T (g v) v) (hs : ∀ v : Fin n, g v ≠ v)
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hvalid : T.Valid s π) (hnoop : NoOpFree s π) :
    ∀ (vs : List (Fin n)),
      (∀ (p : List (Fin n)) (x y : Fin n) (q : List (Fin n)), vs = p ++ x :: y :: q → g y = x) →
      ∀ (p : List ℕ) (a b : ℕ) (q : List ℕ),
        vs.map (wcnt π) = p ++ a :: b :: q → b ≤ a + 1 := by
  intro vs
  induction vs with
  | nil => intro _ p a b q h; simp at h
  | cons x vs' ih =>
      intro harc p a b q hmap
      cases p with
      | nil =>
          simp only [List.map_cons, List.nil_append, List.cons.injEq] at hmap
          obtain ⟨ha, htl⟩ := hmap
          cases vs' with
          | nil => simp at htl
          | cons y vs'' =>
              simp only [List.map_cons, List.cons.injEq] at htl
              obtain ⟨hb, -⟩ := htl
              have hgy : g y = x := harc [] x y vs'' (by simp)
              have hlaw : wcnt π y ≤ wcnt π (g y) + 1 :=
                wcnt_le_source_of_fun hsrc hfun hs hvalid hnoop y
              rw [hgy] at hlaw
              omega
      | cons c p' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmap
          obtain ⟨-, htl⟩ := hmap
          exact ih (fun u x2 y2 v hh => harc (x :: u) x2 y2 v (by rw [hh]; rfl)) p' a b q htl

/-- The write counts of a Nodup list of all variables sum to the length of the plan. -/
theorem sum_map_wcnt_of_nodup {π : List (Action (Fin n))} (vs : List (Fin n))
    (hnd : vs.Nodup) (hlen : vs.length = n) :
    (vs.map (fun v => wcnt π v)).sum = π.length := by
  rw [← List.sum_toFinset (fun v => wcnt π v) hnd]
  have h : vs.toFinset = (Finset.univ : Finset (Fin n)) := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
  rw [h, M2Delta.sum_wcnt]

/-- **THE CLASS BOUND.**  Any task with a single-source, everywhere-functional write structure
and a full arc along it, one of whose positions is written at most twice in a shortest plan, has
`minLen ≤ n(n+3)/2`.  No closed track, no successor, no ring, no `NoGate`. -/
theorem minLen_le_of_srcMap_arc {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hfun : ∀ v : Fin n, FunSrc T (g v) v) (hs : ∀ v : Fin n, g v ≠ v)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (vs : List (Fin n)) (hnd : vs.Nodup) (hcard : vs.length = n)
    (harc : ∀ (p : List (Fin n)) (x y : Fin n) (q : List (Fin n)), vs = p ++ x :: y :: q → g y = x)
    (x₀ : Fin n) (hhead : vs.head? = some x₀) (hcheap : wcnt π x₀ ≤ 2) :
    Witness.minLen T ≤ n * (n + 3) / 2 := by
  have hstep := step_of_arc_lip hsrc hfun hs hsol.1
    (DetEffect.noOpFree_of_shortest hsol hlen) vs harc
  have hL : (vs.map (fun v => wcnt π v)).length = n := by
    rw [List.length_map, hcard]
  have hsum : (vs.map (fun v => wcnt π v)).sum = π.length := sum_map_wcnt_of_nodup vs hnd hcard
  have hhead' : (vs.map (fun v => wcnt π v)).head? = some (wcnt π x₀) := by
    rw [List.head?_map, hhead]; rfl
  exact M3TG.minLen_le_one_arc hlen (vs.map (fun v => wcnt π v)) (wcnt π x₀) hL hsum hhead'
    hcheap hstep


/-- The arithmetic of a cheap arc: a numeric profile of length `n` with unit steps and a head of
at most `2` totals at most `n(n+3)/2`.  (`TwoGate.minLen_le_one_arc` for a plan rather than a
minimum length, so that no shortestness is needed.) -/
theorem length_le_of_cheap_arc {n : ℕ} {π : List (Action (Fin n))} (l : List ℕ) (m : ℕ)
    (hL : l.length = n) (hsum : l.sum = π.length) (hhead : l.head? = some m) (hm : m ≤ 2)
    (hstep : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l = s ++ a :: b :: t → b ≤ a + 1) :
    π.length ≤ n * (n + 3) / 2 := by
  have b := M3TG.sum_two_mul_le_head l m hhead hstep
  rw [hL] at b
  have e1 : 2 * (n * m) ≤ 2 * (n * 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n hm)
  have key : 2 * π.length ≤ n * (n + 3) := by rw [← hsum]; nlinarith [b, e1]
  have h2 : π.length * 2 ≤ n * (n + 3) := by rw [Nat.mul_comm]; exact key
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2

/-- **The class bound, plan level.**  Every valid no-op-free plan of a single-source arc task
with a cheap arc head has length at most `n(n+3)/2` — no `minLen`, no shortestness. -/
theorem length_le_of_srcMap_arc {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hfun : ∀ v : Fin n, FunSrc T (g v) v) (hs : ∀ v : Fin n, g v ≠ v)
    {π : List (Action (Fin n))} (hvalid : T.Valid T.init π) (hnoop : NoOpFree T.init π)
    (vs : List (Fin n)) (hnd : vs.Nodup) (hcard : vs.length = n)
    (harc : ∀ (p : List (Fin n)) (x y : Fin n) (q : List (Fin n)), vs = p ++ x :: y :: q → g y = x)
    (x₀ : Fin n) (hhead : vs.head? = some x₀) (hcheap : wcnt π x₀ ≤ 2) :
    π.length ≤ n * (n + 3) / 2 := by
  have hstep := step_of_arc_lip hsrc hfun hs hvalid hnoop vs harc
  have hL : (vs.map (fun v => wcnt π v)).length = n := by rw [List.length_map, hcard]
  have hsum : (vs.map (fun v => wcnt π v)).sum = π.length := sum_map_wcnt_of_nodup vs hnd hcard
  have hhead' : (vs.map (fun v => wcnt π v)).head? = some (wcnt π x₀) := by
    rw [List.head?_map, hhead]; rfl
  exact length_le_of_cheap_arc (vs.map (fun v => wcnt π v)) (wcnt π x₀) hL hsum hhead' hcheap hstep


/-! ### The witnesses: neither `FunSrc` nor `SrcAt` can be dropped -/

/-- The write counts of the two-gate extremal track's certified shortest plan `Sharp6.plan`:
the whole extremal profile `(2, 2, 6, 5, 4, 3)`, which sums to `22 = minLen`. -/
theorem sharp6_counts :
    wcnt M3TG.Sharp6.plan 0 = 2 ∧ wcnt M3TG.Sharp6.plan 1 = 2 ∧
      wcnt M3TG.Sharp6.plan 2 = 6 ∧ wcnt M3TG.Sharp6.plan 3 = 5 ∧
      wcnt M3TG.Sharp6.plan 4 = 4 ∧ wcnt M3TG.Sharp6.plan 5 = 3 := by decide

/-- **`FunSrc` cannot be dropped.**  The two-gate track `M3TG.Sharp6.T` is a closed track
(`minLen = 22`, `Sharp6.T_minLen`), so `SrcAt` and `TgtAt` hold at every edge; at edge `1` it is
NOT functional (`Sharp6.not_functional_one`) and the certified shortest plan violates the reverse
half by `3`: `wcnt plan 2 = 6 > wcnt plan 1 + 1 = 3`. -/
theorem sharp6_funSrc_needed :
    ∃ (T : Task (Fin 6)) (π : List (Action (Fin 6))),
      M8Ring.ClosedTrack T ∧ T.Solves π ∧ π.length = Witness.minLen T ∧
      SrcAt T 1 2 ∧ TgtAt T 1 2 ∧ ¬ FunSrc T 1 2 ∧ ¬ (wcnt π 2 ≤ wcnt π 1 + 1) := by
  refine ⟨M3TG.Sharp6.T, M3TG.Sharp6.plan, M3TG.Sharp6.closedTrack_T,
    M3TG.Sharp6.plan_solves, ?_, ?_, ?_, ?_, ?_⟩
  · rw [M3TG.Sharp6.plan_len, M3TG.Sharp6.T_minLen]
  · have h := srcAt_closedTrack M3TG.Sharp6.closedTrack_T (1 : Fin 6)
    rwa [show M7Profile.succ (1 : Fin 6) = 2 from by decide] at h
  · have h := tgtAt_closedTrack M3TG.Sharp6.closedTrack_T (1 : Fin 6)
    rwa [show M7Profile.succ (1 : Fin 6) = 2 from by decide] at h
  · have hiff := functional_iff_funSrc M3TG.Sharp6.closedTrack_T (1 : Fin 6)
    rw [show M7Profile.succ (1 : Fin 6) = 2 from by decide] at hiff
    exact fun hf => M3TG.Sharp6.not_functional_one (hiff.mpr hf)
  · intro hcon
    obtain ⟨-, h1, h2, -, -, -⟩ := sharp6_counts
    omega

/-- The two-goal family at `n = 5` (the record's calibration family, `minLen = 15 = tri 5`). -/
def T5 : Task (Fin 5) := TwoGoalAll.T (n := 5) (by omega)

/-- The family's own certified solving plan. -/
def P5 : List (Action (Fin 5)) := TwoGoalAll.plan (n := 5) (by omega)

theorem P5_len : P5.length = 15 := by decide

theorem T5_minLen : Witness.minLen T5 = 15 := by
  have h := M2B.two_goal_law (n := 5) (by omega) (by omega)
  norm_num at h
  simpa [T5] using h

theorem P5_solves : T5.Solves P5 := TwoGoalAll.plan_solves (n := 5) (by omega)

theorem P5_shortest : P5.length = Witness.minLen T5 := by rw [P5_len, T5_minLen]

theorem T5_counts : wcnt P5 0 = 2 ∧ wcnt P5 1 = 4 := by decide

/-- **`SrcAt` cannot be dropped.**  In the two-goal family at `n = 5`, `FunSrc T 0 1` holds
(vacuously: exactly one action reads `x 0` and writes `x 1`), `SrcAt T 0 1` fails because `x 1`
has three sources, and the family's certified shortest plan violates the reverse half by `2`:
`wcnt π 1 = 4 > wcnt π 0 + 1 = 3`.  So functionality is not the content of the law — the second
source is. -/
theorem tn5_srcAt_needed :
    ∃ (π : List (Action (Fin 5))),
      T5.Solves π ∧ π.length = Witness.minLen T5 ∧
      FunSrc T5 0 1 ∧ ¬ SrcAt T5 0 1 ∧ ¬ (wcnt π 1 ≤ wcnt π 0 + 1) := by
  refine ⟨P5, P5_solves, P5_shortest, ?_, ?_, ?_⟩
  · unfold FunSrc; decide
  · unfold SrcAt; decide
  · have h := T5_counts
    omega

/-- **The census of `SrcAt` on the calibration family at `n = 5`.**  Of the ten edges of `D`,
`SrcAt` holds at exactly one — the edge into `x 4`, the family's unipolar variable — and fails at
the other nine.  So the general law is unavailable at all but one edge of the record's
calibration family, which is why the certified failures below are not an accident of one edge. -/
def badEdge (a b : Fin 5) : Prop := ¬ SrcAt T5 a b

theorem tn5_srcAt_census :
    badEdge 1 0 ∧ badEdge 0 1 ∧ badEdge 2 1 ∧ badEdge 4 1 ∧
      badEdge 0 2 ∧ badEdge 1 2 ∧ badEdge 3 2 ∧ badEdge 2 3 ∧
      badEdge 4 3 ∧ SrcAt T5 3 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | (unfold badEdge SrcAt; decide) | (unfold SrcAt; decide))

/-- In the two-goal family at `n = 5` the reverse half HOLDS at the edge `3 → 4` — the only edge
whose target is single-sourced (`x 4` is written only by `up 3`, the record's unipolar variable
`T_unipolar_last`) — with slack: `wcnt π 4 = 1 ≤ wcnt π 3 + 1`.  So the failure at `0 → 1` is
located exactly at the multi-source target, not spread over the task. -/
theorem tn5_last_edge_ok :
    SrcAt T5 3 4 ∧ wcnt P5 4 = 1 ∧ wcnt P5 3 = 3 ∧ wcnt P5 4 ≤ wcnt P5 3 + 1 := by
  have h1 : wcnt P5 4 = 1 := by decide
  have h2 : wcnt P5 3 = 3 := by decide
  exact ⟨by unfold SrcAt; decide, h1, h2, by omega⟩

/-- The same failure recurs along the family (computation at `n = 6, 7`, not an all-`n` law):
the certified shortest plan of `TwoGoalAll.T n` satisfies `wcnt · 1 = wcnt · 0 + 2`. -/
theorem tn_family_gap :
    (wcnt (TwoGoalAll.plan (n := 6) (by omega)) 0 = 2 ∧
        wcnt (TwoGoalAll.plan (n := 6) (by omega)) 1 = 4) ∧
      (wcnt (TwoGoalAll.plan (n := 7) (by omega)) 0 = 2 ∧
        wcnt (TwoGoalAll.plan (n := 7) (by omega)) 1 = 4) ∧
      (wcnt (TwoGoalAll.plan (n := 8) (by omega)) 0 = 2 ∧
        wcnt (TwoGoalAll.plan (n := 8) (by omega)) 1 = 4) ∧
      (wcnt (TwoGoalAll.plan (n := 9) (by omega)) 0 = 2 ∧
        wcnt (TwoGoalAll.plan (n := 9) (by omega)) 1 = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end M4Lip
end Strips11

#print axioms Strips11.M4Lip.wcnt_le_of_srcAt_funSrc
#print axioms Strips11.M4Lip.wcnt_le_of_tgtAt
#print axioms Strips11.M4Lip.lip_at_edge
#print axioms Strips11.M4Lip.wcnt_le_source_of_fun
#print axioms Strips11.M4Lip.wcnt_le_iterate
#print axioms Strips11.M4Lip.minLen_le_of_srcMap_arc
#print axioms Strips11.M4Lip.length_le_of_cheap_arc
#print axioms Strips11.M4Lip.length_le_of_srcMap_arc
#print axioms Strips11.M4Lip.tn5_last_edge_ok
#print axioms Strips11.M4Lip.tn5_srcAt_census
#print axioms Strips11.M4Lip.two_gate_recovered
#print axioms Strips11.M4Lip.sharp6_funSrc_needed
#print axioms Strips11.M4Lip.tn5_srcAt_needed
#print axioms Strips11.M4Lip.tn_family_gap
#print axioms Strips11.M4Lip.sharp6_counts
#print axioms Strips11.M4Lip.step_of_arc_lip
#print axioms Strips11.M4Lip.functional_iff_funSrc
