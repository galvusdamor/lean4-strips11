/-
  **A WHOLE-CLASS `ClosedTrack` BOUND FOR THE SINGLE-EFFECT LICENCES**
  (swarm smw9eov01, member m1, direction d1: the last-write order.)

  THE RESULT.  Let `T` be a solvable closed track on `Fin n` (`n >= 2`) in which some position
  `v` has a *single-effect* licence: every action of `T` that writes `v` writes the same value
  `c`.  Then

      `minLen_le_sq : Witness.minLen T <= n * n`.

  Combined with `M7Profile.length_le_of_wcnt_le` this is the `c = 1` instance of the
  `ChainProfile` reduction: such a position is written **at most once** in any no-op-free plan,
  hence at most once in the shortest no-op-free chain plan, hence `n*(1 + n - 1) = n^2`.

  WHY IT IS TRUE, in one line.  After a write of `v` the state holds `c` at `v`, every write of
  `v` sets it to `c`, and no other write touches `v`; so a second write of `v` has its effect
  already true, which a no-op-free plan forbids.

  WHERE THIS SITS.  The 15 possible 4-bit "licences" `F_v` of a closed-track position (the set of
  pairs `(x (v-1), x v)` at which writing `v` is enabled) split as

    * `F_v` a singleton, or `F_v = {(0,0),(1,0)}` (mask 5) / `{(0,1),(1,1)}` (mask 10) -- ALL
      actions writing `v` have the same effect value: **this file**, `wcnt <= 1`;
    * `F_v = {(0,1),(1,0)}` (copy) or `{(0,0),(1,1)}` (flip) -- the two *bijective transports*;
    * `F_v` contains both `(b,0)` and `(b,1)` for some `b` -- a *gate*.

  The extremal cyclic families `M7Ring.ringT` and `M12Flip.flipT` have NO single-effect position
  (positions `1..n-1` are copies or flips, position `0` is a gate), so this theorem does **not**
  cover them; `Strips11M1/Exclusions.lean` proves that machine-checkably
  (`ringT_not_class`, `flipT_not_class`).  This theorem is therefore the `c = 1` half of the
  classification, and it is not vacuous: `F_v` a singleton is the licence of the position of a
  closed track whose only action writing `v` is `(v-1, b) -> (v, c)`, e.g. it is the licence of a
  position carrying exactly one of the four pairs, which is what any licence with an
  incompletely available edge has.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainProfile
import Strips11.Reloc

set_option maxHeartbeats 1000000

namespace Strips11

namespace M1C2

open M8Ring

variable {n : ℕ}

/-! ### A no-op-free plan writes a single-effect position at most once -/

/-- Re-association used to read a plan as `(π₁ ++ a :: ρ) ++ b :: π₃`. -/
theorem append_cons_append (π₁ ρ π₃ : List (Action (Fin n))) (a b : Action (Fin n)) :
    π₁ ++ a :: (ρ ++ b :: π₃) = (π₁ ++ a :: ρ) ++ b :: π₃ := by
  simp

/-- **The single-effect lemma.**  If every step of a plan that writes `v` writes the same value
`c`, and the plan is free of no-op steps, then `v` is written at most once.

Proof: two writes `a` and `b` of `v` with only non-`v`-writing steps between them would leave the
value `c` at `v` just before `b`, so `b`'s effect already holds -- a no-op. -/
theorem wcnt_le_one_of_noOpFree {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    {c : Bool} (hnoop : NoOpFree s π)
    (hconst : ∀ a ∈ π, a.eff.var = v → a.eff.val = c) :
    (π.filter (writesB v)).length ≤ 1 := by
  by_contra hlt
  push Not at hlt
  -- split the `v`-writing steps: the second one is a no-op
  have h2 : ∃ (a b : Action (Fin n)) (L'' : List (Action (Fin n))),
      π.filter (writesB v) = a :: b :: L'' := by
    rcases hf : π.filter (writesB v) with _ | ⟨a, rest⟩
    · rw [hf] at hlt; simp at hlt
    · cases rest with
      | nil => rw [hf] at hlt; simp at hlt
      | cons b L'' => exact ⟨a, b, L'', rfl⟩
  obtain ⟨a, b, L'', hf⟩ := h2
  have hfa : a ∈ π.filter (writesB v) := by simp [hf]
  have hfb : b ∈ π.filter (writesB v) := by simp [hf]
  have haw : writesB v a = true := (List.mem_filter.mp hfa).2
  have hbw : writesB v b = true := (List.mem_filter.mp hfb).2
  have haπ : a ∈ π := (List.mem_filter.mp hfa).1
  have hbπ : b ∈ π := (List.mem_filter.mp hfb).1
  have hav : a.eff.var = v := writesB_eq.mp haw
  have hbv : b.eff.var = v := writesB_eq.mp hbw
  have hav' : a.eff.val = c := hconst a haπ hav
  have hbv' : b.eff.val = c := hconst b hbπ hbv
  -- the decomposition `π = (π₁ ++ a :: ρ) ++ b :: π₃` with `π₁`, `ρ` never writing `v`
  obtain ⟨π₁, π₂, hπ, h1f, h2f⟩ :=
    filter_eq_append_cons (p := writesB v) (L₁ := []) (b := a) (L₂ := b :: L'') (by simpa using hf)
  obtain ⟨ρ, π₃, hπ₂, h3f, _⟩ :=
    filter_eq_append_cons (p := writesB v) (L₁ := []) (b := b) (L₂ := L'') h2f
  have hnowrite : ∀ x ∈ ρ, x.eff.var ≠ v := by
    intro x hx hxv
    have hfalse := (List.filter_eq_nil_iff.mp h3f) x hx
    have htrue : writesB v x = true := writesB_eq.mpr hxv
    rw [htrue] at hfalse
    exact hfalse rfl
  -- the value at `v` just before `b` is `c`
  have hval : run s (π₁ ++ a :: ρ) v = c := by
    rw [run_append]
    show run (step (run s π₁) a) ρ v = c
    rw [run_apply_of_no_write (v := v) (s := step (run s π₁) a) (π := ρ) hnowrite]
    show ((run s π₁).set a.eff) v = c
    rw [← hav, State.set_same, hav']
  -- hence `b` is a no-op
  have hdec : π = (π₁ ++ a :: ρ) ++ b :: π₃ := by
    rw [hπ, hπ₂]
    exact append_cons_append π₁ ρ π₃ a b
  have hno := hnoop (π₁ ++ a :: ρ) π₃ b hdec
  apply hno
  show run s (π₁ ++ a :: ρ) b.eff.var = b.eff.val
  rw [hbv, hbv']
  exact hval

/-! ### The shortest plan, no-op-free, with the profile chain -/

/-- **A shortest plan that is no-op-free and satisfies the profile chain.**  Same proof as
`M7Profile.exists_shortest_chain`, keeping the `NoOpFree` field. -/
theorem exists_shortest_chain_noop (hn : 2 ≤ n) {T : Task (Fin n)} (hT : ClosedTrack T)
    (hsol : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      NoOpFree T.init π ∧ ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1 := by
  classical
  obtain ⟨π₀, hsol₀, hlen₀⟩ := Witness.minLen_spec hsol
  obtain ⟨π, hsolπ, hR, hmin, hnoop⟩ :=
    exists_min_noOpFree T (relocCount π₀) ⟨π₀, hsol₀, le_rfl⟩
  have hlen : π.length = Witness.minLen T := by
    refine le_antisymm ?_ (Witness.minLen_le hsolπ)
    rw [← hlen₀]
    exact hmin π₀ hsol₀ le_rfl
  refine ⟨π, hsolπ, hlen, hnoop, fun u => ?_⟩
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => Elim.mem_acts_of_valid hsolπ.1 a ha
  have hbal := writes_le_reloc_read hsolπ hR hmin hnoop u
  have hconv : (π.filter (relocReadB u)).length = M7Profile.wcnt π (M7Profile.succ u) := by
    unfold M7Profile.wcnt
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_congr ?_
    intro a ha
    have ha' := hmem a ha
    have hiff := M7Profile.pre_eq_iff_eff_eq_succ hT ha' (u := u)
    rw [relocReadB_eq, writesB_eq]
    constructor
    · rintro ⟨h1, -⟩
      exact hiff.mp h1
    · intro h
      exact ⟨hiff.mpr h, fun hh => M7Profile.succ_ne hn u (h.symm.trans hh)⟩
  rw [hconv] at hbal
  exact hbal

/-! ### The class bound -/

/-- **`minLen T <= n^2` for a closed track with a single-effect position.** -/
theorem minLen_le_sq_of_constEffect (hn : 2 ≤ n) {T : Task (Fin n)} (hT : ClosedTrack T)
    (hsol : T.Solvable) {v : Fin n} {c : Bool}
    (hc : ∀ a ∈ T.acts, a.eff.var = v → a.eff.val = c) :
    Witness.minLen T ≤ n * n := by
  obtain ⟨π, hsolπ, hlen, hnoop, hchain⟩ := exists_shortest_chain_noop hn hT hsol
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => Elim.mem_acts_of_valid hsolπ.1 a ha
  have h1 : M7Profile.wcnt π v ≤ 1 := by
    have := wcnt_le_one_of_noOpFree (s := T.init) hnoop
      (c := c) (fun a ha hae => hc a (hmem a ha) hae)
    simpa [M7Profile.wcnt, List.countP_eq_length_filter] using this
  have h2 : π.length ≤ n * (1 + (n - 1)) :=
    M7Profile.length_le_of_wcnt_le hn hchain 1 v h1
  have h3 : n * (1 + (n - 1)) = n * n := by
    have : 1 ≤ n := by omega
    rw [Nat.add_sub_cancel' this]
  rw [← hlen]
  omega

/-- **The class-bound form**: for a closed track with a single-effect position, some shortest
plan has length at most `n^2`, i.e. the whole class has `minLen <= n^2`. -/
theorem exists_plan_le_sq_of_constEffect (hn : 2 ≤ n) {T : Task (Fin n)} (hT : ClosedTrack T)
    (hsol : T.Solvable) {v : Fin n} {c : Bool}
    (hc : ∀ a ∈ T.acts, a.eff.var = v → a.eff.val = c) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      π.length ≤ n * n := by
  obtain ⟨π, hsolπ, hlen, -⟩ := exists_shortest_chain_noop hn hT hsol
  refine ⟨π, hsolπ, hlen, ?_⟩
  rw [hlen]
  exact minLen_le_sq_of_constEffect hn hT hsol hc

end M1C2

end Strips11

#print axioms Strips11.M1C2.wcnt_le_one_of_noOpFree
#print axioms Strips11.M1C2.exists_shortest_chain_noop
#print axioms Strips11.M1C2.minLen_le_sq_of_constEffect
#print axioms Strips11.M1C2.exists_plan_le_sq_of_constEffect
