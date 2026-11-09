/-
  **THE GATING LEMMA: a gating edge's read position is written at most twice.**

  The licence trichotomy of addendum 252 splits the edges of a closed track by the set of
  `(pre.val, eff.val)` pairs they carry.  Three of the four cases were recorded as proved:
  a single-effect edge gives `wcnt v <= 1` (`SingleEffect.wcnt_le_one_of_noOpFree`), a
  single-pre edge gives `wcnt v <= 2` (`GuardDet.writes_card_le_two`), and a **gating** edge
  was recorded as giving `wcnt u <= 2` by "deletion with replacement" -- in addendum 255, on
  paper, never in Lean.  This file formalises that lemma.

  THE ARGUMENT.  Let the edge reading `u` carry both `(u,b) -> (succ u,0)` and
  `(u,b) -> (succ u,1)`, and let `π` be a no-op-free shortest plan.  Take a write `a` of `u`
  to `!b` that is followed later by another write `c` of `u`, with no write of `u` in between
  (call that stretch `σ`).  Deleting `a` leaves `u` at `b` instead of `!b` throughout `σ`, so
  the steps of `σ` that READ `u` -- and only those; on a closed track a step reading `u` writes
  `succ u != u` (`M7Profile.pre_eq_iff_eff_eq_succ`) -- are re-served by the GATING partner,
  which reads `u` at `b` and writes the same value.  Nothing else in `σ` is touched, `c` does
  not read `u` (it writes it), and the final state is unchanged, so the plan was not shortest.
  Hence a write of `u` to `!b` is always the LAST write of `u`.  Consecutive writes of `u`
  alternate in value (`DetEffect.val_ne_of_block`), so three writes would contain a non-last
  write to `!b` among the first two -- impossible.  Therefore `wcnt π u <= 2`.

  WHAT IT BUYS.  `wcnt_le_two_of_gating` is `c2` at a gating position, and since a gating
  position exists in every closed track that is not all-functional, it covers everything
  except the all-bijective (toggle) case: `minLen_le_mul_of_gating` is the resulting
  whole-class bound `minLen <= n * (n + 1)` for a closed track with a gating edge.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.TwoGate
import Strips11.GuardDet
import Strips11.SingleEffect

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3Arc

open M7Profile M8Ring Witness

variable {n : ℕ}

/-! ### Gating edges and the replacement map -/

/-- **A gating edge at `u` with guard value `b`**: the edge carries both effects from `b`. -/
def Gating (T : Task (Fin n)) (u : Fin n) (b : Bool) : Prop :=
  (⟨⟨u, b⟩, ⟨succ u, false⟩⟩ : Action (Fin n)) ∈ T.acts ∧
    (⟨⟨u, b⟩, ⟨succ u, true⟩⟩ : Action (Fin n)) ∈ T.acts

/-- **The replacement map**: a step that reads `u` is replaced by the gating action reading `u`
at `b` with the same effect; any other step is left alone. -/
def reserv (u : Fin n) (b : Bool) (z : Action (Fin n)) : Action (Fin n) :=
  if z.pre.var = u then ⟨⟨u, b⟩, z.eff⟩ else z

theorem reserv_of_eq {u : Fin n} {b : Bool} {z : Action (Fin n)} (h : z.pre.var = u) :
    reserv u b z = ⟨⟨u, b⟩, z.eff⟩ := if_pos h

theorem reserv_of_ne {u : Fin n} {b : Bool} {z : Action (Fin n)} (h : z.pre.var ≠ u) :
    reserv u b z = z := if_neg h

/-- The replacement keeps the effect. -/
theorem reserv_eff {u : Fin n} {b : Bool} {z : Action (Fin n)} :
    (reserv u b z).eff = z.eff := by
  by_cases h : z.pre.var = u
  · rw [reserv_of_eq h]
  · rw [reserv_of_ne h]

theorem reserv_idem {u : Fin n} {b : Bool} {z : Action (Fin n)} :
    reserv u b (reserv u b z) = reserv u b z := by
  by_cases h : z.pre.var = u
  · rw [reserv_of_eq h, reserv_of_eq (u := u) (b := b) (z := ⟨⟨u, b⟩, z.eff⟩) rfl]
  · rw [reserv_of_ne h, reserv_of_ne h]

/-- **The replacement keeps the action in the task.** -/
theorem reserv_mem {T : Task (Fin n)} (hT : ClosedTrack T) {u : Fin n} {b : Bool}
    (hgate : Gating T u b) {z : Action (Fin n)} (hz : z ∈ T.acts) :
    reserv u b z ∈ T.acts := by
  by_cases h : z.pre.var = u
  · obtain ⟨⟨ev, eb⟩, ⟨wv, wb⟩⟩ := z
    have hu : ev = u := h
    have h2 : wv = succ u := by
      have h1 : succ ev = wv := succ_pre hT hz
      rw [hu] at h1
      exact h1.symm
    subst h2
    rw [reserv_of_eq h]
    cases wb
    · exact hgate.1
    · exact hgate.2
  · rw [reserv_of_ne h]
    exact hz

/-! ### Re-serving a stretch that does not write `u` -/

/-- **THE RE-SERVING LEMMA.**  Let `s` hold `b` at `u` and `t` hold `!b` there, the two states
agreeing elsewhere, and let `σ` be a valid stretch of actions of the task that never writes `u`.
Then `σ` with every `u`-reading step replaced by the gating partner is valid from `s`, and its
result agrees with the result of `σ` from `t` off `u`. -/
theorem reserv_valid {T : Task (Fin n)} (hT : ClosedTrack T) {u : Fin n} {b : Bool}
    (hgate : Gating T u b) :
    ∀ (σ : List (Action (Fin n))), (∀ z ∈ σ, z.eff.var ≠ u) →
      ∀ (s t : State (Fin n)), AgreeOff u s t → s u = b → t u = !b → T.Valid t σ →
        T.Valid s (σ.map (reserv u b)) ∧
          AgreeOff u (run s (σ.map (reserv u b))) (run t σ) := by
  intro σ
  induction σ with
  | nil => intro _ s t hag _ _ _; exact ⟨trivial, hag⟩
  | cons z rest ih =>
      intro hW s t hag hsu htu hV
      obtain ⟨hzT, hzpre, hV'⟩ := hV
      have hW' : ∀ y ∈ rest, y.eff.var ≠ u := fun y hy => hW y (List.mem_cons_of_mem _ hy)
      have hzeff : z.eff.var ≠ u := hW z (by simp)
      have hpre : s.Sat (reserv u b z).pre := by
        by_cases hzu : z.pre.var = u
        · rw [reserv_of_eq hzu]
          exact hsu
        · rw [reserv_of_ne hzu]
          show s z.pre.var = z.pre.val
          rw [hag z.pre.var hzu]
          exact hzpre
      have hstep : AgreeOff u (step s (reserv u b z)) (step t z) := by
        intro w hw
        show (s.set (reserv u b z).eff) w = (t.set z.eff) w
        rw [reserv_eff]
        by_cases hw' : w = z.eff.var
        · rw [hw', State.set_same, State.set_same]
        · rw [State.set_other _ _ hw', State.set_other _ _ hw']
          exact hag w hw
      have hsu' : (step s (reserv u b z)) u = b := by
        show (s.set (reserv u b z).eff) u = b
        rw [reserv_eff, State.set_other _ _ (Ne.symm hzeff)]
        exact hsu
      have htu' : (step t z) u = !b := by
        show (t.set z.eff) u = !b
        rw [State.set_other _ _ (Ne.symm hzeff)]
        exact htu
      obtain ⟨hval, hagr⟩ :=
        ih hW' (step s (reserv u b z)) (step t z) hstep hsu' htu' hV'
      exact ⟨⟨reserv_mem hT hgate hzT, hpre, hval⟩, hagr⟩

/-! ### The block lemma: a non-last write to `!b` is deletable -/

/-- Splitting a run at a triple `a`, `c`. -/
theorem run_gate_left (s : State (Fin n)) (π₁ σ π₂ : List (Action (Fin n))) (a c : Action (Fin n)) :
    run s (π₁ ++ (a :: (σ ++ (c :: π₂)))) = run (step (run (step (run s π₁) a) σ) c) π₂ := by
  rw [Bounds.run_append]
  show run (step (run s π₁) a) (σ ++ (c :: π₂)) = _
  rw [run_append]
  rfl

/-- Splitting a run at a replaced stretch. -/
theorem run_gate_right (s : State (Fin n)) (π₁ σ π₂ : List (Action (Fin n))) (c : Action (Fin n))
    (f : Action (Fin n) → Action (Fin n)) :
    run s (π₁ ++ (σ.map f ++ (c :: π₂))) = run (step (run (run s π₁) (σ.map f)) c) π₂ := by
  rw [Bounds.run_append, run_append]
  rfl

/-- **THE GATING BLOCK.**  In a plan shortest among the plans solving `T`, a write `a` of `u` to
`!b` cannot be followed by another write `c` of `u` with no write of `u` in between. -/
theorem no_block_of_gate {T : Task (Fin n)} (hT : ClosedTrack T) (hn : 2 ≤ n)
    {u : Fin n} {b : Bool} (hgate : Gating T u b)
    {π : List (Action (Fin n))} (hsol : T.Solves π)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π)
    {π₁ σ π₂ : List (Action (Fin n))} {a c : Action (Fin n)}
    (hdec : π = π₁ ++ (a :: (σ ++ (c :: π₂))))
    (haW : a.eff.var = u) (hcW : c.eff.var = u) (hσW : ∀ z ∈ σ, z.eff.var ≠ u)
    (hav : a.eff.val = !b) : False := by
  classical
  have hval : T.Valid T.init (π₁ ++ (a :: (σ ++ (c :: π₂)))) := by rw [← hdec]; exact hsol.1
  obtain ⟨hval1, hval2⟩ :=
    (Bounds.valid_append T T.init π₁ (a :: (σ ++ (c :: π₂)))).1 hval
  obtain ⟨hamem, hapre, hval3⟩ := hval2
  obtain ⟨hvalσ, hvalc⟩ :=
    (Bounds.valid_append T (step (run T.init π₁) a) σ (c :: π₂)).1 hval3
  obtain ⟨hcmem, hcpre, hvalπ₂⟩ := hvalc
  -- the value at `u` before the deleted write is `b`
  have hs0 : (run T.init π₁) u = b := by
    have hnoopA : ¬ (run T.init π₁).Sat a.eff := hnoop π₁ (σ ++ (c :: π₂)) a hdec
    have h1 : (run T.init π₁) u ≠ !b := by
      intro hh
      exact hnoopA (by show (run T.init π₁) a.eff.var = a.eff.val; rw [haW, hav]; exact hh)
    revert h1
    cases h : (run T.init π₁) u <;> cases hb : b <;> simp_all
  have hs1 : (step (run T.init π₁) a) u = !b := by
    show ((run T.init π₁).set a.eff) u = !b
    rw [← haW, State.set_same, hav]
  -- re-serve the reads of `u` in the stretch
  have hAgree0 : AgreeOff u (run T.init π₁) (step (run T.init π₁) a) :=
    agreeOff_self_step u (run T.init π₁) haW
  obtain ⟨hvalσ', hAgree⟩ := reserv_valid hT hgate σ hσW (run T.init π₁)
    (step (run T.init π₁) a) hAgree0 hs0 hs1 hvalσ
  -- `c` does not read `u`
  have hcpre_ne : c.pre.var ≠ u := by
    intro hh
    have h1 : succ c.pre.var = succ u := by rw [hh]
    rw [succ_pre hT hcmem, hcW] at h1
    exact succ_ne hn u h1.symm
  have hprec : (run (run T.init π₁) (σ.map (reserv u b))).Sat c.pre := by
    have h1 : (run (step (run T.init π₁) a) σ).Sat c.pre := hcpre
    show (run (run T.init π₁) (σ.map (reserv u b))) c.pre.var = c.pre.val
    rw [hAgree c.pre.var hcpre_ne]
    exact h1
  -- the states after `c` coincide
  have hstepEq : step (run (run T.init π₁) (σ.map (reserv u b))) c
      = step (run (step (run T.init π₁) a) σ) c := by
    funext w
    show ((run (run T.init π₁) (σ.map (reserv u b))).set c.eff) w
      = ((run (step (run T.init π₁) a) σ).set c.eff) w
    by_cases hw : w = c.eff.var
    · rw [hw, State.set_same, State.set_same]
    · rw [State.set_other _ _ hw, State.set_other _ _ hw]
      exact hAgree w (by rw [← hcW]; exact hw)
  -- the shortened plan
  have hvalidNew : T.Valid (run T.init π₁) (σ.map (reserv u b) ++ c :: π₂) :=
    (Bounds.valid_append T (run T.init π₁) (σ.map (reserv u b)) (c :: π₂)).2
      ⟨hvalσ', hcmem, hprec, by rw [hstepEq]; exact hvalπ₂⟩
  have hvalidAll : T.Valid T.init (π₁ ++ (σ.map (reserv u b) ++ (c :: π₂))) :=
    (Bounds.valid_append T T.init π₁ (σ.map (reserv u b) ++ (c :: π₂))).2
      ⟨hval1, hvalidNew⟩
  have hrunEq : run T.init (π₁ ++ (a :: (σ ++ (c :: π₂))))
      = run T.init (π₁ ++ (σ.map (reserv u b) ++ (c :: π₂))) := by
    rw [run_gate_left T.init π₁ σ π₂ a c, run_gate_right T.init π₁ σ π₂ c (reserv u b),
      hstepEq]
  have hsol' : T.Solves (π₁ ++ (σ.map (reserv u b) ++ (c :: π₂))) := by
    refine ⟨hvalidAll, ?_⟩
    intro l hl
    rw [← hrunEq, ← hdec]
    exact hsol.2 l hl
  have hlen : (π₁ ++ (σ.map (reserv u b) ++ (c :: π₂))).length < π.length := by
    rw [hdec]
    simp only [List.length_append, List.length_cons, List.length_map]
    omega
  have := hmin _ hsol'
  omega

/-! ### At most two writes at a gating position -/

/-- **THE GATING LEMMA.**  On a closed track with `n >= 2`, a position whose edge is gating is
written at most twice in a shortest plan. -/
theorem wcnt_le_two_of_gating {T : Task (Fin n)} (hT : ClosedTrack T) (hn : 2 ≤ n)
    {u : Fin n} {b : Bool} (hgate : Gating T u b)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wcnt π u ≤ 2 := by
  classical
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → π.length ≤ π'.length := by
    intro π' hπ'
    rw [hlen]
    exact Witness.minLen_le hπ'
  by_contra hcon
  push_neg at hcon
  -- three writes of `u`, split as `a`, `c`, `d`
  obtain ⟨a, c, d, L₂, hf⟩ := GuardDet.exists_three_cons hcon
  obtain ⟨π₁, ρ, hπ, -, h2f⟩ :=
    filter_eq_append_cons (p := writesB u) (L₁ := []) hf
  obtain ⟨σ₁, ρ', hρ, hσ₁, h3f⟩ :=
    filter_eq_append_cons (p := writesB u) (L₁ := []) h2f
  obtain ⟨σ₂, π₂, hρ', hσ₂, -⟩ :=
    filter_eq_append_cons (p := writesB u) (L₁ := []) h3f
  -- no writes of `u` in `σ₁`, `σ₂`
  have hσ₁W : ∀ z ∈ σ₁, z.eff.var ≠ u := by
    intro z hz hzu
    have hmem : z ∈ σ₁.filter (writesB u) := List.mem_filter.mpr ⟨hz, writesB_eq.mpr hzu⟩
    rw [hσ₁] at hmem
    exact List.not_mem_nil hmem
  have hσ₂W : ∀ z ∈ σ₂, z.eff.var ≠ u := by
    intro z hz hzu
    have hmem : z ∈ σ₂.filter (writesB u) := List.mem_filter.mpr ⟨hz, writesB_eq.mpr hzu⟩
    rw [hσ₂] at hmem
    exact List.not_mem_nil hmem
  -- all three write `u`
  have haW : a.eff.var = u := by
    have hmem : a ∈ π.filter (writesB u) := by rw [hf]; simp
    exact writesB_eq.mp (List.mem_filter.mp hmem).2
  have hcW : c.eff.var = u := by
    have hmem : c ∈ π.filter (writesB u) := by rw [hf]; simp
    exact writesB_eq.mp (List.mem_filter.mp hmem).2
  have hdW : d.eff.var = u := by
    have hmem : d ∈ π.filter (writesB u) := by rw [hf]; simp
    exact writesB_eq.mp (List.mem_filter.mp hmem).2
  -- the decomposition
  have hdec : π = π₁ ++ (a :: (σ₁ ++ (c :: (σ₂ ++ (d :: π₂))))) := by
    rw [hπ, hρ, hρ']
  have hdecA : π = (π₁ ++ (a :: σ₁)) ++ (c :: (σ₂ ++ (d :: π₂))) := by
    rw [hdec]
    simp only [List.append_assoc, List.cons_append]
  -- consecutive writes alternate, so `a` and `c` differ
  have hne_ac : a.eff.val ≠ c.eff.val := by
    refine DetEffect.val_ne_of_block hnoop hdecA (by rw [haW, hcW]) ?_
    intro z hz
    rw [hcW]
    exact hσ₁W z hz
  by_cases ha : a.eff.val = !b
  · exact no_block_of_gate hT hn hgate hsol hmin hnoop
      (π₁ := π₁) (σ := σ₁) (π₂ := σ₂ ++ (d :: π₂)) (a := a) (c := c)
      hdec haW hcW hσ₁W ha
  · -- then `c` writes `!b`, and `c` is not the last write of `u`
    have ha' : a.eff.val = b := by
      revert ha
      cases a.eff.val <;> cases b <;> simp
    have hc' : c.eff.val = !b := by
      have hbc : b ≠ c.eff.val := by
        intro hh
        exact hne_ac (by rw [ha', hh])
      revert hbc
      cases c.eff.val <;> cases b <;> simp
    exact no_block_of_gate hT hn hgate hsol hmin hnoop
      (π₁ := π₁ ++ a :: σ₁) (σ := σ₂) (π₂ := π₂) (a := c) (c := d)
      hdecA hcW hdW hσ₂W hc'

/-! ### `c2` for every closed track with a gating edge -/

/-- **`c2` at a gating position, in the `ChainProfile` form.** -/
theorem minLen_le_mul_of_gating {T : Task (Fin n)} (hT : ClosedTrack T) (hn : 2 ≤ n)
    {u : Fin n} {b : Bool} (hgate : Gating T u b) (hsol : T.Solvable) :
    Witness.minLen T ≤ n * (2 + (n - 1)) := by
  obtain ⟨π, hsolπ, hlen, -, hchain⟩ := M1C2.exists_shortest_chain_noop hn hT hsol
  have h2 : wcnt π u ≤ 2 := wcnt_le_two_of_gating hT hn hgate hsolπ hlen
  rw [← hlen]
  exact M7Profile.length_le_of_wcnt_le hn hchain 2 u h2

/-- **The class bound**: a solvable closed track with a gating edge has `minLen <= n(n+1)`. -/
theorem minLen_le_sq_add {T : Task (Fin n)} (hT : ClosedTrack T) (hn : 2 ≤ n)
    {u : Fin n} {b : Bool} (hgate : Gating T u b) (hsol : T.Solvable) :
    Witness.minLen T ≤ n * (n + 1) := by
  have h := minLen_le_mul_of_gating hT hn hgate hsol
  have h2 : n * (2 + (n - 1)) = n * (n + 1) := by
    have h1 : 2 + (n - 1) = n + 1 := by omega
    rw [h1]
  rwa [h2] at h

/-! ### Iterating the chain, and the geometry of the `succ`-cycle -/

/-- `succ` iterated `n` times returns to the start. -/
theorem succ_iterate_n (u : Fin n) : (succ^[n]) u = u := by
  refine Fin.ext ?_
  rw [succ_iterate_val]
  have h : u.val + n = u.val + n * 1 := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]

/-- The number of forward `succ` steps from `u` to `v`. -/
def gap (u v : Fin n) : ℕ := (v.val + n - u.val) % n

theorem succ_iterate_gap (hn : 1 ≤ n) (u v : Fin n) : (succ^[gap u v]) u = v := by
  refine Fin.ext ?_
  rw [succ_iterate_val]
  exact mod_add_dist hn u v

theorem gap_pos {u v : Fin n} (h : u ≠ v) : 0 < gap u v := by
  rcases Nat.eq_zero_or_pos (gap u v) with h0 | h0
  · exfalso
    have hn : 1 ≤ n := u.pos
    have h1 := succ_iterate_gap hn u v
    rw [h0] at h1
    exact h (by simpa using h1)
  · exact h0

theorem gap_le (u v : Fin n) : gap u v ≤ n - 1 := by
  have := Nat.mod_lt (v.val + n - u.val) (show 0 < n from u.pos)
  unfold gap
  omega

/-- A `succ`-period shorter than `n` is trivial: the cycle is a single `n`-cycle. -/
theorem iterate_eq_self {u : Fin n} {d : ℕ} (hd : d < n) (h : (succ^[d]) u = u) : d = 0 := by
  have hval := congrArg Fin.val h
  rw [succ_iterate_val] at hval
  rcases Nat.lt_or_ge (u.val + d) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · exfalso
    have h2 : u.val + d - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt h2] at hval
    omega

/-- **The profile chain, iterated forwards**: a position's write count is at most that of any
later position on the ring plus the number of steps between them. -/
theorem chain_iterate {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) (u : Fin n) :
    ∀ i j : ℕ, i ≤ j → wcnt π ((succ^[i]) u) ≤ wcnt π ((succ^[j]) u) + (j - i) := by
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst hi
      simp
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · have hij' : i ≤ j := by omega
        have h1 := ih hij'
        have h2 : wcnt π ((succ^[j]) u) ≤ wcnt π (succ ((succ^[j]) u)) + 1 := hchain _
        have h3 : succ ((succ^[j]) u) = (succ^[j + 1]) u := by
          rw [Function.iterate_succ_apply']
        rw [h3] at h2
        have h4 : j + 1 - i = (j - i) + 1 := by omega
        omega
      · have hie : i = j + 1 := by omega
        subst hie
        simp

/-- Iterated `succ` is injective. -/
theorem iterate_inj (i : ℕ) {x y : Fin n} (h : (succ^[i]) x = (succ^[i]) y) : x = y := by
  induction i generalizing x y with
  | zero => simpa using h
  | succ i ih =>
      have h' : (succ^[i]) (succ x) = (succ^[i]) (succ y) := by
        rw [← Function.iterate_succ_apply succ i x, ← Function.iterate_succ_apply succ i y]
        exact h
      exact succ_inj (ih h')

/-- **Reindexing the ring by forward steps from a base point.** -/
theorem sum_range_succ_iterate (hn : 1 ≤ n) (g : Fin n) (f : Fin n → ℕ) :
    (∑ i ∈ Finset.range n, f ((succ^[i]) g)) = ∑ v : Fin n, f v := by
  refine Finset.sum_bij (fun i _ => (succ^[i]) g) (fun i _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    have hi' : i < n := Finset.mem_range.mp hi
    have hj' : j < n := Finset.mem_range.mp hj
    rcases le_total i j with hle | hle
    · obtain ⟨d, hd⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      rw [hd, Function.iterate_add_apply] at he
      have hd' : (succ^[d]) g = g := (iterate_inj i he).symm
      have := iterate_eq_self (u := g) (d := d) (by omega) hd'
      omega
    · obtain ⟨d, hd⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
      rw [hd, Function.iterate_add_apply] at he
      have hd' : (succ^[d]) g = g := iterate_inj j he
      have := iterate_eq_self (u := g) (d := d) (by omega) hd'
      omega
  · intro v _
    obtain ⟨k, hk, he⟩ := exists_iterate_eq hn g v
    exact ⟨k, Finset.mem_range.mpr (by omega), he⟩
  · intro i _
    rfl

/-! ### The two Gauss sums -/

/-- `2 * (0 + 1 + ... + (k-1)) = k(k-1)`. -/
theorem gauss_id : ∀ k : ℕ, 2 * (∑ i ∈ Finset.range k, (k - 1 - i)) = k * (k - 1)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ']
      have h0 : (k + 1 - 1 - 0) = k := by omega
      have hi : ∀ i : ℕ, (k + 1 - 1 - (i + 1)) = (k - 1 - i) := fun i => by omega
      rw [h0]
      simp only [hi]
      rw [Nat.mul_add, gauss_id k]
      have hk : k + 1 - 1 = k := by omega
      rw [hk]
      match k with
      | 0 => simp
      | k' + 1 =>
          have hk' : k' + 1 - 1 = k' := by omega
          rw [hk']
          ring

/-- `2 * (k + (k-1) + ... + 1) = k(k+1)`. -/
theorem gauss_up : ∀ k : ℕ, 2 * (∑ i ∈ Finset.range k, (k - i)) = k * (k + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ']
      have h0 : (k + 1 - 0) = k + 1 := by omega
      have hi : ∀ i : ℕ, (k + 1 - (i + 1)) = (k - i) := fun i => by omega
      rw [h0]
      simp only [hi]
      rw [Nat.mul_add, gauss_up k]
      ring

/-- Peeling the first term off a range sum. -/
theorem sum_range_peel {f : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range m, f i) = (∑ i ∈ Finset.range (m - 1), f (i + 1)) + f 0 := by
  have h : m = m - 1 + 1 := by omega
  conv_lhs => rw [h]
  rw [Finset.sum_range_succ']

/-! ### The two-block arithmetic -/

/-- Two blocks of lengths `p` and `K` anchored at their ends give the two-gate constant. -/
theorem two_block_arith {p K : ℕ} (hp : 1 ≤ p) :
    4 + (4 * p + p * (p - 1) + (4 * K + K * (K + 1)))
      ≤ (p + K + 1) * (p + K + 1) + (p + K + 1) + 2 := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have h1 : p' + 1 - 1 = p' := by omega
  rw [h1]
  nlinarith [Nat.zero_le (2 * p' * K)]

/-! ### The two-gate sum bound -/

/-- **THE TWO-GATE BOUND.**  On a closed track, if two positions are gating and the plan's profile
satisfies the chain, then `2 * |π| <= n(n+1) + 2`.

The ring is cut at the two gates: positions strictly after `g1` up to `g2` are bounded through
`g2`, and positions after `g2` up to `g1` (cyclically) through `g1`, each by the chain plus the
number of steps to the anchor. -/
theorem two_gate_sum {π : List (Action (Fin n))} (hn : 3 ≤ n)
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1)
    {g1 g2 : Fin n} (hne : g1 ≠ g2) (h1 : wcnt π g1 ≤ 2) (h2 : wcnt π g2 ≤ 2) :
    2 * π.length ≤ n * (n + 1) + 2 := by
  classical
  have hn1 : 1 ≤ n := by omega
  set p := gap g1 g2 with hp
  have hp_pos : 1 ≤ p := gap_pos hne
  have hp_le : p ≤ n - 1 := gap_le g1 g2
  have hg2 : (succ^[p]) g1 = g2 := succ_iterate_gap hn1 g1 g2
  have htot : π.length = ∑ i ∈ Finset.range n, wcnt π ((succ^[i]) g1) := by
    have hsum : π.length = ∑ v : Fin n, wcnt π v := by
      rw [← sum_countP_writesB π]
      exact Finset.sum_congr rfl (fun u _ => by rw [wcnt, List.countP_eq_length_filter])
    rw [hsum, sum_range_succ_iterate hn1 g1 (fun v => wcnt π v)]
  set K := n - 1 - p with hK
  have hpK : p + K = n - 1 := by omega
  -- split the range sum as `{0}` + `{1..p}` + `{p+1..n-1}`
  have hsplit : (∑ i ∈ Finset.range n, wcnt π ((succ^[i]) g1))
      = wcnt π g1 + ((∑ i ∈ Finset.range p, wcnt π ((succ^[i + 1]) g1))
        + (∑ j ∈ Finset.range K, wcnt π ((succ^[p + j + 1]) g1))) := by
    rw [sum_range_peel (f := fun i => wcnt π ((succ^[i]) g1)) hn1]
    have hpr : (∑ i ∈ Finset.range (n - 1), wcnt π ((succ^[i + 1]) g1))
        = (∑ i ∈ Finset.range p, wcnt π ((succ^[i + 1]) g1))
          + (∑ j ∈ Finset.range K, wcnt π ((succ^[p + j + 1]) g1)) := by
      rw [show n - 1 = p + K from by omega, Finset.sum_range_add]
    rw [hpr]
    have h0 : wcnt π ((succ^[0]) g1) = wcnt π g1 := by simp
    rw [h0]
    ring
  -- block 1: `g1+1 .. g2`, anchored at `g2`
  have hb1 : 2 * (∑ i ∈ Finset.range p, wcnt π ((succ^[i + 1]) g1)) ≤ 4 * p + p * (p - 1) := by
    have hterm : ∀ i ∈ Finset.range p, 2 * wcnt π ((succ^[i + 1]) g1) ≤ 2 * (2 + (p - 1 - i)) := by
      intro i hi
      have hi' : i < p := Finset.mem_range.mp hi
      have hc := chain_iterate hchain g1 (i + 1) p (by omega)
      rw [hg2] at hc
      have he : p - (i + 1) = p - 1 - i := by omega
      rw [he] at hc
      omega
    have hs := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hs
    have hval : (∑ i ∈ Finset.range p, 2 * (2 + (p - 1 - i))) = 4 * p + p * (p - 1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hc : (∑ _i ∈ Finset.range p, 2) = 2 * p := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      rw [hc, Nat.mul_add, gauss_id p]
      ring
    rw [hval] at hs
    exact hs
  -- block 2: `g2+1 .. g1`, anchored at `g1`
  have hb2 : 2 * (∑ j ∈ Finset.range K, wcnt π ((succ^[p + j + 1]) g1))
      ≤ 4 * K + K * (K + 1) := by
    have hterm : ∀ j ∈ Finset.range K, 2 * wcnt π ((succ^[p + j + 1]) g1) ≤ 2 * (2 + (K - j)) := by
      intro j hj
      have hj' : j < K := Finset.mem_range.mp hj
      have hc := chain_iterate hchain g1 (p + j + 1) n (by omega)
      rw [succ_iterate_n] at hc
      have he : n - (p + j + 1) = K - j := by omega
      rw [he] at hc
      omega
    have hs := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hs
    have hval : (∑ j ∈ Finset.range K, 2 * (2 + (K - j))) = 4 * K + K * (K + 1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hc : (∑ _j ∈ Finset.range K, 2) = 2 * K := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      rw [hc, Nat.mul_add, gauss_up K]
      ring
    rw [hval] at hs
    exact hs
  have hexp : 2 * π.length
      = 2 * wcnt π g1 + 2 * (∑ i ∈ Finset.range p, wcnt π ((succ^[i + 1]) g1))
        + 2 * (∑ j ∈ Finset.range K, wcnt π ((succ^[p + j + 1]) g1)) := by
    rw [htot, hsplit]
    ring
  rw [hexp]
  have harith := two_block_arith (p := p) (K := K) hp_pos
  have hn_eq : p + K + 1 = n := by omega
  rw [hn_eq] at harith
  have hnn : n * (n + 1) = n * n + n := by ring
  rw [hnn]
  have hsum2 : 2 * (∑ i ∈ Finset.range p, wcnt π ((succ^[i + 1]) g1))
      + 2 * (∑ j ∈ Finset.range K, wcnt π ((succ^[p + j + 1]) g1))
      ≤ (4 * p + p * (p - 1)) + (4 * K + K * (K + 1)) := Nat.add_le_add hb1 hb2
  have hA : 2 * wcnt π g1 ≤ 4 := by omega
  omega

/-! ### The two-gate class bound, unconditionally -/

/-- **TWO GATES GIVE `n(n+1)/2 + 1`.**  Every solvable closed track on `n >= 3` variables all of
whose gating edges number at least two (witnessed by two distinct gating positions) satisfies
`minLen <= n(n+1)/2 + 1`.  No `c2` hypothesis: the per-arc minimum is the gate position itself. -/
theorem minLen_le_two_gate {T : Task (Fin n)} (hn : 3 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) {g1 g2 : Fin n} (hne : g1 ≠ g2)
    (hg1 : ∃ b : Bool, Gating T g1 b) (hg2 : ∃ b : Bool, Gating T g2 b) :
    Witness.minLen T ≤ n * (n + 1) / 2 + 1 := by
  obtain ⟨π, hsolπ, hlen, -, hchain⟩ := M1C2.exists_shortest_chain_noop (by omega) hT hsol
  obtain ⟨b1, hb1⟩ := hg1
  obtain ⟨b2, hb2⟩ := hg2
  have h1 : wcnt π g1 ≤ 2 := wcnt_le_two_of_gating hT (by omega) hb1 hsolπ hlen
  have h2 : wcnt π g2 ≤ 2 := wcnt_le_two_of_gating hT (by omega) hb2 hsolπ hlen
  have key := two_gate_sum (π := π) hn hchain hne h1 h2
  rw [hlen] at key
  have hd : (n * (n + 1) + 2) / 2 = n * (n + 1) / 2 + 1 := by
    rw [Nat.add_div_right _ (by norm_num)]
  have h2' : Witness.minLen T * 2 ≤ n * (n + 1) + 2 := by rw [Nat.mul_comm]; exact key
  have step1 : Witness.minLen T ≤ (n * (n + 1) + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2'
  rwa [hd] at step1

/-! ### Sharpness: the `Sharp6` instance of `TwoGate` -/

/-- `Sharp6`'s edge `0` is gating. -/
theorem sharp6_gate0 : ∃ b : Bool, Gating M3TG.Sharp6.T 0 b := by
  refine ⟨false, ?_, ?_⟩ <;> decide

/-- `Sharp6`'s edge `1` is gating. -/
theorem sharp6_gate1 : ∃ b : Bool, Gating M3TG.Sharp6.T 1 b := by
  refine ⟨false, ?_, ?_⟩ <;> decide

/-- **The two-gate constant applied to the certified extremal instance `Sharp6`.** -/
theorem sharp6_bound :
    Witness.minLen M3TG.Sharp6.T ≤ 6 * (6 + 1) / 2 + 1 :=
  minLen_le_two_gate (n := 6) (by norm_num) M3TG.Sharp6.closedTrack_T
    M3TG.Sharp6.T_solvable (by decide) sharp6_gate0 sharp6_gate1


end M3Arc
end Strips11

#print axioms Strips11.M3Arc.reserv_valid
#print axioms Strips11.M3Arc.run_gate_left
#print axioms Strips11.M3Arc.no_block_of_gate
#print axioms Strips11.M3Arc.wcnt_le_two_of_gating
#print axioms Strips11.M3Arc.wcnt_le_two_of_gating
#print axioms Strips11.M3Arc.minLen_le_mul_of_gating
#print axioms Strips11.M3Arc.two_gate_sum
#print axioms Strips11.M3Arc.minLen_le_two_gate
#print axioms Strips11.M3Arc.minLen_le_sq_add
#print axioms Strips11.M3Arc.sharp6_gate0
#print axioms Strips11.M3Arc.sharp6_gate1
#print axioms Strips11.M3Arc.sharp6_bound