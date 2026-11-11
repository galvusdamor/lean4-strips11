/-
  **THE ACTION-MULTIPLICITY ROUTE TO `P4n` IS DEAD** — machine-checked (swarm `smwca1w0a`, m5, d5).

  The crudest counting route to the target

      P4n-∀-NoSelf :  wcnt pi v ≤ 4n  for every shortest plan pi of every NoSelf task

  is this one.  Every action has exactly one effect literal, so

      wcnt pi v = Σ over actions a with `a.eff.var = v` of (occurrences of `a` in `pi`)
                ≤ (#distinct actions of `pi` writing `v`) * μ,

  where `μ` is any uniform multiplicity bound on how often one action may occur in `pi`
  (`wcnt_le_card_mul`, lossless in the sum).  A `NoSelf` task has at most `4n` actions writing a
  fixed variable (`writers_card_le`: the precondition literal `(a.pre.var, a.pre.val)` together with
  the effect *value* `a.eff.val` determines the action once `a.eff.var` is fixed).  Hence

      wcnt pi v ≤ 4n * μ,      and       4n * μ ≤ 4n  forces  μ ≤ 1.

  So the ONLY multiplicity from which the counting route reaches `wcnt ≤ 4n` is `μ = 1`: *no action
  occurs twice* (`unit_multiplicity_route`).  Equivalently (`exists_repeat_of_wcnt_gt`), **a plan that
  violates P4n at a variable must use some action writing that variable at least twice.**

  That is false already at `n = 7`, in the strongest form:

      engine7_some_action_four :  for EVERY solving plan pi of the engine task at `n = 7`
                                  (`M3Eng7.T`, `minLen = 38`), some action writing variable `4`
                                  occurs at least 4 times in `pi`.

  It follows from the existing `M3Eng7.T_writes_four_ge : 15 ≤ wcnt pi 4` together with the fact that
  only four actions of that task write variable `4`.  Computation on the same family (reproduced
  independently in `.ultramath/smwca1w0a/m5/`) gives max multiplicity `4, 5, 7, 8, 10, 11, 13` at
  `n = 6..12`: the multiplicity present is `Ω(n)`, so the route's ceiling `4n * μ` is `Ω(n^2)` — the
  trivial bound `|pi| ≤ 4n^2` and nothing better.

  The count itself is sharp (on the engine's shortest plan the four writers are used `3,3,3,4` times
  and sum exactly to `15 = wcnt pi 4`), so this is not a request for a better count: the mechanism
  is closed.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.M3Eng7

namespace Strips11
namespace M5Mult

open Strips11.M2Delta

local instance fintypeAction (n : ℕ) : Fintype (Action (Fin n)) :=
  Fintype.ofEquiv (Lit (Fin n) × Lit (Fin n))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-! ### §0  Every action of a valid plan belongs to the task -/

theorem valid_acts_mem {n : ℕ} {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hv : T.Valid s π) : ∀ a ∈ π, a ∈ T.acts := by
  induction π generalizing s with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro a ha
      obtain ⟨hba, -, hval⟩ := hv
      rcases List.mem_cons.mp ha with h | h
      · subst h; exact hba
      · exact ih hval a h

/-! ### §1  Counting: `wcnt` as a `countP`, and the multiplicity bound -/

theorem wcnt_as_countP {n : ℕ} (π : List (Action (Fin n))) (v : Fin n) :
    wcnt π v = π.countP (fun a => a.eff.var = v) := by
  simp [wcnt, List.countP_eq_length_filter]

/-- **The multiplicity bound.**  If every action of `π` writing `v` occurs at most `μ` times, then
`wcnt π v ≤ μ * (#distinct actions of `π` writing `v`)`.  Exactly the counting identity
`Finset.sum_filter_count_eq_countP`; the only loss is the per-action bound. -/
theorem wcnt_le_card_mul {n : ℕ} (π : List (Action (Fin n))) (v : Fin n) (μ : ℕ)
    (h : ∀ a ∈ π, a.eff.var = v → π.count a ≤ μ) :
    wcnt π v ≤ (π.toFinset.filter (fun a => a.eff.var = v)).card * μ := by
  rw [wcnt_as_countP,
    ← Finset.sum_filter_count_eq_countP (fun a : Action (Fin n) => a.eff.var = v) π]
  calc ∑ x ∈ π.toFinset.filter (fun a => a.eff.var = v), π.count x
      ≤ ∑ _x ∈ π.toFinset.filter (fun a => a.eff.var = v), μ := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact h x (List.mem_toFinset.mp (Finset.mem_of_mem_filter x hx))
          (Finset.mem_filter.mp hx).2
    _ = (π.toFinset.filter (fun a => a.eff.var = v)).card * μ := by
        rw [Finset.sum_const, smul_eq_mul]

/-! ### §2  A `NoSelf` task has at most `4n` actions writing a fixed variable -/

/-- **The writer count.**  At most `4n` actions write a fixed variable `v`: the pair (precondition
variable, precondition value) has `2n` values, and once it and the effect variable are fixed only the
effect *value* is free.  No hypothesis is used — in particular `NoSelf` is not needed (it would
sharpen `4n` to `4(n-1)`, which this file does not formalise). -/
theorem writers_card_le {n : ℕ} (T : Task (Fin n)) (v : Fin n) :
    (T.acts.filter (fun a => a.eff.var = v)).card ≤ 4 * n := by
  classical
  set S := T.acts.filter (fun a => a.eff.var = v) with hS
  have hmem : ∀ a ∈ S, (a.pre.var, a.pre.val) ∈ (Finset.univ : Finset (Fin n × Bool)) :=
    fun a _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  have hfiber : ∀ q ∈ (Finset.univ : Finset (Fin n × Bool)),
      (S.filter fun a => (a.pre.var, a.pre.val) = q).card ≤ 2 := by
    intro q _
    have hinj : ∀ a ∈ S.filter (fun a => (a.pre.var, a.pre.val) = q),
        ∀ b ∈ S.filter (fun a => (a.pre.var, a.pre.val) = q), a.eff.val = b.eff.val → a = b := by
      intro a ha b hb hab
      obtain ⟨pa, ea⟩ := a
      obtain ⟨pb, eb⟩ := b
      obtain ⟨pav, pav'⟩ := pa
      obtain ⟨pbv, pbv'⟩ := pb
      obtain ⟨eav, eav'⟩ := ea
      obtain ⟨ebv, ebv'⟩ := eb
      simp only [Finset.mem_filter] at ha hb
      have hq : (pav, pav') = (pbv, pbv') := ha.2.trans hb.2.symm
      simp only [Prod.mk.injEq] at hq
      obtain ⟨h1, h2⟩ := hq
      have h3a : eav = v := (Finset.mem_filter.mp ha.1).2
      have h3b : ebv = v := (Finset.mem_filter.mp hb.1).2
      have h3 : ebv = eav := h3b.trans h3a.symm
      have hab' : eav' = ebv' := hab
      rw [h1, h2, h3, hab']
    have := Finset.card_le_card_of_injOn (f := fun a : Action (Fin n) => a.eff.val)
      (t := (Finset.univ : Finset Bool)) (fun a _ => Finset.mem_univ _) hinj
    simpa using this
  calc ∑ q ∈ (Finset.univ : Finset (Fin n × Bool)),
        (S.filter fun a => (a.pre.var, a.pre.val) = q).card
      ≤ ∑ _q ∈ (Finset.univ : Finset (Fin n × Bool)), 2 := Finset.sum_le_sum hfiber
    _ = 4 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul]
        ring

/-- The same bound for the actions actually occurring in a plan. -/
theorem plan_writers_card_le {n : ℕ} (T : Task (Fin n)) (v : Fin n)
    (π : List (Action (Fin n))) (hv : T.Valid T.init π) :
    (π.toFinset.filter (fun a => a.eff.var = v)).card ≤ 4 * n := by
  have hsub : π.toFinset.filter (fun a => a.eff.var = v)
      ⊆ T.acts.filter (fun a => a.eff.var = v) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨valid_acts_mem hv a (List.mem_toFinset.mp ha.1), ha.2⟩
  exact le_trans (Finset.card_le_card hsub) (writers_card_le T v)

/-! ### §3  The route reaches `4n` only at multiplicity `1` -/

/-- **`μ = 1` suffices for the counting route.**  If no action occurs twice in `π`, then every
variable is written at most `4n` times — the whole target at unit multiplicity. -/
theorem unit_multiplicity_route {n : ℕ} (T : Task (Fin n)) (v : Fin n)
    (π : List (Action (Fin n))) (hv : T.Valid T.init π) (h1 : ∀ a ∈ π, π.count a ≤ 1) :
    wcnt π v ≤ 4 * n := by
  have hmul := wcnt_le_card_mul π v 1 (fun a ha _ => h1 a ha)
  have hc := plan_writers_card_le T v π hv
  calc wcnt π v ≤ (π.toFinset.filter (fun a => a.eff.var = v)).card * 1 := hmul
    _ ≤ 4 * n * 1 := Nat.mul_le_mul_right 1 hc
    _ = 4 * n := by ring

/-- **Contrapositive — the shape of the obstruction.**  A plan that writes some variable more than
`4n` times must use some action writing that variable at least twice. -/
theorem exists_repeat_of_wcnt_gt {n : ℕ} (T : Task (Fin n)) (v : Fin n)
    (π : List (Action (Fin n))) (hv : T.Valid T.init π) (h : 4 * n < wcnt π v) :
    ∃ a ∈ π, a.eff.var = v ∧ 2 ≤ π.count a := by
  by_contra hcon
  have h1 : ∀ a ∈ π, a.eff.var = v → π.count a ≤ 1 := by
    intro a ha hav
    by_contra hlt
    exact hcon ⟨a, ha, hav, by omega⟩
  have hmul := wcnt_le_card_mul π v 1 h1
  have hc := plan_writers_card_le T v π hv
  have h4 : wcnt π v ≤ 4 * n := by
    calc wcnt π v ≤ (π.toFinset.filter (fun a => a.eff.var = v)).card * 1 := hmul
      _ ≤ 4 * n * 1 := Nat.mul_le_mul_right 1 hc
      _ = 4 * n := by ring
  omega

/-- Two is already too much for this route: `4n * 2 = 8n > 4n`. -/
theorem two_n_mul_exceeds {n : ℕ} (hn : 1 ≤ n) : 4 * n < 4 * n * 2 := by
  have h : 0 < 4 * n := by omega
  calc 4 * n = 4 * n * 1 := by ring
    _ < 4 * n * 2 := Nat.mul_lt_mul_of_pos_left (by norm_num) h

/-! ### §4  The engine at `n = 7`: some action occurs at least four times -/

/-- Only four actions of the engine task write variable `4`. -/
theorem engine_writers_filter :
    (Strips11.M3Eng7.T.acts.filter (fun a => a.eff.var = (4 : Fin 7)))
      = {⟨⟨1, true⟩, ⟨4, true⟩⟩, ⟨⟨3, true⟩, ⟨4, false⟩⟩,
         ⟨⟨0, false⟩, ⟨4, false⟩⟩, ⟨⟨2, false⟩, ⟨4, true⟩⟩} := by
  decide

theorem engine_writers_card (π : List (Action (Fin 7)))
    (hπ : Strips11.M3Eng7.T.Valid Strips11.M3Eng7.T.init π) :
    (π.toFinset.filter (fun a => a.eff.var = (4 : Fin 7))).card ≤ 4 := by
  have hsub : π.toFinset.filter (fun a => a.eff.var = (4 : Fin 7))
      ⊆ Strips11.M3Eng7.T.acts.filter (fun a => a.eff.var = (4 : Fin 7)) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨valid_acts_mem hπ a (List.mem_toFinset.mp ha.1), ha.2⟩
  calc (π.toFinset.filter (fun a => a.eff.var = (4 : Fin 7))).card
      ≤ (Strips11.M3Eng7.T.acts.filter (fun a => a.eff.var = (4 : Fin 7))).card :=
        Finset.card_le_card hsub
    _ = 4 := by rw [engine_writers_filter]; decide

/-- **THE NEGATIVE.**  Every solving plan of the engine task at `n = 7` contains an action writing
variable `4` at least four times.  Together with `unit_multiplicity_route` this kills the counting
route: the route needs `μ = 1`, the engine forces `μ ≥ 4` at `n = 7`. -/
theorem engine7_some_action_four {π : List (Action (Fin 7))}
    (hπ : Strips11.M3Eng7.T.Solves π) :
    ∃ a ∈ Strips11.M3Eng7.T.acts, a.eff.var = (4 : Fin 7) ∧ 4 ≤ π.count a := by
  classical
  by_contra hcon
  have hcon' : ∀ a, a ∈ Strips11.M3Eng7.T.acts → a.eff.var = (4 : Fin 7) → π.count a ≤ 3 := by
    intro a ha hav
    by_contra hlt
    exact hcon ⟨a, ha, hav, by omega⟩
  have h15 := Strips11.M3Eng7.T_writes_four_ge hπ
  have hle : wcnt π (4 : Fin 7)
      ≤ (π.toFinset.filter (fun a => a.eff.var = (4 : Fin 7))).card * 3 := by
    refine wcnt_le_card_mul π 4 3 fun a ha hav => ?_
    exact hcon' a (valid_acts_mem hπ.1 a ha) hav
  have hc := engine_writers_card π hπ.1
  have h12 : (π.toFinset.filter (fun a => a.eff.var = (4 : Fin 7))).card * 3 ≤ 12 := by
    calc (π.toFinset.filter (fun a => a.eff.var = (4 : Fin 7))).card * 3 ≤ 4 * 3 :=
          Nat.mul_le_mul_right 3 hc
      _ = 12 := by norm_num
  omega

#print axioms Strips11.M5Mult.valid_acts_mem
#print axioms Strips11.M5Mult.wcnt_as_countP
#print axioms Strips11.M5Mult.wcnt_le_card_mul
#print axioms Strips11.M5Mult.writers_card_le
#print axioms Strips11.M5Mult.plan_writers_card_le
#print axioms Strips11.M5Mult.unit_multiplicity_route
#print axioms Strips11.M5Mult.exists_repeat_of_wcnt_gt
#print axioms Strips11.M5Mult.two_n_mul_exceeds
#print axioms Strips11.M5Mult.engine_writers_filter
#print axioms Strips11.M5Mult.engine_writers_card
#print axioms Strips11.M5Mult.engine7_some_action_four

end M5Mult
end Strips11
