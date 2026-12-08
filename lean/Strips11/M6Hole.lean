/-
  **M6HOLE — the hole-variable sharpening of the write/read payment law**
  (member m6, swarm `smwf8s5kq`, direction: the quadratic / hole target `HoleBoundExists`).

  THE QUESTION.  `Witness.PolyPlans` is open; the record's standing reduction
  `HoleBound.polyPlans_of_holeBound` shows that a *quadratic* bound
  `minLen T <= C * n * n` in the HOLE REGIME (the goal occupies at most `n-1` variables)
  already closes it.  In the hole regime one variable carries no goal literal; this file
  isolates what that buys, and it is new: the `+1` in the payment law
  `wcnt pi v <= rcnt pi v + 1` is not needed at a hole variable.

  MAIN RESULTS (all axiom-clean).

  * `solves_drop_hole_write` — DELETION.  If `pi = alpha ++ a :: gamma`, `a` writes `v`,
    nothing in `gamma` reads or writes `v`, and `v` carries no goal literal, then
    `alpha ++ gamma` still solves the task.  (The state after `alpha ++ gamma` agrees with the
    state after `pi` off `v`, and the goal does not mention `v`.)

  * `exists_read_after_write` — hence in a SHORTEST plan every write of a hole variable at the
    end of any decomposition is followed by a read of `v` in the same tail.

  * `wcnt_le_rcnt_of_hole` — THE SHARPENING.  For a `NoSelf` task, a shortest solving plan `pi`
    and a variable `v` with no goal literal:  `wcnt pi v <= rcnt pi v`  (no `+1`).
    Mechanism: `M5Gate.wcnt_le_rcnt` matches every write of `v` to a read of `v` in the gap that
    follows it, leaving only the last write unmatched; at a hole the last write is matched too.

  * `wcnt_eq_zero_of_hole_of_no_read` — COROLLARY.  A hole variable that no action reads is
    written `0` times in every shortest plan (the record has `wcntV <= 1` per value; at a hole it
    is `0`).

  * `wcnt_le_rcnt_add_indicator` — the uniform form for arbitrary `v`:
    `wcnt pi v <= rcnt pi v + (if v carries a goal literal then 1 else 0)`, i.e. the record's
    `+1` is charged exactly to the `<= n` goal variables.

  * `wcntV_le_rcntV_of_hole` — the same per LITERAL: at a hole variable each of `(v,true)`,
    `(v,false)` pays for itself, `wcntV pi v b <= rcntV pi v b`.

  * **`wcntV_le_rcntV_of_not_goal` — THE LITERAL PAYMENT LAW (the sharpest form here).**
    For a `NoSelf` task, a shortest solving plan `pi` and a literal `(v,b)` that is NOT in the
    goal:  `wcntV pi v b <= rcntV pi v b`.  Compare `Prov.wcntV_le_rcntV`, the `+ 1` form valid
    at every literal.  So the record's `+1` is needed only for the at most `2n` goal literals:
    a write can be unmatched only if it is the write that ESTABLISHES a goal literal, and the
    argument is `tailReadV_of_goal_other` (the goal fixes the final value, so the last write of a
    non-goal literal is never the last write of the plan's last variable).

  Reusable bricks: `TailRead` / `TailReadV` (the tail-read conditions), `wcnt_le_rcnt_aux` and
  `wcntV_le_rcntV_core` (purely combinatorial: bad-pair-free + tail-read ==> writes <= reads),
  `read_val_in_block` (a read inside a `v`-free block reads the value the block started with),
  `wcnt_append`/`rcnt_append`/`wcntV_append`/`rcntV_append`, `wcntV_eq_zero_of_no_write`.

  Axioms: `propext, Classical.choice, Quot.sound` (printed per theorem below).  No `sorry`, no
  `native_decide`, no `decide`.
-/
import Strips11.M2Gap
import Strips11.Prov

open Strips11
namespace Strips11
namespace M6Hole
open Strips11.Witness

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ## §0  Append additivity of the two counters -/

theorem wcnt_append (π σ : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt (π ++ σ) v = M2Delta.wcnt π v + M2Delta.wcnt σ v := by
  induction π with
  | nil => simp [M2Delta.wcnt]
  | cons a t ih =>
      rw [List.cons_append, M2Delta.wcnt_cons', ih, M2Delta.wcnt_cons']
      by_cases h : a.eff.var = v <;> simp [h] <;> omega

theorem rcnt_append (π σ : List (Action (Fin n))) (v : Fin n) :
    M5Gate.rcnt (π ++ σ) v = M5Gate.rcnt π v + M5Gate.rcnt σ v := by
  induction π with
  | nil => simp [M5Gate.rcnt]
  | cons a t ih =>
      rw [List.cons_append, M5Gate.rcnt_cons', ih, M5Gate.rcnt_cons']
      by_cases h : a.pre.var = v <;> simp [h] <;> omega

/-- A read of `v` in the list makes the read count positive. -/
theorem rcnt_pos_of_mem {v : Fin n} :
    ∀ {π : List (Action (Fin n))}, (∃ z ∈ π, z.pre.var = v) → 0 < M5Gate.rcnt π v := by
  intro π
  induction π with
  | nil =>
      intro h
      obtain ⟨z, hz, -⟩ := h
      simp at hz
  | cons a t ih =>
      intro h
      rw [M5Gate.rcnt_cons']
      by_cases har : a.pre.var = v
      · simp [har]
      · have h' : ∃ z ∈ t, z.pre.var = v := by
          obtain ⟨z, hz, hzv⟩ := h
          rcases List.mem_cons.mp hz with hza | hz'
          · rw [hza] at hzv; exact absurd hzv har
          · exact ⟨z, hz', hzv⟩
        have := ih h'
        simp [har]
        omega

/-! ## §1  Holes, and deleting an unread hole write -/

/-- `v` is a **hole** of `T`: no goal literal mentions it. -/
def IsHole (T : Task (Fin n)) (v : Fin n) : Prop := ∀ l ∈ T.goal, l.var ≠ v

/-- **DELETION OF AN UNREAD HOLE WRITE.**  If `a` writes the hole variable `v`, and the tail
`γ` neither reads nor writes `v`, then dropping `a` keeps a solving plan. -/
theorem solves_drop_hole_write {T : Task (Fin n)} {α γ : List (Action (Fin n))}
    {a : Action (Fin n)} {v : Fin n}
    (hsolv : T.Solves (α ++ a :: γ)) (hav : a.eff.var = v)
    (hγr : ∀ z ∈ γ, z.pre.var ≠ v) (hγw : ∀ z ∈ γ, z.eff.var ≠ v)
    (hhole : IsHole T v) : T.Solves (α ++ γ) := by
  obtain ⟨hval, hgoal⟩ := hsolv
  rw [Bounds.valid_append] at hval
  obtain ⟨hvalα, hmem, hsat, hvalγ⟩ := hval
  have hagree : ∀ u, u ≠ v → step (run T.init α) a u = run T.init α u := by
    intro u hu
    exact M2Gap.step_off hav hu
  have hvalγ' : T.Valid (run T.init α) γ :=
    M2Gap.valid_of_agree_off hagree γ hγr hγw hvalγ
  refine ⟨(Bounds.valid_append T T.init α γ).2 ⟨hvalα, hvalγ'⟩, ?_⟩
  intro l hl
  have hlv : l.var ≠ v := hhole l hl
  have hgoalfull : run T.init (α ++ a :: γ) l.var = l.val := hgoal l hl
  rw [Bounds.run_append] at hgoalfull
  have hcongr : run (step (run T.init α) a) γ l.var = run (run T.init α) γ l.var :=
    M2Gap.run_congr_off hagree γ hγw l.var hlv
  show run T.init (α ++ γ) l.var = l.val
  rw [Bounds.run_append, ← hcongr]
  exact hgoalfull

/-- **A DROPPED HOLE WRITE MAKES THE PLAN SHORTER.** -/
theorem exists_shorter_of_unread_hole_write {T : Task (Fin n)} {π : List (Action (Fin n))}
    {α γ : List (Action (Fin n))} {a : Action (Fin n)} {v : Fin n}
    (hdec : π = α ++ a :: γ) (hsolv : T.Solves π) (hav : a.eff.var = v)
    (hγr : ∀ z ∈ γ, z.pre.var ≠ v) (hγw : ∀ z ∈ γ, z.eff.var ≠ v)
    (hhole : IsHole T v) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length := by
  refine ⟨α ++ γ, solves_drop_hole_write ?_ hav hγr hγw hhole, ?_⟩
  · rw [← hdec]; exact hsolv
  · rw [hdec]
    simp only [List.length_append, List.length_cons]
    omega

/-- **EVERY HOLE WRITE IS READ AFTERWARDS** (in a shortest plan). -/
theorem exists_read_after_write {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hsolv : T.Solves π) (hlen : π.length = minLen T) (hhole : IsHole T v)
    {α γ : List (Action (Fin n))} {a : Action (Fin n)}
    (hdec : π = α ++ a :: γ) (hav : a.eff.var = v) (hγw : ∀ z ∈ γ, z.eff.var ≠ v) :
    ∃ z ∈ γ, z.pre.var = v := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨π', hπ', hlt⟩ :=
    exists_shorter_of_unread_hole_write hdec hsolv hav hcon hγw hhole
  have := minLen_le hπ'
  omega

/-! ## §2  The combinatorial core: bad-pair-free + tail-read gives writes ≤ reads -/

/-- **The tail-read condition**: the block after the last write of `v` contains a read of `v`. -/
def TailRead (v : Fin n) (π : List (Action (Fin n))) : Prop :=
  ∀ (α γ : List (Action (Fin n))) (a : Action (Fin n)),
    π = α ++ a :: γ → a.eff.var = v → (∀ z ∈ γ, z.eff.var ≠ v) → ∃ z ∈ γ, z.pre.var = v

/-- Split a list at its FIRST write of `v`. -/
theorem exists_split_first_write (v : Fin n) :
    ∀ t : List (Action (Fin n)), (∃ a ∈ t, a.eff.var = v) →
      ∃ (β : List (Action (Fin n))) (c : Action (Fin n)) (γ : List (Action (Fin n))),
        t = β ++ c :: γ ∧ c.eff.var = v ∧ ∀ z ∈ β, z.eff.var ≠ v := by
  intro t
  induction t with
  | nil =>
      intro h
      obtain ⟨a, ha, -⟩ := h
      simp at ha
  | cons z t ih =>
      intro h
      by_cases hz : z.eff.var = v
      · exact ⟨[], z, t, by simp, hz, by simp⟩
      · have hex : ∃ a ∈ t, a.eff.var = v := by
          obtain ⟨a, ha, hav⟩ := h
          rcases List.mem_cons.mp ha with hza | ha'
          · rw [hza] at hav; exact absurd hav hz
          · exact ⟨a, ha', hav⟩
        obtain ⟨β, c, γ, heq, hcv, hβw⟩ := ih hex
        refine ⟨z :: β, c, γ, ?_, hcv, ?_⟩
        · rw [heq]; simp
        · intro w hw
          rcases List.mem_cons.mp hw with hwz | hw'
          · rw [hwz]; exact hz
          · exact hβw w hw'

/-- **THE COUNTING CORE.**  A bad-pair-free plan whose last `v`-write is followed by a read of
`v` has at most as many writes of `v` as reads of `v`.  Purely combinatorial (no task, no state):
the last write joins the matching of `M5Gate.wcnt_le_rcnt`. -/
theorem wcnt_le_rcnt_aux (v : Fin n) :
    ∀ (π : List (Action (Fin n))), ∀ (σ : List (Action (Fin n))), (∃ ρ, π = ρ ++ σ) →
      ¬ M5Gate.BadPair v σ → TailRead v σ → M2Delta.wcnt σ v ≤ M5Gate.rcnt σ v := by
  intro π
  induction π with
  | nil =>
      intro σ hsuf _ _
      obtain ⟨ρ, hρ⟩ := hsuf
      have hlen0 : σ.length = 0 := by
        have h := congrArg List.length hρ
        simp at h
        omega
      have hσ : σ = [] := List.length_eq_zero_iff.mp hlen0
      subst hσ
      simp [M2Delta.wcnt, M5Gate.rcnt]
  | cons z t ih =>
      intro σ hsuf hnb hT
      obtain ⟨ρ, hρ⟩ := hsuf
      rcases ρ with _ | ⟨z', ρ'⟩
      · simp only [List.nil_append] at hρ
        subst hρ
        by_cases hz : z.eff.var = v
        · by_cases hex : ∃ a ∈ t, a.eff.var = v
          · obtain ⟨β, c, γ, hsplit, hcv, hβw⟩ := exists_split_first_write v t hex
            have hβr : ∃ w ∈ β, w.pre.var = v := by
              by_contra hcon
              push_neg at hcon
              exact hnb ⟨[], z, β, c, γ, by simp [hsplit], hz, hcv, hβw, hcon⟩
            have hnbc : ¬ M5Gate.BadPair v (c :: γ) := by
              intro hb
              have he : (z :: β) ++ (c :: γ) = z :: t := by rw [hsplit]; simp
              exact hnb (he ▸ hb.append_left (z :: β))
            have hTc : TailRead v (c :: γ) := by
              intro α' γ' a' heq' ha' hγ'w
              exact hT ((z :: β) ++ α') γ' a'
                (by rw [hsplit, heq']; simp [List.append_assoc]) ha' hγ'w
            have ihc : M2Delta.wcnt (c :: γ) v ≤ M5Gate.rcnt (c :: γ) v :=
              ih (c :: γ) ⟨β, hsplit⟩ hnbc hTc
            have hwt : M2Delta.wcnt t v = M2Delta.wcnt (c :: γ) v := by
              have h0 : M2Delta.wcnt β v = 0 := M2Delta.wcnt_eq_zero_of_no_write β v hβw
              rw [hsplit, wcnt_append, h0]; omega
            have hrt : M5Gate.rcnt t v = M5Gate.rcnt β v + M5Gate.rcnt (c :: γ) v := by
              rw [hsplit, rcnt_append]
            have hrβ : 1 ≤ M5Gate.rcnt β v := by
              have hpos := rcnt_pos_of_mem hβr
              omega
            rw [M2Delta.wcnt_cons', M5Gate.rcnt_cons', hwt, hrt]
            by_cases hzr : z.pre.var = v <;> simp [hz, hzr] <;> omega
          · have hwt : M2Delta.wcnt t v = 0 := by
              refine M2Delta.wcnt_eq_zero_of_no_write t v ?_
              intro a ha
              by_contra h
              exact hex ⟨a, ha, h⟩
            have hread : ∃ w ∈ t, w.pre.var = v :=
              hT [] t z (by simp) hz (by
                intro a ha
                by_contra h
                exact hex ⟨a, ha, h⟩)
            have hr : 1 ≤ M5Gate.rcnt t v := by
              have hpos := rcnt_pos_of_mem hread
              omega
            rw [M2Delta.wcnt_cons', M5Gate.rcnt_cons', hwt]
            by_cases hzr : z.pre.var = v <;> simp [hz, hzr] <;> omega
        · have hwt : M2Delta.wcnt (z :: t) v = M2Delta.wcnt t v := by
            rw [M2Delta.wcnt_cons']
            have h0 : (if z.eff.var = v then 1 else 0) = 0 := if_neg hz
            rw [h0]; omega
          by_cases hex : ∃ a ∈ t, a.eff.var = v
          · have hnb_t : ¬ M5Gate.BadPair v t := by
              intro hb
              exact hnb (hb.append_left [z])
            have hT_t : TailRead v t := by
              intro α' γ' a' heq' ha' hγ'w
              exact hT (z :: α') γ' a' (by rw [heq']; simp) ha' hγ'w
            have iht : M2Delta.wcnt t v ≤ M5Gate.rcnt t v := ih t ⟨[], rfl⟩ hnb_t hT_t
            rw [hwt, M5Gate.rcnt_cons']
            by_cases hzr : z.pre.var = v <;> simp [hzr] <;> omega
          · have hwt0 : M2Delta.wcnt t v = 0 := by
              refine M2Delta.wcnt_eq_zero_of_no_write t v ?_
              intro a ha
              by_contra h
              exact hex ⟨a, ha, h⟩
            rw [hwt, hwt0]
            omega
      · simp only [List.cons_append] at hρ
        obtain ⟨-, ht⟩ := List.cons.inj hρ
        exact ih σ ⟨ρ', ht⟩ hnb hT

/-! ## §3  The sharpening at a hole variable -/

theorem rcnt_eq_zero_of_no_read {v : Fin n} :
    ∀ {π : List (Action (Fin n))}, (∀ a ∈ π, a.pre.var ≠ v) → M5Gate.rcnt π v = 0 := by
  intro π
  induction π with
  | nil => simp [M5Gate.rcnt]
  | cons a t ih =>
      intro h
      rw [M5Gate.rcnt_cons']
      have ha : ¬ (a.pre.var = v) := h a (by simp)
      have ht : M5Gate.rcnt t v = 0 := ih (fun z hz => h z (by simp [hz]))
      simp [ha, ht]

/-- **THE HOLE PAYMENT LAW.**  In a shortest plan of a `NoSelf` task, a variable carrying no goal
literal has at most as many writes as reads — the record's `+1` is not needed. -/
theorem wcnt_le_rcnt_of_hole {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hhole : IsHole T v) : M2Delta.wcnt π v ≤ M5Gate.rcnt π v := by
  have hnb : ¬ M5Gate.BadPair v π := M5Gate.noBadPair_of_minLen hself hsol hlen v
  have hT : TailRead v π := by
    intro α γ a hdec hav hγw
    exact exists_read_after_write hsol hlen hhole hdec hav hγw
  exact wcnt_le_rcnt_aux v π π ⟨[], rfl⟩ hnb hT

/-- **A hole variable that nothing reads is never written.** -/
theorem wcnt_eq_zero_of_hole_of_no_read {T : Task (Fin n)} {π : List (Action (Fin n))}
    {v : Fin n} (hself : M2Delta.NoSelf T) (hsol : T.Solves π)
    (hlen : π.length = minLen T) (hhole : IsHole T v)
    (hread : ∀ a ∈ π, a.pre.var ≠ v) : M2Delta.wcnt π v = 0 := by
  have h1 := wcnt_le_rcnt_of_hole hself hsol hlen hhole
  have h0 : M5Gate.rcnt π v = 0 := rcnt_eq_zero_of_no_read hread
  omega

/-- **THE UNIFORM FORM.**  The record's `+1` is charged exactly to the goal variables. -/
theorem wcnt_le_rcnt_add_indicator {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T) :
    M2Delta.wcnt π v ≤ M5Gate.rcnt π v + (if ∃ l ∈ T.goal, l.var = v then 1 else 0) := by
  by_cases hh : ∃ l ∈ T.goal, l.var = v
  · have h1 : M2Delta.wcnt π v ≤ M5Gate.rcnt π v + 1 :=
      M5Gate.wcnt_le_rcnt (M5Gate.noBadPair_of_minLen hself hsol hlen v)
    have h2 : (if ∃ l ∈ T.goal, l.var = v then 1 else 0) = 1 := if_pos hh
    rw [h2]; omega
  · have hhole : IsHole T v := fun l hl hlv => hh ⟨l, hl, hlv⟩
    have h1 := wcnt_le_rcnt_of_hole hself hsol hlen hhole
    have h2 : (if ∃ l ∈ T.goal, l.var = v then 1 else 0) = 0 := if_neg hh
    rw [h2]; omega

#print axioms Strips11.M6Hole.wcnt_append
#print axioms Strips11.M6Hole.rcnt_append
#print axioms Strips11.M6Hole.solves_drop_hole_write
#print axioms Strips11.M6Hole.exists_shorter_of_unread_hole_write
#print axioms Strips11.M6Hole.exists_read_after_write
#print axioms Strips11.M6Hole.exists_split_first_write
#print axioms Strips11.M6Hole.wcnt_le_rcnt_aux
#print axioms Strips11.M6Hole.wcnt_le_rcnt_of_hole
#print axioms Strips11.M6Hole.wcnt_eq_zero_of_hole_of_no_read
#print axioms Strips11.M6Hole.wcnt_le_rcnt_add_indicator

/-! ## §4  The value-refined form: each literal of a hole is self-paying -/

/-- **A read inside a block that never writes `v` reads the value the block started with.** -/
theorem read_val_in_block {T : Task (Fin n)} {v : Fin n} {c : Bool} :
    ∀ (β : List (Action (Fin n))) (s : State (Fin n)), s v = c → T.Valid s β →
      (∀ z ∈ β, z.eff.var ≠ v) → ∀ z ∈ β, z.pre.var = v → z.pre.val = c := by
  intro β
  induction β with
  | nil =>
      intro s _ _ _ z hz
      simp at hz
  | cons u β ih =>
      intro s hs hV hw z hz hzv
      obtain ⟨-, hsat, hVt⟩ := hV
      have huw : u.eff.var ≠ v := hw u (by simp)
      rcases List.mem_cons.mp hz with hzu | hz'
      · have hpu : u.pre.var = v := by rw [← hzu]; exact hzv
        have hsat' : s u.pre.var = u.pre.val := hsat
        rw [hpu] at hsat'
        rw [hs] at hsat'
        rw [hzu]
        exact hsat'.symm
      · refine ih (step s u) ?_ hVt (fun w hw' => hw w (by simp [hw'])) z hz' hzv
        rw [M2Gap.step_off_self u (Ne.symm huw), hs]

/-- A literal that nothing writes has write count zero. -/
theorem wcntV_eq_zero_of_no_write {v : Fin n} {b : Bool} :
    ∀ {π : List (Action (Fin n))}, (∀ a ∈ π, ¬ (a.eff.var = v ∧ a.eff.val = b)) →
      Prov.wcntV π v b = 0 := by
  intro π
  induction π with
  | nil => simp [Prov.wcntV]
  | cons a t ih =>
      intro h
      rw [Prov.wcntV_cons]
      have ha : ¬ (a.eff.var = v ∧ a.eff.val = b) := h a (by simp)
      have ht : Prov.wcntV t v b = 0 := ih (fun z hz => h z (by simp [hz]))
      simp [ha, ht]

theorem wcntV_append (π σ : List (Action (Fin n))) (v : Fin n) (b : Bool) :
    Prov.wcntV (π ++ σ) v b = Prov.wcntV π v b + Prov.wcntV σ v b := by
  induction π with
  | nil => simp [Prov.wcntV]
  | cons a t ih =>
      rw [List.cons_append, Prov.wcntV_cons, ih, Prov.wcntV_cons]
      by_cases h : a.eff.var = v ∧ a.eff.val = b <;> simp [h] <;> omega

theorem rcntV_append (π σ : List (Action (Fin n))) (v : Fin n) (b : Bool) :
    Prov.rcntV (π ++ σ) v b = Prov.rcntV π v b + Prov.rcntV σ v b := by
  induction π with
  | nil => simp [Prov.rcntV]
  | cons a t ih =>
      rw [List.cons_append, Prov.rcntV_cons, ih, Prov.rcntV_cons]
      by_cases h : a.pre.var = v ∧ a.pre.val = b <;> simp [h] <;> omega

/-- A read of the literal `(v,b)` makes that read count positive. -/
theorem rcntV_pos_of_mem {v : Fin n} {b : Bool} :
    ∀ {π : List (Action (Fin n))}, (∃ z ∈ π, z.pre.var = v ∧ z.pre.val = b) →
      0 < Prov.rcntV π v b := by
  intro π
  induction π with
  | nil =>
      intro h
      obtain ⟨z, hz, -⟩ := h
      simp at hz
  | cons a t ih =>
      intro h
      rw [Prov.rcntV_cons]
      by_cases har : a.pre.var = v ∧ a.pre.val = b
      · simp [har]
      · have h' : ∃ z ∈ t, z.pre.var = v ∧ z.pre.val = b := by
          obtain ⟨z, hz, hzv, hzb⟩ := h
          rcases List.mem_cons.mp hz with hza | hz'
          · rw [hza] at hzv hzb; exact absurd ⟨hzv, hzb⟩ har
          · exact ⟨z, hz', hzv, hzb⟩
        have := ih h'
        simp [har]
        omega

/-- **The value-refined tail-read condition**: after the last write of the literal `(v,b)`, if
that write is the last write of `v`, a read of `v` follows. -/
def TailReadV (v : Fin n) (b : Bool) (π : List (Action (Fin n))) : Prop :=
  ∀ (α γ : List (Action (Fin n))) (a : Action (Fin n)),
    π = α ++ a :: γ → a.eff.var = v → a.eff.val = b → (∀ z ∈ γ, z.eff.var ≠ v) →
      ∃ z ∈ γ, z.pre.var = v

theorem wcntV_le_rcntV_core {T : Task (Fin n)} {v : Fin n} (b : Bool) :
    ∀ (π : List (Action (Fin n))), ∀ (σ : List (Action (Fin n))), (∃ ρ, π = ρ ++ σ) →
      (∃ s : State (Fin n), T.Valid s σ) → ¬ M5Gate.BadPair v σ → TailReadV v b σ →
      Prov.wcntV σ v b ≤ Prov.rcntV σ v b := by
  intro π
  induction π with
  | nil =>
      intro σ hsuf _ _ _
      obtain ⟨ρ, hρ⟩ := hsuf
      have hlen0 : σ.length = 0 := by
        have h := congrArg List.length hρ
        simp at h
        omega
      have hσ : σ = [] := List.length_eq_zero_iff.mp hlen0
      subst hσ
      simp [Prov.wcntV, Prov.rcntV]
  | cons z t ih =>
      intro σ hsuf hval hnb hT
      obtain ⟨ρ, hρ⟩ := hsuf
      rcases ρ with _ | ⟨z', ρ'⟩
      · simp only [List.nil_append] at hρ
        subst hρ
        obtain ⟨s, hV⟩ := hval
        obtain ⟨-, hsat, hVt⟩ := hV
        -- the two recurrences on the tail
        have hnb_t : ¬ M5Gate.BadPair v t := fun hb => hnb (hb.append_left [z])
        have hT_t : TailReadV v b t := by
          intro α' γ' a' heq' ha' hab' hγ'w
          exact hT (z :: α') γ' a' (by rw [heq']; simp) ha' hab' hγ'w
        have iht : Prov.wcntV t v b ≤ Prov.rcntV t v b :=
          ih t ⟨[], rfl⟩ ⟨step s z, hVt⟩ hnb_t hT_t
        by_cases hz : z.eff.var = v
        · by_cases hzb : z.eff.val = b
          · -- z writes the literal (v,b)
            by_cases hex : ∃ a ∈ t, a.eff.var = v
            · obtain ⟨β, c, γ, hsplit, hcv, hβw⟩ := exists_split_first_write v t hex
              have hβr : ∃ w ∈ β, w.pre.var = v := by
                by_contra hcon
                push_neg at hcon
                exact hnb ⟨[], z, β, c, γ, by simp [hsplit], hz, hcv, hβw, hcon⟩
              obtain ⟨w, hwβ, hwr⟩ := hβr
              have hVβ : T.Valid (step s z) β := by
                have h1 : T.Valid (step s z) t := hVt
                rw [hsplit, Bounds.valid_append] at h1
                exact h1.1
              have hst : (step s z) v = b := by
                rw [← hz, M2Gap.step_on_self (s := s) z, hzb]
              have hwval : w.pre.val = b :=
                read_val_in_block (T := T) (v := v) (c := b) β (step s z) hst hVβ hβw w hwβ hwr
              have hpos : 0 < Prov.rcntV β v b :=
                rcntV_pos_of_mem ⟨w, hwβ, hwr, hwval⟩
              have hnbc : ¬ M5Gate.BadPair v (c :: γ) := by
                intro hb
                have he : (z :: β) ++ (c :: γ) = z :: t := by rw [hsplit]; simp
                exact hnb (he ▸ hb.append_left (z :: β))
              have hTc : TailReadV v b (c :: γ) := by
                intro α' γ' a' heq' ha' hab' hγ'w
                exact hT ((z :: β) ++ α') γ' a'
                  (by rw [hsplit, heq']; simp [List.append_assoc]) ha' hab' hγ'w
              have hvalc : ∃ s' : State (Fin n), T.Valid s' (c :: γ) := by
                refine ⟨run (step s z) β, ?_⟩
                have h1 : T.Valid (step s z) t := hVt
                rw [hsplit, Bounds.valid_append] at h1
                exact h1.2
              have ihc : Prov.wcntV (c :: γ) v b ≤ Prov.rcntV (c :: γ) v b :=
                ih (c :: γ) ⟨β, hsplit⟩ hvalc hnbc hTc
              have hwt : Prov.wcntV t v b = Prov.wcntV (c :: γ) v b := by
                have h0 : Prov.wcntV β v b = 0 :=
                  wcntV_eq_zero_of_no_write (fun a ha => by
                    intro hcon; exact hβw a ha hcon.1)
                rw [hsplit, wcntV_append, h0]; omega
              have hrt : Prov.rcntV t v b = Prov.rcntV β v b + Prov.rcntV (c :: γ) v b := by
                rw [hsplit, rcntV_append]
              rw [Prov.wcntV_cons, Prov.rcntV_cons, hwt, hrt]
              have hzc : (if z.eff.var = v ∧ z.eff.val = b then 1 else 0) = 1 := if_pos ⟨hz, hzb⟩
              rw [hzc]
              by_cases hzr : z.pre.var = v ∧ z.pre.val = b <;> simp [hzr] <;> omega
            · -- t has no v-write: the tail read of `v` is in `t`
              have hwt : Prov.wcntV t v b = 0 :=
                wcntV_eq_zero_of_no_write (fun a ha => by
                  intro hcon; exact hex ⟨a, ha, hcon.1⟩)
              have hread : ∃ w ∈ t, w.pre.var = v :=
                hT [] t z (by simp) hz hzb (fun a ha => by
                  intro hcon; exact hex ⟨a, ha, hcon⟩)
              obtain ⟨w, hwt_mem, hwr⟩ := hread
              have hnoW : ∀ a ∈ t, a.eff.var ≠ v := fun a ha => by
                intro hcon; exact hex ⟨a, ha, hcon⟩
              have hst : (step s z) v = b := by
                rw [← hz, M2Gap.step_on_self (s := s) z, hzb]
              have hwval : w.pre.val = b :=
                read_val_in_block (T := T) (v := v) (c := b) t (step s z) hst hVt hnoW w hwt_mem hwr
              have hr : 0 < Prov.rcntV t v b := rcntV_pos_of_mem ⟨w, hwt_mem, hwr, hwval⟩
              rw [Prov.wcntV_cons, Prov.rcntV_cons, hwt]
              have hzc : (if z.eff.var = v ∧ z.eff.val = b then 1 else 0) = 1 := if_pos ⟨hz, hzb⟩
              rw [hzc]
              by_cases hzr : z.pre.var = v ∧ z.pre.val = b <;> simp [hzr] <;> omega
          · -- z writes the OTHER value of v
            have hwt : Prov.wcntV (z :: t) v b = Prov.wcntV t v b := by
              rw [Prov.wcntV_cons]
              have h0 : (if z.eff.var = v ∧ z.eff.val = b then 1 else 0) = 0 :=
                if_neg (fun hcon => hzb hcon.2)
              rw [h0]; omega
            rw [hwt, Prov.rcntV_cons]
            by_cases hzr : z.pre.var = v ∧ z.pre.val = b <;> simp [hzr] <;> omega
        · -- z does not write v
          have hwt : Prov.wcntV (z :: t) v b = Prov.wcntV t v b := by
            rw [Prov.wcntV_cons]
            have h0 : (if z.eff.var = v ∧ z.eff.val = b then 1 else 0) = 0 :=
              if_neg (fun hcon => hz hcon.1)
            rw [h0]; omega
          rw [hwt, Prov.rcntV_cons]
          by_cases hzr : z.pre.var = v ∧ z.pre.val = b <;> simp [hzr] <;> omega
      · simp only [List.cons_append] at hρ
        obtain ⟨-, ht⟩ := List.cons.inj hρ
        exact ih σ ⟨ρ', ht⟩ hval hnb hT


/-- At a hole, the value-refined tail-read condition holds for every literal. -/
theorem tailReadV_of_hole {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (hhole : IsHole T v) (b : Bool) :
    TailReadV v b π := by
  intro α γ a hdec hav _ hγw
  exact exists_read_after_write hsol hlen hhole hdec hav hγw

/-- **A NON-GOAL LITERAL CANNOT HAVE THE UNMATCHED WRITE.**  If the goal does not force `v = b`,
then the last write of `v` cannot be the write of value `b` at the end of the plan: the goal
literals fix the final value.  So the value-refined tail-read condition holds. -/
theorem tailReadV_of_goal_other {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    {c b : Bool} (hsol : T.Solves π) (hgoal : (⟨v, c⟩ : Lit (Fin n)) ∈ T.goal) (hbc : b ≠ c) :
    TailReadV v b π := by
  intro α γ a hdec hav havB hγw
  exfalso
  have h1 : run T.init π v = b := by
    rw [hdec]
    exact (Prov.run_write_val (s := T.init) (α := α) (β := γ) (a := a) (v := v) hav hγw).trans havB
  have h2 : run T.init π v = c := hsol.2 ⟨v, c⟩ hgoal
  exact hbc (h1.symm.trans h2)

/-- **THE LITERAL PAYMENT LAW.**  In a shortest plan of a `NoSelf` task, a literal that is NOT a
goal literal has at least as many reads as writes:  `wcntV π v b ≤ rcntV π v b`.  The record's
`Prov.wcntV_le_rcntV` is the `+ 1` form, valid at every literal; the `+ 1` is needed only for the
goal literals (at most `n` of them), which is what the hole regime buys. -/
theorem wcntV_le_rcntV_of_not_goal {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    {b : Bool} (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hb : (⟨v, b⟩ : Lit (Fin n)) ∉ T.goal) : Prov.wcntV π v b ≤ Prov.rcntV π v b := by
  have hnb : ¬ M5Gate.BadPair v π := M5Gate.noBadPair_of_minLen hself hsol hlen v
  have hT : TailReadV v b π := by
    by_cases hh : ∃ c : Bool, (⟨v, c⟩ : Lit (Fin n)) ∈ T.goal
    · obtain ⟨c, hc⟩ := hh
      exact tailReadV_of_goal_other hsol hc (fun h => hb (h ▸ hc))
    · have hhole : IsHole T v := by
        intro l hl hlv
        exact hh ⟨l.val, by rw [← hlv]; cases l; exact hl⟩
      exact tailReadV_of_hole hsol hlen hhole b
  exact wcntV_le_rcntV_core b π π ⟨[], rfl⟩ ⟨T.init, hsol.1⟩ hnb hT

/-- **THE VALUE-REFINED HOLE LAW.**  In a shortest plan of a `NoSelf` task, each literal of a
variable carrying no goal literal has at least as many reads as writes.  (The record's
`Prov.wcntV_le_rcntV` is the `+ 1` form, valid at every variable.) -/
theorem wcntV_le_rcntV_of_hole {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hhole : IsHole T v) (b : Bool) : Prov.wcntV π v b ≤ Prov.rcntV π v b := by
  have hnb : ¬ M5Gate.BadPair v π := M5Gate.noBadPair_of_minLen hself hsol hlen v
  have hT : TailReadV v b π := tailReadV_of_hole hsol hlen hhole b
  exact wcntV_le_rcntV_core b π π ⟨[], rfl⟩ ⟨T.init, hsol.1⟩ hnb hT

#print axioms Strips11.M6Hole.read_val_in_block
#print axioms Strips11.M6Hole.wcntV_eq_zero_of_no_write
#print axioms Strips11.M6Hole.wcntV_append
#print axioms Strips11.M6Hole.rcntV_append
#print axioms Strips11.M6Hole.rcntV_pos_of_mem
#print axioms Strips11.M6Hole.wcntV_le_rcntV_core
#print axioms Strips11.M6Hole.wcntV_le_rcntV_of_hole

#print axioms Strips11.M6Hole.tailReadV_of_hole
#print axioms Strips11.M6Hole.tailReadV_of_goal_other
#print axioms Strips11.M6Hole.wcntV_le_rcntV_of_not_goal
#check @Strips11.M6Hole.wcntV_le_rcntV_of_not_goal
#check @Strips11.M6Hole.wcnt_le_rcnt_of_hole
#check @Strips11.M6Hole.wcntV_le_rcntV_of_hole

end M6Hole
end Strips11
