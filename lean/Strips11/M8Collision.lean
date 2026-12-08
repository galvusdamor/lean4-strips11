/-
  **THE READER-COLLISION LAW** — dense writing of a variable needs a GATE PAIR, and the
  per-neighbour readings of the constant `4` are refuted on the certified engine.

  (swarm smwca1w0a, member m8.)

  THE QUESTION.  `P4n` asks `wcnt pi v <= 4n` in every shortest plan of a `NoSelf` task.  The
  constant `4` is attained by the certified engine (`4n - 13`), and the obvious readings of it are

      (a) four writes of `v` per variable that `v`'s writers READ  (`wcnt v <= 4 * #srcSet v`),
      (b) four writes of `v` per ACTION that writes `v`             (`wcnt v <= 4 * #writers`),
      (c) the block/run reading: the number of `v`-writes reading a fixed `u` is at most
          `1 + wcnt u` — every use of the reader `u` beyond the first is paid for by a re-write of `u`.

  **(a) and (b) are FALSE, machine-checked, on the certified engines at `n = 9, 10, 11`**
  (`EngCert9/10/11`, `minLen = 65, 80, 96`): their shortest plans write variable `4` **23, 27, 31**
  times with **4** distinct readers and **4** distinct actions in every case, so the count is
  `23, 27, 31 > 4 * 4 = 16` in both readings; on those plans (c) fails at `u = 3`
  (`8 > 1 + wcnt 3 = 6`, `9 > 7`, `11 > 8`).  Hence the constant `4` is a statement about the whole system
  size `n`, not about the neighbourhood of `v`.

  WHAT IS PROVED (general).  The **reader-collision law** (`pre_eq_of_same_reader`): if two steps
  of a valid plan both write `v`, both read the same variable `u != v`, and no step between them
  writes `u`, then the two steps share their **precondition literal**.  No shortness, no `NoSelf`
  hypothesis on the task, no gate hypothesis: `u != v` is the only structural input.

  The **gate dichotomy** (`gate_pair_of_same_reader`): for two *consecutive* writes of `v` on the
  same reader, the shared precondition literal holds, and if the second step moves the state then
  the two steps are different actions — a **gate pair**: two distinct actions with one precondition
  literal writing `v`.

  The quantitative corollary (`wcnt_le_single_reader`): if every action writing `v` reads the single
  variable `u`, at most one action writes `v` per precondition literal, and `NoSelf` holds, then in
  EVERY shortest plan `wcnt pi v <= wcnt pi u + 1`.

  This strengthens `M2Delta.wcnt_le_source`, which needs a source map at EVERY position plus a
  global `NoGate` plus `NoIdle`; here the hypothesis is only about the actions writing `v`.
  Sharp case (`wcnt_le_one_of_cold_single_reader`): if in addition the plan never writes `u`, then
  `v` is written at most once — the companion of `M5Refeed.wcnt_le_one_of_no_dep` with a cold
  source in place of no dependents.

  WHAT IT DOES NOT DO.  It does not prove `max_v wcnt <= 4n`; nothing here bounds a variable with
  several readers or with a gate pair.  It kills the readings (a),(b),(c) above.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
-/
import Strips11.M3Rep
import Strips11.M5Refeed
import Strips11.EngCert9
import Strips11.EngCert10
import Strips11.EngCert11

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace M8Collision

open Strips11.Witness
open Strips11.M2Delta

variable {n : ℕ}

/-! ### §1  The reader-collision law -/

/-- **THE READER-COLLISION LAW.**  Two steps of a valid plan that both write `v`, both read the
same variable `u != v`, and have no write of `u` between them, share their precondition literal:
both read the value of `u`, and nothing in between changes it. -/
theorem pre_eq_of_same_reader {T : Task (Fin n)} {s : State (Fin n)}
    {α β γ : List (Action (Fin n))} {a b : Action (Fin n)} {v u : Fin n}
    (hV : T.Valid s (α ++ a :: β ++ b :: γ))
    (hae : a.eff.var = v) (hbe : b.eff.var = v)
    (hap : a.pre.var = u) (hbp : b.pre.var = u) (huv : u ≠ v)
    (hβ : ∀ z ∈ β, z.eff.var ≠ u) :
    a.pre = b.pre := by
  have hV' : T.Valid s ((α ++ a :: β) ++ b :: γ) := by simpa [List.append_assoc] using hV
  have h1 : T.Valid s (α ++ a :: β) := ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).1 hV').1
  have h2 : T.Valid (run s (α ++ a :: β)) (b :: γ) :=
    ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).1 hV').2
  have h3 : T.Valid (run s α) (a :: β) := ((Bounds.valid_append T s α (a :: β)).1 h1).2
  have hprea : run s α u = a.pre.val := by
    have hsat : (run s α).Sat a.pre := h3.2.1
    rw [← hap]; exact hsat
  have hstep : run s (α ++ a :: β) u = run s α u := by
    rw [Bounds.run_append]
    exact M2Delta.run_eq_of_forall_ne (a :: β) (run s α) u (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hae]; exact huv.symm
      · exact hβ z hz)
  have hpreb : run s (α ++ a :: β) u = b.pre.val := by
    have hsat : (run s (α ++ a :: β)).Sat b.pre := h2.2.1
    rw [← hbp]; exact hsat
  have hval : a.pre.val = b.pre.val := by rw [← hprea, ← hstep, hpreb]
  have hvar : a.pre.var = b.pre.var := by rw [hap, hbp]
  cases hpa : a.pre with
  | mk av aval =>
    cases hpb : b.pre with
    | mk bv bval =>
      simp only [hpa, hpb] at hvar hval ⊢
      rw [hvar, hval]

/-- **THE GATE DICHOTOMY.**  Two consecutive writes of `v` (nothing writes `v` in between) on the
same reader `u != v` (nothing writes `u` in between) share their precondition literal; if the second
step moves the state they are DISTINCT actions, i.e. a gate pair at that literal. -/
theorem gate_pair_of_same_reader {T : Task (Fin n)} {s : State (Fin n)}
    {α β γ : List (Action (Fin n))} {a b : Action (Fin n)} {v u : Fin n}
    (hV : T.Valid s (α ++ a :: β ++ b :: γ))
    (hae : a.eff.var = v) (hbe : b.eff.var = v)
    (hap : a.pre.var = u) (hbp : b.pre.var = u) (huv : u ≠ v)
    (hβv : ∀ z ∈ β, z.eff.var ≠ v) (hβu : ∀ z ∈ β, z.eff.var ≠ u)
    (hid : step (run s (α ++ a :: β)) b ≠ run s (α ++ a :: β)) :
    a.pre = b.pre ∧ a ≠ b := by
  refine ⟨pre_eq_of_same_reader hV hae hbe hap hbp huv hβu, ?_⟩
  intro hab
  apply hid
  have hunch : run s (α ++ a :: β) v = step (run s α) a v := by
    rw [Bounds.run_append]
    exact M2Delta.run_eq_of_forall_ne β (step (run s α) a) v hβv
  have hval : run s (α ++ a :: β) v = b.eff.val := by
    rw [hunch, ← hae, step, State.set_same, hab]
  show step (run s (α ++ a :: β)) b = run s (α ++ a :: β)
  exact State.set_eq_self (by
    show run s (α ++ a :: β) b.eff.var = b.eff.val
    rw [hbe]; exact hval)

/-! ### §2  The class: one reader per position, one action per precondition literal -/

/-- **One reader**: every action that writes `v` reads the fixed variable `u`. -/
def SingleReader (T : Task (Fin n)) (u v : Fin n) : Prop :=
  ∀ a ∈ T.acts, a.eff.var = v → a.pre.var = u

/-- **Gate-free at `v`**: at most one action writes `v` per precondition literal.  This is `NoGate`
restricted to the actions writing `v`, which is all the collision law needs. -/
def GateFreeOn (T : Task (Fin n)) (v : Fin n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.eff.var = v → b.eff.var = v → a.pre = b.pre → a = b

/-- The last step of `ρ` writing `u` or `v` writes `v`. -/
def DangleAt (u v : Fin n) (ρ : List (Action (Fin n))) : Prop :=
  ∃ (q : List (Action (Fin n))) (c : Action (Fin n)) (β : List (Action (Fin n))),
    ρ = q ++ c :: β ∧ c.eff.var = v ∧ (∀ z ∈ β, z.eff.var ≠ v) ∧ (∀ z ∈ β, z.eff.var ≠ u)

/-! ### §3  Plumbing -/

/-- Every step of a valid plan is an action of the task. -/
theorem mem_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ a ∈ π, a ∈ T.acts := by
  revert s
  induction π with
  | nil => intro s h a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro s h a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact ih h.2.2 a ha

/-- **THE USABLE (NO-COLLISION) FORM.**  In a task that is gate-free at `v`, two consecutive
`v`-writes cannot both read the same variable `u` unless `u` itself is written in between.  This is
the contrapositive of the gate dichotomy, and it is the form a counting argument consumes. -/
theorem same_reader_needs_reader_write {T : Task (Fin n)} {s : State (Fin n)} {v u : Fin n}
    (hgf : GateFreeOn T v) {α β γ : List (Action (Fin n))} {a b : Action (Fin n)}
    (hV : T.Valid s (α ++ a :: β ++ b :: γ))
    (hae : a.eff.var = v) (hbe : b.eff.var = v)
    (huv : u ≠ v) (hβv : ∀ z ∈ β, z.eff.var ≠ v) (hβu : ∀ z ∈ β, z.eff.var ≠ u)
    (hid : step (run s (α ++ a :: β)) b ≠ run s (α ++ a :: β)) :
    a.pre.var ≠ u ∨ b.pre.var ≠ u := by
  by_cases ha : a.pre.var = u
  · by_cases hb : b.pre.var = u
    · exfalso
      obtain ⟨hpre, hne⟩ :=
        gate_pair_of_same_reader hV hae hbe ha hb huv hβv hβu hid
      exact hne (hgf a (mem_of_valid (T := T) hV a (by simp)) b
        (mem_of_valid (T := T) hV b (by simp)) hae hbe hpre)
    · exact Or.inr hb
  · exact Or.inl ha

/-- A shortest plan has no no-op step, in the `NoIdle` form used by the counting induction. -/
theorem noIdle_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) : M2Delta.NoIdle T.init π := by
  have hnoop := Bounds.shortest_plan_no_noop T hsol hlen
  have key : ∀ (ρ : List (Action (Fin n))) (s : State (Fin n)),
      (∀ (i : ℕ) (hi : i < ρ.length), step (run s (ρ.take i)) (ρ[i]'hi) ≠ run s (ρ.take i)) →
      M2Delta.NoIdle s ρ := by
    intro ρ
    induction ρ with
    | nil => intro s _; exact trivial
    | cons a t ih =>
        intro s h
        refine ⟨?_, ih (step s a) ?_⟩
        · have h0 := h 0 (by simp)
          simpa only [run, List.take_zero, List.getElem_cons_zero] using h0
        · intro i hi
          have h1 := h (i + 1) (by simp; omega)
          rw [List.take_succ_cons] at h1
          simpa only [run, List.getElem_cons_succ] using h1
  exact key π T.init (fun i hi => hnoop i hi)

theorem wcnt_append_singleton (p : List (Action (Fin n))) (a : Action (Fin n)) (v : Fin n) :
    wcnt (p ++ [a]) v = wcnt p v + (if a.eff.var = v then 1 else 0) := by
  simp only [wcnt, List.filter_append, List.filter_cons, List.filter_nil, List.length_append,
    List.length_cons, List.length_nil]
  by_cases h : a.eff.var = v <;> simp [h]

theorem dangle_append {u v : Fin n} {p : List (Action (Fin n))} {a : Action (Fin n)}
    (h : DangleAt u v p) (hv : a.eff.var ≠ v) (hu : a.eff.var ≠ u) :
    DangleAt u v (p ++ [a]) := by
  obtain ⟨q, c, β, heq, hcv, h1, h2⟩ := h
  refine ⟨q, c, β ++ [a], by rw [heq]; simp, hcv, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h1 z hz
    · rw [List.mem_singleton.mp hz]; exact hv
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h2 z hz
    · rw [List.mem_singleton.mp hz]; exact hu

/-! ### §4  The counting induction -/

/-- **The two-part invariant** behind `wcnt_le_single_reader`.  For a valid no-idle plan: either the
last `u`-or-`v` write writes `u`, and then `wcnt v <= wcnt u`; or `wcnt v <= wcnt u + 1` always.
The first alternative fails exactly when a `v`-write is appended after a `v`-write with no `u`-write
in between, and that is where the collision law is used. -/
theorem wcnt_le_single_reader_aux {T : Task (Fin n)} {u v : Fin n}
    (hself : NoSelf T) (hsrc : SingleReader T u v) (hgf : GateFreeOn T v) (huv : u ≠ v) :
    ∀ (ρ : List (Action (Fin n))) (s : State (Fin n)), T.Valid s ρ → M2Delta.NoIdle s ρ →
      ((¬ DangleAt u v ρ) → wcnt ρ v ≤ wcnt ρ u) ∧ (wcnt ρ v ≤ wcnt ρ u + 1) := by
  intro ρ
  induction ρ using List.reverseRecOn with
  | nil =>
      intro s _ _
      refine ⟨?_, ?_⟩ <;> simp [wcnt_nil]
  | append_singleton p a ih =>
      intro s hvρ hidρ
      have hsplit := (Bounds.valid_append T s p [a]).1 (by simpa using hvρ)
      have hvp : T.Valid s p := hsplit.1
      have hva : T.Valid (run s p) [a] := hsplit.2
      have hmem : a ∈ T.acts := hva.1
      have hnidp : M2Delta.NoIdle s p := M2Delta.noIdle_append_left p [a] s (by simpa using hidρ)
      have hnida : step (run s p) a ≠ run s p :=
        (M2Delta.noIdle_append_right p [a] s (by simpa using hidρ)).1
      obtain ⟨ih1, ih2⟩ := ih s hvp hnidp
      by_cases hA : a.eff.var = v
      · have hvc : wcnt (p ++ [a]) v = wcnt p v + 1 := by
          rw [wcnt_append_singleton, if_pos hA]
        have huc : wcnt (p ++ [a]) u = wcnt p u := by
          rw [wcnt_append_singleton, if_neg (fun h => huv (h.symm.trans hA))]
          omega
        have hkey : wcnt p v ≤ wcnt p u := by
          by_cases hD : DangleAt u v p
          · obtain ⟨q, c, β, heq, hcv, h1, h2⟩ := hD
            have hVq : T.Valid s (q ++ c :: β ++ a :: ([] : List (Action (Fin n)))) := by
              have he : p ++ [a] = q ++ c :: β ++ a :: ([] : List (Action (Fin n))) := by
                simp [heq, List.append_assoc]
              rw [← he]; exact hvρ
            have hcT : c ∈ T.acts := by
              have h := ((Bounds.valid_append T s (q ++ c :: β) [a]).1 hVq).1
              have h2' : T.Valid (run s q) (c :: β) :=
                ((Bounds.valid_append T s q (c :: β)).1 h).2
              exact h2'.1
            have hpre_eq : c.pre = a.pre :=
              pre_eq_of_same_reader (T := T) (s := s) (α := q) (β := β) (γ := [])
                hVq hcv hA (hsrc c hcT hcv) (hsrc a hmem hA) huv h2
            have hca : c = a := hgf c hcT a hmem hcv hA hpre_eq
            have hunch : run s (q ++ c :: β) v = step (run s q) c v := by
              rw [Bounds.run_append]
              exact M2Delta.run_eq_of_forall_ne β (step (run s q) c) v h1
            have hval : run s p v = a.eff.val := by
              have h1' : run s p v = run s (q ++ c :: β) v := by rw [heq]
              rw [h1', hunch, ← hcv, step, State.set_same, hca]
            have hidle : step (run s p) a = run s p := by
              show (run s p).set a.eff = run s p
              exact State.set_eq_self (by
                show run s p a.eff.var = a.eff.val
                rw [hA]; exact hval)
            exact absurd hidle hnida
          · exact ih1 hD
        constructor
        · -- the last `u`-or-`v` write of `p ++ [a]` is this `v`-write, so `DangleAt` holds
          intro hnd
          exact absurd ⟨p, a, [], rfl, hA, by simp, by simp⟩ hnd
        · rw [hvc, huc]; omega
      · by_cases hB : a.eff.var = u
        · have hvc : wcnt (p ++ [a]) v = wcnt p v := by
            rw [wcnt_append_singleton, if_neg hA]; omega
          have huc : wcnt (p ++ [a]) u = wcnt p u + 1 := by
            rw [wcnt_append_singleton, if_pos hB]
          refine ⟨fun _ => ?_, ?_⟩
          · rw [hvc, huc]; omega
          · rw [hvc, huc]; omega
        · have hvc : wcnt (p ++ [a]) v = wcnt p v := by
            rw [wcnt_append_singleton, if_neg hA]; omega
          have huc : wcnt (p ++ [a]) u = wcnt p u := by
            rw [wcnt_append_singleton, if_neg hB]; omega
          refine ⟨fun hnd => ?_, ?_⟩
          · rw [hvc, huc]
            exact ih1 (fun hD => hnd (dangle_append hD hA hB))
          · rw [hvc, huc]; omega

/-- **THE PAYMENT LAW OF DENSE WRITING.**  If every action writing `v` reads the single variable `u`,
at most one action writes `v` per precondition literal, and no action writes the variable it reads,
then EVERY shortest plan satisfies `wcnt pi v <= wcnt pi u + 1`. -/
theorem wcnt_le_single_reader {T : Task (Fin n)} {u v : Fin n}
    (hself : NoSelf T) (hsrc : SingleReader T u v) (hgf : GateFreeOn T v)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = minLen T) :
    wcnt π v ≤ wcnt π u + 1 := by
  classical
  by_cases hex : ∃ a ∈ T.acts, a.eff.var = v
  · obtain ⟨a₀, ha₀, he₀⟩ := hex
    have huv : u ≠ v := by
      intro h
      exact hself a₀ ha₀ (by rw [hsrc a₀ ha₀ he₀, h, he₀])
    exact (wcnt_le_single_reader_aux hself hsrc hgf huv π T.init hsol.1
      (noIdle_of_shortest hsol hlen)).2
  · have hzero : wcnt π v = 0 := wcnt_eq_zero_of_no_write π v (by
      intro a ha hav
      exact hex ⟨a, mem_of_valid (T := T) hsol.1 a ha, hav⟩)
    rw [hzero]; omega

/-- **THE COLD-SOURCE CASE.**  Same hypotheses, and in addition the plan never writes `u`: then `v`
is written AT MOST ONCE.  (Companion of `M5Refeed.wcnt_le_one_of_no_dep`: a cold source of `v`
buys one write, not two.) -/
theorem wcnt_le_one_of_cold_single_reader {T : Task (Fin n)} {u v : Fin n}
    (hself : NoSelf T) (hsrc : SingleReader T u v) (hgf : GateFreeOn T v)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hcold : wcnt π u = 0) : wcnt π v ≤ 1 := by
  have h := wcnt_le_single_reader hself hsrc hgf hsol hlen
  omega


/-! ### §5  The engine at `n = 9` and `n = 10`: the per-neighbour readings are FALSE -/

/-- The number of steps of `π` that write `v` reading `u`. -/
def rcount (π : List (Action (Fin n))) (v u : Fin n) : ℕ :=
  (π.filter (fun a => a.eff.var = v ∧ a.pre.var = u)).length

/-- The reader sequence of the `v`-writes of a plan. -/
def readerSeq (π : List (Action (Fin n))) (v : Fin n) : List (Fin n) :=
  (π.filter (fun a => a.eff.var = v)).map (fun a => a.pre.var)

/-- No two adjacent entries of a list are equal (as a `Bool` computation). -/
def noAdjDupB : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => (x != y) && noAdjDupB (y :: t)

namespace Eng9

abbrev T : Task (Fin 9) := EngCert9.T
abbrev plan : List (Action (Fin 9)) := EngCert9.plan

/-- The certified `n = 9` engine is self-read-free. -/
theorem noSelf : NoSelf T := by unfold NoSelf; decide

/-- The plan of the module is a shortest plan (`minLen = 65`). -/
theorem plan_shortest : plan.length = minLen T := by
  rw [EngCert9.plan_len, EngCert9.T_minLen]

theorem plan_solves : T.Solves plan := EngCert9.plan_solves

/-- `23` writes of variable `4` in a `65`-step shortest plan. -/
theorem wcnt_four : wcnt plan 4 = 23 := by decide

/-- Variable `4` has only `4` readers: `srcSet = {0,1,2,3}`. -/
theorem srcSet_four_card : (M5Refeed.srcSet T 4).card = 4 := by decide

/-- Only `4` distinct actions write variable `4`. -/
theorem writers_four_card : (T.acts.filter (fun a => a.eff.var = 4)).card = 4 := by decide

/-- **The extremal variable is gate-free**: its four writers have four distinct precondition
literals, so the collision law applies to it and every consecutive pair of its writes reads
different variables. -/
theorem gateFree_at_four : GateFreeOn T 4 := by unfold GateFreeOn; decide

/-- **Calibration of the collision law on the extremal family**: the reader sequence of the `23`
writes of variable `4` has no two adjacent entries equal.  (Gate-freeness forces exactly this,
by `gate_pair_of_same_reader`.) -/
theorem readers_noAdjDup : noAdjDupB (readerSeq plan 4) = true := by decide

/-- **(c) is FALSE at `u = 3`**: `8` writes of `4` read variable `3`, while `3` itself is written
only `5` times, so the "each repeat needs a re-write of the reader" bound `1 + wcnt 3` is `6 < 8`. -/
theorem reader_block_bound_false : 1 + wcnt plan 3 < rcount plan 4 3 := by decide

/-- **(a) is FALSE at `n = 9`**: `23 > 4 * 4 = 16`.**  A `NoSelf` task with a shortest plan that
writes one variable more than `4 * #srcSet` times. -/
theorem per_reader_false :
    4 * (M5Refeed.srcSet T 4).card < wcnt plan 4 := by
  rw [srcSet_four_card, wcnt_four]; decide

/-- **(b) is FALSE at `n = 9`**: `23 > 4 * 4`, i.e. more than four writes per action. -/
theorem per_action_false :
    4 * (T.acts.filter (fun a => a.eff.var = 4)).card < wcnt plan 4 := by
  rw [writers_four_card, wcnt_four]; decide

/-- The packaged negative: **a self-read-free `n = 9` task whose shortest plan writes one
variable more than `4 * #srcSet` times.** -/
theorem exists_per_reader_violation :
    ∃ (T : Task (Fin 9)) (π : List (Action (Fin 9))) (v : Fin 9),
      NoSelf T ∧ T.Solves π ∧ π.length = minLen T ∧
        4 * (M5Refeed.srcSet T v).card < wcnt π v :=
  ⟨T, plan, 4, noSelf, plan_solves, plan_shortest, per_reader_false⟩

end Eng9

namespace Eng10

abbrev T : Task (Fin 10) := EngCert10.T
abbrev plan : List (Action (Fin 10)) := EngCert10.plan

theorem noSelf : NoSelf T := by unfold NoSelf; decide

theorem plan_shortest : plan.length = minLen T := by
  rw [EngCert10.plan_len, EngCert10.T_minLen]

theorem plan_solves : T.Solves plan := EngCert10.plan_solves

theorem wcnt_four : wcnt plan 4 = 27 := by decide

theorem srcSet_four_card : (M5Refeed.srcSet T 4).card = 4 := by decide

theorem writers_four_card : (T.acts.filter (fun a => a.eff.var = 4)).card = 4 := by decide

theorem gateFree_at_four : GateFreeOn T 4 := by unfold GateFreeOn; decide

theorem readers_noAdjDup : noAdjDupB (readerSeq plan 4) = true := by decide

theorem reader_block_bound_false : 1 + wcnt plan 3 < rcount plan 4 3 := by decide

/-- **(a) at `n = 10`**: `27 > 4 * 4 = 16`.  Two rungs, same conclusion. -/
theorem per_reader_false :
    4 * (M5Refeed.srcSet T 4).card < wcnt plan 4 := by
  rw [srcSet_four_card, wcnt_four]; decide

theorem per_action_false :
    4 * (T.acts.filter (fun a => a.eff.var = 4)).card < wcnt plan 4 := by
  rw [writers_four_card, wcnt_four]; decide

theorem exists_per_reader_violation :
    ∃ (T : Task (Fin 10)) (π : List (Action (Fin 10))) (v : Fin 10),
      NoSelf T ∧ T.Solves π ∧ π.length = minLen T ∧
        4 * (M5Refeed.srcSet T v).card < wcnt π v :=
  ⟨T, plan, 4, noSelf, plan_solves, plan_shortest, per_reader_false⟩

end Eng10

namespace Eng11

abbrev T : Task (Fin 11) := EngCert11.T
abbrev plan : List (Action (Fin 11)) := EngCert11.plan

theorem noSelf : NoSelf T := by unfold NoSelf; decide

theorem plan_shortest : plan.length = minLen T := by
  rw [EngCert11.plan_len, EngCert11.T_minLen]

theorem plan_solves : T.Solves plan := EngCert11.plan_solves

theorem wcnt_four : wcnt plan 4 = 31 := by decide

theorem srcSet_four_card : (M5Refeed.srcSet T 4).card = 4 := by decide

theorem writers_four_card : (T.acts.filter (fun a => a.eff.var = 4)).card = 4 := by decide

theorem gateFree_at_four : GateFreeOn T 4 := by unfold GateFreeOn; decide

theorem readers_noAdjDup : noAdjDupB (readerSeq plan 4) = true := by decide

theorem reader_block_bound_false : 1 + wcnt plan 3 < rcount plan 4 3 := by decide

/-- **(a) at `n = 11`**: `31 > 4 * 4 = 16`.  Third rung, same conclusion. -/
theorem per_reader_false :
    4 * (M5Refeed.srcSet T 4).card < wcnt plan 4 := by
  rw [srcSet_four_card, wcnt_four]; decide

theorem per_action_false :
    4 * (T.acts.filter (fun a => a.eff.var = 4)).card < wcnt plan 4 := by
  rw [writers_four_card, wcnt_four]; decide

theorem exists_per_reader_violation :
    ∃ (T : Task (Fin 11)) (π : List (Action (Fin 11))) (v : Fin 11),
      NoSelf T ∧ T.Solves π ∧ π.length = minLen T ∧
        4 * (M5Refeed.srcSet T v).card < wcnt π v :=
  ⟨T, plan, 4, noSelf, plan_solves, plan_shortest, per_reader_false⟩

end Eng11

end M8Collision
end Strips11

/-! ### Audit (inside the file, as the standing rule requires) -/
#print axioms Strips11.M8Collision.pre_eq_of_same_reader
#print axioms Strips11.M8Collision.gate_pair_of_same_reader
#print axioms Strips11.M8Collision.same_reader_needs_reader_write
#print axioms Strips11.M8Collision.mem_of_valid
#print axioms Strips11.M8Collision.noIdle_of_shortest
#print axioms Strips11.M8Collision.dangle_append
#print axioms Strips11.M8Collision.wcnt_le_single_reader_aux
#print axioms Strips11.M8Collision.wcnt_le_single_reader
#print axioms Strips11.M8Collision.wcnt_le_one_of_cold_single_reader
#print axioms Strips11.M8Collision.Eng9.noSelf
#print axioms Strips11.M8Collision.Eng9.plan_shortest
#print axioms Strips11.M8Collision.Eng9.wcnt_four
#print axioms Strips11.M8Collision.Eng9.srcSet_four_card
#print axioms Strips11.M8Collision.Eng9.writers_four_card
#print axioms Strips11.M8Collision.Eng9.gateFree_at_four
#print axioms Strips11.M8Collision.Eng9.readers_noAdjDup
#print axioms Strips11.M8Collision.Eng9.reader_block_bound_false
#print axioms Strips11.M8Collision.Eng9.per_reader_false
#print axioms Strips11.M8Collision.Eng9.per_action_false
#print axioms Strips11.M8Collision.Eng9.exists_per_reader_violation
#print axioms Strips11.M8Collision.Eng10.noSelf
#print axioms Strips11.M8Collision.Eng10.plan_shortest
#print axioms Strips11.M8Collision.Eng10.wcnt_four
#print axioms Strips11.M8Collision.Eng10.srcSet_four_card
#print axioms Strips11.M8Collision.Eng10.writers_four_card
#print axioms Strips11.M8Collision.Eng10.gateFree_at_four
#print axioms Strips11.M8Collision.Eng10.readers_noAdjDup
#print axioms Strips11.M8Collision.Eng10.reader_block_bound_false
#print axioms Strips11.M8Collision.Eng10.per_reader_false
#print axioms Strips11.M8Collision.Eng10.per_action_false
#print axioms Strips11.M8Collision.Eng10.exists_per_reader_violation
#print axioms Strips11.M8Collision.Eng11.noSelf
#print axioms Strips11.M8Collision.Eng11.plan_shortest
#print axioms Strips11.M8Collision.Eng11.wcnt_four
#print axioms Strips11.M8Collision.Eng11.srcSet_four_card
#print axioms Strips11.M8Collision.Eng11.writers_four_card
#print axioms Strips11.M8Collision.Eng11.gateFree_at_four
#print axioms Strips11.M8Collision.Eng11.readers_noAdjDup
#print axioms Strips11.M8Collision.Eng11.reader_block_bound_false
#print axioms Strips11.M8Collision.Eng11.per_reader_false
#print axioms Strips11.M8Collision.Eng11.per_action_false
#print axioms Strips11.M8Collision.Eng11.exists_per_reader_violation
