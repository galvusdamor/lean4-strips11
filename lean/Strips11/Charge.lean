/-
  DIRECTION 2 (charge on traversal / re-preparation accounting), member m8, swarm `smw93opsu`.

  WHAT THIS FILE DOES.  It makes the re-preparation accounting of `CoreRank` exact, shows that it is
  vacuous in the class it was aimed at, and certifies the extremal values it is tested on.

  (1) THE FRONTIER CLASS HAS NO NON-CYCLE STEP.  If the read->write digraph `D` is strongly
      connected on its own edges (`StrongDep`), every action traverses an edge lying on a `D`-cycle
      (`edge_on_cycle`); and in a task with no self-read action the number of cycle traversals of a
      valid plan equals its length (`traversal_count_eq_length`).  So "charge each cycle traversal,
      then bound the number of traversals" is not a relaxation of the problem: it charges every step.
      `G4.strongDep_gateT4` puts `gateT 4` itself in that class, so the class is not empty of
      extremal families.

  (2) THE LEDGER IS PAID IN THE SAME CURRENCY.  A shortest plan is no-op-free, so the same action
      cannot be used twice with no intervening write of its effect variable
      (`same_action_needs_effect_write`).  Every "re-preparation" charge is therefore a step of the
      same plan, and nothing beyond the identity `length = sum of edge multiplicities` follows.

  (3) RE-PREPARATION IS FREE, ON CERTIFIED SHORTEST PLANS.  `gateT` is the closed track with the
      three-action gate; `GateTrack` proves only `2 * minLen <= n(n+3)` and records the exact values
      as external breadth-first-search output.  Here `G4.minLen_eq` certifies `minLen (gateT 4) = 19`
      (`n = 5`) and `G6.minLen_eq` certifies `minLen (gateT 6) = 34` (`n = 7`) inside Lean.
      In the certified 34-step shortest plan of `gateT 6` the gate edge `6 -> 0` is traversed SEVEN
      times, at positions `1, 8, 11, 15, 24, 26, 33`.  The traversals at `24` and `26` are two steps
      apart; the single step between them writes `x 1`, so it touches NEITHER endpoint of the edge,
      and the gate guard `x 6 = false` holds at both (it is never re-established).  The same happens
      on `gateT 4` at positions `11` and `13`.  Hence "each traversal of a cycle edge costs at least
      `k >= 2` steps of re-preparation" is FALSE on shortest plans of an extremal family; the only
      universally true charge is `k = 1`, i.e. the trivial `length >= 2 * traversals - 1`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.GateTrack
import Strips11.Path6
import Strips11.DetEffect
import Strips11.M10Tent

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11
namespace M8Charge

open Strips11.ACap
open Strips11.M4Gate
open Strips11.Witness

variable {n : ℕ}

/-! ### §1  The frontier class has no non-cycle step -/

/-- The class the charging problem is about: `D` is strongly connected on its own edges. -/
def StrongDep (T : Task (Fin n)) : Prop :=
  ∀ u v : Fin n, Dep T u v → Relation.TransGen (Dep T) v u

/-- In that class every action traverses an edge that lies on a dependency cycle. -/
theorem edge_on_cycle {T : Task (Fin n)} (hsc : StrongDep T) {a : Action (Fin n)}
    (ha : a ∈ T.acts) : Relation.TransGen (Dep T) a.eff.var a.pre.var :=
  hsc a.pre.var a.eff.var ⟨a, ha, rfl, rfl⟩

/-- Consequently, in a task with no self-read action, EVERY step of a valid plan is a cycle
traversal: the number of cycle traversals equals the length of the plan. -/
theorem traversal_count_eq_length {T : Task (Fin n)}
    (hself : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) :
    (π.filter (fun a => a.pre.var ≠ a.eff.var)).length = π.length := by
  have h : π.filter (fun a => a.pre.var ≠ a.eff.var) = π := by
    refine List.filter_eq_self.mpr ?_
    intro a ha
    simp [hself a (mem_acts_of_valid hval a ha)]
  rw [h]

/-! ### §2  The ledger is paid in the same currency -/

/-- A shortest plan cannot use the same action twice with no intervening write of its effect
variable: the "re-preparation" of a traversal is a step of the same plan, so charging it buys
nothing.  This is `DetEffect.val_ne_of_block` at `a = b`. -/
theorem same_action_needs_effect_write {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T)
    {π₁ σ π₂ : List (Action (Fin n))} {a : Action (Fin n)}
    (hdec : π = π₁ ++ a :: σ ++ a :: π₂)
    (hσ : ∀ c ∈ σ, c.eff.var ≠ a.eff.var) : False :=
  DetEffect.val_ne_of_block (DetEffect.noOpFree_of_shortest hπ hlen) hdec rfl hσ rfl

/-! ### §3  `gateT 4`: dependency cycle, exact `minLen`, and the witness -/

namespace G4

abbrev St := State (Fin 5)

/-- The five dependency edges of `gateT 4` (the copy edges and the gate edge) and their
back-paths: `D` contains the `5`-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 0`. -/
theorem dep_0_1 : Dep (gateT 4) ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_2 : Dep (gateT 4) ⟨1, by omega⟩ ⟨2, by omega⟩ :=
  ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_3 : Dep (gateT 4) ⟨2, by omega⟩ ⟨3, by omega⟩ :=
  ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_4 : Dep (gateT 4) ⟨3, by omega⟩ ⟨4, by omega⟩ :=
  ⟨⟨⟨3, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_0 : Dep (gateT 4) ⟨4, by omega⟩ ⟨0, by omega⟩ :=
  ⟨⟨⟨4, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem tg_1_0 : Relation.TransGen (Dep (gateT 4)) ⟨1, by omega⟩ ⟨0, by omega⟩ :=
  (((Relation.TransGen.single dep_1_2).tail dep_2_3).tail dep_3_4).tail dep_4_0
theorem tg_2_1 : Relation.TransGen (Dep (gateT 4)) ⟨2, by omega⟩ ⟨1, by omega⟩ :=
  (((Relation.TransGen.single dep_2_3).tail dep_3_4).tail dep_4_0).tail dep_0_1
theorem tg_3_2 : Relation.TransGen (Dep (gateT 4)) ⟨3, by omega⟩ ⟨2, by omega⟩ :=
  (((Relation.TransGen.single dep_3_4).tail dep_4_0).tail dep_0_1).tail dep_1_2
theorem tg_4_3 : Relation.TransGen (Dep (gateT 4)) ⟨4, by omega⟩ ⟨3, by omega⟩ :=
  (((Relation.TransGen.single dep_4_0).tail dep_0_1).tail dep_1_2).tail dep_2_3
theorem tg_0_4 : Relation.TransGen (Dep (gateT 4)) ⟨0, by omega⟩ ⟨4, by omega⟩ :=
  (((Relation.TransGen.single dep_0_1).tail dep_1_2).tail dep_2_3).tail dep_3_4

/-- The exact distance from each state to the unique goal state.  The table was computed outside
Lean by backward breadth-first search and every entry is re-checked here by kernel evaluation;
`999` marks a state with no path to the goal. -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
        (if s ⟨1, by omega⟩ then
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        999
       else
        11)
       else
        (if s ⟨4, by omega⟩ then
        13
       else
        12))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        15
       else
        6)
       else
        (if s ⟨4, by omega⟩ then
        14
       else
        13)))
       else
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        17
       else
        8)
       else
        (if s ⟨4, by omega⟩ then
        0
       else
        9))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        16
       else
        7)
       else
        (if s ⟨4, by omega⟩ then
        15
       else
        14))))
       else
        (if s ⟨1, by omega⟩ then
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        19
       else
        10)
       else
        (if s ⟨4, by omega⟩ then
        2
       else
        11))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        4
       else
        5)
       else
        (if s ⟨4, by omega⟩ then
        3
       else
        12)))
       else
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        18
       else
        9)
       else
        (if s ⟨4, by omega⟩ then
        1
       else
        10))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        17
       else
        8)
       else
        (if s ⟨4, by omega⟩ then
        16
       else
        15)))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (gateT 4).goal, s.Sat l) → rho s = 0 := by
  decide

/-- The action list of `gateT 4`, explicitly. -/
def gtList : List (Action (Fin 5)) :=
  [⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩,
   ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, false⟩, ⟨3, false⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩,
   ⟨⟨3, false⟩, ⟨4, false⟩⟩, ⟨⟨3, true⟩, ⟨4, true⟩⟩,
   ⟨⟨4, false⟩, ⟨0, false⟩⟩, ⟨⟨4, false⟩, ⟨0, true⟩⟩, ⟨⟨4, true⟩, ⟨0, true⟩⟩]

theorem gtList_complete : ∀ a ∈ (gateT 4).acts, a ∈ gtList := by
  intro a ha
  have hcast : (gateT 4).acts = acts 4 := rfl
  rw [hcast] at ha
  unfold acts at ha
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨⟨u, b⟩, -, rfl⟩ := Finset.mem_image.mp h
    fin_cases u <;> cases b <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide

/-- Every action of `gateT 4` traverses one of the five cycle edges. -/
theorem gtList_edges :
    ∀ a ∈ gtList, ((a.pre.var, a.eff.var) : Fin 5 × Fin 5) ∈
      [(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩),
       (⟨2, by omega⟩, ⟨3, by omega⟩), (⟨3, by omega⟩, ⟨4, by omega⟩),
       (⟨4, by omega⟩, ⟨0, by omega⟩)] := by
  decide

/-- **`gateT 4` is in the frontier class**: its dependency digraph is the single `5`-cycle. -/
theorem strongDep_gateT4 : StrongDep (gateT 4) := by
  intro u v h
  obtain ⟨a, ha, h1, h2⟩ := h
  rw [← h1, ← h2]
  have hmem := gtList_edges a (gtList_complete a ha)
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2, e1]; exact tg_1_0
  · rw [e2, e1]; exact tg_2_1
  · rw [e2, e1]; exact tg_3_2
  · rw [e2, e1]; exact tg_4_3
  · rw [e2, e1]; exact tg_0_4

theorem rho_step_aux :
    gtList.all (fun a => decide (∀ s : St, s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 5)) (s : St),
    a ∈ (gateT 4).acts → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a : Action (Fin 5), a ∈ gtList → ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha'
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha')
  exact h1 a (gtList_complete a ha) s hs

/-- **The potential induction**: `rho` lower-bounds the length of every solving plan. -/
theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 5))), (gateT 4).Valid s π →
      (∀ l ∈ (gateT 4).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 := rho_step a s ha hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- The exact shortest plan of `gateT 4`, 19 actions, found by breadth-first search outside Lean. -/
def planL : List (Action (Fin 5)) :=
  [⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨4, true⟩, ⟨0, true⟩⟩,
    ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨2, false⟩, ⟨3, false⟩⟩,
    ⟨⟨0, true⟩, ⟨1, true⟩⟩,
    ⟨⟨3, false⟩, ⟨4, false⟩⟩,
    ⟨⟨4, false⟩, ⟨0, false⟩⟩,
    ⟨⟨1, true⟩, ⟨2, true⟩⟩,
    ⟨⟨2, true⟩, ⟨3, true⟩⟩,
    ⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨4, false⟩, ⟨0, true⟩⟩,
    ⟨⟨0, true⟩, ⟨1, true⟩⟩,
    ⟨⟨4, false⟩, ⟨0, false⟩⟩,
    ⟨⟨3, true⟩, ⟨4, true⟩⟩,
    ⟨⟨2, false⟩, ⟨3, false⟩⟩,
    ⟨⟨1, true⟩, ⟨2, true⟩⟩,
    ⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨4, true⟩, ⟨0, true⟩⟩]

theorem planL_solves : (gateT 4).Solves planL := by
  decide

theorem planL_length : planL.length = 19 := by
  decide

theorem rho_init : rho (gateT 4).init = 19 := by
  decide

/-- **`19 <= minLen (gateT 4)`** -/
theorem minLen_ge : 19 ≤ minLen (gateT 4) := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec ⟨planL, planL_solves⟩
  have h := length_lower_aux (gateT 4).init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (gateT 4) <= 19`** -/
theorem minLen_le : minLen (gateT 4) ≤ 19 := by
  have h := Witness.minLen_le planL_solves
  rw [planL_length] at h
  exact h

/-- **`minLen (gateT 4) = 19`** -- the closed track with the three-action gate at `n = 5`. -/
theorem minLen_eq : minLen (gateT 4) = 19 := le_antisymm minLen_le minLen_ge

/-- The gate edge `4 -> 0` is traversed five times, at positions `1, 6, 11, 13, 18`. -/
theorem gate_positions :
    ((List.finRange planL.length).filter
      (fun i => (planL.get i).pre.var = ⟨4, by omega⟩ ∧
        (planL.get i).eff.var = ⟨0, by omega⟩)).map (fun i => i.val) = [1, 6, 11, 13, 18] := by
  decide

/-- The single step between the gate traversals at positions `11` and `13` writes `x 1`. -/
theorem middle_step_writes_one :
    (planL.get ⟨12, by decide⟩).eff.var = ⟨1, by omega⟩ := by
  decide

/-- The gate guard `x 4 = false` holds at BOTH traversals: it is never re-established. -/
theorem gate_guard_holds_both :
    (run (gateT 4).init (planL.take 11)) ⟨4, by omega⟩ = false ∧
    (run (gateT 4).init (planL.take 13)) ⟨4, by omega⟩ = false := by
  decide

/-- The two traversals write DIFFERENT values, and that is the only reason the second one is not
idle: `x 4` is not written between them, so the guard never drops. -/
theorem gate_traversals_write_both :
    (planL.get ⟨11, by decide⟩) = (⟨⟨4, false⟩, ⟨0, true⟩⟩ : Action (Fin 5)) ∧
    (planL.get ⟨13, by decide⟩) = (⟨⟨4, false⟩, ⟨0, false⟩⟩ : Action (Fin 5)) := by
  decide

end G4

/-! ### §4  `gateT 6`: the same, at `n = 7`, with `minLen = 34` -/

namespace G6

abbrev St := State (Fin 7)

/-- The seven dependency edges of `gateT 6` and the back-paths making `D` the `7`-cycle
`0 -> 1 -> ... -> 6 -> 0`. -/
theorem dep_0_1 : Dep (gateT 6) ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_1_2 : Dep (gateT 6) ⟨1, by omega⟩ ⟨2, by omega⟩ :=
  ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_2_3 : Dep (gateT 6) ⟨2, by omega⟩ ⟨3, by omega⟩ :=
  ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_3_4 : Dep (gateT 6) ⟨3, by omega⟩ ⟨4, by omega⟩ :=
  ⟨⟨⟨3, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_4_5 : Dep (gateT 6) ⟨4, by omega⟩ ⟨5, by omega⟩ :=
  ⟨⟨⟨4, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_5_6 : Dep (gateT 6) ⟨5, by omega⟩ ⟨6, by omega⟩ :=
  ⟨⟨⟨5, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem dep_6_0 : Dep (gateT 6) ⟨6, by omega⟩ ⟨0, by omega⟩ :=
  ⟨⟨⟨6, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem tg_1_0 : Relation.TransGen (Dep (gateT 6)) ⟨1, by omega⟩ ⟨0, by omega⟩ :=
  (((((Relation.TransGen.single dep_1_2).tail dep_2_3).tail dep_3_4).tail dep_4_5).tail dep_5_6).tail dep_6_0
theorem tg_2_1 : Relation.TransGen (Dep (gateT 6)) ⟨2, by omega⟩ ⟨1, by omega⟩ :=
  (((((Relation.TransGen.single dep_2_3).tail dep_3_4).tail dep_4_5).tail dep_5_6).tail dep_6_0).tail dep_0_1
theorem tg_3_2 : Relation.TransGen (Dep (gateT 6)) ⟨3, by omega⟩ ⟨2, by omega⟩ :=
  (((((Relation.TransGen.single dep_3_4).tail dep_4_5).tail dep_5_6).tail dep_6_0).tail dep_0_1).tail dep_1_2
theorem tg_4_3 : Relation.TransGen (Dep (gateT 6)) ⟨4, by omega⟩ ⟨3, by omega⟩ :=
  (((((Relation.TransGen.single dep_4_5).tail dep_5_6).tail dep_6_0).tail dep_0_1).tail dep_1_2).tail dep_2_3
theorem tg_5_4 : Relation.TransGen (Dep (gateT 6)) ⟨5, by omega⟩ ⟨4, by omega⟩ :=
  (((((Relation.TransGen.single dep_5_6).tail dep_6_0).tail dep_0_1).tail dep_1_2).tail dep_2_3).tail dep_3_4
theorem tg_6_5 : Relation.TransGen (Dep (gateT 6)) ⟨6, by omega⟩ ⟨5, by omega⟩ :=
  (((((Relation.TransGen.single dep_6_0).tail dep_0_1).tail dep_1_2).tail dep_2_3).tail dep_3_4).tail dep_4_5
theorem tg_0_6 : Relation.TransGen (Dep (gateT 6)) ⟨0, by omega⟩ ⟨6, by omega⟩ :=
  (((((Relation.TransGen.single dep_0_1).tail dep_1_2).tail dep_2_3).tail dep_3_4).tail dep_4_5).tail dep_5_6

/-- The exact distance from each state to the unique goal state (backward breadth-first search
outside Lean; `999` marks no path to the goal). -/
def rho (s : St) : ℕ :=
  (if s ⟨0, by omega⟩ then
        (if s ⟨1, by omega⟩ then
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        999
       else
        22)
       else
        (if s ⟨6, by omega⟩ then
        24
       else
        23))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        26
       else
        13)
       else
        (if s ⟨6, by omega⟩ then
        25
       else
        24)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        28
       else
        15)
       else
        (if s ⟨6, by omega⟩ then
        17
       else
        16))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        27
       else
        14)
       else
        (if s ⟨6, by omega⟩ then
        26
       else
        25))))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        30
       else
        17)
       else
        (if s ⟨6, by omega⟩ then
        19
       else
        18))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        21
       else
        8)
       else
        (if s ⟨6, by omega⟩ then
        20
       else
        19)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        29
       else
        16)
       else
        (if s ⟨6, by omega⟩ then
        18
       else
        17))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        28
       else
        15)
       else
        (if s ⟨6, by omega⟩ then
        27
       else
        26)))))
       else
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        32
       else
        19)
       else
        (if s ⟨6, by omega⟩ then
        21
       else
        20))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        23
       else
        10)
       else
        (if s ⟨6, by omega⟩ then
        22
       else
        21)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        25
       else
        12)
       else
        (if s ⟨6, by omega⟩ then
        0
       else
        13))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        24
       else
        11)
       else
        (if s ⟨6, by omega⟩ then
        23
       else
        22))))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        31
       else
        18)
       else
        (if s ⟨6, by omega⟩ then
        20
       else
        19))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        22
       else
        9)
       else
        (if s ⟨6, by omega⟩ then
        21
       else
        20)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        30
       else
        17)
       else
        (if s ⟨6, by omega⟩ then
        19
       else
        18))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        29
       else
        16)
       else
        (if s ⟨6, by omega⟩ then
        28
       else
        27))))))
       else
        (if s ⟨1, by omega⟩ then
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        34
       else
        21)
       else
        (if s ⟨6, by omega⟩ then
        23
       else
        22))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        25
       else
        12)
       else
        (if s ⟨6, by omega⟩ then
        24
       else
        23)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        27
       else
        14)
       else
        (if s ⟨6, by omega⟩ then
        2
       else
        15))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        26
       else
        13)
       else
        (if s ⟨6, by omega⟩ then
        25
       else
        24))))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        29
       else
        16)
       else
        (if s ⟨6, by omega⟩ then
        4
       else
        17))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        6
       else
        7)
       else
        (if s ⟨6, by omega⟩ then
        5
       else
        18)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        28
       else
        15)
       else
        (if s ⟨6, by omega⟩ then
        3
       else
        16))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        27
       else
        14)
       else
        (if s ⟨6, by omega⟩ then
        26
       else
        25)))))
       else
        (if s ⟨2, by omega⟩ then
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        33
       else
        20)
       else
        (if s ⟨6, by omega⟩ then
        22
       else
        21))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        24
       else
        11)
       else
        (if s ⟨6, by omega⟩ then
        23
       else
        22)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        26
       else
        13)
       else
        (if s ⟨6, by omega⟩ then
        1
       else
        14))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        25
       else
        12)
       else
        (if s ⟨6, by omega⟩ then
        24
       else
        23))))
       else
        (if s ⟨3, by omega⟩ then
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        32
       else
        19)
       else
        (if s ⟨6, by omega⟩ then
        21
       else
        20))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        23
       else
        10)
       else
        (if s ⟨6, by omega⟩ then
        22
       else
        21)))
       else
        (if s ⟨4, by omega⟩ then
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        31
       else
        18)
       else
        (if s ⟨6, by omega⟩ then
        20
       else
        19))
       else
        (if s ⟨5, by omega⟩ then
        (if s ⟨6, by omega⟩ then
        30
       else
        17)
       else
        (if s ⟨6, by omega⟩ then
        29
       else
        28)))))))

theorem rho_goal : ∀ s : St, (∀ l ∈ (gateT 6).goal, s.Sat l) → rho s = 0 := by
  decide

def gtList : List (Action (Fin 7)) :=
  [⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩,
   ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, false⟩, ⟨3, false⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩,
   ⟨⟨3, false⟩, ⟨4, false⟩⟩, ⟨⟨3, true⟩, ⟨4, true⟩⟩,
   ⟨⟨4, false⟩, ⟨5, false⟩⟩, ⟨⟨4, true⟩, ⟨5, true⟩⟩,
   ⟨⟨5, false⟩, ⟨6, false⟩⟩, ⟨⟨5, true⟩, ⟨6, true⟩⟩,
   ⟨⟨6, false⟩, ⟨0, false⟩⟩, ⟨⟨6, false⟩, ⟨0, true⟩⟩, ⟨⟨6, true⟩, ⟨0, true⟩⟩]

theorem gtList_complete : ∀ a ∈ (gateT 6).acts, a ∈ gtList := by
  intro a ha
  have hcast : (gateT 6).acts = acts 6 := rfl
  rw [hcast] at ha
  unfold acts at ha
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨⟨u, b⟩, -, rfl⟩ := Finset.mem_image.mp h
    fin_cases u <;> cases b <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide

/-- Every action of `gateT 6` traverses one of the seven cycle edges. -/
theorem gtList_edges :
    ∀ a ∈ gtList, ((a.pre.var, a.eff.var) : Fin 7 × Fin 7) ∈
      [(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩),
       (⟨2, by omega⟩, ⟨3, by omega⟩), (⟨3, by omega⟩, ⟨4, by omega⟩),
       (⟨4, by omega⟩, ⟨5, by omega⟩), (⟨5, by omega⟩, ⟨6, by omega⟩),
       (⟨6, by omega⟩, ⟨0, by omega⟩)] := by
  decide

/-- **`gateT 6` is in the frontier class**: its dependency digraph is the single `7`-cycle. -/
theorem strongDep_gateT6 : StrongDep (gateT 6) := by
  intro u v h
  obtain ⟨a, ha, h1, h2⟩ := h
  rw [← h1, ← h2]
  have hmem := gtList_edges a (gtList_complete a ha)
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2, e1]; exact tg_1_0
  · rw [e2, e1]; exact tg_2_1
  · rw [e2, e1]; exact tg_3_2
  · rw [e2, e1]; exact tg_4_3
  · rw [e2, e1]; exact tg_5_4
  · rw [e2, e1]; exact tg_6_5
  · rw [e2, e1]; exact tg_0_6

theorem rho_step_aux :
    gtList.all (fun a => decide (∀ s : St, s.Sat a.pre → rho s ≤ 1 + rho (step s a))) = true := by
  decide

theorem rho_step : ∀ (a : Action (Fin 7)) (s : St),
    a ∈ (gateT 6).acts → s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
  intro a s ha hs
  have h1 : ∀ a : Action (Fin 7), a ∈ gtList → ∀ s : St,
      s.Sat a.pre → rho s ≤ 1 + rho (step s a) := by
    intro a ha'
    exact of_decide_eq_true (List.all_eq_true.mp rho_step_aux a ha')
  exact h1 a (gtList_complete a ha) s hs

theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 7))), (gateT 6).Valid s π →
      (∀ l ∈ (gateT 6).goal, (run s π).Sat l) → rho s ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho s = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 := rho_step a s ha hp
      have h2 := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- The exact shortest plan of `gateT 6`, 34 actions. -/
def planL : List (Action (Fin 7)) :=
  [⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨6, true⟩, ⟨0, true⟩⟩,
    ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨0, true⟩, ⟨1, true⟩⟩,
    ⟨⟨2, false⟩, ⟨3, false⟩⟩,
    ⟨⟨3, false⟩, ⟨4, false⟩⟩,
    ⟨⟨4, false⟩, ⟨5, false⟩⟩,
    ⟨⟨5, false⟩, ⟨6, false⟩⟩,
    ⟨⟨6, false⟩, ⟨0, false⟩⟩,
    ⟨⟨1, true⟩, ⟨2, true⟩⟩,
    ⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨6, false⟩, ⟨0, true⟩⟩,
    ⟨⟨2, true⟩, ⟨3, true⟩⟩,
    ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨0, true⟩, ⟨1, true⟩⟩,
    ⟨⟨6, false⟩, ⟨0, false⟩⟩,
    ⟨⟨3, true⟩, ⟨4, true⟩⟩,
    ⟨⟨4, true⟩, ⟨5, true⟩⟩,
    ⟨⟨2, false⟩, ⟨3, false⟩⟩,
    ⟨⟨3, false⟩, ⟨4, false⟩⟩,
    ⟨⟨1, true⟩, ⟨2, true⟩⟩,
    ⟨⟨2, true⟩, ⟨3, true⟩⟩,
    ⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨6, false⟩, ⟨0, true⟩⟩,
    ⟨⟨0, true⟩, ⟨1, true⟩⟩,
    ⟨⟨6, false⟩, ⟨0, false⟩⟩,
    ⟨⟨5, true⟩, ⟨6, true⟩⟩,
    ⟨⟨4, false⟩, ⟨5, false⟩⟩,
    ⟨⟨3, true⟩, ⟨4, true⟩⟩,
    ⟨⟨2, false⟩, ⟨3, false⟩⟩,
    ⟨⟨1, true⟩, ⟨2, true⟩⟩,
    ⟨⟨0, false⟩, ⟨1, false⟩⟩,
    ⟨⟨6, true⟩, ⟨0, true⟩⟩]

theorem planL_solves : (gateT 6).Solves planL := by
  decide

theorem planL_length : planL.length = 34 := by
  decide

theorem rho_init : rho (gateT 6).init = 34 := by
  decide

/-- **`34 <= minLen (gateT 6)`** -/
theorem minLen_ge : 34 ≤ minLen (gateT 6) := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec ⟨planL, planL_solves⟩
  have h := length_lower_aux (gateT 6).init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (gateT 6) <= 34`** -/
theorem minLen_le : minLen (gateT 6) ≤ 34 := by
  have h := Witness.minLen_le planL_solves
  rw [planL_length] at h
  exact h

/-- **`minLen (gateT 6) = 34`** -- the closed track with the three-action gate at `n = 7`, the
conjectured maximum of the closed-track class there, certified inside Lean. -/
theorem minLen_eq : minLen (gateT 6) = 34 := le_antisymm minLen_le minLen_ge

/-- The gate edge `6 -> 0` is traversed seven times, at positions `1, 8, 11, 15, 24, 26, 33`. -/
theorem gate_positions :
    ((List.finRange planL.length).filter
      (fun i => (planL.get i).pre.var = ⟨6, by omega⟩ ∧
        (planL.get i).eff.var = ⟨0, by omega⟩)).map (fun i => i.val)
      = [1, 8, 11, 15, 24, 26, 33] := by
  decide

/-- **RE-PREPARATION IS FREE.**  On this certified shortest plan the gate edge is traversed at
positions `24` and `26`; the step between them writes `x 1`, touching neither endpoint; and the
gate guard `x 6 = false` holds at both traversals, so nothing is re-established. -/
theorem no_repreparation :
    (planL.get ⟨24, by decide⟩) = (⟨⟨6, false⟩, ⟨0, true⟩⟩ : Action (Fin 7)) ∧
    (planL.get ⟨26, by decide⟩) = (⟨⟨6, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)) ∧
    (planL.get ⟨25, by decide⟩).eff.var = ⟨1, by omega⟩ ∧
    (run (gateT 6).init (planL.take 25)) ⟨6, by omega⟩ = false ∧
    (run (gateT 6).init (planL.take 26)) ⟨6, by omega⟩ = false := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end G6

/-! ### §5  The `n = 6` record: a shortest plan with a variable written more than `n` times -/

namespace P6

/-- A shortest plan of `Path6.T` (the `n = 6`, `|G| = 5` record), 39 actions. -/
def planL : List (Action (Fin 6)) :=
  [
   ⟨⟨5, false⟩, ⟨0, true⟩⟩,
   ⟨⟨0, true⟩, ⟨4, true⟩⟩,
   ⟨⟨1, false⟩, ⟨0, false⟩⟩,
   ⟨⟨4, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, true⟩, ⟨1, true⟩⟩,
   ⟨⟨1, true⟩, ⟨3, true⟩⟩,
   ⟨⟨3, true⟩, ⟨5, true⟩⟩,
   ⟨⟨0, false⟩, ⟨3, false⟩⟩,
   ⟨⟨3, false⟩, ⟨1, false⟩⟩,
   ⟨⟨1, false⟩, ⟨2, false⟩⟩,
   ⟨⟨2, false⟩, ⟨4, false⟩⟩,
   ⟨⟨5, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, true⟩, ⟨1, true⟩⟩,
   ⟨⟨1, true⟩, ⟨3, true⟩⟩,
   ⟨⟨4, false⟩, ⟨2, false⟩⟩,
   ⟨⟨2, false⟩, ⟨1, false⟩⟩,
   ⟨⟨5, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, true⟩, ⟨4, true⟩⟩,
   ⟨⟨1, false⟩, ⟨2, false⟩⟩,
   ⟨⟨4, true⟩, ⟨5, false⟩⟩,
   ⟨⟨2, false⟩, ⟨4, false⟩⟩,
   ⟨⟨5, false⟩, ⟨0, true⟩⟩,
   ⟨⟨3, true⟩, ⟨5, true⟩⟩,
   ⟨⟨5, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, true⟩, ⟨1, true⟩⟩,
   ⟨⟨4, false⟩, ⟨2, false⟩⟩,
   ⟨⟨0, true⟩, ⟨4, true⟩⟩,
   ⟨⟨4, true⟩, ⟨5, false⟩⟩,
   ⟨⟨2, false⟩, ⟨4, false⟩⟩,
   ⟨⟨1, true⟩, ⟨2, true⟩⟩,
   ⟨⟨2, true⟩, ⟨0, false⟩⟩,
   ⟨⟨0, false⟩, ⟨3, false⟩⟩,
   ⟨⟨4, false⟩, ⟨2, false⟩⟩,
   ⟨⟨5, false⟩, ⟨0, true⟩⟩,
   ⟨⟨0, true⟩, ⟨4, true⟩⟩,
   ⟨⟨3, false⟩, ⟨0, false⟩⟩,
   ⟨⟨1, true⟩, ⟨3, true⟩⟩,
   ⟨⟨3, true⟩, ⟨5, true⟩⟩,
   ⟨⟨0, false⟩, ⟨3, false⟩⟩]

theorem planL_solves : Strips11.Path6.T.Solves planL := by
  decide

theorem planL_length : planL.length = 39 := by
  decide

/-- The plan is SHORTEST: the tree's `Path6.T_minLen` certifies `minLen T = 39`. -/
theorem planL_shortest : planL.length = minLen Strips11.Path6.T := by
  rw [planL_length, Strips11.Path6.T_minLen]

/-- `x 2` is written TEN times, more than `n = 6`: the per-variable bound `writes <= n` is false
already at the `n = 6` record. -/
theorem writes_two_eq_ten :
    (planL.filter (fun a => a.eff.var = ⟨2, by omega⟩)).length = 10 := by
  decide

/-- The dependency edge `4 -> 2` is traversed FOUR times in this shortest plan. -/
theorem mult_four_two :
    (planL.filter (fun a => a.pre.var = ⟨4, by omega⟩ ∧ a.eff.var = ⟨2, by omega⟩)).length = 4 := by
  decide

end P6

end M8Charge
end Strips11

#print axioms Strips11.M8Charge.P6.planL_shortest
#print axioms Strips11.M8Charge.P6.writes_two_eq_ten
#print axioms Strips11.M8Charge.P6.mult_four_two

#print axioms Strips11.M8Charge.edge_on_cycle
#print axioms Strips11.M8Charge.traversal_count_eq_length
#print axioms Strips11.M8Charge.same_action_needs_effect_write
#print axioms Strips11.M8Charge.G4.strongDep_gateT4
#print axioms Strips11.M8Charge.G4.minLen_eq
#print axioms Strips11.M8Charge.G4.gate_positions
#print axioms Strips11.M8Charge.G4.middle_step_writes_one
#print axioms Strips11.M8Charge.G4.gate_guard_holds_both
#print axioms Strips11.M8Charge.G4.gate_traversals_write_both
#print axioms Strips11.M8Charge.G6.strongDep_gateT6
#print axioms Strips11.M8Charge.G6.minLen_eq
#print axioms Strips11.M8Charge.G6.gate_positions
#print axioms Strips11.M8Charge.G6.no_repreparation
