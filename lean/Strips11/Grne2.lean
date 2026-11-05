/-
GRne 2 is FALSE, machine-checked (`not_GRne_two`), on a 7-variable instance.

The residual hypothesis `Increment.GRne C` (Residual.lean/Hamming.lean) says: at every solvable
task with a non-empty goal some goal literal can be deleted at cost at most `C n`.  The record
noted, from an exact BFS, that `GRne 2` fails on the engine family at n = 7 with existential
increment 18 > 2*7 = 14 (HANDOFF section 48 addendum 57); the machine-checked floor before this
file was `C >= 2` from a 5-variable instance (`not_GRne`, `not_GRne_one`).

Here the n = 7 engine instance (`E7`: 16 actions, all of them relocations, so relocCount = length)
with the four-literal goal `G = {x2=0, x3=1, x5=0, x6=1}` is proved to have

* `E7_minLen : minLen E7 = 30`,        (potential table `rho`, checked by `decide`)
* `E7_sub_le : minLen (E7 - l) <= 12` for each of the four goal literals l,

so every single deletion shortens the plan by at least `30 - 12 = 18 > 2 * 7` steps and

* `not_GRne_two : ¬ Increment.GRne 2`,   hence the deletion chain needs C >= 3,
* `not_GRne_two' : ¬ GRne 2`             (the second, duplicated spelling of the same residual).

Corollary of the same data: no goal literal of `E7` is cheaper than `18 = 2n + 4` steps to delete,
so the *existential* increment (the quantity `GRne C` bounds) is at least 18 at this instance,
matching the recorded `n + 11` profile at n = 7.

No `sorry`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Strips11.RelocPot
import Strips11.Bellman
import Strips11.HoleBound
import Strips11.Hamming
import Strips11.Negative

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Strips11
namespace Grne2

open Witness

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The four goal literals `x2 = 0, x3 = 1, x5 = 0, x6 = 1`. -/
def goalL : List (Lit (Fin 7)) := [⟨2, false⟩, ⟨3, true⟩, ⟨5, false⟩, ⟨6, true⟩]

/-- The 16 actions of the engine instance at `L = 2` (HANDOFF section 16). -/
def actL : List (Action (Fin 7)) := [
⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩
  ]

/-- The task: all-false initial state, the four goal literals, the 16 actions. -/
def E7 : Task (Fin 7) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-- Encode a state as a number in `[0, 128)`. -/
def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

/-- The encoding of a state as an element of `Fin 128`. -/
def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- The exact relocation potential: minimal number of steps from the state to a goal state
(`1000` on states from which no goal state is reachable). -/
def rho (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 30
  | 1 => 1000
  | 2 => 27
  | 3 => 7
  | 4 => 1000
  | 5 => 1000
  | 6 => 26
  | 7 => 6
  | 8 => 21
  | 9 => 20
  | 10 => 22
  | 11 => 17
  | 12 => 1000
  | 13 => 1000
  | 14 => 25
  | 15 => 16
  | 16 => 29
  | 17 => 1000
  | 18 => 28
  | 19 => 1000
  | 20 => 6
  | 21 => 5
  | 22 => 25
  | 23 => 5
  | 24 => 20
  | 25 => 19
  | 26 => 23
  | 27 => 18
  | 28 => 7
  | 29 => 6
  | 30 => 24
  | 31 => 15
  | 32 => 9
  | 33 => 1000
  | 34 => 6
  | 35 => 6
  | 36 => 1000
  | 37 => 1000
  | 38 => 5
  | 39 => 5
  | 40 => 10
  | 41 => 19
  | 42 => 11
  | 43 => 16
  | 44 => 1000
  | 45 => 1000
  | 46 => 14
  | 47 => 15
  | 48 => 8
  | 49 => 1000
  | 50 => 7
  | 51 => 1000
  | 52 => 4
  | 53 => 4
  | 54 => 4
  | 55 => 4
  | 56 => 9
  | 57 => 18
  | 58 => 12
  | 59 => 17
  | 60 => 5
  | 61 => 5
  | 62 => 13
  | 63 => 14
  | 64 => 7
  | 65 => 1000
  | 66 => 4
  | 67 => 4
  | 68 => 1000
  | 69 => 1000
  | 70 => 3
  | 71 => 3
  | 72 => 0
  | 73 => 0
  | 74 => 0
  | 75 => 0
  | 76 => 1000
  | 77 => 1000
  | 78 => 2
  | 79 => 2
  | 80 => 6
  | 81 => 1000
  | 82 => 5
  | 83 => 1000
  | 84 => 2
  | 85 => 2
  | 86 => 2
  | 87 => 2
  | 88 => 0
  | 89 => 0
  | 90 => 0
  | 91 => 0
  | 92 => 1
  | 93 => 1
  | 94 => 1
  | 95 => 1
  | 96 => 8
  | 97 => 1000
  | 98 => 5
  | 99 => 5
  | 100 => 1000
  | 101 => 1000
  | 102 => 4
  | 103 => 4
  | 104 => 9
  | 105 => 18
  | 106 => 10
  | 107 => 15
  | 108 => 1000
  | 109 => 1000
  | 110 => 13
  | 111 => 14
  | 112 => 7
  | 113 => 1000
  | 114 => 6
  | 115 => 1000
  | 116 => 3
  | 117 => 3
  | 118 => 3
  | 119 => 3
  | 120 => 8
  | 121 => 17
  | 122 => 11
  | 123 => 16
  | 124 => 4
  | 125 => 4
  | 126 => 12
  | 127 => 13
  | _ => 1000

theorem rho_init : rho (enc E7.init) = 30 := by decide

/-- The potential vanishes on goal states. -/
theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ E7.goal, s.Sat l) → rho (enc s) = 0 := by decide

/-- The potential never drops by more than one per step. -/
theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by decide

/-- **Every plan solving `E7` has at least 30 steps.** -/
theorem E7_reloc_lower : ∀ π : List (Action (Fin 7)), E7.Solves π → 30 ≤ relocCount π := by
  intro π hπ
  have hgoal : ∀ s : State (Fin 7), (∀ l ∈ E7.goal, s.Sat l) → rho (enc s) = 0 := rho_goal
  have hstep : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ E7.acts → s.Sat a.pre →
      rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
    intro s a ha hs
    exact rho_step s a (by simpa [E7] using ha) hs
  have := RelocPot.reloc_lower_bound (T := E7) (ρ := fun s => rho (enc s)) hgoal hstep hπ
  simpa [rho_init] using this

/-- A 30-step plan (found by exact BFS; kernel-checked below). -/
def plan30 : List (Action (Fin 7)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩
  ]

theorem plan30_solves : E7.Solves plan30 := by decide

theorem plan30_len : plan30.length = 30 := by decide

theorem E7_solvable : E7.Solvable := ⟨plan30, plan30_solves⟩

theorem E7_minLen_le : minLen E7 ≤ 30 := by
  have h := minLen_le (T := E7) plan30_solves
  rwa [plan30_len] at h

theorem E7_minLen_ge : 30 ≤ minLen E7 := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := E7) E7_solvable
  have h1 : 30 ≤ relocCount π := E7_reloc_lower π hsol
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  omega

/-- **The exact optimum: `minLen E7 = 30`.** -/
theorem E7_minLen : minLen E7 = 30 := le_antisymm E7_minLen_le E7_minLen_ge

theorem E7_goal_card : E7.goal.card = 4 := by decide
theorem E7_goal_nonempty : E7.goal.Nonempty := ⟨⟨2, false⟩, by decide⟩

/-! ### The four single-deletion relaxations, each solvable in at most 12 steps -/

def p20 : List (Action (Fin 7)) := [
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩
  ]

def p31 : List (Action (Fin 7)) := [
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩
  ]

def p50 : List (Action (Fin 7)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩
  ]

def p61 : List (Action (Fin 7)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩
  ]

theorem p20_len : p20.length = 6 := by decide
theorem p31_len : p31.length = 4 := by decide
theorem p50_len : p50.length = 12 := by decide
theorem p61_len : p61.length = 7 := by decide

theorem p20_solves : (restrictTask E7 ⟨2, false⟩).Solves p20 := by decide
theorem p31_solves : (restrictTask E7 ⟨3, true⟩).Solves p31 := by decide
theorem p50_solves : (restrictTask E7 ⟨5, false⟩).Solves p50 := by decide
theorem p61_solves : (restrictTask E7 ⟨6, true⟩).Solves p61 := by decide

/-- Every single deletion of a goal literal gives a task solvable in at most 12 steps. -/
theorem E7_sub_le : ∀ l ∈ E7.goal, minLen (restrictTask E7 l) ≤ 12 := by
  intro l hl
  have hmem : l ∈ goalL := by simpa [E7] using hl
  simp only [goalL, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h
  · subst h
    have h1 := minLen_le (T := restrictTask E7 ⟨2, false⟩) p20_solves
    rw [p20_len] at h1
    omega
  · subst h
    have h1 := minLen_le (T := restrictTask E7 ⟨3, true⟩) p31_solves
    rw [p31_len] at h1
    omega
  · subst h
    have h1 := minLen_le (T := restrictTask E7 ⟨5, false⟩) p50_solves
    rw [p50_len] at h1
    omega
  · subst h
    have h1 := minLen_le (T := restrictTask E7 ⟨6, true⟩) p61_solves
    rw [p61_len] at h1
    omega

/-- **At `n = 7` every single deletion shortens the plan by at least `18 > 2 * 7`.** -/
theorem E7_every_deletion_expensive : ∀ l ∈ E7.goal,
    2 * 7 + minLen (restrictTask E7 l) < minLen E7 := by
  intro l hl
  have h1 : minLen (restrictTask E7 l) ≤ 12 := E7_sub_le l hl
  have h2 : minLen E7 = 30 := E7_minLen
  omega

/-- **`Increment.GRne 2` is false** (Hamming.lean's spelling of the residual). -/
theorem not_GRne_two : ¬ Increment.GRne 2 := by
  intro h
  obtain ⟨l, hl, hle⟩ := h 7 E7 E7_solvable E7_goal_nonempty
  have hlt := E7_every_deletion_expensive l hl
  omega

/-- **`GRne 2` is false** in the second (Negative.lean) spelling of the same residual. -/
theorem not_GRne_two' : ¬ GRne 2 := by
  intro h
  obtain ⟨l, hl, hle⟩ := h 7 E7 E7_solvable E7_goal_nonempty
  have hlt := E7_every_deletion_expensive l hl
  omega

/-- **Each of the four deletions costs at least `18 = 2n + 4` steps** (the existential increment,
i.e. the best deletion, is at least 18). -/
theorem E7_increment_profile : ∀ l ∈ E7.goal, minLen E7 - minLen (restrictTask E7 l) ≥ 18 := by
  intro l hl
  have h1 : minLen (restrictTask E7 l) ≤ 12 := E7_sub_le l hl
  have h2 : minLen E7 = 30 := E7_minLen
  omega

end Grne2
end Strips11

/-! ### Axiom audit -/

#print axioms Strips11.Grne2.rho_goal
#print axioms Strips11.Grne2.rho_step
#print axioms Strips11.Grne2.E7_reloc_lower
#print axioms Strips11.Grne2.plan30_solves
#print axioms Strips11.Grne2.E7_minLen
#print axioms Strips11.Grne2.E7_sub_le
#print axioms Strips11.Grne2.E7_every_deletion_expensive
#print axioms Strips11.Grne2.not_GRne_two
#print axioms Strips11.Grne2.not_GRne_two'
#print axioms Strips11.Grne2.E7_increment_profile
