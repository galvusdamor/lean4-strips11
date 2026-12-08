/-
  **THE GATE HYPOTHESIS IN `M1Ring.ring_class_law` IS ESSENTIAL** — without it the copy-ring bound fails
  (swarm smw8523p5, member m5; addendum 194).

  `M1Ring.ring_class_law` states, WITH the hypothesis `g (lastV L) = false` and `s (lastV L) = false`,
  that `2 * minLen (ringG L g s) <= L*(L+1)`, attained.  This file shows the hypothesis CANNOT be dropped:
  for `L = 3..6` with the gate variable true at start and goal,

      2 * minLen (ringG L g s) = L*(L+5),   i.e.  minLen = L(L+5)/2 = n(n+3)/2 - 2,   n = L+1,

  exactly `2L` above the law.  `not_class_law_free_four/five/six/seven` : the statement
  `forall g s, 2 * minLen (ringG L g s) <= L*(L+1)` is FALSE at `L = 3..6`.

  SO: `ring_class_law` IS TRUE (it has the hypothesis); what is false is the HYPOTHESIS-FREE weakening.
  The gate condition is not incidental -- it is exactly what makes the two gates usable (addendum 174).
  The hypothesis-free class maximum, over all `4^L` instances, is computed to be `n(n+3)/2 - 2` at
  `n = 4..7` (COMPUTATION, labelled), and the sharp target is `minLen (ringG L g s) <= L(L+5)/2` for
  all `g, s`.

  CHECK THIS COINCIDENCE: `GateExact`'s law is `n(n+3)/2 - 2 + [n odd]`, and the hypothesis-free
  copy-ring value is `n(n+3)/2 - 2` -- the same expression up to the parity term, on a different family.
  If the two families coincide up to the gate coordinate, `GateExact` gives the all-`L` law for free.

  ALSO: `CopyCore`'s h1 forces `S = univ` on a ring, so it is vacuous there; and shortest plans on these
  rings have justification chains EXCEEDING `n` (depth 7 at n = 5, 10 at n = 8, by exact BFS), so
  "no lap" is false on a cyclomatic-1 family.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE COPY-RING CLASS LAW IS NOT HYPOTHESIS-FREE: 12, 18, 25, 33 instead of 6, 10, 15, 21.**

  `M1Ring.ring_class_law` is the tree's first exact class maximum: on the copy-ring licence
  (`M7Ring.acts L`, i.e. `2 n` actions -- one writing each variable with each value, the gate
  reading `x_L = 0`), every total goal `g` and every start `s` with `g (lastV L) = false` and
  `s (lastV L) = false` satisfies `2 * minLen <= L * (L + 1)`, i.e. `minLen <= n (n - 1) / 2`.

  Both hypotheses are load-bearing, with the SAME action set and the SAME family `ringG L g s`.
  Exact values, machine-checked here (`M5c`, `M5a`, `M5b`, `M5d` respectively):

      L = 3, n = 4:  start 0111,    goal 1101     ->  minLen = 12   (the law: <= 6)
      L = 4, n = 5:  start 01111,   goal 00101    ->  minLen = 18   (the law: <= 10)
      L = 5, n = 6:  start 011111,  goal 110101   ->  minLen = 25   (the law: <= 15)
      L = 6, n = 7:  start 0111111, goal 0010101  ->  minLen = 33   (the law: <= 21)

  Each equals `L (L + 5) / 2 = n (n + 3) / 2 - 2`, exactly `2 L` above the law's `L (L + 1) / 2`,
  and each has the gate variable `lastV` equal to `true` in both the start and the goal.  Hence the
  class-wide statement WITHOUT the gate hypothesis is FALSE at `L = 3, 4, 5`
  (`not_class_law_free_four/five/six`), machine-checked: the restriction is not an artefact of the
  proof of `ring_class_law`.

  Exactness uses the standard two-sided certificate: an explicit solving plan (upper bound) and the
  exact distance table `rho` on the `2 ^ n` encoded states plus the potential induction (lower bound).

  Exhaustive computation over all `4 ^ L` instances of the same licence (all starts, all total goals)
  gives class maxima `5, 12, 18, 25, 33` at `n = 3, 4, 5, 6, 7`: so for `n >= 4` the maximum is
  `n (n + 3) / 2 - 2 = L (L + 5) / 2`, i.e. RingClass's bound plus exactly two extra waves.  That is
  COMPUTATION (exhaustive BFS), not proof, and no general all-`L` law is claimed here: only the four
  values above are machine-checked.  If such a law is proved, these four instances show it must be
  sharp at `L = 3, 4, 5, 6`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.RingClass

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace Strips11

open Witness

/-- The `L = 6` start state `0111111`. -/
def initS7 : State (Fin 7) := fun v => decide (v ≠ 0)

/-- The `L = 6` total goal state `0010101`. -/
def g7 : State (Fin 7) := fun v => decide (v = 2 ∨ v = 4 ∨ v = 6)

/-- The `L = 3` start state `0111`. -/
def initS4 : State (Fin 4) := fun v => decide (v ≠ 0)

/-- The `L = 3` total goal state `1101`. -/
def g4 : State (Fin 4) := fun v => decide (v = 0 ∨ v = 1 ∨ v = 3)

/-- The `L = 4` start state `01111`. -/
def initS : State (Fin 5) := fun v => decide (v ≠ 0)

/-- The `L = 4` total goal state `00101`. -/
def g5 : State (Fin 5) := fun v => decide (v = 2 ∨ v = 4)

/-- The `L = 5` start state `011111`. -/
def initS6 : State (Fin 6) := fun v => decide (v ≠ 0)

/-- The `L = 5` total goal state `110101`. -/
def g6 : State (Fin 6) := fun v => decide (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5)

namespace M5d

/-! ### The instance: copy-ring licence on `7` variables, `init` = 0111111, goal = 0010101 -/

def actL : List (Action (Fin 7)) := [
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩]

def T : Task (Fin 7) := M1Ring.ringG 6 g7 initS7

theorem acts_eq : T.acts = actL.toFinset := by decide

def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 27
  | 1 => 26
  | 2 => 24
  | 3 => 25
  | 4 => 22
  | 5 => 21
  | 6 => 23
  | 7 => 24
  | 8 => 20
  | 9 => 19
  | 10 => 17
  | 11 => 18
  | 12 => 21
  | 13 => 20
  | 14 => 22
  | 15 => 23
  | 16 => 18
  | 17 => 17
  | 18 => 15
  | 19 => 16
  | 20 => 13
  | 21 => 12
  | 22 => 14
  | 23 => 15
  | 24 => 19
  | 25 => 18
  | 26 => 16
  | 27 => 17
  | 28 => 20
  | 29 => 19
  | 30 => 21
  | 31 => 22
  | 32 => 16
  | 33 => 15
  | 34 => 13
  | 35 => 14
  | 36 => 11
  | 37 => 10
  | 38 => 12
  | 39 => 13
  | 40 => 9
  | 41 => 8
  | 42 => 6
  | 43 => 7
  | 44 => 10
  | 45 => 9
  | 46 => 11
  | 47 => 12
  | 48 => 17
  | 49 => 16
  | 50 => 14
  | 51 => 15
  | 52 => 12
  | 53 => 11
  | 54 => 13
  | 55 => 14
  | 56 => 18
  | 57 => 17
  | 58 => 15
  | 59 => 16
  | 60 => 19
  | 61 => 18
  | 62 => 20
  | 63 => 21
  | 64 => 28
  | 65 => 27
  | 66 => 25
  | 67 => 26
  | 68 => 23
  | 69 => 22
  | 70 => 24
  | 71 => 25
  | 72 => 21
  | 73 => 20
  | 74 => 4
  | 75 => 19
  | 76 => 22
  | 77 => 21
  | 78 => 23
  | 79 => 24
  | 80 => 19
  | 81 => 18
  | 82 => 2
  | 83 => 17
  | 84 => 0
  | 85 => 13
  | 86 => 1
  | 87 => 16
  | 88 => 20
  | 89 => 19
  | 90 => 3
  | 91 => 18
  | 92 => 21
  | 93 => 20
  | 94 => 22
  | 95 => 23
  | 96 => 29
  | 97 => 28
  | 98 => 26
  | 99 => 27
  | 100 => 24
  | 101 => 23
  | 102 => 25
  | 103 => 26
  | 104 => 22
  | 105 => 21
  | 106 => 5
  | 107 => 20
  | 108 => 23
  | 109 => 22
  | 110 => 24
  | 111 => 25
  | 112 => 30
  | 113 => 29
  | 114 => 27
  | 115 => 28
  | 116 => 25
  | 117 => 24
  | 118 => 26
  | 119 => 27
  | 120 => 31
  | 121 => 30
  | 122 => 28
  | 123 => 29
  | 124 => 32
  | 125 => 31
  | 126 => 33
  | 127 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 33 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ T.acts → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 7)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 33 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 33 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 33 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- The exact optimum of the `L = 6` instance. -/
theorem T_minLen : minLen T = 33 := le_antisymm T_minLen_le T_minLen_ge

/-- The same statement for the tree's own family name. -/
theorem ringG_minLen : minLen (M1Ring.ringG 6 g7 initS7) = 33 := T_minLen

theorem two_mul : 2 * minLen (M1Ring.ringG 6 g7 initS7) = 66 := by
  rw [ringG_minLen]

/-- The gate hypothesis fails here: the last variable is `true` in both the start and the goal. -/
theorem gate_hypothesis_fails :
    g7 (M7Ring.lastV 6) = true ∧ initS7 (M7Ring.lastV 6) = true := by
  constructor <;> rfl

theorem law_value : 7 * (7 + 3) / 2 - 2 = 33 := by norm_num

end M5d

namespace M5c

/-! ### The instance: copy-ring licence on `4` variables, `init` = 0111, goal = 1101 -/

def actL : List (Action (Fin 4)) := [
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩]

def T : Task (Fin 4) := M1Ring.ringG 3 g4 initS4

theorem acts_eq : T.acts = actL.toFinset := by decide

def encv (s : State (Fin 4)) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 4)) : encv s < 16 := by
  have h : ∀ t : State (Fin 4), encv t < 16 := by decide
  exact h s

def enc (s : State (Fin 4)) : Fin 16 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 16) : ℕ :=
  match (i : ℕ) with
  | 0 => 9
  | 1 => 8
  | 2 => 6
  | 3 => 7
  | 4 => 4
  | 5 => 3
  | 6 => 5
  | 7 => 6
  | 8 => 10
  | 9 => 1
  | 10 => 7
  | 11 => 0
  | 12 => 11
  | 13 => 2
  | 14 => 12
  | 15 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 12 := by decide

theorem rho_goal : ∀ s : State (Fin 4), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 4)) (a : Action (Fin 4)), a ∈ T.acts → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 4)) (π : List (Action (Fin 4))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 4)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 12 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 12 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 12 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- The exact optimum of the `L = 3` instance. -/
theorem T_minLen : minLen T = 12 := le_antisymm T_minLen_le T_minLen_ge

/-- The same statement for the tree's own family name. -/
theorem ringG_minLen : minLen (M1Ring.ringG 3 g4 initS4) = 12 := T_minLen

theorem two_mul : 2 * minLen (M1Ring.ringG 3 g4 initS4) = 24 := by
  rw [ringG_minLen]

/-- The gate hypothesis fails here: the last variable is `true` in both the start and the goal. -/
theorem gate_hypothesis_fails :
    g4 (M7Ring.lastV 3) = true ∧ initS4 (M7Ring.lastV 3) = true := by
  constructor <;> rfl

theorem law_value : 4 * (4 + 3) / 2 - 2 = 12 := by norm_num

end M5c

namespace M5a

/-! ### The instance: copy-ring licence on `5` variables, `init` = 01111, goal = 00101 -/

def actL : List (Action (Fin 5)) := [
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩]

def T : Task (Fin 5) := M1Ring.ringG 4 g5 initS

theorem acts_eq : T.acts = actL.toFinset := by decide

def encv (s : State (Fin 5)) : ℕ := ∑ v : Fin 5, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 5)) : encv s < 32 := by
  have h : ∀ t : State (Fin 5), encv t < 32 := by decide
  exact h s

def enc (s : State (Fin 5)) : Fin 32 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 32) : ℕ :=
  match (i : ℕ) with
  | 0 => 14
  | 1 => 13
  | 2 => 11
  | 3 => 12
  | 4 => 9
  | 5 => 8
  | 6 => 10
  | 7 => 11
  | 8 => 7
  | 9 => 6
  | 10 => 4
  | 11 => 5
  | 12 => 8
  | 13 => 7
  | 14 => 9
  | 15 => 10
  | 16 => 15
  | 17 => 14
  | 18 => 2
  | 19 => 13
  | 20 => 0
  | 21 => 9
  | 22 => 1
  | 23 => 12
  | 24 => 16
  | 25 => 15
  | 26 => 3
  | 27 => 14
  | 28 => 17
  | 29 => 16
  | 30 => 18
  | 31 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 18 := by decide

theorem rho_goal : ∀ s : State (Fin 5), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 5)) (a : Action (Fin 5)), a ∈ T.acts → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 5)) (π : List (Action (Fin 5))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 5)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 18 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 18 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 18 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- The exact optimum of the `L = 4` instance. -/
theorem T_minLen : minLen T = 18 := le_antisymm T_minLen_le T_minLen_ge

/-- The same statement for the tree's own family name. -/
theorem ringG_minLen : minLen (M1Ring.ringG 4 g5 initS) = 18 := T_minLen

theorem two_mul : 2 * minLen (M1Ring.ringG 4 g5 initS) = 36 := by
  rw [ringG_minLen]

/-- The gate hypothesis fails here: the last variable is `true` in both the start and the goal. -/
theorem gate_hypothesis_fails :
    g5 (M7Ring.lastV 4) = true ∧ initS (M7Ring.lastV 4) = true := by
  constructor <;> rfl

theorem law_value : 5 * (5 + 3) / 2 - 2 = 18 := by norm_num

end M5a

namespace M5b

/-! ### The instance: copy-ring licence on `6` variables, `init` = 011111, goal = 110101 -/

def actL : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩]

def T : Task (Fin 6) := M1Ring.ringG 5 g6 initS6

theorem acts_eq : T.acts = actL.toFinset := by decide

def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 20
  | 1 => 19
  | 2 => 17
  | 3 => 18
  | 4 => 15
  | 5 => 14
  | 6 => 16
  | 7 => 17
  | 8 => 13
  | 9 => 12
  | 10 => 10
  | 11 => 11
  | 12 => 14
  | 13 => 13
  | 14 => 15
  | 15 => 16
  | 16 => 11
  | 17 => 10
  | 18 => 8
  | 19 => 9
  | 20 => 6
  | 21 => 5
  | 22 => 7
  | 23 => 8
  | 24 => 12
  | 25 => 11
  | 26 => 9
  | 27 => 10
  | 28 => 13
  | 29 => 12
  | 30 => 14
  | 31 => 15
  | 32 => 21
  | 33 => 20
  | 34 => 18
  | 35 => 19
  | 36 => 16
  | 37 => 3
  | 38 => 17
  | 39 => 18
  | 40 => 14
  | 41 => 1
  | 42 => 11
  | 43 => 0
  | 44 => 15
  | 45 => 2
  | 46 => 16
  | 47 => 17
  | 48 => 22
  | 49 => 21
  | 50 => 19
  | 51 => 20
  | 52 => 17
  | 53 => 4
  | 54 => 18
  | 55 => 19
  | 56 => 23
  | 57 => 22
  | 58 => 20
  | 59 => 21
  | 60 => 24
  | 61 => 23
  | 62 => 25
  | 63 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 25 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ T.acts → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 25 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 25 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 25 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- The exact optimum of the `L = 5` instance. -/
theorem T_minLen : minLen T = 25 := le_antisymm T_minLen_le T_minLen_ge

/-- The same statement for the tree's own family name. -/
theorem ringG_minLen : minLen (M1Ring.ringG 5 g6 initS6) = 25 := T_minLen

theorem two_mul : 2 * minLen (M1Ring.ringG 5 g6 initS6) = 50 := by
  rw [ringG_minLen]

/-- The gate hypothesis fails here: the last variable is `true` in both the start and the goal. -/
theorem gate_hypothesis_fails :
    g6 (M7Ring.lastV 5) = true ∧ initS6 (M7Ring.lastV 5) = true := by
  constructor <;> rfl

theorem law_value : 6 * (6 + 3) / 2 - 2 = 25 := by norm_num

end M5b

/-- The class-wide bound WITHOUT the gate hypothesis, at `L = 3`. -/
theorem not_class_law_free_four :
    ¬ (∀ (g s : State (Fin 4)), 2 * Witness.minLen (M1Ring.ringG 3 g s) ≤ 3 * 4) := by
  intro h
  have hh := h g4 initS4
  rw [M5c.ringG_minLen] at hh
  omega

/-- The class-wide bound WITHOUT the gate hypothesis, at `L = 4`. -/
theorem not_class_law_free_five :
    ¬ (∀ (g s : State (Fin 5)), 2 * Witness.minLen (M1Ring.ringG 4 g s) ≤ 4 * 5) := by
  intro h
  have hh := h g5 initS
  rw [M5a.ringG_minLen] at hh
  omega

/-- The class-wide bound WITHOUT the gate hypothesis, at `L = 5`. -/
theorem not_class_law_free_six :
    ¬ (∀ (g s : State (Fin 6)), 2 * Witness.minLen (M1Ring.ringG 5 g s) ≤ 5 * 6) := by
  intro h
  have hh := h g6 initS6
  rw [M5b.ringG_minLen] at hh
  omega

/-- The class-wide bound WITHOUT the gate hypothesis, at `L = 6`. -/
theorem not_class_law_free_seven :
    ¬ (∀ (g s : State (Fin 7)), 2 * Witness.minLen (M1Ring.ringG 6 g s) ≤ 6 * 7) := by
  intro h
  have hh := h g7 initS7
  rw [M5d.ringG_minLen] at hh
  omega

end Strips11

#print axioms Strips11.M5d.T_minLen
#print axioms Strips11.M5d.ringG_minLen
#print axioms Strips11.M5c.T_minLen
#print axioms Strips11.M5c.ringG_minLen
#print axioms Strips11.not_class_law_free_four
#print axioms Strips11.M5a.T_minLen
#print axioms Strips11.M5a.ringG_minLen
#print axioms Strips11.M5b.T_minLen
#print axioms Strips11.M5b.ringG_minLen
#print axioms Strips11.not_class_law_free_five
#print axioms Strips11.not_class_law_free_six
#print axioms Strips11.not_class_law_free_seven
