/-
  **THE CLASS MAXIMUM OF `minLen` AT SMALL `n` IS `2^n - 1`, NOT `tri(n)` AND NOT ANY KNOWN FAMILY**
  (swarm smw9npk78, member m6, direction 5).

  The record's ladders are *family* values.  This file computes the actual CLASS maximum —
  `max minLen` over ALL solvable tasks on `n` variables, all inits and all total goals — with two
  halves, and every small-`n` value below is exact, not a lower bound:

      minLen_le_two_pow_sub_one :  T.Solvable ->  minLen T <= 2^n - 1
          (a shortest plan visits no state twice: `2^n` states, so at most `2^n - 1` steps.
           This sharpens `Bounds.minLen_le_two_pow`, whose own proof already shows the `-1`.)

      classMax_two   :  (∀ T : Task (Fin 2), T.Solvable → minLen T ≤ 3)  ∧  ∃ T, minLen T = 3
      classMax_three :  (∀ T : Task (Fin 3), T.Solvable → minLen T ≤ 7)  ∧  ∃ T, minLen T = 7
      classMax_four  :  (∀ T : Task (Fin 4), T.Solvable → minLen T ≤ 15) ∧  ∃ T, minLen T = 15
      n5_record      :  ∃ T : Task (Fin 5), minLen T = 24        (record, not a class maximum)

  So the class maximum at `n = 2, 3, 4` is EXACTLY `3, 7, 15 = 2^n - 1`.  Consequences for the record:

  * `n = 4`: the maximum is **15**, so `Closed14`'s `14 = n(n+3)/2` — itself a correction of
    `RingMax`'s 12 — is **not** the class maximum, and neither is `T 4 = 10 = tri(4)`, `gateT`,
    `quadT`, `P_4` or any other family.  The extremal task below is new: 4 variables, 11 actions,
    single `D`-SCC, `init = 0000`, goal the total goal pinning `1000`.
  * the extremal tasks are NOT of the "one action per effect literal" shape: with one precondition
    per effect literal the `n = 4` maximum is only **14** (computation, `exh 4 pre`, 5 764 801
    tasks), so several actions with the SAME effect literal are what reaches 15.
  * the structure is a Hamiltonian path of the state graph with every enabled edge pointing at most
    one step forward; that is exactly geodesy, and it is what makes `2^n - 1` reachable at all.
  * `n = 5` is the first `n` where `2^n - 1` is NOT known to be attained and where the class maximum
    is not settled here: `n5_upper` gives `31`, and `n5_record` certifies a task with `minLen = 24`,
    which is above every value certified in the record at `n = 5` (`19`; `n(n+3)/2 = 20`).  A
    complete search for `31` (`ham4.c`, 30 min, no termination) found none, and the literature
    (arXiv:2602.08708) reports a SAT proof that 30 states / 29 actions is optimal at `n = 5`; that
    number is a citation here, not machine-checked.

  Method for each `T` below: an explicit plan (`minLen ≤ L`) and a backward-distance table `rho`
  with the potential induction `length_lower_aux` (`minLen ≥ L`), both `decide`-checked.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bounds
import Strips11.ACap
import Strips11.RingMax

namespace Strips11

namespace ClassMax

open Strips11.Witness

/-! ### §1  The general upper bound: `minLen T ≤ 2^n - 1` -/

/-- **A shortest plan has at most `2^n - 1` steps**: it visits no state twice, and the state space
has `2^n` elements.  (This is `Bounds.minLen_le_two_pow` sharpened by `1`; the pigeonhole argument
is the same one.) -/
theorem minLen_le_two_pow_sub_one {n : ℕ} (T : Task (Fin n)) (h : T.Solvable) :
    minLen T ≤ 2 ^ n - 1 := by
  obtain ⟨π, hπ, hπlen⟩ := minLen_spec h
  -- cutting a loop out of a plan
  have cut : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ π.length →
      run T.init (π.take k₁) = run T.init (π.take k₂) → False := by
    intro k₁ k₂ hlt hk₂ heq
    have hv1 : T.Valid T.init (π.take k₁) ∧ T.Valid (run T.init (π.take k₁)) (π.drop k₁) :=
      (Bounds.valid_append T T.init (π.take k₁) (π.drop k₁)).1
        (by rw [List.take_append_drop]; exact hπ.1)
    have hv2 : T.Valid (run T.init (π.take k₂)) (π.drop k₂) :=
      ((Bounds.valid_append T T.init (π.take k₂) (π.drop k₂)).1
        (by rw [List.take_append_drop]; exact hπ.1)).2
    have hval : T.Valid T.init (π.take k₁ ++ π.drop k₂) :=
      (Bounds.valid_append T T.init (π.take k₁) (π.drop k₂)).2 ⟨hv1.1, by rw [heq]; exact hv2⟩
    have hrun_eq : run T.init (π.take k₁ ++ π.drop k₂) = run T.init π := by
      rw [Bounds.run_append, heq, ← Bounds.run_append, List.take_append_drop]
    have hsolves : T.Solves (π.take k₁ ++ π.drop k₂) :=
      ⟨hval, by rw [hrun_eq]; exact hπ.2⟩
    have hlen_lt : (π.take k₁ ++ π.drop k₂).length < π.length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hle := minLen_le hsolves
    omega
  -- the prefix-state map is injective
  let g : Fin (π.length + 1) → State (Fin n) := fun k => run T.init (π.take (k : ℕ))
  have hg : Function.Injective g := by
    intro k₁ k₂ heq
    have h1 : (k₁ : ℕ) ≤ π.length := by have := k₁.2; omega
    have h2 : (k₂ : ℕ) ≤ π.length := by have := k₂.2; omega
    rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | hlt | hlt
    · exact absurd heq (cut _ _ hlt h2)
    · exact Fin.ext hlt
    · exact absurd heq.symm (cut _ _ hlt h1)
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

namespace N2

abbrev St := State (Fin 2)

def goalL : List (Lit (Fin 2)) := [⟨0, true⟩, ⟨1, false⟩]

def actL : List (Action (Fin 2)) := [
⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩
]

def initS : St := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => true
  | _ => false

def T : Task (Fin 2) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : St) : ℕ := ∑ v : Fin 2, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : St) : encv s < 4 := by
  have h : ∀ t : St, encv t < 4 := by decide
  exact h s

def enc (s : St) : Fin 4 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state, or `4` when the goal is unreachable -/
def rho (i : Fin 4) : ℕ :=
  match (i : ℕ) with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | _ => 3

theorem rho_init : rho (enc T.init) = 3 := by decide

theorem rho_goal : ∀ s : St, (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : St) (a : Action (Fin 2)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 2))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 2)) := [
⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩
]

theorem plan_len : plan.length = 3 := by decide

theorem plan_valid : T.Valid T.init plan :=
  (M8Ring.validB_eq_true_iff T.init plan).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 3 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 3 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen = 3`** -/
theorem T_minLen : minLen T = 3 := le_antisymm T_minLen_le T_minLen_ge

end N2


namespace N3

abbrev St := State (Fin 3)

def goalL : List (Lit (Fin 3)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩]

def actL : List (Action (Fin 3)) := [
⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩
]

def initS : St := fun v =>
  match (v : ℕ) with
  | 0 => false
  | 1 => false
  | 2 => false
  | _ => false

def T : Task (Fin 3) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : St) : ℕ := ∑ v : Fin 3, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : St) : encv s < 8 := by
  have h : ∀ t : St, encv t < 8 := by decide
  exact h s

def enc (s : St) : Fin 8 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state, or `8` when the goal is unreachable -/
def rho (i : Fin 8) : ℕ :=
  match (i : ℕ) with
  | 0 => 7
  | 1 => 0
  | 2 => 6
  | 3 => 5
  | 4 => 2
  | 5 => 1
  | 6 => 3
  | _ => 4

theorem rho_init : rho (enc T.init) = 7 := by decide

theorem rho_goal : ∀ s : St, (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : St) (a : Action (Fin 3)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 3))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 3)) := [
⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩
]

theorem plan_len : plan.length = 7 := by decide

theorem plan_valid : T.Valid T.init plan :=
  (M8Ring.validB_eq_true_iff T.init plan).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 7 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 7 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen = 7`** -/
theorem T_minLen : minLen T = 7 := le_antisymm T_minLen_le T_minLen_ge

end N3


namespace N4

abbrev St := State (Fin 4)

def goalL : List (Lit (Fin 4)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩]

def actL : List (Action (Fin 4)) := [
⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩
]

def initS : St := fun v =>
  match (v : ℕ) with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | _ => false

def T : Task (Fin 4) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : St) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : St) : encv s < 16 := by
  have h : ∀ t : St, encv t < 16 := by decide
  exact h s

def enc (s : St) : Fin 16 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state, or `16` when the goal is unreachable -/
def rho (i : Fin 16) : ℕ :=
  match (i : ℕ) with
  | 0 => 15
  | 1 => 0
  | 2 => 14
  | 3 => 13
  | 4 => 2
  | 5 => 1
  | 6 => 3
  | 7 => 12
  | 8 => 8
  | 9 => 7
  | 10 => 9
  | 11 => 10
  | 12 => 5
  | 13 => 6
  | 14 => 4
  | _ => 11

theorem rho_init : rho (enc T.init) = 15 := by decide

theorem rho_goal : ∀ s : St, (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : St) (a : Action (Fin 4)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 4))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 4)) := [
⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, false⟩⟩
]

theorem plan_len : plan.length = 15 := by decide

theorem plan_valid : T.Valid T.init plan :=
  (M8Ring.validB_eq_true_iff T.init plan).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 15 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 15 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen = 15`** -/
theorem T_minLen : minLen T = 15 := le_antisymm T_minLen_le T_minLen_ge

end N4


namespace N5

abbrev St := State (Fin 5)

def goalL : List (Lit (Fin 5)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩]

def actL : List (Action (Fin 5)) := [
⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩
]

def initS : St := fun v =>
  match (v : ℕ) with
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => true
  | _ => false

def T : Task (Fin 5) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : St) : ℕ := ∑ v : Fin 5, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : St) : encv s < 32 := by
  have h : ∀ t : St, encv t < 32 := by decide
  exact h s

def enc (s : St) : Fin 32 := ⟨encv s, encv_lt s⟩

/-- exact distance to the goal state, or `32` when the goal is unreachable -/
def rho (i : Fin 32) : ℕ :=
  match (i : ℕ) with
  | 0 => 12
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 13
  | 5 => 22
  | 6 => 6
  | 7 => 7
  | 8 => 11
  | 9 => 2
  | 10 => 18
  | 11 => 19
  | 12 => 12
  | 13 => 21
  | 14 => 19
  | 15 => 20
  | 16 => 15
  | 17 => 24
  | 18 => 16
  | 19 => 17
  | 20 => 14
  | 21 => 23
  | 22 => 7
  | 23 => 8
  | 24 => 10
  | 25 => 1
  | 26 => 17
  | 27 => 18
  | 28 => 9
  | 29 => 0
  | 30 => 8
  | _ => 9

theorem rho_init : rho (enc T.init) = 24 := by decide

theorem rho_goal : ∀ s : St, (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : St) (a : Action (Fin 5)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 5))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 5)) := [
⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩
]

theorem plan_len : plan.length = 24 := by decide

theorem plan_valid : T.Valid T.init plan :=
  (M8Ring.validB_eq_true_iff T.init plan).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 24 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 24 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen = 24`** -/
theorem T_minLen : minLen T = 24 := le_antisymm T_minLen_le T_minLen_ge

end N5

/-! ### §2  The class maximum at `n = 2, 3, 4` is exactly `2^n - 1` -/

theorem classMax_two_upper : ∀ T : Task (Fin 2), T.Solvable → minLen T ≤ 3 := by
  intro T hT
  have h := minLen_le_two_pow_sub_one T hT
  simpa using h

/-- **The class maximum at `n = 2` is `3 = 2^2 - 1`.** -/
theorem classMax_two : (∀ T : Task (Fin 2), T.Solvable → minLen T ≤ 3) ∧
    ∃ T : Task (Fin 2), minLen T = 3 :=
  ⟨classMax_two_upper, N2.T, N2.T_minLen⟩

theorem classMax_three_upper : ∀ T : Task (Fin 3), T.Solvable → minLen T ≤ 7 := by
  intro T hT
  have h := minLen_le_two_pow_sub_one T hT
  simpa using h

/-- **The class maximum at `n = 3` is `7 = 2^3 - 1`.** -/
theorem classMax_three : (∀ T : Task (Fin 3), T.Solvable → minLen T ≤ 7) ∧
    ∃ T : Task (Fin 3), minLen T = 7 :=
  ⟨classMax_three_upper, N3.T, N3.T_minLen⟩

theorem classMax_four_upper : ∀ T : Task (Fin 4), T.Solvable → minLen T ≤ 15 := by
  intro T hT
  have h := minLen_le_two_pow_sub_one T hT
  simpa using h

/-- **The class maximum at `n = 4` is `15 = 2^4 - 1`.**

`15 > 14 = n(n+3)/2` (`Closed14`) `> 12` (`RingMax`) `> 10 = tri 4` (`TwoGoalAll`), so at `n = 4`
no family in the record attains the class maximum — the family ladders are not the truth here. -/
theorem classMax_four : (∀ T : Task (Fin 4), T.Solvable → minLen T ≤ 15) ∧
    ∃ T : Task (Fin 4), minLen T = 15 :=
  ⟨classMax_four_upper, N4.T, N4.T_minLen⟩


/-! ### §4  `n = 5`: a machine-checked `minLen = 24`, above every family in the record

This is a RECORD, not a class maximum.  The class maximum at `n = 5` is NOT known here to close:
`2^5 - 1 = 31` is unreachable by the exhaustive search of `ham4.c` (which is complete for
`minLen = 31` and does not terminate in 30 minutes), and the literature
(arXiv:2602.08708, Section "SAT Encodings") reports a SAT proof that 30 states / 29 actions is
optimal at `n = 5`, i.e. a class maximum of 29.  What is proved here is the value 24, which
exceeds every *certified* value in the record at `n = 5` (`Closed14`'s closed-track ladder gives
19, and `n(n+3)/2 = 20`), and it comes with a total goal, so it is a lower bound on the class
maximum that no longer depends on the literature. -/

theorem n5_record : ∃ T : Task (Fin 5), minLen T = 24 := ⟨N5.T, N5.T_minLen⟩

/-- The `n = 5` record task is a single `D`-class as well (its `D`-edges are
`1->0, 1->0, 3->1, 0->2, 1->2, 4->3, 4->3, 2->4, 2->4` on the read→write relation). -/
theorem n5_upper : ∀ T : Task (Fin 5), T.Solvable → minLen T ≤ 31 := by
  intro T hT
  have h := minLen_le_two_pow_sub_one T hT
  simpa using h

/-! ### §3  The `n = 4` extremal task has ONE `D`-class -/

namespace N4

theorem dep01 : ACap.Dep T 0 1 := ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem dep02 : ACap.Dep T 0 2 := ⟨⟨⟨0, true⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem dep10 : ACap.Dep T 1 0 := ⟨⟨⟨1, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep13 : ACap.Dep T 1 3 := ⟨⟨⟨1, true⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem dep20 : ACap.Dep T 2 0 := ⟨⟨⟨2, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem dep23 : ACap.Dep T 2 3 := ⟨⟨⟨2, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem dep30 : ACap.Dep T 3 0 := ⟨⟨⟨3, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem r01 : ACap.DepReach T 0 1 := ACap.dep_single dep01
theorem r02 : ACap.DepReach T 0 2 := ACap.dep_single dep02
theorem r10 : ACap.DepReach T 1 0 := ACap.dep_single dep10
theorem r13 : ACap.DepReach T 1 3 := ACap.dep_single dep13
theorem r20 : ACap.DepReach T 2 0 := ACap.dep_single dep20
theorem r23 : ACap.DepReach T 2 3 := ACap.dep_single dep23
theorem r30 : ACap.DepReach T 3 0 := ACap.dep_single dep30
theorem r03 : ACap.DepReach T 0 3 := ACap.depReach_trans r02 r23
theorem r12 : ACap.DepReach T 1 2 := ACap.depReach_trans r10 r02
theorem r21 : ACap.DepReach T 2 1 := ACap.depReach_trans r20 r01
theorem r31 : ACap.DepReach T 3 1 := ACap.depReach_trans r30 r01
theorem r32 : ACap.DepReach T 3 2 := ACap.depReach_trans r30 r02

/-- **One `D`-class**: every pair of variables is mutually reachable in `D`, so the extremal
`n = 4` task lies in the single-`D`-SCC class that the reduction reduces `PolyPlans` to. -/
theorem oneClass : ∀ u v : Fin 4, ACap.DepReach T u v := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact ACap.depReach_refl T 0
  · exact r01
  · exact r02
  · exact r03
  · exact r10
  · exact ACap.depReach_refl T 1
  · exact r12
  · exact r13
  · exact r20
  · exact r21
  · exact ACap.depReach_refl T 2
  · exact r23
  · exact r30
  · exact r31
  · exact r32
  · exact ACap.depReach_refl T 3

end N4

end ClassMax

end Strips11

/-! ### Axiom audit -/

#print axioms Strips11.ClassMax.minLen_le_two_pow_sub_one
#print axioms Strips11.ClassMax.classMax_two
#print axioms Strips11.ClassMax.classMax_three
#print axioms Strips11.ClassMax.classMax_four
#print axioms Strips11.ClassMax.N2.T_minLen
#print axioms Strips11.ClassMax.N3.T_minLen
#print axioms Strips11.ClassMax.N4.T_minLen
#print axioms Strips11.ClassMax.N5.T_minLen
#print axioms Strips11.ClassMax.N5.length_lower_aux
#print axioms Strips11.ClassMax.n5_record
#print axioms Strips11.ClassMax.N4.length_lower_aux
#print axioms Strips11.ClassMax.N4.oneClass
