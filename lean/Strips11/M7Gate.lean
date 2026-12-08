/-
  **GATE PAIRS ARE THE OBSTRUCTION IN THE SOURCE DIRECTION** (swarm `smwd9ibe0`, member m7, d6).

  Direction d6 asks what the subcube-uniformity (P2) of a STRIPS-1-1 orientation gives for the
  per-variable count `wcnt pi v`.  The P2 fact that matters for the *source* (reader) side is:

  > an action `(u,p) -> (v,c)` decides every edge of direction `v` inside the subcube `x_u = p`.
    Hence, when a task contains both `(u,p) -> (v,false)` and `(u,p) -> (v,true)`, the variable `v`
    is a TOGGLE inside the subcube `x_u = p`: from any state with `x_u = p` one step sets `x_v` to
    either value.  Call such a task a GATE at `(u,p)` for `v`.

  Three results:

  (1) `gatePair_control`: the gate is exactly the toggle — from every state satisfying the shared
      precondition literal, both values of `v` are one step away (`GatePair` is the definition).

  (2) `gatePair_of_gate_flip`: a gate pair EXISTS in the task whenever a valid plan writes `v` twice
      in a row on the same reader `u` without touching `u` (M8Collision's collision law plus the
      fact that the two actions cannot be equal — the intermediate state must move).  So the gate
      term in the source payment is not a defect of a particular task: it is forced by the plan.

  (3) THE SHARPENING, machine-checked at `n = 4`: `M8Collision.wcnt_le_single_reader` and
      `wcnt_le_one_of_cold_single_reader` carry `GateFreeOn T v` as a hypothesis, and it CANNOT be
      dropped — not even when there is literally ONE reader variable and that reader is never
      written in the plan.  `T4` below is `NoSelf`, `SingleReader T 1 0` holds, the reader `1` is
      written 0 times in the certified shortest plan, and `0` is written 3 times, so every law of
      the form `wcnt v <= wcnt u + 1` fails there by 2.  (`1 < 3`.)  The dependent-direction law
      `M5Refeed.wcnt_le_one_add_sum_dep` is TIGHT on the same plan (`3 = 1 + 2` at `dependents 0 =
      {3}`), which is the record's reversed payment direction confirmed on a task whose payment is
      broken.

  Consequences for the route, stated so they can be checked: any proof of `P4n` that proceeds by
  "charge the writes of `v` to its readers" must either assume `GateFreeOn` (there is a theorem,
  `M8Collision.wcnt_le_single_reader`) or pay for gate flips in a currency other than the readers'
  write counts.  This file shows the gate term cannot be removed from the hypothesis list.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`; the only
  `decide`s are over the concrete task `T4` (four variables, six actions, sixteen states) and over
  `fin_cases`-free finite statements.
-/
import Strips11.M8Collision
import Strips11.Bellman

set_option maxRecDepth 100000

namespace Strips11
namespace M7Gate

open Strips11.Witness
open Strips11.M2Delta
open Strips11.M8Collision

variable {n : ℕ}

/-! ## §1  Gate pairs: P2 made operational

A *gate pair* at the literal `ℓ` for `v` is two task actions with the same precondition literal `ℓ`
and the same effect variable `v`, but opposite effect values.  By subcube-uniformity this is exactly
"`v` is a toggle on the subcube `x_ℓ = true`".  -/

/-- **A gate pair at `ℓ` for `v`**: two actions of `T` with the same precondition literal, both
writing `v`, with different effect values. -/
def GatePair (T : Task (Fin n)) (ℓ : Lit (Fin n)) (v : Fin n) : Prop :=
  ∃ a ∈ T.acts, ∃ b ∈ T.acts, a.pre = ℓ ∧ b.pre = ℓ ∧ a.eff.var = v ∧ b.eff.var = v ∧
    a.eff.val ≠ b.eff.val

/-- Two literals agreeing on variable and value are equal (the `Lit` structure has no `ext` lemma
in this development). -/
theorem lit_eq_of_var_val {n : ℕ} {v : Fin n} {l₁ l₂ : Lit (Fin n)}
    (h₁ : l₁.var = v) (h₂ : l₂.var = v) (h₃ : l₁.val = l₂.val) : l₁ = l₂ := by
  cases l₁; cases l₂; simp_all

/-- Two actions agreeing on precondition and effect are equal. -/
theorem action_eq_of_pre_eff {n : ℕ} {a b : Action (Fin n)}
    (h₁ : a.pre = b.pre) (h₂ : a.eff = b.eff) : a = b := by
  cases a; cases b; simp_all

/-- **A gate pair is a toggle (P2).**  From every state satisfying the shared precondition literal,
each value of `v` is reached in one step by an action of the task.  This is precisely the content of
subcube-uniformity on the `v`-edges of the subcube `x_ℓ = true`: one pair of actions, `2^(n-2)` pairs
of edges. -/
theorem gatePair_control {T : Task (Fin n)} {ℓ : Lit (Fin n)} {v : Fin n}
    (h : GatePair T ℓ v) {s : State (Fin n)} (hs : s.Sat ℓ) (c : Bool) :
    ∃ a ∈ T.acts, s.Sat a.pre ∧ (step s a) v = c := by
  obtain ⟨a, ha, b, hb, hapre, hbpre, haeff, hbeff, hval⟩ := h
  have hsat_a : s.Sat a.pre := by rw [hapre]; exact hs
  have hsat_b : s.Sat b.pre := by rw [hbpre]; exact hs
  have key : ∀ x : Action (Fin n), x.eff.var = v → x.eff.val = c → (step s x) v = c := by
    intro x hx hc
    show (s.set x.eff) v = c
    rw [← hx, State.set_same, hc]
  have hc : a.eff.val = c ∨ b.eff.val = c := by
    rcases Bool.eq_false_or_eq_true a.eff.val with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true b.eff.val with h2 | h2 <;>
        rcases Bool.eq_false_or_eq_true c with h3 | h3 <;> simp_all
  rcases hc with hc | hc
  · exact ⟨a, ha, hsat_a, key a haeff hc⟩
  · exact ⟨b, hb, hsat_b, key b hbeff hc⟩

/-- **A gate flip forces a gate pair in the task.**  If a valid plan writes `v` at two consecutive
`v`-positions, both reading the same variable `u ≠ v`, without writing `u` in between, and the second
step moves the state, then the task contains a gate pair at the shared precondition literal.

(M8Collision's `gate_pair_of_same_reader` gives the shared literal and `a ≠ b`; the `GatePair` form
below records that the two actions differ in the EFFECT VALUE, which is what makes `v` a toggle.) -/
theorem gatePair_of_gate_flip {T : Task (Fin n)} {s : State (Fin n)}
    {α β γ : List (Action (Fin n))} {a b : Action (Fin n)} {v u : Fin n}
    (hV : T.Valid s (α ++ a :: β ++ b :: γ))
    (hae : a.eff.var = v) (hbe : b.eff.var = v)
    (hap : a.pre.var = u) (hbp : b.pre.var = u) (huv : u ≠ v)
    (hβv : ∀ z ∈ β, z.eff.var ≠ v) (hβu : ∀ z ∈ β, z.eff.var ≠ u)
    (hid : step (run s (α ++ a :: β)) b ≠ run s (α ++ a :: β)) :
    GatePair T a.pre v := by
  obtain ⟨hpre, hne⟩ := gate_pair_of_same_reader hV hae hbe hap hbp huv hβv hβu hid
  have h1 : T.Valid s (α ++ a :: β) :=
    ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).1 hV).1
  have h2 : T.Valid (run s (α ++ a :: β)) (b :: γ) :=
    ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).1 hV).2
  have ha_mem : a ∈ T.acts := ((Bounds.valid_append T s α (a :: β)).1 h1).2.1
  have hb_mem : b ∈ T.acts := h2.1
  refine ⟨a, ha_mem, b, hb_mem, rfl, hpre.symm, hae, hbe, ?_⟩
  intro hval
  exact hne (action_eq_of_pre_eff hpre (lit_eq_of_var_val hae hbe hval))

/-! ## §2  The counterexample at `n = 4`: the gate hypothesis of the single-reader law is necessary

Variables `0` (= `v`, the hot variable), `1` (= `u`, the single cold reader), `2`, `3`.
All actions have one precondition literal and one effect literal, and `pre.var ≠ eff.var`, so the
task is `NoSelf`.  Every action writing `0` reads variable `1`, so `SingleReader T 1 0` holds.  The
two actions on the literal `(1,false)` writing `0` form a gate pair, hence `GateFreeOn T 0` fails.
The certified shortest plan to the goal state `(x0,x1,x2,x3) = (1,0,1,0)` has length 6, writes `0`
three times and `1` zero times. -/

namespace T4

abbrev St := State (Fin 4)

/-- Goal: the full state `x0 = true`, `x1 = false`, `x2 = true`, `x3 = false`. -/
def goalL : List (Lit (Fin 4)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩]

/-- Six actions; `pre.var ≠ eff.var` for all of them. -/
def actL : List (Action (Fin 4)) := [
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩
]

def initS : St := fun _ => false

def T : Task (Fin 4) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

/-! ### §2.1  An exact distance table (the lower bound) -/

def encv (s : St) : ℕ := ∑ v : Fin 4, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : St) : encv s < 16 := by
  have h : ∀ t : St, encv t < 16 := by decide
  exact h s

def enc (s : St) : Fin 16 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the goal state `5 = (1,0,1,0)`; `0` on states not reachable from the initial
state (where the value is irrelevant, the admissibility inequality is what matters). -/
def rho (i : Fin 16) : ℕ :=
  match (i : ℕ) with
  | 0 => 6
  | 1 => 5
  | 4 => 1
  | 8 => 3
  | 9 => 4
  | 12 => 2
  | 13 => 3
  | _ => 0

theorem rho_init : rho (enc T.init) = 6 := by decide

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

/-! ### §2.2  The certified shortest plan -/

def plan : List (Action (Fin 4)) := [
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩
]

theorem plan_len : plan.length = 6 := by decide

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 6 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 6 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen T4 = 6`. -/
theorem T_minLen : minLen T = 6 := le_antisymm T_minLen_le T_minLen_ge

/-! ### §2.3  The structural facts about `T4` -/

theorem noSelf_T4 : NoSelf T := by
  intro a ha
  have ha' : a ∈ actL := by simpa [T] using ha
  have hall : actL.all (fun a => a.pre.var != a.eff.var) = true := by decide
  have h := (List.all_eq_true).1 hall a ha'
  simpa using h

/-- Every action writing `0` reads variable `1`: a SINGLE reader. -/
theorem singleReader_T4 : SingleReader T 1 0 := by
  intro a ha heff
  have ha' : a ∈ actL := by simpa [T] using ha
  have hall : actL.all (fun a => a.eff.var != 0 || a.pre.var == 1) = true := by decide
  have h := (List.all_eq_true).1 hall a ha'
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact h.resolve_left (by simpa using heff)

/-- The literal `(1,false)` carries a gate pair for `0`, so `T4` is not gate-free at `0`. -/
theorem gatePair_T4 : GatePair T ⟨1, false⟩ 0 := by
  refine ⟨⟨⟨1, false⟩, ⟨0, false⟩⟩, by decide, ⟨⟨1, false⟩, ⟨0, true⟩⟩, by decide,
    rfl, rfl, rfl, rfl, ?_⟩
  decide

theorem not_gateFree_T4 : ¬ GateFreeOn T 0 := by
  intro hgf
  have h1 : (⟨⟨1, false⟩, ⟨0, false⟩⟩ : Action (Fin 4)) ∈ T.acts := by decide
  have h2 : (⟨⟨1, false⟩, ⟨0, true⟩⟩ : Action (Fin 4)) ∈ T.acts := by decide
  have heq : (⟨⟨1, false⟩, ⟨0, false⟩⟩ : Action (Fin 4)) = ⟨⟨1, false⟩, ⟨0, true⟩⟩ :=
    hgf _ h1 _ h2 rfl rfl rfl
  exact absurd heq (by decide)

theorem plan_wcnt_zero : wcnt plan 0 = 3 := by decide

theorem plan_wcnt_one : wcnt plan 1 = 0 := by decide

theorem plan_wcnt_two : wcnt plan 2 = 1 := by decide

theorem plan_wcnt_three : wcnt plan 3 = 2 := by decide

/-! ### §2.4  The headline: the gate-free hypothesis cannot be dropped -/

/-- **The conclusion of `M8Collision.wcnt_le_single_reader` fails at `T4`.**  There, `v = 0`,
`u = 1`, `SingleReader T 1 0`, `T` is `NoSelf`, the plan is a shortest plan and `1` is never
written — yet `0` is written 3 times, i.e. `2` more than `wcnt u + 1`. -/
theorem single_reader_law_fails : ¬ (wcnt plan 0 ≤ wcnt plan 1 + 1) := by
  rw [plan_wcnt_zero, plan_wcnt_one]
  decide

/-- **The `GateFreeOn` hypothesis of `M8Collision.wcnt_le_single_reader` CANNOT be dropped.**
The schematic law "`NoSelf` + one reader + shortest plan ⟹ `wcnt v ≤ wcnt u + 1`" is FALSE, at
`n = 4`, with a single reader, with the reader never written, and with the gap equal to `2`. -/
theorem gateFree_hypothesis_necessary :
    ¬ (∀ (T : Task (Fin 4)) (u v : Fin 4), NoSelf T → SingleReader T u v →
        ∀ π : List (Action (Fin 4)), T.Solves π → π.length = minLen T →
          wcnt π v ≤ wcnt π u + 1) := by
  intro h
  have hle := h T 1 0 noSelf_T4 singleReader_T4 plan plan_solves (by rw [plan_len, T_minLen])
  rw [plan_wcnt_zero, plan_wcnt_one] at hle
  exact absurd hle (by decide)

/-- **The flip-density ceiling is ATTAINED here.**  `2 * wcnt v = |π|`: half of the steps of this
shortest plan write `v`.  (The record's `two_mul_wcnt_le` is an inequality in the same direction, so
this is its sharpness witness on a task whose single reader is cold — i.e. density `1/2` is
compatible with `SingleReader` and a cold reader, and is broken only by `GateFreeOn`.) -/
theorem density_attained : 2 * wcnt plan 0 = plan.length := by
  rw [plan_wcnt_zero, plan_len]

/-- **The gate hypothesis is necessary (explicit form).**  There is a `NoSelf` task on four
variables with a single reader `u` for `v`, and a certified SHORTEST plan, in which `u` is never
written and `v` is written three times.  So `M8Collision.wcnt_le_single_reader` and
`wcnt_le_one_of_cold_single_reader` cannot have `GateFreeOn` removed — not even with one reader and
a cold one. -/
theorem gate_free_necessary :
    ∃ (T : Task (Fin 4)) (u v : Fin 4) (π : List (Action (Fin 4))),
      NoSelf T ∧ SingleReader T u v ∧ T.Solves π ∧ π.length = minLen T ∧
        wcnt π u = 0 ∧ 3 ≤ wcnt π v ∧ ¬ GateFreeOn T v :=
  ⟨T, 1, 0, plan, noSelf_T4, singleReader_T4, plan_solves, by rw [plan_len, T_minLen],
    plan_wcnt_one, by rw [plan_wcnt_zero], not_gateFree_T4⟩

/-- **And the plan's three writes of `v` are all gate flips**: they share the precondition literal
`(1,false)`.  So the failure is exactly the gate mechanism, not an accident of two different
readers. -/
theorem plan_v_writes_same_literal :
    ∀ a ∈ plan, a.eff.var = 0 → a.pre = ⟨1, false⟩ := by decide

/-- **The dependent-direction law is TIGHT on this plan**, which is the record's reversed payment
direction: `wcnt v = 1 + sum over dependents`.  The dependents of `0` are `{3}`
(the two actions reading `0` both write `3`), and `wcnt 3 = 2 = 3 - 1`. -/
theorem dep_law_tight :
    M5Refeed.depSet T 0 = {3} ∧ wcnt plan 0 = 1 + ∑ w ∈ M5Refeed.depSet T 0, wcnt plan w := by
  have hdep : M5Refeed.depSet T 0 = ({3} : Finset (Fin 4)) := by decide
  refine ⟨hdep, ?_⟩
  rw [hdep, plan_wcnt_zero]
  decide

end T4


/-! ## §2.5  A SECOND example, at `n = 7`: the deficit is not a constant

Same class (`NoSelf`, one reader, that reader never written), but `v` is written FOUR times, so no law
`wcnt v <= wcnt u + c` with `c <= 3` can hold either.  Found by the action-set search in `exp7.py` /
`exp8.py`; everything below is certified. -/

namespace T7

abbrev St := State (Fin 7)

def goalL : List (Lit (Fin 7)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩]

def actL : List (Action (Fin 7)) := [
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨6, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨5, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩
]

def initS : St := fun _ => false

def T : Task (Fin 7) := { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : St) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : St) : encv s < 128 := by
  have h : ∀ t : St, encv t < 128 := by decide
  exact h s

def enc (s : St) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the goal state; `0` off the reachable set. -/
def rho (i : Fin 128) : ℕ :=
  match (i : ℕ) with
  | 0 => 12
  | 1 => 11
  | 2 => 100
  | 3 => 100
  | 4 => 5
  | 5 => 4
  | 6 => 100
  | 7 => 100
  | 8 => 7
  | 9 => 6
  | 10 => 100
  | 11 => 100
  | 12 => 6
  | 13 => 5
  | 14 => 100
  | 15 => 100
  | 16 => 9
  | 17 => 10
  | 18 => 100
  | 19 => 100
  | 20 => 2
  | 21 => 3
  | 22 => 100
  | 23 => 100
  | 24 => 8
  | 25 => 7
  | 26 => 100
  | 27 => 100
  | 28 => 7
  | 29 => 6
  | 30 => 100
  | 31 => 100
  | 32 => 11
  | 33 => 10
  | 34 => 100
  | 35 => 100
  | 36 => 4
  | 37 => 3
  | 38 => 100
  | 39 => 100
  | 40 => 6
  | 41 => 5
  | 42 => 100
  | 43 => 100
  | 44 => 5
  | 45 => 4
  | 46 => 100
  | 47 => 100
  | 48 => 8
  | 49 => 9
  | 50 => 100
  | 51 => 100
  | 52 => 1
  | 53 => 2
  | 54 => 100
  | 55 => 100
  | 56 => 7
  | 57 => 8
  | 58 => 100
  | 59 => 100
  | 60 => 6
  | 61 => 7
  | 62 => 100
  | 63 => 100
  | 64 => 100
  | 65 => 100
  | 66 => 100
  | 67 => 100
  | 68 => 100
  | 69 => 100
  | 70 => 100
  | 71 => 100
  | 72 => 100
  | 73 => 100
  | 74 => 100
  | 75 => 100
  | 76 => 100
  | 77 => 100
  | 78 => 100
  | 79 => 100
  | 80 => 100
  | 81 => 100
  | 82 => 100
  | 83 => 100
  | 84 => 100
  | 85 => 100
  | 86 => 100
  | 87 => 100
  | 88 => 100
  | 89 => 100
  | 90 => 100
  | 91 => 100
  | 92 => 100
  | 93 => 100
  | 94 => 100
  | 95 => 100
  | 96 => 6
  | 97 => 5
  | 98 => 100
  | 99 => 100
  | 100 => 3
  | 101 => 2
  | 102 => 100
  | 103 => 100
  | 104 => 5
  | 105 => 4
  | 106 => 100
  | 107 => 100
  | 108 => 4
  | 109 => 3
  | 110 => 100
  | 111 => 100
  | 112 => 7
  | 113 => 8
  | 114 => 100
  | 115 => 100
  | 116 => 0
  | 117 => 1
  | 118 => 100
  | 119 => 100
  | 120 => 6
  | 121 => 7
  | 122 => 100
  | 123 => 100
  | 124 => 5
  | 125 => 6
  | 126 => 100
  | 127 => 100
  | _ => 0

theorem rho_init : rho (enc T.init) = 12 := by decide

theorem rho_goal : ∀ s : St, (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : St) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : St) (π : List (Action (Fin 7))), T.Valid s π →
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

def plan : List (Action (Fin 7)) := [
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨6, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩
]

theorem plan_len : plan.length = 12 := by decide

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 12 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 12 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen = 12`** for this task. -/
theorem T_minLen : minLen T = 12 := le_antisymm T_minLen_le T_minLen_ge

theorem noSelf_T7 : NoSelf T := by
  intro a ha
  have ha' : a ∈ actL := by simpa [T] using ha
  have hall : actL.all (fun a => a.pre.var != a.eff.var) = true := by decide
  have h := (List.all_eq_true).1 hall a ha'
  simpa using h

theorem singleReader_T7 : SingleReader T 1 0 := by
  intro a ha heff
  have ha' : a ∈ actL := by simpa [T] using ha
  have hall : actL.all (fun a => a.eff.var != 0 || a.pre.var == 1) = true := by decide
  have h := (List.all_eq_true).1 hall a ha'
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact h.resolve_left (by simpa using heff)

theorem gatePair_T7 : GatePair T ⟨1, false⟩ 0 := by
  refine ⟨⟨⟨1, false⟩, ⟨0, false⟩⟩, by decide, ⟨⟨1, false⟩, ⟨0, true⟩⟩, by decide,
    rfl, rfl, rfl, rfl, ?_⟩
  decide

theorem plan_wcnt_zero : wcnt plan 0 = 4 := by decide

theorem plan_wcnt_one : wcnt plan 1 = 0 := by decide

/-- **No constant `c ≤ 3` bounds the deficit.**  `SingleReader T 1 0`, the reader is never written,
and `v = 0` is written `4 = c + 1` times with `c = 3`. -/
theorem no_three_bound :
    ¬ (∀ (T : Task (Fin 7)) (u v : Fin 7), NoSelf T → SingleReader T u v →
        ∀ π : List (Action (Fin 7)), T.Solves π → π.length = minLen T → wcnt π u = 0 →
          wcnt π v ≤ 3) := by
  intro h
  have hle := h T 1 0 noSelf_T7 singleReader_T7 plan plan_solves
    (by rw [plan_len, T_minLen]) plan_wcnt_one
  rw [plan_wcnt_zero] at hle
  exact absurd hle (by decide)

end T7

/-! ## §3  Audit -/

#print axioms Strips11.M7Gate.gatePair_control
#print axioms Strips11.M7Gate.gatePair_of_gate_flip
#print axioms Strips11.M7Gate.T4.T_minLen
#print axioms Strips11.M7Gate.T4.single_reader_law_fails
#print axioms Strips11.M7Gate.T4.gate_free_necessary
#print axioms Strips11.M7Gate.T4.gateFree_hypothesis_necessary
#print axioms Strips11.M7Gate.T4.density_attained
#print axioms Strips11.M7Gate.T4.plan_v_writes_same_literal
#print axioms Strips11.M7Gate.T4.dep_law_tight
#print axioms Strips11.M7Gate.T7.T_minLen
#print axioms Strips11.M7Gate.T7.gatePair_T7
#print axioms Strips11.M7Gate.T7.plan_wcnt_zero
#print axioms Strips11.M7Gate.T7.no_three_bound

end M7Gate
end Strips11
