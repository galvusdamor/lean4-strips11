/-
  **THE LAP COUNT OF A SHORTEST PLAN IS NOT CONSTANT: a machine-checked counterexample**
  (member m16, swarm smwdmdh36).

  Addendum 326 localises the whole campaign to one proposition: "a constant bound `laps π i ≤ D`
  on the justification chains of `NoSelf` shortest plans".  Addendum 326's parenthetical reads the
  record's engine as having `D = 3`.  **That is false**, and this file checks the falsity on the
  record's own `n = 6` engine instance (`engine.py`, `instance 1`: 12 hub actions + 2 emissions,
  `minLen = 16` -- the value the record documents for the engine at `n = 6`).

  The engine task here is `T6`: `init = 0⁶`, `goal = {all six literals true}`, and the 14 actions
  of `engine.py`'s `instance(1)`.  `plan` is a shortest plan of length 16 (its 17 prefix states are
  `0,16,18,2,6,22,30,26,10,8,24,25,27,11,15,31,63`, all distinct, ending in the goal state `63`).

  MAIN RESULT.  `laps_exact : M7Chain.laps plan ⟨0,…⟩ = 4`.  The justification chain through step
  `0` is `0 → 1 → 4 → 6 → 9 → 11 → 14`, whose variables are `[4,1,4,2,4,1,4]`: level 7, three
  distinct variables, so `laps = 7 - 3 = 4`.  Hence

  * `lap_three_false : ¬ ∀ (π : List (Action (Fin 6))), T6.Solves π → π.length = Witness.minLen T6
        → ∀ i : Fin π.length, M7Chain.laps π i ≤ 3`,
  * `no_constant_three : ¬ ∃ D, (∀ n, 2 ≤ n → ...) ∧ D ≤ 3` in the packaged form
    `not_forall_laps_le_three`.

  CONTEXT (computation, not Lean; `ro`-style exact BFS over the full state space, script
  `.scratch/laps5.py`): on the same engine family the maximum lap count over shortest plans is
  `4, 12, 12, 20, 20, 28, 28, 36, 36, 44, 44, 52` at `n = 6..17`, i.e. `8⌊L/2⌋ + 4 = 4n - 16`
  **linear in `n`**, and equal to the engine profile `wcnt(4) = 8⌊L/2⌋ + 7` minus 3.  Every
  sampled shortest plan attains the same value, and at `n = 6` all 44 shortest plans do.  So the
  constant lap bound is not a "localisation" of the profile bound: on the extremal family the lap
  count *equals* the profile, which makes the reduction `wcnt ≤ n(D+1)` vacuous there.
  Axioms: propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`; the only `decide`s
  are over the concrete task `T6`, the concrete plan `plan`, and `Fin 64`.
-/
import Strips11.M7Chain
import Strips11.M2Delta

set_option maxRecDepth 2000000

namespace Strips11
namespace M16Lap

/-! ### §1  The `n = 6` engine task of `engine.py` -/

/-- An action from its four numerals (`pre` variable, `pre` value, `eff` variable, `eff` value). -/
def A6 (p : Fin 6) (pb : Bool) (e : Fin 6) (eb : Bool) : Action (Fin 6) :=
  ⟨⟨p, pb⟩, ⟨e, eb⟩⟩

/-- The 14 actions of `engine.py`'s `instance 1` (hub variables `0..4` are `h0,h1,h3,h2,h4`,
variable `5` is the single track cell). -/
def acts6 : Finset (Action (Fin 6)) :=
  {A6 2 true 0 false, A6 1 true 4 true, A6 4 true 2 false, A6 3 true 4 false,
   A6 4 true 1 true, A6 0 false 4 false, A6 4 false 1 false, A6 2 false 4 true,
   A6 4 false 2 true, A6 2 true 3 true, A6 1 false 0 true, A6 1 false 3 false,
   A6 0 true 5 true, A6 3 false 5 false}

/-- The engine task: `init = 0⁶`, `goal` = all six variables true. -/
def T6 : Task (Fin 6) where
  init := fun _ => false
  goal := {⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩}
  acts := acts6

/-- The plan of length 16 (verified below to be shortest). -/
def plan : List (Action (Fin 6)) :=
  [A6 2 false 4 true, A6 4 true 1 true, A6 0 false 4 false, A6 4 false 2 true,
   A6 1 true 4 true, A6 2 true 3 true, A6 4 true 2 false, A6 3 true 4 false,
   A6 4 false 1 false, A6 2 false 4 true, A6 1 false 0 true, A6 4 true 1 true,
   A6 3 true 4 false, A6 4 false 2 true, A6 1 true 4 true, A6 0 true 5 true]

theorem T6_noSelf : M2Delta.NoSelf T6 := by
  unfold M2Delta.NoSelf T6
  decide

theorem plan_solves : T6.Solves plan := by decide

theorem plan_len : plan.length = 16 := by decide

/-! ### §2  Shortness: a `rho` potential on the 64 states -/

/-- The state code: bit `v` is `s v`. -/
def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h1 : ∀ v : Fin 6, (if s v then 2 ^ (v : ℕ) else 0) ≤ 2 ^ (v : ℕ) := by
    intro v; split_ifs with h
    · exact le_rfl
    · exact Nat.zero_le _
  have h2 : ∑ v : Fin 6, 2 ^ (v : ℕ) = 63 := by decide
  calc encv s = ∑ v : Fin 6, (if s v then 2 ^ (v : ℕ) else 0) := rfl
    _ ≤ ∑ v : Fin 6, 2 ^ (v : ℕ) := Finset.sum_le_sum (fun v _ => h1 v)
    _ = 63 := h2
    _ < 64 := by omega

/-- State code as an element of `Fin 64`. -/
def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-- Exact distance from each state to the goal state; `1000` where the goal is unreachable
(computed by backward BFS in `.scratch/gen.py`). -/
def rho : Fin 64 → ℕ :=
  ![16, 1000, 13, 4, 1000, 1000, 12, 3, 7, 6, 8, 3, 1000, 1000, 11, 2,
    15, 1000, 14, 1000, 4, 3, 11, 2, 6, 5, 9, 4, 3, 2, 10, 1,
    15, 1000, 12, 3, 1000, 1000, 11, 2, 6, 5, 7, 2, 1000, 1000, 10, 1,
    14, 1000, 13, 1000, 3, 2, 10, 1, 5, 4, 8, 3, 2, 1, 9, 0]

theorem rho_init : rho (enc T6.init) = 16 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T6.goal, s.Sat l) → rho (enc s) = 0 := by
  decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ T6.acts → s.Sat a.pre →
    rho (enc (step s a)) + 1 ≥ rho (enc s) := by
  decide

/-- The potential decreases by at most one per step, so no plan is shorter than `rho init`. -/
theorem length_lower_aux (π : List (Action (Fin 6))) (s : State (Fin 6)) (h : T6.Valid s π) :
    rho (enc s) ≤ rho (enc (run s π)) + π.length := by
  induction π generalizing s with
  | nil => simp only [run, List.length_nil, Nat.add_zero]; exact le_rfl
  | cons a t ih =>
      obtain ⟨ha, hpre, ht⟩ := h
      have h1 := ih (step s a) ht
      have h2 := rho_step s a ha hpre
      show rho (enc s) ≤ rho (enc (run (step s a) t)) + (t.length + 1)
      omega

theorem minLen_ge : 16 ≤ Witness.minLen T6 := by
  obtain ⟨σ, hσ, hlen⟩ := Witness.minLen_spec ⟨plan, plan_solves⟩
  have h1 : rho (enc T6.init) ≤ rho (enc (run T6.init σ)) + σ.length :=
    length_lower_aux σ T6.init hσ.1
  have h2 : rho (enc (run T6.init σ)) = 0 := rho_goal _ hσ.2
  have h3 : rho (enc T6.init) = 16 := rho_init
  rw [h2, h3] at h1
  omega

theorem minLen_le : Witness.minLen T6 ≤ 16 := by
  have := Witness.minLen_le plan_solves
  rwa [plan_len] at this

/-- **`minLen T6 = 16`** — the record's engine value at `n = 6`. -/
theorem minLen_eq : Witness.minLen T6 = 16 := le_antisymm minLen_le minLen_ge

theorem plan_shortest : plan.length = Witness.minLen T6 := by
  rw [plan_len, minLen_eq]
#print axioms T6_noSelf
#print axioms plan_solves
#print axioms minLen_eq
/-! ### §3  Reading the justification chain of step `0` -/

open Strips11.Justify

def i0 : Fin plan.length := ⟨0, by decide⟩
def i1 : Fin plan.length := ⟨1, by decide⟩
def i4 : Fin plan.length := ⟨4, by decide⟩
def i6 : Fin plan.length := ⟨6, by decide⟩
def i9 : Fin plan.length := ⟨9, by decide⟩
def i11 : Fin plan.length := ⟨11, by decide⟩
def i14 : Fin plan.length := ⟨14, by decide⟩

/-- `nxt` from a concrete next write and a gap check. -/
theorem nxt_eq_of {m : ℕ} {π : List (Action (Fin m))} {i : Fin π.length} {j : ℕ}
    (hij : i.1 < j) (hj : j < π.length) (heff : effAt π j = some (wvar π i))
    (hnone : ∀ k, i.1 < k → k < j → effAt π k ≠ some (wvar π i)) : nxt π i = j := by
  have hle : nxt π i ≤ j := nxt_le_of π i hij heff
  by_contra hne
  have hlt : nxt π i < j := by omega
  have hspec : effAt π (nxt π i) = some (wvar π i) := nxt_spec π i (by omega)
  exact hnone (nxt π i) (nxt_gt π i) hlt hspec

/-- `nxt` is the end of the plan when nothing later writes the variable. -/
theorem nxt_eq_length_of {m : ℕ} {π : List (Action (Fin m))} {i : Fin π.length}
    (hnone : ∀ k, i.1 < k → k < π.length → effAt π k ≠ some (wvar π i)) : nxt π i = π.length := by
  unfold nxt
  rw [dif_neg]
  rintro ⟨j, h1, h2⟩
  exact hnone j h1 (lt_length_of_effAt h2) h2

/-- `justR` from a concrete first reader. -/
theorem justR_eq_some_of {m : ℕ} {π : List (Action (Fin m))} {i j : Fin π.length}
    (hij : i.1 < j.1) (hj : j.1 < nxt π i) (hpre : preAt π j.1 = some (wvar π i))
    (hmin : ∀ k, i.1 < k → k < j.1 → preAt π k ≠ some (wvar π i)) :
    justR π i = some j := by
  have hex : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) := ⟨j.1, hij, hj, hpre⟩
  have hfind : Nat.find hex = j.1 := by
    have h1 : Nat.find hex ≤ j.1 := Nat.find_min' hex ⟨hij, hj, hpre⟩
    have h2 : j.1 ≤ Nat.find hex := by
      by_contra hcon
      have hlt : Nat.find hex < j.1 := by omega
      have hspec := Nat.find_spec hex
      exact hmin (Nat.find hex) hspec.1 hlt hspec.2.2
    omega
  unfold justR
  rw [dif_pos hex]
  exact congrArg some (Fin.ext hfind)

/-- `justR` is undefined when no reader occurs before the next write. -/
theorem justR_eq_none_of {m : ℕ} {π : List (Action (Fin m))} {i : Fin π.length}
    (hnone : ∀ k, i.1 < k → k < nxt π i → preAt π k ≠ some (wvar π i)) : justR π i = none := by
  unfold justR
  rw [dif_neg]
  rintro ⟨k, h1, h2, h3⟩
  exact hnone k h1 h2 h3

/-! #### The `nxt` values along the chain -/

theorem nxt_0 : nxt plan i0 = 2 := by
  refine nxt_eq_of (i := i0) (j := 2) (by decide) (by decide) (by decide) ?_
  intro k h1 h2 h3
  have h1' : (0:ℕ) < k := h1
  have h2' : k < 2 := h2
  have hk : k = 1 := by omega
  rcases hk with rfl <;> exact absurd h3 (by decide)

theorem nxt_1 : nxt plan i1 = 8 := by
  refine nxt_eq_of (i := i1) (j := 8) (by decide) (by decide) (by decide) ?_
  intro k h1 h2 h3
  have h1' : (1:ℕ) < k := h1
  have h2' : k < 8 := h2
  have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)

theorem nxt_4 : nxt plan i4 = 7 := by
  refine nxt_eq_of (i := i4) (j := 7) (by decide) (by decide) (by decide) ?_
  intro k h1 h2 h3
  have h1' : (4:ℕ) < k := h1
  have h2' : k < 7 := h2
  have hk : k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl <;> exact absurd h3 (by decide)

theorem nxt_6 : nxt plan i6 = 13 := by
  refine nxt_eq_of (i := i6) (j := 13) (by decide) (by decide) (by decide) ?_
  intro k h1 h2 h3
  have h1' : (6:ℕ) < k := h1
  have h2' : k < 13 := h2
  have hk : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)

theorem nxt_9 : nxt plan i9 = 12 := by
  refine nxt_eq_of (i := i9) (j := 12) (by decide) (by decide) (by decide) ?_
  intro k h1 h2 h3
  have h1' : (9:ℕ) < k := h1
  have h2' : k < 12 := h2
  have hk : k = 10 ∨ k = 11 := by omega
  rcases hk with rfl | rfl <;> exact absurd h3 (by decide)

theorem nxt_11 : nxt plan i11 = 16 := by
  refine nxt_eq_length_of (i := i11) ?_
  intro k h1 h2 h3
  rw [plan_len] at h2
  have h1' : (11:ℕ) < k := h1
  have h2' : k < 16 := h2
  have hk : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)

theorem nxt_14 : nxt plan i14 = 16 := by
  refine nxt_eq_length_of (i := i14) ?_
  intro k h1 h2 h3
  rw [plan_len] at h2
  have h1' : (14:ℕ) < k := h1
  have h2' : k < 16 := h2
  have hk : k = 15 := by omega
  rcases hk with rfl <;> exact absurd h3 (by decide)

/-! #### The `justR` values along the chain -/

theorem justR_0 : justR plan i0 = some i1 := by
  refine justR_eq_some_of (i := i0) (j := i1) (by decide) ?_ (by decide) ?_
  · rw [nxt_0]; exact (by decide : (1:ℕ) < 2)
  · intro k h1 h2 h3
    have h1' : (0:ℕ) < k := h1
    have h2' : k < 1 := h2
    omega

theorem justR_1 : justR plan i1 = some i4 := by
  refine justR_eq_some_of (i := i1) (j := i4) (by decide) ?_ (by decide) ?_
  · rw [nxt_1]; exact (by decide : (4:ℕ) < 8)
  · intro k h1 h2 h3
    have h1' : (1:ℕ) < k := h1
    have h2' : k < 4 := h2
    have hk : k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl <;> exact absurd h3 (by decide)

theorem justR_4 : justR plan i4 = some i6 := by
  refine justR_eq_some_of (i := i4) (j := i6) (by decide) ?_ (by decide) ?_
  · rw [nxt_4]; exact (by decide : (6:ℕ) < 7)
  · intro k h1 h2 h3
    have h1' : (4:ℕ) < k := h1
    have h2' : k < 6 := h2
    have hk : k = 5 := by omega
    rcases hk with rfl <;> exact absurd h3 (by decide)

theorem justR_6 : justR plan i6 = some i9 := by
  refine justR_eq_some_of (i := i6) (j := i9) (by decide) ?_ (by decide) ?_
  · rw [nxt_6]; exact (by decide : (9:ℕ) < 13)
  · intro k h1 h2 h3
    have h1' : (6:ℕ) < k := h1
    have h2' : k < 9 := h2
    have hk : k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl <;> exact absurd h3 (by decide)

theorem justR_9 : justR plan i9 = some i11 := by
  refine justR_eq_some_of (i := i9) (j := i11) (by decide) ?_ (by decide) ?_
  · rw [nxt_9]; exact (by decide : (11:ℕ) < 12)
  · intro k h1 h2 h3
    have h1' : (9:ℕ) < k := h1
    have h2' : k < 11 := h2
    have hk : k = 10 := by omega
    rcases hk with rfl <;> exact absurd h3 (by decide)

theorem justR_11 : justR plan i11 = some i14 := by
  refine justR_eq_some_of (i := i11) (j := i14) (by decide) ?_ (by decide) ?_
  · rw [nxt_11]; exact (by decide : (14:ℕ) < 16)
  · intro k h1 h2 h3
    have h1' : (11:ℕ) < k := h1
    have h2' : k < 14 := h2
    have hk : k = 12 ∨ k = 13 := by omega
    rcases hk with rfl | rfl <;> exact absurd h3 (by decide)

theorem justR_14 : justR plan i14 = none := by
  refine justR_eq_none_of (i := i14) ?_
  intro k h1 h2 h3
  rw [nxt_14] at h2
  have h1' : (14:ℕ) < k := h1
  have h2' : k < 16 := h2
  have hk : k = 15 := by omega
  rcases hk with rfl <;> exact absurd h3 (by decide)


/-! #### The level of step `0` is `7` -/

/-- A step whose chain stops has level one. -/
theorem lev_eq_one_of {m : ℕ} {π : List (Action (Fin m))} {i : Fin π.length}
    (h : justR π i = none) : lev π i = 1 := by
  have h1 : rIter π 1 i = none := by rw [rIter_one]; exact h
  have h2 : ∀ k < 1, rIter π k i ≠ none := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [rIter_zero]
    simp
  rw [lev, Nat.find_eq_iff (exists_rIter_none π i)]
  exact ⟨h1, h2⟩

theorem lev_14 : lev plan i14 = 1 := lev_eq_one_of justR_14
theorem lev_11 : lev plan i11 = 2 := by rw [lev_succ justR_11, lev_14]
theorem lev_9 : lev plan i9 = 3 := by rw [lev_succ justR_9, lev_11]
theorem lev_6 : lev plan i6 = 4 := by rw [lev_succ justR_6, lev_9]
theorem lev_4 : lev plan i4 = 5 := by rw [lev_succ justR_4, lev_6]
theorem lev_1 : lev plan i1 = 6 := by rw [lev_succ justR_1, lev_4]
theorem lev_0 : lev plan i0 = 7 := by rw [lev_succ justR_0, lev_1]

/-! #### The chain through step `0` is `[4,1,4,2,4,1,4]` -/

theorem rIter_0 : rIter plan 0 i0 = some i0 := rIter_zero plan i0

theorem rIter_1 : rIter plan 1 i0 = some i1 := by
  rw [rIter_one]; exact justR_0

theorem rIter_2 : rIter plan 2 i0 = some i4 := by
  have h := rIter_succ (π := plan) 1 i0
  rw [rIter_1] at h
  change rIter plan (1+1) i0 = justR plan i1 at h
  rw [justR_1] at h
  exact h

theorem rIter_3 : rIter plan 3 i0 = some i6 := by
  have h := rIter_succ (π := plan) 2 i0
  rw [rIter_2] at h
  change rIter plan (2+1) i0 = justR plan i4 at h
  rw [justR_4] at h
  exact h

theorem rIter_4 : rIter plan 4 i0 = some i9 := by
  have h := rIter_succ (π := plan) 3 i0
  rw [rIter_3] at h
  change rIter plan (3+1) i0 = justR plan i6 at h
  rw [justR_6] at h
  exact h

theorem rIter_5 : rIter plan 5 i0 = some i11 := by
  have h := rIter_succ (π := plan) 4 i0
  rw [rIter_4] at h
  change rIter plan (4+1) i0 = justR plan i9 at h
  rw [justR_9] at h
  exact h

theorem rIter_6 : rIter plan 6 i0 = some i14 := by
  have h := rIter_succ (π := plan) 5 i0
  rw [rIter_5] at h
  change rIter plan (5+1) i0 = justR plan i11 at h
  rw [justR_11] at h
  exact h

theorem rIter_7 : rIter plan 7 i0 = none := by
  have h := rIter_succ (π := plan) 6 i0
  rw [rIter_6] at h
  change rIter plan (6+1) i0 = justR plan i14 at h
  rw [justR_14] at h
  exact h

/-- **The chain variables of step `0`**: `[4,1,4,2,4,1,4]`. -/
theorem chainVars_plan : chainVars plan i0 = [4, 1, 4, 2, 4, 1, 4] := by
  have hlen : (chainVars plan i0).length = 7 := by rw [chainVars_length, lev_0]
  apply List.ext_getElem
  · rw [hlen]; rfl
  · intro n h1 h2
    have hn7 : n < 7 := by rw [← hlen]; exact h1
    unfold chainVars at h1 ⊢
    rw [List.getElem_ofFn]
    interval_cases n <;>
      simp [rIter_0, rIter_1, rIter_2, rIter_3, rIter_4, rIter_5, rIter_6, wvar] <;>
      rfl

/-- **THE COUNTEREXAMPLE**: the justification chain through step `0` of this shortest plan has
four laps (`lev = 7`, three distinct variables). -/
theorem laps_exact : laps plan i0 = 4 := by
  rw [laps, lev_0, chainVars_plan]
  decide

#print axioms lev_0
#print axioms chainVars_plan
#print axioms laps_exact

/-! ### §4  The refutation -/

/-- **A machine-checked counterexample to the constant lap bound at `D = 3`**: the record's engine
instance at `n = 6` (`NoSelf`, `init = 0⁶`, all-true goal, `minLen = 16`) has a shortest plan with
a justification chain of 4 laps. -/
theorem lap_four : ∃ (T : Task (Fin 6)) (π : List (Action (Fin 6))) (i : Fin π.length),
    M2Delta.NoSelf T ∧ T.Solves π ∧ π.length = Witness.minLen T ∧ laps π i = 4 :=
  ⟨T6, plan, i0, T6_noSelf, plan_solves, plan_shortest, laps_exact⟩

/-- **The packaged form of target (a) at `D = 3` is FALSE.** -/
theorem not_forall_laps_le_three :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
        ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
        ∀ i : Fin π.length, laps π i ≤ 3) := by
  intro h
  have h6 := h 6 (by norm_num) T6 T6_noSelf plan plan_solves plan_shortest i0
  rw [laps_exact] at h6
  omega

#print axioms lap_four
#print axioms not_forall_laps_le_three

end M16Lap
end Strips11
