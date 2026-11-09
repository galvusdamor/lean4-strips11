/-
  DIRECTION 4 (swarm smw9w3cld, member m4): **the BLOCK DECOMPOSITION of addendum 291(3) is
  FALSE at `j = 1`**, and already at `n = 3` with a two-action plan.

  Addendum 291(3) recorded, as the route to "the two-goal constant is `1/2`", the claim that for a
  shortest plan `π` of a two-goal task, with

      t₁ = |π| ,   t_{j+1} = the largest index below `t_j` writing the OTHER goal variable,
      B_j = (t_{j+1}, t_j]   (the last block extending down to position 1),

  the blocks satisfy  (A) k ≤ n+1  and  (B) |B_j| ≤ 2·⌈j/2⌉ − 1.

  `(B)` at `j = 1` says `|B₁| ≤ 1`, i.e. the second-to-last action writes the other goal variable.
  This file proves that FALSE: there is a two-goal task on 3 variables whose (unique) shortest plan
  is two actions long, the last of which writes one goal variable while NO action writes the other --
  so the chain stops at `t₁`, `B₁` is the whole plan, and `|B₁| = 2 > 1 = 2·⌈1/2⌉ − 1`.

      a1 = (x₀ = 0) → x₂ := 1 ,      a2 = (x₂ = 1) → x₀ := 1 ,
      T  = (init 000, goal {x₀ = 1, x₁ = 0}, acts {a1, a2}) ,   minLen T = 2 ,  plan = [a1, a2] .

  The upper half (`minLen T ≤ 2`) is `exT_minLen_le`; the lower half is the `rho` potential
  `exT_minLen_ge`, `decide`-checked on all 8 states.  The last action writes `x₀`, and nothing writes
  `x₁`, so `prevWrite [a1,a2] 1 1 = none` and `lastBlockSize [a1,a2] 1 = 2`.

  Two consequences for the record, the second of which is the more important one:

  * `(B)` must not be cited as a step towards `minLen ≤ tri(n) + O(n)` for two-goal tasks.  The
    exhaustive computation in `.ultramath/smw9w3cld/m4/` (all 2²⁴ NoSelf action sets at `n = 3`,
    all 148 291 584 shortest plans of two-goal tasks with `minLen ≥ 2`) finds `(A)` with ZERO
    violations and `(B)` with 38 338 560 ; on the tree's own tasks at `n ≤ 12` the worst slack of a
    non-last block is `+14`, so no constant repair of `(B)` survives.
  * `(A)` (`k ≤ n+1`, tight: `TwoGoalAll.T n` attains `k = n+1`) is the half that survived every
    test, and it is the only part of the decomposition that is still a candidate theorem.

  Positive half, machine-checked elsewhere and cited, not reproved: the last action of a shortest
  plan writes a goal literal (`Strips11.LastStep.last_eff_mem_goal`), which is what makes `t₁` exist.

  **THE OTHER HALF OF THIS FILE IS POSITIVE, and it replaces the void route with an exact law at
  `n = 3`:**

      two_goal_classMax_three :
          (∀ T : Task (Fin 3), T.Solvable → T.goal.card ≤ 2 → minLen T ≤ 6) ∧
            (∃ T, T.goal.card ≤ 2 ∧ minLen T = 6)

  i.e. **the two-goal class maximum at `n = 3` is exactly `6 = tri(3)`**, attained by the triangular
  task `triT = TwoGoalAll.T 3` written out with literal actions (`triT_minLen`), and strictly below
  the UNRESTRICTED class maximum `7` (`ClassMax.classMax_three`).  The upper half is
  `two_goal_three_le_six`, whose whole content is: a goal of at most two literals at `n = 3` leaves
  a free variable, so it is satisfied by two distinct states, and a shortest plan of length `7`
  visits all eight states — so one of the two goal states is reached strictly before step `7`.
  Nothing here needs `NoSelf`, a gauge, or a normal form.

  Axioms: propext, Classical.choice, Quot.sound (audited in-file below).
-/
import Strips11.ClassMax

namespace Strips11
namespace TwoGoalBlocks

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  The block decomposition, defined

`prevWrite π t w` is the largest index `i < t` at which `π` writes the variable `w`; the block
decomposition of addendum 291(3) is the chain obtained by iterating it with the two goal variables
alternating.  Only the last block `B₁` is needed for the refutation, and its size is `t₁ + 1 - t₂`
(`t₁ = |π| - 1` in 0-based indexing), or `|π|` when there is no `t₂` at all. -/

/-- The index of the **last** element of a list satisfying a Boolean test, counting from the front
(`lastIdxAux l p 0`). -/
def lastIdxAux : List (Action (Fin n)) → (Action (Fin n) → Bool) → ℕ → Option ℕ
  | [], _, _ => none
  | a :: t, p, k =>
      match lastIdxAux t p (k + 1) with
      | some i => some i
      | none => if p a then some k else none

/-- The largest index `i < t` at which `π` writes the variable `w`. -/
def prevWrite (π : List (Action (Fin n))) (t : ℕ) (w : Fin n) : Option ℕ :=
  lastIdxAux (π.take t) (fun a => a.eff.var == w) 0

/-- **The size of the last block** `B₁ = (t₂, t₁]` of addendum 291(3), 0-based: `t₁ = |π| - 1` and
`t₂` is the largest earlier index writing the other goal variable `gb`.  When no such index exists
the block extends down to the first action, so its size is `|π|`. -/
def lastBlockSize (π : List (Action (Fin n))) (gb : Fin n) : ℕ :=
  match prevWrite π (π.length - 1) gb with
  | none => π.length
  | some t' => π.length - 1 - t'

/-! ### §2  The counterexample task -/

/-- `a1 : (x₀ = 0) → x₂ := 1`. -/
def a1 : Action (Fin 3) := ⟨⟨0, false⟩, ⟨2, true⟩⟩

/-- `a2 : (x₂ = 1) → x₀ := 1`. -/
def a2 : Action (Fin 3) := ⟨⟨2, true⟩, ⟨0, true⟩⟩

/-- The action set `{a1, a2}`. -/
def exActs : Finset (Action (Fin 3)) := {a1, a2}

/-- The two goal literals `x₀ = 1` and `x₁ = 0`; note that **nothing writes `x₁`**. -/
def exGoal : Finset (Lit (Fin 3)) := {⟨0, true⟩, ⟨1, false⟩}

/-- The task: `init = 000`, two goal literals, two actions. -/
def exT : Task (Fin 3) := { init := fun _ => false, goal := exGoal, acts := exActs }

theorem exT_goal_card : exT.goal.card = 2 := by decide

/-! ### §3  `minLen exT = 2`

Upper half: `[a1, a2]` solves it.  Lower half: the `rho` potential (distance to the goal set) is
`2` at `init` and decreases by at most one per step. -/

def encv (s : State (Fin 3)) : ℕ := ∑ v : Fin 3, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 3)) : encv s < 8 := by
  have h : ∀ t : State (Fin 3), encv t < 8 := by decide
  exact h s

/-- Encoding of a state of `exT` as `Fin 8`. -/
def enc (s : State (Fin 3)) : Fin 8 := ⟨encv s, encv_lt s⟩

/-- Distance to the goal set of `exT`: `2` at `000`, `1` at `001`/`010`, `0` on the goal states. -/
def rho (i : Fin 8) : ℕ :=
  match (i : ℕ) with
  | 0 => 2
  | 2 => 1
  | 4 => 1
  | _ => 0

theorem rho_init : rho (enc exT.init) = 2 := by decide

theorem rho_goal : ∀ s : State (Fin 3), (∀ l ∈ exT.goal, s.Sat l) → rho (enc s) = 0 := by
  decide

theorem rho_step : ∀ (s : State (Fin 3)) (a : Action (Fin 3)), a ∈ exActs → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 3)) (π : List (Action (Fin 3))), exT.Valid s π →
      (∀ l ∈ exT.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) := rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- The plan `[a1, a2]` is valid: from `000`, `a1` fires (`x₀ = 0`) and sets `x₂ := 1`; then `a2`
fires (`x₂ = 1`) and sets `x₀ := 1`. -/
theorem exT_plan_valid : exT.Valid exT.init [a1, a2] :=
  ⟨by decide, rfl, by decide, rfl, trivial⟩

theorem exT_plan_goal : ∀ l ∈ exT.goal, (run exT.init [a1, a2]).Sat l := by decide

theorem exT_plan_solves : exT.Solves [a1, a2] := ⟨exT_plan_valid, exT_plan_goal⟩

theorem exT_solvable : exT.Solvable := ⟨[a1, a2], exT_plan_solves⟩

theorem exT_minLen_le : minLen exT ≤ 2 := by
  have h := minLen_le (T := exT) exT_plan_solves
  simpa using h

theorem exT_minLen_ge : 2 ≤ minLen exT := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := exT) exT_solvable
  have h := length_lower_aux exT.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen exT = 2`**: the shortest plan of the counterexample task has two actions. -/
theorem exT_minLen : minLen exT = 2 := le_antisymm exT_minLen_le exT_minLen_ge

/-! ### §4  The block `B₁` of the shortest plan `[a1, a2]` has TWO elements -/

/-- No action of the task writes `x₁`, the second goal variable. -/
theorem exT_no_write_other : ∀ a ∈ ([a1, a2] : List (Action (Fin 3))), a.eff.var ≠ 1 := by
  decide

/-- So there is no `t₂`, the block `B₁` is the whole plan, and `|B₁| = 2`. -/
theorem exT_lastBlock : lastBlockSize ([a1, a2] : List (Action (Fin 3))) 1 = 2 := by decide

/-! ### §5  Addendum 291(3)(B) at `j = 1` is FALSE -/

/-- **The refutation.**  Addendum 291(3)(B) at `j = 1` claims `|B₁| ≤ 2·⌈1/2⌉ − 1 = 1` for every
shortest plan of every two-goal task (with `t₁` the last action, which writes a goal variable by
`Strips11.LastStep.last_eff_mem_goal`).  This is false: `exT` is a two-goal task on 3 variables,
`[a1, a2]` is a shortest plan, `a2` writes the goal variable `x₀`, and `|B₁| = 2`. -/
theorem block_B1_bound_false :
    ¬ (∀ (T : Task (Fin 3)) (π : List (Action (Fin 3))) (ga gb : Fin 3),
        T.goal.card = 2 → ga ≠ gb → T.Solves π → π.length = minLen T →
        (∃ σ a, π = σ ++ [a] ∧ a.eff.var = ga) →
        lastBlockSize π gb ≤ 1) := by
  intro h
  have hle := h exT [a1, a2] 0 1 exT_goal_card (by decide) exT_plan_solves
    (by rw [exT_minLen]; rfl) ⟨[a1], a2, rfl, rfl⟩
  rw [exT_lastBlock] at hle
  omega

/-- The same statement with the chain hypothesis replaced by the tree's own
`LastStep.last_eff_mem_goal`: the last action writes a literal **in the goal**. -/
theorem block_B1_bound_false' :
    ¬ (∀ (T : Task (Fin 3)) (π : List (Action (Fin 3))) (gb : Fin 3),
        T.goal.card = 2 → T.Solves π → π.length = minLen T →
        (∃ σ a, π = σ ++ [a] ∧ a.eff ∈ T.goal) →
        lastBlockSize π gb ≤ 1) := by
  intro h
  have hle := h exT [a1, a2] 1 exT_goal_card exT_plan_solves
    (by rw [exT_minLen]; rfl) ⟨[a1], a2, rfl, by decide⟩
  rw [exT_lastBlock] at hle
  omega

/-! ### §6  Consequence: `(A)` is the surviving half -/

/-- The block count `k` of the counterexample is `1`, which satisfies `(A)` (`k ≤ n + 1 = 4`); the
failure is entirely in `(B)`.  Recorded as the value the exhaustive computation reproduces. -/
theorem exT_k_is_one : prevWrite ([a1, a2] : List (Action (Fin 3))) 1 1 = none := by decide

/-! ### §7  Positive: the exact two-goal class maximum at `n = 3` is `6 = tri(3)`

The general class maximum at `n = 3` is `7` (`ClassMax.classMax_three`), attained by a task whose
goal pins THREE variables.  Restricted to goals of at most two literals the maximum drops to `6`,
which `TwoGoalAll.T` attains (computation: BFS on its 8 states, and `minLen_le_tri`).  The whole
argument is one line of counting: at `n = 3` a goal of at most two literals leaves a free variable,
so the goal is satisfied by at least TWO states, and a shortest plan of length `7` visits all eight
states, so one of the two goal states is reached strictly before the seventh step. -/

/-- At `n = 3` a goal of at most two literals leaves a variable that no goal literal mentions. -/
theorem exists_free_var {T : Task (Fin 3)} (hG : T.goal.card ≤ 2) :
    ∃ w : Fin 3, ∀ l ∈ T.goal, l.var ≠ w := by
  by_contra hall
  push_neg at hall
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ T.goal.image (fun l => l.var) := by
    intro w _; exact Finset.mem_image.2 (hall w)
  have h3 : 3 ≤ (T.goal.image (fun l => l.var)).card := by
    simpa using Finset.card_le_card hsub
  have h2 : (T.goal.image (fun l => l.var)).card ≤ T.goal.card := Finset.card_image_le
  omega

/-- **One step is saved when the goal is satisfied by two states.**  `minLen T ≤ 7` in general
(`ClassMax.minLen_le_two_pow_sub_one`); a shortest plan of length `7` visits all `2^3 = 8` states,
so both goal states are reached at strictly different steps, the smaller of which is `≤ 6`. -/
theorem minLen_le_six_of_two_goal_states {T : Task (Fin 3)} (h : T.Solvable)
    {u v : State (Fin 3)} (hu : ∀ l ∈ T.goal, u.Sat l) (hv : ∀ l ∈ T.goal, v.Sat l)
    (hne : u ≠ v) : minLen T ≤ 6 := by
  have h7 : minLen T ≤ 7 := by
    have h8 := ClassMax.minLen_le_two_pow_sub_one T h
    have h9 : (2 : ℕ) ^ 3 - 1 = 7 := by norm_num
    omega
  by_contra hcon
  have hL : minLen T = 7 := by omega
  obtain ⟨π, hπ, hπlen⟩ := minLen_spec (T := T) h
  have hlen : π.length = 7 := by omega
  -- cutting a loop out of a plan contradicts minimality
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
    have hsolves : T.Solves (π.take k₁ ++ π.drop k₂) := ⟨hval, by rw [hrun_eq]; exact hπ.2⟩
    have hlen_lt : (π.take k₁ ++ π.drop k₂).length < π.length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hle := minLen_le hsolves
    omega
  -- the prefix-state map is injective, hence (8 states, 8 values) surjective
  let g : Fin (π.length + 1) → State (Fin 3) := fun k => run T.init (π.take (k : ℕ))
  have hg : Function.Injective g := by
    intro k₁ k₂ heq
    have h1 : (k₁ : ℕ) ≤ π.length := by have := k₁.2; omega
    have h2 : (k₂ : ℕ) ≤ π.length := by have := k₂.2; omega
    rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | hlt | hlt
    · exact absurd heq (cut _ _ hlt h2)
    · exact Fin.ext hlt
    · exact absurd heq.symm (cut _ _ hlt h1)
  have hsurj : Function.Surjective g := by
    have hbij : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hg, ?_⟩
      rw [Fintype.card_fin, hlen, Fintype.card_fun]
      norm_num
    exact hbij.2
  obtain ⟨ku, hku⟩ := hsurj u
  obtain ⟨kv, hkv⟩ := hsurj v
  have hkuv : ku ≠ kv := by
    intro he
    exact hne (by rw [← hku, ← hkv, he])
  -- every prefix ending in a goal state solves the task
  have key : ∀ (k : Fin (π.length + 1)) (w : State (Fin 3)), g k = w →
      (∀ l ∈ T.goal, w.Sat l) → minLen T ≤ (k : ℕ) := by
    intro k w hw hsat
    have hval : T.Valid T.init (π.take (k : ℕ)) :=
      ((Bounds.valid_append T T.init (π.take (k : ℕ)) (π.drop (k : ℕ))).1
        (by rw [List.take_append_drop]; exact hπ.1)).1
    have hsat' : ∀ l ∈ T.goal, (run T.init (π.take (k : ℕ))).Sat l := by
      intro l hl
      rw [show run T.init (π.take (k : ℕ)) = w from hw]
      exact hsat l hl
    have hlk : (π.take (k : ℕ)).length = (k : ℕ) := by
      rw [List.length_take]; omega
    exact hlk ▸ minLen_le ⟨hval, hsat'⟩
  have h1 := key ku u hku hu
  have h2 := key kv v hkv hv
  have h3 : (ku : ℕ) ≠ (kv : ℕ) := by
    intro he; exact hkuv (Fin.ext he)
  have h4 : (ku : ℕ) ≤ 7 := by have := ku.2; omega
  have h5 : (kv : ℕ) ≤ 7 := by have := kv.2; omega
  omega

/-- **The two-goal class maximum at `n = 3` is at most `6 = tri(3)`.**  (It is exactly `6`:
`TwoGoalAll.T` has `minLen ≤ tri 3 = 6` by `minLen_le_tri`, and the exhaustive computation
`tgmax3.c` over all `2^24` NoSelf action sets gives `6`, so no two-goal task at `n = 3` needs `7`.)
The general class maximum at `n = 3` is `7`, so the two-goal restriction is strict here. -/
theorem two_goal_three_le_six {T : Task (Fin 3)} (h : T.Solvable) (hG : T.goal.card ≤ 2) :
    minLen T ≤ 6 := by
  obtain ⟨w, hw⟩ := exists_free_var (T := T) hG
  obtain ⟨π₀, hπ₀⟩ := h
  have hne : (run T.init π₀) ≠
      (fun x => if x = w then !(run T.init π₀ x) else run T.init π₀ x) := by
    intro heq
    have h := congrFun heq w
    have h2 : (run T.init π₀ w) = !(run T.init π₀ w) := by simpa using h
    cases hb : (run T.init π₀ w) <;> simp [hb] at h2
  refine minLen_le_six_of_two_goal_states ⟨π₀, hπ₀⟩ hπ₀.2 ?_ hne
  intro l hl
  show (if l.var = w then !(run T.init π₀ l.var) else run T.init π₀ l.var) = l.val
  rw [if_neg (hw l hl)]
  exact hπ₀.2 l hl

#print axioms Strips11.TwoGoalBlocks.block_B1_bound_false
#print axioms Strips11.TwoGoalBlocks.block_B1_bound_false'
#print axioms Strips11.TwoGoalBlocks.exT_minLen
#print axioms Strips11.TwoGoalBlocks.exT_lastBlock
#print axioms Strips11.TwoGoalBlocks.exT_no_write_other
#print axioms Strips11.TwoGoalBlocks.exT_k_is_one
/-! ### §8  Attainment: a two-goal task at `n = 3` with `minLen = 6`

This is the triangular task `TwoGoalAll.T 3` written out with literal actions (the tree's `T n` is
indexed by an `omega` proof, which a `decide` certificate cannot reduce).  Its shortest plan is
`b1 b2 b3 b4 b5 b6`, the sweep of addendum 291's family at `n = 3`: write `x₀, x₁, x₂` to `1`,
then `x₁, x₀` to `0`, then the jump `x₂ = 1 → x₁ := 1`. -/

/-- `x₀ := 1`, guarded by `x₀ = 0`. -/
def b1 : Action (Fin 3) := ⟨⟨0, false⟩, ⟨0, true⟩⟩
/-- `x₁ := 1`, guarded by `x₀ = 1`. -/
def b2 : Action (Fin 3) := ⟨⟨0, true⟩, ⟨1, true⟩⟩
/-- `x₂ := 1`, guarded by `x₁ = 1`. -/
def b3 : Action (Fin 3) := ⟨⟨1, true⟩, ⟨2, true⟩⟩
/-- `x₁ := 0`, guarded by `x₁ = 1`. -/
def b4 : Action (Fin 3) := ⟨⟨1, true⟩, ⟨1, false⟩⟩
/-- `x₀ := 0`, guarded by `x₁ = 0`. -/
def b5 : Action (Fin 3) := ⟨⟨1, false⟩, ⟨0, false⟩⟩
/-- `x₁ := 1`, guarded by `x₂ = 1`. -/
def b6 : Action (Fin 3) := ⟨⟨2, true⟩, ⟨1, true⟩⟩

/-- The six actions of the triangular task at `n = 3`. -/
def triActs : Finset (Action (Fin 3)) := {b1, b2, b3, b4, b5, b6}

/-- Its two goal literals `x₀ = 0`, `x₁ = 1`. -/
def triGoal : Finset (Lit (Fin 3)) := {⟨0, false⟩, ⟨1, true⟩}

/-- The triangular two-goal task at `n = 3`. -/
def triT : Task (Fin 3) := { init := fun _ => false, goal := triGoal, acts := triActs }

/-- The plan `b1 … b6`. -/
def triPlan : List (Action (Fin 3)) := [b1, b2, b3, b4, b5, b6]

theorem tri_goal_card : triT.goal.card = 2 := by decide

theorem tri_plan_valid : triT.Valid triT.init triPlan :=
  ⟨by decide, rfl, by decide, rfl, by decide, rfl, by decide, rfl, by decide, rfl, by decide, rfl,
    trivial⟩

theorem tri_plan_goal : ∀ l ∈ triT.goal, (run triT.init triPlan).Sat l := by decide

theorem tri_plan_solves : triT.Solves triPlan := ⟨tri_plan_valid, tri_plan_goal⟩

/-- Distance to the goal set of `triT`: `6` at `000`, `0` on the two goal states `010`, `110`. -/
def triRho (i : Fin 8) : ℕ :=
  match (i : ℕ) with
  | 0 => 6
  | 1 => 5
  | 3 => 4
  | 4 => 1
  | 5 => 2
  | 7 => 3
  | _ => 0

theorem triRho_init : triRho (enc triT.init) = 6 := by decide

theorem triRho_goal : ∀ s : State (Fin 3), (∀ l ∈ triT.goal, s.Sat l) → triRho (enc s) = 0 := by
  decide

theorem triRho_step : ∀ (s : State (Fin 3)) (a : Action (Fin 3)), a ∈ triActs → s.Sat a.pre →
    triRho (enc s) ≤ 1 + triRho (enc (step s a)) := by decide

theorem tri_length_lower :
    ∀ (s : State (Fin 3)) (π : List (Action (Fin 3))), triT.Valid s π →
      (∀ l ∈ triT.goal, (run s π).Sat l) → triRho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : triRho (enc s) = 0 := triRho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : triRho (enc s) ≤ 1 + triRho (enc (step s a)) := triRho_step s a ha hp
      have h2 : triRho (enc (step s a)) ≤ t.length := tri_length_lower (step s a) t ht hg
      simp only [List.length_cons]
      omega

theorem triT_minLen_le : minLen triT ≤ 6 := by
  have h := minLen_le (T := triT) tri_plan_solves
  simpa [triPlan] using h

theorem triT_minLen_ge : 6 ≤ minLen triT := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := triT) ⟨triPlan, tri_plan_solves⟩
  have h := tri_length_lower triT.init π hsol.1 hsol.2
  rw [triRho_init] at h
  omega

/-- **`minLen triT = 6 = tri(3)`**. -/
theorem triT_minLen : minLen triT = 6 := le_antisymm triT_minLen_le triT_minLen_ge

/-- **THE EXACT TWO-GOAL CLASS MAXIMUM AT `n = 3` IS `6 = tri(3)`**: every solvable task on three
variables with at most two goal literals has a plan of at most `6` steps, and `triT` needs exactly
`6`.  The unrestricted class maximum at `n = 3` is `7` (`ClassMax.classMax_three`), so the two-goal
restriction is strict at `n = 3`. -/
theorem two_goal_classMax_three :
    (∀ T : Task (Fin 3), T.Solvable → T.goal.card ≤ 2 → minLen T ≤ 6) ∧
      (∃ T : Task (Fin 3), T.goal.card ≤ 2 ∧ minLen T = 6) :=
  ⟨fun T h hG => two_goal_three_le_six h hG, ⟨triT, tri_goal_card.le, triT_minLen⟩⟩

#print axioms Strips11.TwoGoalBlocks.two_goal_classMax_three
#print axioms Strips11.TwoGoalBlocks.triT_minLen

end TwoGoalBlocks
end Strips11
