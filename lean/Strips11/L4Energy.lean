/-
**Job L4 (asynchronous Boolean networks): the potential/energy method, its exact reach, and
the machine-checked reason it cannot touch the extremal family.**

A STRIPS-1-1 task read as a network: the `n` variables are the components; the action
`(p, e)` is the asynchronous *event* "if `x_{p.var} = p.val` then `x_{e.var} := e.val`".
This is exactly a Boolean automata network (BAN) whose events are one-literal **canalyzing
controls** with a single written component, run under an asynchronous nondeterministic update
schedule (`Strips11.Task.Valid` is that schedule; `Strips11.run` is that dynamics).  The whole
length literature for such networks is a *potential* literature: Robert (acyclic interaction
graph => `f^n` constant), Goles--Olivos (a symmetric energy function decreasing at every step,
bounding every transient), Kauffman--Peterson--Samuelsson--Troein (canalyzing rules), and the
"monotone functional" bounds for threshold networks.  Every one of them concludes

  *some state function decreases by at least one at every step, hence every run is short.*

This file formalises that conclusion exactly (`exists_plan_length_le_of_descends`,
`eff_length_le`: the potential bounds the length of **every** no-op-free legal run, not merely
of a shortest one), and then proves the obstruction:

* `not_descends_of_conflict`: two actions that write **opposite values to the same variable**
  with preconditions on other variables that can hold simultaneously give a genuine 2-cycle in
  the state graph, so **no** state potential descending at every legal step exists at all.
* `path6_not_descends` / `path6_not_descends_reachable`: the certified extremal instance
  `Strips11.Path6.T` (`minLen = 39`, `n = 6`, the instance that decides `HoleBound 1`) has such
  a 2-cycle, and it passes through the **initial state** `0^6`; so the potential method is
  refuted even in its weakest form, on reachable states only.

Consequently no transfer of the BAN length literature can reach the instances that fix the
constant of the target (`PolyExc`): those instances are precisely the ones with such conflicts.
The positive content of the transfer (Robert's hypothesis) is contained in the tree's ranked
class `Strips11.Witness.IsRank`, already machine-checked with bound `2n^2`.
-/
import Strips11.Path6

set_option maxRecDepth 1000000

namespace Strips11
namespace M5L4

universe u

variable {V : Type u} [DecidableEq V]

/-! ### The potential method: statement and conclusion -/

/-- A **state potential** descending at every legal step that changes the state.
This is the hypothesis of every energy/Lyapunov/monotone-functional bound in the Boolean-network
literature, in the form that fits `Strips11.Task`. -/
def Descends (T : Task V) (Φ : State V → ℕ) : Prop :=
  ∀ (s : State V) (a : Action V), a ∈ T.acts → s.Sat a.pre → step s a ≠ s → Φ (step s a) < Φ s

/-- A legal run in which every step actually changes the state (no-ops dropped). -/
inductive Eff (T : Task V) : State V → List (Action V) → Prop
  | nil (s : State V) : Eff T s []
  | cons (s : State V) (a : Action V) (t : List (Action V)) (ha : a ∈ T.acts)
      (hp : s.Sat a.pre) (hch : step s a ≠ s) (ht : Eff T (step s a) t) : Eff T s (a :: t)

theorem eff_valid {T : Task V} {s : State V} {π : List (Action V)} (h : Eff T s π) :
    T.Valid s π := by
  induction h with
  | nil s => exact trivial
  | cons s a t ha hp hch ht ih => exact ⟨ha, hp, ih⟩

/-- **The conclusion of every potential argument, exactly.**  A descending potential bounds the
length of every no-op-free legal run by its value at the start. -/
theorem eff_length_le {T : Task V} {Φ : State V → ℕ} (hΦ : Descends T Φ) {s : State V}
    {π : List (Action V)} (h : Eff T s π) : π.length ≤ Φ s := by
  induction h with
  | nil s => exact Nat.zero_le _
  | cons s a t ha hp hch ht ih =>
      have hlt : Φ (step s a) < Φ s := hΦ s a ha hp hch
      simp only [List.length_cons]
      omega

/-- Dropping a no-op step from a valid run keeps it valid, keeps the end state and shortens it. -/
theorem exists_eff_of_valid {T : Task V} (s : State V) :
    ∀ (π : List (Action V)), T.Valid s π →
      ∃ π' : List (Action V), Eff T s π' ∧ run s π' = run s π ∧ π'.length ≤ π.length
  | [], _ => ⟨[], Eff.nil s, rfl, le_rfl⟩
  | a :: t, h => by
      have hv : T.Valid (step s a) t := h.2.2
      obtain ⟨π', heff, hrun, hlen⟩ := exists_eff_of_valid (step s a) t hv
      by_cases hnoop : step s a = s
      · refine ⟨π', ?_, ?_, ?_⟩
        · rw [hnoop] at heff; exact heff
        · show run s π' = run (step s a) t
          rw [hnoop] at hrun ⊢
          exact hrun
        · simp only [List.length_cons]; omega
      · refine ⟨a :: π', Eff.cons s a π' h.1 h.2.1 hnoop heff, ?_, ?_⟩
        · show run (step s a) π' = run (step s a) t
          exact hrun
        · simp only [List.length_cons]; omega

/-- **What the potential method buys.**  A task with a descending potential has a plan of length
at most `Φ T.init` -- but the hypothesis is far stronger than that conclusion: by
`eff_length_le` it forces *every* no-op-free legal run from `T.init` to be that short. -/
theorem exists_plan_length_le_of_descends {T : Task V} {Φ : State V → ℕ} (hΦ : Descends T Φ)
    (h : T.Solvable) : ∃ π : List (Action V), T.Solves π ∧ π.length ≤ Φ T.init := by
  obtain ⟨σ, hval, hgoal⟩ := h
  obtain ⟨π', heff, hrun, hlen⟩ := exists_eff_of_valid T.init σ hval
  exact ⟨π', ⟨eff_valid heff, fun l hl => by rw [hrun]; exact hgoal l hl⟩,
    eff_length_le hΦ heff⟩

/-! ### The obstruction: two actions writing opposite values to one variable -/

/-- The state at which the two-write cycle runs: both preconditions hold, and the shared effect
variable carries the value that the *second* action writes (so the first action changes it and
the second restores it). -/
def cycState (a a' : Action V) : State V :=
  fun v => if v = a.pre.var then a.pre.val
           else if v = a'.pre.var then a'.pre.val
           else if v = a.eff.var then a'.eff.val else false

theorem cycState_sat (a a' : Action V) : (cycState a a').Sat a.pre := by
  show cycState a a' a.pre.var = a.pre.val
  unfold cycState
  rw [if_pos rfl]

theorem cycState_sat' {a a' : Action V}
    (h : a.pre.var ≠ a'.pre.var ∨ a.pre.val = a'.pre.val) :
    (cycState a a').Sat a'.pre := by
  show cycState a a' a'.pre.var = a'.pre.val
  unfold cycState
  by_cases hv : a'.pre.var = a.pre.var
  · rw [if_pos hv]
    rcases h with h | h
    · exact absurd hv.symm h
    · exact h
  · rw [if_neg hv, if_pos rfl]

theorem cycState_eff {a a' : Action V} (heff : a.eff.var = a'.eff.var)
    (hp : a.pre.var ≠ a.eff.var) (hp' : a'.pre.var ≠ a'.eff.var) :
    cycState a a' a.eff.var = a'.eff.val := by
  unfold cycState
  rw [if_neg (fun e => hp e.symm), if_neg (by rw [heff]; exact fun e => hp' e.symm), if_pos rfl]

/-- The two steps of the cycle return to the start. -/
theorem cyc_step {a a' : Action V} (heff : a.eff.var = a'.eff.var)
    (hp : a.pre.var ≠ a.eff.var) (hp' : a'.pre.var ≠ a'.eff.var) :
    step (step (cycState a a') a) a' = cycState a a' := by
  funext v
  show (if v = a'.eff.var then a'.eff.val
        else if v = a.eff.var then a.eff.val else cycState a a' v) = cycState a a' v
  by_cases hv : v = a'.eff.var
  · have hv' : v = a.eff.var := by rw [hv, heff]
    rw [if_pos hv, hv', cycState_eff heff hp hp']
  · have hv' : v ≠ a.eff.var := by rw [heff]; exact hv
    rw [if_neg hv, if_neg hv']

/-- The first step of the cycle changes the state. -/
theorem cyc_ne {a a' : Action V} (heff : a.eff.var = a'.eff.var)
    (hval : a.eff.val ≠ a'.eff.val) (hp : a.pre.var ≠ a.eff.var)
    (hp' : a'.pre.var ≠ a'.eff.var) : step (cycState a a') a ≠ cycState a a' := by
  intro h
  have h1 : step (cycState a a') a a.eff.var = a.eff.val := by
    show (if a.eff.var = a.eff.var then a.eff.val else cycState a a' a.eff.var) = a.eff.val
    rw [if_pos rfl]
  rw [h, cycState_eff heff hp hp'] at h1
  exact hval h1.symm

/-- **No-go.**  Two actions writing opposite values to the same variable, with preconditions on
other variables that can hold at the same time, produce a genuine two-cycle in the state graph.
Hence no state potential descends at every legal step. -/
theorem not_descends_of_conflict {T : Task V} {a a' : Action V}
    (ha : a ∈ T.acts) (ha' : a' ∈ T.acts) (heff : a.eff.var = a'.eff.var)
    (hval : a.eff.val ≠ a'.eff.val) (hp : a.pre.var ≠ a.eff.var)
    (hp' : a'.pre.var ≠ a'.eff.var)
    (hcompat : a.pre.var ≠ a'.pre.var ∨ a.pre.val = a'.pre.val) :
    ¬ ∃ Φ : State V → ℕ, Descends T Φ := by
  rintro ⟨Φ, hΦ⟩
  have hsat : (cycState a a').Sat a.pre := cycState_sat a a'
  have hsat' : (cycState a a').Sat a'.pre := cycState_sat' hcompat
  have hcyc : step (step (cycState a a') a) a' = cycState a a' := cyc_step heff hp hp'
  have hne : step (cycState a a') a ≠ cycState a a' := cyc_ne heff hval hp hp'
  have hsat2 : (step (cycState a a') a).Sat a'.pre := by
    show step (cycState a a') a a'.pre.var = a'.pre.val
    rw [step, State.set_other _ _ (by rw [heff]; exact hp')]
    exact hsat'
  have h1 : Φ (step (cycState a a') a) < Φ (cycState a a') := hΦ _ a ha hsat hne
  have h2 : Φ (step (step (cycState a a') a) a') < Φ (step (cycState a a') a) :=
    hΦ _ a' ha' hsat2 (by rw [hcyc]; exact Ne.symm hne)
  rw [hcyc] at h2
  exact Nat.lt_asymm h1 h2

/-! ### Reachable states: the obstruction survives the weakest form of the hypothesis -/

/-- A state is reachable from the initial state by a valid run. -/
def Reachable (T : Task V) (s : State V) : Prop :=
  ∃ π : List (Action V), T.Valid T.init π ∧ run T.init π = s

theorem run_append (s : State V) : ∀ (π τ : List (Action V)),
    run s (π ++ τ) = run (run s π) τ
  | [], _ => rfl
  | a :: π, τ => run_append (step s a) π τ

/-- Glue two valid runs. -/
theorem valid_append {T : Task V} (s : State V) : ∀ (π τ : List (Action V)),
    T.Valid s π → T.Valid (run s π) τ → T.Valid s (π ++ τ)
  | [], τ, _, h2 => by simpa [run] using h2
  | a :: π, τ, h1, h2 => by
      obtain ⟨ha, hp, h1'⟩ := h1
      exact ⟨ha, hp, valid_append (step s a) π τ h1' h2⟩

theorem reachable_step {T : Task V} {s : State V} (h : Reachable T s) {a : Action V}
    (ha : a ∈ T.acts) (hp : s.Sat a.pre) : Reachable T (step s a) := by
  obtain ⟨π, hval, hrun⟩ := h
  refine ⟨π ++ [a], valid_append T.init π [a] hval ?_, ?_⟩
  · exact ⟨ha, by rw [hrun]; exact hp, trivial⟩
  · rw [run_append, hrun]
    rfl

/-- The potential hypothesis restricted to reachable states (the weakest usable form: a
potential on all `2^n` states is not needed by an energy argument, only on the reachable part). -/
def DescendsReach (T : Task V) (Φ : State V → ℕ) : Prop :=
  ∀ (s : State V) (a : Action V), Reachable T s → a ∈ T.acts → s.Sat a.pre →
    step s a ≠ s → Φ (step s a) < Φ s

/-- The precondition of the second action is untouched by the first step. -/
theorem cycState_sat_step {a a' : Action V} (heff : a.eff.var = a'.eff.var)
    (hp' : a'.pre.var ≠ a'.eff.var) (h : (cycState a a').Sat a'.pre) :
    (step (cycState a a') a).Sat a'.pre := by
  show step (cycState a a') a a'.pre.var = a'.pre.val
  rw [step, State.set_other _ _ (by rw [heff]; exact hp')]
  exact h

theorem not_descendsReach_of_conflict {T : Task V} {a a' : Action V}
    (hx : Reachable T (cycState a a')) (ha : a ∈ T.acts) (ha' : a' ∈ T.acts)
    (heff : a.eff.var = a'.eff.var) (hval : a.eff.val ≠ a'.eff.val)
    (hp : a.pre.var ≠ a.eff.var) (hp' : a'.pre.var ≠ a'.eff.var)
    (hcompat : a.pre.var ≠ a'.pre.var ∨ a.pre.val = a'.pre.val) :
    ¬ ∃ Φ : State V → ℕ, DescendsReach T Φ := by
  rintro ⟨Φ, hΦ⟩
  have hsat : (cycState a a').Sat a.pre := cycState_sat a a'
  have hne : step (cycState a a') a ≠ cycState a a' := cyc_ne heff hval hp hp'
  have hx' : Reachable T (step (cycState a a') a) := reachable_step hx ha hsat
  have h1 : Φ (step (cycState a a') a) < Φ (cycState a a') := hΦ _ a hx ha hsat hne
  have h2 : Φ (cycState a a') < Φ (step (cycState a a') a) := by
    have := hΦ _ a' hx' ha' (cycState_sat_step heff hp' (cycState_sat' hcompat)) (by
      rw [cyc_step heff hp hp']
      exact Ne.symm hne)
    rwa [cyc_step heff hp hp'] at this
  exact Nat.lt_asymm h1 h2

/-! ### The certified extremal instance -/

/-- The two actions of `Path6.T` that write the two values of variable `0`:
`x1 = 0 => x0 := 0` and `x5 = 0 => x0 := 1`. -/
def p6a : Action (Fin 6) := ⟨⟨1, false⟩, ⟨0, false⟩⟩
def p6b : Action (Fin 6) := ⟨⟨5, false⟩, ⟨0, true⟩⟩

theorem p6a_mem : p6a ∈ Path6.T.acts := by decide
theorem p6b_mem : p6b ∈ Path6.T.acts := by decide

/-- **The n = 6 record instance has no state potential.**  `Path6.T` is the certified solvable
6-variable task with `minLen = 39 > 36 = n^2`; every energy/Lyapunov bound of the Boolean-network
literature is therefore inapplicable to the instance that decides `HoleBound 1`. -/
theorem path6_not_descends :
    ¬ ∃ Φ : State (Fin 6) → ℕ, Descends Path6.T Φ := by
  intro h
  exact not_descends_of_conflict (T := Path6.T) (a := p6a) (a' := p6b)
    p6a_mem p6b_mem rfl (by decide) (by decide) (by decide) (by decide) h

/-- The cycle state `cycState p6a p6b` is `x0 = 1, x1 = x2 = x3 = x4 = x5 = 0`, reached from
`0^6` by the single action `x5 = 0 => x0 := 1`. -/
theorem p6_cycState_reachable : Reachable Path6.T (cycState p6a p6b) := by
  refine ⟨[p6b], ?_, ?_⟩
  · exact ⟨p6b_mem, by decide, trivial⟩
  · funext v
    fin_cases v <;> rfl

/-- **The obstruction survives on reachable states.**  The 2-cycle passes through the initial
state itself (`0^6 -> 1 0 0 0 0 0 -> 0^6`), so even a potential defined only on the reachable
part of the state graph cannot exist for `Path6.T`. -/
theorem path6_not_descends_reachable :
    ¬ ∃ Φ : State (Fin 6) → ℕ, DescendsReach Path6.T Φ :=
  not_descendsReach_of_conflict (T := Path6.T) p6_cycState_reachable
    p6a_mem p6b_mem rfl (by decide) (by decide) (by decide) (by decide)

/-- The same conflict read on the initial state: `0^6` is on a two-cycle. -/
theorem p6_init_two_cycle :
    step (step Path6.T.init p6b) p6a = Path6.T.init ∧ step Path6.T.init p6b ≠ Path6.T.init := by
  constructor
  · funext v
    fin_cases v <;> rfl
  · intro h
    have h1 : step Path6.T.init p6b (0 : Fin 6) = true := rfl
    rw [h] at h1
    exact absurd h1 (by decide)

/-- **The gap between `PolyExc` and the potential method, on the record instance.**
`Path6.T` has legal runs from `0^6` of every even length (`0^6 -> 1 0 0 0 0 0 -> 0^6`
repeated), while its *shortest* solving plan has length `39`.  A potential bound bounds every
no-op-free run (`eff_length_le`), so no potential bound can exist for this task -- the hypothesis
of every energy/Lyapunov theorem of the Boolean-network literature fails exactly on the instances
that decide the question. -/
theorem p6_long_runs (k : ℕ) :
    ∃ π : List (Action (Fin 6)), Path6.T.Valid Path6.T.init π ∧
      run Path6.T.init π = Path6.T.init ∧ π.length = 2 * k := by
  induction k with
  | zero => exact ⟨[], trivial, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨π, hval, hrun, hlen⟩ := ih
      refine ⟨π ++ [p6b, p6a], ?_, ?_, ?_⟩
      · refine valid_append Path6.T.init π [p6b, p6a] hval ?_
        rw [hrun]
        exact ⟨p6b_mem, by decide, p6a_mem, by decide, trivial⟩
      · rw [run_append, hrun]
        exact p6_init_two_cycle.1
      · have h2 : (π ++ [p6b, p6a]).length = π.length + 2 := by simp
        rw [h2, hlen]
        ring

/-! ### Audit -/

#print axioms M5L4.eff_length_le
#print axioms M5L4.exists_plan_length_le_of_descends
#print axioms M5L4.not_descends_of_conflict
#print axioms M5L4.not_descendsReach_of_conflict
#print axioms M5L4.path6_not_descends
#print axioms M5L4.path6_not_descends_reachable
#print axioms M5L4.p6_long_runs

end M5L4
end Strips11
