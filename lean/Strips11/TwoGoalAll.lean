/-
  **THE FIRST ALL-`n` TWO-GOAL UPPER BOUND: `minLen (T n) <= n(n+1)/2` with `|G| = 2`**
  (swarm smw59yv3o, member m7; addendum 176).  Namespace renamed from `TG` to `TwoGoalAll` because the
  tree already has a module `Strips11.TG` (the token game).

      minLen_le_tri :  2 <= n  ->  minLen (T n) <= n*(n+1)/2
      plan_length   :  (plan hn).length = n*(n+1)/2            [propext, Quot.sound]
      plan_solves   :  (T hn).Solves (plan hn)
      goal_card     :  (T hn).goal.card = 2

  `T n`: `init = 0^n`, exactly TWO goal literals `{x_{n/2-1} = 0, x_{n/2} = 1}`, actions the plan's own
  (3n-3).  Plan: rounds `j = 0..(n-1)/2`; round `j` writes the window `[j, n-1-j]` to 1 (`n-2j` steps) and
  then `[j, n-2-j]` to 0 (`n-1-2j` steps) via copy chains, with the step-state invariant `St` (0 below t,
  1 above) carried by `roundAj_run`/`roundBj_run`/`stages_run`; `length_stages_z` gives
  `sum_j (2n-4j-1) = 2nm-2m^2-3m` and the parity split `n = 2J+1 / 2J+2` closes `|plan| = n(n+1)/2`.

  TOGETHER WITH ATTAINMENT, the two-goal triangular law is pinned at both ends: an upper bound for every
  `n`, and exact attainment certified at four points (`Cert6Two` 21, `TwoGoal8b` 36, `TwoGoal9` 45,
  `TwoGoal10` 55).  The member's own BFS gives `minLen(T n) = n(n+1)/2` at n = 3..12 and one `D`-SCC on
  all n at n = 3..12 (computation).  **Maximality over all two-goal tasks is NOT claimed**, and no all-`n`
  lower bound exists.  Quote it as "upper bound for all n plus attainment at four certified points".

  Axioms: propext, Classical.choice, Quot.sound (except `plan_length`: [propext, Quot.sound]).
-/
/-
  A UNIFORM TWO-GOAL FAMILY WITH A PLAN OF LENGTH `tri n = n (n+1) / 2` FOR EVERY `n`.

  Variables `x 0, ..., x (n-1)`; the actions are
    * `up i     : (x i = 1) -> x (i+1) := 1`            (`1`-copy, `i <= n-2`)
    * `dn i     : (x i = 0) -> x (i-1) := 0`            (`0`-copy, `1 <= i <= n-2`)
    * `seedUp   : (x 0 = 0) -> x 0 := 1`
    * `seedDn   : (x (n-2) = 1) -> x (n-2) := 0`
    * `jumpUp j : (x (n-j) = 1) -> x j := 1`            (sweep opening, `j >= 1`)
    * `jumpDn j : (x (j-1) = 0) -> x (n-2-j) := 0`      (sweep opening, `j >= 1`)

  The plan sweeps windows of length `n, n-1, ..., 1`:
  round `j` writes `x j .. x (n-1-j)` to `1` (`n-2j` actions) and then
  `x (n-2-j) .. x j` to `0` (`n-1-2j` actions).  The state after round `j` is the step
  state `St (n-1-j)` (zero below `n-1-j`, one above), so the plan is valid and has exactly
  `n (n+1) / 2` actions.  The goal is the two literals at the boundary of the final state
  `St (n/2)`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bounds

set_option maxHeartbeats 4000000

namespace Strips11
namespace TwoGoalAll

open Strips11.Witness

variable {n : ℕ}

/-! ### Step states -/

/-- `St t s`: `s` is `0` on the variables below `t` and `1` from `t` up. -/
def St (t : ℕ) (s : State (Fin n)) : Prop := ∀ i : Fin n, (s i = true ↔ t ≤ i.val)

theorem St.mono {t t' : ℕ} (h : t = t') {s : State (Fin n)} (hs : St t s) : St t' s := by
  subst h; exact hs

/-! ### The actions -/

/-- `x (i+1) := 1` guarded by `x i = 1`. -/
def up (i : ℕ) (h : i + 1 < n) : Action (Fin n) :=
  ⟨⟨⟨i, by omega⟩, true⟩, ⟨⟨i + 1, h⟩, true⟩⟩

/-- `x (i-1) := 0` guarded by `x i = 0`. -/
def dn (i : ℕ) (h : i < n) : Action (Fin n) :=
  ⟨⟨⟨i, h⟩, false⟩, ⟨⟨i - 1, by omega⟩, false⟩⟩

/-- `x 0 := 1` guarded by `x 0 = 0`. -/
def seedUp (h : 0 < n) : Action (Fin n) := ⟨⟨⟨0, h⟩, false⟩, ⟨⟨0, h⟩, true⟩⟩

/-- `x (n-2) := 0` guarded by `x (n-2) = 1`. -/
def seedDn (h : 1 < n) : Action (Fin n) :=
  ⟨⟨⟨n - 2, by omega⟩, true⟩, ⟨⟨n - 2, by omega⟩, false⟩⟩

/-- Opening of sweep `A j` for `j ≥ 1`: `x j := 1` guarded by `x (n-j) = 1`. -/
def jumpUp (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) : Action (Fin n) :=
  ⟨⟨⟨n - j, by omega⟩, true⟩, ⟨⟨j, by omega⟩, true⟩⟩

/-- Opening of sweep `B j` for `j ≥ 1`: `x (n-2-j) := 0` guarded by `x (j-1) = 0`. -/
def jumpDn (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) : Action (Fin n) :=
  ⟨⟨⟨j - 1, by omega⟩, false⟩, ⟨⟨n - 2 - j, by omega⟩, false⟩⟩

/-! ### Chains of copies -/

/-- The `1`-copies that write `x (a+1), ..., x (a+m)`, given `x a = 1`. -/
def upChain (a : ℕ) : (m : ℕ) → a + m < n → List (Action (Fin n))
  | 0, _ => []
  | m + 1, h => upChain a m (by omega) ++ [up (a + m) (by omega)]

/-- The `0`-copies that write `x t, x (t-1), ..., x (t-m+1)`, given `x (t+1) = 0`. -/
def dnChain (t : ℕ) : (m : ℕ) → t + 1 < n → m ≤ t + 1 → List (Action (Fin n))
  | 0, _, _ => []
  | m + 1, h, hm => dnChain t m h (by omega) ++ [dn (t - m + 1) (by omega)]

/-! ### Local infrastructure -/

theorem run_append' (s : State (Fin n)) :
    ∀ (π σ : List (Action (Fin n))), run s (π ++ σ) = run (run s π) σ
  | [], _ => rfl
  | a :: t, σ => run_append' (step s a) t σ

theorem step_eff' (s : State (Fin n)) (a : Action (Fin n)) :
    step s a a.eff.var = a.eff.val := State.set_same s a.eff

theorem step_other' (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n}
    (h : v ≠ a.eff.var) : step s a v = s v := State.set_other s a.eff h

theorem step_of_eq (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v = a.eff.var) :
    step s a v = a.eff.val := by
  simp only [step, State.set]
  rw [if_pos h]

theorem step_of_ne (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v ≠ a.eff.var) :
    step s a v = s v := State.set_other s a.eff h

/-- Precondition-only validity: the task's action set is the plan's action set. -/
def ValidP (s : State (Fin n)) : List (Action (Fin n)) → Prop
  | [] => True
  | a :: t => s.Sat a.pre ∧ ValidP (step s a) t

theorem validP_append (s : State (Fin n)) (π σ : List (Action (Fin n))) :
    ValidP s (π ++ σ) ↔ ValidP s π ∧ ValidP (run s π) σ := by
  induction π generalizing s with
  | nil => simp [ValidP, run]
  | cons a t ih =>
      simp only [List.cons_append, ValidP]
      rw [ih]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- With membership, precondition validity gives task validity. -/
theorem task_valid_of_validP {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hmem : ∀ a ∈ π, a ∈ T.acts) (h : ValidP s π) : T.Valid s π := by
  induction π generalizing s with
  | nil => exact trivial
  | cons a t ih =>
      simp only [ValidP] at h
      exact ⟨hmem a (by simp), h.1, ih (fun b hb => hmem b (by simp [hb])) h.2⟩

/-! ### The run lemmas for the chains -/

theorem upChain_run (a : ℕ) :
    ∀ (m : ℕ) (h : a + m < n) (s : State (Fin n)), s ⟨a, by omega⟩ = true →
      ValidP s (upChain a m h) ∧
        ∀ i : Fin n, run s (upChain a m h) i =
          if a < i.val ∧ i.val ≤ a + m then true else s i
  | 0, h, s, hs => by
      refine ⟨trivial, fun i => ?_⟩
      show s i = if a < i.val ∧ i.val ≤ a + 0 then true else s i
      rw [if_neg (by omega)]
  | m + 1, h, s, hs => by
      obtain ⟨hv, hr⟩ := upChain_run a m (by omega) s hs
      set s' := run s (upChain a m (by omega)) with hs'
      have hr' : ∀ i : Fin n, s' i = if a < i.val ∧ i.val ≤ a + m then true else s i := by
        intro i; rw [hs']; exact hr i
      have hsrc : s' ⟨a + m, by omega⟩ = true := by
        have hv' : (⟨a + m, by omega⟩ : Fin n).val = a + m := rfl
        rw [hr' ⟨a + m, by omega⟩, hv']
        by_cases hm : m = 0
        · subst hm
          rw [if_neg (by omega)]
          simpa using hs
        · rw [if_pos (by omega)]
      refine ⟨?_, fun i => ?_⟩
      · show ValidP s (upChain a m (by omega) ++ [up (a + m) (by omega)])
        rw [validP_append]
        exact ⟨hv, hsrc, trivial⟩
      · show run s (upChain a m (by omega) ++ [up (a + m) (by omega)]) i = _
        rw [run_append']
        show step s' (up (a + m) (by omega)) i = _
        have heff : (up (a + m) (by omega) : Action (Fin n)).eff.var
            = (⟨a + m + 1, by omega⟩ : Fin n) := rfl
        have hupval : ((up (a + m) (by omega) : Action (Fin n)).eff.var).val = a + m + 1 := rfl
        by_cases hiv : i.val = a + m + 1
        · have hie : i = (up (a + m) (by omega) : Action (Fin n)).eff.var := by
            apply Fin.ext
            show i.val = ((up (a + m) (by omega) : Action (Fin n)).eff.var).val
            rw [hupval]
            exact hiv
          have hstep : step s' (up (a + m) (by omega)) i = true := by
            rw [step_of_eq s' _ hie]
            rfl
          rw [hstep]
          have hcond2 : a < i.val ∧ i.val ≤ a + (m + 1) := by rw [hiv]; omega
          rw [if_pos hcond2]
        · have hne : i ≠ (up (a + m) (by omega) : Action (Fin n)).eff.var := by
            intro hh
            apply hiv
            have h2 : ((up (a + m) (by omega) : Action (Fin n)).eff.var).val = a + m + 1 := rfl
            rw [← hh] at h2
            exact h2
          have hstep : step s' (up (a + m) (by omega)) i = s' i :=
            State.set_other s' _ hne
          rw [hstep, hr' i]
          by_cases hcond2 : a < i.val ∧ i.val ≤ a + (m + 1)
          · rw [if_pos hcond2]
            by_cases hold : a < i.val ∧ i.val ≤ a + m
            · rw [if_pos hold]
            · rw [if_neg hold]
              exfalso
              apply hiv
              omega
          · rw [if_neg hcond2]
            have hold : ¬(a < i.val ∧ i.val ≤ a + m) := fun hh => hcond2 ⟨hh.1, by omega⟩
            rw [if_neg hold]

theorem dnChain_run (t : ℕ) :
    ∀ (m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1) (s : State (Fin n)),
      s ⟨t + 1, h⟩ = false → ValidP s (dnChain t m h hm) ∧
        ∀ i : Fin n, run s (dnChain t m h hm) i =
          if i.val ≤ t ∧ t < i.val + m then false else s i
  | 0, h, hm, s, hs => by
      refine ⟨trivial, fun i => ?_⟩
      show s i = if i.val ≤ t ∧ t < i.val + 0 then false else s i
      rw [if_neg (by omega)]
  | m + 1, h, hm, s, hs => by
      obtain ⟨hv, hr⟩ := dnChain_run t m h (by omega) s hs
      set s' := run s (dnChain t m h (by omega)) with hs'
      have hr' : ∀ i : Fin n, s' i = if i.val ≤ t ∧ t < i.val + m then false else s i := by
        intro i; rw [hs']; exact hr i
      have hsrc : s' ⟨t - m + 1, by omega⟩ = false := by
        have hv' : (⟨t - m + 1, by omega⟩ : Fin n).val = t - m + 1 := rfl
        rw [hr' ⟨t - m + 1, by omega⟩, hv']
        by_cases hm0 : m = 0
        · subst hm0
          rw [if_neg (by omega)]
          simpa using hs
        · rw [if_pos]
          constructor <;> omega
      refine ⟨?_, fun i => ?_⟩
      · show ValidP s (dnChain t m h (by omega) ++ [dn (t - m + 1) (by omega)])
        rw [validP_append]
        exact ⟨hv, hsrc, trivial⟩
      · show run s (dnChain t m h (by omega) ++ [dn (t - m + 1) (by omega)]) i = _
        rw [run_append']
        show step s' (dn (t - m + 1) (by omega)) i = _
        have heff : (dn (t - m + 1) (by omega) : Action (Fin n)).eff.var
            = (⟨t - m, by omega⟩ : Fin n) := rfl
        have hceff : (⟨t - m, by omega⟩ : Fin n).val = t - m := rfl
        have hdnval : ((dn (t - m + 1) (by omega) : Action (Fin n)).eff.var).val = t - m := rfl
        by_cases hiv : i.val = t - m
        · have hie : i = (dn (t - m + 1) (by omega) : Action (Fin n)).eff.var := by
            apply Fin.ext
            show i.val = ((dn (t - m + 1) (by omega) : Action (Fin n)).eff.var).val
            rw [hdnval]
            exact hiv
          have hstep : step s' (dn (t - m + 1) (by omega)) i = false := by
            rw [step_of_eq s' _ hie]
            rfl
          rw [hstep]
          have hcond2 : i.val ≤ t ∧ t < i.val + (m + 1) := by rw [hiv]; omega
          rw [if_pos hcond2]
        · have hne : i ≠ (dn (t - m + 1) (by omega) : Action (Fin n)).eff.var := by
            intro hh
            apply hiv
            have h2 : ((dn (t - m + 1) (by omega) : Action (Fin n)).eff.var).val = t - m := rfl
            rw [← hh] at h2
            exact h2
          have hstep : step s' (dn (t - m + 1) (by omega)) i = s' i :=
            State.set_other s' _ hne
          rw [hstep, hr' i]
          by_cases hcond2 : i.val ≤ t ∧ t < i.val + (m + 1)
          · rw [if_pos hcond2]
            by_cases hold : i.val ≤ t ∧ t < i.val + m
            · rw [if_pos hold]
            · rw [if_neg hold]
              exfalso
              apply hiv
              omega
          · rw [if_neg hcond2]
            have hold : ¬(i.val ≤ t ∧ t < i.val + m) := fun hh => hcond2 ⟨hh.1, by omega⟩
            rw [if_neg hold]

/-! ### Lengths of the chains -/

theorem length_upChain (a : ℕ) :
    ∀ (m : ℕ) (h : a + m < n), (upChain (n := n) a m h).length = m
  | 0, _ => rfl
  | m + 1, h => by
      show (upChain (n := n) a m (by omega) ++ [up (a + m) (by omega)]).length = m + 1
      rw [List.length_append, length_upChain a m (by omega)]
      simp

theorem length_dnChain (t : ℕ) :
    ∀ (m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1), (dnChain (n := n) t m h hm).length = m
  | 0, _, _ => rfl
  | m + 1, h, hm => by
      show (dnChain (n := n) t m h (by omega) ++ [dn (t - m + 1) (by omega)]).length = m + 1
      rw [List.length_append, length_dnChain t m h (by omega)]
      simp

/-! ### Small helpers on `St` -/

theorem St.false_of_lt {t : ℕ} {s : State (Fin n)} (hs : St t s) {i : Fin n} (h : i.val < t) :
    s i = false := by
  rcases hb : s i with _ | _
  · rfl
  · exact absurd ((hs i).mp hb) (by omega)

theorem St.true_of_le {t : ℕ} {s : State (Fin n)} (hs : St t s) {i : Fin n} (h : t ≤ i.val) :
    s i = true := (hs i).mpr h

theorem St.false_of_lt' {t : ℕ} {s : State (Fin n)} (hs : St t s) {b : Bool} {i : Fin n}
    (h : s i = b) (hi : i.val < t) : b = false := by
  rw [← h]; exact St.false_of_lt hs hi

/-! ### The rounds -/

/-- Round `0`, sweep `A`: write `x 0, ..., x (n-1)` all to `1`. -/
def roundA0 (hn : 2 ≤ n) : List (Action (Fin n)) :=
  seedUp (by omega) :: upChain 0 (n - 1) (by omega)

/-- Round `j ≥ 1`, sweep `A`: write `x j, ..., x (n-1-j)` all to `1`. -/
def roundAj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) : List (Action (Fin n)) :=
  jumpUp j h1 h :: upChain j (n - 1 - 2 * j) (by omega)

/-- Round `j ≥ 1`, sweep `B`: write `x (n-2-j), ..., x j` all to `0`. -/
def roundBj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) : List (Action (Fin n)) :=
  jumpDn j h1 h :: dnChain (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega)

/-- Round `j ≥ 1`, sweep `B`, empty when there is nothing to write. -/
def roundBj' (j : ℕ) (h1 : 1 ≤ j) : List (Action (Fin n)) :=
  if h : 2 * j ≤ n - 2 then roundBj j h1 h else []

/-- Round `0`, sweep `B`: write `x (n-2), ..., x 0` all to `0`, uniform in `n ≥ 2`. -/
def roundB0 (hn : 2 ≤ n) : List (Action (Fin n)) :=
  if h3 : 3 ≤ n then seedDn (by omega) :: dnChain (n - 3) (n - 2) (by omega) (by omega)
  else [seedDn (by omega)]

/-! ### Lengths of the rounds -/

theorem length_roundA0 (hn : 2 ≤ n) : (roundA0 (n := n) hn).length = n := by
  show (upChain (n := n) 0 (n - 1) (by omega)).length + 1 = n
  rw [length_upChain]
  omega

theorem length_roundAj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    (roundAj (n := n) j h1 h).length = n - 2 * j := by
  show (upChain (n := n) j (n - 1 - 2 * j) (by omega)).length + 1 = n - 2 * j
  rw [length_upChain]
  omega

theorem length_roundBj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    (roundBj (n := n) j h1 h).length = n - 1 - 2 * j := by
  show (dnChain (n := n) (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega)).length + 1
    = n - 1 - 2 * j
  rw [length_dnChain]
  omega

theorem length_roundBj' (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    (roundBj' (n := n) j h1).length = n - 1 - 2 * j := by
  unfold roundBj'
  by_cases hB : 2 * j ≤ n - 2
  · rw [dif_pos hB, length_roundBj]
  · rw [dif_neg hB]
    simp only [List.length_nil]
    omega

theorem length_roundB0 (hn : 2 ≤ n) : (roundB0 (n := n) hn).length = n - 1 := by
  unfold roundB0
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3]
    show (dnChain (n := n) (n - 3) (n - 2) (by omega) (by omega)).length + 1 = n - 1
    rw [length_dnChain]
    omega
  · rw [dif_neg h3]
    simp only [List.length_cons, List.length_nil]
    omega

/-! ### Run lemmas for the rounds -/

theorem roundA0_run (hn : 2 ≤ n) (s : State (Fin n)) (hs : St n s) :
    ValidP s (roundA0 hn) ∧ St 0 (run s (roundA0 hn)) := by
  have h0 : s ⟨0, by omega⟩ = false := St.false_of_lt hs (by omega)
  set s' := step s (seedUp (by omega)) with hs'
  have hs'0 : s' ⟨0, by omega⟩ = true := step_eff' s _
  obtain ⟨hc, hr⟩ := upChain_run (n := n) 0 (n - 1) (by omega) s' hs'0
  constructor
  · show ValidP s (seedUp (by omega) :: upChain 0 (n - 1) (by omega))
    exact ⟨h0, hc⟩
  · intro i
    have hval : run s (roundA0 hn) i = true := by
      show run s' (upChain 0 (n - 1) (by omega)) i = true
      rw [hr i]
      by_cases hc2 : 0 < i.val ∧ i.val ≤ 0 + (n - 1)
      · rw [if_pos hc2]
      · rw [if_neg hc2]
        have hi0 : i = (⟨0, by omega⟩ : Fin n) := by
          apply Fin.ext
          show i.val = (⟨0, by omega⟩ : Fin n).val
          have hz : (⟨0, by omega⟩ : Fin n).val = 0 := rfl
          omega
        rw [hi0]
        exact hs'0
    rw [hval]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem roundB0_run (hn : 2 ≤ n) (s : State (Fin n)) (hs : St 0 s) :
    ValidP s (roundB0 hn) ∧ St (n - 1) (run s (roundB0 hn)) := by
  unfold roundB0
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3]
    have h0 : s ⟨n - 2, by omega⟩ = true := St.true_of_le hs (by omega)
    set s' := step s (seedDn (by omega)) with hs'
    have hs'2 : s' (⟨(n - 3) + 1, by omega⟩ : Fin n) = false := by
      have heq : (⟨(n - 3) + 1, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
        apply Fin.ext
        show (n - 3) + 1 = (⟨n - 2, by omega⟩ : Fin n).val
        have hh : (⟨n - 2, by omega⟩ : Fin n).val = n - 2 := rfl
        omega
      rw [heq]
      exact step_eff' s _
    obtain ⟨hc, hr⟩ := dnChain_run (n := n) (n - 3) (n - 2) (by omega) (by omega) s' hs'2
    constructor
    · show ValidP s (seedDn (by omega) :: dnChain (n - 3) (n - 2) (by omega) (by omega))
      exact ⟨h0, hc⟩
    · intro i
      show (run s' (dnChain (n - 3) (n - 2) (by omega) (by omega)) i = true ↔ n - 1 ≤ i.val)
      rw [hr i]
      have hseff : ((seedDn (by omega) : Action (Fin n)).eff.var).val = n - 2 := rfl
      by_cases hge : n - 1 ≤ i.val
      · have hcond : ¬(i.val ≤ n - 3 ∧ n - 3 < i.val + (n - 2)) := by omega
        have hnv : i ≠ (seedDn (by omega) : Action (Fin n)).eff.var := by
          intro hh
          rw [← hh] at hseff
          omega
        have hsi : s' i = s i := by rw [hs']; exact step_of_ne s _ hnv
        have htrue : s i = true := St.true_of_le hs (by omega)
        rw [if_neg hcond, hsi, htrue]
        exact ⟨fun _ => hge, fun _ => rfl⟩
      · by_cases hiv : i.val = n - 2
        · have hie : i = (seedDn (by omega) : Action (Fin n)).eff.var := by
            apply Fin.ext
            rw [show ((seedDn (by omega) : Action (Fin n)).eff.var).val = n - 2 from rfl]
            exact hiv
          have hsi : s' i = false := by rw [hs']; rw [step_of_eq s _ hie]; rfl
          have hcond : ¬(i.val ≤ n - 3 ∧ n - 3 < i.val + (n - 2)) := by omega
          rw [if_neg hcond, hsi]
          exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
        · have hcond : i.val ≤ n - 3 ∧ n - 3 < i.val + (n - 2) := by omega
          rw [if_pos hcond]
          exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
  · rw [dif_neg h3]
    -- n = 2
    have hn2 : n = 2 := by omega
    subst hn2
    have h0 : s (⟨0, by omega⟩ : Fin 2) = true := St.true_of_le hs (by omega)
    have hstep2 : step s (seedDn (by omega) : Action (Fin 2)) (⟨0, by omega⟩ : Fin 2) = false :=
      step_eff' s _
    have hne : (⟨1, by omega⟩ : Fin 2) ≠ (seedDn (by omega) : Action (Fin 2)).eff.var := by
      intro hh
      have h2 : ((seedDn (by omega) : Action (Fin 2)).eff.var).val = 0 := rfl
      rw [← hh] at h2
      exact absurd h2 (by simp)
    have hss : step s (seedDn (by omega) : Action (Fin 2)) (⟨1, by omega⟩ : Fin 2)
        = s (⟨1, by omega⟩ : Fin 2) := step_of_ne s _ hne
    have hs1 : s (⟨1, by omega⟩ : Fin 2) = true := St.true_of_le hs (by omega)
    refine ⟨⟨h0, trivial⟩, fun i => ?_⟩
    have hi : (i = (⟨0, by omega⟩ : Fin 2)) ∨ (i = (⟨1, by omega⟩ : Fin 2)) := by
      rcases i with ⟨v, hv⟩
      rcases v with _ | _ | v
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Fin.ext rfl)
      · omega
    rcases hi with rfl | rfl
    · show (step s (seedDn (by omega)) (⟨0, by omega⟩ : Fin 2) = true ↔ 2 - 1 ≤ (0:ℕ))
      rw [hstep2]
      exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
    · show (step s (seedDn (by omega)) (⟨1, by omega⟩ : Fin 2) = true ↔ 2 - 1 ≤ (1:ℕ))
      rw [hss, hs1]
      exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem roundAj_run (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) (s : State (Fin n))
    (hs : St (n - j) s) :
    ValidP s (roundAj j h1 h) ∧ St j (run s (roundAj j h1 h)) := by
  have hjump : s ⟨n - j, by omega⟩ = true := by
    apply St.true_of_le hs
    show n - j ≤ (⟨n - j, by omega⟩ : Fin n).val
    have hh : (⟨n - j, by omega⟩ : Fin n).val = n - j := rfl
    omega
  set s' := step s (jumpUp j h1 h) with hs'
  have hs'j : s' ⟨j, by omega⟩ = true := step_eff' s _
  obtain ⟨hc, hr⟩ := upChain_run (n := n) j (n - 1 - 2 * j) (by omega) s' hs'j
  constructor
  · show ValidP s (jumpUp j h1 h :: upChain j (n - 1 - 2 * j) (by omega))
    exact ⟨hjump, hc⟩
  · intro i
    show (run s' (upChain j (n - 1 - 2 * j) (by omega)) i = true ↔ j ≤ i.val)
    rw [hr i]
    have hjv : ((jumpUp j h1 h : Action (Fin n)).eff.var).val = j := rfl
    by_cases hlt : i.val < j
    · have hcond : ¬(j < i.val ∧ i.val ≤ j + (n - 1 - 2 * j)) := by omega
      have hnv : i ≠ (jumpUp j h1 h : Action (Fin n)).eff.var := by
        intro hh
        rw [← hh] at hjv
        omega
      have hsi : s' i = s i := by rw [hs']; exact step_of_ne s _ hnv
      have hfalse : s i = false := St.false_of_lt hs (by omega)
      rw [if_neg hcond, hsi, hfalse]
      exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
    · by_cases hwin : i.val ≤ n - 1 - j
      · rcases lt_or_eq_of_le (by omega : j ≤ i.val) with hgt | heq
        · have hnv : i ≠ (jumpUp j h1 h : Action (Fin n)).eff.var := by
            intro hh
            rw [← hh] at hjv
            omega
          have hcond : j < i.val ∧ i.val ≤ j + (n - 1 - 2 * j) := ⟨hgt, by omega⟩
          rw [if_pos hcond]
          exact ⟨fun _ => by omega, fun _ => rfl⟩
        · have hie : i = (jumpUp j h1 h : Action (Fin n)).eff.var := by
            apply Fin.ext
            rw [show ((jumpUp j h1 h : Action (Fin n)).eff.var).val = j from rfl]
            exact heq.symm
          have hsi : s' i = true := by rw [hs']; rw [step_of_eq s _ hie]; rfl
          have hcond : ¬(j < i.val ∧ i.val ≤ j + (n - 1 - 2 * j)) := by omega
          rw [if_neg hcond, hsi]
          exact ⟨fun _ => by omega, fun _ => rfl⟩
      · have hnv : i ≠ (jumpUp j h1 h : Action (Fin n)).eff.var := by
          intro hh
          rw [← hh] at hjv
          omega
        have hsi : s' i = s i := by rw [hs']; exact step_of_ne s _ hnv
        have htrue : s i = true := St.true_of_le hs (by omega)
        have hcond : ¬(j < i.val ∧ i.val ≤ j + (n - 1 - 2 * j)) := by omega
        rw [if_neg hcond, hsi, htrue]
        exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem roundBj_run (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) (s : State (Fin n))
    (hs : St j s) :
    ValidP s (roundBj j h1 h) ∧ St (n - 1 - j) (run s (roundBj j h1 h)) := by
  have hjump : s ⟨j - 1, by omega⟩ = false := by
    apply St.false_of_lt hs
    show (⟨j - 1, by omega⟩ : Fin n).val < j
    have hh : (⟨j - 1, by omega⟩ : Fin n).val = j - 1 := rfl
    omega
  set s' := step s (jumpDn j h1 h) with hs'
  have hs'j : s' (⟨(n - 3 - j) + 1, by omega⟩ : Fin n) = false := by
    have heq : (⟨(n - 3 - j) + 1, by omega⟩ : Fin n) = (⟨n - 2 - j, by omega⟩ : Fin n) := by
      apply Fin.ext
      show (n - 3 - j) + 1 = (⟨n - 2 - j, by omega⟩ : Fin n).val
      have hh : (⟨n - 2 - j, by omega⟩ : Fin n).val = n - 2 - j := rfl
      omega
    rw [heq]
    exact step_eff' s _
  obtain ⟨hc, hr⟩ := dnChain_run (n := n) (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega) s' hs'j
  constructor
  · show ValidP s (jumpDn j h1 h :: dnChain (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega))
    exact ⟨hjump, hc⟩
  · intro i
    show (run s' (dnChain (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega)) i = true ↔
      n - 1 - j ≤ i.val)
    rw [hr i]
    have hjv : ((jumpDn j h1 h : Action (Fin n)).eff.var).val = n - 2 - j := rfl
    by_cases hge : n - 1 - j ≤ i.val
    · have hcond : ¬(i.val ≤ n - 3 - j ∧ n - 3 - j < i.val + (n - 2 - 2 * j)) := by omega
      have hnv : i ≠ (jumpDn j h1 h : Action (Fin n)).eff.var := by
        intro hh
        rw [← hh] at hjv
        omega
      have hsi : s' i = s i := by rw [hs']; exact step_of_ne s _ hnv
      have htrue : s i = true := St.true_of_le hs (by omega)
      rw [if_neg hcond, hsi, htrue]
      exact ⟨fun _ => hge, fun _ => rfl⟩
    · by_cases hiv : i.val = n - 2 - j
      · have hie : i = (jumpDn j h1 h : Action (Fin n)).eff.var := by
          apply Fin.ext
          rw [show ((jumpDn j h1 h : Action (Fin n)).eff.var).val = n - 2 - j from rfl]
          exact hiv
        have hsi : s' i = false := by rw [hs']; rw [step_of_eq s _ hie]; rfl
        have hcond : ¬(i.val ≤ n - 3 - j ∧ n - 3 - j < i.val + (n - 2 - 2 * j)) := by omega
        rw [if_neg hcond, hsi]
        exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
      · by_cases hcd : n - 3 - j < i.val + (n - 2 - 2 * j)
        · have hcond : i.val ≤ n - 3 - j ∧ n - 3 - j < i.val + (n - 2 - 2 * j) := ⟨by omega, hcd⟩
          rw [if_pos hcond]
          exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩
        · have hnv : i ≠ (jumpDn j h1 h : Action (Fin n)).eff.var := by
            intro hh
            rw [← hh] at hjv
            omega
          have hsi : s' i = s i := by rw [hs']; exact step_of_ne s _ hnv
          have hfalse : s i = false := St.false_of_lt hs (by omega)
          have hcond : ¬(i.val ≤ n - 3 - j ∧ n - 3 - j < i.val + (n - 2 - 2 * j)) :=
            fun hh => hcd hh.2
          rw [if_neg hcond, hsi, hfalse]
          exact ⟨fun hh => absurd hh (by simp), fun hh => by omega⟩

theorem roundBj'_run (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) (s : State (Fin n))
    (hs : St j s) :
    ValidP s (roundBj' j h1) ∧ St (n - 1 - j) (run s (roundBj' j h1)) := by
  unfold roundBj'
  by_cases hB : 2 * j ≤ n - 2
  · rw [dif_pos hB]
    exact roundBj_run j h1 hB s hs
  · rw [dif_neg hB]
    have heq : n - 1 - j = j := by omega
    refine ⟨trivial, ?_⟩
    rw [heq]
    exact hs

/-! ### The plan, the task, and the main theorems -/

/-- The rounds `1, ..., m` of the plan. -/
def stages (hn : 2 ≤ n) : (m : ℕ) → m ≤ (n - 1) / 2 → List (Action (Fin n))
  | 0, _ => []
  | m + 1, hm =>
      stages hn m (by omega) ++ roundAj (m + 1) (by omega) (by omega)
        ++ roundBj' (m + 1) (by omega)

theorem stages_run (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2) (s : State (Fin n)), St (n - 1) s →
      ValidP s (stages hn m hm) ∧ St (n - 1 - m) (run s (stages hn m hm)) := by
  intro m
  induction m with
  | zero =>
      intro hm s hs
      exact ⟨trivial, hs⟩
  | succ m ih =>
      intro hm s hs
      have hm' : m ≤ (n - 1) / 2 := by omega
      have hA : 2 * (m + 1) ≤ n - 1 := by omega
      obtain ⟨hv1, hs1⟩ := ih hm' s hs
      have hs1' : St (n - (m + 1)) (run s (stages hn m hm')) := by
        rw [show n - 1 - m = n - (m + 1) from by omega] at hs1
        exact hs1
      obtain ⟨hv2, hs2⟩ := roundAj_run (m + 1) (by omega) hA _ hs1'
      obtain ⟨hv3, hs3⟩ := roundBj'_run (m + 1) (by omega) hA _ hs2
      refine ⟨?_, ?_⟩
      · show ValidP s (stages hn m hm' ++ roundAj (m + 1) (by omega) hA ++ roundBj' (m + 1) (by omega))
        rw [validP_append, validP_append, run_append']
        exact ⟨⟨hv1, hv2⟩, hv3⟩
      · show St (n - 1 - (m + 1))
          (run s (stages hn m hm' ++ roundAj (m + 1) (by omega) hA ++ roundBj' (m + 1) (by omega)))
        rw [run_append', run_append']
        exact hs3

/-- The plan: round `0`, then the rounds `1, ..., (n-1)/2`. -/
def plan (hn : 2 ≤ n) : List (Action (Fin n)) :=
  roundA0 hn ++ roundB0 hn ++ stages hn ((n - 1) / 2) (by omega)

theorem init_St (hn : 2 ≤ n) : St (n := n) n (fun _ => false) := by
  intro i
  constructor
  · intro h; exact absurd h (by simp)
  · intro h
    have hi := i.isLt
    omega

theorem plan_run (hn : 2 ≤ n) :
    ValidP (fun _ => false) (plan hn) ∧ St (n / 2) (run (fun _ => false) (plan hn)) := by
  obtain ⟨hv1, hs1⟩ := roundA0_run hn _ (init_St hn)
  obtain ⟨hv2, hs2⟩ := roundB0_run hn _ hs1
  obtain ⟨hv3, hs3⟩ := stages_run hn ((n - 1) / 2) (by omega) _ hs2
  refine ⟨?_, ?_⟩
  · show ValidP (fun _ => false) (roundA0 hn ++ roundB0 hn ++ stages hn _ _)
    rw [validP_append, validP_append, run_append']
    exact ⟨⟨hv1, hv2⟩, hv3⟩
  · show St (n / 2) (run (fun _ => false) (roundA0 hn ++ roundB0 hn ++ stages hn _ _))
    rw [run_append', run_append']
    rw [show n - 1 - (n - 1) / 2 = n / 2 from by omega] at hs3
    exact hs3

/-- The two goal literals: at the boundary of the final state. -/
def goalF (hn : 2 ≤ n) : Finset (Lit (Fin n)) :=
  {⟨⟨n / 2 - 1, by omega⟩, false⟩, ⟨⟨n / 2, by omega⟩, true⟩}

/-- The two-goal task. -/
def T (hn : 2 ≤ n) : Task (Fin n) :=
  { init := fun _ => false, goal := goalF hn, acts := (plan hn).toFinset }

theorem goal_card (hn : 2 ≤ n) : (T hn).goal.card = 2 := by
  have hne : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ≠ ⟨⟨n / 2, by omega⟩, true⟩ := by
    intro h
    have h2 := congrArg Lit.val h
    simp at h2
  exact Finset.card_pair hne

theorem plan_solves (hn : 2 ≤ n) : (T hn).Solves (plan hn) := by
  obtain ⟨hv, hs⟩ := plan_run hn
  refine ⟨task_valid_of_validP ?_ hv, ?_⟩
  · intro a ha
    exact List.mem_toFinset.mpr ha
  · intro l hl
    show (run (fun _ => false) (plan hn)).Sat l
    have hl' : l = (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∨
        l = ⟨⟨n / 2, by omega⟩, true⟩ := by
      have := hl
      simp only [T, goalF, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rcases hl' with h | h
    · rw [h]
      show (run (fun _ => false) (plan hn)) ⟨n / 2 - 1, by omega⟩ = false
      apply St.false_of_lt hs
      show (⟨n / 2 - 1, by omega⟩ : Fin n).val < n / 2
      have hh : (⟨n / 2 - 1, by omega⟩ : Fin n).val = n / 2 - 1 := rfl
      omega
    · rw [h]
      show (run (fun _ => false) (plan hn)) ⟨n / 2, by omega⟩ = true
      apply St.true_of_le hs
      show n / 2 ≤ (⟨n / 2, by omega⟩ : Fin n).val
      have hh : (⟨n / 2, by omega⟩ : Fin n).val = n / 2 := rfl
      omega

theorem plan_minLen_le (hn : 2 ≤ n) : minLen (T hn) ≤ (plan hn).length :=
  minLen_le (plan_solves hn)

/-! ### The length of the plan -/

theorem plan_solves_all (hn : 2 ≤ n) : (T hn).Solvable := ⟨plan hn, plan_solves hn⟩

/-! ### The length of the plan

Round `j` writes the window `[j, n-1-j]` to `1` (`n-2j` actions) and then `[j, n-2-j]` to `0`
(`n-1-2j` actions), so round `j` costs `2n-4j-1` and the whole plan costs
`n + (n-1) + sum_{j>=1} (2n-4j-1) = n(n+1)/2`. -/

theorem length_stages_z (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2),
      ((stages hn m hm).length : ℤ) = 2 * (n : ℤ) * (m : ℤ) - 2 * (m : ℤ) * (m : ℤ) - 3 * (m : ℤ) := by
  intro m
  induction m with
  | zero =>
      intro hm
      show ((0 : ℕ) : ℤ) = 2 * (n : ℤ) * 0 - 2 * 0 * 0 - 3 * 0
      ring
  | succ m ih =>
      intro hm
      have hm' : m ≤ (n - 1) / 2 := by omega
      have hA : 2 * (m + 1) ≤ n - 1 := by omega
      have ihv := ih hm'
      have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hcast : ((2 * (m + 1) : ℕ) : ℤ) = 2 * (m : ℤ) + 2 := by push_cast; ring
      have hlen : ((stages hn (m + 1) hm).length : ℤ)
          = ((stages hn m hm').length : ℤ) + ((n - 2 * (m + 1) : ℕ) : ℤ)
            + ((n - 1 - 2 * (m + 1) : ℕ) : ℤ) := by
        show (((stages hn m hm' ++ roundAj (m + 1) (by omega) hA
          ++ roundBj' (m + 1) (by omega)).length : ℕ) : ℤ) = _
        rw [List.length_append, List.length_append,
          length_roundAj (n := n) (m + 1) (by omega) hA,
          length_roundBj' (n := n) (m + 1) (by omega) hA]
        rw [Nat.cast_add, Nat.cast_add]
      have h1 : ((n - 2 * (m + 1) : ℕ) : ℤ) = (n : ℤ) - 2 * ((m : ℤ) + 1) := by
        rw [Nat.cast_sub (by omega : 2 * (m + 1) ≤ n), hcast]
        ring
      have h2 : ((n - 1 - 2 * (m + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - 2 * ((m : ℤ) + 1) := by
        rw [Nat.cast_sub (by omega : 2 * (m + 1) ≤ n - 1),
          Nat.cast_sub (by omega : 1 ≤ n), hcast]
        ring
      rw [hlen, ihv, h1, h2, hm1]
      ring

theorem length_plan_z (hn : 2 ≤ n) :
    ((plan hn).length : ℤ) = 2 * (n : ℤ) - 1
      + (2 * (n : ℤ) * (((n - 1) / 2 : ℕ) : ℤ)
        - 2 * (((n - 1) / 2 : ℕ) : ℤ) * (((n - 1) / 2 : ℕ) : ℤ)
        - 3 * (((n - 1) / 2 : ℕ) : ℤ)) := by
  have hJ := length_stages_z hn ((n - 1) / 2) (by omega)
  have hnm : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  show (((roundA0 hn ++ roundB0 hn ++ stages hn ((n - 1) / 2) _).length : ℕ) : ℤ) = _
  rw [List.length_append, List.length_append, length_roundA0, length_roundB0,
    Nat.cast_add, Nat.cast_add, hnm, hJ]
  ring

/-- The plan has exactly `n (n+1) / 2` actions. -/
theorem plan_length_two (hn : 2 ≤ n) : 2 * (plan hn).length = n * (n + 1) := by
  obtain ⟨J, hJ⟩ : ∃ J, (n - 1) / 2 = J := ⟨_, rfl⟩
  have hz := length_plan_z hn
  rw [hJ] at hz
  have hpar : n = 2 * J + 1 ∨ n = 2 * J + 2 := by omega
  have hparZ : (n : ℤ) = 2 * (J : ℤ) + 1 ∨ (n : ℤ) = 2 * (J : ℤ) + 2 := by
    rcases hpar with hh | hh
    · left; rw [hh]; push_cast; ring
    · right; rw [hh]; push_cast; ring
  have key : ∀ (a b : ℤ), (a = 2 * b + 1 ∨ a = 2 * b + 2) →
      2 * (2 * a - 1 + (2 * a * b - 2 * b * b - 3 * b)) = a * (a + 1) := by
    intro a b h
    rcases h with h | h <;> (rw [h]; ring)
  have hgoal : (2 : ℤ) * ((plan hn).length : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    rw [hz]
    exact key (n : ℤ) (J : ℤ) hparZ
  have hcast : ((2 * (plan hn).length : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) := by
    push_cast
    exact hgoal
  omega

/-- **FIRST ALL-`n` TWO-GOAL UPPER BOUND**: the uniform family `T n` has exactly two goal
literals and a solving plan of length `n (n+1) / 2`. -/
theorem minLen_le_tri (hn : 2 ≤ n) : minLen (T hn) ≤ n * (n + 1) / 2 := by
  have h1 := plan_minLen_le hn
  have h2 := plan_length_two hn
  omega

/-- The plan's length in the stated form. -/
theorem plan_length (hn : 2 ≤ n) : (plan hn).length = n * (n + 1) / 2 := by
  have h := plan_length_two hn
  omega

#print axioms minLen_le_tri
#print axioms plan_length
#print axioms plan_minLen_le
#print axioms stages_run
#print axioms roundBj_run
#print axioms plan_solves
#print axioms goal_card
#print axioms plan_length_two

end TwoGoalAll
end Strips11
