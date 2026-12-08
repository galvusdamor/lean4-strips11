/-
  **THE `2^n - 1` CRITERION, FORMALISED** (swarm smw9qblv3, member m4, direction 4).

  A task `T` on `n` variables has `minLen T = 2^n - 1` exactly when its transition digraph contains
  a *geodesic Hamiltonian path*: an enumeration `s : Fin (2^n) → State (Fin n)` of all states with
  `s 0 = T.init` such that every edge out of `s i` lands at a position `≤ i + 1`.  This file proves
  both directions, so that the exhaustive searches of HANDOFF §48 addendum 282 (which settle that
  `2^n - 1` is *not* attained at `n = 5, 6`) rest on a machine-checked criterion:

    `exists_geodesicEnum_of_minLen_top`  :  minLen T = 2^n - 1  ->  such an enumeration exists
    `minLen_fullTask_of_geodesicEnum`    :  such an enumeration + a realising action per step
                                            ->  minLen = 2^n - 1 for the realised task
    `minLen_eq_top_iff`                  :  the two together, as an `↔`

  The general (`L < 2^n - 1`) form of the criterion is `shortest_plan_edge_bound`:
  for a shortest solving plan of length `L`, every edge out of position `i` has its target at
  distance `≥ L - i - 1` from the goal, i.e. no list of actions shorter than `L - i - 1` carries
  it to any goal state.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Strips11.ClassMax
import Strips11.Hamming
import Strips11.Gauge

namespace Strips11
namespace HamCrit

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  The index of the first and last state of an enumeration -/

/-- The index `0` of `Fin (2^n)` (the state space is non-empty). -/
def zeroIdx (n : ℕ) : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩

/-- The last index `2^n - 1` of `Fin (2^n)`. -/
def topIdx (n : ℕ) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩

@[simp] theorem zeroIdx_val (n : ℕ) : (zeroIdx n : ℕ) = 0 := rfl

@[simp] theorem topIdx_val (n : ℕ) : (topIdx n : ℕ) = 2 ^ n - 1 := rfl

/-- Two `Fin`-elements with the same value are applied to the same state. -/
theorem enum_congr (s : Fin (2 ^ n) → State (Fin n)) {k : ℕ} (h₁ h₂ : k < 2 ^ n) :
    s ⟨k, h₁⟩ = s ⟨k, h₂⟩ := by
  congr 1

/-! ### §2  The no-shortcut ("geodesic") condition -/

/-- **The no-shortcut condition.**  Every action of `A` that is enabled at `s i` leads to a state
that occurs in the enumeration at a position `≤ i + 1`.  This is exactly the condition the
exhaustive search of HANDOFF §48 addendum 282 checks. -/
def NoShortcut (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n)) : Prop :=
  ∀ (i : Fin (2 ^ n)) (a : Action (Fin n)), a ∈ A → (s i).Sat a.pre →
    ∃ j : Fin (2 ^ n), s j = step (s i) a ∧ (j : ℕ) ≤ (i : ℕ) + 1

/-- The task attached to an enumeration and an action set: start at `s 0`, the **total** goal
pinning `s (2^n - 1)`, and the actions `A`. -/
def fullTaskOf (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n)) : Task (Fin n) :=
  { init := s (zeroIdx n), goal := Increment.fullGoal (s (topIdx n)), acts := A }

/-! ### §3  The position function, and the potential (rank) bound -/

/-- The position of a state in a bijective enumeration. -/
noncomputable def posn (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (x : State (Fin n)) : Fin (2 ^ n) :=
  (hb.2 x).choose

theorem posn_spec (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (x : State (Fin n)) : s (posn s hb x) = x :=
  (hb.2 x).choose_spec

theorem posn_s (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (k : Fin (2 ^ n)) : posn s hb (s k) = k :=
  hb.1 (posn_spec s hb (s k))

/-- The position of a state in a bijective enumeration, as a natural number. -/
noncomputable def rank (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (x : State (Fin n)) : ℕ :=
  (posn s hb x : ℕ)

@[simp] theorem rank_s (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (k : Fin (2 ^ n)) : rank s hb (s k) = (k : ℕ) := by
  simp [rank, posn_s s hb k]

theorem rank_init (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s) :
    rank s hb (s (zeroIdx n)) = 0 := by
  rw [rank_s]; rfl

theorem rank_top (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s) :
    rank s hb (s (topIdx n)) = 2 ^ n - 1 := by
  rw [rank_s]; rfl

/-- **The single-step potential bound**: under the no-shortcut condition, one action raises the
position of a state by at most `1`. -/
theorem rank_step_le (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : NoShortcut A s)
    {x : State (Fin n)} {a : Action (Fin n)} (ha : a ∈ A) (hpre : x.Sat a.pre) :
    rank s hb (step x a) ≤ rank s hb x + 1 := by
  obtain ⟨j, hj, hle⟩ := hgeo (posn s hb x) a ha (by rw [posn_spec s hb x]; exact hpre)
  have h1 : posn s hb (step x a) = j := by
    apply hb.1
    rw [posn_spec s hb (step x a), hj, posn_spec s hb x]
  simp only [rank, h1]
  simpa using hle

/-! ### §4  The lower bound: the rank of the state after a valid plan grows by at most its length -/

theorem rank_run_le (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : NoShortcut A s) :
    ∀ (x : State (Fin n)) (π : List (Action (Fin n))),
      (fullTaskOf A s).Valid x π → rank s hb (run x π) ≤ rank s hb x + π.length := by
  intro x π
  induction π generalizing x with
  | nil => intro _; exact Nat.le_add_right _ _
  | cons a t ih =>
      intro hv
      obtain ⟨ha, hpre, hrest⟩ := hv
      have h1 := ih (step x a) hrest
      have h2 := rank_step_le A s hb hgeo ha hpre
      simp only [run, List.length_cons]
      omega

/-! ### §4b  The general (any `L`) geodesic criterion -/

/-- **The general geodesic criterion, plan form.**  Let `π` be *any* solving plan of `T`.  If at
position `i` of `π` an action `a ∈ T.acts` is enabled and a list `σ` carries its target to a goal
state, then `minLen T ≤ i + 1 + σ.length`.  Applied to a *shortest* plan (`minLen T = L`) this
says: every edge out of position `i` lands at a state of distance `≥ L - i - 1` from the goal. -/
theorem minLen_le_of_step_plan (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    (i : ℕ) (a : Action (Fin n)) (σ : List (Action (Fin n)))
    (hi : i ≤ π.length) (ha : a ∈ T.acts) (hpre : (run T.init (π.take i)).Sat a.pre)
    (hσ : T.Valid (step (run T.init (π.take i)) a) σ)
    (hg : ∀ l ∈ T.goal, (run (step (run T.init (π.take i)) a) σ).Sat l) :
    minLen T ≤ i + 1 + σ.length := by
  have hval_take : T.Valid T.init (π.take i) :=
    ((Bounds.valid_append T T.init (π.take i) (π.drop i)).1
      (by rw [List.take_append_drop]; exact hπ.1)).1
  have hval : T.Valid T.init (π.take i ++ a :: σ) :=
    (Bounds.valid_append T T.init (π.take i) (a :: σ)).2 ⟨hval_take, ⟨ha, hpre, hσ⟩⟩
  have hrun : run T.init (π.take i ++ a :: σ) = run (step (run T.init (π.take i)) a) σ := by
    rw [Bounds.run_append]; rfl
  have hsol : T.Solves (π.take i ++ a :: σ) := ⟨hval, by rw [hrun]; exact hg⟩
  have hle := minLen_le hsol
  have hlen : (π.take i ++ a :: σ).length = i + 1 + σ.length := by
    simp [List.length_take, Nat.min_eq_left hi]
    omega
  rwa [hlen] at hle

theorem valid_congr_acts {T T' : Task (Fin n)} (h : T.acts = T'.acts) (s : State (Fin n)) :
    ∀ π : List (Action (Fin n)), T.Valid s π ↔ T'.Valid s π
  | [] => by simp [Task.Valid]
  | a :: t => by
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t) ↔
        (a ∈ T'.acts ∧ s.Sat a.pre ∧ T'.Valid (step s a) t)
      rw [h, valid_congr_acts h (step s a) t]

/-- **The general geodesic criterion, distance form.**  Take a shortest solving plan of `T`, an
action `a` enabled at position `i` of it, and any goal state `z`.  Then the distance from `a`'s
target to `z` is at least `L - i - 1` where `L = minLen T`. -/
theorem dist_ge_of_shortest (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    {i : ℕ} (hi : i ≤ π.length) {a : Action (Fin n)}
    (ha : a ∈ T.acts) (hpre : (run T.init (π.take i)).Sat a.pre)
    {z : State (Fin n)} (hz : ∀ l ∈ T.goal, z.Sat l)
    (hsol : (Increment.fullTask T.acts (step (run T.init (π.take i)) a) z).Solvable) :
    minLen T ≤ i + 1 + Increment.dist T.acts (step (run T.init (π.take i)) a) z := by
  obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsol
  obtain ⟨hvalid, hrunz⟩ := Increment.solves_fullTask_iff.1 hσ
  have hvalid' : T.Valid (step (run T.init (π.take i)) a) σ :=
    (valid_congr_acts (T := Increment.fullTask T.acts (step (run T.init (π.take i)) a) z) (T' := T)
      rfl _ σ).1 hvalid
  have hg : ∀ l ∈ T.goal, (run (step (run T.init (π.take i)) a) σ).Sat l := by
    rw [hrunz]; exact hz
  have h := minLen_le_of_step_plan T hπ i a σ hi ha hpre hvalid' hg
  rwa [hσlen] at h

/-! ### §5  The state sequence of an enumeration, indexed by natural numbers -/

/-- `k` reduced into `Fin (2^n)`: a canonical representative, so that indices carry no proofs. -/
def cyc (n : ℕ) (k : ℕ) : Fin (2 ^ n) := ⟨k % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The state at position `k` of an enumeration (index arithmetic reduced mod `2^n`). -/
def st (s : Fin (2 ^ n) → State (Fin n)) (k : ℕ) : State (Fin n) := s (cyc n k)

theorem st_of_lt (s : Fin (2 ^ n) → State (Fin n)) {k : ℕ} (h : k < 2 ^ n) :
    st s k = s ⟨k, h⟩ := by
  simp [st, cyc, Nat.mod_eq_of_lt h]

theorem st_zero (s : Fin (2 ^ n) → State (Fin n)) : st s 0 = s (zeroIdx n) := by
  simp [st, cyc, zeroIdx]

theorem st_top (s : Fin (2 ^ n) → State (Fin n)) : st s (2 ^ n - 1) = s (topIdx n) := by
  have h : 2 ^ n - 1 < 2 ^ n := by have := Nat.two_pow_pos n; omega
  rw [st_of_lt s h]
  exact enum_congr s h _

/-! ### §6  The construction: a geodesic Hamiltonian path with realising actions gives a task
with `minLen = 2^n - 1` -/

/-- **The path is realised**: consecutive states of the enumeration are joined by an action of `A`
that is applicable at the earlier state. -/
def Steps (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n)) : Prop :=
  ∀ k : ℕ, k + 1 < 2 ^ n → ∃ a ∈ A, (st s k).Sat a.pre ∧ step (st s k) a = st s (k + 1)

/-- The realised path is a solving plan of `fullTaskOf A s`. -/
theorem solvable_fullTaskOf (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hstep : Steps A s) : (fullTaskOf A s).Solvable := by
  have key : ∀ k : ℕ, k ≤ 2 ^ n - 1 → ∃ σ : List (Action (Fin n)), σ.length = k ∧
      (fullTaskOf A s).Valid (s (zeroIdx n)) σ ∧ run (s (zeroIdx n)) σ = st s k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], rfl, trivial, (st_zero s).symm⟩
    | succ k ih =>
        intro hk
        obtain ⟨σ, hlen, hval, hrun⟩ := ih (by omega)
        obtain ⟨a, ha, hpre, hstepa⟩ := hstep k (by omega)
        refine ⟨σ ++ [a], by simp [hlen], ?_, ?_⟩
        · rw [Bounds.valid_append]
          exact ⟨hval, ⟨ha, by rw [hrun]; exact hpre, trivial⟩⟩
        · rw [Bounds.run_append]
          show step (run (s (zeroIdx n)) σ) a = st s (k + 1)
          rw [hrun]
          exact hstepa
  obtain ⟨σ, -, hval, hrun⟩ := key (2 ^ n - 1) le_rfl
  have hgoal : ∀ l ∈ (fullTaskOf A s).goal, (run (fullTaskOf A s).init σ).Sat l := by
    rw [show (fullTaskOf A s).goal = Increment.fullGoal (s (topIdx n)) from rfl,
      show (fullTaskOf A s).init = s (zeroIdx n) from rfl,
      Increment.fullGoal_sat_iff, hrun, st_top]
  exact ⟨σ, hval, hgoal⟩

/-- **The upper half of the criterion**: a geodesic Hamiltonian path realises a plan of length
`2^n - 1`, so `minLen ≤ 2^n - 1`. -/
theorem minLen_fullTaskOf_le (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hstep : Steps A s) : minLen (fullTaskOf A s) ≤ 2 ^ n - 1 :=
  ClassMax.minLen_le_two_pow_sub_one _ (solvable_fullTaskOf A s hstep)

/-- **The lower half of the criterion**: if the enumeration is geodesic (no shortcut) then every
solving plan of `fullTaskOf A s` has at least `2^n - 1` steps. -/
theorem minLen_fullTaskOf_ge (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : NoShortcut A s)
    (hsol : (fullTaskOf A s).Solvable) : 2 ^ n - 1 ≤ minLen (fullTaskOf A s) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have h1 := rank_run_le A s hb hgeo (s (zeroIdx n)) π hπ.1
  have h2 : run (s (zeroIdx n)) π = s (topIdx n) := Increment.fullGoal_sat_iff.mp hπ.2
  rw [h2, rank_top, rank_init, hlen] at h1
  omega

/-- **THE CONSTRUCTION THEOREM.**  A bijective enumeration, a realising action for every step of
it, and the no-shortcut condition: then `fullTaskOf A s` (start `s 0`, total goal pinning `s`'s last
state, actions `A`) has shortest plan exactly `2^n - 1`. -/
theorem minLen_fullTaskOf_eq (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : NoShortcut A s) (hstep : Steps A s) :
    (fullTaskOf A s).Solvable ∧ minLen (fullTaskOf A s) = 2 ^ n - 1 := by
  have hsol := solvable_fullTaskOf A s hstep
  exact ⟨hsol, le_antisymm (minLen_fullTaskOf_le A s hstep)
    (minLen_fullTaskOf_ge A s hb hgeo hsol)⟩

/-! ### §7  The extraction: `minLen T = 2^n - 1` gives a geodesic Hamiltonian enumeration -/

/-- **THE EXTRACTION THEOREM.**  If `minLen T = 2^n - 1` then the `2^n` prefix states of a shortest
plan enumerate all states, the enumeration starts at `T.init`, every step of the plan joins
consecutive states, and **no edge of the task leaves position `i` for a position above `i + 1`**. -/
theorem exists_geodesicEnum_of_minLen_top (T : Task (Fin n)) (hsol : T.Solvable)
    (hmin : minLen T = 2 ^ n - 1) :
    ∃ s : Fin (2 ^ n) → State (Fin n), Function.Bijective s ∧ s (zeroIdx n) = T.init ∧
      NoShortcut T.acts s ∧ Steps T.acts s := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hlen' : π.length = 2 ^ n - 1 := by rw [hlen, hmin]
  let s : Fin (2 ^ n) → State (Fin n) := fun k => run T.init (π.take (k : ℕ))
  have htake_val : ∀ k : ℕ, T.Valid T.init (π.take k) := by
    intro k
    exact ((Bounds.valid_append T T.init (π.take k) (π.drop k)).1
      (by rw [List.take_append_drop]; exact hπ.1)).1
  have htake_drop : ∀ k : ℕ, T.Valid (run T.init (π.take k)) (π.drop k) := by
    intro k
    exact ((Bounds.valid_append T T.init (π.take k) (π.drop k)).1
      (by rw [List.take_append_drop]; exact hπ.1)).2
  -- injectivity of the prefix-state map
  have hinj : Function.Injective s := by
    intro k₁ k₂ heq
    have h1 : (k₁ : ℕ) ≤ π.length := by rw [hlen']; have := k₁.2; omega
    have h2 : (k₂ : ℕ) ≤ π.length := by rw [hlen']; have := k₂.2; omega
    rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with h | h | h
    · obtain ⟨σ, hσ, hσlen⟩ := Bounds.exists_shorter_of_run_eq T hπ h h2 heq
      have := minLen_le hσ
      omega
    · exact Fin.ext h
    · obtain ⟨σ, hσ, hσlen⟩ := Bounds.exists_shorter_of_run_eq T hπ h h1 heq.symm
      have := minLen_le hσ
      omega
  have hbij : Function.Bijective s := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  refine ⟨s, hbij, ?_, ?_, ?_⟩
  · show run T.init (π.take (0 : ℕ)) = T.init
    rfl
  · -- no-shortcut: an edge to position `> i + 1` would shorten the plan
    intro i a ha hpre
    obtain ⟨j, hj⟩ := hbij.2 (step (s i) a)
    refine ⟨j, hj, ?_⟩
    by_contra hcon
    have hji : (i : ℕ) + 1 < (j : ℕ) := by omega
    have hii : (i : ℕ) ≤ π.length := by rw [hlen']; have := i.2; omega
    have hjj : (j : ℕ) ≤ π.length := by rw [hlen']; have := j.2; omega
    have hsi : run T.init (π.take (i : ℕ)) = s i := rfl
    have hsj : run T.init (π.take (j : ℕ)) = s j := rfl
    have hstepa : step (s i) a = s j := hj.symm
    have hdrop : T.Valid (step (s i) a) (π.drop (j : ℕ)) := by
      rw [hstepa]; exact htake_drop _
    have hval : T.Valid T.init (π.take (i : ℕ) ++ a :: π.drop (j : ℕ)) := by
      refine (Bounds.valid_append T T.init (π.take (i : ℕ)) (a :: π.drop (j : ℕ))).2
        ⟨htake_val _, ha, ?_, hdrop⟩
      show (run T.init (π.take (i : ℕ))).Sat a.pre
      exact hpre
    have hgoal : ∀ l ∈ T.goal,
        (run (step (run T.init (π.take (i : ℕ))) a) (π.drop (j : ℕ))).Sat l := by
      have hrun : run (step (run T.init (π.take (i : ℕ))) a) (π.drop (j : ℕ))
          = run T.init π := by
        rw [hsi, hstepa, ← hsj, ← Bounds.run_append, List.take_append_drop]
      rw [hrun]
      exact hπ.2
    have hshort := minLen_le_of_step_plan T hπ (i : ℕ) a (π.drop (j : ℕ)) hii ha hpre
      (by rw [hsi]; exact hdrop) hgoal
    rw [List.length_drop, hlen'] at hshort
    omega
  · -- the plan realises the enumeration
    intro k hk
    have hklt : k < 2 ^ n := by omega
    have hklen : k < π.length := by omega
    have htake : π.take (k + 1) = π.take k ++ [π[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hklen, Option.toList_some]
    have hsplit : T.Valid T.init (π.take k ++ [π[k]]) := by
      rw [← htake]; exact htake_val (k + 1)
    obtain ⟨ha, hpre, -⟩ := ((Bounds.valid_append T T.init (π.take k) [π[k]]).1 hsplit).2
    refine ⟨π[k], ha, ?_, ?_⟩
    · rw [st_of_lt s hklt]; exact hpre
    · rw [st_of_lt s hklt, st_of_lt s (by omega)]
      show step (run T.init (π.take k)) π[k] = run T.init (π.take (k + 1))
      rw [htake, Bounds.run_append]
      rfl

/-! ### §8  The criterion as an equivalence, and consistency with `ClassMax` -/

/-- **THE `2^n - 1` CRITERION, as an `↔`.**  A geodesic Hamiltonian enumeration (bijective,
realised by the task's actions, no shortcut) exists exactly when some solvable task on `n`
variables has `minLen = 2^n - 1`.  `→` builds `fullTaskOf A s`, `←` extracts the enumeration from
a shortest plan. -/
theorem exists_minLen_top_iff :
    (∃ (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n)),
        Function.Bijective s ∧ Steps A s ∧ NoShortcut A s)
      ↔ ∃ T : Task (Fin n), T.Solvable ∧ minLen T = 2 ^ n - 1 := by
  constructor
  · rintro ⟨A, s, hb, hstep, hgeo⟩
    exact ⟨fullTaskOf A s, (minLen_fullTaskOf_eq A s hb hgeo hstep).1,
      (minLen_fullTaskOf_eq A s hb hgeo hstep).2⟩
  · rintro ⟨T, hsol, hmin⟩
    obtain ⟨s, hb, -, hgeo, hstep⟩ := exists_geodesicEnum_of_minLen_top T hsol hmin
    exact ⟨T.acts, s, hb, hstep, hgeo⟩

/-- A task with `minLen = 2^n - 1` is solvable (for `n = 0` the goal is necessarily empty). -/
theorem solvable_of_minLen_top {T : Task (Fin n)} (h : Witness.minLen T = 2 ^ n - 1) :
    T.Solvable := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    refine ⟨[], trivial, ?_⟩
    intro l _
    obtain ⟨v, _⟩ := l
    exact Fin.elim0 v
  · by_contra hcon
    rw [minLen_eq_zero_of_not_solvable hcon] at h
    have h2 : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hpos
      simpa using this
    omega

/-- From an extremal task (as certified by `ClassMax`) to a geodesic Hamiltonian enumeration. -/
theorem exists_geodesicEnum_of_minLen_top' (h : ∃ T : Task (Fin n), minLen T = 2 ^ n - 1) :
    ∃ (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n)),
      Function.Bijective s ∧ Steps A s ∧ NoShortcut A s := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨s, hb, -, hgeo, hstep⟩ := exists_geodesicEnum_of_minLen_top T (solvable_of_minLen_top hT) hT
  exact ⟨T.acts, s, hb, hstep, hgeo⟩

/-- **Consistency check: the criterion is satisfiable at `n = 4`.**  `ClassMax.classMax_four`'s
extremal 4-variable task (four variables, `minLen = 15 = 2^4 - 1`) yields a bijective enumeration of
all 16 states, realised by its actions, with no shortcut.  This is the machine-checked instance that
the criterion and the exhaustive search of addendum 282 agree on. -/
theorem exists_geodesicEnum_four :
    ∃ (A : Finset (Action (Fin 4))) (s : Fin (2 ^ 4) → State (Fin 4)),
      Function.Bijective s ∧ Steps A s ∧ NoShortcut A s := by
  apply exists_geodesicEnum_of_minLen_top'
  obtain ⟨T, hT⟩ := ClassMax.classMax_four.2
  exact ⟨T, by rw [hT]; norm_num⟩

/-- The same at `n = 3` (`minLen = 7`). -/
theorem exists_geodesicEnum_three :
    ∃ (A : Finset (Action (Fin 3))) (s : Fin (2 ^ 3) → State (Fin 3)),
      Function.Bijective s ∧ Steps A s ∧ NoShortcut A s := by
  apply exists_geodesicEnum_of_minLen_top'
  obtain ⟨T, hT⟩ := ClassMax.classMax_three.2
  exact ⟨T, by rw [hT]; norm_num⟩

/-- The same at `n = 2` (`minLen = 3`). -/
theorem exists_geodesicEnum_two :
    ∃ (A : Finset (Action (Fin 2))) (s : Fin (2 ^ 2) → State (Fin 2)),
      Function.Bijective s ∧ Steps A s ∧ NoShortcut A s := by
  apply exists_geodesicEnum_of_minLen_top'
  obtain ⟨T, hT⟩ := ClassMax.classMax_two.2
  exact ⟨T, by rw [hT]; norm_num⟩

/-! ### §9  The potential criterion for lower bounds, and the rank as its extremal case -/

/-- **The potential criterion for lower bounds.**  If `φ` vanishes on the goal and grows by at most
one along every action of the task, then every solving plan has length at least `φ T.init`.  This is
the abstract form of the backward-distance certificates (`length_lower_aux`) that the tree repeats
for each extremal task; §3's rank function is the instance that makes the `2^n - 1` criterion work. -/
theorem minLen_ge_of_potential (T : Task (Fin n)) (φ : State (Fin n) → ℕ)
    (hgoal : ∀ x : State (Fin n), (∀ l ∈ T.goal, x.Sat l) → φ x = 0)
    (hstep : ∀ (x : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → x.Sat a.pre →
      φ x ≤ 1 + φ (step x a))
    (hsol : T.Solvable) : φ T.init ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have key : ∀ (x : State (Fin n)) (π : List (Action (Fin n))), T.Valid x π →
      (∀ l ∈ T.goal, (run x π).Sat l) → φ x ≤ π.length := by
    intro x π
    induction π generalizing x with
    | nil =>
        intro _ hg
        rw [hgoal x hg]
        simp
    | cons a t ih =>
        intro hv hg
        obtain ⟨ha, hp, ht⟩ := hv
        have h1 : φ x ≤ 1 + φ (step x a) := hstep x a ha hp
        have h2 : φ (step x a) ≤ t.length := ih (step x a) ht hg
        simp only [List.length_cons]
        omega
  have h := key T.init π hπ.1 hπ.2
  rwa [hlen] at h

theorem rank_lt (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (x : State (Fin n)) : rank s hb x < 2 ^ n :=
  (posn s hb x).2

/-- The rank function gives a valid potential in the extremal case. -/
theorem rank_potential (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : NoShortcut A s) :
    ∀ (x : State (Fin n)) (a : Action (Fin n)), a ∈ A → x.Sat a.pre →
      2 ^ n - 1 - rank s hb x ≤ 1 + (2 ^ n - 1 - rank s hb (step x a)) := by
  intro x a ha hpre
  have h1 := rank_step_le A s hb hgeo ha hpre
  have h2 := rank_lt s hb x
  have h3 := rank_lt s hb (step x a)
  omega

/-- **Cross-check**: the potential criterion at `φ x = 2^n - 1 - rank x` re-proves the lower half
`minLen_fullTaskOf_ge` of the criterion (independently of the `rank_run_le` chain). -/
theorem minLen_fullTaskOf_ge_via_potential (A : Finset (Action (Fin n)))
    (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s) (hgeo : NoShortcut A s)
    (hsol : (fullTaskOf A s).Solvable) : 2 ^ n - 1 ≤ minLen (fullTaskOf A s) := by
  have hgoal : ∀ x : State (Fin n), (∀ l ∈ (fullTaskOf A s).goal, x.Sat l) →
      2 ^ n - 1 - rank s hb x = 0 := by
    intro x hx
    have e : (fullTaskOf A s).goal = Increment.fullGoal (s (topIdx n)) := rfl
    rw [e] at hx
    have hx' : x = s (topIdx n) := Increment.fullGoal_sat_iff.mp hx
    rw [hx', rank_top]
    omega
  have h := minLen_ge_of_potential (fullTaskOf A s) (fun x => 2 ^ n - 1 - rank s hb x) hgoal
    (rank_potential A s hb hgeo) hsol
  have e : (fullTaskOf A s).init = s (zeroIdx n) := rfl
  rw [e, rank_init] at h
  omega

/-! ### §10  The converse for a *partial* goal

`minLen_fullTaskOf_eq` uses the total goal pinning the last state.  The search does not need to:
any goal that the last state satisfies and no earlier state satisfies gives the same conclusion. -/

/-- The task attached to a goal `G`, an action set `A` and an enumeration: start at `s 0`. -/
def taskOf (G : Finset (Lit (Fin n))) (A : Finset (Action (Fin n)))
    (s : Fin (2 ^ n) → State (Fin n)) : Task (Fin n) :=
  { init := s (zeroIdx n), goal := G, acts := A }

/-- **THE CONSTRUCTION THEOREM, PARTIAL GOAL.**  A bijective enumeration, a realising action for
every step, the no-shortcut condition, and a goal `G` true at the last state and false at every
earlier one: then `minLen = 2^n - 1`.  The total goal of `minLen_fullTaskOf_eq` is the special case
`G = fullGoal (s (2^n - 1))`. -/
theorem minLen_taskOf_eq (G : Finset (Lit (Fin n))) (A : Finset (Action (Fin n)))
    (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s) (hgeo : NoShortcut A s)
    (hstep : Steps A s)
    (hlast : ∀ l ∈ G, (s (topIdx n)).Sat l)
    (hearly : ∀ i : Fin (2 ^ n), (i : ℕ) < 2 ^ n - 1 → ∃ l ∈ G, ¬ (s i).Sat l) :
    (taskOf G A s).Solvable ∧ Witness.minLen (taskOf G A s) = 2 ^ n - 1 := by
  have hsubset : G ⊆ Increment.fullGoal (s (topIdx n)) := by
    intro l hl
    obtain ⟨v, b⟩ := l
    have hv : s (topIdx n) v = b := hlast (⟨v, b⟩ : Lit (Fin n)) hl
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by rw [hv]⟩
  have hsol : (taskOf G A s).Solvable := by
    obtain ⟨σ, hσ⟩ := solvable_fullTaskOf A s hstep
    refine ⟨σ, ?_, ?_⟩
    · exact (valid_congr_acts (T := fullTaskOf A s) (T' := taskOf G A s) rfl _ σ).1 hσ.1
    · intro l hl
      exact hσ.2 l (hsubset hl)
  have hinit : (taskOf G A s).init = s (zeroIdx n) := rfl
  have hge : 2 ^ n - 1 ≤ Witness.minLen (taskOf G A s) := by
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
    have hval : (fullTaskOf A s).Valid (s (zeroIdx n)) π :=
      (valid_congr_acts (T := taskOf G A s) (T' := fullTaskOf A s) rfl _ π).1 (by rw [← hinit]; exact hπ.1)
    have hrf := rank_run_le A s hb hgeo (s (zeroIdx n)) π hval
    have hgoalπ : ∀ l ∈ G, (run (s (zeroIdx n)) π).Sat l := by
      rw [← hinit]; exact hπ.2
    have hrank : rank s hb (run (s (zeroIdx n)) π) = 2 ^ n - 1 := by
      by_contra hne
      have hlt : rank s hb (run (s (zeroIdx n)) π) < 2 ^ n - 1 := by
        have := rank_lt s hb (run (s (zeroIdx n)) π); omega
      obtain ⟨l, hlG, hnl⟩ := hearly (posn s hb (run (s (zeroIdx n)) π)) hlt
      apply hnl
      rw [posn_spec s hb (run (s (zeroIdx n)) π)]
      exact hgoalπ l hlG
    rw [hrank, rank_init, hlen] at hrf
    omega
  exact ⟨hsol, le_antisymm (ClassMax.minLen_le_two_pow_sub_one _ hsol) hge⟩

/-! ### §11  The interface for an exhaustive search -/

/-- **The interface an exhaustive search has to meet.**  If no bijective enumeration of the `2^n`
states admits both realising actions and the no-shortcut condition, then **no** task on `n`
variables has `minLen = 2^n - 1`.  Nothing else is needed on the Lean side: the searches of
HANDOFF §48 addendum 282 (`n = 5`: 703 646 nodes, `n = 6`: 11 518 417 nodes, both IMPOSSIBLE) are a
refutation of the `2^n - 1` attainment at those `n` as soon as they are checked against the
predicate `Function.Bijective s ∧ Steps A s ∧ NoShortcut A s`. -/
theorem minLen_ne_top_of_no_geodesicEnum
    (h : ∀ (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n)),
      Function.Bijective s → Steps A s → ¬ NoShortcut A s) :
    ∀ T : Task (Fin n), Witness.minLen T ≠ 2 ^ n - 1 := by
  intro T hT
  obtain ⟨s, hb, -, hgeo, hstep⟩ := exists_geodesicEnum_of_minLen_top T (solvable_of_minLen_top hT) hT
  exact h T.acts s hb hstep hgeo

/-! ### §12  The *finite* search datum of addendum 282, and its two interface theorems

`minLen_ne_top_of_no_geodesicEnum` quantifies over all action sets `A`, which is not something a
search can enumerate.  The two theorems below replace `A` by the actions actually used on the path,
so that the search space is exactly "a Hamiltonian path of the `2^n` states plus one action per
step": this is literally what `ham.c` enumerates. -/

/-- **The path datum**: `a k` realises the step from `s k` to `s (k+1)`. -/
def HamPath (s : Fin (2 ^ n) → State (Fin n)) (a : Fin (2 ^ n - 1) → Action (Fin n)) : Prop :=
  ∀ k : Fin (2 ^ n - 1),
    (s ⟨(k : ℕ), by omega⟩).Sat (a k).pre ∧
      step (s ⟨(k : ℕ), by omega⟩) (a k) = s ⟨(k : ℕ) + 1, by omega⟩

/-- **No used action is a shortcut**: at every state of the path, every action used anywhere on the
path leads to a position `≤ i + 1`.  (Quantifying over the used actions only is what makes the
search finite; by `noShortcut_of_datum` it is the same condition as `NoShortcut` on the image.) -/
def NoShortcutDatum (s : Fin (2 ^ n) → State (Fin n)) (a : Fin (2 ^ n - 1) → Action (Fin n)) : Prop :=
  ∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ n - 1)), (s i).Sat (a k).pre →
    ∃ j : Fin (2 ^ n), s j = step (s i) (a k) ∧ (j : ℕ) ≤ (i : ℕ) + 1

theorem steps_of_hamPath (s : Fin (2 ^ n) → State (Fin n)) (a : Fin (2 ^ n - 1) → Action (Fin n))
    (hp : HamPath s a) : Steps (Finset.univ.image a) s := by
  intro k hk
  have hk' : k < 2 ^ n - 1 := by omega
  obtain ⟨hpre, hstep⟩ := hp ⟨k, hk'⟩
  refine ⟨a ⟨k, hk'⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
  · rw [st_of_lt s (by omega)]; exact hpre
  · rw [st_of_lt s (by omega), st_of_lt s (by omega)]; exact hstep

theorem noShortcut_of_datum (s : Fin (2 ^ n) → State (Fin n))
    (a : Fin (2 ^ n - 1) → Action (Fin n)) (h : NoShortcutDatum s a) :
    NoShortcut (Finset.univ.image a) s := by
  intro i act hact hpre
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hact
  exact h i k hpre

/-- **SOUNDNESS of the finite datum.**  A bijective path with realising actions and no shortcut
among the used actions gives a task whose shortest plan is exactly `2^n - 1`.  Nothing else is
needed: the task is `fullTaskOf (image a) s`. -/
theorem minLen_fullTaskOf_image_eq (s : Fin (2 ^ n) → State (Fin n))
    (a : Fin (2 ^ n - 1) → Action (Fin n)) (hb : Function.Bijective s) (hp : HamPath s a)
    (hns : NoShortcutDatum s a) :
    (fullTaskOf (Finset.univ.image a) s).Solvable ∧
      Witness.minLen (fullTaskOf (Finset.univ.image a) s) = 2 ^ n - 1 :=
  minLen_fullTaskOf_eq _ s hb (noShortcut_of_datum s a hns) (steps_of_hamPath s a hp)

/-- **THE FINITE DATUM EXTRACTED FROM AN EXTREMAL TASK.**  A task with `minLen = 2^n - 1` produces
a bijective Hamiltonian path plus one action per step, such that no *used* action is a shortcut.
This is the datum a search enumerates. -/
theorem exists_geodesicDatum_of_minLen_top {T : Task (Fin n)} (hT : Witness.minLen T = 2 ^ n - 1) :
    ∃ (s : Fin (2 ^ n) → State (Fin n)) (a : Fin (2 ^ n - 1) → Action (Fin n)),
      Function.Bijective s ∧ s (zeroIdx n) = T.init ∧ HamPath s a ∧ NoShortcutDatum s a := by
  obtain ⟨s, hb, h0, hgeo, hstep⟩ :=
    exists_geodesicEnum_of_minLen_top T (solvable_of_minLen_top hT) hT
  have hex : ∀ k : Fin (2 ^ n - 1), ∃ act ∈ T.acts,
      (s ⟨(k : ℕ), by omega⟩).Sat act.pre ∧
        step (s ⟨(k : ℕ), by omega⟩) act = s ⟨(k : ℕ) + 1, by omega⟩ := by
    intro k
    have hk : (k : ℕ) < 2 ^ n := by have := k.2; omega
    have hk1 : (k : ℕ) + 1 < 2 ^ n := by have := k.2; omega
    obtain ⟨act, ha, hpre, hst⟩ := hstep (k : ℕ) hk1
    have e1 : st s (k : ℕ) = s ⟨(k : ℕ), hk⟩ := st_of_lt s hk
    have e2 : st s ((k : ℕ) + 1) = s ⟨(k : ℕ) + 1, hk1⟩ := st_of_lt s hk1
    rw [e1] at hpre
    rw [e1, e2] at hst
    exact ⟨act, ha, hpre, hst⟩
  let a : Fin (2 ^ n - 1) → Action (Fin n) := fun k => Classical.choose (hex k)
  have ha : ∀ k, a k ∈ T.acts := fun k => (Classical.choose_spec (hex k)).1
  have hp : HamPath s a := by
    intro k
    exact ⟨(Classical.choose_spec (hex k)).2.1, (Classical.choose_spec (hex k)).2.2⟩
  have hns : NoShortcutDatum s a := by
    intro i k hpre
    exact hgeo i (a k) (ha k) hpre
  exact ⟨s, a, hb, h0, hp, hns⟩

/-- **COMPLETENESS of the finite datum.**  If no bijective path with realising actions has all its
used actions shortcut-free, then **no** task on `n` variables has `minLen = 2^n - 1`.  The search
space here is finite and is exactly the one enumerated by `ham.c`: a Hamiltonian path of the
`2^n` states, one action per step, and a check of each used action at each state. -/
theorem minLen_ne_top_of_no_geodesicDatum
    (h : ∀ (s : Fin (2 ^ n) → State (Fin n)) (a : Fin (2 ^ n - 1) → Action (Fin n)),
      Function.Bijective s → HamPath s a → ¬ NoShortcutDatum s a) :
    ∀ T : Task (Fin n), Witness.minLen T ≠ 2 ^ n - 1 := by
  intro T hT
  obtain ⟨s, a, hb, -, hp, hns⟩ := exists_geodesicDatum_of_minLen_top hT
  exact h s a hb hp hns

/-- **THE SEARCH SPACE OF ADDENDUM 282 EXACTLY.**  The search of `ham.c` only enumerates paths that
start at `0^n` (legitimate by `exists_gauge_init_false`).  If no such path has all its used
actions shortcut-free, no task on `n` variables has `minLen = 2^n - 1`. -/
theorem minLen_ne_top_of_no_geodesicDatum_zero
    (h : ∀ (s : Fin (2 ^ n) → State (Fin n)) (a : Fin (2 ^ n - 1) → Action (Fin n)),
      s (zeroIdx n) = (fun _ => false) → Function.Bijective s → HamPath s a →
        ¬ NoShortcutDatum s a) :
    ∀ T : Task (Fin n), Witness.minLen T ≠ 2 ^ n - 1 := by
  intro T hT
  obtain ⟨T', hinit, hmin, -⟩ := exists_gauge_init_false T
  have hT' : Witness.minLen T' = 2 ^ n - 1 := by rw [hmin]; exact hT
  obtain ⟨s, a, hb, h0, hp, hns⟩ := exists_geodesicDatum_of_minLen_top hT'
  exact h s a (by rw [h0, hinit]) hb hp hns

end HamCrit
end Strips11

/-! ### Axiom audit (in the file, per the standing rule) -/

#print axioms Strips11.HamCrit.minLen_fullTaskOf_eq
#print axioms Strips11.HamCrit.exists_geodesicEnum_of_minLen_top
#print axioms Strips11.HamCrit.exists_minLen_top_iff
#print axioms Strips11.HamCrit.minLen_taskOf_eq
#print axioms Strips11.HamCrit.minLen_ne_top_of_no_geodesicEnum
#print axioms Strips11.HamCrit.minLen_ge_of_potential
#print axioms Strips11.HamCrit.dist_ge_of_shortest
