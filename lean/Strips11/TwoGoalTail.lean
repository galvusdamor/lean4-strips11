/-
  THE REDUCTION: Tail n = (init all-ones, gateT's goal, T n's actions); minLen_T_eq : minLen (T n) = n + minLen (Tail n); law_iff / tri_le_tail_iff : minLen (T n) = n(n+1)/2 <-> n(n-1)/2 <= minLen (Tail n). So the two-goal law is ONE inequality about ONE explicitly defined family. Plus zeros_chain -> minLen_T_ge : n + n/2 - 1 <= minLen (T n). OBSTRUCTION recorded: the 0-side has a provenance anchor (seedDn) but the 1-side has none (start is all ones), so NO one-sided transport/count argument exceeds O(n); the quadratic content is the zero/refill alternation (smw851iw0 m9).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE TWO-GOAL TARGET IS ONE DISTANCE, AS A THEOREM** (swarm smw851iw0, member m9).

  The record (addendum 190) states in prose that every solving plan of `TwoGoalAll.T n` costs
  `n + d(1^n, goal)`, and that the two-goal law is equivalent to `d(1^n, goal) >= tri(n-1)`.
  This file makes both statements theorems, by introducing the tail task explicitly:

      Tail hn : init = all-ones, goal = the same two literals, acts = (T hn).acts

  Main results.
    minLen_T_eq        : minLen (T hn) = n + minLen (Tail hn)
    minLen_Tail_le     : minLen (Tail hn) <= n*(n-1)/2          (the explicit plan)
    law_iff            : minLen (T hn) = n(n+1)/2  <->  minLen (Tail hn) = n(n-1)/2
    tri_le_tail_iff    : minLen (T hn) = n(n+1)/2  <->  n(n-1)/2 <= minLen (Tail hn)
    minLen_Tail_ge     : n/2 - 1 <= minLen (Tail hn)            (new, zero-chain invariant)
    minLen_T_ge        : n + n/2 - 1 <= minLen (T hn)           (new, beats the recorded n+1)

  The zero-chain invariant (`zeros_chain`) is the quantitative new lower bound: starting from
  all-ones the only way a `0` is ever created is `seedDn` at position `n-2`, and every later `0`
  is copied from a position at most one step further down (`dn`), or from a low `0` that is itself
  bounded (`jumpDn`, whose side condition `n-2 <= 2*eff` makes the bound improve), so after `k`
  steps every `0` sits at a position `>= n-2-k`.  A goal state has a `0` at `n/2-1`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Barrier
import Strips11.TwoGoalCount

set_option maxHeartbeats 1000000

namespace Strips11
namespace M9

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M6Count
open Strips11.M4B

variable {n : ℕ}

/-! ### Components of the two tasks -/

@[simp] theorem T_init (hn : 2 ≤ n) : (T hn).init = fun _ => false := rfl
@[simp] theorem T_goal (hn : 2 ≤ n) : (T hn).goal = goalF hn := rfl
@[simp] theorem T_acts (hn : 2 ≤ n) : (T hn).acts = (plan hn).toFinset := rfl

/-- The two-goal family started at the all-ones state: same goal, same actions.  `minLen` of this
task is the distance `d (1^n, goal)` of the record. -/
def Tail (hn : 2 ≤ n) : Task (Fin n) :=
  { init := fun _ => true, goal := goalF hn, acts := (T hn).acts }

@[simp] theorem Tail_init (hn : 2 ≤ n) : (Tail hn).init = fun _ => true := rfl
@[simp] theorem Tail_goal (hn : 2 ≤ n) : (Tail hn).goal = goalF hn := rfl
@[simp] theorem Tail_acts (hn : 2 ≤ n) : (Tail hn).acts = (T hn).acts := rfl

theorem goal_mem_tail (hn : 2 ≤ n) :
    (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (Tail hn).goal := by
  simp [goalF]

theorem st0_all_ones : St (n := n) 0 (fun _ => true) := by
  intro i
  exact ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩

/-! ### The explicit tail plan -/

/-- The tail plan: round `0`'s zero sweep followed by the shrinking rounds `1 .. (n-1)/2`. -/
def tailPlan (hn : 2 ≤ n) : List (Action (Fin n)) :=
  roundB0 hn ++ stages hn ((n - 1) / 2) (by omega)

theorem tailPlan_run (hn : 2 ≤ n) :
    ValidP (fun _ => true) (tailPlan hn) ∧
      St (n / 2) (run (fun _ => true) (tailPlan hn)) := by
  obtain ⟨hv1, hs1⟩ := roundB0_run hn (fun _ => true) (st0_all_ones (n := n))
  obtain ⟨hv2, hs2⟩ := stages_run hn ((n - 1) / 2) (by omega) _ hs1
  refine ⟨?_, ?_⟩
  · show ValidP (fun _ => true) (roundB0 hn ++ stages hn ((n - 1) / 2) (by omega))
    rw [validP_append]
    exact ⟨hv1, hv2⟩
  · show St (n / 2) (run (fun _ => true) (roundB0 hn ++ stages hn ((n - 1) / 2) (by omega)))
    rw [run_append']
    rw [show n - 1 - (n - 1) / 2 = n / 2 from by omega] at hs2
    exact hs2

theorem mem_tailPlan_acts (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ tailPlan hn) :
    a ∈ (T hn).acts := by
  have hmem : a ∈ plan hn := by
    show a ∈ (roundA0 hn ++ roundB0 hn) ++ stages hn ((n - 1) / 2) (by omega)
    rw [List.append_assoc]
    exact List.mem_append_right _ (by simpa only [tailPlan] using ha)
  exact List.mem_toFinset.mpr hmem

theorem mem_roundA0_acts (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ roundA0 hn) :
    a ∈ (T hn).acts :=
  List.mem_toFinset.mpr (by
    show a ∈ (roundA0 hn ++ roundB0 hn) ++ stages hn ((n - 1) / 2) (by omega)
    exact List.mem_append_left _ (List.mem_append_left _ ha))

/-- The explicit plan solves the tail task. -/
theorem tail_solves (hn : 2 ≤ n) : (Tail hn).Solves (tailPlan hn) := by
  obtain ⟨hv, hs⟩ := tailPlan_run hn
  refine ⟨task_valid_of_validP (fun a ha => mem_tailPlan_acts hn ha) hv, ?_⟩
  intro l hl
  have hl' : l = (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∨
      l = ⟨⟨n / 2, by omega⟩, true⟩ := by
    have h := hl
    simp only [Tail_goal, goalF, Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  rcases hl' with h | h
  · rw [h]
    exact St.false_of_lt hs (by show (⟨n / 2 - 1, by omega⟩ : Fin n).val < n / 2; simp; omega)
  · rw [h]
    exact St.true_of_le hs (by show n / 2 ≤ (⟨n / 2, by omega⟩ : Fin n).val; simp)

theorem tail_solvable (hn : 2 ≤ n) : (Tail hn).Solvable := ⟨tailPlan hn, tail_solves hn⟩

/-! ### The length of the tail plan -/

theorem tail_double_len (hn : 2 ≤ n) : 2 * (tailPlan hn).length = n * (n - 1) := by
  have hA : (roundA0 hn).length = n := length_roundA0 hn
  have hlen : (plan hn).length = (roundA0 hn).length + (tailPlan hn).length := by
    show ((roundA0 hn ++ roundB0 hn) ++ stages hn ((n - 1) / 2) (by omega)).length
      = (roundA0 hn).length
        + (roundB0 hn ++ stages hn ((n - 1) / 2) (by omega)).length
    simp only [List.length_append]
    omega
  have h2 := plan_length_two (n := n) hn
  have hkey : n * (n + 1) = n * (n - 1) + 2 * n := by
    rw [show n + 1 = (n - 1) + 2 by omega, Nat.mul_add, Nat.mul_comm n 2]
  omega

theorem tail_len (hn : 2 ≤ n) : (tailPlan hn).length = n * (n - 1) / 2 := by
  have := tail_double_len hn
  omega

theorem minLen_Tail_le (hn : 2 ≤ n) : minLen (Tail hn) ≤ n * (n - 1) / 2 := by
  have h := minLen_le (tail_solves hn)
  rw [tail_len hn] at h
  exact h

/-! ### Concatenation helpers -/

theorem task_valid_append {T : Task (Fin n)} :
    ∀ {π₁ π₂ : List (Action (Fin n))} {s : State (Fin n)},
      T.Valid s (π₁ ++ π₂) → T.Valid s π₁ ∧ T.Valid (run s π₁) π₂
  | [], _, _, h => ⟨trivial, h⟩
  | a :: t, π₂, s, h => by
      obtain ⟨ha, hsat, hv⟩ := h
      obtain ⟨h1, h2⟩ := task_valid_append (T := T) (π₁ := t) (π₂ := π₂) (s := step s a) hv
      exact ⟨⟨ha, hsat, h1⟩, h2⟩

theorem task_valid_append_intro {T : Task (Fin n)} :
    ∀ {π₁ π₂ : List (Action (Fin n))} {s : State (Fin n)},
      T.Valid s π₁ → T.Valid (run s π₁) π₂ → T.Valid s (π₁ ++ π₂)
  | [], _, _, h1, h2 => h2
  | a :: t, π₂, s, h1, h2 => by
      obtain ⟨ha, hsat, hv⟩ := h1
      exact ⟨ha, hsat, task_valid_append_intro (T := T) (π₁ := t) (π₂ := π₂)
        (s := step s a) hv h2⟩

/-- `Task.Valid` depends on the task only through its action set. -/
theorem valid_acts {T T' : Task (Fin n)} (h : T.acts = T'.acts) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → T'.Valid s π
  | _, [], h => h
  | s, a :: t, h => by
      obtain ⟨ha, hsat, hv⟩ := h
      exact ⟨by rw [← h]; exact ha, hsat, valid_acts (h := h) hv⟩

/-- Transfer a solved task across an equality of action sets and goal sets. -/
theorem solves_congr {T T' : Task (Fin n)} (ha : T.acts = T'.acts) (hg : T.goal = T'.goal)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hsi : T'.init = s)
    (hv : T.Valid s π) (hgl : ∀ l ∈ T.goal, (run s π).Sat l) : T'.Solves π := by
  refine ⟨?_, ?_⟩
  · rw [hsi]; exact valid_acts ha hv
  · intro l hl
    rw [hsi]
    exact hgl l (by rw [hg]; exact hl)

/-! ### A plan reaching the all-ones state splits against the tail task -/

theorem tail_of_solves (hn : 2 ≤ n) {π₁ π₂ : List (Action (Fin n))}
    (hπ : (T hn).Solves (π₁ ++ π₂))
    (hone : ∀ i : Fin n, run (fun _ => false) π₁ i = true) : (Tail hn).Solves π₂ := by
  obtain ⟨hv, hg⟩ := hπ
  obtain ⟨_, hv2⟩ := task_valid_append (T := T hn) hv
  have hinit : run (fun (_ : Fin n) => false) π₁ = (fun _ => true) := funext hone
  have hv2' : (T hn).Valid (run (fun (_ : Fin n) => false) π₁) π₂ := hv2
  rw [hinit] at hv2'
  have hgoal : ∀ l ∈ (T hn).goal, (run (fun _ => true) π₂).Sat l := by
    intro l hl
    have h2 := hg l hl
    rw [show (T hn).init = (fun (_ : Fin n) => false) from rfl] at h2
    rw [run_append', hinit] at h2
    exact h2
  exact solves_congr (T := T hn) (T' := Tail hn) (by rfl) (by rfl) (by rfl) hv2' hgoal

/-! ### The decomposition `minLen (T n) = n + minLen (Tail n)` -/

theorem minLen_T_eq (hn : 2 ≤ n) : minLen (T hn) = n + minLen (Tail hn) := by
  apply le_antisymm
  · -- upper bound: the first `n` steps of the plan, then a shortest tail plan
    obtain ⟨σ, hσ, hlen⟩ := minLen_spec (tail_solvable hn)
    obtain ⟨hvA, hsA⟩ := roundA0_run hn (fun (_ : Fin n) => false) (init_St hn)
    have hinit : run (fun (_ : Fin n) => false) (roundA0 hn) = (fun _ => true) := by
      funext i
      exact St.true_of_le hsA (Nat.zero_le _)
    have hvA' : (T hn).Valid (fun (_ : Fin n) => false) (roundA0 hn) :=
      task_valid_of_validP (fun a ha => mem_roundA0_acts hn ha) hvA
    have hv2 : (T hn).Valid (run (fun (_ : Fin n) => false) (roundA0 hn)) σ := by
      rw [hinit]
      have hs1 : (Tail hn).Valid (fun (_ : Fin n) => true) σ := hσ.1
      exact valid_acts (T := Tail hn) (T' := T hn) (by rfl) hs1
    have hvalid : (T hn).Valid (fun (_ : Fin n) => false) (roundA0 hn ++ σ) :=
      task_valid_append_intro hvA' hv2
    have hgoal : ∀ l ∈ (T hn).goal, (run (fun (_ : Fin n) => false) (roundA0 hn ++ σ)).Sat l := by
      intro l hl
      rw [run_append', hinit]
      exact hσ.2 l hl
    have hle := minLen_le ⟨hvalid, hgoal⟩
    have hlen2 : (roundA0 hn ++ σ).length = n + minLen (Tail hn) := by
      rw [List.length_append, length_roundA0, hlen]
    have hfin : minLen (T hn) ≤ n + minLen (Tail hn) := by
      rw [hlen2] at hle
      exact hle
    exact hfin
  · -- lower bound: every solving plan passes through all-ones
    obtain ⟨π, hπ, hlen⟩ := minLen_spec (plan_solves_all hn)
    obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones hn hπ
    have hv1 : (T hn).Valid (fun (_ : Fin n) => false) π₁ :=
      (task_valid_append (T := T hn) (by rw [← heq]; exact hπ.1)).1
    have hones : ∀ i : Fin n, 1 ≤ ones π₁ i :=
      fun i => ones_pos_of_run_true hn π₁ (fun _ => false) i hv1 rfl (hone i)
    have hsum : n ≤ ∑ i : Fin n, ones π₁ i := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, ones π₁ i := Finset.sum_le_sum (fun i _ => hones i)
    have hle : ∑ i : Fin n, ones π₁ i ≤ π₁.length := by
      calc ∑ i : Fin n, ones π₁ i
          ≤ ∑ i : Fin n, (ones π₁ i + zeros π₁ i) :=
            Finset.sum_le_sum (fun i _ => Nat.le_add_right _ _)
        _ = π₁.length := sum_counts π₁
    have h2 : minLen (Tail hn) ≤ π₂.length :=
      minLen_le (tail_of_solves hn (by rw [← heq]; exact hπ) hone)
    have hlen' : π.length = π₁.length + π₂.length := by
      rw [heq, List.length_append]
    omega

/-! ### The law as an equivalence -/

theorem tri_split {n : ℕ} (hn : 1 ≤ n) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have hkey : n * (n + 1) = n * (n - 1) + 2 * n := by
    rw [show n + 1 = (n - 1) + 2 by omega, Nat.mul_add, Nat.mul_comm n 2]
  omega

theorem law_iff (hn : 2 ≤ n) :
    minLen (T hn) = n * (n + 1) / 2 ↔ minLen (Tail hn) = n * (n - 1) / 2 := by
  have h := minLen_T_eq hn
  have hsplit := tri_split (n := n) (by omega)
  constructor <;> intro hh <;> omega

/-- The target of the programme, in tail form: it is exactly the missing lower bound. -/
theorem tri_le_tail_iff (hn : 2 ≤ n) :
    minLen (T hn) = n * (n + 1) / 2 ↔ n * (n - 1) / 2 ≤ minLen (Tail hn) := by
  rw [law_iff hn]
  constructor
  · intro h; rw [h]
  · intro h
    have := minLen_Tail_le hn
    omega


/-! ### The zero-chain invariant: a new lower bound for the tail -/

/-- **One step moves every `0` at most one position down.**  The only actions that create a `0` are
`seedDn` (which creates it at `n-2`), the `dn` copies (`x i = 0 ↦ x (i-1) := 0`, one step down) and
the `jumpDn` copies, whose side condition `n - 2 ≤ 2 * eff` makes the target no lower than the
source. -/
theorem step_zero_bound {B : ℕ} {s : State (Fin n)} {a : Action (Fin n)}
    (hsh : Shaped2 a) (hB : B ≤ n - 1) (hsat : s a.pre.var = a.pre.val)
    (hs : ∀ i : Fin n, s i = false → B ≤ i.val) :
    ∀ i : Fin n, step s a i = false → B - 1 ≤ i.val := by
  intro i hi
  by_cases hvar : i = a.eff.var
  · subst hvar
    have hfalse : a.eff.val = false := by
      rcases hb : a.eff.val with _ | _
      · rfl
      · exfalso
        have hstep : step s a a.eff.var = true := by
          rw [step_of_eq s a rfl]
          exact hb
        rw [hstep] at hi
        exact Bool.noConfusion hi
    rcases hsh with ⟨e1, p1, q1, v1⟩ | ⟨e2, p2, q2, v2⟩ | ⟨p3, q3, v3⟩ | ⟨p4, q4, v4⟩
      | ⟨p5, q5, v5, w5⟩ | ⟨p6, q6, v6, w6⟩
    · rw [q1] at hfalse; exact Bool.noConfusion hfalse
    · rw [v2]; omega
    · rw [q3] at hfalse; exact Bool.noConfusion hfalse
    · have hzero : s a.pre.var = false := by rw [hsat, p4]
      have hb := hs a.pre.var hzero
      omega
    · rw [q5] at hfalse; exact Bool.noConfusion hfalse
    · have hzero : s a.pre.var = false := by rw [hsat, p6]
      have hb := hs a.pre.var hzero
      omega
  · rw [step_of_ne s a hvar] at hi
    have hb := hs i hi
    omega

/-- **The zero-chain invariant.**  Starting from a state whose zeros all sit at positions `≥ B`, after
`k` steps of a valid plan every zero sits at a position `p` with `B ≤ p + k`. -/
theorem zeros_chain (hn : 2 ≤ n) (π : List (Action (Fin n))) (s : State (Fin n)) (B : ℕ)
    (hB : B ≤ n - 1) (hv : (T hn).Valid s π) (hs : ∀ i : Fin n, s i = false → B ≤ i.val) :
    ∀ i : Fin n, run s π i = false → B ≤ i.val + π.length := by
  induction π generalizing s B with
  | nil =>
      intro i hi
      simpa using hs i hi
  | cons a t ih =>
      intro i hi
      obtain ⟨ha, hsat, hv'⟩ := hv
      have hsh := shaped2_of_mem_acts hn ha
      have hB' : B - 1 ≤ n - 1 := by omega
      have hs' : ∀ i : Fin n, step s a i = false → B - 1 ≤ i.val :=
        step_zero_bound hsh hB hsat hs
      have hrec := ih (step s a) (B - 1) hB' hv' hs' i hi
      simp only [List.length_cons]
      omega

/-- **New lower bound for the tail distance**: the goal needs a `0` at position `n/2 - 1`, and the
zero chain starts at position `n - 2`. -/
theorem minLen_Tail_ge (hn : 2 ≤ n) : n / 2 - 1 ≤ minLen (Tail hn) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (tail_solvable hn)
  obtain ⟨hv, hg⟩ := hπ
  have hv' : (T hn).Valid (fun (_ : Fin n) => true) π :=
    valid_acts (T := Tail hn) (T' := T hn) (by rfl) hv
  have hzero : run (fun (_ : Fin n) => true) π ⟨n / 2 - 1, by omega⟩ = false := by
    have h := hg _ (goal_mem_tail hn)
    simpa [State.Sat, Tail_init] using h
  have hnone : ∀ i : Fin n, (fun (_ : Fin n) => true) i = false → n - 2 ≤ i.val :=
    fun i hi => absurd hi (by simp)
  have hchain := zeros_chain hn π (fun (_ : Fin n) => true) (n - 2) (by omega) hv' hnone
    ⟨n / 2 - 1, by omega⟩ hzero
  have hbval : (⟨n / 2 - 1, by omega⟩ : Fin n).val = n / 2 - 1 := rfl
  rw [hbval, hlen] at hchain
  omega

/-- **NEW: the recorded lower bound `n + 1 <= minLen (T n)` improves to `n + n/2 - 1`.** -/
theorem minLen_T_ge (hn : 2 ≤ n) : n + n / 2 - 1 ≤ minLen (T hn) := by
  have h := minLen_T_eq hn
  have h2 := minLen_Tail_ge hn
  omega


/-- **The improved two-sided window** (the recorded one is `n/2+1 <= minLen (T hn) <= tri hn`,
superseded on the left by `Barrier`'s `n` and here by `n + n/2 - 1`). -/
theorem window2 (hn : 2 ≤ n) :
    n + n / 2 - 1 ≤ minLen (T hn) ∧ minLen (T hn) ≤ n * (n + 1) / 2 :=
  ⟨minLen_T_ge hn, minLen_le_tri hn⟩

#print axioms Strips11.M9.minLen_T_eq
#print axioms Strips11.M9.law_iff
#print axioms Strips11.M9.tri_le_tail_iff
#print axioms Strips11.M9.minLen_Tail_le
#print axioms Strips11.M9.minLen_Tail_ge
#print axioms Strips11.M9.minLen_T_ge
#print axioms Strips11.M9.zeros_chain
#print axioms Strips11.M9.window2

end M9
end Strips11
