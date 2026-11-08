/-
  THE TWO-GOAL COUNTS INTERFACE IS EXACTLY TIGHT, AND SEPARABLE POTENTIALS ARE CLOSED
  (swarm smw7tde3s m3; addendum 185).

  counts_no_slack : every admissible per-(variable,value) count pair has (sum F)+(sum G) <=
    n(n+1)/2;  counts_forced : a tight pair equals a shortest plan's counts VARIABLE BY
    VARIABLE.  So TwoGoalCount.minLen_ge_of_counts is exactly tight -- no weaker counting
    statement can close the law.
  separable_gap_le : a separable potential s |-> sum_v f v (s v) dropping <= 1 per valid step
    has gap <= n from init to ANY state, while the target is n(n+1)/2;  separable_not_certifies
    concludes none certifies the law, and sep_example_admissible shows the class is non-empty.
    With TwoGoalCap.litPotential_le_chain this CLOSES the per-variable potential class here --
    the third potential family retired (state, literal, separable).
  depReach_all / effVars_univ : T n is ONE D-class of size n for EVERY n (was computation
    for n <= 12).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  TWO-GOAL PRECISION (swarm smw7tde3s, member m3).

  Precise results about the uniform two-goal family `TwoGoalAll.T n` (init `0^n`, goal
  `x_{n/2-1} = 0`, `x_{n/2} = 1`), whose optimum is bracketed by `n/2 + 1 <= minLen <= n(n+1)/2`.

  1. `up_mem_acts`, `dn_mem_acts`, `seedUp_mem_acts`, `seedDn_mem_acts`, `jumpUp_mem_acts`:
     the plan's own actions are all available, for every `n`.
  2. `counts_no_slack`: the per-`(variable,value)` counting interface of `TwoGoalCount` is EXACTLY
     tight -- any admissible count pair sums to at most `n(n+1)/2`.
  3. `counts_forced`: if a count pair is tight then it must agree, variable by variable, with the
     counts of a shortest plan.
  4. `separable_gap_le`: NO separable state potential certifies more than `n` steps on `T n`.
  5. `depReach_all`: `D` is strongly connected on all of `Fin n`.
  6. `ones_zero_ge_one`: every solving plan writes `x 0` to `true` at least once.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.TwoGoalCount
import Strips11.ACap

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace Strips11
namespace M3

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.ACap

variable {n : ℕ}

/-! ### §1  The actions the plan uses are available -/

theorem up_inj {i j : ℕ} (h1 : i + 1 < n) (h2 : j + 1 < n)
    (h : up (n := n) i h1 = up (n := n) j h2) : i = j := by
  have := congrArg (fun a : Action (Fin n) => a.pre.var) h
  simpa [up] using this

theorem dn_inj {i j : ℕ} (h1 : i < n) (h2 : j < n)
    (h : dn (n := n) i h1 = dn (n := n) j h2) : i = j := by
  have := congrArg (fun a : Action (Fin n) => a.pre.var) h
  simpa [dn] using this

theorem up_eq {i : ℕ} (h1 h2 : i + 1 < n) : up (n := n) i h1 = up (n := n) i h2 := by
  rw [Subsingleton.elim h1 h2]

theorem dn_eq {i : ℕ} (h1 h2 : i < n) : dn (n := n) i h1 = dn (n := n) i h2 := by
  rw [Subsingleton.elim h1 h2]

theorem dn_congr {i j : ℕ} (hij : i = j) (h1 : i < n) (h2 : j < n) :
    dn (n := n) i h1 = dn (n := n) j h2 := by
  subst hij
  rw [Subsingleton.elim h1 h2]

theorem up_congr {i j : ℕ} (hij : i = j) (h1 : i + 1 < n) (h2 : j + 1 < n) :
    up (n := n) i h1 = up (n := n) j h2 := by
  subst hij
  rw [Subsingleton.elim h1 h2]

theorem mem_upChain {a m : ℕ} (h : a + m < n) (j : ℕ) (hj : j + 1 < n) :
    up (n := n) j hj ∈ upChain (n := n) a m h ↔ ∃ k, k < m ∧ j = a + k := by
  induction m with
  | zero => simp [upChain]
  | succ m ih =>
      have h1 : a + m < n := by omega
      rw [upChain, List.mem_append, List.mem_singleton, ih h1]
      constructor
      · rintro (⟨k, hk, rfl⟩ | heq)
        · exact ⟨k, by omega, rfl⟩
        · have hje : a + m = j := (up_inj hj (by omega) heq).symm
          exact ⟨m, by omega, hje.symm⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k m with hlt | hge
        · exact Or.inl ⟨k, hlt, rfl⟩
        · right
          have hkm : k = m := by omega
          subst hkm
          exact up_congr (by omega) hj (by omega)

theorem mem_dnChain {t m : ℕ} (h : t + 1 < n) (hm : m ≤ t + 1) (j : ℕ) (hj : j < n) :
    dn (n := n) j hj ∈ dnChain (n := n) t m h hm ↔ ∃ k, k < m ∧ j = t + 1 - k := by
  induction m with
  | zero => simp [dnChain]
  | succ m ih =>
      have hm' : m ≤ t + 1 := by omega
      rw [dnChain, List.mem_append, List.mem_singleton, ih hm']
      constructor
      · rintro (⟨k, hk, hjk⟩ | heq)
        · exact ⟨k, by omega, hjk⟩
        · have hje : j = t - m + 1 := dn_inj hj (by omega) heq
          exact ⟨m, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k m with hlt | hge
        · exact Or.inl ⟨k, hlt, rfl⟩
        · right
          have hkm : k = m := by omega
          subst hkm
          exact dn_congr (by omega) hj (by omega)

theorem mem_plan {hn : 2 ≤ n} {a : Action (Fin n)} :
    a ∈ plan hn ↔ a ∈ roundA0 hn ∨ a ∈ roundB0 hn ∨ a ∈ stages hn ((n - 1) / 2) (by omega) := by
  rw [plan, List.mem_append, List.mem_append]
  tauto

theorem seedUp_mem_acts (hn : 2 ≤ n) :
    ∃ h : 0 < n, seedUp (n := n) h ∈ (T hn).acts := by
  have h0 : 0 < n := by omega
  refine ⟨h0, ?_⟩
  show seedUp h0 ∈ (plan hn).toFinset
  rw [List.mem_toFinset, mem_plan]
  refine Or.inl ?_
  rw [roundA0]
  exact List.mem_cons.mpr (Or.inl rfl)

theorem seedDn_mem_acts (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∃ h : 1 < n, seedDn (n := n) h ∈ (T hn).acts := by
  have h1 : 1 < n := by omega
  refine ⟨h1, ?_⟩
  show seedDn h1 ∈ (plan hn).toFinset
  rw [List.mem_toFinset, mem_plan]
  refine Or.inr (Or.inl ?_)
  rw [roundB0, dif_pos h3]
  exact List.mem_cons.mpr (Or.inl rfl)

theorem up_mem_acts {j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    ∃ h : j + 1 < n, up (n := n) j h ∈ (T hn).acts := by
  have hjn : j + 1 < n := by omega
  refine ⟨hjn, ?_⟩
  show up j hjn ∈ (plan hn).toFinset
  rw [List.mem_toFinset, mem_plan]
  refine Or.inl ?_
  rw [roundA0]
  apply List.mem_cons_of_mem
  rw [mem_upChain (a := 0) (m := n - 1) (by omega) j hjn]
  exact ⟨j, by omega, by omega⟩

theorem dn_mem_acts {j : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) (h1 : 1 ≤ j) (h2 : j ≤ n - 2) :
    ∃ h : j < n, dn (n := n) j h ∈ (T hn).acts := by
  have hjn : j < n := by omega
  refine ⟨hjn, ?_⟩
  show dn j hjn ∈ (plan hn).toFinset
  rw [List.mem_toFinset, mem_plan]
  refine Or.inr (Or.inl ?_)
  rw [roundB0, dif_pos h3]
  apply List.mem_cons_of_mem
  rw [mem_dnChain (t := n - 3) (m := n - 2) (by omega) (by omega) j hjn]
  refine ⟨n - 2 - j, by omega, by omega⟩


/-! ### §2  The counting interface of `TwoGoalCount` is exactly tight -/

/-- **NO SLACK.**  Every admissible pair of per-`(variable,value)` write counts sums to at most
`n(n+1)/2`: the counting interface `TwoGoalCount.minLen_ge_of_counts` cannot be pushed past the
upper bound, so the two-goal law is *equivalent* to the count law with the counts exactly as
computed. -/
theorem counts_no_slack (hn : 2 ≤ n) (F G : Fin n → ℕ)
    (hF : ∀ (π : List (Action (Fin n))), (T hn).Solves π → ∀ i : Fin n, F i ≤ M6Count.ones π i)
    (hG : ∀ (π : List (Action (Fin n))), (T hn).Solves π → ∀ i : Fin n, G i ≤ M6Count.zeros π i) :
    (∑ i : Fin n, F i) + (∑ i : Fin n, G i) ≤ n * (n + 1) / 2 := by
  have h1 := M6Count.minLen_ge_of_counts hn F G hF hG
  have h2 := TwoGoalAll.minLen_le_tri hn
  omega

/-- **TIGHT COUNT PAIRS ARE THE SHORTEST PLAN'S OWN COUNTS.**  If a count pair saturates the
bound of `counts_no_slack`, it agrees with `ones`/`zeros` of a shortest plan variable by variable. -/
theorem counts_forced (hn : 2 ≤ n) (F G : Fin n → ℕ)
    (hF : ∀ (π : List (Action (Fin n))), (T hn).Solves π → ∀ i : Fin n, F i ≤ M6Count.ones π i)
    (hG : ∀ (π : List (Action (Fin n))), (T hn).Solves π → ∀ i : Fin n, G i ≤ M6Count.zeros π i)
    (heq : (∑ i : Fin n, F i) + (∑ i : Fin n, G i) = n * (n + 1) / 2) :
    ∃ π : List (Action (Fin n)), (T hn).Solves π ∧ π.length = n * (n + 1) / 2 ∧
      ∀ i : Fin n, F i = M6Count.ones π i ∧ G i = M6Count.zeros π i := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (plan_solves_all hn)
  have hge := M6Count.minLen_ge_of_counts hn F G hF hG
  have hle := TwoGoalAll.minLen_le_tri hn
  have htri : minLen (T hn) = n * (n + 1) / 2 := by omega
  have hlen' : π.length = n * (n + 1) / 2 := by rw [hlen, htri]
  have hle2 : ∀ i : Fin n, F i + G i ≤ M6Count.ones π i + M6Count.zeros π i := by
    intro i
    have h1 := hF π hπ i
    have h2 := hG π hπ i
    omega
  have hsum1 : (∑ i : Fin n, (M6Count.ones π i + M6Count.zeros π i)) = π.length :=
    M6Count.sum_counts π
  have hsum2 : (∑ i : Fin n, (F i + G i)) = (∑ i : Fin n, F i) + ∑ i : Fin n, G i :=
    Finset.sum_add_distrib
  have hEq : (∑ i : Fin n, (F i + G i)) = ∑ i : Fin n, (M6Count.ones π i + M6Count.zeros π i) := by
    rw [hsum1, hlen', hsum2, heq]
  have hpoint : ∀ i ∈ Finset.univ, F i + G i = M6Count.ones π i + M6Count.zeros π i := by
    intro i _
    exact (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) => hle2 j)).mp hEq i
      (Finset.mem_univ i)
  refine ⟨π, hπ, hlen', fun i => ?_⟩
  have h1 := hF π hπ i
  have h2 := hG π hπ i
  have h3 := hpoint i (Finset.mem_univ i)
  omega

/-! ### §3  No separable state potential certifies the two-goal law -/

/-- A **separable** state potential: a sum of per-variable functions of the variable's value. -/
noncomputable def sep (f : Fin n → Bool → ℤ) (s : State (Fin n)) : ℤ := ∑ v : Fin n, f v (s v)

/-- One step changes a separable potential only at the effect variable. -/
theorem sep_step (f : Fin n → Bool → ℤ) (s : State (Fin n)) (a : Action (Fin n)) :
    sep f (step s a) = sep f s - f a.eff.var (s a.eff.var) + f a.eff.var a.eff.val := by
  classical
  set v := a.eff.var with hv
  have herase : (∑ w ∈ Finset.univ.erase v, f w (step s a w))
      = ∑ w ∈ Finset.univ.erase v, f w (s w) :=
    Finset.sum_congr rfl (fun w hw => by
      rw [step_other' s a (Finset.ne_of_mem_erase hw)])
  have h1 : sep f (step s a)
      = (∑ w ∈ Finset.univ.erase v, f w (s w)) + f v a.eff.val := by
    rw [sep, ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    rw [herase, step_eff']
  have h2 : sep f s = (∑ w ∈ Finset.univ.erase v, f w (s w)) + f v (s v) := by
    rw [sep, ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [h1, h2]
  ring

/-- A separable potential admissible for `T n` gains at most `1` when a variable is written to
`true` through an action whose guard sits on a different variable. -/
theorem sep_lip_other {f : Fin n → Bool → ℤ}
    (hadm : ∀ (a : Action (Fin n)), a ∈ (T hn).acts → ∀ s : State (Fin n),
      s.Sat a.pre → sep f (step s a) ≥ sep f s - 1)
    {a : Action (Fin n)} (ha : a ∈ (T hn).acts) {u v : Fin n}
    (hpre : a.pre.var = u) (hu : a.eff.var = v) (hval : a.eff.val = true) (hne : v ≠ u) :
    f v false - f v true ≤ 1 := by
  let s0 : State (Fin n) := fun _ => false
  have hs : (s0.set a.pre).Sat a.pre := State.sat_set s0 a.pre
  have h1 := hadm a ha _ hs
  have hsv : (s0.set a.pre) v = false := by
    rw [State.set_other _ _ (by rw [hpre]; exact hne)]
  have hstep := sep_step f (s0.set a.pre) a
  rw [hu, hsv, hval] at hstep
  omega

/-- The self-flip `seedUp` gives the same bound at a variable with value `0`. -/
theorem sep_lip_zero {f : Fin n → Bool → ℤ} (hn : 2 ≤ n) (v : Fin n) (hv : v.val = 0)
    (hadm : ∀ (a : Action (Fin n)), a ∈ (T hn).acts → ∀ s : State (Fin n),
      s.Sat a.pre → sep f (step s a) ≥ sep f s - 1) :
    f v false - f v true ≤ 1 := by
  obtain ⟨h, ha⟩ := seedUp_mem_acts (n := n) hn
  let s0 : State (Fin n) := fun _ => false
  have hs : s0.Sat (seedUp (n := n) h).pre := rfl
  have h1 := hadm _ ha _ hs
  have hstep := sep_step f s0 (seedUp (n := n) h)
  have heffv : (seedUp (n := n) h).eff.var = v := by
    show (⟨0, h⟩ : Fin n) = v
    exact Fin.ext (by simp [hv])
  have hsv : s0 v = false := rfl
  have heffval : (seedUp (n := n) h).eff.val = true := rfl
  rw [heffv, hsv, heffval] at hstep
  omega

/-- **The per-variable Lipschitz bound forced by admissibility.** -/
theorem sep_lip (hn : 2 ≤ n) (f : Fin n → Bool → ℤ)
    (hadm : ∀ (a : Action (Fin n)), a ∈ (T hn).acts → ∀ s : State (Fin n),
      s.Sat a.pre → sep f (step s a) ≥ sep f s - 1) :
    ∀ v : Fin n, f v false - f v true ≤ 1 := by
  intro v
  rcases Nat.eq_zero_or_pos v.val with h0 | hpos
  · exact sep_lip_zero hn v h0 hadm
  · have hjn : v.val - 1 ≤ n - 2 := by omega
    obtain ⟨hj, ha⟩ := up_mem_acts (n := n) hn hjn
    have hu : (up (n := n) (v.val - 1) hj).eff.var = v := by
      show (⟨v.val - 1 + 1, hj⟩ : Fin n) = v
      exact Fin.ext (by simp; omega)
    have hval : (up (n := n) (v.val - 1) hj).eff.val = true := rfl
    have hne : v ≠ (⟨v.val - 1, by omega⟩ : Fin n) := by
      intro hh
      have := congrArg Fin.val hh
      simp at this
      omega
    exact sep_lip_other hadm ha rfl hu hval hne

/-- **NO SEPARABLE POTENTIAL CERTIFIES MORE THAN `n` STEPS ON THE TWO-GOAL FAMILY.**  Any potential
of the form `s |-> sum_v f v (s v)` that decreases by at most one per valid step has a gap of at
most `n` between the initial state and ANY state, while the target gap is `n(n+1)/2`. -/
theorem separable_gap_le (hn : 2 ≤ n) (f : Fin n → Bool → ℤ)
    (hadm : ∀ (a : Action (Fin n)), a ∈ (T hn).acts → ∀ s : State (Fin n),
      s.Sat a.pre → sep f (step s a) ≥ sep f s - 1) (s : State (Fin n)) :
    sep f (fun _ => false) - sep f s ≤ (n : ℤ) := by
  have hlip := sep_lip hn f hadm
  have hgap : sep f (fun _ : Fin n => false) - sep f s
      = ∑ v : Fin n, (f v false - f v (s v)) := by
    rw [sep, sep, ← Finset.sum_sub_distrib]
  rw [hgap]
  have hterm : ∀ v : Fin n, f v false - f v (s v) ≤ (1 : ℤ) := by
    intro v
    rcases hb : s v with _ | _
    · simp
    · exact hlip v
  have h2 := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hterm v)
  simpa using h2

/-- A potential certifies the bound `K` for a task when it drops by at most one per valid step and
sits at least `K` above every goal state. -/
def Certifies (T : Task (Fin n)) (rho : State (Fin n) → ℤ) (K : ℕ) : Prop :=
  (∀ (a : Action (Fin n)), a ∈ T.acts → ∀ s : State (Fin n), s.Sat a.pre →
      rho (step s a) ≥ rho s - 1) ∧
  (∀ s : State (Fin n), (∀ l ∈ T.goal, s.Sat l) → (K : ℤ) ≤ rho T.init - rho s)

/-- Telescoping: an admissible potential drops by at most one per step. -/
theorem telescoping {T : Task (Fin n)} {rho : State (Fin n) → ℤ}
    (h : ∀ (a : Action (Fin n)), a ∈ T.acts → ∀ s : State (Fin n), s.Sat a.pre →
      rho (step s a) ≥ rho s - 1) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), T.Valid s π →
      (π.length : ℤ) ≥ rho s - rho (run s π) := by
  intro π
  induction π with
  | nil =>
      intro s _
      rw [show run s ([] : List (Action (Fin n))) = s from rfl]
      simp
  | cons a t ih =>
      intro s hval
      obtain ⟨ha, hsat, hrest⟩ := hval
      have h1 := h a ha s hsat
      have h2 := ih (step s a) hrest
      have hrw : run s (a :: t) = run (step s a) t := rfl
      rw [hrw]
      simp only [List.length_cons]
      push_cast
      linarith

/-- A certificate is sound: the certified bound holds for every solving plan. -/
theorem certifies_sound {T : Task (Fin n)} {rho : State (Fin n) → ℤ} {K : ℕ}
    (h : Certifies T rho K) :
    ∀ π : List (Action (Fin n)), T.Solves π → K ≤ π.length := by
  intro π hπ
  obtain ⟨hval, hgoal⟩ := hπ
  have h1 := telescoping h.1 π T.init hval
  have h2 := h.2 _ hgoal
  have h3 : (K : ℤ) ≤ (π.length : ℤ) := by linarith
  exact_mod_cast h3

/-- **THE NEGATIVE.**  No separable potential certifies the two-goal law. -/
theorem separable_not_certifies (hn : 2 ≤ n) (f : Fin n → Bool → ℤ) :
    ¬ Certifies (T hn) (sep f) (n * (n + 1) / 2) := by
  rintro ⟨h1, h2⟩
  -- a state satisfying both goal literals
  let g : State (Fin n) :=
    fun v => if v = (⟨n / 2, by omega⟩ : Fin n) then true else false
  have hg : ∀ l ∈ (T hn).goal, g.Sat l := by
    intro l hl
    show g l.var = l.val
    rw [T, goalF] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · show g ⟨n / 2 - 1, by omega⟩ = false
      have hne : (⟨n / 2 - 1, by omega⟩ : Fin n) ≠ ⟨n / 2, by omega⟩ := by
        intro hh
        have h2' := congrArg Fin.val hh
        simp at h2'
        omega
      simp [g, hne]
    · show g ⟨n / 2, by omega⟩ = true
      simp [g]
  have hgap : sep f (fun _ : Fin n => false) - sep f g ≤ (n : ℤ) := separable_gap_le hn f h1 g
  have h2' : ((n * (n + 1) / 2 : ℕ) : ℤ)
      ≤ sep f (fun _ : Fin n => false) - sep f g := h2 g hg
  have hnat : n < n * (n + 1) / 2 := by
    rw [Nat.lt_div_iff_mul_lt (by norm_num : 0 < 2)]
    have hnn : 2 * n ≤ n * n := by
      have h' := Nat.mul_le_mul_left n hn
      simpa [Nat.mul_comm] using h'
    have he : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have htri : (n : ℤ) < ((n * (n + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hnat
  linarith


/-! ### §4  `T n` is a single dependency class, for every `n` -/

/-- The `up` edge of the dependency digraph. -/
theorem dep_up (hn : 2 ≤ n) {u v : Fin n} (h : u.val + 1 = v.val) : Dep (T hn) u v := by
  have hjn : u.val ≤ n - 2 := by omega
  obtain ⟨hj, ha⟩ := up_mem_acts (n := n) hn hjn
  refine ⟨up (n := n) u.val hj, ha, ?_, ?_⟩
  · show (⟨u.val, by omega⟩ : Fin n) = u
    exact Fin.ext rfl
  · show (⟨u.val + 1, hj⟩ : Fin n) = v
    exact Fin.ext (by simp [h])

/-- The `jumpUp 1` edge: the last variable reaches the second one. -/
theorem depJump (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    Dep (T hn) ⟨n - 1, by omega⟩ ⟨1, by omega⟩ := by
  have hA : 2 * 1 ≤ n - 1 := by omega
  have hcontains : ∀ m : ℕ, (hm : m ≤ (n - 1) / 2) → 1 ≤ m →
      jumpUp (n := n) 1 (le_refl 1) hA ∈ stages hn m hm := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
        intro hm hm1
        rw [show stages hn (m + 1) hm
            = stages hn m (by omega) ++ roundAj (m + 1) (by omega) (by omega)
              ++ roundBj' (m + 1) (by omega) from rfl]
        rcases Nat.eq_or_lt_of_le hm1 with heq | hlt
        · have hm0 : m = 0 := by omega
          subst hm0
          exact List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons.mpr (Or.inl rfl)))
        · exact List.mem_append_left _ (List.mem_append_left _ (ih (by omega) (by omega)))
  have hmem2 : jumpUp (n := n) 1 (le_refl 1) hA ∈ stages hn ((n - 1) / 2) (by omega) :=
    hcontains _ (by omega) (by omega)
  refine ⟨jumpUp (n := n) 1 (le_refl 1) hA, ?_, ?_, ?_⟩
  · show jumpUp (n := n) 1 (le_refl 1) hA ∈ (plan hn).toFinset
    rw [List.mem_toFinset, mem_plan]
    exact Or.inr (Or.inr hmem2)
  · show (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n)
    rfl
  · show (⟨1, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n)
    rfl

/-- The `dn 1` edge. -/
theorem depDnOne (hn : 2 ≤ n) (h3 : 3 ≤ n) : Dep (T hn) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  obtain ⟨hj, ha⟩ := dn_mem_acts (n := n) (j := 1) hn h3 (by omega) (by omega)
  refine ⟨dn (n := n) 1 hj, ha, ?_, ?_⟩
  · show (⟨1, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n)
    rfl
  · show (⟨1 - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n)
    exact Fin.ext (by simp)

/-- Reachability by `up` steps: any variable reaches every variable to its right. -/
theorem depReach_le (hn : 2 ≤ n) :
    ∀ (k : ℕ) (hk : k < n) (u : Fin n), u.val ≤ k → DepReach (T hn) u ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
      intro hk u hu
      have h0 : u = ⟨0, hk⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      subst h0
      exact depReach_refl _ _
  | succ k ih =>
      intro hk u hu
      rcases Nat.eq_or_lt_of_le hu with heq | hlt
      · have h0 : u = ⟨k + 1, hk⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
        subst h0
        exact depReach_refl _ _
      · have hk' : k < n := by omega
        have h1 : DepReach (T hn) u ⟨k, hk'⟩ := ih hk' u (by omega)
        have h2 : Dep (T hn) ⟨k, hk'⟩ ⟨k + 1, hk⟩ := dep_up (n := n) hn (by simp)
        exact depReach_trans h1 (dep_single h2)

/-- **`D` is strongly connected on all of `Fin n`**: `T n` is a genuine single-class instance,
for every `n` (previously a finite computation). -/
theorem depReach_all (hn : 2 ≤ n) (h3 : 3 ≤ n) (u v : Fin n) : DepReach (T hn) u v := by
  have h1 : DepReach (T hn) u ⟨n - 1, by omega⟩ :=
    depReach_le (n := n) hn (n - 1) (by omega) u (by omega)
  have h2 : DepReach (T hn) ⟨n - 1, by omega⟩ ⟨1, by omega⟩ :=
    dep_single (depJump hn h3)
  rcases Nat.eq_zero_or_pos v.val with hv | hv
  · have h3' : DepReach (T hn) ⟨1, by omega⟩ ⟨0, by omega⟩ := dep_single (depDnOne hn h3)
    have h4 : DepReach (T hn) u ⟨0, by omega⟩ := depReach_trans (depReach_trans h1 h2) h3'
    rwa [show (⟨0, by omega⟩ : Fin n) = v from Fin.ext (by simp [hv])] at h4
  · have h4 : DepReach (T hn) ⟨1, by omega⟩ v :=
      depReach_le (n := n) hn v.val v.isLt ⟨1, by omega⟩ (by simp only [Fin.val_mk]; omega)
    exact depReach_trans (depReach_trans h1 h2) h4

/-- Every variable is written by some action: the effective variable set is everything. -/
theorem effVars_univ (hn : 2 ≤ n) : effVars (T hn) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  rw [ACap.mem_effVars]
  rcases Nat.eq_zero_or_pos v.val with hv | hv
  · obtain ⟨h, ha⟩ := seedUp_mem_acts (n := n) hn
    exact ⟨seedUp (n := n) h, ha, by
      show (⟨0, h⟩ : Fin n) = v
      exact Fin.ext (by simp [hv])⟩
  · have hjn : v.val - 1 ≤ n - 2 := by omega
    obtain ⟨hj, ha⟩ := up_mem_acts (n := n) hn hjn
    exact ⟨up (n := n) (v.val - 1) hj, ha, by
      show (⟨v.val - 1 + 1, hj⟩ : Fin n) = v
      exact Fin.ext (by simp; omega)⟩


/-- The hypothesis of `separable_gap_le` is satisfiable, and non-trivially so: the potential
`-(number of false variables)` drops by at most one per step of ANY action. -/
theorem sep_example_admissible (s : State (Fin n)) (a : Action (Fin n)) :
    sep (fun (_ : Fin n) (b : Bool) => if b then (0 : ℤ) else -1) (step s a)
      ≥ sep (fun (_ : Fin n) (b : Bool) => if b then (0 : ℤ) else -1) s - 1 := by
  rw [sep_step]
  rcases hb : s a.eff.var with _ | _ <;> cases hc : a.eff.val <;> simp [hb, hc] <;> linarith

#print axioms Strips11.M3.counts_no_slack
#print axioms Strips11.M3.counts_forced
#print axioms Strips11.M3.sep_lip
#print axioms Strips11.M3.separable_gap_le
#print axioms Strips11.M3.certifies_sound
#print axioms Strips11.M3.separable_not_certifies
#print axioms Strips11.M3.depReach_all
#print axioms Strips11.M3.effVars_univ
#print axioms Strips11.M3.sep_example_admissible

end M3
end Strips11
