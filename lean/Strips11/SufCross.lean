/-
  minLen_two_ge : 2n - 1 <= minLen (T n) for n >= 4 -- the best all-n two-goal bound (was n+1). Suf k s = s false exactly on [k,n-2]; suf_step keeps k non-increasing, suf_chain gives k <= k' + |plan|, first_suf_zero forces passage through 0^(n-1)1. The three-leg reduction tri(n-1) = (n-1)+(n-2)+tri(n-3) has legs 1 and 3 done and LEG 2 (from 0^(n-1)1 must pass 0 1^(n-1) at cost >= n-2) OPEN -- the single remaining lemma (smw851iw0 m10).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE MIRROR CROSSING: from the all-ones state the zeros form a SUFFIX of `[0, n-2]`
  until the state `0^(n-1) 1` is reached.  (swarm smw851iw0, member m10)

  `Barrier` (M4B) shows: every solving plan of `T n` passes through all-ones, from the
  all-zero init.  This file proves the DUAL statement for the phase after all-ones:

    Suf k s  :=  s is `false` exactly on `[k, n-2]`   (so `s (n-1) = true` always)

  * `suf_step` : from a `Suf k` state with `1 <= k`, every valid step lands in a `Suf k'`
    state with `k - 1 <= k' <= n - 1`.
  * `suf_chain` : `k <= k' + |plan|` -- so the chain costs `n - 1` to descend to `k = 0`.
  * `goal_not_suf` : no goal state of `T n` is `Suf` (for `4 <= n`).
  * `first_suf_zero` : every plan that ends outside the family passes through `Suf 0`,
    i.e. through `0^(n-1) 1`.
  * `minLen_two_ge` : `2 * n - 1 <= minLen (T n)` -- the lower bound moves from
    `n` (`Barrier.minLen_ge_self`) to `2 * n - 1`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Barrier

set_option maxHeartbeats 2000000

namespace Strips11
namespace M10S

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M4B

variable {n : ℕ}

/-! ### 1. Suffix-zero states -/

/-- `Suf k s`: `s` is `false` exactly on the positions `[k, n-2]`. -/
def Suf (k : ℕ) (s : State (Fin n)) : Prop := ∀ i : Fin n, (s i = false ↔ k ≤ i.val ∧ i.val < n - 1)

theorem suf_false_of {k : ℕ} {s : State (Fin n)} (hs : Suf k s) {v : Fin n}
    (h1 : k ≤ v.val) (h2 : v.val < n - 1) : s v = false := (hs v).mpr ⟨h1, h2⟩

theorem suf_true_of_not {k : ℕ} {s : State (Fin n)} (hs : Suf k s) {v : Fin n}
    (h : ¬ (k ≤ v.val ∧ v.val < n - 1)) : s v = true := by
  cases hb : s v
  · exact absurd ((hs v).mp hb) h
  · rfl

theorem suf_all_ones : Suf (n := n) (n - 1) (fun _ => true) := by
  intro i
  have h : ¬ ((n - 1) ≤ i.val ∧ i.val < n - 1) := by omega
  constructor
  · intro h2
    exact Bool.noConfusion h2
  · intro h2
    exact absurd h2 h

theorem suf_inj {k k' : ℕ} {s : State (Fin n)} (hk : k ≤ n - 1) (hk' : k' ≤ n - 1)
    (h : Suf k s) (h' : Suf k' s) : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkn : k < n := by omega
    set i : Fin n := ⟨k, hkn⟩ with hi
    have hival : i.val = k := rfl
    have h1 : s i = false := suf_false_of h (by omega) (by omega)
    have h2 : s i = true := suf_true_of_not h' (by omega)
    rw [h1] at h2
    exact Bool.noConfusion h2
  · have hkn : k' < n := by omega
    set i : Fin n := ⟨k', hkn⟩ with hi
    have hival : i.val = k' := rfl
    have h1 : s i = false := suf_false_of h' (by omega) (by omega)
    have h2 : s i = true := suf_true_of_not h (by omega)
    rw [h1] at h2
    exact Bool.noConfusion h2

/-! ### 2. The step lemmas -/

theorem suf_step_true_lt {k : ℕ} {s : State (Fin n)} (hs : Suf k s) {a : Action (Fin n)}
    (hb : a.eff.val = true) (ht : a.eff.var.val < k) : Suf k (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = false ↔ k ≤ i.val ∧ i.val < n - 1
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; exact absurd h.1 (by omega)
  · rw [if_neg hi]
    exact hs i

theorem suf_step_true_eq {k : ℕ} {s : State (Fin n)} (hs : Suf k s) {a : Action (Fin n)}
    (hb : a.eff.val = true) (ht : a.eff.var.val = k) (hk : k < n - 1) : Suf (k + 1) (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = false ↔ k + 1 ≤ i.val ∧ i.val < n - 1
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; omega
  · rw [if_neg hi]
    have hne : i.val ≠ k := by
      intro hc
      exact hi (Fin.ext (by rw [hc, ht]))
    rw [hs i]
    omega

theorem suf_step_false_ge {k : ℕ} {s : State (Fin n)} (hs : Suf k s) {a : Action (Fin n)}
    (hb : a.eff.val = false) (ht : k ≤ a.eff.var.val) (hl : a.eff.var.val < n - 1) :
    Suf k (step s a) := by
  have hsc : s a.eff.var = false := suf_false_of hs ht hl
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = false ↔ k ≤ i.val ∧ i.val < n - 1
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    exact ⟨fun _ => ⟨ht, hl⟩, fun _ => rfl⟩
  · rw [if_neg hi]
    exact hs i

theorem suf_step_false_eq {k : ℕ} {s : State (Fin n)} (hs : Suf k s) {a : Action (Fin n)}
    (hb : a.eff.val = false) (ht : a.eff.var.val + 1 = k) (hk : k ≤ n - 1) :
    Suf (k - 1) (step s a) := by
  intro i
  show (if i = a.eff.var then a.eff.val else s i) = false ↔ k - 1 ≤ i.val ∧ i.val < n - 1
  by_cases hi : i = a.eff.var
  · subst hi
    rw [if_pos rfl, hb]
    constructor
    · intro _
      have h2 : a.eff.var.val < n - 1 := by omega
      omega
    · intro _; rfl
  · rw [if_neg hi]
    have hne : i.val ≠ k - 1 := by
      intro hc
      exact hi (Fin.ext (by omega))
    rw [hs i]
    omega

/-- **The step lemma**: a `Suf` state with `1 <= k` stays in the family, and `k` drops by
at most one per step. -/
theorem suf_step (hn : 2 ≤ n) {k : ℕ} (_hk : 1 ≤ k) (hk' : k ≤ n - 1) {s : State (Fin n)}
    (hs : Suf k s) {a : Action (Fin n)} (ha : a ∈ (T hn).acts) (hsat : s.Sat a.pre) :
    ∃ k', Suf k' (step s a) ∧ k - 1 ≤ k' ∧ k' ≤ n - 1 := by
  have hs2 := shaped2_of_mem_acts hn ha
  have hsatv : s a.pre.var = a.pre.val := hsat
  rcases hs2 with ⟨hv, hp, hb, hz⟩ | ⟨hv, hp, hb, hz⟩ | ⟨hp, hb, hvv⟩ | ⟨hp, hb, hvv⟩ |
    ⟨hp, hb, hsum, hside⟩ | ⟨hp, hb, hsum, hside⟩
  · -- seedUp: `x 0 := 1` guarded by `x 0 = 0`; impossible in a `Suf` state with `k >= 1`
    rw [hp] at hsatv
    have h1 : k ≤ a.pre.var.val := ((hs a.pre.var).mp hsatv).1
    omega
  · -- seedDn: `x (n-2) := 0` guarded by `x (n-2) = 1`; forces `k = n-1`
    rw [hp] at hsatv
    have hsv : s a.eff.var = true := hv ▸ hsatv
    have h1 : ¬ (k ≤ a.pre.var.val ∧ a.pre.var.val < n - 1) := fun hh => by
      have hfalse : s a.pre.var = false := suf_false_of hs hh.1 hh.2
      have htrue : s a.pre.var = true := hv.symm ▸ hsv
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    have hkn : k = n - 1 := by omega
    subst hkn
    have hall : ∀ i : Fin n, s i = true := by
      intro i
      exact suf_true_of_not hs (fun hh => by omega)
    refine ⟨n - 2, ?_, by omega, by omega⟩
    intro i
    show (if i = a.eff.var then a.eff.val else s i) = false ↔ n - 2 ≤ i.val ∧ i.val < n - 1
    by_cases hi : i = a.eff.var
    · subst hi
      rw [if_pos rfl, hb]
      constructor
      · intro _; omega
      · intro _; rfl
    · rw [if_neg hi, hall i]
      have hne : i.val ≠ n - 2 := by
        intro hc
        exact hi (Fin.ext (by rw [hc, hz]))
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro h
        omega
  · -- up: `x (pre+1) := 1` guarded by `x pre = 1`
    rw [hp] at hsatv
    have h1 : ¬ (k ≤ a.pre.var.val ∧ a.pre.var.val < n - 1) := fun hh => by
      rw [suf_false_of hs hh.1 hh.2] at hsatv
      exact Bool.noConfusion hsatv.symm
    have hlt : a.pre.var.val < k := by
      have h2 := a.eff.var.isLt
      omega
    by_cases heff : a.eff.var.val < k
    · exact ⟨k, suf_step_true_lt hs hb heff, by omega, hk'⟩
    · have heffk : a.eff.var.val = k := by omega
      by_cases hlast : k = n - 1
      · -- writing `x (n-1) := 1` in the all-ones state: nothing changes
        have hall : ∀ i : Fin n, s i = true := by
          intro i
          exact suf_true_of_not hs (fun hh => by omega)
        have hstep : step s a = s := by
          funext i
          show (if i = a.eff.var then a.eff.val else s i) = s i
          by_cases hi : i = a.eff.var
          · subst hi; rw [if_pos rfl, hb, hall a.eff.var]
          · rw [if_neg hi]
        exact ⟨k, by rw [hstep]; exact hs, by omega, hk'⟩
      · exact ⟨k + 1, suf_step_true_eq hs hb heffk (by omega), by omega, by omega⟩
  · -- dn: `x (pre-1) := 0` guarded by `x pre = 0`
    rw [hp] at hsatv
    obtain ⟨h1, h2⟩ := (hs a.pre.var).mp hsatv
    by_cases heff : k ≤ a.eff.var.val
    · exact ⟨k, suf_step_false_ge hs hb heff (by omega), by omega, hk'⟩
    · have heffk : a.eff.var.val + 1 = k := by omega
      exact ⟨k - 1, suf_step_false_eq hs hb heffk hk', by omega, by omega⟩
  · -- jumpUp: `x eff := 1` guarded by `x (n-eff) = 1`, with `2 eff <= n-1`
    rw [hp] at hsatv
    have h1 : ¬ (k ≤ a.pre.var.val ∧ a.pre.var.val < n - 1) := fun hh => by
      rw [suf_false_of hs hh.1 hh.2] at hsatv
      exact Bool.noConfusion hsatv.symm
    by_cases heff : a.eff.var.val < k
    · exact ⟨k, suf_step_true_lt hs hb heff, by omega, hk'⟩
    · -- the only effective case is `eff = 1`, `k = 1`
      have heff1 : a.eff.var.val = 1 := by omega
      have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨2, ?_, by omega, by omega⟩
      exact suf_step_true_eq hs hb (by omega) (by omega)
  · -- jumpDn: `x eff := 0` guarded by `x (n-3-eff) = 0`, with `n-2 <= 2 eff`
    rw [hp] at hsatv
    obtain ⟨h1, h2⟩ := (hs a.pre.var).mp hsatv
    have hge : k ≤ a.eff.var.val := by omega
    exact ⟨k, suf_step_false_ge hs hb hge (by omega), by omega, hk'⟩

/-! ### 3. The chain cost -/

theorem suf_chain (hn : 2 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (k : ℕ), 1 ≤ k → k ≤ n - 1 → Suf k s → (T hn).Valid s π →
      ∀ k', Suf k' (run s π) → k' ≤ n - 1 → k ≤ k' + π.length := by
  induction π with
  | nil =>
      intro s k hk hkn hs _ k' hs' hk'
      rw [show (run s []) = s from rfl] at hs'
      have := suf_inj hkn hk' hs hs'
      omega
  | cons a t ih =>
      intro s k hk hkn hs hv k' hs' hk'
      rw [show (run s (a :: t)) = run (step s a) t from rfl] at hs'
      obtain ⟨ha, hsat, hv'⟩ := hv
      obtain ⟨k₁, hs₁, hle, hk₁⟩ := suf_step hn hk hkn hs ha hsat
      have h1 : k ≤ k₁ + 1 := by omega
      have h2 : k₁ ≤ k₁ + ((a :: t).length) := by simp
      by_cases hz : k₁ = 0
      · -- `k <= 1` and the plan is nonempty
        have hlen : 1 ≤ (a :: t).length := by simp
        omega
      · have hk1 : 1 ≤ k₁ := by omega
        have h3 := ih (step s a) k₁ hk1 hk₁ hs₁ hv' k' hs' hk'
        simp only [List.length_cons]
        omega

/-! ### 4. No goal state is a suffix-zero state -/

theorem goal_not_suf (hn : 2 ≤ n) (h4 : 4 ≤ n) {s : State (Fin n)}
    (hs : ∀ l ∈ (T hn).goal, s.Sat l) (k : ℕ) : ¬ Suf k s := by
  intro hks
  have h1mem : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ goalF hn
    simp [TwoGoalAll.goalF]
  have h2mem : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
    show (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ goalF hn
    simp [TwoGoalAll.goalF]
  have h1 : s ⟨n / 2 - 1, by omega⟩ = false := hs _ h1mem
  have h2 : s ⟨n / 2, by omega⟩ = true := hs _ h2mem
  have h3 : k ≤ n / 2 - 1 := ((hks ⟨n / 2 - 1, by omega⟩).mp h1).1
  have h4 : ¬ (k ≤ n / 2 ∧ n / 2 < n - 1) := by
    intro hh
    rw [suf_false_of hks hh.1 hh.2] at h2
    exact Bool.noConfusion h2
  omega

/-! ### 5. The crossing -/

/-- **The suffix crossing**: a valid plan from a `Suf k` state (`k >= 1`) whose final state
is not a suffix-zero state passes through `Suf 0`, i.e. through `0^(n-1) 1`. -/
theorem first_suf_zero (hn : 2 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (k : ℕ), 1 ≤ k → k ≤ n - 1 → Suf k s → (T hn).Valid s π →
      (∀ k', ¬ Suf k' (run s π)) →
      ∃ π₁ π₂, π = π₁ ++ π₂ ∧ Suf 0 (run s π₁) := by
  induction π with
  | nil =>
      intro s k hk hkn hs _ hne
      exact absurd hs (hne k)
  | cons a t ih =>
      intro s k hk hkn hs hv hne
      obtain ⟨ha, hsat, hv'⟩ := hv
      obtain ⟨k₁, hs₁, hle, hk₁⟩ := suf_step hn hk hkn hs ha hsat
      by_cases hz : k₁ = 0
      · have hs0 : Suf 0 (step s a) := by rw [hz] at hs₁; exact hs₁
        exact ⟨[a], t, rfl, hs0⟩
      · have hk1 : 1 ≤ k₁ := by omega
        obtain ⟨π₁, π₂, heq, hzero⟩ := ih (step s a) k₁ hk1 hk₁ hs₁ hv' hne
        exact ⟨a :: π₁, π₂, by rw [heq]; rfl, hzero⟩


/-! ### 6. Composition with the all-ones barrier -/

theorem valid_append_right (hn : 2 ≤ n) :
    ∀ {π₁ π₂ : List (Action (Fin n))} {s : State (Fin n)},
      (T hn).Valid s (π₁ ++ π₂) → (T hn).Valid (run s π₁) π₂ := by
  intro π₁
  induction π₁ with
  | nil => intro π₂ s h; exact h
  | cons a t ih =>
      intro π₂ s hv
      rw [List.cons_append] at hv
      obtain ⟨ha, hsat, hv'⟩ := hv
      exact ih hv'

/-- **The all-ones start costs at least `n`.**  (`Barrier.sum_ones_ge`, restated for the
prefix that ends in the all-ones state.) -/
theorem length_ge_of_all_ones (hn : 2 ≤ n) {π₁ π₂ : List (Action (Fin n))}
    (hv : (T hn).Valid (fun _ => false) (π₁ ++ π₂))
    (hone : ∀ i, run (fun _ => false) π₁ i = true) : n ≤ π₁.length := by
  have hval : (T hn).Valid (fun _ => false) π₁ := valid_append_left hn hv
  have h1 : ∀ i : Fin n, 1 ≤ M6Count.ones π₁ i := fun i =>
    ones_pos_of_run_true hn π₁ (fun _ => false) i hval rfl (hone i)
  calc n = ∑ _i : Fin n, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin n, M6Count.ones π₁ i := Finset.sum_le_sum (fun i _ => h1 i)
    _ ≤ ∑ i : Fin n, (M6Count.ones π₁ i + M6Count.zeros π₁ i) :=
        Finset.sum_le_sum (fun i _ => Nat.le_add_right _ _)
    _ = π₁.length := M6Count.sum_counts π₁

/-- **`2 * n - 1 <= minLen (T n)`**: the bound moves from `n` (`Barrier.minLen_ge_self`)
to `2 * n - 1`, because after the all-ones barrier the plan must cross `0^(n-1) 1`. -/
theorem minLen_two_ge (hn : 2 ≤ n) (h4 : 4 ≤ n) : 2 * n - 1 ≤ minLen (T hn) := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (plan_solves_all hn)
  obtain ⟨π₁, π₂, heq, hone⟩ := exists_all_ones hn hsol
  -- the first phase
  have hv : (T hn).Valid (fun _ => false) (π₁ ++ π₂) := by rw [← heq]; exact hsol.1
  have h1 : n ≤ π₁.length := length_ge_of_all_ones hn hv hone
  -- the second phase: from all-ones the plan must cross `Suf 0`
  have hval2 : (T hn).Valid (fun _ => true) π₂ := by
    have := valid_append_right hn hv
    rwa [show run (fun _ => false) π₁ = (fun _ => true) from funext hone] at this
  have hrun : run (T hn).init (π₁ ++ π₂) = run (fun _ => true) π₂ := by
    rw [run_append']
    show run (run (fun _ => false) π₁) π₂ = run (fun _ => true) π₂
    rw [funext hone]
  have hgoal2 : ∀ l ∈ (T hn).goal, (run (fun _ => true) π₂).Sat l := by
    intro l hl
    have h2 := hsol.2 l hl
    rw [heq, hrun] at h2
    exact h2
  have hne : ∀ k', ¬ Suf k' (run (fun _ => true) π₂) := fun k' =>
    goal_not_suf hn h4 hgoal2 k'
  obtain ⟨σ₁, σ₂, heq2, hsuf⟩ :=
    first_suf_zero hn π₂ (fun _ => true) (n - 1) (by omega) (by omega) suf_all_ones hval2 hne
  -- the crossing costs `n - 1`
  have hval3 : (T hn).Valid (fun _ => true) σ₁ := by
    rw [heq2] at hval2
    exact valid_append_left hn hval2
  have h2 : n - 1 ≤ σ₁.length := by
    have h3 := suf_chain hn σ₁ (fun _ => true) (n - 1) (by omega) (by omega)
      suf_all_ones hval3 0 hsuf (by omega)
    simpa using h3
  -- add up
  have hlen2 : π.length = π₁.length + (σ₁.length + σ₂.length) := by
    rw [heq, heq2, List.length_append, List.length_append]
  rw [← hlen]
  omega

#print axioms Strips11.M10S.suf_step
#print axioms Strips11.M10S.suf_chain
#print axioms Strips11.M10S.goal_not_suf
#print axioms Strips11.M10S.first_suf_zero
#print axioms Strips11.M10S.minLen_two_ge

end M10S
end Strips11
