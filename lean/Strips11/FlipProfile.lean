/-
  **THE FLIP PROFILE FROM ABOVE.**  A shortest plan writes any one variable at most `2^(n-1)` times;
  equality forces a Hamiltonian plan; the bound is attained at `n = 2` and (computation) at no other
  `n <= 6`.
  (swarm smw9qblv3, member m8, direction 5.)

  The record's flip-profile statements are LOWER bounds (`ProfBound.wcnt_ge_five`: `Path6` writes every
  variable at least 5 times; `ParityWaste.two_mul_touched_le`).  This file is the UPPER side, which is
  where direction 5's question lives: how many times can ONE variable be written in a shortest plan,
  in terms of `n` alone?

  `wcnt π v` is the number of steps of `π` whose effect variable is `v` (`M2Delta.wcnt`).

  ---------------------------------------------------------------------------------------------
  §1-§3  THE LINEAR FORM, and it is the strong one.

      two_mul_wcnt_le :  2 * wcnt π v ≤ π.length + 1          (π a shortest plan)

  A step writing `v` leaves the `v`-pair `{s, s ⊕ v}` fixed, and two ADJACENT steps writing `v` would
  return to the state two steps back (`cancel_of_step_ne`), so the positions writing `v` form an
  independent set of the path `0, …, |π|`.  The mechanism is the pair, not the pigeonhole count.

  §4  THE `n`-ONLY FORM.

      wcnt_le_two_pow_sub_one  :  wcnt π v ≤ 2^(n-1)
      wcnt_eq_imp_hamiltonian  :  wcnt π v = 2^(n-1)  →  π.length + 1 = 2^n
      wcnt_le_two_pow_sub_one_sub_one :  π.length + 1 < 2^n  →  wcnt π v ≤ 2^(n-1) - 1

  So the equality case of the bound is EXACTLY the Hamiltonian case, and by addendum 282 (no task has
  `minLen = 2^n - 1` at `n = 5, 6`) the bound is NOT attained at `n = 5, 6` for any task.

  WHERE THE BOUND IS, AND IS NOT, SHARP.  This is the part the record must not overread:
  * ATTAINED at `n = 2` — `N2_attains`, machine-checked, `wcnt = 2 = 2^(2-1)` in a shortest plan.
  * NOT attained at `n = 3`.  The class maximum of `max_v wcnt` at `n = 3` is EXACTLY `3 = 2^2 - 1`:
    either `minLen = 7` (then the plan is Hamiltonian, and an exhaustive enumeration of the 18
    Hamiltonian orderings of `Q_3` from `0^3` — 6 realisable, COMPUTATION — gives profile max exactly
    3 on every one), or `minLen ≤ 6` and `two_mul_wcnt_le` gives `wcnt ≤ 3`.  `N3`'s own plan is one
    of those 6 (`N3_profile_not_attains`, machine-checked).
  * NOT attained at `n = 4`: the maximum is in `[5, 7]`.  Lower end 5: all 96 realisable Hamiltonian
    orderings of `Q_4` (of 5712, COMPUTATION) have profile max exactly 5, and `N4`'s plan has profile
    max 5 (`N4_profile`, machine-checked).  Upper end 7: `two_mul_wcnt_le` with `|π| ≤ 14`.
  * NOT attained at `n = 5, 6` (equality ⟹ `minLen = 2^n − 1`, excluded by addendum 282).
  Conclusion, stated for what it is: `2^(n-1)` is a PROVED bound valid for every `n`, but it is the
  exact profile maximum only at `n = 2`.  It must not be quoted as the profile law.

  MEASURED PROFILES of the record's tasks, over ALL shortest plans (COMPUTATION; exhaustive over the
  shortest plans, and the plan counts reproduce addendum 178's `Path6` = 486 and its 29 760 at `n = 7`):

      task    n  minLen  #shortest plans   profile (descending)    2^(n-1)   (L+1)/2
      N3      3       7         1            (3, 2, 2)                 4         4
      N4      4      15         1            (5, 4, 4, 2)              8         8
      N5      5      24         2            (7, 6, 5, 4, 2)          16        12
      Path6   6      39       486            (10, 7, 6, 6, 5, 5)      32        20
      Path7   7      49    29 760            (10, 9, 8, 7, 6, 6, 3)   64        25

  The profile is RIGID on the long-path instances: all 486 shortest plans of `Path6` have the same
  write-count multiset, and so do all 29 760 of `Path7`; `Path6`'s minimum `5` is exactly
  `ProfBound.wcnt_ge_five`.  The measured `max_v wcnt` is `1.25n`-`1.7n`, an order of magnitude
  below `2^(n-1)` and NOT rising towards it.  (Five values are not a law; nothing here says the
  profile is linear in `n`.)

  §5  THE LOWER SIDE, AND WHY IT IS NOT A ROUTE.

      profile_sandwich  :  2 * wcnt π v ≤ |π| + 1   and   ∃ v, |π| ≤ n * wcnt π v
      minLen_le_sq_of_profile :  (∀ v, wcnt π v ≤ n)  →  minLen T ≤ n²        [direction 5(b)]
      profile_imp_length / length_imp_profile / polyPlans_iff_profile :
          a uniform profile bound `p` and the length bound `n * p n` are the same statement, so
          `PolyPlans` ⟺ some polynomial bounds `max_v wcnt` over shortest plans.

  So direction 5(b) is TRUE and its proof is one line (`Σ_v wcnt = |π|`), and the profile question is
  a REFORMULATION of the length question — the polynomial is the length bound divided by `n`.  A
  flip-profile bound is worth exactly what a length bound is worth; it is not a new route.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`; the only `decide`s
  are over the concrete plans `N3.plan`, `N4.plan`, `Path6.plan`, `Path7.plan`.
-/
import Strips11.ClassMax
import Strips11.M2Delta
import Strips11.Path6
import Strips11.Path7

set_option maxHeartbeats 1000000

namespace Strips11
namespace FlipProfile

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  Prefix states -/

/-- **The prefix states of a plan are pairwise distinct** (at distinct lengths). -/
def PrefInj (s : State (Fin n)) (π : List (Action (Fin n))) : Prop :=
  ∀ i j : ℕ, i ≤ π.length → j ≤ π.length → run s (π.take i) = run s (π.take j) → i = j

/-- **A shortest plan has distinct prefix states**: otherwise cutting the loop out shortens it
(`Bounds.exists_shorter_of_run_eq`). -/
theorem prefInj_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) : PrefInj T.init π := by
  intro i j hi hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨σ, hσ, hσlen⟩ := Bounds.exists_shorter_of_run_eq T hsol hlt hj heq
    have h := minLen_le hσ
    omega
  · obtain ⟨σ, hσ, hσlen⟩ := Bounds.exists_shorter_of_run_eq T hsol hlt hi heq.symm
    have h := minLen_le hσ
    omega

/-- `PrefInj` is inherited by the tail. -/
theorem prefInj_tail {s : State (Fin n)} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : PrefInj s (a :: t)) : PrefInj (step s a) t := by
  intro i j hi hj heq
  have hmain := h (i + 1) (j + 1) (by simp; omega) (by simp; omega)
    (by rw [List.take_succ_cons, List.take_succ_cons]; exact heq)
  omega

/-! ### §2  Two adjacent writes of the same variable cancel -/

/-- Two states that differ, and agree off `v`, differ at `v`. -/
theorem ne_of_ne_of_agree_off {s t : State (Fin n)} {v : Fin n}
    (h : s ≠ t) (hag : ∀ w, w ≠ v → s w = t w) : s v ≠ t v := by
  intro hvv
  exact h (funext fun w => by
    by_cases hw : w = v
    · rw [hw]; exact hvv
    · exact hag w hw)

/-- **Two consecutive steps on the same variable cancel**, provided both move the state: the first
sets `v` to `a.eff.val ≠ s v`, the second to `b.eff.val ≠ a.eff.val`, so `b.eff.val = s v`. -/
theorem cancel_of_step_ne {s : State (Fin n)} {a b : Action (Fin n)} {v : Fin n}
    (ha : a.eff.var = v) (hb : b.eff.var = v)
    (h1 : step s a ≠ s) (h2 : step (step s a) b ≠ step s a) :
    step (step s a) b = s := by
  have hsa : step s a v = a.eff.val := by rw [← ha]; exact State.set_same s a.eff
  have hss : step (step s a) b v = b.eff.val := by
    rw [← hb]; exact State.set_same (step s a) b.eff
  have key1 : a.eff.val ≠ s v := by
    have h := ne_of_ne_of_agree_off (s := step s a) (t := s) (v := v) h1
      (fun w hw => State.set_other s a.eff (by rw [ha]; exact hw))
    rwa [hsa] at h
  have key2 : b.eff.val ≠ a.eff.val := by
    have h := ne_of_ne_of_agree_off (s := step (step s a) b) (t := step s a) (v := v) h2
      (fun w hw => State.set_other (step s a) b.eff (by rw [hb]; exact hw))
    rwa [hss, hsa] at h
  funext w
  by_cases hw : w = v
  · rw [hw, hss]
    revert key1 key2
    cases b.eff.val <;> cases s v <;> cases a.eff.val <;> simp
  · have hb' : w ≠ b.eff.var := by rw [hb]; exact hw
    have ha' : w ≠ a.eff.var := by rw [ha]; exact hw
    show (if w = b.eff.var then b.eff.val else (if w = a.eff.var then a.eff.val else s w)) = s w
    rw [if_neg hb', if_neg ha']

/-- **No two adjacent steps of a plan with distinct prefix states write the same variable.** -/
theorem head_not_write {s : State (Fin n)} {a b : Action (Fin n)} {t : List (Action (Fin n))}
    (h : PrefInj s (a :: b :: t)) : a.eff.var ≠ b.eff.var := by
  intro hvv
  have h01 : step s a ≠ s := by
    intro hc
    have hh : run s ((a :: b :: t).take 0) = run s ((a :: b :: t).take 1) := hc.symm
    have := h 0 1 (by simp) (by simp) hh
    omega
  have h12 : step (step s a) b ≠ step s a := by
    intro hc
    have hh : run s ((a :: b :: t).take 1) = run s ((a :: b :: t).take 2) := hc.symm
    have := h 1 2 (by simp) (by simp) hh
    omega
  have h02 := h 0 2 (by simp) (by simp)
    (by rw [show (a :: b :: t).take 2 = [a, b] from rfl]
        exact (cancel_of_step_ne hvv rfl h01 h12).symm)
  omega

/-! ### §3  The pair bound `2 * wcnt ≤ length + 1` -/

/-- **A shortest plan writes any one variable at most half its length (rounded up).**  The positions
writing `v` are pairwise non-adjacent (`head_not_write`), an independent set of a path with
`π.length` edges. -/
theorem two_mul_wcnt_le {s : State (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (h : PrefInj s π) : 2 * M2Delta.wcnt π v ≤ π.length + 1 := by
  suffices H : ∀ (L : ℕ) (s : State (Fin n)) (π : List (Action (Fin n))), π.length = L →
      PrefInj s π → 2 * M2Delta.wcnt π v ≤ π.length + 1 from H _ s π rfl h
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
    intro s π hL h
    match π with
    | [] => simp [M2Delta.wcnt_nil]
    | a :: t =>
      rw [M2Delta.wcnt_cons']
      by_cases ha : a.eff.var = v
      · rw [if_pos ha]
        match t with
        | [] => rw [M2Delta.wcnt_nil]; simp
        | b :: t' =>
            have hb : ¬ (b.eff.var = v) := fun hbv => head_not_write h (ha.trans hbv.symm)
            have hwb : M2Delta.wcnt (b :: t') v = M2Delta.wcnt t' v := by
              rw [M2Delta.wcnt_cons', if_neg hb, Nat.add_zero]
            rw [hwb]
            have htail : PrefInj (step (step s a) b) t' :=
              prefInj_tail (a := b) (t := t') (prefInj_tail (a := a) (t := b :: t') h)
            have hL' : (a :: b :: t').length = L := hL
            have hlt : t'.length < L := by
              simp only [List.length_cons] at hL'
              omega
            have h2 := ihL t'.length hlt (step (step s a) b) t' rfl htail
            simp only [List.length_cons] at h2 ⊢
            omega
      · rw [if_neg ha]
        have hL' : (a :: t).length = L := hL
        have hlt : t.length < L := by
          simp only [List.length_cons] at hL'
          omega
        have h2 := ihL t.length hlt (step s a) t rfl (prefInj_tail (a := a) (t := t) h)
        simp only [List.length_cons] at h2 ⊢
        omega

/-! ### §4  The upper bound `2^(n-1)`, and its equality case -/

/-- **`2 * wcnt π v ≤ 2^n`** for a shortest plan: the pair bound plus the state-space count. -/
theorem two_mul_wcnt_le_two_pow {T : Task (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (hsol : T.Solves π) (hlen : π.length = minLen T) :
    2 * M2Delta.wcnt π v ≤ 2 ^ n := by
  have h1 := two_mul_wcnt_le v (prefInj_of_shortest hsol hlen)
  have h2 : π.length ≤ 2 ^ n - 1 := by
    rw [hlen]; exact ClassMax.minLen_le_two_pow_sub_one T ⟨π, hsol⟩
  have h3 : 0 < 2 ^ n := by positivity
  omega

/-- **THE FLIP-PROFILE UPPER BOUND.**  A shortest plan writes any one variable at most `2^(n-1)`
times.  This is the exact general answer to direction 5(a): no bound in terms of `n` alone can be
smaller, because the bound is attained at `n = 2` (`N2_attains`, and `N3_attains` at `n = 3`). -/
theorem wcnt_le_two_pow_sub_one {T : Task (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (hn : 1 ≤ n) (hsol : T.Solves π) (hlen : π.length = minLen T) :
    M2Delta.wcnt π v ≤ 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show M2Delta.wcnt π v ≤ 2 ^ m
  have h := two_mul_wcnt_le_two_pow (T := T) (π := π) v hsol hlen
  have hp : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ', Nat.mul_comm]
  rw [hp] at h
  omega

/-- **EQUALITY IS THE HAMILTONIAN CASE.**  If a shortest plan writes some variable `2^(n-1)` times,
it visits all `2^n` states, i.e. `minLen = 2^n - 1`.  So the bound of
`wcnt_le_two_pow_sub_one` is attained only by extremal (Hamiltonian) tasks. -/
theorem wcnt_eq_imp_hamiltonian {T : Task (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (hn : 1 ≤ n) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (heq : M2Delta.wcnt π v = 2 ^ (n - 1)) : π.length + 1 = 2 ^ n := by
  have h1 := two_mul_wcnt_le v (prefInj_of_shortest hsol hlen)
  have h2 : π.length + 1 ≤ 2 ^ n := by
    have h3 : π.length ≤ 2 ^ n - 1 := by
      rw [hlen]; exact ClassMax.minLen_le_two_pow_sub_one T ⟨π, hsol⟩
    have h4 : 0 < 2 ^ n := by positivity
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ', Nat.mul_comm]
  have heq' : M2Delta.wcnt π v = 2 ^ m := heq
  rw [hp] at h2
  omega

/-- The same statement in `minLen` form: writing a variable `2^(n-1)` times forces the class
maximum `minLen = 2^n - 1`.  (With addendum 282 — the trivial bound is attained only at `n ≤ 4` —
this says the profile bound `2^(n-1)` is NOT attained at `n = 5, 6` for any task.) -/
theorem minLen_eq_two_pow_sub_one_of_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (hsol : T.Solves π) (hlen : π.length = minLen T) (hn : 1 ≤ n)
    (heq : M2Delta.wcnt π v = 2 ^ (n - 1)) : minLen T = 2 ^ n - 1 := by
  have h := wcnt_eq_imp_hamiltonian v hn hsol hlen heq
  have h2 : 0 < 2 ^ n := by positivity
  omega

/-- **One below the bound for a non-Hamiltonian plan**: if the plan does not visit all `2^n` states,
every variable is written at most `2^(n-1) - 1` times.  (This is `two_mul_wcnt_le` plus
`|π| + 1 < 2^n`; it is how the `n = 3` case of the profile maximum closes.) -/
theorem wcnt_le_two_pow_sub_one_sub_one {T : Task (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (hn : 1 ≤ n) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hlt : π.length + 1 < 2 ^ n) : M2Delta.wcnt π v ≤ 2 ^ (n - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show M2Delta.wcnt π v ≤ 2 ^ m - 1
  have h1 := two_mul_wcnt_le v (prefInj_of_shortest hsol hlen)
  have hp : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ', Nat.mul_comm]
  rw [hp] at hlt
  have : 0 < 2 ^ m := by positivity
  omega

/-! ### §5  The lower side: the profile is `Θ` of the length -/

/-- **Some variable is written at least `length / n` times** (the profile is a partition of the
length, `M2Delta.sum_wcnt`). -/
theorem exists_wcnt_ge (π : List (Action (Fin n))) (hn : 0 < n) :
    ∃ v : Fin n, π.length ≤ n * M2Delta.wcnt π v := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun v => M2Delta.wcnt π v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨v, ?_⟩
  rw [← M2Delta.sum_wcnt π]
  calc ∑ w : Fin n, M2Delta.wcnt π w
      ≤ ∑ _w : Fin n, M2Delta.wcnt π v :=
        Finset.sum_le_sum (fun w _ => hv w (Finset.mem_univ w))
    _ = n * M2Delta.wcnt π v := by
        simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm]

/-- **The profile sandwich.**  For a shortest plan `π` of an `n`-variable task and any `v`:
`2 * wcnt π v ≤ |π| + 1`, and for some `v`: `|π| ≤ n * wcnt π v`.  So the flip profile
determines the length to within a factor `n/2` and no better. -/
theorem profile_sandwich {T : Task (Fin n)} {π : List (Action (Fin n))} (hn : 1 ≤ n)
    (hsol : T.Solves π) (hlen : π.length = minLen T) :
    (∀ v : Fin n, 2 * M2Delta.wcnt π v ≤ π.length + 1) ∧
      (∃ v : Fin n, π.length ≤ n * M2Delta.wcnt π v) :=
  ⟨fun v => two_mul_wcnt_le v (prefInj_of_shortest hsol hlen),
    exists_wcnt_ge π (by omega)⟩

/-- **A profile bound is a length bound.**  If every variable is written at most `k` times in a plan
of an `n`-variable task, the plan has length at most `n * k`. -/
theorem length_le_mul_of_wcnt_le {π : List (Action (Fin n))} {k : ℕ}
    (h : ∀ v : Fin n, M2Delta.wcnt π v ≤ k) : π.length ≤ n * k := by
  rw [← M2Delta.sum_wcnt π]
  calc ∑ v : Fin n, M2Delta.wcnt π v ≤ ∑ _v : Fin n, k :=
        Finset.sum_le_sum (fun v _ => h v)
    _ = n * k := by simp [Finset.sum_const, Finset.card_univ]

/-- **Direction 5(b), exactly.**  If a task has a shortest plan in which every variable is written at
most `n` times, then `minLen ≤ n²`.  Stated for a general bound `k`. -/
theorem minLen_le_mul_of_profile {T : Task (Fin n)} {π : List (Action (Fin n))} {k : ℕ}
    (hsol : T.Solves π) (hlen : π.length = minLen T)
    (h : ∀ v : Fin n, M2Delta.wcnt π v ≤ k) : minLen T ≤ n * k := by
  rw [← hlen]
  exact length_le_mul_of_wcnt_le h

/-- The concrete form: `max_v wcnt ≤ n` in a shortest plan gives `minLen ≤ n²`. -/
theorem minLen_le_sq_of_profile {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T)
    (h : ∀ v : Fin n, M2Delta.wcnt π v ≤ n) : minLen T ≤ n * n :=
  minLen_le_mul_of_profile hsol hlen h

/-- **A profile bound IS a length bound, rescaled by `n`** (one direction).  `max_v wcnt ≤ p` in a
shortest plan gives `minLen ≤ n · p`. -/
theorem profile_imp_length (p : ℕ → ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ v : Fin n, M2Delta.wcnt π v ≤ p n) :
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ n * p n := by
  intro n T hsol
  obtain ⟨π, hπ, hlen, hw⟩ := h n T hsol
  exact minLen_le_mul_of_profile (k := p n) hπ hlen hw

/-- **And back, with the same loss**: a length bound `p` gives the profile bound `n · p`
(`wcnt ≤ |π| = minLen`).  The two forms differ by exactly one factor of `n`, so a profile bound is
the length question RECALED, not a weakening of it. -/
theorem length_imp_profile (p : ℕ → ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ p n) :
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ v : Fin n, M2Delta.wcnt π v ≤ n * p n := by
  intro n T hsol
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  refine ⟨π, hπ, hlen, fun v => ?_⟩
  have hw : M2Delta.wcnt π v ≤ π.length :=
    List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
  have hb := h n T hsol
  rcases Nat.lt_or_ge n 1 with h0 | h1
  · exact absurd v.isLt (by omega)
  · have hmul : p n ≤ n * p n := by
      have h2 : p n * 1 ≤ p n * n := Nat.mul_le_mul_left _ (by omega)
      rwa [Nat.mul_one, Nat.mul_comm (p n) n] at h2
    omega

/-- `m ↦ m * f m` is polynomial when `f` is. -/
theorem isPoly_mul_id {f : ℕ → ℕ} (hf : Witness.IsPoly f) :
    Witness.IsPoly (fun m => m * f m) := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨C, k + 1, fun m => ?_⟩
  have h1 : f m ≤ C * (m + 1) ^ k := hC m
  calc m * f m ≤ (m + 1) * (C * (m + 1) ^ k) := Nat.mul_le_mul (Nat.le_succ m) h1
    _ = C * (m + 1) ^ (k + 1) := by rw [Nat.pow_succ]; ring

/-- **THE FLIP-PROFILE FORM OF `PolyPlans`.**  `PolyPlans` holds iff some polynomial bounds
`max_v wcnt π v` over the shortest plans of every solvable task.  So direction 5's question is a
*reformulation* of the length question (the profile bound is the length bound divided by `n`), and
a profile bound is worth exactly what a length bound is worth — no less, and no more. -/
theorem polyPlans_iff_profile :
    Witness.PolyPlans ↔
      ∃ p : ℕ → ℕ, Witness.IsPoly p ∧
        ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
          ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
            ∀ v : Fin n, M2Delta.wcnt π v ≤ p n := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun n T hsol => ?_⟩
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hw : M2Delta.wcnt π v ≤ π.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
    obtain ⟨σ, hσ, hσlen⟩ := h n T hsol
    have := minLen_le hσ
    omega
  · rintro ⟨p, hp, h⟩
    refine ⟨fun n => n * p n, isPoly_mul_id hp, fun n T hsol => ?_⟩
    have hb := profile_imp_length p h n T hsol
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
    exact ⟨π, hπ, by rw [hlen]; exact hb⟩

/-! ### §6  The bound is attained, and it is not attained by the tree's `n = 3` record -/

/-- **The bound `2^(n-1)` is attained at `n = 2`**: `ClassMax`'s extremal 2-variable task has
`minLen = 3` and a shortest plan writing variable `0` exactly `2 = 2^(2-1)` times. -/
theorem N2_attains : ∃ (T : Task (Fin 2)) (π : List (Action (Fin 2))) (v : Fin 2),
    T.Solves π ∧ π.length = minLen T ∧ M2Delta.wcnt π v = 2 ^ (2 - 1) :=
  ⟨ClassMax.N2.T, ClassMax.N2.plan, 0, ClassMax.N2.plan_solves,
    by rw [ClassMax.N2.plan_len, ClassMax.N2.T_minLen], by decide⟩

/-- The `n = 3` bound `4 = 2^(3-1)` is NOT attained by `ClassMax`'s extremal 3-variable task
(`minLen = 7 = 2^3 - 1`, so a Hamiltonian shortest plan exists, but its profile is `3, 2, 2`).
Attainment is therefore a real extra condition, not a consequence of extremality. -/
theorem N3_profile_not_attains :
    (∀ v : Fin 3, M2Delta.wcnt ClassMax.N3.plan v ≤ 3) ∧
      (∀ v : Fin 3, M2Delta.wcnt ClassMax.N3.plan v ≠ 2 ^ (3 - 1)) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The `n = 4` analogue: `ClassMax`'s extremal 4-variable task has `minLen = 15 = 2^4 - 1`, and its
shortest plan has profile `5, 4, 4, 2` — max `5`, well below `8 = 2^(4-1)`.  (The exhaustive
enumeration of the 96 realisable Hamiltonian orderings of `Q_4` says EVERY extremal 4-variable task
has profile max exactly 5, so `2^(n-1)` is not attained at `n = 4` either.) -/
theorem N4_profile :
    (∀ v : Fin 4, M2Delta.wcnt ClassMax.N4.plan v ≤ 5) ∧
      (∀ v : Fin 4, M2Delta.wcnt ClassMax.N4.plan v ≠ 2 ^ (4 - 1)) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The profile bound is strictly below the trivial length bound: `2^(n-1) < 2^n` for `n ≥ 1`. -/
theorem two_pow_sub_one_lt_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) < 2 ^ n := by
  match n with
  | 0 => omega
  | m + 1 =>
    show 2 ^ m < 2 ^ m * 2
    have : 0 < 2 ^ m := by positivity
    omega

/-- **The `n = 6` calibration, machine-checked.**  `Path6`'s shortest plan (39 steps = `minLen`,
`Path6.T_minLen`) writes some variable exactly 10 times and every variable at least 5 times.  So on
the record's extremal `n = 6` instance the profile is `(10, …, 5)`, i.e. `1.67n` at the top and
`0.83n` at the bottom, far from `2^(n-1) = 32`.  (Computation says the multiset is `10,7,6,6,5,5`
for ALL 486 shortest plans of `Path6`; only this plan is machine-checked here.) -/
theorem Path6_profile :
    (∀ v : Fin 6, M2Delta.wcnt Path6.plan v ≤ 10) ∧
      (∃ v : Fin 6, M2Delta.wcnt Path6.plan v = 10) ∧
      (∀ v : Fin 6, 5 ≤ M2Delta.wcnt Path6.plan v) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **The `n = 7` calibration, machine-checked.**  `Path7`'s shortest plan (49 steps = `minLen`)
writes some variable exactly 10 times, every variable at least 3 times.  (Computation: the multiset
`10,9,8,7,6,6,3` for all 29 760 shortest plans.) -/
theorem Path7_profile :
    (∀ v : Fin 7, M2Delta.wcnt Path7.plan v ≤ 10) ∧
      (∃ v : Fin 7, M2Delta.wcnt Path7.plan v = 10) ∧
      (∀ v : Fin 7, 3 ≤ M2Delta.wcnt Path7.plan v) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### §7  Audit -/

#print axioms prefInj_of_shortest
#print axioms prefInj_tail
#print axioms head_not_write
#print axioms two_mul_wcnt_le
#print axioms two_mul_wcnt_le_two_pow
#print axioms wcnt_le_two_pow_sub_one
#print axioms wcnt_eq_imp_hamiltonian
#print axioms minLen_eq_two_pow_sub_one_of_wcnt
#print axioms wcnt_le_two_pow_sub_one_sub_one
#print axioms exists_wcnt_ge
#print axioms profile_sandwich
#print axioms length_le_mul_of_wcnt_le
#print axioms minLen_le_mul_of_profile
#print axioms minLen_le_sq_of_profile
#print axioms profile_imp_length
#print axioms length_imp_profile
#print axioms isPoly_mul_id
#print axioms polyPlans_iff_profile
#print axioms N2_attains
#print axioms N3_profile_not_attains
#print axioms N4_profile
#print axioms Path6_profile
#print axioms Path7_profile
#print axioms two_pow_sub_one_lt_two_pow

end FlipProfile
end Strips11
