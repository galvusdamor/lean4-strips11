/-
  DIRECTION 1 (`CoreRank` with a charged reset set), member m3, swarm `smw9moj3f`.

  WHAT THIS FILE DOES.

  (1) THE FRAMEWORK.  `CoreRank.minLen_le_of_unipolar_core` proves

        minLen T <= (|U|+1) * sum_{v not in U} rho v + |U|

      for a set `U` of UNIPOLAR variables whose complement's dependency digraph is acyclic.  The
      proof has two independent ingredients: (a) the rank argument off `U`, and (b) `U` is written
      at most `|U|` times in a shortest plan (unipolarity + no-op-freeness).  Here they are
      separated: for ANY set `S` and ANY rank `rho` that increases on every action whose effect
      lies outside `S`,

        length_le_of_shortest_rank_off :  Solves T pi -> |pi| = minLen T ->
              |pi| <= (q + 1) * (sum_{v in effVars (brTask T S)} rho v) + q ,   q = #(S-writes of pi)

      and at class level, `minLen_le_of_rank_off` with any bound `Q` on the number of `S`-writes of
      a shortest plan.  `minLen_le_of_unipolar_core'` recovers `CoreRank`'s theorem from it
      (`Q = |U|`), and `minLen_le_of_unipolar_core''` recovers its exact statement (rank sum over
      the complement of `U`), so nothing is lost.

      HOW MUCH WIDER IS IT?  NOT WIDER IN ITS HYPOTHESIS, and that is machine-checked in §7:
      `acyclicD_brTask_iff : AcyclicD (brTask T S) ↔ AcyclicD (coreTask T S)` and
      `ranked_brTask_iff : (∃ ρ, Ranked (brTask T S) ρ) ↔ AcyclicD (coreTask T S)`.  A rank off `S`
      exists exactly when `CoreRank`'s core is acyclic, so no choice of `S`, rank or extension can
      relax the class hypothesis.  What the framework adds is (i) the conclusion in terms of the
      ACTUAL number `q` of `S`-writes instead of `|U|`, so that ANY available count can be used
      (`CoreRank` only ever had unipolarity), and (ii) an arbitrary `ρ`, so the rank is no longer
      forced to be `rhoStar` of the core and the bound can be strictly smaller.

      THE FRONTIER OBLIGATION IS THUS EXACTLY `Q`, and by §7 nothing else is: bound the number of
      writes to a set on which the rank is allowed to fail.  `CoreRank` gets `Q = |U|` from
      unipolarity; nothing in this file gets a polynomial `Q` for a set containing a LIVE
      opposite-polarity 2-cycle, and §6 says exactly why (an acyclic rank on `V \ S` cannot see
      `S`-writes at all: the only handle is `2^|S|` per MAXIMAL run, and the number of runs is
      invisible to the rank, while between two runs the rank restarts).

  (2) THE ONE CLASS WHERE AN OPPOSITE-POLARITY 2-CYCLE IS CHARGED EXACTLY: when it FEEDS NOTHING.
      If no action outside `S` reads `S` and the goal avoids `S`, the `S`-writes can be DELETED from
      any plan (`run_filter_off`: deleting them changes no value outside `S`, with no validity
      hypothesis), so

        minLen_le_of_ignorable :  ... -> minLen T <= sum_{v in effVars (brTask T S)} rho v

      with `S` arbitrary -- in particular `S` may be an opposite-polarity 2-cycle of the dependency
      digraph, so `D` is cyclic and `ACap` does not apply.

  (3) THE LOOP-DELETION ENGINE (`run_erase_mid`, `valid_erase_mid`, `run_ne_of_shortest`): a shortest
      plan never returns to a state it has already been in.  It gives "the `S`-part of the state
      cannot repeat while only `S` is written", i.e. `2^|S|` per MAXIMAL RUN of `S`-writes -- not a
      global bound.  Hence an acyclic rank on `V \ S` cannot bound `S`-writes: the number of runs is
      not seen by that rank at all, while between two runs the rank restarts.  That is exactly the
      gap between `CoreRank` and the frontier.

  SCOPE, stated with the theorems so that it cannot be quoted for more:
  * `minLen_le_of_ignorable` is a class bound only where the cycle is DEAD.  It does not contain
    `T n`, `gateT`, `P n`, the engine or the value-conserving records: in each of them the cycle is
    READ from outside its own two variables, which is precisely the hypothesis that fails.  It
    therefore does NOT give `PolyPlans` and does NOT bound any extremal family.
  * `minLen_le_of_rank_off` is a reduction, not an unconditional bound: it says the whole question
    for a class is the number of `S`-writes of a shortest plan.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.CoreRank
import Strips11.TwoGoalAll

set_option maxHeartbeats 1600000

namespace Strips11
namespace ResetRank

open Strips11.CoreRank
open Strips11.ACap

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §0  The value of a variable depends only on the plan and that variable's initial value -/

theorem step_other' (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v ≠ a.eff.var) :
    step s a v = s v := by
  simp only [step]
  exact State.set_other s a.eff h

theorem step_same' (s : State (Fin n)) (a : Action (Fin n)) :
    step s a a.eff.var = a.eff.val := by
  simp only [step]
  exact State.set_same s a.eff

/-- **No side conditions at all.**  The value of `v` after running `σ` from `s` is either `s v` (if
no step of `σ` writes `v`) or the value written by the LAST step of `σ` that writes `v`.  Both are
syntactic in `σ`, so any two states agreeing at `v` give the same value. -/
theorem run_congr_one {s t : State (Fin n)} {v : Fin n} (h : s v = t v) :
    ∀ (σ : List (Action (Fin n))), run s σ v = run t σ v := by
  intro σ
  induction σ generalizing s t with
  | nil => exact h
  | cons a u ih =>
      refine ih ?_
      by_cases hv : v = a.eff.var
      · subst hv
        rw [step_same', step_same']
      · rw [step_other' s a hv, step_other' t a hv]
        exact h

/-- Dropping the steps that write into `S` does not change the value of any variable outside `S`.
Again no validity hypothesis is needed. -/
theorem run_filter_off {S : Finset (Fin n)} :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)) (v : Fin n), v ∉ S →
      run s (π.filter (fun a => a.eff.var ∉ S)) v = run s π v := by
  intro π
  induction π with
  | nil => intro s v _; rfl
  | cons a t ih =>
      intro s v hv
      by_cases ha : a.eff.var ∈ S
      · rw [List.filter_cons, if_neg (by simpa using ha)]
        rw [ih s v hv]
        show run s t v = run (step s a) t v
        refine (run_congr_one ?_ t).symm
        have hne : v ≠ a.eff.var := fun hh => hv (by rw [hh]; exact ha)
        exact step_other' s a hne
      · rw [List.filter_cons, if_pos (by simpa using ha)]
        exact ih (step s a) v hv

/-! ### §1  Deleting a loop from a plan -/

/-- If a plan returns to the state it started from after `σ₂`, the middle stretch can be deleted. -/
theorem run_erase_mid {s : State (Fin n)} {σ₁ σ₂ σ₃ : List (Action (Fin n))}
    (h : run s (σ₁ ++ σ₂) = run s σ₁) :
    run s (σ₁ ++ σ₂ ++ σ₃) = run s (σ₁ ++ σ₃) := by
  calc run s (σ₁ ++ σ₂ ++ σ₃) = run (run s (σ₁ ++ σ₂)) σ₃ := by rw [Bounds.run_append]
    _ = run (run s σ₁) σ₃ := by rw [h]
    _ = run s (σ₁ ++ σ₃) := by rw [Bounds.run_append]

/-- Validity survives the deletion of a loop. -/
theorem valid_erase_mid {T : Task (Fin n)} {s : State (Fin n)} {σ₁ σ₂ σ₃ : List (Action (Fin n))}
    (hval : T.Valid s (σ₁ ++ σ₂ ++ σ₃)) (h : run s (σ₁ ++ σ₂) = run s σ₁) :
    T.Valid s (σ₁ ++ σ₃) := by
  rw [Bounds.valid_append] at hval
  obtain ⟨h12, h3⟩ := hval
  rw [Bounds.valid_append] at h12
  obtain ⟨h1, -⟩ := h12
  rw [h] at h3
  rw [Bounds.valid_append]
  exact ⟨h1, h3⟩

/-- **A shortest plan never returns to a state it has already been in.**  (Decomposition form; this
is the engine behind every "the `S`-part cannot repeat" statement.) -/
theorem run_ne_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    {σ₁ σ₂ : List (Action (Fin n))} (hdec : π = σ₁ ++ σ₂) (hne : σ₂ ≠ []) :
    run T.init σ₁ ≠ run T.init (σ₁ ++ σ₂) := by
  intro h
  have hval : T.Valid T.init (σ₁ ++ σ₂) := by rw [← hdec]; exact hsol.1
  have hval' : T.Valid T.init σ₁ :=
    ((Bounds.valid_append T T.init σ₁ σ₂).mp hval).1
  have hgoal : ∀ l ∈ T.goal, (run T.init σ₁).Sat l := by
    intro l hl
    have h1 := hsol.2 l hl
    rw [hdec] at h1
    show run T.init σ₁ l.var = l.val
    rw [h]
    exact h1
  have hmin := Witness.minLen_le (T := T) ⟨hval', hgoal⟩
  rw [← hlen, hdec, List.length_append] at hmin
  have hpos : 0 < σ₂.length := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    exact hne (List.length_eq_zero_iff.mp h)
  omega

/-! ### §2  The rank-with-resets framework -/

/-- The `S`-free bound, with an ARBITRARY rank.  This is `CoreRank.minLen_le_sum_rho_acts` with
`rho := rho T U` replaced by any `ρ` ranking `brTask T S`. -/
theorem minLen_le_sum_rank_acts {T' : Task (Fin n)} {T : Task (Fin n)} {S : Finset (Fin n)}
    {ρ : Fin n → ℕ} (hacts : T'.acts = (brTask T S).acts) (hρ : Ranked (brTask T S) ρ)
    (hsol : T'.Solvable) :
    Witness.minLen T' ≤ ∑ v ∈ effVars (brTask T S), ρ v := by
  have hrank : Ranked T' ρ := fun a ha => hρ a (hacts ▸ ha)
  have h1 := minLen_le_sum_rank T' hsol hrank
  refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro v hv
    rw [mem_effVars] at hv ⊢
    obtain ⟨a, ha, hav⟩ := hv
    exact ⟨a, hacts ▸ ha, hav⟩
  · intro v _ _; exact Nat.zero_le _

/-- The first stretch of a shortest plan (before the first `S`-write) is bounded by the rank sum.
`CoreRank.prefix_le` with an arbitrary rank. -/
theorem prefix_le {T : Task (Fin n)} {S : Finset (Fin n)} {ρ : Fin n → ℕ}
    (hρ : Ranked (brTask T S) ρ)
    {s : State (Fin n)} {π₁ : List (Action (Fin n))} {c : Action (Fin n)}
    {π₂ : List (Action (Fin n))}
    (hsolves : SolvesFrom T s (π₁ ++ c :: π₂))
    (hshort : (π₁ ++ c :: π₂).length = Witness.minLen (shiftT T s))
    (hWB1 : ∀ a ∈ π₁, a.eff.var ∉ S) :
    π₁.length ≤ ∑ v ∈ effVars (brTask T S), ρ v := by
  set s1 : State (Fin n) := run s π₁ with hs1
  have hval1 : T.Valid s π₁ := ((Bounds.valid_append T s π₁ (c :: π₂)).mp hsolves.1).1
  have hbr1 : (brTask T S).Valid s π₁ := valid_brTask_of hval1 hWB1
  have hbr1' : (preT T S s s1).Valid s π₁ := preT_valid.mpr hbr1
  have hgoal1 : ∀ l ∈ (preT T S s s1).goal, (run s π₁).Sat l := by
    intro l hl
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hl
    rw [← hv]
  have hsolv : (preT T S s s1).Solvable := ⟨π₁, hbr1', hgoal1⟩
  have hub : Witness.minLen (preT T S s s1) ≤ π₁.length :=
    Witness.minLen_le ⟨hbr1', hgoal1⟩
  have hlb : π₁.length ≤ Witness.minLen (preT T S s s1) := by
    by_contra hcon
    have hlt : Witness.minLen (preT T S s s1) < π₁.length := by omega
    obtain ⟨τ, hτ, hlenτ⟩ := Witness.minLen_spec hsolv
    have hrunτ : run s τ = s1 := run_eq_of_preT_solves hτ
    have hvalτ : T.Valid s τ := valid_mono_acts brTask_acts_subset (preT_valid.mp hτ.1)
    have hvalc : T.Valid (run s π₁) (c :: π₂) :=
      ((Bounds.valid_append T s π₁ (c :: π₂)).mp hsolves.1).2
    have hval' : T.Valid s (τ ++ c :: π₂) := by
      rw [Bounds.valid_append]
      exact ⟨hvalτ, by rw [hrunτ]; rw [hs1]; exact hvalc⟩
    have hrun' : run s (τ ++ c :: π₂) = run s (π₁ ++ c :: π₂) := by
      rw [Bounds.run_append, Bounds.run_append, hrunτ, hs1]
    have hS : SolvesFrom T s (τ ++ c :: π₂) := by
      refine ⟨hval', ?_⟩
      intro l hl
      rw [hrun']
      exact hsolves.2 l hl
    have hsolves' : (shiftT T s).Solves (τ ++ c :: π₂) := solvesFrom_iff.mp hS
    have hmin := Witness.minLen_le hsolves'
    rw [← hshort] at hmin
    simp at hmin
    omega
  calc π₁.length = Witness.minLen (preT T S s s1) := le_antisymm hlb hub
    _ ≤ ∑ v ∈ effVars (brTask T S), ρ v := minLen_le_sum_rank_acts preT_acts hρ hsolv

/-- **The main counting induction, with an arbitrary rank.**  `CoreRank.main_aux` with `rho T U`
replaced by `ρ`, and the count of `S`-writes kept symbolic. -/
theorem main_aux (T : Task (Fin n)) (S : Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : Ranked (brTask T S) ρ) :
    ∀ (j : ℕ) (s : State (Fin n)) (π : List (Action (Fin n))),
      SolvesFrom T s π → π.length = Witness.minLen (shiftT T s) →
      (π.filter (fun a => a.eff.var ∈ S)).length ≤ j →
      π.length ≤ (j + 1) * (∑ v ∈ effVars (brTask T S), ρ v) + j := by
  intro j
  induction j with
  | zero =>
      intro s π hS hshort hcnt
      have hempty : π.filter (fun a => a.eff.var ∈ S) = [] := by
        rw [← List.length_eq_zero_iff]; omega
      have hWB : ∀ a ∈ π, a.eff.var ∉ S := by
        intro a ha
        have hh := (List.filter_eq_nil_iff.mp hempty) a ha
        simpa using hh
      have hbr : (brTask T S).Valid s π := valid_brTask_of hS.1 hWB
      have hsolv' : (shiftT (brTask T S) s).Solvable :=
        ⟨π, shiftT_valid.mpr hbr, fun l hl => hS.2 l hl⟩
      have h1 : Witness.minLen (shiftT T s) ≤ Witness.minLen (shiftT (brTask T S) s) :=
        minLen_shift_mono s brTask_acts_subset rfl hsolv'
      have h2 : Witness.minLen (shiftT (brTask T S) s) ≤ ∑ v ∈ effVars (brTask T S), ρ v :=
        minLen_le_sum_rank_acts (T' := shiftT (brTask T S) s) rfl hρ hsolv'
      omega
  | succ j ih =>
      intro s π hS hshort hcnt
      by_cases hnil : π.filter (fun a => a.eff.var ∈ S) = []
      · have hWB : ∀ a ∈ π, a.eff.var ∉ S := by
          intro a ha
          have hh := (List.filter_eq_nil_iff.mp hnil) a ha
          simpa using hh
        have hbr : (brTask T S).Valid s π := valid_brTask_of hS.1 hWB
        have hsolv' : (shiftT (brTask T S) s).Solvable :=
          ⟨π, shiftT_valid.mpr hbr, fun l hl => hS.2 l hl⟩
        have h1 : Witness.minLen (shiftT T s) ≤ Witness.minLen (shiftT (brTask T S) s) :=
          minLen_shift_mono s brTask_acts_subset rfl hsolv'
        have h2 : Witness.minLen (shiftT (brTask T S) s) ≤ ∑ v ∈ effVars (brTask T S), ρ v :=
          minLen_le_sum_rank_acts (T' := shiftT (brTask T S) s) rfl hρ hsolv'
        have hSp : π.length ≤ ∑ v ∈ effVars (brTask T S), ρ v := by omega
        have harith : (j + 1 + 1) * (∑ v ∈ effVars (brTask T S), ρ v)
            = (j + 1) * (∑ v ∈ effVars (brTask T S), ρ v)
              + ∑ v ∈ effVars (brTask T S), ρ v := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · obtain ⟨c, rest, hf⟩ : ∃ c rest, π.filter (fun a => a.eff.var ∈ S) = c :: rest := by
          cases hfl : π.filter (fun a => a.eff.var ∈ S) with
          | nil => exact absurd hfl hnil
          | cons c rest => exact ⟨c, rest, rfl⟩
        obtain ⟨π₁, π₂, hπ, hf1, hf2⟩ :=
          filter_eq_append_cons (π := π) (p := (fun a => a.eff.var ∈ S)) (L₁ := [])
            (b := c) (L₂ := rest) (by simp [hf])
        have hcS : c.eff.var ∈ S := by
          have hmem : c ∈ π.filter (fun a => a.eff.var ∈ S) := by rw [hf]; simp
          simpa using (List.mem_filter.mp hmem).2
        have hWB1 : ∀ a ∈ π₁, a.eff.var ∉ S := by
          intro a ha
          have hh := (List.filter_eq_nil_iff.mp hf1) a ha
          simpa using hh
        have hS' : SolvesFrom T s (π₁ ++ c :: π₂) := hπ ▸ hS
        have hshort' : (π₁ ++ c :: π₂).length = Witness.minLen (shiftT T s) := hπ ▸ hshort
        have hpre := prefix_le hρ hS' hshort' hWB1
        have hv2 : T.Valid (run s (π₁ ++ [c])) π₂ := by
          have h1 : T.Valid s (π₁ ++ c :: π₂) := hS'.1
          rw [show π₁ ++ c :: π₂ = (π₁ ++ [c]) ++ π₂ from by simp,
            Bounds.valid_append] at h1
          exact h1.2
        have hg2 : ∀ l ∈ T.goal, (run (run s (π₁ ++ [c])) π₂).Sat l := by
          intro l hl
          have h1 := hS'.2 l hl
          rw [show π₁ ++ c :: π₂ = (π₁ ++ [c]) ++ π₂ from by simp, Bounds.run_append] at h1
          exact h1
        have hshort2 : π₂.length = Witness.minLen (shiftT T (run s (π₁ ++ [c]))) :=
          suffix_short hS' hshort'
        have hcnt2 : (π₂.filter (fun a => a.eff.var ∈ S)).length ≤ j := by
          have hlen : (π.filter (fun a => a.eff.var ∈ S)).length
              = (π₂.filter (fun a => a.eff.var ∈ S)).length + 1 := by
            rw [hπ, List.filter_append, hf1, List.filter_cons]
            rw [if_pos (by simpa using hcS)]
            simp
          omega
        have hih := ih (run s (π₁ ++ [c])) π₂ ⟨hv2, hg2⟩ hshort2 hcnt2
        have hlen : π.length = π₁.length + 1 + π₂.length := by
          rw [hπ]; simp only [List.length_append, List.length_cons]; omega
        have harith : (j + 1 + 1) * (∑ v ∈ effVars (brTask T S), ρ v)
            = (j + 1) * (∑ v ∈ effVars (brTask T S), ρ v)
              + ∑ v ∈ effVars (brTask T S), ρ v := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **Every shortest plan, in the form of its own `S`-write count.** -/
theorem length_le_of_shortest_rank_off (T : Task (Fin n)) (hT : T.Solvable)
    (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    π.length ≤ ((π.filter (fun a => a.eff.var ∈ S)).length + 1)
      * (∑ v ∈ effVars (brTask T S), ρ v) + (π.filter (fun a => a.eff.var ∈ S)).length := by
  have hS : SolvesFrom T T.init π := ⟨hsol.1, hsol.2⟩
  have hsh : π.length = Witness.minLen (shiftT T T.init) := hlen
  exact main_aux T S ρ hρ _ T.init π hS hsh le_rfl

/-- **THE FRAMEWORK: the class bound, conditional on the `S`-write count alone.**  For any set `S`
and any rank `ρ` off `S`, if every shortest plan of a solvable `T` writes `S` at most `Q` times,
then `minLen T <= (Q+1) * Σρ + Q`.  This is `CoreRank.minLen_le_of_unipolar_core` with its two
ingredients separated: `CoreRank` is the case `S = U`, `ρ = rho T U`, `Q = |U|`. -/
theorem minLen_le_of_rank_off (T : Task (Fin n)) (hT : T.Solvable)
    (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ) (Q : ℕ)
    (hQ : ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T →
      (π.filter (fun a => a.eff.var ∈ S)).length ≤ Q) :
    Witness.minLen T ≤ (Q + 1) * (∑ v ∈ effVars (brTask T S), ρ v) + Q := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec hT
  have h1 := length_le_of_shortest_rank_off T hT S ρ hρ hsol hlen
  have h2 := hQ π hsol hlen
  have h3 : (π.filter (fun a => a.eff.var ∈ S)).length + 1 ≤ Q + 1 := by omega
  have h4 : ((π.filter (fun a => a.eff.var ∈ S)).length + 1)
      * (∑ v ∈ effVars (brTask T S), ρ v)
      ≤ (Q + 1) * (∑ v ∈ effVars (brTask T S), ρ v) :=
    Nat.mul_le_mul_right _ h3
  rw [← hlen]
  omega

/-- **`CoreRank` recovered** (`Q = |U|` from unipolarity), with the rank sum over the effect
variables of the `U`-free task -- which is *stronger* than `CoreRank`'s form, since it omits
variables of the complement that are never written. -/
theorem minLen_le_of_unipolar_core' (T : Task (Fin n)) (hT : T.Solvable) (U : Finset (Fin n))
    (hU : ∀ v ∈ U, Bip.Unipolar T v) (hac : AcyclicD (coreTask T U)) :
    Witness.minLen T ≤ (U.card + 1) * (∑ v ∈ effVars (brTask T U), rho T U v) + U.card := by
  refine minLen_le_of_rank_off T hT U (rho T U) (ranked_brTask hac) U.card ?_
  intro π hsol hlen
  refine Bip.filtered_le_card U π ?_
  intro v hv
  exact Bip.writes_le_one_of_unipolar (hU v hv) hsol.1
    (DetEffect.noOpFree_of_shortest hsol hlen)

/-- The exact statement of `CoreRank.minLen_le_of_unipolar_core` (rank sum over the complement of
`U`), derived from the framework -- the consistency check that the framework is a genuine
generalization and not a parallel story. -/
theorem minLen_le_of_unipolar_core'' (T : Task (Fin n)) (hT : T.Solvable) (U : Finset (Fin n))
    (hU : ∀ v ∈ U, Bip.Unipolar T v) (hac : AcyclicD (coreTask T U)) :
    Witness.minLen T ≤ (U.card + 1) * (∑ v ∈ Bset U, rho T U v) + U.card := by
  have h1 := minLen_le_of_unipolar_core' T hT U hU hac
  have hsub : effVars (brTask T U) ⊆ Bset U := by
    intro v hv
    rw [mem_effVars] at hv
    obtain ⟨a, ha, hav⟩ := hv
    rw [mem_Bset, ← hav]
    exact (mem_brTask.mp ha).2
  have hsum : (∑ v ∈ effVars (brTask T U), rho T U v) ≤ ∑ v ∈ Bset U, rho T U v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => Nat.zero_le _)
  have h2 : (U.card + 1) * (∑ v ∈ effVars (brTask T U), rho T U v) + U.card
      ≤ (U.card + 1) * (∑ v ∈ Bset U, rho T U v) + U.card := by
    have := Nat.mul_le_mul_left (U.card + 1) hsum
    omega
  omega

/-! ### §3  Validity after deleting the `S`-writes -/

/-- A plan whose steps read only outside `S` has the same validity from two states that agree off
`S`. -/
theorem valid_congr_off {T : Task (Fin n)} {S : Finset (Fin n)} {s t : State (Fin n)}
    (h : ∀ v, v ∉ S → s v = t v) :
    ∀ (σ : List (Action (Fin n))), (∀ a ∈ σ, a.pre.var ∉ S) → (T.Valid s σ ↔ T.Valid t σ) := by
  intro σ
  induction σ generalizing s t with
  | nil => intro _; exact Iff.rfl
  | cons a u ih =>
      intro hpre
      have ha : a.pre.var ∉ S := hpre a (by simp)
      have hpre' : ∀ b ∈ u, b.pre.var ∉ S := fun b hb => hpre b (by simp [hb])
      have hsat : s.Sat a.pre ↔ t.Sat a.pre := by
        show s a.pre.var = a.pre.val ↔ t a.pre.var = a.pre.val
        rw [h a.pre.var ha]
      have hstep : ∀ v, v ∉ S → (step s a) v = (step t a) v := by
        intro v hv
        by_cases hva : v = a.eff.var
        · subst hva; rw [step_same', step_same']
        · rw [step_other' s a hva, step_other' t a hva]; exact h v hv
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) u) ↔
        (a ∈ T.acts ∧ t.Sat a.pre ∧ T.Valid (step t a) u)
      exact and_congr Iff.rfl (and_congr hsat (ih hstep hpre'))

/-- Deleting the `S`-writes from a valid plan leaves a valid plan for the task whose action set is
`brTask T S`. -/
theorem valid_filter_off {T : Task (Fin n)} {S : Finset (Fin n)} :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), T.Valid s π →
      (∀ a ∈ π, a.eff.var ∉ S → a.pre.var ∉ S) →
      (brTask T S).Valid s (π.filter (fun a => a.eff.var ∉ S)) := by
  intro π
  induction π with
  | nil => intro s _ _; trivial
  | cons a t ih =>
      intro s hval hread
      obtain ⟨hmem, hsat, hrest⟩ := hval
      have hread' : ∀ b ∈ t, b.eff.var ∉ S → b.pre.var ∉ S :=
        fun b hb => hread b (List.mem_cons_of_mem a hb)
      by_cases ha : a.eff.var ∈ S
      · rw [List.filter_cons, if_neg (by simpa using ha)]
        have ih' := ih (step s a) hrest hread'
        have hstep : ∀ v, v ∉ S → s v = (step s a) v := by
          intro v hv
          have hne : v ≠ a.eff.var := fun hh => hv (by rw [hh]; exact ha)
          exact (step_other' s a hne).symm
        refine (valid_congr_off (T := brTask T S) (S := S) hstep
          (t.filter (fun a => a.eff.var ∉ S)) ?_).mpr ih'
        intro b hb
        have hbt : b ∈ t := (List.mem_filter.mp hb).1
        have hbS : b.eff.var ∉ S := by simpa using (List.mem_filter.mp hb).2
        exact hread' b hbt hbS
      · rw [List.filter_cons, if_pos (by simpa using ha)]
        refine ⟨?_, hsat, ih (step s a) hrest hread'⟩
        rw [mem_brTask]
        exact ⟨hmem, ha⟩

/-- If nothing outside `S` reads `S` and the goal avoids `S`, then the `S`-free task is solvable from
the same initial state and with the same goal. -/
theorem solvable_shift_brTask {T : Task (Fin n)} {S : Finset (Fin n)} (hT : T.Solvable)
    (hgoal : ∀ l ∈ T.goal, l.var ∉ S)
    (hread : ∀ a ∈ T.acts, a.eff.var ∉ S → a.pre.var ∉ S) :
    (shiftT (brTask T S) T.init).Solvable := by
  obtain ⟨π, hsol, -⟩ := Witness.minLen_spec hT
  have hval := valid_filter_off π T.init hsol.1
    (fun a ha hS => hread a (Witness.valid_imp_mem_acts hsol.1 a ha) hS)
  refine ⟨π.filter (fun a => a.eff.var ∉ S), hval, ?_⟩
  intro l hl
  have hl' : l.var ∉ S := hgoal l hl
  have hsat := hsol.2 l hl
  show (run T.init (π.filter (fun a => a.eff.var ∉ S))) l.var = l.val
  rw [run_filter_off π T.init l.var hl']
  exact hsat

/-- **A DEAD OPPOSITE-POLARITY 2-CYCLE IS FREE.**  Let `S` be any set of variables -- in particular
one containing an opposite-polarity 2-cycle of the dependency digraph, so `D` may be cyclic and
`ACap` does not apply -- and suppose

  (i) no action outside `S` reads a variable of `S` (`hread`),
  (ii) the goal avoids `S` (`hgoal`),
  (iii) `ρ` ranks every action whose effect lies outside `S` (`hρ`).

Then `minLen T <= Σ_{v in effVars (brTask T S)} ρ v`.  No unipolarity, no acyclicity of `D`, and no
bound on how often `S` is written: the `S`-writes are deleted outright, and `run_filter_off` says
that changes no value outside `S`. -/
theorem minLen_le_of_ignorable (T : Task (Fin n)) (hT : T.Solvable) (S : Finset (Fin n))
    (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ)
    (hgoal : ∀ l ∈ T.goal, l.var ∉ S)
    (hread : ∀ a ∈ T.acts, a.eff.var ∉ S → a.pre.var ∉ S) :
    Witness.minLen T ≤ ∑ v ∈ effVars (brTask T S), ρ v := by
  have hsol' := solvable_shift_brTask hT hgoal hread
  have h1 : Witness.minLen T ≤ Witness.minLen (shiftT (brTask T S) T.init) :=
    minLen_shift_mono T.init brTask_acts_subset rfl hsol'
  have h2 : Witness.minLen (shiftT (brTask T S) T.init) ≤ ∑ v ∈ effVars (brTask T S), ρ v :=
    minLen_le_sum_rank_acts rfl hρ hsol'
  omega

/-- **`ACap` recovered**: `S = ∅`, `Q = 0`.  Consistency check that the framework's two
degenerations come out right. -/
theorem minLen_le_of_rank_off_empty (T : Task (Fin n)) (hT : T.Solvable) {ρ : Fin n → ℕ}
    (hρ : Ranked T ρ) :
    Witness.minLen T ≤ ∑ v ∈ effVars (brTask T ∅), ρ v := by
  have hρ' : Ranked (brTask T ∅) ρ := by
    intro a ha
    rw [mem_brTask] at ha
    exact hρ a ha.1
  refine le_trans (minLen_le_of_rank_off T hT ∅ ρ hρ' 0 ?_) (le_of_eq ?_)
  · intro π _ _
    have hnil : π.filter (fun a => a.eff.var ∈ (∅ : Finset (Fin n))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a _
      simp
    rw [hnil]
    simp
  · simp

/-! ### §4  A certified task: a genuine opposite-polarity 2-cycle, outside `ACap` and `CoreRank`

`T` has five variables `x0 .. x4`:

  `aA : x0 = 1 -> x1 := 1`     (one step of the 2-cycle, writes TRUE)
  `aB : x1 = 1 -> x0 := 0`     (the other step, writes FALSE -- OPPOSITE polarity)
  `aC : x4 = 1 -> x0 := 1`     (re-preparation of `x0`)
  `aE : x3 = 0 -> x1 := 0`     (re-preparation of `x1`)
  `aF : x2 = 0 -> x3 := 1`     (the only action outside `S = {x0, x1}`)

`init = {x4}`, `goal = {x3 = 1}`.  So `S = {x0,x1}` is an opposite-polarity 2-cycle of `D`, both its
endpoints are BIPOLAR (`x0` is written `1` by `aC` and `0` by `aB`; `x1` is written `1` by `aA` and
`0` by `aE`), `D` is cyclic -- and yet `minLen T <= 3`, because `S` feeds nothing (`aF` is the only
action outside `S` and it reads `x2`) and the goal avoids `S`.  `CoreRank` is excluded for EVERY
admissible `U` (`exT_no_admissible_U`): the two endpoints are not unipolar, so they are never in `U`,
so both cycle actions survive into the core. -/

namespace Ex

def aA : Action (Fin 5) := ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨1, by omega⟩, true⟩⟩
def aB : Action (Fin 5) := ⟨⟨⟨1, by omega⟩, true⟩, ⟨⟨0, by omega⟩, false⟩⟩
def aC : Action (Fin 5) := ⟨⟨⟨4, by omega⟩, true⟩, ⟨⟨0, by omega⟩, true⟩⟩
def aE : Action (Fin 5) := ⟨⟨⟨3, by omega⟩, false⟩, ⟨⟨1, by omega⟩, false⟩⟩
def aF : Action (Fin 5) := ⟨⟨⟨2, by omega⟩, false⟩, ⟨⟨3, by omega⟩, true⟩⟩

def T : Task (Fin 5) where
  init := fun v => decide (v = ⟨4, by omega⟩)
  goal := {(⟨⟨3, by omega⟩, true⟩ : Lit (Fin 5))}
  acts := {aA, aB, aC, aE, aF}

def S : Finset (Fin 5) := {⟨0, by omega⟩, ⟨1, by omega⟩}

theorem aA_eff : aA.eff.val = true := rfl
theorem aB_eff : aB.eff.val = false := rfl
theorem aA_reads_0 : aA.pre.var = (⟨0, by omega⟩ : Fin 5) := rfl
theorem aA_writes_1 : aA.eff.var = (⟨1, by omega⟩ : Fin 5) := rfl
theorem aB_reads_1 : aB.pre.var = (⟨1, by omega⟩ : Fin 5) := rfl
theorem aB_writes_0 : aB.eff.var = (⟨0, by omega⟩ : Fin 5) := rfl

theorem exT_mem_aA : aA ∈ T.acts := by decide
theorem exT_mem_aB : aB ∈ T.acts := by decide
theorem exT_mem_aC : aC ∈ T.acts := by decide
theorem exT_mem_aE : aE ∈ T.acts := by decide
theorem exT_mem_aF : aF ∈ T.acts := by decide

/-- **The 2-cycle is in the dependency digraph, in both directions, with opposite polarities.** -/
theorem exT_dep_0_1 : Dep T (⟨0, by omega⟩ : Fin 5) ⟨1, by omega⟩ :=
  ⟨aA, exT_mem_aA, rfl, rfl⟩

theorem exT_dep_1_0 : Dep T (⟨1, by omega⟩ : Fin 5) ⟨0, by omega⟩ :=
  ⟨aB, exT_mem_aB, rfl, rfl⟩

/-- `D` is cyclic, so `ACap` does not apply. -/
theorem exT_cyclic : ¬ AcyclicD T := by
  intro h
  have hc : Relation.TransGen (Dep T) (⟨0, by omega⟩ : Fin 5) ⟨0, by omega⟩ :=
    (Relation.TransGen.single exT_dep_0_1).tail exT_dep_1_0
  exact h _ hc

theorem exT_not_unipolar_0 : ¬ Bip.Unipolar T (⟨0, by omega⟩ : Fin 5) := by
  intro h
  have h1 := h aC exT_mem_aC aB exT_mem_aB rfl rfl
  exact Bool.noConfusion h1

theorem exT_not_unipolar_1 : ¬ Bip.Unipolar T (⟨1, by omega⟩ : Fin 5) := by
  intro h
  have h1 := h aA exT_mem_aA aE exT_mem_aE rfl rfl
  exact Bool.noConfusion h1

/-- **`CoreRank`'s hypothesis is unsatisfiable on `T`, for every `U`.**  Both endpoints of the
2-cycle are bipolar, hence never in `U`, hence both cycle actions lie in the core. -/
theorem exT_no_admissible_U :
    ¬ ∃ U : Finset (Fin 5), (∀ v ∈ U, Bip.Unipolar T v) ∧ AcyclicD (coreTask T U) := by
  rintro ⟨U, hU, hac⟩
  have h0 : (⟨0, by omega⟩ : Fin 5) ∉ U := fun h => exT_not_unipolar_0 (hU _ h)
  have h1 : (⟨1, by omega⟩ : Fin 5) ∉ U := fun h => exT_not_unipolar_1 (hU _ h)
  have d1 : Dep (coreTask T U) (⟨0, by omega⟩ : Fin 5) ⟨1, by omega⟩ :=
    ⟨aA, by rw [mem_coreTask]; exact ⟨exT_mem_aA, h1, h0⟩, rfl, rfl⟩
  have d2 : Dep (coreTask T U) (⟨1, by omega⟩ : Fin 5) ⟨0, by omega⟩ :=
    ⟨aB, by rw [mem_coreTask]; exact ⟨exT_mem_aB, h0, h1⟩, rfl, rfl⟩
  have hc : Relation.TransGen (Dep (coreTask T U)) (⟨0, by omega⟩ : Fin 5) ⟨0, by omega⟩ :=
    (Relation.TransGen.single d1).tail d2
  exact hac _ hc

theorem exT_solvable : T.Solvable := ⟨[aF], by decide⟩

theorem exT_plan_one : Witness.minLen T ≤ 1 :=
  Witness.minLen_le (T := T) (π := [aF]) ⟨by decide, by decide⟩

theorem exT_goal_off : ∀ l ∈ T.goal, l.var ∉ S := by decide

theorem exT_read_off : ∀ a ∈ T.acts, a.eff.var ∉ S → a.pre.var ∉ S := by decide

theorem exT_ranked : Ranked (brTask T S) (fun v : Fin 5 => v.val) := by
  intro a ha
  rw [mem_brTask] at ha
  obtain ⟨hmem, heff⟩ := ha
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h <;> subst h
  · exact absurd (by decide) heff
  · exact absurd (by decide) heff
  · exact absurd (by decide) heff
  · exact absurd (by decide) heff
  · exact by decide

theorem exT_effVars : effVars (brTask T S) = {(⟨3, by omega⟩ : Fin 5)} := by decide

/-- **The class bound instantiated: `minLen T <= 3` on a task with a genuine opposite-polarity
2-cycle and a cyclic `D`, which is outside `ACap` and outside `CoreRank`.**  (For scale: the bound
this replaces is `Bip`'s exponential one, and `CoreRank` has no admissible `U` at all here.) -/
theorem exT_minLen_le : Witness.minLen T ≤ 3 := by
  have h := minLen_le_of_ignorable T exT_solvable S (fun v : Fin 5 => v.val)
    exT_ranked exT_goal_off exT_read_off
  rw [exT_effVars] at h
  simpa using h

end Ex

/-- The task with the goal restricted to the literals off `S`. -/
noncomputable def resT (T : Task (Fin n)) (S : Finset (Fin n)) : Task (Fin n) where
  init := T.init
  goal := T.goal.filter (fun l => l.var ∉ S)
  acts := (brTask T S).acts

theorem resT_valid {T : Task (Fin n)} {S : Finset (Fin n)} :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      (resT T S).Valid s π ↔ (brTask T S).Valid s π := by
  intro π
  induction π with
  | nil => intro s; exact Iff.rfl
  | cons a t ih =>
      intro s
      show (a ∈ (resT T S).acts ∧ s.Sat a.pre ∧ (resT T S).Valid (step s a) t) ↔
        (a ∈ (brTask T S).acts ∧ s.Sat a.pre ∧ (brTask T S).Valid (step s a) t)
      exact and_congr Iff.rfl (and_congr Iff.rfl (ih (step s a)))

theorem resT_mem_goal {T : Task (Fin n)} {S : Finset (Fin n)} {l : Lit (Fin n)} :
    l ∈ (resT T S).goal ↔ l ∈ T.goal ∧ l.var ∉ S := by
  simp [resT]

/-- **The same, for a goal that MENTIONS `S`.**  If `σ` is an autonomous `S`-only plan that satisfies
every goal literal on `S`, then the cycle costs exactly `σ.length`: run `σ` first (it changes nothing
outside `S`), then the optimal `S`-free plan for the remaining goal (valid because its steps read
only outside `S`).  So a 2-cycle that no other action reads is charged at its own autarkic price,
however often it is used. -/
theorem minLen_le_of_ignorable_goal (T : Task (Fin n)) (hT : T.Solvable) (S : Finset (Fin n))
    (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ)
    (hread : ∀ a ∈ T.acts, a.eff.var ∉ S → a.pre.var ∉ S)
    (σ : List (Action (Fin n))) (hσS : ∀ a ∈ σ, a.eff.var ∈ S) (hσval : T.Valid T.init σ)
    (hσgoal : ∀ l ∈ T.goal, l.var ∈ S → (run T.init σ).Sat l) :
    Witness.minLen T ≤ (∑ v ∈ effVars (brTask T S), ρ v) + σ.length := by
  -- nothing outside `S` changes while `σ` runs
  have hσoff : ∀ v, v ∉ S → (run T.init σ) v = T.init v := by
    intro v hv
    refine run_apply_of_no_write (s := T.init) (π := σ) ?_
    intro a ha h
    exact hv (h ▸ hσS a ha)
  -- the restricted-goal task is solvable: delete the `S`-writes of a shortest plan
  have hsolv' : (resT T S).Solvable := by
    obtain ⟨π, hsol, -⟩ := Witness.minLen_spec hT
    refine ⟨π.filter (fun a => a.eff.var ∉ S), ?_, ?_⟩
    · exact (resT_valid _ _).mpr (valid_filter_off π T.init hsol.1
        (fun a ha hS => hread a (Witness.valid_imp_mem_acts hsol.1 a ha) hS))
    · intro l hl
      obtain ⟨hlT, hlS⟩ := resT_mem_goal.mp hl
      show (run T.init (π.filter (fun a => a.eff.var ∉ S))) l.var = l.val
      rw [run_filter_off π T.init l.var hlS]
      exact hsol.2 l hlT
  have hbound : Witness.minLen (resT T S) ≤ ∑ v ∈ effVars (brTask T S), ρ v :=
    minLen_le_sum_rank_acts (T' := resT T S) rfl hρ hsolv'
  obtain ⟨τ, hτall⟩ := Witness.minLen_spec hsolv'
  obtain ⟨hτsolv, hτlen⟩ := hτall
  have hτmem : ∀ a ∈ τ, a ∈ (brTask T S).acts :=
    fun a ha => Witness.valid_imp_mem_acts hτsolv.1 a ha
  have hτbr : (brTask T S).Valid T.init τ := (resT_valid τ _).mp hτsolv.1
  have hτval : (brTask T S).Valid (run T.init σ) τ := by
    refine (valid_congr_off (T := brTask T S) (S := S) ?_ τ ?_).mp hτbr
    · intro v hv
      exact (hσoff v hv).symm
    · intro a ha
      exact hread a (mem_brTask.mp (hτmem a ha)).1 (mem_brTask.mp (hτmem a ha)).2
  have hval : T.Valid T.init (σ ++ τ) := by
    rw [Bounds.valid_append]
    exact ⟨hσval, valid_mono_acts (T := T) (T' := brTask T S) brTask_acts_subset hτval⟩
  have hgoal : ∀ l ∈ T.goal, (run T.init (σ ++ τ)).Sat l := by
    intro l hl
    rw [Bounds.run_append]
    show (run (run T.init σ) τ) l.var = l.val
    by_cases hv : l.var ∈ S
    · rw [run_apply_of_no_write (s := run T.init σ) (π := τ) ?_]
      · exact hσgoal l hl hv
      · intro a ha h
        exact (mem_brTask.mp (hτmem a ha)).2 (h ▸ hv)
    · rw [run_congr_one (s := run T.init σ) (t := T.init) (σ := τ) (hσoff l.var hv)]
      exact hτsolv.2 l (resT_mem_goal.mpr ⟨hl, hv⟩)
  have h1 := Witness.minLen_le (T := T) ⟨hval, hgoal⟩
  rw [List.length_append, hτlen] at h1
  omega

/-! ### §5  `CoreRank` is unsatisfiable on the two-goal family `T n`, for EVERY `U`

Addendum 219 checked by hand that `CoreRank` excludes `TwoGoalAll.T n`; `M4Table` has the
machine-checked exclusion for the other five extremal families
(`gateT_coreRank_excluded`, `ringT_coreRank_excluded`, `flipT_coreRank_excluded`,
`Pn_coreRank_excluded`, and `class_collapses_of_all_bipolar`).  `T n` was the gap, and it is the
family with a UNIPOLAR variable, so the collapse theorem does not apply to it.  The gap is closed
here: every `v < n-1` is written `true` (by `seedUp` or `up (v-1)`) and `false` (by `dn (v+1)` or
`seedDn`), so `U` can only contain `x (n-1)`; and then both steps of the opposite-polarity 2-cycle
`up 0 : x0 = 1 -> x1 := 1`, `dn 1 : x1 = 1 -> x0 := 0` survive into the core.

This is a NEGATIVE result: it says `CoreRank`'s hypothesis is UNSATISFIABLE on `T n`, so widening
`CoreRank` (as direction 1 asks) cannot reach that family by choosing a better `U`. -/

section TwoGoalNegative

open Strips11.TwoGoalAll

theorem up_mem_upChain {n : ℕ} (a : ℕ) :
    ∀ (m : ℕ) (h : a + m < n) (j : ℕ), a ≤ j → j < a + m → ∀ (hj : j + 1 < n),
      up (n := n) j hj ∈ upChain (n := n) a m h := by
  intro m
  induction m with
  | zero => intro h j h1 h2 hj; omega
  | succ m ih =>
      intro h j h1 h2 hj
      have hstep : upChain (n := n) a (m + 1) h
          = upChain (n := n) a m (by omega) ++ [up (n := n) (a + m) (by omega)] := rfl
      rw [hstep]
      by_cases hje : j = a + m
      · subst hje
        have heq : up (n := n) (a + m) hj = up (n := n) (a + m) (by omega) := rfl
        rw [heq]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have h2' : j < a + m := by omega
        exact List.mem_append_left _ (ih (by omega) j h1 h2' hj)

theorem dn_mem_dnChain {n : ℕ} (t : ℕ) :
    ∀ (m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1) (i : ℕ) (hi : i < n),
      i ≤ t + 1 → t + 1 - i < m → dn (n := n) i hi ∈ dnChain (n := n) t m h hm := by
  intro m
  induction m with
  | zero => intro h hm i hi h1 h2; omega
  | succ m ih =>
      intro h hm i hi h1 h2
      have hstep : dnChain (n := n) t (m + 1) h hm
          = dnChain (n := n) t m (by omega) (by omega)
            ++ [dn (n := n) (t - m + 1) (by omega)] := rfl
      rw [hstep]
      by_cases hie : t + 1 - i = m
      · have hii : i = t - m + 1 := by omega
        subst hii
        have heq : dn (n := n) (t - m + 1) hi = dn (n := n) (t - m + 1) (by omega) := rfl
        rw [heq]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have h2' : t + 1 - i < m := by omega
        exact List.mem_append_left _ (ih (by omega) (by omega) i hi h1 h2')

theorem up_eff_true' {n : ℕ} (i : ℕ) (h : i + 1 < n) : (up (n := n) i h).eff.val = true := rfl

theorem up_eff_var {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    (up (n := n) i h).eff.var = ⟨i + 1, h⟩ := rfl

theorem up_pre_var {n : ℕ} (i : ℕ) (h : i < n) (h2 : i + 1 < n) :
    (up (n := n) i h2).pre.var = ⟨i, h⟩ := rfl

theorem dn_eff_var' {n : ℕ} (i : ℕ) (h : i < n) :
    (dn (n := n) i h).eff.var = ⟨i - 1, by omega⟩ := rfl

theorem dn_pre_var {n : ℕ} (i : ℕ) (h : i < n) (h2 : i < n) :
    (dn (n := n) i h).pre.var = ⟨i, h2⟩ := rfl

theorem mem_acts_of_roundA0 {hn : 2 ≤ n} {a : Action (Fin n)} (h : a ∈ roundA0 hn) :
    a ∈ (T hn).acts := by
  have hp : a ∈ plan hn := List.mem_append_left _ (List.mem_append_left _ h)
  show a ∈ (plan hn).toFinset
  exact List.mem_toFinset.mpr hp

theorem mem_acts_of_roundB0 {hn : 2 ≤ n} {a : Action (Fin n)} (h : a ∈ roundB0 hn) :
    a ∈ (T hn).acts := by
  have hp : a ∈ plan hn := List.mem_append_left _ (List.mem_append_right _ h)
  show a ∈ (plan hn).toFinset
  exact List.mem_toFinset.mpr hp

theorem seedUp_mem_acts {hn : 2 ≤ n} {h : 0 < n} : seedUp (n := n) h ∈ (T hn).acts := by
  have h' : seedUp (n := n) h ∈ roundA0 hn := by
    show seedUp (n := n) h ∈ seedUp (n := n) (by omega) :: upChain (n := n) 0 (n - 1) (by omega)
    exact List.mem_cons_self ..
  exact mem_acts_of_roundA0 h'

theorem up_mem_acts {hn : 2 ≤ n} (j : ℕ) (hj : j < n - 1) {h : j + 1 < n} :
    up (n := n) j h ∈ (T hn).acts := by
  have h' : up (n := n) j h ∈ roundA0 hn := by
    show up (n := n) j h ∈ seedUp (n := n) (by omega) :: upChain (n := n) 0 (n - 1) (by omega)
    exact List.mem_cons_of_mem _ (up_mem_upChain 0 (n - 1) (by omega) j (by omega) (by omega) h)
  exact mem_acts_of_roundA0 h'

theorem seedDn_mem_acts {hn : 2 ≤ n} {h : 1 < n} : seedDn (n := n) h ∈ (T hn).acts := by
  have h' : seedDn (n := n) h ∈ roundB0 hn := by
    rw [roundB0]
    by_cases h3 : 3 ≤ n
    · rw [dif_pos h3]
      exact List.mem_cons_self ..
    · rw [dif_neg h3]
      exact List.mem_singleton_self _
  exact mem_acts_of_roundB0 h'

theorem dn_mem_acts {hn : 2 ≤ n} (h3 : 3 ≤ n) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n - 2)
    {h : i < n} : dn (n := n) i h ∈ (T hn).acts := by
  have h' : dn (n := n) i h ∈ roundB0 hn := by
    rw [roundB0, dif_pos h3]
    exact List.mem_cons_of_mem _ (dn_mem_dnChain (n := n) (n - 3) (n - 2) (by omega) (by omega)
      i h (by omega) (by omega))
  exact mem_acts_of_roundB0 h'

/-- **Every variable of `T n` other than `x (n-1)` is BIPOLAR.**  `x v` (`v ≤ n-2`) is written
`true` by `seedUp` (if `v = 0`) or `up (v-1)`, and `false` by `dn (v+1)` (if `v ≤ n-3`) or
`seedDn` (if `v = n-2`). -/
theorem T_not_unipolar_of_ne {hn : 2 ≤ n} (h3 : 3 ≤ n) (v : Fin n)
    (hv : v.val ≠ n - 1) : ¬ Bip.Unipolar (T hn) v := by
  intro hunip
  have hn1 : 1 < n := by omega
  have hvval : v.val ≤ n - 2 := by
    have hlt := v.isLt
    omega
  have htrue : ∃ a ∈ (T hn).acts, a.eff.var = v ∧ a.eff.val = true := by
    by_cases hv0 : v.val = 0
    · refine ⟨seedUp (n := n) (by omega), seedUp_mem_acts, ?_, rfl⟩
      exact Fin.ext (by show (0 : ℕ) = v.val; omega)
    · have hv1 : 1 ≤ v.val := by omega
      have hlt : v.val - 1 + 1 < n := by omega
      have hlt2 : v.val - 1 < n - 1 := by omega
      refine ⟨up (n := n) (v.val - 1) hlt, up_mem_acts (v.val - 1) hlt2, ?_,
        up_eff_true' (v.val - 1) hlt⟩
      exact Fin.ext (by show v.val - 1 + 1 = v.val; omega)
  have hfalse : ∃ b ∈ (T hn).acts, b.eff.var = v ∧ b.eff.val = false := by
    by_cases hvn : v.val = n - 2
    · refine ⟨seedDn (n := n) hn1, seedDn_mem_acts, ?_, rfl⟩
      have hs : (seedDn (n := n) hn1).eff.var = (⟨n - 2, by omega⟩ : Fin n) := rfl
      rw [hs]
      exact Fin.ext (by show n - 2 = v.val; omega)
    · have hlt : v.val + 1 < n := by omega
      have hle3 : v.val + 1 ≤ n - 2 := by omega
      refine ⟨dn (n := n) (v.val + 1) hlt,
        dn_mem_acts (by omega) (v.val + 1) (by omega) hle3, ?_, rfl⟩
      exact Fin.ext (by show v.val + 1 - 1 = v.val; omega)
  obtain ⟨a, ha, hav, havT⟩ := htrue
  obtain ⟨b, hb, hbv, hbvF⟩ := hfalse
  have := hunip a ha b hb hav hbv
  rw [havT, hbvF] at this
  exact Bool.noConfusion this

/-- **THE NEGATIVE: `CoreRank`'s hypothesis is UNSATISFIABLE on `T n` for every `U`.**  This closes the
sixth and last extremal family (`M4Table` has the other five) and it is the one family for which
`class_collapses_of_all_bipolar` does not apply, because `T n` HAS a unipolar variable
(`M4Table.T_unipolar_last`).  So no choice of `U` puts `T n` into `CoreRank`'s class. -/
theorem T_coreRank_excluded {hn : 2 ≤ n} (h4 : 4 ≤ n) :
    ¬ ∃ U : Finset (Fin n),
        (∀ v ∈ U, Bip.Unipolar (T hn) v) ∧ AcyclicD (coreTask (T hn) U) := by
  rintro ⟨U, hU, hac⟩
  have h0 : (⟨0, by omega⟩ : Fin n) ∉ U :=
    fun h => T_not_unipolar_of_ne (by omega) (⟨0, by omega⟩)
      (by show (0:ℕ) ≠ n - 1; omega) (hU _ h)
  have h1 : (⟨1, by omega⟩ : Fin n) ∉ U :=
    fun h => T_not_unipolar_of_ne (by omega) (⟨1, by omega⟩)
      (by show (1:ℕ) ≠ n - 1; omega) (hU _ h)
  have d1 : Dep (coreTask (T hn) U) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ :=
    ⟨up (n := n) 0 (by omega), by
      rw [mem_coreTask]
      exact ⟨up_mem_acts 0 (by omega), h1, h0⟩,
      up_pre_var 0 (by omega) (by omega), up_eff_var 0 (by omega)⟩
  have d2 : Dep (coreTask (T hn) U) (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ :=
    ⟨dn (n := n) 1 (by omega), by
      rw [mem_coreTask]
      exact ⟨dn_mem_acts (by omega) 1 (by omega) (by omega), h0, h1⟩,
      dn_pre_var 1 (by omega) (by omega), dn_eff_var' 1 (by omega)⟩
  exact hac _ ((Relation.TransGen.single d1).tail d2)

end TwoGoalNegative

/-! ### §6  THE ONLY HANDLE ON `S`-WRITES: `2^|S|` per maximal run

This is the sharp statement of why the framework's `Q` is not obtainable from an acyclic rank on
`V \ S`, i.e. the exact place where direction 1's charging problem sits.  In a shortest plan, look at
a consecutive block `σ` all of whose steps write into `S`.  While `σ` runs, nothing outside `S`
changes, so the whole state is a function of its `S`-part; if two positions of the block had the same
`S`-part they would be the SAME state, and the stretch between them could be deleted
(`run_ne_of_shortest_mid`).  Hence the `σ.length + 1` states of the block have pairwise distinct
`S`-parts and `σ.length + 1 <= 2^|S|`.

Consequences, both machine-checked below: a maximal run of turns of an OPPOSITE-POLARITY 2-CYCLE has
at most `3` steps, so the cycle costs at most `3 x (number of runs)`; and since the number of runs is
a quantity the acyclic rank on `V \ S` cannot see (the rank restarts after every run), the charging
problem for a LIVE cycle is exactly "bound the number of runs", which nothing in this file does and
which is the frontier. -/

theorem take_take_drop {α : Type} : ∀ (l : List α) (k m : ℕ), k ≤ m →
    l.take k ++ (l.take m).drop k = l.take m := by
  intro l k m h
  have h1 := List.take_append_drop k (l.take m)
  rw [List.take_take] at h1
  rwa [min_eq_left h] at h1

/-- The `σ₂`-form of the loop-deletion engine: a shortest plan cannot return to the state it was in
before the block `σ₂` (with `σ₁`, `σ₃` around it). -/
theorem run_ne_of_shortest_mid {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    {σ₁ σ₂ σ₃ : List (Action (Fin n))} (hdec : π = σ₁ ++ σ₂ ++ σ₃) (hne : σ₂ ≠ []) :
    run T.init (σ₁ ++ σ₂) ≠ run T.init σ₁ := by
  intro h
  have hval : T.Valid T.init (σ₁ ++ σ₂ ++ σ₃) := by rw [← hdec]; exact hsol.1
  have hval' : T.Valid T.init (σ₁ ++ σ₃) := valid_erase_mid hval h
  have hrun : run T.init (σ₁ ++ σ₂ ++ σ₃) = run T.init (σ₁ ++ σ₃) := run_erase_mid h
  have hgoal : ∀ l ∈ T.goal, (run T.init (σ₁ ++ σ₃)).Sat l := by
    intro l hl
    have h1 := hsol.2 l hl
    rw [hdec, hrun] at h1
    exact h1
  have hmin := Witness.minLen_le (T := T) ⟨hval', hgoal⟩
  rw [← hlen, hdec, List.length_append, List.length_append, List.length_append] at hmin
  have hpos : 0 < σ₂.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hh
    exact hne (List.length_eq_zero_iff.mp hh)
  omega

/-- **THE RUN BOUND.**  In a shortest plan, a consecutive block all of whose steps write into `S` has
at most `2^|S| - 1` steps.  This is the only bound on `S`-writes that does not need unipolarity. -/
theorem block_le_two_pow (T : Task (Fin n)) (S : Finset (Fin n))
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    {π₁ σ π₂ : List (Action (Fin n))} (hdec : π = π₁ ++ σ ++ π₂)
    (hS : ∀ a ∈ σ, a.eff.var ∈ S) :
    σ.length + 1 ≤ 2 ^ S.card := by
  have hoff : ∀ (k : ℕ), k ≤ σ.length → ∀ v, v ∉ S →
      run T.init (π₁ ++ σ.take k) v = run T.init π₁ v := by
    intro k hk v hv
    rw [Bounds.run_append]
    refine run_apply_of_no_write (s := run T.init π₁) (π := σ.take k) ?_
    intro a ha h
    exact hv (h ▸ hS a (List.mem_of_mem_take ha))
  have hkey : ∀ k l : ℕ, l ≤ σ.length → k < l →
      ∃ v ∈ S, run T.init (π₁ ++ σ.take k) v ≠ run T.init (π₁ ++ σ.take l) v := by
    intro k l hl hkl
    by_contra hcon
    push_neg at hcon
    have hfull : run T.init (π₁ ++ σ.take k) = run T.init (π₁ ++ σ.take l) := by
      funext v
      by_cases hv : v ∈ S
      · exact hcon v hv
      · rw [hoff k (by omega) v hv, hoff l hl v hv]
    set mid : List (Action (Fin n)) := (σ.take l).drop k with hmid
    have hmidne : mid ≠ [] := by
      intro h
      have h1 : ((σ.take l).drop k).length = 0 := by rw [← hmid, h]; rfl
      rw [List.length_drop, List.length_take] at h1
      omega
    have h1 : σ.take k ++ mid = σ.take l := by
      rw [hmid]
      exact take_take_drop σ k l (by omega)
    have hL : (π₁ ++ σ.take k) ++ mid ++ (σ.drop l ++ π₂)
        = π₁ ++ (σ.take k ++ mid) ++ σ.drop l ++ π₂ := by simp [List.append_assoc]
    have hR : π₁ ++ (σ.take k ++ mid) ++ σ.drop l ++ π₂ = π₁ ++ σ ++ π₂ := by
      rw [h1, List.append_assoc π₁ (σ.take l) (σ.drop l), List.take_append_drop]
    have hdecomp : π = (π₁ ++ σ.take k) ++ mid ++ (σ.drop l ++ π₂) := by
      rw [hdec, ← hR, ← hL]
    have hloop : run T.init ((π₁ ++ σ.take k) ++ mid) ≠ run T.init (π₁ ++ σ.take k) :=
      run_ne_of_shortest_mid (σ₃ := σ.drop l ++ π₂) hsol hlen hdecomp hmidne
    exact hloop (by rw [List.append_assoc π₁ (σ.take k) mid, h1]; exact hfull.symm)
  set f : Fin (σ.length + 1) → ({v // v ∈ S} → Bool) :=
    fun k => fun v => run T.init (π₁ ++ σ.take k.val) v.val with hf
  have hfinj : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have hval : ∀ v ∈ S,
        run T.init (π₁ ++ σ.take k.val) v = run T.init (π₁ ++ σ.take l.val) v := by
      intro v hv
      have h2 := congrFun hkl ⟨v, hv⟩
      simpa [hf] using h2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · obtain ⟨v, hv, hne'⟩ := hkey k.val l.val (by omega) hlt
      exact hne' (hval v hv)
    · obtain ⟨v, hv, hne'⟩ := hkey l.val k.val (by omega) hlt
      exact hne' (hval v hv).symm
  have h1 := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at h1
  simpa using h1

/-- **THE OPPOSITE-POLARITY 2-CYCLE, CHARGED AT CONSTANT RATE.**  `|S| = 2`: a consecutive run of
writes into the pair has at most `3` steps.  So a 2-cycle costs at most `3` steps per run -- the
constant is available, and the whole difficulty is the number of runs. -/
theorem two_cycle_block (T : Task (Fin n)) (S : Finset (Fin n)) (hS2 : S.card = 2)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    {π₁ σ π₂ : List (Action (Fin n))} (hdec : π = π₁ ++ σ ++ π₂)
    (hS : ∀ a ∈ σ, a.eff.var ∈ S) :
    σ.length ≤ 3 := by
  have h := block_le_two_pow T S hsol hlen hdec hS
  rw [hS2] at h
  norm_num at h
  omega

/-! ### §7  The rank hypothesis cannot be relaxed: it is exactly `CoreRank`'s -/

/-- A rank certificate on the CORE extends to one on `brTask`: set `0` on `S` and `1 + ρ` off it.
`brTask`'s actions have their effect outside `S`, so the extension never has to increase INTO `S`. -/
theorem exists_ranked_brTask_of_ranked_core {T : Task (Fin n)} {S : Finset (Fin n)} {ρ : Fin n → ℕ}
    (hρ : Ranked (coreTask T S) ρ) : ∃ ρ' : Fin n → ℕ, Ranked (brTask T S) ρ' := by
  refine ⟨fun v => if v ∈ S then 0 else 1 + ρ v, ?_⟩
  intro a ha
  rw [mem_brTask] at ha
  obtain ⟨haT, heff⟩ := ha
  change (if a.pre.var ∈ S then 0 else 1 + ρ a.pre.var)
    < (if a.eff.var ∈ S then 0 else 1 + ρ a.eff.var)
  by_cases hpre : a.pre.var ∈ S
  · rw [if_pos hpre, if_neg heff]; omega
  · rw [if_neg hpre, if_neg heff]
    have hcore : a ∈ (coreTask T S).acts := by
      rw [mem_coreTask]; exact ⟨haT, heff, hpre⟩
    have := hρ a hcore
    omega

/-- **THE RANK HYPOTHESIS IS EXACTLY `CoreRank`'s.**  `brTask T S` (the actions whose EFFECT is off
`S`) is acyclic iff the CORE (both literals off `S`) is: a dependency cycle of `brTask` has all its
vertices outside `S` (each is an effect variable), so every one of its actions is in the core.  So no
widening of `CoreRank` can come from relaxing the rank: for a fixed `S` the class is the same, and
the only quantity left free is the number of `S`-writes `Q` in `minLen_le_of_rank_off`. -/
theorem acyclicD_brTask_iff {T : Task (Fin n)} {S : Finset (Fin n)} :
    AcyclicD (brTask T S) ↔ AcyclicD (coreTask T S) := by
  constructor
  · intro hac
    obtain ⟨ρ, hρ⟩ := ranked_of_acyclicD hac
    exact acyclicD_of_ranked (fun a ha => by
      rw [mem_coreTask] at ha
      exact hρ a (by rw [mem_brTask]; exact ⟨ha.1, ha.2.1⟩))
  · intro hac
    obtain ⟨ρ, hρ⟩ := ranked_of_acyclicD hac
    obtain ⟨ρ', hρ'⟩ := exists_ranked_brTask_of_ranked_core hρ
    exact acyclicD_of_ranked hρ'

/-- The framework's hypothesis, in existence form, is `CoreRank`'s hypothesis exactly. -/
theorem ranked_brTask_iff {T : Task (Fin n)} {S : Finset (Fin n)} :
    (∃ ρ : Fin n → ℕ, Ranked (brTask T S) ρ) ↔ AcyclicD (coreTask T S) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact acyclicD_brTask_iff.mp (acyclicD_of_ranked hρ)
  · intro hac
    obtain ⟨ρ, hρ⟩ := ranked_of_acyclicD hac
    exact exists_ranked_brTask_of_ranked_core hρ

/-! ### §8  A certified task where the opposite-polarity 2-cycle is NEEDED for the goal

Same five variables as §4 but `init = {x0, x4}` and `goal = {x1 = 1, x3 = 1}`: the goal now mentions
`x1 in S`, so `minLen_le_of_ignorable` does not apply and `minLen_le_of_ignorable_goal` does.
`sigma = [aA]` is the autonomous `S`-only plan that satisfies the goal literal on `S` and it costs
exactly `1 = sigma.length`, so the bound is `3 + 1 = 4` while the plan `[aF, aA]` has length `2`. -/

namespace ExGoal

def aA : Action (Fin 5) := ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨1, by omega⟩, true⟩⟩
def aB : Action (Fin 5) := ⟨⟨⟨1, by omega⟩, true⟩, ⟨⟨0, by omega⟩, false⟩⟩
def aC : Action (Fin 5) := ⟨⟨⟨4, by omega⟩, true⟩, ⟨⟨0, by omega⟩, true⟩⟩
def aE : Action (Fin 5) := ⟨⟨⟨3, by omega⟩, false⟩, ⟨⟨1, by omega⟩, false⟩⟩
def aF : Action (Fin 5) := ⟨⟨⟨2, by omega⟩, false⟩, ⟨⟨3, by omega⟩, true⟩⟩

def S : Finset (Fin 5) := {⟨0, by omega⟩, ⟨1, by omega⟩}

def T2 : Task (Fin 5) where
  init := fun v => decide (v = (⟨0, by omega⟩ : Fin 5) ∨ v = ⟨4, by omega⟩)
  goal := {(⟨⟨1, by omega⟩, true⟩ : Lit (Fin 5)), (⟨⟨3, by omega⟩, true⟩ : Lit (Fin 5))}
  acts := {aA, aB, aC, aE, aF}

theorem T2_solvable : T2.Solvable := ⟨[aF, aA], by decide⟩

theorem T2_read_off : ∀ a ∈ T2.acts, a.eff.var ∉ S → a.pre.var ∉ S := by decide

theorem T2_ranked : Ranked (brTask T2 S) (fun v : Fin 5 => v.val) := by
  intro a ha
  rw [mem_brTask] at ha
  obtain ⟨hmem, heff⟩ := ha
  simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h <;> subst h
  · exact absurd (by decide) heff
  · exact absurd (by decide) heff
  · exact absurd (by decide) heff
  · exact absurd (by decide) heff
  · exact by decide

theorem T2_effVars : effVars (brTask T2 S) = {(⟨3, by omega⟩ : Fin 5)} := by decide

theorem T2_plan_two : Witness.minLen T2 ≤ 2 :=
  Witness.minLen_le (T := T2) (π := [aF, aA]) ⟨by decide, by decide⟩

/-- **`minLen <= Σρ + |σ| = 3 + 1 = 4` on a task whose goal NEEDS the opposite-polarity 2-cycle.** -/
theorem T2_minLen_le : Witness.minLen T2 ≤ 4 := by
  have h := minLen_le_of_ignorable_goal T2 T2_solvable S (fun v : Fin 5 => v.val)
    T2_ranked T2_read_off [aA]
    (fun a ha => by
      simp only [List.mem_singleton] at ha
      subst ha
      exact (by decide : aA.eff.var ∈ S))
    (by refine ⟨by decide, by decide, trivial⟩)
    (fun l hl hlS => by
      simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact (by decide : (run T2.init [aA]) (⟨1, by omega⟩ : Fin 5) = true)
      · exact absurd hlS (by decide))
  rw [T2_effVars] at h
  simpa using h

end ExGoal

end ResetRank
end Strips11

#print axioms Strips11.ResetRank.step_other'
#print axioms Strips11.ResetRank.step_same'
#print axioms Strips11.ResetRank.run_congr_one
#print axioms Strips11.ResetRank.run_filter_off
#print axioms Strips11.ResetRank.run_erase_mid
#print axioms Strips11.ResetRank.valid_erase_mid
#print axioms Strips11.ResetRank.run_ne_of_shortest
#print axioms Strips11.ResetRank.minLen_le_sum_rank_acts
#print axioms Strips11.ResetRank.prefix_le
#print axioms Strips11.ResetRank.main_aux
#print axioms Strips11.ResetRank.length_le_of_shortest_rank_off
#print axioms Strips11.ResetRank.minLen_le_of_rank_off
#print axioms Strips11.ResetRank.minLen_le_of_unipolar_core'
#print axioms Strips11.ResetRank.minLen_le_of_unipolar_core''
#print axioms Strips11.ResetRank.valid_congr_off
#print axioms Strips11.ResetRank.valid_filter_off
#print axioms Strips11.ResetRank.solvable_shift_brTask
#print axioms Strips11.ResetRank.minLen_le_of_ignorable
#print axioms Strips11.ResetRank.minLen_le_of_rank_off_empty
#print axioms Strips11.ResetRank.Ex.aA_eff
#print axioms Strips11.ResetRank.Ex.aB_eff
#print axioms Strips11.ResetRank.Ex.aA_reads_0
#print axioms Strips11.ResetRank.Ex.aA_writes_1
#print axioms Strips11.ResetRank.Ex.aB_reads_1
#print axioms Strips11.ResetRank.Ex.aB_writes_0
#print axioms Strips11.ResetRank.Ex.exT_mem_aA
#print axioms Strips11.ResetRank.Ex.exT_mem_aB
#print axioms Strips11.ResetRank.Ex.exT_mem_aC
#print axioms Strips11.ResetRank.Ex.exT_mem_aE
#print axioms Strips11.ResetRank.Ex.exT_mem_aF
#print axioms Strips11.ResetRank.Ex.exT_dep_0_1
#print axioms Strips11.ResetRank.Ex.exT_dep_1_0
#print axioms Strips11.ResetRank.Ex.exT_cyclic
#print axioms Strips11.ResetRank.Ex.exT_not_unipolar_0
#print axioms Strips11.ResetRank.Ex.exT_not_unipolar_1
#print axioms Strips11.ResetRank.Ex.exT_no_admissible_U
#print axioms Strips11.ResetRank.Ex.exT_solvable
#print axioms Strips11.ResetRank.Ex.exT_plan_one
#print axioms Strips11.ResetRank.Ex.exT_goal_off
#print axioms Strips11.ResetRank.Ex.exT_read_off
#print axioms Strips11.ResetRank.Ex.exT_ranked
#print axioms Strips11.ResetRank.Ex.exT_effVars
#print axioms Strips11.ResetRank.Ex.exT_minLen_le
#print axioms Strips11.ResetRank.resT_valid
#print axioms Strips11.ResetRank.resT_mem_goal
#print axioms Strips11.ResetRank.minLen_le_of_ignorable_goal
#print axioms Strips11.ResetRank.up_mem_upChain
#print axioms Strips11.ResetRank.dn_mem_dnChain
#print axioms Strips11.ResetRank.up_eff_true'
#print axioms Strips11.ResetRank.up_eff_var
#print axioms Strips11.ResetRank.up_pre_var
#print axioms Strips11.ResetRank.dn_eff_var'
#print axioms Strips11.ResetRank.dn_pre_var
#print axioms Strips11.ResetRank.mem_acts_of_roundA0
#print axioms Strips11.ResetRank.mem_acts_of_roundB0
#print axioms Strips11.ResetRank.seedUp_mem_acts
#print axioms Strips11.ResetRank.up_mem_acts
#print axioms Strips11.ResetRank.seedDn_mem_acts
#print axioms Strips11.ResetRank.dn_mem_acts
#print axioms Strips11.ResetRank.T_not_unipolar_of_ne
#print axioms Strips11.ResetRank.T_coreRank_excluded
#print axioms Strips11.ResetRank.take_take_drop
#print axioms Strips11.ResetRank.run_ne_of_shortest_mid
#print axioms Strips11.ResetRank.block_le_two_pow
#print axioms Strips11.ResetRank.two_cycle_block
#print axioms Strips11.ResetRank.exists_ranked_brTask_of_ranked_core
#print axioms Strips11.ResetRank.acyclicD_brTask_iff
#print axioms Strips11.ResetRank.ranked_brTask_iff
#print axioms Strips11.ResetRank.ExGoal.T2_solvable
#print axioms Strips11.ResetRank.ExGoal.T2_read_off
#print axioms Strips11.ResetRank.ExGoal.T2_ranked
#print axioms Strips11.ResetRank.ExGoal.T2_effVars
#print axioms Strips11.ResetRank.ExGoal.T2_plan_two
#print axioms Strips11.ResetRank.ExGoal.T2_minLen_le

/-! #### Audited signatures (`#check @name`, hypothesis counts for the record) -/

#check @Strips11.ResetRank.minLen_le_of_rank_off
#check @Strips11.ResetRank.length_le_of_shortest_rank_off
#check @Strips11.ResetRank.minLen_le_of_unipolar_core'
#check @Strips11.ResetRank.minLen_le_of_unipolar_core''
#check @Strips11.ResetRank.minLen_le_of_rank_off_empty
#check @Strips11.ResetRank.minLen_le_of_ignorable
#check @Strips11.ResetRank.minLen_le_of_ignorable_goal
#check @Strips11.ResetRank.acyclicD_brTask_iff
#check @Strips11.ResetRank.ranked_brTask_iff
#check @Strips11.ResetRank.block_le_two_pow
#check @Strips11.ResetRank.two_cycle_block
#check @Strips11.ResetRank.T_not_unipolar_of_ne
#check @Strips11.ResetRank.T_coreRank_excluded
#check @Strips11.ResetRank.Ex.exT_no_admissible_U
#check @Strips11.ResetRank.Ex.exT_minLen_le
#check @Strips11.ResetRank.ExGoal.T2_minLen_le
