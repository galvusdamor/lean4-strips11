/-
  **GOAL-INDEXED CHAINS: `#chains <= |G|`, hence `minLen <= |G| * d_min`**
  (swarm smw55kcow, member m7; addendum 167).

      terminal_effect_mem_goal   :  every terminal of the justification forest writes a GOAL literal
      card_terms_le_goal         :  #chains <= T.goal.card                     (Justify had <= n)
      minLen_le_goal_mul_justDepth :  minLen T <= T.goal.card * justDepth T     (Justify had n * justDepth)
      length_le_goal_mul_n_add   :  minLen <= |G| * (n + laps)
      minLen_le_sum_rank_goal    :  any rank rho gives minLen <= sum of rho over written vars that
                                    carry a goal literal (sharpens ACap.minLen_le_sum_rank)
      two_mul_minLen_add_sharp_of_acyclic : 2*minLen <= k(k+1) - d(d+1),  d = k - m,
                                    k = |effVars|, m = written vars carrying a goal literal
      goalVars_eq_of_tri         :  2*minLen = k(k+1) forces every written var to carry a goal literal
      not_depthBound_one         :  `DepthBound 1` (justDepth <= C(n+1)) is FALSE

  WHY IT IS THE BEST DEPTH INEQUALITY IN THE TREE: it is the first whose constant is not `n`.  Chain
  ends are last writes of DISTINCT variables and each sets a goal literal, so the number of chains is
  bounded by the number of goal literals; `|G|` can be far below `n`.

  And the sharper constant is what makes the refutation of `DepthBound 1` visible: `TwoGoal8b` has
  `n = 8`, `|G| = 2`, `minLen = 36`, so `|G| * justDepth >= 36` forces `justDepth >= 18` while
  `DepthBound 1` allows `9`.  The old `n`-indexed form gives `2n = 16 <= 72` and refutes nothing.

  `goalVars_eq_of_tri` explains why `P_n` and `TwoGoal8b` must have CYCLIC `D` -- and they do: both are
  single-`D`-SCC (assistant-verified, addendum 165), as are Path6/Path7/Cert8b/SCC8 and Cert6Two/Cert8Two.

  NOT a route by itself: `d_min <= poly` is an EQUIVALENT form of the question, so this is a sharper
  coordinate, not a step.  The observed trade-off `|G| * d_min ~ minLen` (engine `|G| = n`,
  `d_min = 4n-13`; `TwoGoal8b` `|G| = 2`, `d_min >= 18`) is a CONJECTURE from data.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.ACap
import Strips11.ChainNoWaste
import Strips11.TwoGoal8b

set_option maxHeartbeats 1000000

namespace Strips11
namespace Consume

open Strips11.Justify
open Strips11.M8Chain

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §1  The terminal of a justification chain writes a goal literal -/

/-- A step with no justification witness has no later reader of the variable it writes: the tail
begins after the last write of that variable, and no step of the tail reads it. -/
theorem noRead_of_justR_none {π : List (Action (Fin n))}
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {i : Fin π.length} (h : justR π i = none) :
    NoReadIn (wvar π i) (π.drop (i.1 + 1)) := by
  intro a ha hvar
  obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp ha
  have hm' : m < (π.drop (i.1 + 1)).length := hm
  rw [List.length_drop] at hm'
  have hk : i.1 + 1 + m < π.length := by omega
  have hgetπ : π[i.1 + 1 + m]'hk = a := by
    rw [← hget, List.getElem_drop]
  have hpre : preAt π (i.1 + 1 + m) = some (wvar π i) := by
    rw [preAt_getElem hk, hgetπ]
    exact congrArg some hvar
  have hlt : nxt π i = π.length := by
    by_contra hne
    have := nxt_le π i
    exact hjust i (by omega) h
  have hex : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) :=
    ⟨i.1 + 1 + m, by omega, by omega, hpre⟩
  have hsome : (justR π i).isSome := justR_isSome hex
  rw [h] at hsome
  exact absurd hsome (by simp)

/-- **A terminal of the justification forest writes a goal literal.**  It is the last write of its
variable and nothing later reads that variable, so by the no-waste lemma its effect is a goal
literal. -/
theorem terminal_effect_mem_goal {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {i : Fin π.length} (h : justR π i = none) :
    (π[i.1]'i.2).eff ∈ T.goal := by
  have hnr := noRead_of_justR_none hjust h
  rcases nowaste_at hsol hlen i.2 with ⟨mu, b, nu, hdec, -, hbpre⟩ | ⟨-, hgoal⟩
  · exfalso
    have hmem : b ∈ π.drop (i.1 + 1) := by
      rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
    exact hnr b hmem hbpre
  · exact hgoal

/-! ### §2  Counting: at most `|G|` chains -/

/-- **The number of justification chains is at most the number of goal literals.**  Terminals
inject into the goal by their effect literal. -/
theorem card_terms_le_goal {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ T.goal.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun t : Fin π.length => (π[t.1]'t.2).eff) ?_ ?_
  · intro t ht
    exact terminal_effect_mem_goal hsol hlen hjust (by simpa using ht)
  · intro t ht t' ht' heq
    have hnt : nxt π t = π.length := by
      by_contra hne
      have := nxt_le π t
      exact hjust t (by omega) (by simpa using ht)
    have hnt' : nxt π t' = π.length := by
      by_contra hne
      have := nxt_le π t'
      exact hjust t' (by omega) (by simpa using ht')
    have heff : effAt π t.1 = effAt π t'.1 := by
      rw [effAt_getElem t.2, effAt_getElem t'.2, congrArg Lit.var heq]
    rcases lt_trichotomy t.1 t'.1 with hlt | heq' | hgt
    · have hle := nxt_le_of_eff π t hlt heff.symm
      omega
    · exact Fin.ext heq'
    · have hle := nxt_le_of_eff π t' hgt heff
      omega

/-! ### §3  The depth currency with the goal count -/

/-- **The plan length is at most `|G| * depth`** -- `Justify.length_le_n_mul_depth` with the goal
count in place of `n`. -/
theorem length_le_goal_mul_depth {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ T.goal.card * depth π := by
  have hD : ∀ i, lev π i ≤ depth π := lev_le_depth π
  rw [card_eq_sum_lev π (depth π) hD]
  have hstep : ∀ k ∈ Finset.Icc 1 (depth π),
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card ≤ T.goal.card := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact le_trans (card_level_le_terms π (k - 1)) (card_terms_le_goal hsol hlen hjust)
  calc ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
      ≤ ∑ _k ∈ Finset.Icc 1 (depth π), T.goal.card := Finset.sum_le_sum hstep
    _ = depth π * T.goal.card := by
        rw [Finset.sum_const, smul_eq_mul]
        congr 1
        rw [Nat.card_Icc]
        omega
    _ = T.goal.card * depth π := Nat.mul_comm _ _

/-- **The depth currency, goal-indexed.**  `Justify.minLen_le_n_mul_justDepth` sharpened from `n`
to `T.goal.card`. -/
theorem minLen_le_goal_mul_justDepth (T : Task (Fin n)) (hT : T.Solvable) :
    Witness.minLen T ≤ T.goal.card * justDepth T := by
  obtain ⟨π, hsol, hlen, hjust, hdep⟩ := justDepth_spec T hT
  have h1 := length_le_goal_mul_depth hsol hlen hjust
  rw [hlen, hdep] at h1
  exact h1

/-- **The lap form**: a bound `D` on the laps of every chain gives
`|pi| <= |G| * (n + D)`. -/
theorem length_le_goal_mul_n_add {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {D : ℕ} (hD : ∀ i, laps π i ≤ D) :
    π.length ≤ T.goal.card * (n + D) := by
  have hdep : depth π ≤ n + D := depth_le_n_add π D hD
  exact le_trans (length_le_goal_mul_depth hsol hlen hjust) (Nat.mul_le_mul_left _ hdep)

/-! ### §4  The rank sum runs over the goal variables only -/

/-- The variables that carry a goal literal. -/
noncomputable def goalVars (T : Task (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ l ∈ T.goal, l.var = v)

theorem mem_goalVars {T : Task (Fin n)} {v : Fin n} :
    v ∈ goalVars T ↔ ∃ l ∈ T.goal, l.var = v := by
  classical simp [goalVars]

theorem goalVars_card_le (T : Task (Fin n)) : (goalVars T).card ≤ T.goal.card := by
  classical
  have h1 : goalVars T = T.goal.image (fun l => l.var) := by
    ext v
    simp [mem_goalVars, Finset.mem_image]
  rw [h1]
  exact Finset.card_image_le

/-- `wvar` is injective on the terminals of a justified shortest plan. -/
theorem wvar_injOn_terms {π : List (Action (Fin n))}
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    ∀ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
      ∀ t' ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
        wvar π t = wvar π t' → t = t' := by
  intro t ht t' ht' heq
  have hnt : nxt π t = π.length := by
    by_contra hne
    have := nxt_le π t
    exact hjust t (by omega) (by simpa using ht)
  have hnt' : nxt π t' = π.length := by
    by_contra hne
    have := nxt_le π t'
    exact hjust t' (by omega) (by simpa using ht')
  have heff : effAt π t.1 = effAt π t'.1 := by
    rw [effAt_getElem t.2, effAt_getElem t'.2]
    exact congrArg some heq
  rcases lt_trichotomy t.1 t'.1 with hlt | heq' | hgt
  · have hle := nxt_le_of_eff π t hlt heff.symm
    omega
  · exact Fin.ext heq'
  · have hle := nxt_le_of_eff π t' hgt heff
    omega

/-- **The rank sum over the chains, indexed by goal variables.**  `ACap.length_le_sum_rho`
runs over all written variables; the accounting shows it need only run over the written variables
that carry a goal literal. -/
theorem length_le_sum_rho_goal {T : Task (Fin n)} {ρ : Fin n → ℕ} (hρ : ACap.Ranked T ρ)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ ∑ v ∈ (written π).filter (fun v => v ∈ goalVars T), ρ v := by
  classical
  have hval : T.Valid T.init π := hsol.1
  have hD : ∀ i : Fin π.length, lev π i ≤ depth π := lev_le_depth π
  rw [card_eq_sum_lev π (depth π) hD]
  -- (a) each level contributes at most the terminals of rank at least that level
  have hstep : ∀ k ∈ Finset.Icc 1 (depth π),
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card ≤
        (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ ρ (wvar π t))).card := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact ACap.card_level_le_terminals_rank hρ hval (k - 1)
  -- (b) layer cake: levels sum to the ranks of the terminals
  have hlayer : ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ ρ (wvar π t))).card
      ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), ρ (wvar π t) := by
    have hcard : ∀ k, (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ ρ (wvar π t))).card
        = ∑ t ∈ (Finset.univ : Finset (Fin π.length)),
            (if (justR π t = none ∧ k ≤ ρ (wvar π t)) then (1 : ℕ) else 0) := by
      intro k
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun k _ => hcard k), Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : justR π t = none
    · simp only [ht, true_and]
      rw [← Finset.card_filter]
      calc ((Finset.Icc 1 (depth π)).filter (fun k => k ≤ ρ (wvar π t))).card
          ≤ (Finset.Icc 1 (ρ (wvar π t))).card := by
            apply Finset.card_le_card
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            omega
        _ = ρ (wvar π t) := by
            rw [Nat.card_Icc]
            omega
    · simp only [ht, false_and, if_false, Finset.sum_const_zero]
      exact Nat.zero_le _
  -- (c) the terminals inject into the goal-carrying written variables
  have hterm : ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), ρ (wvar π t)
      ≤ ∑ v ∈ (written π).filter (fun v => v ∈ goalVars T), ρ v := by
    have hmem : ∀ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
        wvar π t ∈ (written π).filter (fun v => v ∈ goalVars T) := by
      intro t ht
      rw [Finset.mem_filter, ACap.mem_written, mem_goalVars]
      refine ⟨⟨π[t.1]'t.2, List.getElem_mem t.2, rfl⟩, ?_⟩
      exact ⟨(π[t.1]'t.2).eff, terminal_effect_mem_goal hsol hlen hjust (by simpa using ht), rfl⟩
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), ρ (wvar π t)
        = ∑ v ∈ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).image (wvar π),
            ρ v := by
          rw [Finset.sum_image]
          exact wvar_injOn_terms hjust
      _ ≤ ∑ v ∈ (written π).filter (fun v => v ∈ goalVars T), ρ v := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
            exact hmem t ht
          · intro v _ _; exact Nat.zero_le _
  calc ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
      ≤ ∑ k ∈ Finset.Icc 1 (depth π),
          (Finset.univ.filter (fun t : Fin π.length =>
            justR π t = none ∧ k ≤ ρ (wvar π t))).card := Finset.sum_le_sum hstep
    _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), ρ (wvar π t) := hlayer
    _ ≤ ∑ v ∈ (written π).filter (fun v => v ∈ goalVars T), ρ v := hterm

/-- **THE GOAL-INDEXED RANK BOUND.**  Any rank certificate bounds the shortest plan by the sum of
the ranks of the *goal-carrying* effect variables.  `ACap.minLen_le_sum_rank` sums over all of
`effVars T`; this is strictly smaller whenever some written variable carries no goal literal. -/
theorem minLen_le_sum_rank_goal (T : Task (Fin n)) (hT : T.Solvable) {ρ : Fin n → ℕ}
    (hρ : ACap.Ranked T ρ) :
    Witness.minLen T ≤ ∑ v ∈ (ACap.effVars T).filter (fun v => v ∈ goalVars T), ρ v := by
  classical
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  have hval : T.Valid T.init π := hsol.1
  have h1 := length_le_sum_rho_goal hρ hsol hlen hjust
  have h2 : ∑ v ∈ (written π).filter (fun v => v ∈ goalVars T), ρ v
      ≤ ∑ v ∈ (ACap.effVars T).filter (fun v => v ∈ goalVars T), ρ v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨?_, hv.2⟩
      rw [ACap.mem_effVars]
      obtain ⟨a, ha, hav⟩ := ACap.mem_written.mp hv.1
      exact ⟨a, ACap.mem_acts_of_valid hval a ha, hav⟩
    · intro v _ _; exact Nat.zero_le _
  rw [← hlen]
  exact le_trans h1 h2

/-! ### §5  The acyclic bound, goal-indexed -/

theorem rhoStar_le_effVars_card {T : Task (Fin n)} (v : Fin n) :
    ACap.rhoStar T v ≤ (ACap.effVars T).card := by
  rw [ACap.rhoStar_def]
  exact Finset.card_filter_le _ _

/-- **Acyclic cap, goal-indexed**: `minLen <= m * k` where `k` is the number of written variables
and `m` the number of written variables that carry a goal literal.  `m * k < tri k` as soon as
`2 m < k + 1`. -/
theorem minLen_le_goal_mul_effVars_of_acyclic (T : Task (Fin n)) (hT : T.Solvable)
    (hac : ACap.AcyclicD T) :
    Witness.minLen T ≤ ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card
      * (ACap.effVars T).card := by
  classical
  have h1 := minLen_le_sum_rank_goal T hT (ACap.rhoStar_ranked hac)
  have h2 : ∑ v ∈ (ACap.effVars T).filter (fun v => v ∈ goalVars T), ACap.rhoStar T v
      ≤ ∑ _v ∈ (ACap.effVars T).filter (fun v => v ∈ goalVars T), (ACap.effVars T).card :=
    Finset.sum_le_sum (fun v _ => rhoStar_le_effVars_card v)
  rw [Finset.sum_const, smul_eq_mul] at h2
  exact le_trans h1 h2

/-! ### §6  Consequence for the depth hypothesis -/

/-- **`DepthBound C` sharpened by the goal count**: a linear justification depth gives LINEAR plans
for tasks with a bounded number of goal literals. -/
theorem minLen_le_of_depthBound (C : ℕ) (h : Justify.DepthBound C) (n : ℕ) (T : Task (Fin n))
    (hT : T.Solvable) :
    Witness.minLen T ≤ C * (n + 1) * T.goal.card := by
  have h1 := minLen_le_goal_mul_justDepth T hT
  have h2 := h n T hT
  calc Witness.minLen T ≤ T.goal.card * Justify.justDepth T := h1
    _ ≤ T.goal.card * (C * (n + 1)) := Nat.mul_le_mul_left _ h2
    _ = C * (n + 1) * T.goal.card := by ring

/-- **`DepthBound 1` is FALSE.**  `TwoGoal8b` has `n = 8`, `|G| = 2` and `minLen = 36`, while
`DepthBound 1` together with the goal-indexed depth bound would force `minLen <= 2 * 9 = 18`.
The earlier form `minLen <= n * justDepth` does **not** refute `DepthBound 1` (it only gives
`minLen <= 8 * 9 = 72`): the goal-indexing is what carries the refutation. -/
theorem not_depthBound_one : ¬ Justify.DepthBound 1 := by
  intro h
  have h1 := minLen_le_of_depthBound 1 h 8 TwoGoal8b.T TwoGoal8b.T_solvable
  rw [TwoGoal8b.T_minLen, TwoGoal8b.T_goal_card] at h1
  simp at h1

/-- **A superquadratic lower bound refutes every linear depth bound.**  Since
`minLen <= n * justDepth`, `justDepth = O(n)` is only possible for a quadratically bounded
`minLen`; so `DepthBound C` is at least as hard as the quadratic upper bound, and the shape of
the depth currency in `Justify.lean` cannot be improved to a constant `C`. -/
theorem not_depthBound_of_superquadratic
    (h : ∀ C : ℕ, ∃ (n : ℕ) (T : Task (Fin n)),
      T.Solvable ∧ C * n * (n + 1) < Witness.minLen T) :
    ∀ C : ℕ, ¬ Justify.DepthBound C := by
  intro C hC
  obtain ⟨n, T, hT, hlt⟩ := h C
  have h1 : Witness.minLen T ≤ n * Justify.justDepth T :=
    Justify.minLen_le_n_mul_justDepth T hT
  have h2 : Justify.justDepth T ≤ C * (n + 1) := hC n T hT
  have h3 : n * Justify.justDepth T ≤ C * n * (n + 1) := by
    have := Nat.mul_le_mul_left n h2
    calc n * Justify.justDepth T ≤ n * (C * (n + 1)) := this
      _ = C * n * (n + 1) := by ring
  omega

/-! ### §7  The sharp acyclic cap: `2 minLen <= 2km - m(m-1)`

`m` is the number of written variables that carry a goal literal and `k` the number of written
variables.  Since `2km - m(m-1) = k(k+1) - d(d+1)` with `d = k - m`, the acyclic cap `tri(k)` is
attained only when `m = k`, i.e. when **every written variable carries a goal literal**. -/

/-- **The ancestor-sum lemma** (combinatorial core).  For `S ⊆ E` and a reflexive antisymmetric
relation `r`, the sum over `v ∈ S` of the number of `r`-predecessors of `v` in `E` is at most
`k*m - m(m-1)/2` with `k = |E|`, `m = |S|`: of the `m(m-1)` ordered pairs of distinct elements of
`S` at most half are `r`-related, since `r` cannot hold in both directions on one unordered pair. -/
theorem sum_card_filter_le {α : Type*} [DecidableEq α] (S E : Finset α) (hS : S ⊆ E)
    (r : α → α → Prop) [DecidableRel r]
    (hrefl : ∀ a, r a a) (hantisymm : ∀ a b, r a b → r b a → a = b) :
    2 * (∑ v ∈ S, (E.filter (fun w => r w v)).card)
      ≤ 2 * (E.card * S.card) - S.card * (S.card - 1) := by
  set m := S.card with hm
  set k := E.card with hk
  have hEr : ∀ v, (E.filter (fun w => r w v)).card
      = ∑ w ∈ E, (if r w v then (1 : ℕ) else 0) := fun v => Finset.card_filter ..
  have hSr : ∀ w, (S.filter (fun v => r w v)).card
      = ∑ v ∈ S, (if r w v then (1 : ℕ) else 0) := fun w => Finset.card_filter ..
  have hstep1 : ∑ v ∈ S, (E.filter (fun w => r w v)).card
      = ∑ w ∈ E, (S.filter (fun v => r w v)).card := by
    calc ∑ v ∈ S, (E.filter (fun w => r w v)).card
        = ∑ v ∈ S, ∑ w ∈ E, (if r w v then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl (fun v _ => hEr v)
      _ = ∑ w ∈ E, ∑ v ∈ S, (if r w v then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ w ∈ E, (S.filter (fun v => r w v)).card :=
          Finset.sum_congr rfl (fun w _ => (hSr w).symm)
  rw [hstep1]
  have hsplit : ∑ w ∈ E, (S.filter (fun v => r w v)).card
      = ∑ w ∈ E \ S, (S.filter (fun v => r w v)).card
        + ∑ w ∈ S, (S.filter (fun v => r w v)).card :=
    (Finset.sum_sdiff hS).symm
  rw [hsplit]
  have hout : ∑ w ∈ E \ S, (S.filter (fun v => r w v)).card ≤ (k - m) * m := by
    have h1 : ∀ w ∈ E \ S, (S.filter (fun v => r w v)).card ≤ m := by
      intro w _
      have h2 := Finset.card_le_card (Finset.filter_subset (fun v => r w v) S)
      simpa [hm] using h2
    calc ∑ w ∈ E \ S, (S.filter (fun v => r w v)).card ≤ ∑ _w ∈ E \ S, m :=
          Finset.sum_le_sum h1
      _ = (E \ S).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ = (k - m) * m := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS, hk, hm]
  have hpeel : ∀ w ∈ S, (S.filter (fun v => r w v)).card
      = 1 + ((S.erase w).filter (fun v => r w v)).card := by
    intro w hw
    have hmem : w ∈ S.filter (fun v => r w v) := Finset.mem_filter.mpr ⟨hw, hrefl w⟩
    have h1 : (S.filter (fun v => r w v)).erase w = (S.erase w).filter (fun v => r w v) := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    have h2 := Finset.card_erase_add_one hmem
    rw [h1] at h2
    omega
  have hkey : ∀ w ∈ S, ((S.erase w).filter (fun v => r w v)).card
      = ∑ v ∈ S, (if w ≠ v ∧ r w v then (1 : ℕ) else 0) := by
    intro w hw
    have h1 : ((S.erase w).filter (fun v => r w v)).card
        = ∑ v ∈ S.erase w, (if r w v then (1 : ℕ) else 0) := Finset.card_filter ..
    rw [h1]
    have h2 : S.erase w = S.filter (fun v => v ≠ w) := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [h2, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hwv : w = v
    · subst hwv
      simp [hrefl]
    · have hvne : ¬ (v = w) := fun h => hwv h.symm
      simp [hwv, hvne]
  set P := (S ×ˢ S).filter (fun p : α × α => p.1 ≠ p.2 ∧ r p.1 p.2) with hP
  set D := (S ×ˢ S).filter (fun p : α × α => p.1 ≠ p.2) with hD
  have hPsum : P.card = ∑ w ∈ S, ∑ v ∈ S, (if w ≠ v ∧ r w v then (1 : ℕ) else 0) := by
    rw [hP, Finset.card_filter, Finset.sum_product]
  have hdiag : ∑ w ∈ S, (S.filter (fun v => r w v)).card = m + P.card := by
    have e1 : ∑ w ∈ S, (S.filter (fun v => r w v)).card
        = ∑ w ∈ S, (1 + ((S.erase w).filter (fun v => r w v)).card) :=
      Finset.sum_congr rfl hpeel
    have e2 : ∑ w ∈ S, ((S.erase w).filter (fun v => r w v)).card = P.card := by
      rw [Finset.sum_congr rfl hkey, hPsum]
    rw [e1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, e2]
  rw [hdiag]
  have hDcard : D.card = m * (m - 1) := by
    rw [hD, Finset.card_filter, Finset.sum_product]
    have h2 : ∀ w ∈ S, (∑ v ∈ S, (if (w, v).1 ≠ (w, v).2 then (1 : ℕ) else 0)) = m - 1 := by
      intro w hw
      have e : ∑ v ∈ S, (if (w, v).1 ≠ (w, v).2 then (1 : ℕ) else 0)
          = ∑ v ∈ S, (if v ≠ w then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp [ne_comm]
      rw [e]
      have e2 : S.filter (fun v => v ≠ w) = S.erase w := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_filter]
        tauto
      have hcf : (S.filter (fun v => v ≠ w)).card = ∑ v ∈ S, (if v ≠ w then (1 : ℕ) else 0) :=
        Finset.card_filter ..
      rw [e2, Finset.card_erase_of_mem hw, ← hm] at hcf
      exact hcf.symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, ← hm]
  have hPD : P ⊆ D := by
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    rw [hD, Finset.mem_filter]
    exact ⟨hp.1, hp.2.1⟩
  have hhalf : 2 * P.card ≤ D.card := by
    have hmap : ∀ p ∈ P, (p.2, p.1) ∈ D \ P := by
      intro p hp
      rw [hP, Finset.mem_filter] at hp
      obtain ⟨hpm, hne, hr⟩ := hp
      rw [Finset.mem_product] at hpm
      obtain ⟨hp1, hp2⟩ := hpm
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [hD, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp2, hp1⟩, fun h => hne h.symm⟩
      · intro hcon
        rw [hP, Finset.mem_filter] at hcon
        exact hne (hantisymm p.1 p.2 hr hcon.2.2)
    have hinj : ∀ p ∈ P, ∀ q ∈ P, (p.2, p.1) = (q.2, q.1) → p = q := by
      intro p _ q _ h
      have h1 : p.1 = q.1 := by simpa using congrArg Prod.snd h
      have h2 : p.2 = q.2 := by simpa using congrArg Prod.fst h
      exact Prod.ext h1 h2
    have hcard := Finset.card_le_card_of_injOn (fun p : α × α => (p.2, p.1)) hmap hinj
    have hsdiff : (D \ P).card = D.card - P.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPD]
    omega
  have hPm : 2 * P.card ≤ m * (m - 1) := by rw [← hDcard]; exact hhalf
  have hmle : m ≤ k := by rw [hm, hk]; exact Finset.card_le_card hS
  have hsub : k * m = (k - m) * m + m * m := by
    have hle : m * m ≤ k * m := Nat.mul_le_mul_right m hmle
    rw [Nat.sub_mul]
    exact (Nat.sub_add_cancel hle).symm
  have hmm : m * m = m * (m - 1) + m := by
    cases m with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one]; ring
  omega

/-- **The sharp acyclic cap, goal-indexed**: `2 minLen <= 2km - m(m-1)`, i.e.
`2 minLen <= k(k+1) - d(d+1)` with `d = k - m` the number of written variables that carry no goal
literal.  `ACap.minLen_le_tri_of_acyclic` is the case `m = k`. -/
theorem two_mul_minLen_le_sharp_of_acyclic (T : Task (Fin n)) (hT : T.Solvable)
    (hac : ACap.AcyclicD T) :
    2 * Witness.minLen T ≤
      2 * ((ACap.effVars T).card * ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card)
        - ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card
          * (((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card - 1) := by
  classical
  have h1 := minLen_le_sum_rank_goal T hT (ACap.rhoStar_ranked hac)
  have h2 : ∑ v ∈ (ACap.effVars T).filter (fun v => v ∈ goalVars T), ACap.rhoStar T v
      = ∑ v ∈ (ACap.effVars T).filter (fun v => v ∈ goalVars T),
          ((ACap.effVars T).filter (fun w => ACap.DepReach T w v)).card :=
    Finset.sum_congr rfl (fun v _ => ACap.rhoStar_def T v)
  rw [h2] at h1
  have h3 := sum_card_filter_le ((ACap.effVars T).filter (fun v => v ∈ goalVars T))
    (ACap.effVars T) (Finset.filter_subset _ _) (ACap.DepReach T)
    (fun a => ACap.depReach_refl T a)
    (fun a b hab hba => ACap.dep_no_cycle hac hab hba)
  omega

/-- Weighted arithmetic form of the sharp cap: with `d = k - m`,
`2km - m(m-1) + d(d+1) = k(k+1)`. -/
theorem arith_goalcap (k m : ℕ) (h : m ≤ k) :
    2 * (k * m) + (k - m) * (k - m + 1) = k * (k + 1) + m * (m - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, (Nat.add_sub_of_le h).symm⟩
  have hd : m + d - m = d := by omega
  rw [hd]
  have hm : m * (m - 1) + m = m * m := by
    cases m with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one]; ring
  have hexp : (m + d) * m = m * m + d * m := by ring
  have hexp2 : (m + d) * (m + d + 1) = m * m + 2 * (d * m) + d * d + m + d := by ring
  have hexp3 : d * (d + 1) = d * d + d := by ring
  rw [hexp, hexp2, hexp3]
  omega

/-- **The sharp acyclic cap in triangular form**:
`2 minLen + d(d+1) <= k(k+1)` with `k` written variables and `d` written variables carrying no goal
literal.  So `2 minLen = k(k+1)` (the acyclic optimum `tri(k)`, as attained by the shift register)
is possible only when `d = 0`. -/
theorem two_mul_minLen_add_sharp_of_acyclic (T : Task (Fin n)) (hT : T.Solvable)
    (hac : ACap.AcyclicD T) :
    2 * Witness.minLen T
        + ((ACap.effVars T).card - ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card)
          * ((ACap.effVars T).card
              - ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card + 1)
      ≤ (ACap.effVars T).card * ((ACap.effVars T).card + 1) := by
  classical
  set k := (ACap.effVars T).card with hk
  set m := ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card with hm
  have hmk : m ≤ k := by
    rw [hm, hk]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have h1 := two_mul_minLen_le_sharp_of_acyclic T hT hac
  rw [← hk, ← hm] at h1
  have h2 := arith_goalcap k m hmk
  have h3 : m * (m - 1) ≤ 2 * (k * m) := by
    have : m * (m - 1) ≤ m * m := by
      cases m with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one]; exact Nat.mul_le_mul_left _ (by omega)
    have : m * m ≤ k * m := Nat.mul_le_mul_right m hmk
    omega
  have h4 : (2 * (k * m) - m * (m - 1)) + (k - m) * (k - m + 1) = k * (k + 1) := by
    omega
  omega

/-- **`tri(k)` is attained in the acyclic regime only when every written variable carries a goal
literal.**  With `k` written variables, `minLen = k(k+1)/2` forces the set of goal-carrying written
variables to be all of `effVars T`; in particular a task with fewer goal literals than written
variables can never reach the acyclic optimum.  (This is why the two-goal families `P_n` and
`TwoGoal8b`, which do reach `n^2/2`, must have cyclic `D`.) -/
theorem goalVars_eq_of_tri (T : Task (Fin n)) (hT : T.Solvable) (hac : ACap.AcyclicD T)
    (h : 2 * Witness.minLen T = (ACap.effVars T).card * ((ACap.effVars T).card + 1)) :
    (ACap.effVars T).filter (fun v => v ∈ goalVars T) = ACap.effVars T := by
  classical
  set k := (ACap.effVars T).card with hk
  set m := ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card with hm
  have hmk : m ≤ k := by
    rw [hm, hk]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have h1 := two_mul_minLen_add_sharp_of_acyclic T hT hac
  rw [← hk, ← hm, h] at h1
  have hD : (k - m) * (k - m + 1) = 0 := by omega
  have hkm : k - m = 0 := by
    rcases Nat.mul_eq_zero.mp hD with hh | hh
    · exact hh
    · omega
  have hEq : m = k := by omega
  have hcard : ((ACap.effVars T).filter (fun v => v ∈ goalVars T)).card = (ACap.effVars T).card := by
    rw [← hm, ← hk, hEq]
  exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard])

/-! ### The audit -/

#check @noRead_of_justR_none
#check @terminal_effect_mem_goal
#check @card_terms_le_goal
#check @length_le_goal_mul_depth
#check @minLen_le_goal_mul_justDepth
#check @length_le_goal_mul_n_add
#check @length_le_sum_rho_goal
#check @minLen_le_sum_rank_goal
#check @minLen_le_goal_mul_effVars_of_acyclic
#check @minLen_le_of_depthBound
#check @not_depthBound_one
#check @not_depthBound_of_superquadratic

#print axioms Strips11.Consume.noRead_of_justR_none
#print axioms Strips11.Consume.terminal_effect_mem_goal
#print axioms Strips11.Consume.card_terms_le_goal
#print axioms Strips11.Consume.length_le_goal_mul_depth
#print axioms Strips11.Consume.minLen_le_goal_mul_justDepth
#print axioms Strips11.Consume.length_le_goal_mul_n_add
#print axioms Strips11.Consume.length_le_sum_rho_goal
#print axioms Strips11.Consume.minLen_le_sum_rank_goal
#print axioms Strips11.Consume.minLen_le_goal_mul_effVars_of_acyclic
#print axioms Strips11.Consume.not_depthBound_one
#check @sum_card_filter_le
#check @two_mul_minLen_le_sharp_of_acyclic
#print axioms Strips11.Consume.sum_card_filter_le
#check @two_mul_minLen_add_sharp_of_acyclic
#check @goalVars_eq_of_tri
#print axioms Strips11.Consume.two_mul_minLen_le_sharp_of_acyclic
#print axioms Strips11.Consume.two_mul_minLen_add_sharp_of_acyclic
#print axioms Strips11.Consume.goalVars_eq_of_tri
#print axioms Strips11.Consume.not_depthBound_of_superquadratic

end Consume
end Strips11
