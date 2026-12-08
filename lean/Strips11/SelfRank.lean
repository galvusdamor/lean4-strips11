/-
  **THE ACYCLIC CAP WITH SELF-LOOPS: a strict weakening of the rank hypothesis**
  (swarm smw86mlw7, member m5, direction "weaken the acyclic rank").

  `ACap` proves `minLen T <= tri(#effVars T)` from `Ranked T rho`, i.e. from a rank that
  strictly increases along EVERY read->write edge.  This file proves the same conclusion
  `tri(#effVars T)` from a strictly weaker hypothesis: the rank may be violated on the
  read->write edges that read and write the SAME variable (the *self-loops* of `Dep`).
  In graph terms the hypothesis is that no dependency cycle has length `>= 2`.

  WHY IT IS STRICTLY WEAKER, and why the conclusion does not follow from `ACap` plus a
  normal form: `NoFlip.extTask` removes self-reading actions only at the cost of ONE EXTRA
  VARIABLE (`n -> n + 1`), so at fixed `n` a task with a self-reading action is outside
  `ACap`'s hypothesis and inside this one.

  WHY THE PROOF SURVIVES: along a justification link `i ~> j` the variable written at `i`
  is READ at `j`, and `Justify.justR_wvar_ne` says a chain never writes the same variable
  twice in a row, so the action at `j` is not self-reading.  Hence every link strictly
  increases the rank, which is all the level-counting of `ACap` needs; the ancestor-count
  rank is then taken in the graph `Dep'` of NON-self edges.

  The `n - 1` form of `ACap` is NOT available here: with self-loops every variable may be
  written, so the sum is bounded by `tri(n)`, not `tri(n-1)`.

  SECOND RESULT (§7b, §10): **VALUE MATCHING**, which is the bridge between `Justify`'s chains
  and the LITERAL digraph `M6.Arc` of `Condensation`.

      chain_val :  a justification link `i ~> j` READS the value WRITTEN at `i`
                   (`(pi j).pre.val = (pi i).eff.val`), because `j` is no later than the next
                   write of that variable.  So every chain link is an ARC OF THE LITERAL
                   DIGRAPH (`chain_arc`), realized by a NON-flip action.
      laps_eq_zero_of_acyclicD' :  on the class above every chain is variable-simple
                   (lap count ZERO), hence `lev <= n` and `depth <= n`.
      minLen_le_mul_of_copyRank :  on the tree's widest unconditional class (`Acyclic.IsRank`
                   generalised to `rk a.eff < rk a.pre` for every NON-flip action), the chain
                   argument gives

                       minLen T <= n * B ,

                   HALF of the recorded `n * B + B * n` (`Acyclic.exists_plan_length_le_of_copyRank`),
                   and `minLen T <= 2 n^2` for `B = 2 n` against the recorded `4 n^2`.

  So the two things this file adds are (i) a strictly wider class at the ACAP constant
  `tri(#effVars)` and (ii) a factor-two improvement of the constant on the copy-rank class,
  by a mechanism (justification chains, no token-game potential, no `relocCount`) that is
  independent of the tree's existing proofs of both.

  No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import Strips11.ACap
import Strips11.Condensation

namespace Strips11
namespace SelfRank

open Strips11.Justify
open Strips11.Witness

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §1  The non-self dependency graph and the weakened rank -/

/-- The read->write dependency edge with the self-loops removed. -/
def Dep' (T : Task (Fin n)) (u v : Fin n) : Prop := u ≠ v ∧ ACap.Dep T u v

/-- Reachability in the non-self dependency graph. -/
def DepReach' (T : Task (Fin n)) (u v : Fin n) : Prop := Relation.ReflTransGen (Dep' T) u v

/-- **The hypothesis**: no dependency cycle of length `>= 2`.  Equivalently (see
`acyclicD'_of_rankedSL` and `rankedSL_of_acyclicD'`) the read->write digraph becomes acyclic
after deleting its self-loops. -/
def AcyclicD' (T : Task (Fin n)) : Prop := ∀ v, ¬ Relation.TransGen (Dep' T) v v

/-- **The weakened rank certificate**: every action's guard variable has strictly smaller
rank than its effect variable, UNLESS the action reads and writes the same variable. -/
def RankedSL (T : Task (Fin n)) (rho : Fin n → ℕ) : Prop :=
  ∀ a ∈ T.acts, a.pre.var = a.eff.var ∨ rho a.pre.var < rho a.eff.var

/-- `ACap`'s rank certificate is the special case in which no action reads its own effect
variable. -/
theorem rankedSL_of_ranked {T : Task (Fin n)} {rho : Fin n → ℕ} (h : ACap.Ranked T rho) :
    RankedSL T rho :=
  fun a ha => Or.inr (h a ha)

/-! ### §2  Ranks strictly increase along the justification map -/

/-- **A justification link strictly increases the weakened rank.**  The guard variable of the
action at `j` is the variable written at `i`, and the action at `j` does not write that
variable (a chain never writes the same variable twice in a row), so it is not self-reading. -/
theorem rho_lt_justR_sl {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : RankedSL T rho)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i j : Fin π.length} (h : justR π i = some j) :
    rho (wvar π i) < rho (wvar π j) := by
  obtain ⟨-, -, hread⟩ := justR_spec h
  have hpre : (π[j.1]'j.2).pre.var = wvar π i := by
    have h' := hread
    simp only [preAt, List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq] at h'
    exact h'
  have hmem : (π[j.1]'j.2) ∈ T.acts := ACap.step_action_mem hval j
  have hne : wvar π j ≠ wvar π i := justR_wvar_ne h
  have hne2 : (π[j.1]'j.2).pre.var ≠ (π[j.1]'j.2).eff.var := by
    intro hc
    rw [hpre] at hc
    exact hne hc.symm
  rcases hρ _ hmem with heq | hlt
  · exact absurd heq hne2
  · rw [hpre] at hlt
    have hw : wvar π j = (π[j.1]'j.2).eff.var := rfl
    rwa [hw]

/-- Along `k` justification links the weakened rank increases by at least `k`. -/
theorem rho_add_le_rIter_sl {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : RankedSL T rho)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) :
    ∀ (k : ℕ) {i t : Fin π.length}, rIter π k i = some t →
      rho (wvar π i) + k ≤ rho (wvar π t) := by
  intro k
  induction k with
  | zero =>
      intro i t h
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      omega
  | succ k ih =>
      intro i t h
      rw [rIter_succ] at h
      obtain ⟨j, hj, hjt⟩ := Option.bind_eq_some_iff.mp h
      have h1 : rho (wvar π i) + k ≤ rho (wvar π j) := ih hj
      have h2 := rho_lt_justR_sl hρ hval hjt
      omega

/-! ### §3  The level counting (verbatim from `ACap`, with the new link lemma) -/

/-- Steps of level `k + 1` inject into the terminals of rank at least `k + 1`. -/
theorem card_level_le_terminals_rank_sl {T : Task (Fin n)} {rho : Fin n → ℕ}
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hρ : RankedSL T rho) (hpos : ∀ v ∈ written π, 1 ≤ rho v) (hval : T.Valid s π)
    (k : ℕ) :
    (Finset.univ.filter (fun i : Fin π.length => lev π i = k + 1)).card ≤
      (Finset.univ.filter (fun t : Fin π.length =>
        justR π t = none ∧ k + 1 ≤ rho (wvar π t))).card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun i : Fin π.length =>
      if h : lev π i = k + 1 then (exists_term_iter π k i h).choose else i) ?_ ?_
  · intro i hi
    have hi' : lev π i = k + 1 := by simpa using hi
    have hspec := (exists_term_iter π k i hi').choose_spec
    have hbase : 1 ≤ rho (wvar π i) :=
      hpos _ (ACap.mem_written.mpr ⟨π[i.1]'i.2, List.getElem_mem i.2, rfl⟩)
    have hrank := rho_add_le_rIter_sl hρ hval k hspec.1
    beta_reduce
    rw [dif_pos hi']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2, by omega⟩
  · intro i hi i' hi' heq
    have h1 : lev π i = k + 1 := by simpa using hi
    have h2 : lev π i' = k + 1 := by simpa using hi'
    have e1 : (if h : lev π i = k + 1 then (exists_term_iter π k i h).choose else i)
        = (exists_term_iter π k i h1).choose := dif_pos h1
    have e2 : (if h : lev π i' = k + 1 then (exists_term_iter π k i' h).choose else i')
        = (exists_term_iter π k i' h2).choose := dif_pos h2
    beta_reduce at heq
    rw [e1, e2] at heq
    have s1 := (exists_term_iter π k i h1).choose_spec.1
    have s2 := (exists_term_iter π k i' h2).choose_spec.1
    rw [heq] at s1
    exact rIter_inj π k s1 s2

/-! ### §4  The plan length is at most the rank sum -/

/-- **THE RANK-SUM BOUND, weakened hypothesis.**  For a justified plan of a task admitting a
rank that may be violated only on self-reading actions,

    `|pi| <= sum over the variables written by pi of rho v`. -/
theorem length_le_sum_rho_sl {T : Task (Fin n)} {rho : Fin n → ℕ}
    {s : State (Fin n)} {π : List (Action (Fin n))}
    (hρ : RankedSL T rho) (hpos : ∀ v ∈ written π, 1 ≤ rho v) (hval : T.Valid s π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ ∑ v ∈ written π, rho v := by
  classical
  have hD : ∀ i : Fin π.length, lev π i ≤ depth π := lev_le_depth π
  rw [card_eq_sum_lev π (depth π) hD]
  have hstep : ∀ k ∈ Finset.Icc 1 (depth π),
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card ≤
        (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ rho (wvar π t))).card := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact card_level_le_terminals_rank_sl hρ hpos hval (k - 1)
  have hlayer : ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ rho (wvar π t))).card
      ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), rho (wvar π t) := by
    have hcard : ∀ k, (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ rho (wvar π t))).card
        = ∑ t ∈ (Finset.univ : Finset (Fin π.length)),
            (if (justR π t = none ∧ k ≤ rho (wvar π t)) then (1 : ℕ) else 0) := by
      intro k
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun k _ => hcard k), Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : justR π t = none
    · simp only [ht, true_and]
      rw [← Finset.card_filter]
      calc ((Finset.Icc 1 (depth π)).filter (fun k => k ≤ rho (wvar π t))).card
          ≤ (Finset.Icc 1 (rho (wvar π t))).card := by
            apply Finset.card_le_card
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            omega
        _ = rho (wvar π t) := by
            rw [Nat.card_Icc]
            omega
    · simp only [ht, false_and, if_false, Finset.sum_const_zero]
      exact Nat.zero_le _
  have hterm : ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
        rho (wvar π t) ≤ ∑ v ∈ written π, rho v := by
    have hinj : ∀ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
        ∀ t' ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
          wvar π t = wvar π t' → t = t' := by
      intro t ht t' ht' heq
      have hnt : nxt π t = π.length := by
        by_contra hne
        have hlt : nxt π t < π.length := by have := nxt_le π t; omega
        exact hjust t hlt (by simpa using ht)
      have hnt' : nxt π t' = π.length := by
        by_contra hne
        have hlt : nxt π t' < π.length := by have := nxt_le π t'; omega
        exact hjust t' hlt (by simpa using ht')
      have heff : effAt π t.1 = effAt π t'.1 := by
        rw [effAt_getElem t.2, effAt_getElem t'.2]
        exact congrArg some heq
      rcases lt_trichotomy t.1 t'.1 with hlt | heq' | hgt
      · have hle := nxt_le_of_eff π t hlt heff.symm
        omega
      · exact Fin.ext heq'
      · have hle := nxt_le_of_eff π t' hgt heff
        omega
    have hmem : ∀ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none),
        wvar π t ∈ written π := by
      intro t _
      rw [ACap.mem_written]
      exact ⟨π[t.1]'t.2, List.getElem_mem t.2, rfl⟩
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), rho (wvar π t)
        = ∑ v ∈ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).image (wvar π),
            rho v := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          exact hinj x hx y hy hxy
      _ ≤ ∑ v ∈ written π, rho v := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
            exact hmem t ht
          · intro v _ _; exact Nat.zero_le _
  calc ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
      ≤ ∑ k ∈ Finset.Icc 1 (depth π),
          (Finset.univ.filter (fun t : Fin π.length =>
            justR π t = none ∧ k ≤ rho (wvar π t))).card := Finset.sum_le_sum hstep
    _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), rho (wvar π t) :=
        hlayer
    _ ≤ ∑ v ∈ written π, rho v := hterm

/-- **The task-level rank bound, weakened hypothesis.** -/
theorem minLen_le_sum_rank_sl (T : Task (Fin n)) (hT : T.Solvable) {rho : Fin n → ℕ}
    (hρ : RankedSL T rho) (hpos : ∀ v ∈ ACap.effVars T, 1 ≤ rho v) :
    Witness.minLen T ≤ ∑ v ∈ ACap.effVars T, rho v := by
  classical
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  have hval : T.Valid T.init π := hsol.1
  have hsub0 : written π ⊆ ACap.effVars T := by
    intro v hv
    rw [ACap.mem_effVars]
    obtain ⟨a, ha, hav⟩ := ACap.mem_written.mp hv
    exact ⟨a, ACap.mem_acts_of_valid hval a ha, hav⟩
  have h1 : π.length ≤ ∑ v ∈ written π, rho v :=
    length_le_sum_rho_sl hρ (fun v hv => hpos v (hsub0 hv)) hval hjust
  have h2 : ∑ v ∈ written π, rho v ≤ ∑ v ∈ ACap.effVars T, rho v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rw [ACap.mem_effVars]
      obtain ⟨a, ha, hav⟩ := ACap.mem_written.mp hv
      exact ⟨a, ACap.mem_acts_of_valid hval a ha, hav⟩
    · intro v _ _; exact Nat.zero_le _
  omega

/-! ### §5  The ancestor-count rank in the non-self graph -/

theorem dep'_single {T : Task (Fin n)} {u v : Fin n} (h : Dep' T u v) : DepReach' T u v :=
  Relation.ReflTransGen.single h

theorem depReach'_trans {T : Task (Fin n)} {u v w : Fin n}
    (h1 : DepReach' T u v) (h2 : DepReach' T v w) : DepReach' T u w :=
  Relation.ReflTransGen.trans h1 h2

theorem depReach'_refl (T : Task (Fin n)) (u : Fin n) : DepReach' T u u :=
  Relation.ReflTransGen.refl

/-- **The ancestor-count rank** in the non-self dependency graph. -/
noncomputable def rhoStar' (T : Task (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact ((ACap.effVars T).filter (fun w => DepReach' T w v)).card

theorem rhoStar'_def (T : Task (Fin n)) (v : Fin n) :
    rhoStar' T v = ((ACap.effVars T).filter (fun w => DepReach' T w v)).card := rfl

/-- Reachability is antisymmetric in a graph with no cycle of length `>= 2`. -/
theorem dep'_no_cycle {T : Task (Fin n)} (hac : AcyclicD' T) {u v : Fin n}
    (h1 : DepReach' T u v) (h2 : DepReach' T v u) : u = v := by
  by_contra hne
  have h1' : Relation.TransGen (Dep' T) u v := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with h | h
    · exact absurd h.symm hne
    · exact h
  have h2' : Relation.TransGen (Dep' T) v u := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with h | h
    · exact absurd h hne
    · exact h
  exact hac u (h1'.trans h2')

/-- **The ancestor count in `Dep'` is a weakened rank certificate.**  An action is either
self-reading (the exempted case) or its guard reaches its effect by a `Dep'` edge, and then
every ancestor of the guard is an ancestor of the effect, with the effect itself added. -/
theorem rhoStar'_ranked (T : Task (Fin n)) (hac : AcyclicD' T) : RankedSL T (rhoStar' T) := by
  classical
  intro a ha
  by_cases hself : a.pre.var = a.eff.var
  · exact Or.inl hself
  refine Or.inr ?_
  have hdep : Dep' T a.pre.var a.eff.var := ⟨hself, ⟨a, ha, rfl, rfl⟩⟩
  have hsub : (ACap.effVars T).filter (fun w => DepReach' T w a.pre.var) ⊆
      (ACap.effVars T).filter (fun w => DepReach' T w a.eff.var) := by
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, depReach'_trans hw.2 (dep'_single hdep)⟩
  have hmemv : a.eff.var ∈ (ACap.effVars T).filter (fun w => DepReach' T w a.eff.var) := by
    simp only [Finset.mem_filter]
    exact ⟨ACap.mem_effVars.mpr ⟨a, ha, rfl⟩, depReach'_refl T _⟩
  have hnotin : a.eff.var ∉ (ACap.effVars T).filter (fun w => DepReach' T w a.pre.var) := by
    simp only [Finset.mem_filter]
    rintro ⟨-, hreach⟩
    have heq : a.pre.var = a.eff.var :=
      (dep'_no_cycle (u := a.eff.var) (v := a.pre.var) hac hreach (dep'_single hdep)).symm
    exact hself heq
  have hssub : (ACap.effVars T).filter (fun w => DepReach' T w a.pre.var) ⊂
      (ACap.effVars T).filter (fun w => DepReach' T w a.eff.var) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    rw [← heq] at hmemv
    exact hnotin hmemv
  rw [rhoStar'_def, rhoStar'_def]
  exact Finset.card_lt_card hssub

/-- The weakened hypothesis is exactly the existence of a weakened rank certificate. -/
theorem rankedSL_of_acyclicD' {T : Task (Fin n)} (hac : AcyclicD' T) :
    ∃ rho : Fin n → ℕ, RankedSL T rho :=
  ⟨rhoStar' T, rhoStar'_ranked T hac⟩

/-- A weakened rank certificate forbids dependency cycles of length `>= 2`. -/
theorem acyclicD'_of_rankedSL {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : RankedSL T rho) :
    AcyclicD' T := by
  have step_lt : ∀ {x y : Fin n}, Dep' T x y → rho x < rho y := by
    intro x y hxy
    obtain ⟨hne, a, ha, h1, h2⟩ := hxy
    subst h1
    subst h2
    rcases hρ a ha with heq | hlt
    · exact absurd heq hne
    · exact hlt
  have key : ∀ {x y : Fin n}, Relation.TransGen (Dep' T) x y → rho x < rho y := by
    intro x y h
    induction h with
    | single hstep => exact step_lt hstep
    | tail _ hstep ih => exact lt_trans ih (step_lt hstep)
  intro v hcyc
  exact absurd (key hcyc) (lt_irrefl _)

/-! ### §6  The ancestor-count rank sums to at most `m (m + 1) / 2` -/

/-- The triangular rank sum, in the non-self graph. -/
theorem sum_rhoStar'_le {T : Task (Fin n)} (hac : AcyclicD' T) :
    ∑ v ∈ ACap.effVars T, rhoStar' T v ≤
      (ACap.effVars T).card * ((ACap.effVars T).card + 1) / 2 := by
  classical
  set U := ACap.effVars T with hU
  set P : Finset (Fin n × Fin n) := (U ×ˢ U).filter (fun p => DepReach' T p.1 p.2) with hP
  set swap : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, p.1) with hswap
  have memP : ∀ {p : Fin n × Fin n}, p ∈ P ↔ (p.1 ∈ U ∧ p.2 ∈ U ∧ DepReach' T p.1 p.2) := by
    intro p
    rw [hP, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hsum : ∑ v ∈ U, rhoStar' T v = P.card := by
    have hmaps : (P : Set (Fin n × Fin n)).MapsTo Prod.snd U := by
      intro p hp
      have h := memP.mp hp
      exact h.2.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hfib : P.filter (fun p => p.2 = v) =
        (U.filter (fun w => DepReach' T w v)).image (fun w => (w, v)) := by
      apply Finset.ext
      intro p
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hp, hpv⟩
        have h := memP.mp hp
        exact ⟨p.1, by rw [Finset.mem_filter]; exact ⟨h.1, hpv ▸ h.2.2⟩, Prod.ext rfl hpv.symm⟩
      · rintro ⟨w, hw, rfl⟩
        rw [Finset.mem_filter] at hw
        exact ⟨memP.mpr ⟨hw.1, hv, hw.2⟩, rfl⟩
    rw [hfib, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), rhoStar'_def,
      hU]
  have hPle : P.card ≤ U.card * (U.card + 1) / 2 := by
    have hsubU : P ∪ P.image swap ⊆ U ×ˢ U := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have h := memP.mp hp
        exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have h := memP.mp hq
        exact Finset.mem_product.mpr ⟨h.2.1, h.1⟩
    have hcard_union : (P ∪ P.image swap).card ≤ U.card * U.card := by
      have h := Finset.card_le_card hsubU
      rwa [Finset.card_product] at h
    have hcard_image : (P.image swap).card = P.card := by
      rw [Finset.card_image_of_injective]
      intro a b hab
      exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    have hdiag : P ∩ P.image swap ⊆ (U ×ˢ U).filter (fun p => p.1 = p.2) := by
      intro p hp
      rw [Finset.mem_inter] at hp
      obtain ⟨hpP, hpI⟩ := hp
      have h1 := memP.mp hpP
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hpI
      have h2 := memP.mp hq
      have e1 : q.2 = p.1 := congrArg Prod.fst hqp
      have e2 : q.1 = p.2 := congrArg Prod.snd hqp
      have hback : DepReach' T p.2 p.1 := by rw [← e2, ← e1]; exact h2.2.2
      have heq : p.1 = p.2 := dep'_no_cycle hac h1.2.2 hback
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1.1, h1.2.1⟩, heq⟩
    have hcard_diag : ((U ×ˢ U).filter (fun p => p.1 = p.2)).card ≤ U.card := by
      refine Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => p.1) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
        have hp2 := hp.2
        have hq2 := hq.2
        exact Prod.ext heq (by rw [← hp2, ← hq2]; exact heq)
    have hie := Finset.card_union_add_card_inter P (P.image swap)
    have h2 : (P ∩ P.image swap).card ≤ U.card :=
      le_trans (Finset.card_le_card hdiag) hcard_diag
    have h3 : 2 * P.card ≤ U.card * (U.card + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  rw [hsum]
  exact hPle

/-! ### §7  The main theorem -/

/-- **THE ACYCLIC CAP WITH SELF-LOOPS.**  If the read->write dependency digraph of a solvable
task has no cycle of length `>= 2` (equivalently: becomes acyclic after its self-loops are
removed), then

    `minLen T <= m (m + 1) / 2`,   `m = #{v : some action of T writes v} <= n`.

This strictly generalises `ACap.minLen_le_tri_of_acyclic`: `ACap.Ranked` implies
`RankedSL` (`rankedSL_of_ranked`), and a task with a self-reading action is outside `ACap`'s
hypothesis while inside this one. -/
theorem minLen_le_tri_of_no_selfCycle (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD' T) :
    Witness.minLen T ≤ (ACap.effVars T).card * ((ACap.effVars T).card + 1) / 2 := by
  have hpos : ∀ v ∈ ACap.effVars T, 1 ≤ rhoStar' T v := by
    intro v hv
    rw [rhoStar'_def]
    have hmem : v ∈ (ACap.effVars T).filter (fun w => DepReach' T w v) := by
      simp only [Finset.mem_filter]
      exact ⟨hv, depReach'_refl T v⟩
    have := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  have h1 := minLen_le_sum_rank_sl T hT (rhoStar'_ranked T hac) hpos
  have h2 := sum_rhoStar'_le (T := T) hac
  omega

/-- The same bound with `n`. -/
theorem minLen_le_tri_of_no_selfCycle' (T : Task (Fin n)) (hT : T.Solvable)
    (hac : AcyclicD' T) : Witness.minLen T ≤ n * (n + 1) / 2 := by
  have h1 := minLen_le_tri_of_no_selfCycle T hT hac
  have h2 : (ACap.effVars T).card ≤ n := by
    have := Finset.card_le_univ (s := ACap.effVars T)
    simpa using this
  have h3 : (ACap.effVars T).card * ((ACap.effVars T).card + 1) ≤ n * (n + 1) := by
    have := Nat.mul_le_mul h2 (Nat.succ_le_succ h2)
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
  omega

/-- **Compatibility with `ACap`**: the acyclic cap is the special case of the theorem above in
which no action reads its own effect variable. -/
theorem minLen_le_tri_of_acyclic_sl (T : Task (Fin n)) (hT : T.Solvable)
    (hac : ACap.AcyclicD T) :
    Witness.minLen T ≤ (ACap.effVars T).card * ((ACap.effVars T).card + 1) / 2 := by
  refine minLen_le_tri_of_no_selfCycle T hT (fun v hcyc => hac v ?_)
  -- a `Dep'`-cycle is a `Dep`-cycle
  have key : ∀ {x y : Fin n}, Relation.TransGen (Dep' T) x y → Relation.TransGen (ACap.Dep T) x y := by
    intro x y h
    induction h with
    | single hstep => exact Relation.TransGen.single hstep.2
    | tail _ hstep ih => exact ih.tail hstep.2
  exact key hcyc

/-- `ACap`'s own theorem, recovered from this file (consistency check). -/
theorem minLen_le_tri_of_acyclic_recovered (T : Task (Fin n)) (hT : T.Solvable)
    (hac : ACap.AcyclicD T) :
    Witness.minLen T ≤ (ACap.effVars T).card * ((ACap.effVars T).card + 1) / 2 :=
  minLen_le_tri_of_acyclic_sl T hT hac


/-! ### §7b  The detour count is identically zero in this class

`Justify` decomposes a justification chain into its distinct variables plus its *laps*
(`lev = distinct + laps`), and `lev <= n + laps`.  So a linear depth bound is exactly a lap
bound.  In the class of this file the lap count is ZERO: every chain is variable-simple.
This is the precise sense in which the acyclic proof survives.
-/

/-- A single justification link is a NON-self dependency edge (a chain never writes the same
variable twice in a row). -/
theorem dep'_step {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {a b : Fin π.length} (h : justR π a = some b) :
    Dep' T (wvar π a) (wvar π b) := by
  obtain ⟨-, -, hread⟩ := justR_spec h
  have hpre : (π[b.1]'b.2).pre.var = wvar π a := by
    have h' := hread
    simp only [preAt, List.getElem?_eq_getElem b.2, Option.map_some, Option.some.injEq] at h'
    exact h'
  exact ⟨fun hc => justR_wvar_ne h hc.symm,
    ⟨π[b.1]'b.2, ACap.step_action_mem hval b, hpre, rfl⟩⟩

/-- A nonempty stretch of a justification chain is a `Dep'`-path. -/
theorem rIter_transGen_dep' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hval : T.Valid s π) :
    ∀ (k : ℕ) {a b : Fin π.length}, rIter π (k + 1) a = some b →
      Relation.TransGen (Dep' T) (wvar π a) (wvar π b) := by
  intro k
  induction k with
  | zero =>
      intro a b h
      rw [rIter_one] at h
      exact Relation.TransGen.single (dep'_step hval h)
  | succ k ih =>
      intro a b h
      rw [rIter_succ] at h
      obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp h
      exact (ih hc).tail (dep'_step hval hcb)

/-- Any stretch of a justification chain is a `Dep'`-path. -/
theorem rIter_depReach' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hval : T.Valid s π) :
    ∀ (k : ℕ) {a b : Fin π.length}, rIter π k a = some b →
      DepReach' T (wvar π a) (wvar π b) := by
  intro k
  cases k with
  | zero =>
      intro a b h
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      exact depReach'_refl T _
  | succ j =>
      intro a b h
      exact Relation.TransGen.to_reflTransGen (rIter_transGen_dep' hval j h)

/-- The `k`-th iterate of the justification map, in "some" form. -/
theorem rIter_get {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ} (h : k < lev π i) :
    rIter π k i = some ((rIter π k i).get
      (Option.isSome_iff_ne_none.mpr (lev_min π i h))) :=
  (Option.some_get _).symm

/-- **Two chain elements with the same variable force a `Dep'`-cycle**, which the hypothesis
forbids. -/
theorem no_repeat {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hac : AcyclicD' T) (hval : T.Valid s π) {a b : Fin π.length} {m : ℕ}
    (hm : 1 ≤ m) (hstep : rIter π m a = some b) (heq : wvar π a = wvar π b) : False := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hcyc : Relation.TransGen (Dep' T) (wvar π a) (wvar π b) :=
    rIter_transGen_dep' hval m' hstep
  exact hac (wvar π a) (heq ▸ hcyc)

/-- **NO LAPS**: in the class of this file every justification chain is variable-simple, so
`Justify.chainVars` is a `Nodup` list. -/
theorem chainVars_nodup_of_acyclicD' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hac : AcyclicD' T) (hval : T.Valid s π)
    (i : Fin π.length) : (chainVars π i).Nodup := by
  classical
  rw [chainVars, List.nodup_ofFn]
  intro k k' hkk
  set a := (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2)) with ha
  set b := (rIter π k'.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k'.2)) with hb
  have hkk' : wvar π a = wvar π b := hkk
  have hk : rIter π k.1 i = some a := by rw [ha]; exact rIter_get k.2
  have hk' : rIter π k'.1 i = some b := by rw [hb]; exact rIter_get k'.2
  by_contra hne
  have hvne : k.1 ≠ k'.1 := fun h => hne (Fin.ext h)
  have hshift : ∀ {p q : ℕ}, p < q → ∀ {u v : Fin π.length},
      rIter π p i = some u → rIter π q i = some v → rIter π (q - p) u = some v := by
    intro p q hpq u v hp hq
    have hadd := rIter_add π p (q - p) i
    rw [show p + (q - p) = q by omega, hq, hp] at hadd
    simpa using hadd.symm
  rcases lt_or_gt_of_ne hvne with hlt | hlt
  · have hstep : rIter π (k'.1 - k.1) a = some b := hshift hlt hk hk'
    exact no_repeat hac hval (by omega) hstep hkk'
  · have hstep : rIter π (k.1 - k'.1) b = some a := hshift hlt hk' hk
    exact no_repeat hac hval (by omega) hstep hkk'.symm

/-- **The lap count of every chain of every justified plan is ZERO.** -/
theorem laps_eq_zero_of_acyclicD' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hac : AcyclicD' T) (hval : T.Valid s π)
    (i : Fin π.length) : laps π i = 0 := by
  have hnd := chainVars_nodup_of_acyclicD' hac hval i
  have h1 : (chainVars π i).dedup = chainVars π i := List.dedup_eq_self.mpr hnd
  have h2 : (chainVars π i).length = lev π i := chainVars_length π i
  have h3 : lev π i = (chainVars π i).dedup.length + laps π i := lev_eq_distinct_add_laps π i
  rw [h1, h2] at h3
  omega

/-- Consequently every chain in this class has length at most `n`. -/
theorem lev_le_of_acyclicD' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hac : AcyclicD' T) (hval : T.Valid s π)
    (i : Fin π.length) : lev π i ≤ n := by
  have h := lev_le_n_add_laps π i
  rw [laps_eq_zero_of_acyclicD' hac hval i] at h
  omega


/-- **The justification depth is at most `n`** in this class. -/
theorem depth_le_n_of_acyclicD' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hac : AcyclicD' T) (hval : T.Valid s π) : depth π ≤ n :=
  Finset.sup_le (fun i _ => lev_le_of_acyclicD' hac hval i)

/-- The depth route gives `|pi| <= n * depth <= n^2` on this class. -/
theorem length_le_n_sq_of_acyclicD' {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hac : AcyclicD' T) (hval : T.Valid s π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ n * n := by
  have h1 := length_le_n_mul_depth π hjust
  have h2 := depth_le_n_of_acyclicD' hac hval
  calc π.length ≤ n * depth π := h1
    _ ≤ n * n := Nat.mul_le_mul_left _ h2

/-- The same, in `minLen` currency (weaker than `tri` but on the depth route). -/
theorem minLen_le_n_sq_of_acyclicD' (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD' T) :
    Witness.minLen T ≤ n * n := by
  obtain ⟨π, hsol, hlen, hjust, _hdep⟩ := justDepth_spec T hT
  have hval : T.Valid T.init π := hsol.1
  have h1 : π.length ≤ n * n := length_le_n_sq_of_acyclicD' hac hval hjust
  omega


/-! ### §10  VALUE MATCHING: every justification chain is a walk in the LITERAL digraph

This is the bridge between `Justify`'s chains and the literal digraph `M6.Arc` of
`Condensation`.  A chain link `i ~> j` reads the variable written at `i` and, because `j` is
never later than the next write of that variable, the value it reads IS the value written at
`i`: consecutive chain elements are joined by an ARC OF THE LITERAL DIGRAPH, i.e. by an action
whose precondition literal is the effect literal of the previous chain element.

CONSEQUENCE (the copy-rank class).  `Acyclic.exists_plan_length_le_of_copyRank` bounds the class
"some literal rank decreases along every non-flip action" by `n * B + B * n`.  Along a chain
every link uses a NON-flip action (a chain never writes the same variable twice in a row), so on
that class the literal rank strictly decreases along every chain -- hence `lev <= B` and

    minLen T <= n * B        (half of the recorded bound; 2 n^2 for B = 2n).
-/

/-- The literal written by the step at index `i`. -/
def effLit {π : List (Action (Fin n))} (i : Fin π.length) : Lit (Fin n) :=
  ⟨wvar π i, (π[i.1]'i.2).eff.val⟩

/-- Applicability at an index, read off the prefix state. -/
theorem sat_pre_take {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ (i : ℕ) (hi : i < π.length), (run s (π.take i)).Sat (π[i]).pre := by
  induction π generalizing s with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons x t ih =>
      intro i hi
      match i with
      | 0 => exact h.2.1
      | j + 1 =>
          have hj : j < t.length := by simpa using hi
          have h0 : (x :: t)[j + 1] = t[j] := List.getElem_cons_succ x t j hi
          have h1 : (x :: t).take (j + 1) = x :: t.take j := List.take_succ_cons
          rw [h0, h1]
          exact ih h.2.2 j hj

/-- The state after the step at `i` is the step applied to the state before it. -/
theorem run_take_succ_apply {s : State (Fin n)} {π : List (Action (Fin n))} {i : ℕ}
    (hi : i < π.length) :
    run s (π.take (i + 1)) = step (run s (π.take i)) (π[i]'hi) := by
  have htake : π.take (i + 1) = π.take i ++ [π[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [htake, Bounds.run_append]
  rfl

/-- Right after the step at `i` its variable carries its effect value. -/
theorem run_take_succ_val {s : State (Fin n)} {π : List (Action (Fin n))} {i : ℕ}
    (hi : i < π.length) :
    (run s (π.take (i + 1))) ((π[i]'hi).eff.var) = (π[i]'hi).eff.val := by
  rw [run_take_succ_apply hi]
  exact State.set_same _ _

/-- **VALUE MATCHING along a justification link**: the value read at `j` is the value written
at `i`.  Nothing rewrites the variable between the two indices, so the read sees the write. -/
theorem chain_val {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {i j : Fin π.length} (hij : i.1 < j.1) (hj : j.1 < nxt π i)
    (hread : preAt π j.1 = some (wvar π i)) :
    (π[j.1]'j.2).pre.val = (π[i.1]'i.2).eff.val := by
  have hvar : (π[j.1]'j.2).pre.var = wvar π i := by
    have h' := hread
    simp only [preAt, List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq] at h'
    exact h'
  have h1 : (run s (π.take j.1)) (wvar π i) = (π[j.1]'j.2).pre.val := by
    rw [← hvar]
    exact sat_pre_take hval j.1 j.2
  have h2 : (run s (π.take (i.1 + 1))) (wvar π i) = (π[i.1]'i.2).eff.val :=
    run_take_succ_val i.2
  have hsplit : π.take j.1 =
      π.take (i.1 + 1) ++ (π.drop (i.1 + 1)).take (j.1 - (i.1 + 1)) := by
    conv_lhs => rw [← List.take_append_drop (i.1 + 1) (π.take j.1)]
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  have hW : ∀ a ∈ (π.drop (i.1 + 1)).take (j.1 - (i.1 + 1)), a.eff.var ≠ wvar π i := by
    intro a ha heff
    obtain ⟨k, hk1, hk2, hk3⟩ := exists_index_of_mem_take_drop (π := π) (i := i.1) (j := j.1) ha
    have hk : k < π.length := (List.getElem?_eq_some_iff.mp hk3).choose
    have : effAt π k = some (wvar π i) := by
      show Option.map (fun a => a.eff.var) (π[k]?) = some (wvar π i)
      rw [hk3]
      simp [heff]
    exact nxt_min π i hk1 (by omega) this
  have h3 : (run s (π.take j.1)) (wvar π i) = (run s (π.take (i.1 + 1))) (wvar π i) := by
    rw [hsplit, Bounds.run_append]
    exact run_apply_of_no_write hW
  rw [h1, h2] at h3
  exact h3

/-- **A justification link is an arc of the literal digraph**, realized by a NON-flip action. -/
theorem chain_arc {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {i j : Fin π.length} (h : justR π i = some j) :
    M6.Arc T (effLit i) (effLit j) ∧ wvar π i ≠ wvar π j := by
  obtain ⟨hij, hj, hread⟩ := justR_spec h
  have hvar : (π[j.1]'j.2).pre.var = wvar π i := by
    have h' := hread
    simp only [preAt, List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq] at h'
    exact h'
  have hv := chain_val hval hij hj hread
  refine ⟨⟨π[j.1]'j.2, ACap.step_action_mem hval j, ?_, ?_, rfl, rfl⟩, ?_⟩
  · show (π[j.1]'j.2).pre.var = (effLit i).var
    rw [hvar]
    rfl
  · show (π[j.1]'j.2).pre.val = (effLit i).val
    exact hv
  · exact fun hc => justR_wvar_ne h hc.symm

/-- **The literal rank strictly decreases along a chain link** on the copy-rank class. -/
theorem chain_rank_lt {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {rk : Lit (Fin n) → ℕ}
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    {i j : Fin π.length} (h : justR π i = some j) :
    rk (effLit j) < rk (effLit i) := by
  obtain ⟨harc, hne⟩ := chain_arc hval h
  obtain ⟨a, ha, h1, h2, h3, h4⟩ := harc
  have e1 : effLit i = a.pre := by
    show (⟨(effLit i).var, (effLit i).val⟩ : Lit (Fin n)) = ⟨a.pre.var, a.pre.val⟩
    rw [← h1, ← h2]
  have e2 : effLit j = a.eff := by
    show (⟨(effLit j).var, (effLit j).val⟩ : Lit (Fin n)) = ⟨a.eff.var, a.eff.val⟩
    rw [← h3, ← h4]
  have hne' : a.pre.var ≠ a.eff.var := by
    rw [h1, h3]
    exact hne
  calc rk (effLit j) = rk a.eff := by rw [e2]
    _ < rk a.pre := hrank a ha hne'
    _ = rk (effLit i) := by rw [e1]

/-- Along `m` chain links the literal rank decreases by at least `m`. -/
theorem chain_rank_add {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {rk : Lit (Fin n) → ℕ}
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre) :
    ∀ (m : ℕ) {a b : Fin π.length}, rIter π m a = some b →
      rk (effLit b) + m ≤ rk (effLit a) := by
  intro m
  induction m with
  | zero =>
      intro a b h
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      omega
  | succ m ih =>
      intro a b h
      rw [rIter_succ] at h
      obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp h
      have h1 := ih hc
      have h2 := chain_rank_lt hval hrank hcb
      omega

/-- **The justification depth is at most `B` on the copy-rank class.** -/
theorem lev_le_of_copyRank {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {rk : Lit (Fin n) → ℕ} {B : ℕ}
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) (i : Fin π.length) : lev π i ≤ B := by
  have hk : lev π i = (lev π i - 1) + 1 := by have := lev_pos π i; omega
  obtain ⟨t, ht, -⟩ := exists_term_iter π (lev π i - 1) i hk
  have h1 : rk (effLit t) + (lev π i - 1) ≤ rk (effLit i) := chain_rank_add hval hrank _ ht
  have h2 : rk (effLit i) < B := hB _
  omega

/-- **Depth bound on the copy-rank class.** -/
theorem depth_le_of_copyRank {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hval : T.Valid s π) {rk : Lit (Fin n) → ℕ} {B : ℕ}
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) : depth π ≤ B :=
  Finset.sup_le (fun i _ => lev_le_of_copyRank hval hrank hB i)

/-- **THE COPY-RANK BOUND, halved.**  `Acyclic.exists_plan_length_le_of_copyRank` gives
`n * B + B * n`; the chain argument gives `n * B`. -/
theorem length_le_mul_of_copyRank {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hval : T.Valid s π) {rk : Lit (Fin n) → ℕ} {B : ℕ}
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ n * B := by
  have h1 := length_le_n_mul_depth π hjust
  have h2 := depth_le_of_copyRank hval hrank hB
  calc π.length ≤ n * depth π := h1
    _ ≤ n * B := Nat.mul_le_mul_left _ h2

/-- **`minLen <= n * B` on the copy-rank class.** -/
theorem minLen_le_mul_of_copyRank (T : Task (Fin n)) (hT : T.Solvable) {rk : Lit (Fin n) → ℕ}
    {B : ℕ} (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) : Witness.minLen T ≤ n * B := by
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  have hval : T.Valid T.init π := hsol.1
  have h1 := length_le_mul_of_copyRank hval hrank hB hjust
  omega

/-- **`minLen <= 2 n^2` on the copy-rank class** (the recorded bound is `4 n^2`). -/
theorem minLen_le_two_n_sq_of_copyRank (T : Task (Fin n)) (hT : T.Solvable)
    {rk : Lit (Fin n) → ℕ}
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < 2 * n) : Witness.minLen T ≤ 2 * n ^ 2 := by
  have h1 := minLen_le_mul_of_copyRank T hT hrank hB
  have h2 : n * (2 * n) = 2 * n ^ 2 := by ring
  omega


/-- The `exists pi` form, directly comparable with
`Witness.exists_plan_length_le_of_copyRank` (which gives `n * B + B * n`). -/
theorem exists_plan_length_le_mul_of_copyRank (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre)
    (hB : ∀ l : Lit (Fin n), rk l < B) (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ n * B := by
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  exact ⟨π, hsol, by
    have h1 := length_le_mul_of_copyRank hsol.1 hrank hB hjust
    omega⟩

/-! ### §8  Strictness: a machine-checked witness inside the wider class -/

/-- The initial state of a three-variable example. -/
def exInit : State (Fin 3) := fun _ => false

/-- The goal of the example: `x2 = 1`. -/
def exGoal : Finset (Lit (Fin 3)) := {(⟨2, true⟩ : Lit (Fin 3))}

/-- `x0 := 1` (a SELF-READING action), then `x1 := 1`, then `x2 := 1`. -/
def exActs : Finset (Action (Fin 3)) :=
  {⟨⟨0, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩}

/-- The three-variable example task. -/
def exT : Task (Fin 3) := ⟨exInit, exGoal, exActs⟩

/-- The self-loop of its dependency digraph. -/
theorem ex_selfLoop : ACap.Dep exT 0 0 :=
  ⟨⟨⟨0, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

/-- So `ACap.AcyclicD` FAILS on it: the acyclic cap does not apply. -/
theorem ex_not_acyclicD : ¬ ACap.AcyclicD exT := by
  intro h
  exact h 0 (Relation.TransGen.single ex_selfLoop)

/-- The two non-self dependency edges. -/
theorem ex_dep' : Dep' exT 0 1 ∧ Dep' exT 1 2 :=
  ⟨⟨by decide, ⟨⟨⟨0, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩⟩,
   ⟨by decide, ⟨⟨⟨1, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩⟩⟩

/-- Every non-self dependency edge strictly increases the variable index. -/
theorem ex_dep'_lt : ∀ {u v : Fin 3}, Dep' exT u v → u.val < v.val := by
  intro u v h
  obtain ⟨hne, a, ha, h1, h2⟩ := h
  simp only [exT, exActs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact absurd (h1.symm.trans h2) hne
  · rw [← h1, ← h2]; decide
  · rw [← h1, ← h2]; decide

/-- **The example is inside the wider class**: no dependency cycle of length `>= 2`. -/
theorem ex_acyclicD' : AcyclicD' exT := by
  have key : ∀ {x y : Fin 3}, Relation.TransGen (Dep' exT) x y → x.val < y.val := by
    intro x y h
    induction h with
    | single hstep => exact ex_dep'_lt hstep
    | tail _ hstep ih => exact Nat.lt_trans ih (ex_dep'_lt hstep)
  intro v hcyc
  exact absurd (key hcyc) (lt_irrefl _)

/-- The plan `x0 := 1`, `x1 := 1`, `x2 := 1` solves the task. -/
theorem ex_solves : exT.Solves [⟨⟨0, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩,
    ⟨⟨1, true⟩, ⟨2, true⟩⟩] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩, ?_⟩
  intro l hl
  simp only [exT, exGoal, Finset.mem_singleton] at hl
  subst hl
  decide

theorem ex_solvable : exT.Solvable := ⟨_, ex_solves⟩

/-- The wider cap applies where `ACap` does not. -/
theorem ex_bound : Witness.minLen exT ≤ 3 * (3 + 1) / 2 :=
  minLen_le_tri_of_no_selfCycle' exT ex_solvable ex_acyclicD'

end SelfRank
end Strips11

#print axioms Strips11.SelfRank.rho_lt_justR_sl
#print axioms Strips11.SelfRank.length_le_sum_rho_sl
#print axioms Strips11.SelfRank.minLen_le_sum_rank_sl
#print axioms Strips11.SelfRank.rhoStar'_ranked
#print axioms Strips11.SelfRank.rankedSL_of_ranked
#print axioms Strips11.SelfRank.acyclicD'_of_rankedSL
#print axioms Strips11.SelfRank.sum_rhoStar'_le
#print axioms Strips11.SelfRank.minLen_le_tri_of_no_selfCycle
#print axioms Strips11.SelfRank.minLen_le_tri_of_no_selfCycle'
#print axioms Strips11.SelfRank.minLen_le_tri_of_acyclic_sl
#print axioms Strips11.SelfRank.rankedSL_of_acyclicD'
#print axioms Strips11.SelfRank.ex_solves
#print axioms Strips11.SelfRank.ex_acyclicD'
#print axioms Strips11.SelfRank.ex_not_acyclicD
#print axioms Strips11.SelfRank.rIter_transGen_dep'
#print axioms Strips11.SelfRank.chainVars_nodup_of_acyclicD'
#print axioms Strips11.SelfRank.laps_eq_zero_of_acyclicD'
#print axioms Strips11.SelfRank.lev_le_of_acyclicD'
#print axioms Strips11.SelfRank.depth_le_n_of_acyclicD'
#print axioms Strips11.SelfRank.length_le_n_sq_of_acyclicD'
#print axioms Strips11.SelfRank.minLen_le_n_sq_of_acyclicD'
#print axioms Strips11.SelfRank.sat_pre_take
#print axioms Strips11.SelfRank.chain_val
#print axioms Strips11.SelfRank.chain_arc
#print axioms Strips11.SelfRank.chain_rank_lt
#print axioms Strips11.SelfRank.lev_le_of_copyRank
#print axioms Strips11.SelfRank.length_le_mul_of_copyRank
#print axioms Strips11.SelfRank.minLen_le_mul_of_copyRank
#print axioms Strips11.SelfRank.minLen_le_two_n_sq_of_copyRank
#print axioms Strips11.SelfRank.exists_plan_length_le_mul_of_copyRank
#print axioms Strips11.SelfRank.ex_bound

#check @Strips11.SelfRank.minLen_le_tri_of_no_selfCycle
#check @Strips11.SelfRank.rankedSL_of_acyclicD'
