/-
  **THE ACYCLIC CAP IS A THEOREM**: `D` acyclic => `minLen T <= tri(|effVars T|) <= n(n-1)/2`
  (swarm smw53onkt, member m3; addendum 163; independently re-proved by smw53tdna m2 `AcycTri.lean`
  and m5 `AcyclicCap.lean`).

      minLen_le_tri_of_acyclic :  T.Solvable -> AcyclicD T -> minLen T <= tri((effVars T).card)
      minLen_le_sum_rank       :  T.Solvable -> Ranked T rho -> minLen T <= sum_{v in effVars T} rho v
      ranked_of_acyclicD / acyclicD_of_ranked : a strict action rank is EQUIVALENT to acyclicity of D
      sum_rhoStar_le           :  the ancestor-count rank sums to at most tri(|effVars T|)

  `AcyclicD T := forall v, not TransGen (Dep T) v v`, `Dep T u v := exists a in T.acts, a.pre.var = u
  and a.eff.var = v`; `effVars T` = the variables some action writes.  For a fully acyclic task a
  `D`-source is never written, so `|effVars T| <= n-1` and the bound is `n(n-1)/2`.  SHARP: the
  6-variable shift register attains `tri(5) = 15` against its total goal (`M1Acyc.tri_attained`).

  WHY IT WORKS: `justR` sends a step to the first later step reading the variable it wrote, and that
  variable's rank strictly increases along `justR` because the reader writes its own variable and
  `rank pre < rank eff`.  So a chain ending at rank `h` has at most `h` steps; chain ends are last
  writes of distinct variables; and the ancestor-count rank plus inclusion-exclusion on
  `{(w,v) : w reaches v}` gives the triangular sum.  **No state potential and no descent** -- which is
  why the tree's `path6_not_descends_reachable` never applied here: acyclicity yields a rank on
  VARIABLES through the action relation, not a potential on STATES.

  LIMIT, and it must be quoted with the theorem: `D` acyclic excludes EVERY extremal task in the
  tree (`Path6`, `Path7`, `Cert8b`, `SCC8`, `P_n`, `TwoGoal8b` and both ring families all have cyclic
  `D`).  This settles a class, not the question.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Justify

namespace Strips11
namespace ACap

open Strips11.Justify

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §1  Effect variables, rank certificates, and basic facts -/

/-- The variables that some action of the task writes (its effect variables). -/
noncomputable def effVars (T : Task (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ a ∈ T.acts, a.eff.var = v)

theorem mem_effVars {T : Task (Fin n)} {v : Fin n} :
    v ∈ effVars T ↔ ∃ a ∈ T.acts, a.eff.var = v := by
  classical simp [effVars]

/-- **A rank certificate.**  Every action's guard variable has strictly smaller rank than its
effect variable.  This is acyclicity of the read->write dependency digraph (an edge `u -> v` exists
when some action reads `u` and writes `v`), in the form a proof can consume. -/
def Ranked (T : Task (Fin n)) (rho : Fin n → ℕ) : Prop :=
  ∀ a ∈ T.acts, rho a.pre.var < rho a.eff.var

/-- Every action occurring in a valid plan belongs to the task. -/
theorem mem_acts_of_valid {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π →
      ∀ a ∈ π, a ∈ T.acts := by
  intro s π h
  induction π generalizing s with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons b t ih =>
      intro a ha
      obtain ⟨hb, -, hval⟩ := h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hb
      · exact ih hval a hmem

theorem step_action_mem {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) : (π[i.1]'i.2) ∈ T.acts :=
  mem_acts_of_valid hval _ (List.getElem_mem i.2)

/-- The rank of a variable written by a step is positive. -/
theorem one_le_rho_wvar {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) (i : Fin π.length) :
    1 ≤ rho (wvar π i) := by
  have hmem : (π[i.1]'i.2) ∈ T.acts := step_action_mem hval i
  have h := hρ _ hmem
  have hw : wvar π i = (π[i.1]'i.2).eff.var := rfl
  rw [hw]
  omega

/-- Membership in the set of written variables. -/
theorem mem_written {π : List (Action (Fin n))} {v : Fin n} :
    v ∈ written π ↔ ∃ a ∈ π, a.eff.var = v := by
  classical
  simp only [written, Finset.mem_filter, Finset.mem_univ, true_and, List.length_pos_iff_exists_mem,
    List.mem_filter, decide_eq_true_eq]

/-! ### §2  Ranks strictly increase along the justification map -/

/-- **Ranks increase along a justification link.**  If `j = justR π i` is the step that reads the
variable written at `i`, then `rho (wvar i) < rho (wvar j)`: the read is a dependency edge. -/
theorem rho_lt_justR {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i j : Fin π.length} (h : justR π i = some j) :
    rho (wvar π i) < rho (wvar π j) := by
  obtain ⟨-, -, hread⟩ := justR_spec h
  have hpre : (π[j.1]'j.2).pre.var = wvar π i := by
    have h' := hread
    simp only [preAt, List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq] at h'
    exact h'
  have hmem : (π[j.1]'j.2) ∈ T.acts := step_action_mem hval j
  have hlt := hρ _ hmem
  rw [hpre] at hlt
  have hw : wvar π j = (π[j.1]'j.2).eff.var := rfl
  rw [hw]
  exact hlt

/-- Along `k` justification links the rank increases by at least `k`. -/
theorem rho_add_le_rIter {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho)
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
      have h2 := rho_lt_justR hρ hval hjt
      omega

/-! ### §3  The level counting -/

/-- **Steps of level `k + 1` inject into the terminals of rank at least `k + 1`.**  The terminal
reached from a step of level `k + 1` by `k` links has rank `>= k + 1` (`rho_add_le_rIter` plus
`one_le_rho_wvar`), and `rIter` is injective at fixed `k` (`Justify.rIter_inj`). -/
theorem card_level_le_terminals_rank {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) (k : ℕ) :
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
    have hbase := one_le_rho_wvar hρ hval i
    have hrank := rho_add_le_rIter hρ hval k hspec.1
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

/-! ### §4  The plan length is at most the rank sum over the written variables -/

/-- **THE RANK-SUM BOUND.**  For a justified plan of a ranked task,

    `|pi| <= sum over the variables written by pi of rho v`.

The plan splits by justification level (`card_eq_sum_lev`); the steps of level `k` inject into the
terminals of rank `>= k` (§3); the layer-cake identity converts the sum over levels into a sum of
ranks over the terminals; and the terminals inject into the written variables. -/
theorem length_le_sum_rho {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ ∑ v ∈ written π, rho v := by
  classical
  have hD : ∀ i : Fin π.length, lev π i ≤ depth π := lev_le_depth π
  rw [card_eq_sum_lev π (depth π) hD]
  -- (a) each level contributes at most the terminals of rank at least that level
  have hstep : ∀ k ∈ Finset.Icc 1 (depth π),
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card ≤
        (Finset.univ.filter (fun t : Fin π.length =>
          justR π t = none ∧ k ≤ rho (wvar π t))).card := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact card_level_le_terminals_rank hρ hval (k - 1)
  -- (b) the layer-cake identity: summing over levels = summing ranks over terminals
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
  -- (c) terminals inject into the written variables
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
      rw [mem_written]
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

/-! ### §5  The task-level theorem -/

/-- **THE ACYCLIC RANK BOUND.**  If the read->write dependency digraph of a solvable task admits a
rank certificate, then the shortest plan is at most the sum of the ranks of the task's effect
variables. -/
theorem minLen_le_sum_rank (T : Task (Fin n)) (hT : T.Solvable) {rho : Fin n → ℕ}
    (hρ : Ranked T rho) :
    Witness.minLen T ≤ ∑ v ∈ effVars T, rho v := by
  classical
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  have hval : T.Valid T.init π := hsol.1
  have h1 : π.length ≤ ∑ v ∈ written π, rho v := length_le_sum_rho hρ hval hjust
  have h2 : ∑ v ∈ written π, rho v ≤ ∑ v ∈ effVars T, rho v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rw [mem_effVars]
      obtain ⟨a, ha, hav⟩ := mem_written.mp hv
      exact ⟨a, mem_acts_of_valid hval a ha, hav⟩
    · intro v _ _; exact Nat.zero_le _
  omega

/-! ### §6  Acyclic dependency digraphs: the ancestor-count rank -/

/-- The read->write dependency edge of a task: some action reads `u` and writes `v`. -/
def Dep (T : Task (Fin n)) (u v : Fin n) : Prop := ∃ a ∈ T.acts, a.pre.var = u ∧ a.eff.var = v

/-- Its reflexive-transitive closure. -/
def DepReach (T : Task (Fin n)) (u v : Fin n) : Prop := Relation.ReflTransGen (Dep T) u v

theorem dep_single {T : Task (Fin n)} {u v : Fin n} (h : Dep T u v) : DepReach T u v :=
  Relation.ReflTransGen.single h

theorem depReach_trans {T : Task (Fin n)} {u v w : Fin n}
    (h1 : DepReach T u v) (h2 : DepReach T v w) : DepReach T u w :=
  Relation.ReflTransGen.trans h1 h2

theorem depReach_refl (T : Task (Fin n)) (u : Fin n) : DepReach T u u :=
  Relation.ReflTransGen.refl

/-- **Acyclicity of the read->write dependency digraph**: no variable reaches itself by a nonempty
dependency path.  (`ranked_iff_acyclicD` shows this is the same condition as `∃ rho, Ranked T rho`.) -/
def AcyclicD (T : Task (Fin n)) : Prop := ∀ v, ¬ Relation.TransGen (Dep T) v v

/-- **The ancestor-count rank**: the number of effect variables that reach `v`. -/
noncomputable def rhoStar (T : Task (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact ((effVars T).filter (fun w => DepReach T w v)).card

theorem rhoStar_def (T : Task (Fin n)) (v : Fin n) :
    rhoStar T v = ((effVars T).filter (fun w => DepReach T w v)).card := rfl

/-- Reachability is antisymmetric in an acyclic digraph. -/
theorem dep_no_cycle {T : Task (Fin n)} (hac : AcyclicD T) {u v : Fin n}
    (h1 : DepReach T u v) (h2 : DepReach T v u) : u = v := by
  by_contra hne
  have h1' : Relation.TransGen (Dep T) u v := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with h | h
    · exact absurd h.symm hne
    · exact h
  have h2' : Relation.TransGen (Dep T) v u := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with h | h
    · exact absurd h hne
    · exact h
  exact hac u (h1'.trans h2')

/-- **The ancestor count is a rank certificate.**  An edge `u -> v` gives
`rhoStar u < rhoStar v`: every ancestor of `u` is an ancestor of `v`, and `v` itself is an ancestor
of `v` but not of `u`. -/
theorem rhoStar_ranked {T : Task (Fin n)} (hac : AcyclicD T) : Ranked T (rhoStar T) := by
  classical
  intro a ha
  have hdep : Dep T a.pre.var a.eff.var := ⟨a, ha, rfl, rfl⟩
  have hsub : (effVars T).filter (fun w => DepReach T w a.pre.var) ⊆
      (effVars T).filter (fun w => DepReach T w a.eff.var) := by
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, depReach_trans hw.2 (dep_single hdep)⟩
  have hmemv : a.eff.var ∈ (effVars T).filter (fun w => DepReach T w a.eff.var) := by
    simp only [Finset.mem_filter]
    exact ⟨mem_effVars.mpr ⟨a, ha, rfl⟩, depReach_refl T _⟩
  have hnotin : a.eff.var ∉ (effVars T).filter (fun w => DepReach T w a.pre.var) := by
    simp only [Finset.mem_filter]
    rintro ⟨-, hreach⟩
    have heq : a.pre.var = a.eff.var :=
      (dep_no_cycle (u := a.eff.var) (v := a.pre.var) hac hreach (dep_single hdep)).symm
    exact hac a.eff.var (Relation.TransGen.single (heq ▸ hdep))
  have hssub : (effVars T).filter (fun w => DepReach T w a.pre.var) ⊂
      (effVars T).filter (fun w => DepReach T w a.eff.var) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    rw [← heq] at hmemv
    exact hnotin hmemv
  rw [rhoStar_def, rhoStar_def]
  exact Finset.card_lt_card hssub

/-- Acyclicity is exactly the existence of a rank certificate. -/
theorem ranked_of_acyclicD {T : Task (Fin n)} (hac : AcyclicD T) :
    ∃ rho : Fin n → ℕ, Ranked T rho :=
  ⟨rhoStar T, rhoStar_ranked hac⟩

/-- A rank certificate forbids dependency cycles. -/
theorem dep_rank_lt {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho)
    {x y : Fin n} (h : Dep T x y) : rho x < rho y := by
  obtain ⟨a, ha, h1, h2⟩ := h
  rw [← h1, ← h2]
  exact hρ a ha

theorem acyclicD_of_ranked {T : Task (Fin n)} {rho : Fin n → ℕ} (hρ : Ranked T rho) :
    AcyclicD T := by
  intro v hcyc
  -- along a nonempty dependency path the rank strictly increases
  have key : ∀ {x y : Fin n}, Relation.TransGen (Dep T) x y → rho x < rho y := by
    intro x y h
    induction h with
    | single hstep => exact dep_rank_lt hρ hstep
    | tail _ hstep ih => exact lt_trans ih (dep_rank_lt hρ hstep)
  exact absurd (key hcyc) (lt_irrefl _)

/-! ### §7  The ancestor count sums to at most `m (m + 1) / 2` -/

/-- **THE TRIANGULAR RANK SUM.**  For an acyclic dependency digraph the ancestor counts of the
effect variables total at most `m (m + 1) / 2`, `m = #(effect variables)`.  The pairs
`(w, v)` with `w` reaching `v` are counted by the product set `P`; swapping a pair reverses the
reachability, which is impossible for `w != v`, so `P` and its mirror image meet only on the
diagonal, and inclusion-exclusion gives `2 #P <= m^2 + m`. -/
theorem sum_rhoStar_le {T : Task (Fin n)} (hac : AcyclicD T) :
    ∑ v ∈ effVars T, rhoStar T v ≤ (effVars T).card * ((effVars T).card + 1) / 2 := by
  classical
  set U := effVars T with hU
  set P : Finset (Fin n × Fin n) := (U ×ˢ U).filter (fun p => DepReach T p.1 p.2) with hP
  set swap : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, p.1) with hswap
  -- membership in `P`, in usable form
  have memP : ∀ {p : Fin n × Fin n}, p ∈ P ↔ (p.1 ∈ U ∧ p.2 ∈ U ∧ DepReach T p.1 p.2) := by
    intro p
    rw [hP, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  -- (1) the rank sum is the cardinality of `P`
  have hsum : ∑ v ∈ U, rhoStar T v = P.card := by
    have hmaps : (P : Set (Fin n × Fin n)).MapsTo Prod.snd U := by
      intro p hp
      have h := memP.mp hp
      exact h.2.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hfib : P.filter (fun p => p.2 = v) =
        (U.filter (fun w => DepReach T w v)).image (fun w => (w, v)) := by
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
    rw [hfib, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), rhoStar_def, hU]
  -- (2) `#P <= m (m + 1) / 2` by inclusion-exclusion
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
      have hback : DepReach T p.2 p.1 := by rw [← e2, ← e1]; exact h2.2.2
      have heq : p.1 = p.2 := dep_no_cycle hac h1.2.2 hback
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


/-- **An acyclic task leaves some variable unwritten.**  If every variable were the effect of some
action, each variable would have a `Dep`-predecessor; iterating it `n + 1` times would repeat a value
and give a nonempty dependency cycle. -/
theorem exists_not_mem_effVars {T : Task (Fin n)} (hac : AcyclicD T) (hn : 0 < n) :
    ∃ v : Fin n, v ∉ effVars T := by
  classical
  by_contra h
  push Not at h
  have hpred : ∀ v : Fin n, ∃ u : Fin n, Dep T u v := by
    intro v
    obtain ⟨a, ha, hav⟩ := mem_effVars.mp (h v)
    exact ⟨a.pre.var, a, ha, rfl, hav⟩
  choose f hf using hpred
  -- iterates of `f` reach back to the start by a nonempty dependency path
  have key : ∀ (k : ℕ) (w : Fin n), 1 ≤ k → Relation.TransGen (Dep T) ((f^[k]) w) w := by
    intro k
    induction k with
    | zero => intro w hk; omega
    | succ m ih =>
        intro w _
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          rw [Function.iterate_one]
          exact Relation.TransGen.single (hf w)
        · have h1 : Relation.TransGen (Dep T) ((f^[m]) (f w)) (f w) := ih (f w) hm
          have h2 : Relation.TransGen (Dep T) (f w) w := Relation.TransGen.single (hf w)
          have hstep : (f^[m + 1]) w = (f^[m]) (f w) := Function.iterate_succ_apply f m w
          rw [hstep]
          exact h1.trans h2
  obtain ⟨v0⟩ := Fin.pos_iff_nonempty.mp hn
  -- the `n + 1` iterates of `v0` cannot all be distinct in `Fin n`
  have hinj : Function.Injective (fun k : Fin (n + 1) => (f^[k.1]) v0) := by
    intro i j hij
    have hij' : (f^[i.1]) v0 = (f^[j.1]) v0 := hij
    by_contra hne
    have hv : i.1 ≠ j.1 := fun hc => hne (Fin.ext hc)
    rcases lt_or_gt_of_ne hv with hlt | hlt
    · have hpos : 1 ≤ j.1 - i.1 := by omega
      have hsplit : (f^[j.1]) v0 = (f^[j.1 - i.1]) ((f^[i.1]) v0) := by
        rw [← Function.iterate_add_apply, show j.1 - i.1 + i.1 = j.1 by omega]
      have hcyc : Relation.TransGen (Dep T) ((f^[j.1]) v0) ((f^[i.1]) v0) := by
        rw [hsplit]; exact key _ _ hpos
      rw [hij'] at hcyc
      exact hac _ hcyc
    · have hpos : 1 ≤ i.1 - j.1 := by omega
      have hsplit : (f^[i.1]) v0 = (f^[i.1 - j.1]) ((f^[j.1]) v0) := by
        rw [← Function.iterate_add_apply, show i.1 - j.1 + j.1 = i.1 by omega]
      have hcyc : Relation.TransGen (Dep T) ((f^[i.1]) v0) ((f^[j.1]) v0) := by
        rw [hsplit]; exact key _ _ hpos
      rw [← hij'] at hcyc
      exact hac _ hcyc
  have hle := Fintype.card_le_of_injective _ hinj
  simp at hle

/-- **`m <= n - 1` for an acyclic task**, hence `minLen <= n (n - 1) / 2`. -/
theorem card_effVars_le_pred {T : Task (Fin n)} (hac : AcyclicD T) (hn : 0 < n) :
    (effVars T).card ≤ n - 1 := by
  obtain ⟨v, hv⟩ := exists_not_mem_effVars hac hn
  have hlt : (effVars T).card < n := by
    have hss : effVars T ⊂ (Finset.univ : Finset (Fin n)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
      rw [heq] at hv
      exact hv (Finset.mem_univ v)
    have h := Finset.card_lt_card hss
    simpa using h
  exact Nat.le_sub_one_of_lt hlt

/-! ### §8  The acyclic cap: `minLen <= m (m + 1) / 2` -/

/-- **THE ACYCLIC CAP.**  If the read->write dependency digraph of a solvable task is acyclic, then

    `minLen T <= m (m + 1) / 2`,   `m = #{v : some action of T writes v}`.

The leading constant is `1/2`, matching the sharp conjecture `minLen <= n^2/2 + C n`; `m <= n`, and
in an acyclic task at least one variable is never written (`m <= n - 1`). -/
theorem minLen_le_tri_of_acyclic (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD T) :
    Witness.minLen T ≤ (effVars T).card * ((effVars T).card + 1) / 2 := by
  have h1 := minLen_le_sum_rank T hT (rhoStar_ranked hac)
  have h2 := sum_rhoStar_le (T := T) hac
  omega

/-- The acyclic cap with `n`: no cycles in the read->write digraph implies a plan of length at most
`n (n + 1) / 2`. -/
theorem minLen_le_tri_of_acyclic' (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD T) :
    Witness.minLen T ≤ n * (n + 1) / 2 := by
  have h1 := minLen_le_tri_of_acyclic T hT hac
  have h2 : (effVars T).card ≤ n := by
    have := Finset.card_le_univ (s := effVars T)
    simpa using this
  have h3 : (effVars T).card * ((effVars T).card + 1) ≤ n * (n + 1) := by
    have := Nat.mul_le_mul h2 (Nat.succ_le_succ h2)
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
  omega

/-- **The sharp form for the acyclic class**: `minLen <= n (n - 1) / 2`. -/
theorem minLen_le_pred_mul_of_acyclic (T : Task (Fin n)) (hT : T.Solvable) (hac : AcyclicD T)
    (hn : 0 < n) : Witness.minLen T ≤ n * (n - 1) / 2 := by
  have h1 := minLen_le_tri_of_acyclic T hT hac
  have h2 := card_effVars_le_pred (T := T) hac hn
  have h3 : (effVars T).card * ((effVars T).card + 1) ≤ n * (n - 1) := by
    have h4 : (effVars T).card + 1 ≤ n := by omega
    calc (effVars T).card * ((effVars T).card + 1) ≤ (n - 1) * n :=
          Nat.mul_le_mul h2 h4
      _ = n * (n - 1) := Nat.mul_comm _ _
  omega


end ACap
end Strips11

#print axioms Strips11.ACap.length_le_sum_rho
#print axioms Strips11.ACap.minLen_le_sum_rank
#print axioms Strips11.ACap.rhoStar_ranked
#print axioms Strips11.ACap.sum_rhoStar_le
#print axioms Strips11.ACap.minLen_le_tri_of_acyclic
#print axioms Strips11.ACap.minLen_le_tri_of_acyclic'
#print axioms Strips11.ACap.ranked_of_acyclicD
#print axioms Strips11.ACap.acyclicD_of_ranked
#print axioms Strips11.ACap.exists_not_mem_effVars
#print axioms Strips11.ACap.card_effVars_le_pred
#print axioms Strips11.ACap.minLen_le_pred_mul_of_acyclic

#check @Strips11.ACap.minLen_le_tri_of_acyclic
#check @Strips11.ACap.minLen_le_pred_mul_of_acyclic
#check @Strips11.ACap.minLen_le_sum_rank
