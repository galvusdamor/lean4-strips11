/-
  **M5Assembly — END-TO-END ASSEMBLY AND SCOPE REDUCTION OF THE CLOSING ROUTES**
  (swarm `smwf8s5kq`, member m5, direction 16: final assembly + verification precheck.)

  WHAT THIS FILE ADDS (nothing is copied into `lean/Strips11/`).

  (1) **A SCOPE REDUCTION OF T1.**  `M16Fiber.polyPlans_of_sum_laps` asks for the sum-of-laps bound
      `Σ_{i∈G} laps π i ≤ c·n` for EVERY variable `v` and every shortest `NoSelf` plan.  But
      `M10Cycle.wcnt_le_n_of_noCycle` already gives the profile bound at `c = 1` for every `v` on
      which there is NO `Dep'`-cycle.  Hence the T1 hypothesis only has to be supplied on the
      **`Dep'`-cyclic variables**:

          polyPlans_of_sum_laps_cyclic (c) (hc : 1 ≤ c) :
            (∀ n≥2 ∀ NoSelf T ∀ shortest π ∀ v, (TransGen (Dep' T) v v) →
               ∃ G with the T1 properties and Σ_{i∈G} laps π i ≤ c·n)
              → Witness.PolyPlans                                   (profile constant c+1)

      Machine-checked, so the whole research obligation of T1 is localised to the cyclic case.
      (The record's "a counterexample variable must lie on a `Dep'`-cycle" was a contrapositive
      about ONE variable; this is a reduction of the TARGET.)

  (2) **A RELAXATION OF THE T1 INTERFACE** — `wcnt_le_terms_add_fiber_budget`,
      `polyPlans_of_fiber_budget`: the fibre technology is consumed only through a per-fibre
      *budget* `Lp : Fin |π| → ℕ` with `#fibre t ≤ 1 + Lp t` and `Σ_{t terminal} Lp t ≤ c·n`;
      no "deepest element of the fibre" maximality proof is needed.

  (3) **WHERE THE LAPS LIVE** — `laps_le_cycPos`: a chain's laps are paid one for one by the
      positions of the chain that carry a `Dep'`-CYCLIC variable,
      `laps π i ≤ #{k < lev π i : Dep'-cyclic (k-th chain variable)}`.  Positions carrying
      non-cyclic variables are injective into the chain's distinct variables (`chainVar_inj_of_noCycle`)
      and so produce no laps at all.  This is the sharpest localisation of `laps` that does not
      already presuppose a bound on revisits: with (2) it says T1's obligation is exactly "how often
      can one chain pass through `Dep'`-cyclic variables".

  (4) **NON-VACUITY OF T1's HYPOTHESIS** — on an ACYCLIC task every chain has zero laps
      (`laps_eq_zero_of_acyclicD'`), so the sum-of-laps hypothesis of T1 holds at `c = 0`
      (`sum_laps_eq_zero_of_acyclicD'`), and the fibre-budget interface holds with the identically
      zero budget (`fiber_budget_zero_of_acyclicD'`).

  (5) **AN OBSTRUCTION TO THE NATURAL POLYNOMIAL-DEPTH ROUTE.**  `lev_le_card_acts_of_injective`:
      a chain whose actions are pairwise distinct injects into `T.acts`, so `depth ≤ #acts ≤ 4n²`
      and `PolyPlans` would follow by `Justify.polyPlans_of_polyDepth`.
      `champion_chain_labels_repeat` REFUTES that hypothesis on the record's certified champion
      `EngCert10` (`n = 10`, `minLen = 80`): its deepest chain has `lev ≥ 27` while the task has only
      `22` actions (`by decide` on a concrete 22-element list), so labels must repeat.  The chains of
      the extremal family are `4`-periodic in their actions.

  (6) **A UNIFIED TARGET IN A PRIMITIVE CURRENCY.**  `lev ≤ n + laps ≤ n + cycPos`, so
      `polyPlans_of_cycPos_linear (c)`: a bound `cycPos T π i ≤ c·n` on every justification chain of
      every shortest `NoSelf` plan closes `PolyPlans` — one statement covering the sum-of-laps
      (profile) route AND the level/depth route, in a currency with no `dedup`, no `termOf` and no
      fibre bookkeeping.  `depth_le_n_add_sup_cycPos` is the level form.

  (7) **THE COMPOSED TARGET** `polyPlans_of_budget_cyclic (c) (hc)`: (2) and (3) together — the
      weakest hypothesis this development can state on the sum-of-laps side (cyclic variables only,
      per-fibre budget instead of a deepest-element maximum).

  (8) **AUDIT** of the three closing chains: `#check @` of every link and `#print axioms` of the
      theorems used, plus the audit correction on `M5Stay.cex_both_read` (`rcntV ≥ 2·n − 1`).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`; `decide` is used
  only on the concrete 22-action list of `EngCert10` (a small closed computation).
-/
import Strips11.M16Fiber
import Strips11.M9Laps
import Strips11.P4nRoute
import Strips11.M10Cycle
import Strips11.M5Stay
import Strips11.P4nFinal

set_option maxHeartbeats 1600000

namespace Strips11
namespace M5Assembly

open Strips11.Justify

variable {n : ℕ}

/-! ## 1  The three routes, in one place -/

/-- Route T2 (`Justify.DepthBound 4`) to `PolyPlans`, restated for the audit. -/
theorem polyPlans_of_depthBound_four (h : Justify.DepthBound 4) : Witness.PolyPlans :=
  M9Laps.depthBound_four_suffices h

/-- Route T2 in general form: `DepthBound C` for ANY constant `C` closes `PolyPlans`. -/
theorem polyPlans_of_depthBound_any (C : ℕ) (h : Justify.DepthBound C) :
    Witness.PolyPlans :=
  Justify.polyPlans_of_depthBound C h

/-- Route T3 (`wcnt ≤ c·n` on every shortest plan of every `NoSelf` task) to `PolyPlans`. -/
theorem polyPlans_of_profile (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, M2Delta.wcnt π v ≤ c * n) :
    Witness.PolyPlans :=
  P4nRoute.polyPlans_of_noSelf_forall_const c hc h

/-- Route T1 (sum of laps over the deepest profile-carrying chains) to `PolyPlans`. -/
theorem polyPlans_of_sum_laps_route (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, laps π i) ≤ c * n) :
    Witness.PolyPlans :=
  M16Fiber.polyPlans_of_sum_laps c hc h

/-! ## 2  T1 needs the sum-of-laps bound ONLY on `Dep'`-cyclic variables -/

/-- **THE SCOPE REDUCTION.**  For a variable on which there is no `Dep'`-cycle,
`M10Cycle.wcnt_le_n_of_noCycle` gives `wcnt π v ≤ n` outright (`c = 1`), with no lap hypothesis at
all; the sum-of-laps hypothesis of T1 is therefore needed only where `TransGen (Dep' T) v v` holds.
Conclusion: `PolyPlans`, at profile constant `c + 1`. -/
theorem polyPlans_of_sum_laps_cyclic (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        Relation.TransGen (SelfRank.Dep' T) v v →
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, laps π i) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  have hj := M16Fiber.justified_of_shortest hsol hlen
  have h2a := card_terms_le_written π hj
  have h2b := card_written_le π
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    omega
  have h3 : (c + 1) * n = n + c * n := by ring
  by_cases hcyc : Relation.TransGen (SelfRank.Dep' T) v v
  · obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v hcyc
    have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
    omega
  · have hb := M10Cycle.wcnt_le_n_of_noCycle (T := T) (π := π) hsol.1 hj hcyc
    have hle : n ≤ (c + 1) * n := by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ (c + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega

/-! ## 3  The relaxed fibre interface: a per-fibre lap BUDGET -/

/-- **THE BUDGET COUNTING.**  If every write `i` of `v` sees its fibre (all writes of `v` with the
same terminal, i.e. landing on the same justification chain) bounded by `1 + Lp (termOf i)`, then

    wcnt π v  ≤  #terminals + Σ_{t terminal} Lp t .

`M16Fiber.wcnt_le_terms_add_sum_laps` is the special case `Lp t = laps (deepest step of fibre t)`;
nothing about *which* step of the fibre achieves the budget is used here. -/
theorem wcnt_le_terms_add_fiber_budget {π : List (Action (Fin n))} {v : Fin n}
    (Lp : Fin π.length → ℕ)
    (hfib : ∀ i : Fin π.length, wvar π i = v →
      (Finset.univ.filter (fun a : Fin π.length =>
        wvar π a = v ∧ M7Chain.termOf π a = M7Chain.termOf π i)).card
        ≤ 1 + Lp (M7Chain.termOf π i)) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
        + ∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), Lp t := by
  classical
  set A := Finset.univ.filter (fun i : Fin π.length => wvar π i = v) with hA
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (M7Chain.termOf π) ↑A ↑T := by
    intro i _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π i
  have hfibsum := Finset.card_eq_sum_card_fiberwise (f := M7Chain.termOf π) (s := A) (t := T) hmaps
  have hwc : M2Delta.wcnt π v = A.card := by rw [M7Chain.wcnt_eq_card, hA]
  rw [hwc, hfibsum]
  have hbound : ∀ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤ 1 + Lp t := by
    intro t _
    rcases Finset.eq_empty_or_nonempty {a ∈ A | M7Chain.termOf π a = t} with hemp | hne
    · rw [hemp]; simp
    · obtain ⟨a₀, ha₀⟩ := hne
      rw [Finset.mem_filter] at ha₀
      obtain ⟨ha₀A, ha₀t⟩ := ha₀
      have ha₀w : wvar π a₀ = v := by rw [hA] at ha₀A; simpa using ha₀A
      have hkey := hfib a₀ ha₀w
      have hset : {a ∈ A | M7Chain.termOf π a = t}
          = Finset.univ.filter (fun a : Fin π.length =>
              wvar π a = v ∧ M7Chain.termOf π a = M7Chain.termOf π a₀) := by
        rw [hA, ← ha₀t]
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hset, ← ha₀t]
      exact hkey
  have h1 : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card
      ≤ ∑ t ∈ T, (1 + Lp t) := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
  exact h1

/-- **THE RELAXED ROUTE TO `PolyPlans`** (profile constant `c + 1`, as in T1). -/
theorem polyPlans_of_fiber_budget (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ Lp : Fin π.length → ℕ,
          (∀ i : Fin π.length, wvar π i = v →
            (Finset.univ.filter (fun a : Fin π.length =>
              wvar π a = v ∧ M7Chain.termOf π a = M7Chain.termOf π i)).card
              ≤ 1 + Lp (M7Chain.termOf π i)) ∧
          (∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), Lp t) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨Lp, hfib, hsum⟩ := h n hn T hT π hsol hlen v
  have h1 := wcnt_le_terms_add_fiber_budget (π := π) (v := v) Lp hfib
  have hj := M16Fiber.justified_of_shortest hsol hlen
  have h2a := card_terms_le_written π hj
  have h2b := card_written_le π
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    omega
  have h3 : (c + 1) * n = n + c * n := by ring
  omega

/-! ## 4  NON-VACUITY: T1's hypothesis holds at `c = 0` on the whole acyclic class

A route "H ⟹ `PolyPlans`" is only useful if `H` is inhabited on a nontrivial class.  On a task whose
`Dep'` relation has no cycle at all, every justification chain of every valid plan has ZERO laps, so
the sum-of-laps hypothesis of T1 holds with `c = 0` — and the fibre-budget interface of §3 holds
with the identically-zero budget. -/

/-- The `k`-th step of the chain through `i` really is the value of `rIter π k i`. -/
theorem rIter_get_eq {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ}
    (hk : k < lev π i) :
    rIter π k i
      = some ((rIter π k i).get (Option.isSome_iff_ne_none.mpr (lev_min π i hk))) := by
  have hne := lev_min π i hk
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  have hx' : (rIter π k i).get (Option.isSome_iff_ne_none.mpr hne) = x :=
    M7Chain.Option.get_eq hx _
  rw [hx', hx]

/-- The named-value form of a chain entry. -/
theorem chainVal_spec {π : List (Action (Fin n))} {i : Fin π.length} (k : Fin (lev π i)) :
    ∃ a : Fin π.length, rIter π k.1 i = some a ∧
      wvar π a = wvar π ((rIter π k.1 i).get
        (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))) := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (lev_min π i k.2)
  refine ⟨a, ha, ?_⟩
  rw [M7Chain.Option.get_eq ha _]

/-- **`chainVars` IS DUPLICATE-FREE ON AN ACYCLIC TASK.**  If two positions `k < k'` of the
justification chain through `i` carried the same variable `v`, the `k' − k` iterates of `justR`
between them would be a nonempty `Dep'`-walk `v → … → v` (`M10Cycle.transGen_of_rIter`), i.e. a
`Dep'`-cycle at `v`. -/
theorem chainVars_nodup_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hac : SelfRank.AcyclicD' T) (i : Fin π.length) :
    (chainVars π i).Nodup := by
  classical
  unfold Justify.chainVars
  rw [List.nodup_ofFn]
  intro k k' heq
  simp only at heq
  obtain ⟨a, ha, haw⟩ := chainVal_spec (π := π) (i := i) k
  obtain ⟨b, hb, hbw⟩ := chainVal_spec (π := π) (i := i) k'
  have heqab : wvar π a = wvar π b := by
    have h := heq
    rw [← haw, ← hbw] at h
    exact h
  by_contra hne
  have hnat : k.1 ≠ k'.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hnat with hlt | hlt
  · have hstep : rIter π (k'.1 - k.1) a = some b := by
      have hadd := rIter_add π k.1 (k'.1 - k.1) i
      rw [show k.1 + (k'.1 - k.1) = k'.1 by omega, ha, hb] at hadd
      simpa using hadd.symm
    have hcyc := M10Cycle.transGen_of_rIter hval (k'.1 - k.1) (by omega) hstep
    exact hac _ (heqab ▸ hcyc)
  · have hstep : rIter π (k.1 - k'.1) b = some a := by
      have hadd := rIter_add π k'.1 (k.1 - k'.1) i
      rw [show k'.1 + (k.1 - k'.1) = k.1 by omega, hb, ha] at hadd
      simpa using hadd.symm
    have hcyc := M10Cycle.transGen_of_rIter hval (k.1 - k'.1) (by omega) hstep
    exact hac _ (heqab.symm ▸ hcyc)

/-- **ZERO LAPS ON AN ACYCLIC TASK.**  `laps = lev − #distinct chain variables`, and on an acyclic
task the chain variables are distinct, so the laps of EVERY chain vanish. -/
theorem laps_eq_zero_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hac : SelfRank.AcyclicD' T) (i : Fin π.length) :
    laps π i = 0 := by
  have hnodup := chainVars_nodup_of_acyclicD' hval hac i
  have h1 : (chainVars π i).dedup.length = lev π i := by
    rw [List.Nodup.dedup hnodup, chainVars_length]
  unfold Justify.laps
  omega

/-- **THE SUM OF LAPS VANISHES ON AN ACYCLIC TASK**, for any set `G` of chain representatives: T1's
hypothesis with the constant `c = 0`.  No shortness, no `NoSelf`, no cyclicity hypothesis beyond
acyclicity of the task's dependency relation. -/
theorem sum_laps_eq_zero_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hac : SelfRank.AcyclicD' T) (G : Finset (Fin π.length)) :
    ∑ i ∈ G, laps π i = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact laps_eq_zero_of_acyclicD' hval hac i

/-- **EVERY `(v,·)` FIBRE IS A SINGLETON ON AN ACYCLIC TASK.**  Two writes of `v` on the same chain
have the same terminal step; `M10Cycle.eq_of_same_term_of_noCycle` then identifies them because a
repeat would exhibit a `Dep'`-cycle at `v`. -/
theorem fiber_card_le_one_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {v : Fin n} (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) v v)
    (t : Fin π.length) :
    (Finset.univ.filter (fun a : Fin π.length =>
      wvar π a = v ∧ M7Chain.termOf π a = t)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha a' ha'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
  have h := M10Cycle.eq_of_same_term_of_noCycle (π := π) (T := T) hval hcyc
    (i := a) (i' := a') (ha.2.trans ha'.2.symm) ha.1 ha'.1
  exact h.symm

/-- **THE ZERO BUDGET WITNESS.**  For a valid plan of an acyclic task and ANY variable `v`, the
fibre-budget interface of `polyPlans_of_fiber_budget` holds with the identically-zero budget
`Lp ≡ 0`: the sum side of the hypothesis is `0 ≤ c·n` for every `c`, so the route is non-vacuous on
the whole acyclic class. -/
theorem fiber_budget_zero_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hac : SelfRank.AcyclicD' T) (v : Fin n) :
    ∃ Lp : Fin π.length → ℕ,
      (∀ i : Fin π.length, wvar π i = v →
        (Finset.univ.filter (fun a : Fin π.length =>
          wvar π a = v ∧ M7Chain.termOf π a = M7Chain.termOf π i)).card
          ≤ 1 + Lp (M7Chain.termOf π i)) ∧
      (∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), Lp t) = 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro i _
    have h1 := fiber_card_le_one_of_noCycle hval (hac v) (M7Chain.termOf π i)
    omega
  · simp

/-- **CONSISTENCY.**  Feeding the zero budget through `wcnt_le_terms_add_fiber_budget` reproduces the
acyclic profile ceiling `wcnt π v ≤ #terminals` — the `M10Cycle.wcnt_le_n_of_noCycle` bound, obtained
from the budget route instead of from the fibre-injectivity route. -/
theorem wcnt_le_terms_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hac : SelfRank.AcyclicD' T) (v : Fin n) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
  obtain ⟨Lp, hfib, hsum⟩ := fiber_budget_zero_of_acyclicD' hval hac v
  have h1 := wcnt_le_terms_add_fiber_budget (π := π) (v := v) Lp hfib
  rw [hsum, Nat.add_zero] at h1
  exact h1

/-! ## 5  WHERE THE LAPS LIVE: a chain's laps are paid only by its `Dep'`-CYCLIC positions

`M10Cycle.wcnt_le_n_of_noCycle` is the statement that a variable on no `Dep'`-cycle is written at
most `n` times; it is the `laps = 0` case of the fibre technology.  The quantitative refinement is
that a chain may revisit a variable ONLY if that variable carries a `Dep'`-cycle through itself, so
the laps of a chain are paid, one for one, by the positions of the chain that carry cyclic
variables:

    laps π i  ≤  # { k < lev π i : Dep'-cyclic (k-th chain variable) }

This is the sharpest localisation of `laps` that does not already presuppose a bound on revisits: it
turns the T1 obligation "`Σ laps ≤ c·n`" into "how often can ONE chain pass through `Dep'`-cyclic
variables", with the non-cyclic positions contributing exactly nothing. -/

/-- The `k`-th variable of the justification chain through `i` (a named form of `chainVars`). -/
noncomputable def chainVar (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) : Fin n :=
  wvar π ((rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2)))

theorem chainVars_eq_ofFn (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (chainVar π i) := rfl

/-- **A NON-CYCLIC VARIABLE CANNOT OCCUR TWICE ON ONE CHAIN.**  If two chain positions carried the
same non-cyclic variable, the `justR`-walk between them would be a `Dep'`-cycle at it. -/
theorem chainVar_inj_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i : Fin π.length} {u : Fin n}
    (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) u u)
    {k k' : Fin (lev π i)} (hk : chainVar π i k = u) (hk' : chainVar π i k' = u) : k = k' := by
  classical
  by_contra hne
  have heq : chainVar π i k = chainVar π i k' := by rw [hk, hk']
  -- name the two chain steps
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (lev_min π i k.2)
  have haw : wvar π a = chainVar π i k := by
    unfold chainVar
    rw [M7Chain.Option.get_eq ha _]
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (lev_min π i k'.2)
  have hbw : wvar π b = chainVar π i k' := by
    unfold chainVar
    rw [M7Chain.Option.get_eq hb _]
  have hnat : k.1 ≠ k'.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hnat with hlt | hlt
  · have hstep : rIter π (k'.1 - k.1) a = some b := by
      have hadd := rIter_add π k.1 (k'.1 - k.1) i
      rw [show k.1 + (k'.1 - k.1) = k'.1 by omega, ha, hb] at hadd
      simpa using hadd.symm
    have hcyc' := M10Cycle.transGen_of_rIter hval (k'.1 - k.1) (by omega) hstep
    rw [haw, hbw, hk, hk'] at hcyc'
    exact hcyc hcyc'
  · have hstep : rIter π (k.1 - k'.1) b = some a := by
      have hadd := rIter_add π k'.1 (k.1 - k'.1) i
      rw [show k'.1 + (k.1 - k'.1) = k.1 by omega, hb, ha] at hadd
      simpa using hadd.symm
    have hcyc' := M10Cycle.transGen_of_rIter hval (k.1 - k'.1) (by omega) hstep
    rw [haw, hbw, hk, hk'] at hcyc'
    exact hcyc hcyc'

/-- Occurrence form: a non-cyclic variable occurs at most once on a chain. -/
theorem count_chainVars_le_one_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {u : Fin n} (hcyc : ¬ Relation.TransGen (SelfRank.Dep' T) u u)
    (i : Fin π.length) : (chainVars π i).count u ≤ 1 := by
  rw [chainVars_eq_ofFn, M7Chain.count_ofFn_eq_card, Finset.card_le_one]
  intro k hk k' hk'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
  exact chainVar_inj_of_noCycle hval hcyc hk hk'

/-- The number of positions of the justification chain through `i` that carry a `Dep'`-cyclic
variable.  (A `noncomputable` counting function: the predicate is classical.) -/
noncomputable def cycPos (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin π.length) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : Fin (lev π i) =>
    Relation.TransGen (SelfRank.Dep' T) (chainVar π i k) (chainVar π i k))).card

/-- **THE LAP LOCALISATION.**  Every lap of the chain through `i` is charged to a position of the
chain that carries a `Dep'`-cyclic variable; positions carrying non-cyclic variables are injective
into the distinct variables of the chain and therefore cannot produce laps. -/
theorem laps_le_cycPos {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    laps π i ≤ cycPos T π i := by
  classical
  have hcyc : cycPos T π i = (Finset.univ.filter (fun k : Fin (lev π i) =>
      Relation.TransGen (SelfRank.Dep' T) (chainVar π i k) (chainVar π i k))).card := rfl
  rw [hcyc]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (lev π i))))
    (p := fun k => Relation.TransGen (SelfRank.Dep' T) (chainVar π i k) (chainVar π i k))
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  -- the non-cyclic positions inject into the distinct variables of the chain
  have hA_le : (Finset.univ.filter (fun k : Fin (lev π i) =>
      ¬ Relation.TransGen (SelfRank.Dep' T) (chainVar π i k) (chainVar π i k))).card
      ≤ (chainVars π i).dedup.length := by
    have hinj : Set.InjOn (chainVar π i)
        ↑(Finset.univ.filter (fun k : Fin (lev π i) =>
          ¬ Relation.TransGen (SelfRank.Dep' T) (chainVar π i k) (chainVar π i k))) := by
      intro k hk k' hk' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hk hk'
      exact chainVar_inj_of_noCycle hval (u := chainVar π i k) hk rfl heq.symm
    have hmaps : Set.MapsTo (chainVar π i)
        ↑(Finset.univ.filter (fun k : Fin (lev π i) =>
          ¬ Relation.TransGen (SelfRank.Dep' T) (chainVar π i k) (chainVar π i k)))
        ↑(chainVars π i).dedup.toFinset := by
      intro k _
      refine List.mem_toFinset.mpr ?_
      exact List.mem_dedup.mpr (by
        rw [chainVars_eq_ofFn]
        exact List.mem_ofFn.mpr ⟨k, rfl⟩)
    have h := Finset.card_le_card_of_injOn (chainVar π i) hmaps hinj
    rwa [List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
  unfold Justify.laps
  omega

/-- **THE SUM FORM.**  For any set `G` of chain representatives, the total laps are bounded by the
total number of `Dep'`-cyclic positions on those chains.  In particular this recovers
`laps = 0` whenever no position of the chains carries a cyclic variable, i.e. the acyclic case. -/
theorem sum_laps_le_cycPos {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (G : Finset (Fin π.length)) :
    ∑ i ∈ G, laps π i ≤ ∑ i ∈ G, cycPos T π i :=
  Finset.sum_le_sum (fun i _ => laps_le_cycPos hval i)

/-! ## 6  AN OBSTRUCTION: "distinct chain labels" cannot give a polynomial depth bound

The most natural route to a POLYNOMIAL justification depth — which is all `PolyPlans` needs — would be
to inject a chain into the task's action set: if the actions of a chain were pairwise distinct, then
`lev π i ≤ #acts ≤ 4n²`, hence `depth ≤ 4n²`, hence `PolyPlans` by
`Justify.polyPlans_of_polyDepth`.  This section proves the injection lemma and then REFUTES its
hypothesis on the record's own certified champion `EngCert10` (`n = 10`, `minLen = 80`, profile
`4n − 13`): the champion's deepest chain has `lev = 27` while the task has only `22` actions, so any
"distinct chain labels" argument is dead by pigeonhole.  (The chains of the extremal family are
`4`-periodic in their actions, one traversal of the same `Dep'`-cycle per engine revolution.) -/

/-- The step at position `k` of the justification chain through `i`. -/
noncomputable def chainStep (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) : Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem chainVar_eq_wvar_chainStep (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) : chainVar π i k = wvar π (chainStep π i k) := rfl

/-- **A CHAIN WITH DISTINCT ACTIONS IS SHORTER THAN THE TASK.**  The steps of a chain are steps of
the plan, hence task actions (`M10Cycle.acts_of_valid`); if their actions are pairwise distinct the
chain injects into `T.acts`.  Consequently `depth ≤ T.acts.card ≤ 4n²` would follow from
label-distinctness on every chain — the natural (and, see below, unattainable) route to a polynomial
justification depth. -/
theorem lev_le_card_acts_of_injective {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i : Fin π.length}
    (hinj : Function.Injective (fun k : Fin (lev π i) =>
      (π[chainStep π i k]' (chainStep π i k).2))) :
    lev π i ≤ T.acts.card := by
  classical
  have hmaps : Set.MapsTo (fun k : Fin (lev π i) =>
      (π[chainStep π i k]' (chainStep π i k).2))
      ↑(Finset.univ : Finset (Fin (lev π i))) ↑T.acts := by
    intro k _
    exact M10Cycle.acts_of_valid hval _ (List.getElem_mem _)
  have hinjOn : Set.InjOn (fun k : Fin (lev π i) =>
      (π[chainStep π i k]' (chainStep π i k).2))
      ↑(Finset.univ : Finset (Fin (lev π i))) := fun a _ b _ hab => hinj hab
  have h := Finset.card_le_card_of_injOn _ hmaps hinjOn
  simpa using h

/-- **THE OBSTRUCTION, ON THE CHAMPION.**  On the certified `n = 10` champion the actions of the
justification chain through step `0` are NOT pairwise distinct — necessarily so, since the chain has
level `27` and the task has only `22` actions.  So no proof of a polynomial depth bound can proceed
by labelling chain steps by their actions. -/
theorem champion_chain_labels_repeat :
    ¬ Function.Injective (fun k : Fin (Justify.lev EngCert10.plan M9Laps.Champion.p0) =>
      (EngCert10.plan[chainStep EngCert10.plan M9Laps.Champion.p0 k]'
        (chainStep EngCert10.plan M9Laps.Champion.p0 k).2)) := by
  intro hinj
  have hval : EngCert10.T.Valid EngCert10.T.init EngCert10.plan := EngCert10.plan_solves.1
  have h1 := lev_le_card_acts_of_injective (π := EngCert10.plan) hval
    (i := M9Laps.Champion.p0) hinj
  have h2 : EngCert10.T.acts.card = 22 := by decide
  have h3 : 27 ≤ Justify.lev EngCert10.plan M9Laps.Champion.p0 := M9Laps.Champion.lev_p0
  omega

/-! ## 7  A UNIFIED, PRIMITIVE-currency TARGET: bound the `Dep'`-cyclic positions per chain

`laps_le_cycPos` makes `cycPos` an upper bound for the laps, and `lev ≤ n + laps`, so a bound on the
number of `Dep'`-cyclic positions of a chain bounds BOTH currencies at once:

    lev π i ≤ n + laps π i ≤ n + cycPos T π i .

That gives one single sufficient statement, stated in a currency with no `dedup`, no `termOf` and no
fibre bookkeeping — "how often can a justification chain pass through `Dep'`-cyclic variables":

    (∀ n ≥ 2 ∀ NoSelf T ∀ shortest π ∀ i,  cycPos T π i ≤ c·n)  ⟹  Witness.PolyPlans .

It subsumes the T1 hypothesis (`Σ_{i∈G} laps ≤ Σ_{i∈G} cycPos`) and the level form of T2
(`lev ≤ n + cycPos`, so `depth ≤ (c+1)n`). -/

/-- The level bound in the `cycPos` currency. -/
theorem lev_le_n_add_cycPos {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    lev π i ≤ n + cycPos T π i :=
  le_trans (lev_le_n_add_laps π i) (Nat.add_le_add_left (laps_le_cycPos hval i) n)

/-- The depth bound in the `cycPos` currency (worst chain). -/
theorem depth_le_n_add_sup_cycPos {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) :
    depth π ≤ n + Finset.univ.sup (cycPos T π) := by
  classical
  refine Finset.sup_le (fun i _ => ?_)
  have h1 : lev π i ≤ n + cycPos T π i := lev_le_n_add_cycPos hval i
  have h2 : cycPos T π i ≤ Finset.univ.sup (cycPos T π) :=
    Finset.le_sup (Finset.mem_univ i)
  omega

/-- **THE UNIFIED TARGET.**  A linear bound on the number of `Dep'`-cyclic positions of a
justification chain, for every shortest plan of every `NoSelf` task, closes `PolyPlans`
(via `M9Laps.polyPlans_of_laps_linear`).  This is one statement covering both the sum-of-laps
(profile) route and the level (depth) route. -/
theorem polyPlans_of_cycPos_linear (c : ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ i : Fin π.length, cycPos T π i ≤ c * n) :
    Witness.PolyPlans :=
  M9Laps.polyPlans_of_laps_linear c
    (fun n hn T hT π hsol hlen i =>
      le_trans (laps_le_cycPos hsol.1 i) (h n hn T hT π hsol hlen i))

/-! ## 8  THE WEAKEST FORM OF T1 THIS DEVELOPMENT CAN STATE

Combining §2 (only `Dep'`-cyclic variables need the sum-of-laps bound) with §3 (the per-fibre
BUDGET interface, no maximality needed): -/

/-- **THE COMPOSED TARGET.**  If for every `n ≥ 2`, every `NoSelf` task, every shortest plan, every
`Dep'`-CYCLIC variable `v` there is a per-fibre lap budget `Lp` with `#fibre t ≤ 1 + Lp t` and total
`Σ_{t terminal} Lp t ≤ c·n`, then `Witness.PolyPlans` (profile constant `c + 1`).

This is the weakest hypothesis on the sum-of-laps side: cyclic variables only, and a budget rather
than a deepest-element maximum.  (`M16Fiber.polyPlans_of_sum_laps` is the special case `c` for all
`v` with the budget read off the deepest fibre elements.) -/
theorem polyPlans_of_budget_cyclic (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        Relation.TransGen (SelfRank.Dep' T) v v →
        ∃ Lp : Fin π.length → ℕ,
          (∀ i : Fin π.length, wvar π i = v →
            (Finset.univ.filter (fun a : Fin π.length =>
              wvar π a = v ∧ M7Chain.termOf π a = M7Chain.termOf π i)).card
              ≤ 1 + Lp (M7Chain.termOf π i)) ∧
          (∑ t ∈ Finset.univ.filter (fun t : Fin π.length => justR π t = none), Lp t) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  have hj := M16Fiber.justified_of_shortest hsol hlen
  have h2a := card_terms_le_written π hj
  have h2b := card_written_le π
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    omega
  have h3 : (c + 1) * n = n + c * n := by ring
  by_cases hcyc : Relation.TransGen (SelfRank.Dep' T) v v
  · obtain ⟨Lp, hfib, hsum⟩ := h n hn T hT π hsol hlen v hcyc
    have h1 := wcnt_le_terms_add_fiber_budget (π := π) (v := v) Lp hfib
    omega
  · have hb := M10Cycle.wcnt_le_n_of_noCycle (T := T) (π := π) hsol.1 hj hcyc
    have hle : n ≤ (c + 1) * n := by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ (c + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega

/-! ## 9  Audit: the links of the three chains and their axiom footprints -/

#check @Strips11.M16Fiber.fiber_card_le_laps
#check @Strips11.M16Fiber.wcnt_le_terms_add_sum_laps
#check @Strips11.M16Fiber.polyPlans_of_sum_laps
#check @Strips11.M16Fiber.justified_of_shortest
#check @Strips11.M9Laps.depthBound_four_suffices
#check @Strips11.Justify.polyPlans_of_depthBound
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#check @Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall
#check @Strips11.M10Cycle.wcnt_le_n_of_noCycle
#check @Strips11.M10Cycle.exists_dep_cycle_of_n_lt
#check @Strips11.M6SelfFree.profile_selfFree
#check @Strips11.FlipProfile.polyPlans_iff_profile
#check @Strips11.M5Stay.cex_both_read
#check @Strips11.M5Stay.cex_both_written
#check @Strips11.P4nFinal.justified_of_shortest
#check @Strips11.Justify.minLen_le_n_mul_justDepth
#check @Strips11.Justify.depth_le_n_add

#print axioms Strips11.M16Fiber.polyPlans_of_sum_laps
#print axioms Strips11.M9Laps.depthBound_four_suffices
#print axioms Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#print axioms Strips11.M10Cycle.wcnt_le_n_of_noCycle
#print axioms Strips11.M5Stay.cex_both_read
#print axioms Strips11.M5Assembly.polyPlans_of_sum_laps_cyclic
#print axioms Strips11.M5Assembly.wcnt_le_terms_add_fiber_budget
#print axioms Strips11.M5Assembly.polyPlans_of_fiber_budget
#print axioms Strips11.M5Assembly.polyPlans_of_depthBound_four
#print axioms Strips11.M5Assembly.polyPlans_of_profile
#print axioms Strips11.M5Assembly.polyPlans_of_sum_laps_route
#print axioms Strips11.M5Assembly.rIter_get_eq
#print axioms Strips11.M5Assembly.chainVars_nodup_of_acyclicD'
#print axioms Strips11.M5Assembly.laps_eq_zero_of_acyclicD'
#print axioms Strips11.M5Assembly.sum_laps_eq_zero_of_acyclicD'
#print axioms Strips11.M5Assembly.fiber_card_le_one_of_noCycle
#print axioms Strips11.M5Assembly.fiber_budget_zero_of_acyclicD'
#print axioms Strips11.M5Assembly.wcnt_le_terms_of_acyclicD'
#print axioms Strips11.M5Assembly.chainVar_inj_of_noCycle
#print axioms Strips11.M5Assembly.count_chainVars_le_one_of_noCycle
#print axioms Strips11.M5Assembly.laps_le_cycPos
#print axioms Strips11.M5Assembly.sum_laps_le_cycPos
#print axioms Strips11.M5Assembly.lev_le_card_acts_of_injective
#print axioms Strips11.M5Assembly.champion_chain_labels_repeat
#print axioms Strips11.M5Assembly.lev_le_n_add_cycPos
#print axioms Strips11.M5Assembly.depth_le_n_add_sup_cycPos
#print axioms Strips11.M5Assembly.polyPlans_of_cycPos_linear
#print axioms Strips11.M5Assembly.polyPlans_of_budget_cyclic

end M5Assembly
end Strips11
