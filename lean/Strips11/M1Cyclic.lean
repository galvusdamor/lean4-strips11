/-
  **LAPS ARE CYCLE TRAFFIC: the sum-of-laps target localised to the `Dep'`-cyclic variables**
  (member m1, swarm `smwf8s5kq`, direction "target interrelations, machine-checked").

  MAIN RESULTS (all axiom-clean: `propext, Classical.choice, Quot.sound`).

  * `laps_eq_sum_count_sub` — the *exact* identity behind `Justify.laps`: on a justification chain,
        `laps π i = Σ_u (occurrences of u on the chain − 1)`.
    So laps are literally the *excess* occurrences of repeated variables.

  * `dep_cycle_of_count_two` — a variable occurring twice on one chain lies on a `Dep'`-cycle:
        `2 ≤ (chainVars π i).count u → TransGen (Dep' T) u u`.
    Hence **laps vanish off the cyclic variables**.

  * `sum_count_le_wcnt` — chains with pairwise distinct terminals are *disjoint*: for such a `G`,
        `Σ_{g∈G} #(u on chain g) ≤ wcnt π u`.

  * **`sum_laps_le_cyclic_steps` (THE DOMINATION LEMMA)** — for a valid plan and any family `G` of
    chains with pairwise distinct terminals,
        `Σ_{g∈G} laps π g ≤ #{j : the variable written at j lies on a Dep'-cycle}`.
    So the sum-of-laps target `T1` is *entirely* about the variables that lie on `Dep'`-cycles: the
    non-cyclic part of the plan contributes nothing.

  * `sum_cyclic_wcnt_eq_card` — the same count written as writes:
        `Σ_{u on a Dep'-cycle} wcnt π u = #{j : wvar π j is on a Dep'-cycle}`.

  * `exists_deepest_cover` — the canonical deepest-writer set `G` of a variable meets every
    `(v, terminal)` fibre, is deepest in each, and has pairwise distinct terminals; this is exactly
    what `M16Fiber.wcnt_le_terms_add_sum_laps` consumes (needed to *instantiate* `T1`).

  * `wcnt_le_terms_add_cyclic_steps` — the hypothesis-free localisation
        `wcnt π v ≤ #terminal steps + #{cyclic steps}`.

  * **`polyPlans_of_cyclic_steps_bound` (THE NEW TARGET `T4`)** — if for some constant `c ≥ 1` every
    shortest `NoSelf` plan has at most `c·n` steps writing a variable on a `Dep'`-cycle, then
        `Witness.PolyPlans`.
    Equivalently (`polyPlans_of_cyclic_wcnt_bound`): `Σ_{u on a cycle} wcnt π u ≤ c·n`.
    `T4` ⟹ `T1` at `c` ⟹ the profile bound `T3` at `c+1` ⟹ `PolyPlans`: the strength order
    `T4 ≥ T1 > T2, T3` is machine-checked in §9 (`sumLaps_implies_profile`,
    `cyclicSteps_implies_sumLaps`).

  Axioms: propext, Classical.choice, Quot.sound (printed below).  No `sorry`, no `native_decide`,
  no `decide`.
-/
import Strips11.M16Fiber
import Strips11.M10Cycle
import Strips11.M9Laps

open Strips11
namespace Strips11
namespace M1Cyclic
open Strips11.Justify

attribute [local instance] Classical.propDecidable

variable {n : ℕ}



theorem sum_count_eq_length (L : List (Fin n)) : ∑ u : Fin n, L.count u = L.length := by
  induction L with
  | nil => simp
  | cons b t ih =>
    have h1 : ∀ u : Fin n, List.count u (b :: t) = List.count u t + (if b = u then 1 else 0) := by
      intro u
      rw [List.count_cons]
      by_cases h : b = u
      · subst h; simp
      · have hb : (b == u) = false := by
          rw [Bool.eq_false_iff]
          simpa using h
        simp [hb, h]
    calc ∑ u : Fin n, List.count u (b :: t)
        = ∑ u : Fin n, (List.count u t + (if b = u then 1 else 0)) :=
          Finset.sum_congr rfl (fun u _ => h1 u)
      _ = ∑ u : Fin n, List.count u t + ∑ u : Fin n, (if b = u then 1 else 0) :=
          Finset.sum_add_distrib
      _ = t.length + 1 := by
          rw [ih, Finset.sum_ite_eq Finset.univ b (fun _ => 1)]
          simp
      _ = (b :: t).length := by simp

theorem card_count_pos_eq_dedup (L : List (Fin n)) :
    (Finset.univ.filter (fun u : Fin n => 0 < L.count u)).card = L.dedup.length := by
  have h1 : L.dedup.length = L.dedup.toFinset.card := (List.toFinset_card_of_nodup (List.nodup_dedup L)).symm
  have h2 : L.dedup.toFinset = Finset.univ.filter (fun u : Fin n => 0 < L.count u) := by
    ext u
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.count_pos_iff, List.mem_dedup]
  rw [h1, h2]

theorem laps_eq_sum_count_sub (π : List (Action (Fin n))) (i : Fin π.length) :
    laps π i = ∑ u : Fin n, ((chainVars π i).count u - 1) := by
  set L := chainVars π i with hL
  set S := ∑ u : Fin n, (L.count u - 1) with hS
  have hA : ∑ u : Fin n, L.count u = L.length := sum_count_eq_length L
  have hB : (Finset.univ.filter (fun u : Fin n => 0 < L.count u)).card = L.dedup.length :=
    card_count_pos_eq_dedup L
  have hstep : ∀ u : Fin n, (L.count u - 1) + (if 0 < L.count u then 1 else 0) = L.count u := by
    intro u
    have := List.count_pos_iff (l := L) (a := u)  -- maybe unused
    split_ifs with h
    · omega
    · omega
  have key : S + L.dedup.length = L.length := by
    have h2 : ∑ u : Fin n, ((L.count u - 1) + (if 0 < L.count u then 1 else 0)) = ∑ u : Fin n, L.count u :=
      Finset.sum_congr rfl (fun u _ => hstep u)
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at h2
    rw [hB] at h2
    omega
  have hlen : L.length = lev π i := chainVars_length π i
  show lev π i - L.dedup.length = S
  omega


/-! ### §2  The chain steps -/

/-- The step at chain position `k` of the justification chain through `i`. -/
noncomputable def chainStep (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem chainVars_eq (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => wvar π (chainStep π i k)) := rfl

theorem chainStep_spec (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    rIter π k.1 i = some (chainStep π i k) := by
  have h := Option.some_get (x := rIter π k.1 i)
    (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))
  exact h.symm

theorem chainStep_zero (π : List (Action (Fin n))) (i : Fin π.length) :
    chainStep π i ⟨0, lev_pos π i⟩ = i := by
  have hs := chainStep_spec π i ⟨0, lev_pos π i⟩
  rw [rIter_zero, Option.some.injEq] at hs
  exact hs.symm

/-! ### §3  `termOf` is constant along a chain -/

theorem termOf_rIter {π : List (Action (Fin n))} {i : Fin π.length} {a : ℕ} {j : Fin π.length}
    (h : rIter π a i = some j) : M7Chain.termOf π j = M7Chain.termOf π i := by
  have hlev : lev π i = lev π j + a := M7Chain.lev_rIter a h
  have hj1 : 1 ≤ lev π j := lev_pos π j
  have hja : rIter π (lev π j - 1) j = some (M7Chain.termOf π j) := M7Chain.termOf_spec π j
  have hcomb : rIter π (a + (lev π j - 1)) i = some (M7Chain.termOf π j) := by
    rw [rIter_add, h]
    exact hja
  have hia : rIter π (lev π i - 1) i = some (M7Chain.termOf π i) := M7Chain.termOf_spec π i
  have hidx : a + (lev π j - 1) = lev π i - 1 := by omega
  rw [hidx] at hcomb
  rw [hcomb] at hia
  exact Option.some.inj hia

/-! ### §4  A repeated variable on a chain lies on a `Dep'`-cycle -/

theorem dep_cycle_of_count_two {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i : Fin π.length} {u : Fin n}
    (h : 2 ≤ (chainVars π i).count u) :
    Relation.TransGen (SelfRank.Dep' T) u u := by
  classical
  have hcount : (chainVars π i).count u =
      (Finset.univ.filter (fun k : Fin (lev π i) => wvar π (chainStep π i k) = u)).card := by
    rw [chainVars_eq, M7Chain.count_ofFn_eq_card]
  rw [hcount] at h
  obtain ⟨k, hk, k', hk', hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter
      (fun k : Fin (lev π i) => wvar π (chainStep π i k) = u)).card)
  rw [Finset.mem_filter] at hk hk'
  obtain ⟨-, hwk⟩ := hk
  obtain ⟨-, hwk'⟩ := hk'
  have hval' : k.1 < k'.1 ∨ k'.1 < k.1 := by
    rcases lt_or_gt_of_ne (fun hh => hne (Fin.ext hh)) with hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
  rcases hval' with hlt | hlt
  · have hd : 0 < k'.1 - k.1 := by omega
    have hstep : rIter π (k'.1 - k.1) (chainStep π i k) = some (chainStep π i k') := by
      have hadd := rIter_add π k.1 (k'.1 - k.1) i
      rw [show k.1 + (k'.1 - k.1) = k'.1 by omega, chainStep_spec π i k'] at hadd
      rw [chainStep_spec π i k] at hadd
      simpa using hadd.symm
    have hcyc := M10Cycle.transGen_of_rIter hval (k'.1 - k.1) hd hstep
    rwa [hwk, hwk'] at hcyc
  · have hd : 0 < k.1 - k'.1 := by omega
    have hstep : rIter π (k.1 - k'.1) (chainStep π i k') = some (chainStep π i k) := by
      have hadd := rIter_add π k'.1 (k.1 - k'.1) i
      rw [show k'.1 + (k.1 - k'.1) = k.1 by omega, chainStep_spec π i k] at hadd
      rw [chainStep_spec π i k'] at hadd
      simpa using hadd.symm
    have hcyc := M10Cycle.transGen_of_rIter hval (k.1 - k'.1) hd hstep
    rwa [hwk', hwk] at hcyc

/-! ### §5  Chains with distinct terminals are disjoint, per variable -/

theorem sum_count_le_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))}
    (G : Finset (Fin π.length))
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g')
    (u : Fin n) :
    ∑ g ∈ G, (chainVars π g).count u ≤ M2Delta.wcnt π u := by
  classical
  set D : Finset ((g : Fin π.length) × Fin (lev π g)) :=
    G.sigma (fun g => Finset.univ.filter (fun k : Fin (lev π g) => wvar π (chainStep π g k) = u))
    with hD
  have hcard : D.card = ∑ g ∈ G, (chainVars π g).count u := by
    rw [hD, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [chainVars_eq, M7Chain.count_ofFn_eq_card]
  rw [← hcard]
  refine le_trans (Finset.card_le_card_of_injOn (s := D)
    (t := Finset.univ.filter (fun j : Fin π.length => wvar π j = u))
    (fun x : (g : Fin π.length) × Fin (lev π g) => chainStep π x.1 x.2) ?_ ?_) ?_
  · intro x hx
    have hx' := Finset.mem_sigma.mp hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hx'.2).2
  · intro x hx y hy hxy
    obtain ⟨hxg, -⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hyg, -⟩ := Finset.mem_sigma.mp hy
    obtain ⟨g, a⟩ := x
    obtain ⟨g', a'⟩ := y
    simp only at hxy
    have h1 : M7Chain.termOf π g = M7Chain.termOf π g' := by
      rw [← termOf_rIter (chainStep_spec π g a), ← termOf_rIter (chainStep_spec π g' a'), hxy]
    have h2 : g = g' := hterm g hxg g' hyg h1
    subst h2
    have h3 : a = a' := by
      refine Fin.ext ?_
      have h1 := M7Chain.lev_rIter a.1 (chainStep_spec π g a)
      have h2 := M7Chain.lev_rIter a'.1 (chainStep_spec π g a')
      rw [hxy] at h1
      omega
    rw [h3]
  · exact (M7Chain.wcnt_eq_card π u).symm.le

/-! ### §6  The domination: laps are paid by writes of cyclic variables -/

theorem sum_cyclic_wcnt_eq_card {T : Task (Fin n)} (π : List (Action (Fin n))) :
    ∑ u ∈ (Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u)),
        M2Delta.wcnt π u
      = (Finset.univ.filter (fun j : Fin π.length =>
          Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card := by
  classical
  have h1 : ∀ u : Fin n, M2Delta.wcnt π u =
      ∑ j : Fin π.length, (if wvar π j = u then 1 else 0) := by
    intro u
    rw [M7Chain.wcnt_eq_card, Finset.card_filter]
  simp only [h1]
  rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_ite_eq]
  have hmem : (wvar π j ∈ Finset.univ.filter (fun u : Fin n =>
      Relation.TransGen (SelfRank.Dep' T) u u)) ↔
      Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j) := by simp
  by_cases h : Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j) <;> simp [h, hmem]

/-- **THE DOMINATION LEMMA.**  The sum of the laps of a set of chains with pairwise distinct
terminals is at most the number of steps of the plan that write a variable lying on a `Dep'`-cycle.
Consequence: the sum-of-laps target `T1` is a statement about the cyclic variables only. -/
theorem sum_laps_le_cyclic_steps {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (G : Finset (Fin π.length))
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') :
    ∑ g ∈ G, laps π g
      ≤ (Finset.univ.filter (fun j : Fin π.length =>
          Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card := by
  classical
  set C := Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u) with hC
  rw [← sum_cyclic_wcnt_eq_card (T := T) π, ← hC]
  have hzero : ∀ u : Fin n, u ∉ C → ∑ g ∈ G, ((chainVars π g).count u - 1) = 0 := by
    intro u hu
    refine Finset.sum_eq_zero (fun g _ => ?_)
    have hnc : ¬ Relation.TransGen (SelfRank.Dep' T) u u := by
      intro hcon
      exact hu (by rw [hC]; simp [hcon])
    have hle : (chainVars π g).count u ≤ 1 := by
      by_contra hcon
      simp only [not_le] at hcon
      exact hnc (dep_cycle_of_count_two (T := T) (π := π) hval (i := g) (u := u) (by omega))
    omega
  calc ∑ g ∈ G, laps π g
      = ∑ g ∈ G, ∑ u : Fin n, ((chainVars π g).count u - 1) :=
        Finset.sum_congr rfl (fun g _ => laps_eq_sum_count_sub π g)
    _ = ∑ u : Fin n, ∑ g ∈ G, ((chainVars π g).count u - 1) := Finset.sum_comm
    _ = ∑ u ∈ C, ∑ g ∈ G, ((chainVars π g).count u - 1) := by
        refine (Finset.sum_subset (Finset.subset_univ C) ?_).symm
        intro u _ hu
        exact hzero u hu
    _ ≤ ∑ u ∈ C, ∑ g ∈ G, (chainVars π g).count u :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun g _ => Nat.sub_le _ _))
    _ ≤ ∑ u ∈ C, M2Delta.wcnt π u :=
        Finset.sum_le_sum (fun u _ => sum_count_le_wcnt (T := T) G hterm u)

/-! ### §7  The canonical deepest-chain cover -/

theorem exists_max_lev (π : List (Action (Fin n))) (v : Fin n) (t : Fin π.length)
    (h : ∃ i : Fin π.length, wvar π i = v ∧ M7Chain.termOf π i = t) :
    ∃ g : Fin π.length, wvar π g = v ∧ M7Chain.termOf π g = t ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = t → lev π j ≤ lev π g := by
  classical
  set F := Finset.univ.filter
    (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) with hF
  have hne : F.Nonempty := by
    obtain ⟨i, hi1, hi2⟩ := h
    exact ⟨i, by rw [hF]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩⟩
  obtain ⟨g, hgF, hgmax⟩ := Finset.exists_max_image F (fun i => lev π i) hne
  rw [hF, Finset.mem_filter] at hgF
  refine ⟨g, hgF.2.1, hgF.2.2, fun j hj1 hj2 => hgmax j ?_⟩
  rw [hF]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩

/-- **THE CANONICAL DEEPEST-WRITER SET** of a variable `v`: the `v`-writers that are deepest in
their own `(v, terminal)` fibre.  It meets every fibre, and its terminals are pairwise distinct —
exactly the hypotheses that `M16Fiber.wcnt_le_terms_add_sum_laps` consumes. -/
theorem exists_deepest_cover (π : List (Action (Fin n))) (v : Fin n) :
    ∃ G : Finset (Fin π.length),
      (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
        M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
      (∀ i : Fin π.length, wvar π i = v →
        ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
      (∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') := by
  classical
  refine ⟨Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ ∀ j : Fin π.length,
      wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i), ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact hi.2
  · intro i hi
    have hex : ∃ g, wvar π g = v ∧ M7Chain.termOf π g = M7Chain.termOf π i ∧
        ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i →
          lev π j ≤ lev π g :=
      exists_max_lev π v (M7Chain.termOf π i) ⟨i, hi, rfl⟩
    obtain ⟨g, hg1, hg2, hg3⟩ := hex
    refine ⟨g, ?_, hg2⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hg1, fun j hj1 hj2 => hg3 j hj1 (hj2.trans hg2)⟩
  · intro g hg g' hg' heq
    rw [Finset.mem_filter] at hg hg'
    have h1 : lev π g' ≤ lev π g := hg.2.2 g' hg'.2.1 heq.symm
    have h2 : lev π g ≤ lev π g' := hg'.2.2 g hg.2.1 heq
    exact M7Chain.eq_of_same_term_lev heq (by omega)

/-! ### §8  The profile bound modulo the cyclic steps, and the new target -/

/-- **THE PROFILE BOUND IN TERMS OF THE CYCLIC STEPS.**  In any valid plan,
`wcnt π v ≤ #terminal steps + #{j : the variable written at j lies on a Dep'-cycle}`. -/
theorem wcnt_le_terms_add_cyclic_steps {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (v : Fin n) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
        + (Finset.univ.filter (fun j : Fin π.length =>
            Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card := by
  classical
  obtain ⟨G, hG, hcov, hterm⟩ := exists_deepest_cover π v
  have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
  have h2 := sum_laps_le_cyclic_steps (T := T) hval G hterm
  omega

/-- **THE NEW SUFFICIENT TARGET (`T4`).**  If a linear bound holds on the number of steps of a
shortest `NoSelf` plan that write a variable lying on a `Dep'`-cycle, then `PolyPlans` follows:
`wcnt π v ≤ n + c·n`. -/
theorem polyPlans_of_cyclic_steps_bound (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      (Finset.univ.filter (fun j : Fin π.length =>
        Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card ≤ c * n) :
    Witness.PolyPlans := by
  classical
  refine M16Fiber.polyPlans_of_sum_laps c hc ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hterm⟩ := exists_deepest_cover π v
  refine ⟨G, hG, hcov, ?_⟩
  have h1 := sum_laps_le_cyclic_steps (T := T) hsol.1 G hterm
  have h2 := h n hn T hT π hsol hlen
  omega


/-! ### §9  The targets and the machine-checked implication diagram -/

/-- **`T1`** (sum-of-laps bound, addendum 333): the hypothesis of
`M16Fiber.polyPlans_of_sum_laps`. -/
def SumLapsProp (c : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
    ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
      ∃ G : Finset (Fin π.length),
        (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
          M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
        (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
        (∑ i ∈ G, laps π i) ≤ c * n

/-- **`T3`** (profile bound): the hypothesis of `P4nRoute.polyPlans_of_noSelf_forall_const`. -/
def ProfileProp (c : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
    ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
      M2Delta.wcnt π v ≤ c * n

/-- **`T4`** (cyclic-step bound): the NEW target of this file. -/
def CyclicStepsProp (c : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
    ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      (Finset.univ.filter (fun j : Fin π.length =>
        Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card ≤ c * n

/-- **`T4 ⟹ T1`**: the cyclic-step bound gives the sum-of-laps bound at the same constant. -/
theorem cyclicSteps_implies_sumLaps (c : ℕ) (h : CyclicStepsProp c) : SumLapsProp c := by
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hterm⟩ := exists_deepest_cover π v
  refine ⟨G, hG, hcov, ?_⟩
  exact le_trans (sum_laps_le_cyclic_steps (T := T) hsol.1 G hterm) (h n hn T hT π hsol hlen)

/-- **`T1 ⟹ T3`** at the constant `c + 1`: this is the arithmetic content of
`M16Fiber.polyPlans_of_sum_laps`, extracted as an implication between targets. -/
theorem sumLaps_implies_profile (c : ℕ) (hc : 1 ≤ c) (h : SumLapsProp c) : ProfileProp (c + 1) := by
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    have h2a := Justify.card_terms_le_written π (M16Fiber.justified_of_shortest hsol hlen)
    have h2b := Justify.card_written_le π
    omega
  have h3 : (c + 1) * n = n + c * n := by ring
  omega

/-- **`T1 ⟹ PolyPlans`** (`M16Fiber.polyPlans_of_sum_laps`, restated on the target). -/
theorem sumLaps_implies_polyPlans (c : ℕ) (hc : 1 ≤ c) (h : SumLapsProp c) :
    Witness.PolyPlans :=
  M16Fiber.polyPlans_of_sum_laps c hc h

/-- **`T3 ⟹ PolyPlans`** (`P4nRoute.polyPlans_of_noSelf_forall_const`). -/
theorem profile_implies_polyPlans (c : ℕ) (hc : 1 ≤ c) (h : ProfileProp c) :
    Witness.PolyPlans :=
  P4nRoute.polyPlans_of_noSelf_forall_const c hc h

/-- **`T4 ⟹ PolyPlans`** (the new target, same content as `polyPlans_of_cyclic_steps_bound`). -/
theorem cyclicSteps_implies_polyPlans (c : ℕ) (hc : 1 ≤ c) (h : CyclicStepsProp c) :
    Witness.PolyPlans :=
  polyPlans_of_cyclic_steps_bound c hc h

/-- **`T4` in write form**: a linear bound on the total number of writes of the variables that lie on
a `Dep'`-cycle closes `PolyPlans`. -/
theorem polyPlans_of_cyclic_wcnt_bound (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      (∑ u ∈ Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u),
        M2Delta.wcnt π u) ≤ c * n) :
    Witness.PolyPlans := by
  refine polyPlans_of_cyclic_steps_bound c hc ?_
  intro n hn T hT π hsol hlen
  rw [← sum_cyclic_wcnt_eq_card (T := T) π]
  exact h n hn T hT π hsol hlen

/-- **`T2 ⟹ PolyPlans`** (`Justify.polyPlans_of_depthBound`; at `C = 4` this is
`M9Laps.depthBound_four_suffices`). -/
theorem depthBound_implies_polyPlans (C : ℕ) (h : Justify.DepthBound C) :
    Witness.PolyPlans :=
  Justify.polyPlans_of_depthBound C h

/-- **The lap profile of a plan is bounded by its cyclic steps**: the max-lap and the sum-lap
quantities of `Justify` are both concentrated on the `Dep'`-cyclic variables. -/
theorem laps_le_cyclic_steps {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    laps π i ≤ (Finset.univ.filter (fun j : Fin π.length =>
      Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card := by
  classical
  have hterm : ∀ g ∈ ({i} : Finset (Fin π.length)), ∀ g' ∈ ({i} : Finset (Fin π.length)),
      M7Chain.termOf π g = M7Chain.termOf π g' → g = g' := by
    intro g hg g' hg' _
    rw [Finset.mem_singleton] at hg hg'
    rw [hg, hg']
  have h1 := sum_laps_le_cyclic_steps (T := T) hval ({i} : Finset (Fin π.length)) hterm
  rwa [Finset.sum_singleton] at h1

/-! ### §10  The refined domination: laps = cyclic writes − chain incidences -/

/-- **Laps as cyclic excess occurrences**: the sum of the laps over a family of chains with pairwise
distinct terminals equals the total *excess* occurrences of cyclic variables on those chains. -/
theorem sum_laps_eq_sum_cyclic_excess {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (G : Finset (Fin π.length))
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') :
    ∑ g ∈ G, laps π g
      = ∑ u ∈ Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u),
          ∑ g ∈ G, ((chainVars π g).count u - 1) := by
  classical
  set C := Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u) with hC
  have hzero : ∀ u : Fin n, u ∉ C → ∑ g ∈ G, ((chainVars π g).count u - 1) = 0 := by
    intro u hu
    refine Finset.sum_eq_zero (fun g _ => ?_)
    have hnc : ¬ Relation.TransGen (SelfRank.Dep' T) u u := by
      intro hcon
      exact hu (by rw [hC]; simp [hcon])
    have hle : (chainVars π g).count u ≤ 1 := by
      by_contra hcon
      simp only [not_le] at hcon
      exact hnc (dep_cycle_of_count_two (T := T) (π := π) hval (i := g) (u := u) (by omega))
    omega
  calc ∑ g ∈ G, laps π g
      = ∑ g ∈ G, ∑ u : Fin n, ((chainVars π g).count u - 1) :=
        Finset.sum_congr rfl (fun g _ => laps_eq_sum_count_sub π g)
    _ = ∑ u : Fin n, ∑ g ∈ G, ((chainVars π g).count u - 1) := Finset.sum_comm
    _ = ∑ u ∈ C, ∑ g ∈ G, ((chainVars π g).count u - 1) := by
        refine (Finset.sum_subset (Finset.subset_univ C) ?_).symm
        intro u _ hu
        exact hzero u hu

/-- **THE REFINED DOMINATION LEMMA (sharp on the certified engine family).**
For chains with pairwise distinct terminals, the sum of laps plus the number of *chain/variable
incidences* on cyclic variables is at most the total number of writes of the cyclic variables.
Equivalently: each chain may visit a cyclic variable **once for free**; every further visit is a lap
and costs a write.  On `EngCert9..12` this is an EQUALITY (computation, `.ultramath/smwf8s5kq/m1/`
`engdata2.py`: `cycW − inc = Σ laps` at `n = 9,10,11,12`), so the reduction is lossless there. -/
theorem sum_laps_add_incidences_le_cyclic_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (G : Finset (Fin π.length))
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') :
    (∑ g ∈ G, laps π g)
        + (∑ u ∈ Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u),
            (G.filter (fun g => 0 < (chainVars π g).count u)).card)
      ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u),
          M2Delta.wcnt π u := by
  classical
  set C := Finset.univ.filter (fun u : Fin n => Relation.TransGen (SelfRank.Dep' T) u u) with hC
  have hkey : ∀ u ∈ C, (∑ g ∈ G, ((chainVars π g).count u - 1))
      + (G.filter (fun g => 0 < (chainVars π g).count u)).card
      = ∑ g ∈ G, (chainVars π g).count u := by
    intro u _
    have hstep : ∀ g ∈ G, ((chainVars π g).count u - 1)
        + (if 0 < (chainVars π g).count u then 1 else 0) = (chainVars π g).count u := by
      intro g _
      split_ifs with h <;> omega
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hstep
  have hexcess : ∑ g ∈ G, laps π g
      = ∑ u ∈ C, ∑ g ∈ G, ((chainVars π g).count u - 1) := by
    rw [sum_laps_eq_sum_cyclic_excess (T := T) hval G hterm, ← hC]
  calc (∑ g ∈ G, laps π g) + (∑ u ∈ C, (G.filter (fun g => 0 < (chainVars π g).count u)).card)
      = (∑ u ∈ C, ∑ g ∈ G, ((chainVars π g).count u - 1))
          + (∑ u ∈ C, (G.filter (fun g => 0 < (chainVars π g).count u)).card) := by
        rw [hexcess]
    _ = ∑ u ∈ C, ((∑ g ∈ G, ((chainVars π g).count u - 1))
          + (G.filter (fun g => 0 < (chainVars π g).count u)).card) :=
        Finset.sum_add_distrib.symm
    _ = ∑ u ∈ C, ∑ g ∈ G, (chainVars π g).count u := Finset.sum_congr rfl hkey
    _ ≤ ∑ u ∈ C, M2Delta.wcnt π u :=
        Finset.sum_le_sum (fun u _ => sum_count_le_wcnt (T := T) G hterm u)


/-- **The chain level is `n` plus the cyclic steps**: `lev ≤ n + laps ≤ n + #cyclic steps`. -/
theorem lev_le_n_add_cyclic_steps {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    lev π i ≤ n + (Finset.univ.filter (fun j : Fin π.length =>
      Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card := by
  have h1 := lev_le_n_add_laps π i
  have h2 := laps_le_cyclic_steps (T := T) hval i
  omega

/-- **The justification DEPTH is `n` plus the cyclic steps** (the `T2` localisation). -/
theorem depth_le_n_add_cyclic_steps {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) :
    depth π ≤ n + (Finset.univ.filter (fun j : Fin π.length =>
      Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card := by
  refine Finset.sup_le (fun i _ => ?_)
  exact lev_le_n_add_cyclic_steps (T := T) hval i


/-! ### §11  The acyclic class: a verified instance of the new hypotheses -/

/-- The number of cyclic steps is zero when `Dep'` is acyclic. -/
theorem cyclic_steps_eq_zero_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnc : ∀ u : Fin n, ¬ Relation.TransGen (SelfRank.Dep' T) u u) :
    (Finset.univ.filter (fun j : Fin π.length =>
      Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact hnc (wvar π j)

/-- If no variable lies on a `Dep'`-cycle, every chain is variable-simple: all laps vanish. -/
theorem sum_laps_eq_zero_of_noCycle {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hnc : ∀ u : Fin n, ¬ Relation.TransGen (SelfRank.Dep' T) u u)
    (G : Finset (Fin π.length))
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') :
    ∑ g ∈ G, laps π g = 0 := by
  have h1 := sum_laps_le_cyclic_steps (T := T) hval G hterm
  rw [cyclic_steps_eq_zero_of_noCycle (T := T) (π := π) hnc] at h1
  omega

/-- **`T1` HOLDS AT `c = 1` ON THE ACYCLIC CLASS** (indeed the sum of laps is exactly `0`):
a verified instance of the new sum-of-laps hypothesis, through the canonical cover `G`. -/
theorem sumLapsProp_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (hnc : ∀ u : Fin n, ¬ Relation.TransGen (SelfRank.Dep' T) u u)
    (v : Fin n) :
    ∃ G : Finset (Fin π.length),
      (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
        M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
      (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
      (∑ i ∈ G, laps π i) ≤ 1 * n := by
  obtain ⟨G, hG, hcov, hterm⟩ := exists_deepest_cover π v
  refine ⟨G, hG, hcov, ?_⟩
  rw [sum_laps_eq_zero_of_noCycle hval hnc G hterm]
  have : 0 < n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0
    exact absurd v.2 (by omega)
  omega


/-! ### §12  THE STRATEGIC POINT: *any* polynomial profile bound closes the problem -/

/-- **ANY POLYNOMIAL PER-VARIABLE BOUND SUFFICES.**  `Witness.PolyPlans` only asks for a
*poly* plan-length bound, and `FlipProfile.polyPlans_iff_profile` identifies it with a
*polynomial* bound on `wcnt` over shortest plans.  So the linear targets `T1/T2/T3` are the SHARP
route, not the only one: a quadratic (or any polynomial) bound on `wcnt` closes the problem
just as well, at the cost of a worse polynomial in the conclusion (`n·p n`).

This theorem is the machine-checked licence to aim at `wcnt π v ≤ n ^ 5`, say, instead of `4n`. -/
theorem polyPlans_of_poly_wcnt (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        M2Delta.wcnt π v ≤ q n) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  exact ⟨q, hq, fun n T hsol => by
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    exact ⟨π, hπ, hlen, fun v => h n T hsol π hπ hlen v⟩⟩

/-- **The `NoSelf` form of the same licence**: a polynomial profile bound on shortest `NoSelf`
plans closes `PolyPlans` (no linear constant needed). -/
theorem polyPlans_of_poly_wcnt_noSelf (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        M2Delta.wcnt π v ≤ q n) :
    Witness.PolyPlans := by
  classical
  have hq' : Witness.IsPoly (fun n => q n + 2) := by
    obtain ⟨C, k, hC⟩ := hq
    refine ⟨C + 2, k, fun m => ?_⟩
    have h1 := hC m
    have h2 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    calc q m + 2 ≤ C * (m + 1) ^ k + 2 := by omega
      _ ≤ (C + 2) * (m + 1) ^ k := by nlinarith
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun n => q n + 2, hq', fun n T hsol => ?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨σ, hσ, hσlen, hw⟩ :=
      P4nRoute.exists_shortest_profile_of_noSelf_forall (n := n) hn q
        (fun T hT π hπ' hlen' v => h n hn T hT π hπ' hlen' v) T hsol
    exact ⟨σ, hσ, hσlen, fun v => by have hvv := hw v; show M2Delta.wcnt σ v ≤ q n + 2; omega⟩
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hb : Witness.minLen T ≤ 2 ^ n - 1 := ClassMax.minLen_le_two_pow_sub_one T hsol
    have hn1 : n ≤ 1 := by omega
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    have hm : Witness.minLen T ≤ 1 := by omega
    have hw : M2Delta.wcnt π v ≤ π.length := List.length_filter_le _ π
    rw [hlen] at hw
    show M2Delta.wcnt π v ≤ q n + 2
    omega


/-- **IT SUFFICES TO CONSTRUCT A PLAN WITH POLYNOMIALLY MANY WRITES PER VARIABLE.**
No shortness, no `NoSelf`, no sharp constant: if every solvable task has SOME solving plan with
`wcnt π v ≤ q n` for a polynomial `q` and every variable, then `Witness.PolyPlans` holds
(the plan has length `Σ_v wcnt = |π| ≤ n·q n`).  This is the weakest sufficient form of the
small-solution question, and it is what a *constructive* algorithm would give. -/
theorem polyPlans_of_constructed_profile (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ ∀ v : Fin n, M2Delta.wcnt π v ≤ q n) :
    Witness.PolyPlans := by
  classical
  refine ⟨fun n => n * q n + 1, ?_, fun n T hsol => ?_⟩
  · exact Witness.IsPoly.add (FlipProfile.isPoly_mul_id hq) (Witness.IsPoly.const 1)
  · obtain ⟨π, hπ, hw⟩ := h n T hsol
    refine ⟨π, hπ, ?_⟩
    calc π.length = ∑ v : Fin n, M2Delta.wcnt π v := (M2Delta.sum_wcnt π).symm
      _ ≤ ∑ _v : Fin n, q n := Finset.sum_le_sum (fun v _ => hw v)
      _ = n * q n := by simp
      _ ≤ n * q n + 1 := by omega


/-- **THE MASTER CURRENCY.**  `M7SumLaps`'s sharper currency (occurrences of `v` on the deepest
chains, which bounds `wcnt π v` *without* a `#terminals` term) is itself dominated by the cyclic
write count:  each chain contains a given variable at most `1 + laps` times, and the laps are paid
by the writes of the cyclic variables.  Hence **`T4` (cyclic writes `≤ c·n`) closes the
sum-of-counts target at `c + 1` as well as `T1` at `c`.** -/
theorem sum_count_le_card_add_cyclic_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (G : Finset (Fin π.length))
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g')
    (u : Fin n) :
    (∑ g ∈ G, (chainVars π g).count u) ≤ G.card
      + ∑ u' ∈ Finset.univ.filter (fun u' : Fin n => Relation.TransGen (SelfRank.Dep' T) u' u'),
          M2Delta.wcnt π u' := by
  classical
  have h1 : ∑ g ∈ G, (chainVars π g).count u ≤ ∑ g ∈ G, (1 + laps π g) :=
    Finset.sum_le_sum (fun g _ => M7Chain.count_chainVars_le_laps π g u)
  have h2 : ∑ g ∈ G, (1 + laps π g) = G.card + ∑ g ∈ G, laps π g := by
    rw [Finset.sum_add_distrib]; simp
  have h3 := sum_laps_le_cyclic_steps (T := T) hval G hterm
  have h4 : (Finset.univ.filter (fun j : Fin π.length =>
      Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j))).card
      = ∑ u' ∈ Finset.univ.filter (fun u' : Fin n => Relation.TransGen (SelfRank.Dep' T) u' u'),
          M2Delta.wcnt π u' := (sum_cyclic_wcnt_eq_card (T := T) π).symm
  omega

#print axioms Strips11.M1Cyclic.sum_count_eq_length
#print axioms Strips11.M1Cyclic.card_count_pos_eq_dedup
#print axioms Strips11.M1Cyclic.laps_eq_sum_count_sub
#print axioms Strips11.M1Cyclic.chainVars_eq
#print axioms Strips11.M1Cyclic.chainStep_spec
#print axioms Strips11.M1Cyclic.chainStep_zero
#print axioms Strips11.M1Cyclic.termOf_rIter
#print axioms Strips11.M1Cyclic.dep_cycle_of_count_two
#print axioms Strips11.M1Cyclic.sum_count_le_wcnt
#print axioms Strips11.M1Cyclic.sum_cyclic_wcnt_eq_card
#print axioms Strips11.M1Cyclic.sum_laps_le_cyclic_steps
#print axioms Strips11.M1Cyclic.exists_max_lev
#print axioms Strips11.M1Cyclic.exists_deepest_cover
#print axioms Strips11.M1Cyclic.wcnt_le_terms_add_cyclic_steps
#print axioms Strips11.M1Cyclic.polyPlans_of_cyclic_steps_bound
#print axioms Strips11.M1Cyclic.cyclicSteps_implies_sumLaps
#print axioms Strips11.M1Cyclic.sumLaps_implies_profile
#print axioms Strips11.M1Cyclic.sumLaps_implies_polyPlans
#print axioms Strips11.M1Cyclic.profile_implies_polyPlans
#print axioms Strips11.M1Cyclic.cyclicSteps_implies_polyPlans
#print axioms Strips11.M1Cyclic.polyPlans_of_cyclic_wcnt_bound
#print axioms Strips11.M1Cyclic.depthBound_implies_polyPlans
#print axioms Strips11.M1Cyclic.laps_le_cyclic_steps
#print axioms Strips11.M1Cyclic.sum_laps_eq_sum_cyclic_excess
#print axioms Strips11.M1Cyclic.sum_laps_add_incidences_le_cyclic_wcnt
#print axioms Strips11.M1Cyclic.lev_le_n_add_cyclic_steps
#print axioms Strips11.M1Cyclic.depth_le_n_add_cyclic_steps
#print axioms Strips11.M1Cyclic.sum_laps_eq_zero_of_noCycle
#print axioms Strips11.M1Cyclic.cyclic_steps_eq_zero_of_noCycle
#print axioms Strips11.M1Cyclic.sumLapsProp_of_acyclicD'
#print axioms Strips11.M1Cyclic.polyPlans_of_poly_wcnt
#print axioms Strips11.M1Cyclic.polyPlans_of_poly_wcnt_noSelf
#print axioms Strips11.M1Cyclic.polyPlans_of_constructed_profile
#print axioms Strips11.M1Cyclic.sum_count_le_card_add_cyclic_wcnt

/-! ### §13  Infrastructure cited (qualified names + `#check @`) -/

#check @Strips11.M16Fiber.fiber_card_le_laps
#check @Strips11.M16Fiber.wcnt_le_terms_add_sum_laps
#check @Strips11.M16Fiber.polyPlans_of_sum_laps
#check @Strips11.M16Fiber.justified_of_shortest
#check @Strips11.M10Cycle.wcnt_le_n_of_noCycle
#check @Strips11.M10Cycle.exists_dep_cycle_of_n_lt
#check @Strips11.M10Cycle.dep'_of_justR
#check @Strips11.M10Cycle.transGen_of_rIter
#check @Strips11.M7Chain.count_chainVars_le_laps
#check @Strips11.M7Chain.lev_rIter
#check @Strips11.M7Chain.eq_of_same_term_lev
#check @Strips11.M7Chain.rIter_self_of_le
#check @Strips11.M7Chain.wcnt_eq_card
#check @Strips11.Justify.lev_le_n_add_laps
#check @Strips11.Justify.lev_eq_distinct_add_laps
#check @Strips11.Justify.card_terms_le_written
#check @Strips11.Justify.card_written_le
#check @Strips11.Justify.polyPlans_of_depthBound
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#check @Strips11.P4nRoute.exists_shortest_profile_of_noSelf_forall
#check @Strips11.FlipProfile.polyPlans_iff_profile
#check @Strips11.FlipProfile.isPoly_mul_id
#check @Strips11.M2Delta.sum_wcnt
#check @Strips11.SelfRank.Dep'
#check @Strips11.M2Delta.NoSelf
#check @Strips11.Witness.PolyPlans
#check @Strips11.Witness.IsPoly
#check @Strips11.M9Laps.depthBound_four_suffices

end M1Cyclic
end Strips11
