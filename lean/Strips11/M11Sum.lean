/-
  **THE LAP CALCULUS OF A JUSTIFICATION CHAIN; THE SHARP FIBRE BOUND; AND THE COMPLETENESS OF THE
  SUM-OF-LAPS CURRENCY** (swarm `smwf8s5kq`, member m11, direction "T1 via fiber sharpness".)

  Target T1 (`M16Fiber.polyPlans_of_sum_laps`) needs

      Σ_{i ∈ G_v} laps π i ≤ c·n        on every NoSelf shortest plan, every variable v,

  where `G_v` is the set of *deepest* `(v, terminal)` writes (one per `justR`-chain through `v`).
  This file supplies the differential calculus of `laps` along a chain, localises laps to
  `Dep'`-cycles, sharpens the fibre bound itself, and settles what the sum-of-laps currency is worth.

  MAIN RESULTS.

  * `chainVars_succ` — `chainVars π i = wvar π i :: chainVars π (justR π i)` (via `cvar`, a
    proof-term-free chain-variable list).
  * `laps_succ` — **the recursion**: for `justR π i = some j`,
        `laps π i = laps π j + (if wvar π i ∈ chainVars π j then 1 else 0)`.
    So `laps` grows by exactly `1` at each chain step whose variable recurs later on the chain:
    `laps` is the number of repeated positions of the chain.
  * `laps_antitone` — `laps` is monotone along the chain.
  * `laps_eq_zero_iff` — `laps π i = 0 ↔ (chainVars π i).Nodup`.
  * `transGen_of_chain_repeat` — **localisation**: if one chain writes the same variable at two
    different levels, that variable lies on a `Dep'`-cycle.  Hence `laps π i` is carried entirely by
    `Dep'`-cyclic variables — the quantitative form of `M10Cycle`'s "the profile can only grow on
    cyclic variables".
  * `wcnt_le_card_add_sum_laps` — **THE SHARP FIBRE BOUND**:
        `wcnt π v ≤ G.card + Σ_{i ∈ G} laps π i`,
    strictly stronger than `M16Fiber.wcnt_le_terms_add_sum_laps`, whose `#terminal steps` counts
    the empty `(v,·)` fibers too.  `G.card` is exactly the number of `justR`-chains through `v`.
    This pins the `+1` in the `(c+1)` of `polyPlans_of_sum_laps`: it is the chain count, nothing else.
    The bound is TIGHT (chain `[v,u,v]`: `count_v = 2 = 1 + laps`), so `laps` is the weakest
    possible currency for this technology — T1 cannot be weakened inside it.
  * `card_le_terms`, `polyPlans_of_sum_laps_chain_count` (c δ), `polyPlans_of_sum_laps_recovered`.
  * `SumLapsPoly q` / `polyPlans_of_sumLapsPoly` — **T1′: the POLYNOMIAL sum-of-laps target**
    (`Σ_{i∈G_v} laps π i ≤ q n` for any polynomial `q`) already gives `Witness.PolyPlans`.
  * `exists_deepest`, `exists_deepest_set` — the deepest-per-fibre set `G` of `SumLapsPoly` is
    canonical and constructible.
  * `sumlaps_le_card_mul_length`, `exists_sumLapsPoly_of_polyPlans` — **COMPLETENESS**: any
    polynomial LENGTH bound gives a polynomial sum-of-laps bound.  Hence

        `Witness.PolyPlans`  ⟺  ∃ q polynomial, T1′(q),

    so the fibre reduction loses nothing, the sum-of-laps currency cannot be weakened further, and
    the LINEAR form `M16Fiber.polyPlans_of_sum_laps` is strictly stronger than necessary.

  COMPUTATION CARRIED OUT WITH THIS FILE'S DEFINITIONS (not machine-checked here; see `README.md`).
  On the certified in-tree shortest plans `EngCert9/10/11/12` (`minLen` 65/80/96/113, each
  machine-checked optimal in the tree) the worst-`v` sum of laps is `6n − 25` = 29/35/41/47, against
  `4n − 16` = 20/24/28/32 for the max lap count (matching the tree's machine-checked `M14Lap` law,
  which validates the pipeline).  But that is ONE plan per size.  Over the WORST shortest plan of the
  engine family (`minLen` by exhaustive BFS over all `2^n` states, `n ≤ 25`) the sum is
  `7n − 30` (n odd) / `7n − 37` (n even) — rate 7.  Consequences: **T1 fails at `c = 4`** (n = 13:
  61 > 52), **at `c = 5`** (n = 17: 89 > 85) and, by extrapolation of the rate, **at `c = 6`**
  (S > 6n from n = 31); so a sum-of-laps proof must use `c ≥ 7`.  This is computation, not Lean.
  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.M16Fiber
import Strips11.M10Cycle

set_option maxHeartbeats 1600000

namespace Strips11
namespace M11Sum

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The variable list of a chain, one step in -/

/-- The `k`-th iterate of `justR` stops before the level. -/
theorem exists_rIter_of_lt {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ}
    (h : k < lev π i) : ∃ x, rIter π k i = some x :=
  Option.ne_none_iff_exists'.mp (lev_min π i h)

/-- The variable written by the `k`-th step of the chain through `i`, with the `none` case made
harmless so that the definition carries no proof term depending on `k < lev π i`. -/
noncomputable def cvar (π : List (Action (Fin n))) (i : Fin π.length) (k : ℕ) : Fin n :=
  Option.elim (rIter π k i) (wvar π i) (fun x => wvar π x)

theorem cvar_eq {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ} {x : Fin π.length}
    (hx : rIter π k i = some x) : cvar π i k = wvar π x := by
  simp only [cvar, hx]
  rfl

/-- `chainVars` written without proof terms. -/
theorem chainVars_eq_ofFn (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => cvar π i k.1) := by
  unfold chainVars
  rw [List.ofFn_inj]
  funext k
  obtain ⟨x, hx⟩ := exists_rIter_of_lt (π := π) (i := i) k.2
  rw [cvar_eq (π := π) (i := i) (k := k.1) hx]
  congr 1
  exact M7Chain.Option.get_eq hx _

/-- **One `justR` step shifts the chain by one.** -/
theorem rIter_succ_shift {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justR π i = some j) (k : ℕ) : rIter π (k + 1) i = rIter π k j := by
  rw [Nat.add_comm, rIter_add, rIter_one, h]
  rfl

/-- **THE CHAIN VARIABLE LIST IS A CONS.** -/
theorem chainVars_succ {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justR π i = some j) : chainVars π i = wvar π i :: chainVars π j := by
  have hlev : lev π i = lev π j + 1 := lev_succ h
  rw [chainVars_eq_ofFn (π := π) (i := i), chainVars_eq_ofFn (π := π) (i := j), hlev,
    List.ofFn_succ]
  congr 1
  rw [List.ofFn_inj]
  funext k
  show cvar π i ((Fin.succ k).1) = cvar π j k.1
  rw [Fin.val_succ]
  obtain ⟨x, hx⟩ := exists_rIter_of_lt (π := π) (i := j) k.2
  have hx' : rIter π (k.1 + 1) i = some x := by rw [rIter_succ_shift h k.1]; exact hx
  rw [cvar_eq (π := π) (i := i) (k := k.1 + 1) hx', cvar_eq (π := π) (i := j) (k := k.1) hx]

/-! ### §2  The recursion for `laps` -/

/-- `dedup` of a cons, in the cardinality form used below. -/
theorem dedup_cons_length (a : Fin n) (l : List (Fin n)) :
    (a :: l).dedup.length = l.dedup.length + (if a ∈ l then 0 else 1) := by
  rw [List.dedup_cons]
  by_cases h : a ∈ l
  · rw [if_pos h, if_pos h]; omega
  · rw [if_neg h, if_neg h]
    simp

/-- **THE RECURSION FOR `laps`.**  One chain step either repeats a variable of the remaining chain
(in which case `laps` drops by one going forward) or introduces a fresh one (in which case it does
not change).  Equivalently `laps π i` counts the positions of the chain through `i` whose variable
recurs further down the chain. -/
theorem laps_succ {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justR π i = some j) :
    laps π i = laps π j + (if wvar π i ∈ chainVars π j then 1 else 0) := by
  have hlev : lev π i = lev π j + 1 := lev_succ h
  have hcv : chainVars π i = wvar π i :: chainVars π j := chainVars_succ h
  have hle : (chainVars π j).dedup.length ≤ lev π j := by
    rw [← chainVars_length]
    exact (List.dedup_sublist _).length_le
  have hd := dedup_cons_length (wvar π i) (chainVars π j)
  simp only [laps]
  rw [hcv, hd, hlev]
  by_cases hh : wvar π i ∈ chainVars π j
  · rw [if_pos hh, if_pos hh]; omega
  · rw [if_neg hh, if_neg hh]; omega

/-- **`laps` is monotone along the chain.** -/
theorem laps_antitone (π : List (Action (Fin n))) :
    ∀ (k : ℕ) {i j : Fin π.length}, rIter π k i = some j → laps π j ≤ laps π i := by
  intro k
  induction k with
  | zero =>
      intro i j h
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      exact le_rfl
  | succ k ih =>
      intro i j h
      rw [rIter_succ] at h
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h
      have h1 := ih ha
      have h2 := laps_succ hja
      by_cases hh : wvar π a ∈ chainVars π j
      · rw [if_pos hh] at h2; omega
      · rw [if_neg hh] at h2; omega

/-- `laps` never exceeds the level. -/
theorem laps_le_lev (π : List (Action (Fin n))) (i : Fin π.length) : laps π i ≤ lev π i := by
  unfold laps
  exact Nat.sub_le _ _

/-- **A chain is lap-free exactly when it is variable-simple.** -/
theorem laps_eq_zero_iff (π : List (Action (Fin n))) (i : Fin π.length) :
    laps π i = 0 ↔ (chainVars π i).Nodup := by
  have hlen : (chainVars π i).length = lev π i := chainVars_length π i
  have hsub : (chainVars π i).dedup.length ≤ (chainVars π i).length :=
    (List.dedup_sublist _).length_le
  constructor
  · intro h
    unfold laps at h
    have h3 : (chainVars π i).dedup.length = (chainVars π i).length := by omega
    have h4 : (chainVars π i).dedup = chainVars π i :=
      List.Sublist.eq_of_length (List.dedup_sublist _) h3
    exact List.dedup_eq_self.mp h4
  · intro h
    unfold laps
    rw [List.dedup_eq_self.mpr h, chainVars_length]
    exact Nat.sub_self _

/-! ### §3  Laps live on `Dep'`-cycles -/

/-- **A repeated variable on one chain lies on a `Dep'`-cycle.**  Two occurrences of the same
variable at different chain levels give a nonempty `justR`-segment from that variable back to
itself, i.e. a transitive `Dep'`-cycle.  This is the quantitative form of
`M10Cycle.eq_of_same_term_of_noCycle`: a variable with no `Dep'`-cycle occurs at most once per
chain, so `laps` (a repeat count) is carried entirely by cyclic variables. -/
theorem transGen_of_chain_repeat {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i j j' : Fin π.length} {k k' : ℕ}
    (hk : rIter π k i = some j) (hk' : rIter π k' i = some j') (hkk : k < k')
    (hvar : wvar π j = wvar π j') :
    Relation.TransGen (SelfRank.Dep' T) (wvar π j) (wvar π j) := by
  have hstep : rIter π (k' - k) j = some j' := by
    have hadd := rIter_add π k (k' - k) i
    rw [show k + (k' - k) = k' by omega, hk, hk'] at hadd
    simpa using hadd.symm
  have hpos : 0 < k' - k := by omega
  have hw := M10Cycle.transGen_of_rIter hval (k' - k) hpos hstep
  rw [← hvar] at hw
  exact hw

/-! ### §4  The sharp fibre bound -/

/-- **THE SHARP FIBRE BOUND.**  The number of writes of `v` is at most the number of `justR`-chains
through `v`, plus the total laps along the deepest `v`-carrying chains.  The tree's
`M16Fiber.wcnt_le_terms_add_sum_laps` has `#terminal steps` in place of `G.card`; the empty `(v,·)`
fibers are what the extra terms paid for, and they contribute nothing. -/
theorem wcnt_le_card_add_sum_laps {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤ G.card + ∑ i ∈ G, laps π i := by
  classical
  set A := Finset.univ.filter (fun i : Fin π.length => wvar π i = v) with hA
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (M7Chain.termOf π) ↑A ↑T := by
    intro i _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π i
  have hgT : ∀ g ∈ G, M7Chain.termOf π g ∈ T := by
    intro g _
    rw [hT]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π g
  have hGT : Set.MapsTo (M7Chain.termOf π) ↑G ↑T := fun g hg => hgT g hg
  have hfib := Finset.card_eq_sum_card_fiberwise (f := M7Chain.termOf π) (s := A) (t := T) hmaps
  have hGfib := Finset.card_eq_sum_card_fiberwise (f := M7Chain.termOf π) (s := G) (t := T) hGT
  have hwc : M2Delta.wcnt π v = A.card := by rw [M7Chain.wcnt_eq_card, hA]
  have hbound : ∀ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      (G.filter (fun g => M7Chain.termOf π g = t)).card
        + ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g := by
    intro t _
    rcases Finset.eq_empty_or_nonempty {a ∈ A | M7Chain.termOf π a = t} with hemp | hne
    · rw [hemp]; simp
    · obtain ⟨a₀, ha₀⟩ := hne
      rw [Finset.mem_filter] at ha₀
      obtain ⟨ha₀A, ha₀t⟩ := ha₀
      have ha₀w : wvar π a₀ = v := by rw [hA] at ha₀A; simpa using ha₀A
      obtain ⟨g, hgG, hgt⟩ := hcover a₀ ha₀w
      obtain ⟨hgw, hgmax⟩ := hmem g hgG
      have hgt' : M7Chain.termOf π g = t := hgt.trans ha₀t
      have hmaxg : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t →
          lev π i ≤ lev π g := by
        intro i hi hti
        exact hgmax i hi (by rw [hti, hgt'])
      have hsharp := M16Fiber.fiber_card_le_laps (π := π) (v := v) (t := t) (i₀ := g)
        ⟨hgw, hgt'⟩ hmaxg
      have hfeq : {a ∈ A | M7Chain.termOf π a = t}
          = Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) := by
        rw [hA]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfeq]
      have hgmem : g ∈ G.filter (fun g => M7Chain.termOf π g = t) := by
        rw [Finset.mem_filter]; exact ⟨hgG, hgt'⟩
      have hle : laps π g ≤ ∑ g' ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g' :=
        Finset.single_le_sum (f := fun g => laps π g) (fun _ _ => Nat.zero_le _) hgmem
      have hcard1 : 1 ≤ (G.filter (fun g => M7Chain.termOf π g = t)).card :=
        Finset.card_pos.mpr ⟨g, hgmem⟩
      omega
  have hsum : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      ∑ t ∈ T, ((G.filter (fun g => M7Chain.termOf π g = t)).card
        + ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g) :=
    Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, ← hGfib] at hsum
  have hcollapse : ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g
      = ∑ g ∈ G, laps π g := by
    have hstep : ∀ t : Fin π.length,
        (∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g)
        = ∑ g ∈ G, if M7Chain.termOf π g = t then laps π g else 0 := by
      intro t
      rw [Finset.sum_filter]
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    rw [Finset.sum_ite_eq T (M7Chain.termOf π g) (fun _ => laps π g)]
    exact if_pos (hgT g hg)
  rw [hcollapse] at hsum
  rw [hwc, hfib]
  exact hsum

/-- **The chain count is at most the number of terminals.**  (Each `g ∈ G` is the deepest element of
its own `(v,·)` fiber, so `termOf` is injective on `G`; the target is a `Finset`.) -/
theorem card_le_terms {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) :
    G.card ≤ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
  classical
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hgT : ∀ g ∈ G, M7Chain.termOf π g ∈ T := by
    intro g _
    rw [hT]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π g
  refine Finset.card_le_card_of_injOn (M7Chain.termOf π) (fun g hg => hgT g hg) ?_
  intro g hg g' hg' heq
  obtain ⟨hgw, hgmax⟩ := hmem g hg
  obtain ⟨hg'w, hg'max⟩ := hmem g' hg'
  have h1 : lev π g' ≤ lev π g := hgmax g' hg'w heq.symm
  have h2 : lev π g ≤ lev π g' := hg'max g hgw heq
  exact M7Chain.eq_of_same_term_lev heq (by omega)

/-- Sanity: the sharp form recovers the tree's fibre bound (`G.card ≤ #terminals`). -/
theorem wcnt_le_terms_add_sum_laps_recovered {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
        + ∑ i ∈ G, laps π i := by
  have h1 := wcnt_le_card_add_sum_laps hmem hcover
  have h2 := card_le_terms (π := π) (v := v) (G := G) hmem
  omega

/-! ### §5  The packaged route with the chain count separated -/

/-- **THE PACKAGED ROUTE, WITH THE CHAIN COUNT AS ITS OWN CONSTANT.**  If the sum of laps over the
deepest `v`-carrying chains is at most `c·n` and the number of chains through `v` is at most `δ·n`,
then the profile obeys `wcnt π v ≤ (c+δ)·n` and `PolyPlans` follows.  `δ = 1` is available
unconditionally (`#chains ≤ #terminals ≤ #written ≤ n`), recovering
`M16Fiber.polyPlans_of_sum_laps`; the split isolates the only place the `+1` of the `(c+1)` constant
comes from. -/
theorem polyPlans_of_sum_laps_chain_count (c δ : ℕ) (hc : 1 ≤ c + δ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          G.card ≤ δ * n ∧ (∑ i ∈ G, laps π i) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (c + δ) hc ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hcard, hsum⟩ := h n hn T hT π hsol hlen v
  have h1 := wcnt_le_card_add_sum_laps (π := π) (v := v) (G := G) hG hcov
  have h3 : (c + δ) * n = c * n + δ * n := by ring
  omega

/-- The tree's route as the `δ = 1` case. -/
theorem polyPlans_of_sum_laps_recovered (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, laps π i) ≤ c * n) :
    Witness.PolyPlans := by
  refine polyPlans_of_sum_laps_chain_count c 1 (by omega) ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  refine ⟨G, hG, hcov, ?_, hsum⟩
  have hjust := M16Fiber.justified_of_shortest hsol hlen
  have h2a := card_terms_le_written π hjust
  have h2b := card_written_le π
  have h2c := card_le_terms (π := π) (v := v) (G := G) hG
  omega


/-! ### §6  The POLYNOMIAL weakening of T1

`T1(c)` (a LINEAR sum-of-laps bound) is stronger than anything `PolyPlans` needs: the fibre
technology turns `Σ_{i∈G_v} laps π i ≤ q n` into `wcnt π v ≤ n + q n`, and a POLYNOMIAL profile
bound already suffices (`FlipProfile.polyPlans_iff_profile`).  So the following target is strictly
weaker than `T1(c)` and still closes the problem. -/

/-- **T1′: the polynomial sum-of-laps target.**  `SumLapsPoly q` is `M16Fiber.polyPlans_of_sum_laps`'s
hypothesis with the linear bound `c·n` replaced by an arbitrary polynomial `q`. -/
def SumLapsPoly (q : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
    ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
      ∃ G : Finset (Fin π.length),
        (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
          M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
        (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
        (∑ i ∈ G, laps π i) ≤ q n

/-- **T1′ SUFFICES.**  A polynomial sum-of-laps bound closes `PolyPlans`.  This is strictly weaker
than `M16Fiber.polyPlans_of_sum_laps` (which asks for a linear `q n = c·n`); the constant `c` is not
needed anywhere, only polynomiality. -/
theorem polyPlans_of_sumLapsPoly (q : ℕ → ℕ) (hq : Witness.IsPoly q)
    (h : SumLapsPoly q) : Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  have hid : Witness.IsPoly (fun m => m) := ⟨1, 1, fun m => by simp⟩
  have htwo : Witness.IsPoly (fun _ => 2) := ⟨2, 0, fun m => by simp⟩
  have hp : Witness.IsPoly (fun m => q m + m + 2) :=
    Witness.IsPoly.add (Witness.IsPoly.add hq hid) htwo
  refine ⟨fun m => q m + m + 2, hp, ?_⟩
  intro n T hsol
  by_cases hn : 2 ≤ n
  · have hprof : ∀ T' : Task (Fin n), M2Delta.NoSelf T' →
        ∀ π' : List (Action (Fin n)), T'.Solves π' → π'.length = Witness.minLen T' →
          ∀ v : Fin n, M2Delta.wcnt π' v ≤ q n + n + 2 := by
      intro T' hT' π' hπ' hlen' v
      obtain ⟨G, hG, hcov, hsum⟩ := h n hn T' hT' π' hπ' hlen' v
      have h1 := wcnt_le_card_add_sum_laps (π := π') (v := v) (G := G) hG hcov
      have hjust := M16Fiber.justified_of_shortest hπ' hlen'
      have hcard := card_le_terms (π := π') (v := v) (G := G) hG
      have h2a := card_terms_le_written π' hjust
      have h2b := card_written_le π'
      omega
    obtain ⟨π, hπ, hlen, hw⟩ :=
      P4nRoute.exists_shortest_profile_of_noSelf_forall hn (fun m => q m + m + 2) hprof T hsol
    exact ⟨π, hπ, hlen, hw⟩
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    have hw : M2Delta.wcnt π v ≤ π.length :=
      List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
    have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
    have hn1 : n ≤ 1 := by omega
    have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
    show M2Delta.wcnt π v ≤ q n + n + 2
    omega

#print axioms polyPlans_of_sumLapsPoly


/-! ### §6b  COMPLETENESS of the sum-of-laps currency

The set `G` occurring in `SumLapsPoly` is canonical (one deepest write per `(v,·)` chain), so it can
be constructed; and since `laps π i ≤ lev π i ≤ π.length`, ANY such set carries at most
`|G| · |π| ≤ |π|²` laps.  Together with `polyPlans_of_sumLapsPoly` this makes the sum-of-laps
currency a COMPLETE reformulation: `PolyPlans` ⟺ some polynomial sum-of-laps bound.  Nothing is
lost in the fibre reduction, so the currency cannot be weakened further; and conversely the LINEAR
form `M16Fiber.polyPlans_of_sum_laps` is strictly stronger than necessary (any polynomial would do). -/

/-- **The deepest write of `v` in each `(v,·)` chain exists.** -/
theorem exists_deepest {π : List (Action (Fin n))} {v : Fin n} {i : Fin π.length}
    (hi : wvar π i = v) :
    ∃ g : Fin π.length, wvar π g = v ∧ M7Chain.termOf π g = M7Chain.termOf π i ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i →
        lev π j ≤ lev π g := by
  classical
  set S := Finset.univ.filter (fun j : Fin π.length =>
    wvar π j = v ∧ M7Chain.termOf π j = M7Chain.termOf π i) with hS
  have hne : S.Nonempty := ⟨i, by simp [hS, hi]⟩
  obtain ⟨g, hgS, hsup⟩ := Finset.exists_mem_eq_sup S hne (lev π)
  have hgS' : wvar π g = v ∧ M7Chain.termOf π g = M7Chain.termOf π i := by
    simpa only [hS, Finset.mem_filter, Finset.mem_univ, true_and] using hgS
  refine ⟨g, hgS'.1, hgS'.2, fun j hj hjt => ?_⟩
  have hjS : j ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjt⟩
  calc lev π j ≤ S.sup (lev π) := Finset.le_sup (f := lev π) hjS
    _ = lev π g := hsup

/-- **The canonical deepest-per-fibre set satisfies the fibre hypotheses.** -/
theorem exists_deepest_set (π : List (Action (Fin n))) (v : Fin n) :
    ∃ G : Finset (Fin π.length),
      (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
        M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
      (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) := by
  classical
  refine ⟨(Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).filter
    (fun i => ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i →
      lev π j ≤ lev π i), ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  · intro i hi
    obtain ⟨g, hg1, hg2, hg3⟩ := exists_deepest (π := π) (v := v) hi
    refine ⟨g, ?_, hg2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hg1, fun j hj hjt => ?_⟩
    exact hg3 j hj (by rw [hjt, hg2])

/-- **A sum of laps is at most `#G · |π|`.**  Unconditional: `laps π i ≤ lev π i ≤ π.length`. -/
theorem sumlaps_le_card_mul_length {π : List (Action (Fin n))} {G : Finset (Fin π.length)} :
    ∑ i ∈ G, laps π i ≤ G.card * π.length := by
  have h1 : ∑ i ∈ G, laps π i ≤ ∑ i ∈ G, π.length := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h2 := laps_le_lev π i
    have h3 := lev_le_length π i
    omega
  have h2 : ∑ _i ∈ G, π.length = G.card * π.length := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [h2] at h1
  exact h1

/-- **COMPLETENESS: a polynomial LENGTH bound gives a polynomial sum-of-laps bound.** -/
theorem exists_sumLapsPoly_of_polyPlans (h : Witness.PolyPlans) :
    ∃ q : ℕ → ℕ, Witness.IsPoly q ∧ SumLapsPoly q := by
  obtain ⟨p, hp, hbnd⟩ := h
  have hp2 : Witness.IsPoly (fun m => p m * p m) := by
    obtain ⟨C, k, hC⟩ := hp
    refine ⟨C * C, 2 * k, fun m => ?_⟩
    have h1 : p m ≤ C * (m + 1) ^ k := hC m
    calc p m * p m ≤ (C * (m + 1) ^ k) * (C * (m + 1) ^ k) := Nat.mul_le_mul h1 h1
      _ = (C * C) * ((m + 1) ^ k * (m + 1) ^ k) := by ring
      _ = (C * C) * (m + 1) ^ (2 * k) := by
          rw [show 2 * k = k + k by omega, pow_add]
  refine ⟨fun m => p m * p m, hp2, ?_⟩
  intro n hn T hT π hsol hπlen v
  obtain ⟨G, hG, hcov⟩ := exists_deepest_set π v
  refine ⟨G, hG, hcov, ?_⟩
  have h1 := sumlaps_le_card_mul_length (π := π) (G := G)
  have hcard : G.card ≤ π.length := by
    have hh := Finset.card_le_univ G
    simpa using hh
  have h2 : π.length ≤ p n := by
    obtain ⟨σ, hσ, hσlen⟩ := hbnd n T ⟨π, hsol⟩
    have h3 := Witness.minLen_le hσ
    omega
  have h3 : G.card * π.length ≤ π.length * π.length := Nat.mul_le_mul_right π.length hcard
  have h4 : π.length * π.length ≤ p n * p n := Nat.mul_le_mul h2 h2
  show ∑ i ∈ G, laps π i ≤ p n * p n
  omega

#print axioms exists_deepest
#print axioms exists_deepest_set
#print axioms sumlaps_le_card_mul_length
#print axioms exists_sumLapsPoly_of_polyPlans

/-! ### §7  The audit -/

#check @chainVars_succ
#check @laps_succ
#check @laps_antitone
#check @laps_eq_zero_iff
#check @transGen_of_chain_repeat
#check @wcnt_le_card_add_sum_laps
#check @card_le_terms
#check @polyPlans_of_sum_laps_chain_count
#check @polyPlans_of_sum_laps_recovered
#check @SumLapsPoly
#check @polyPlans_of_sumLapsPoly
#check @exists_deepest_set
#check @exists_sumLapsPoly_of_polyPlans

#print axioms exists_rIter_of_lt
#print axioms cvar_eq
#print axioms chainVars_eq_ofFn
#print axioms rIter_succ_shift
#print axioms dedup_cons_length
#print axioms chainVars_succ
#print axioms laps_succ
#print axioms laps_antitone
#print axioms laps_le_lev
#print axioms laps_eq_zero_iff
#print axioms transGen_of_chain_repeat
#print axioms wcnt_le_card_add_sum_laps
#print axioms card_le_terms
#print axioms wcnt_le_terms_add_sum_laps_recovered
#print axioms polyPlans_of_sum_laps_chain_count
#print axioms polyPlans_of_sum_laps_recovered

end M11Sum
end Strips11
