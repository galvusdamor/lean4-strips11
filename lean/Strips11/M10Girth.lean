/-
  **WHAT THE LENGTH OF A `Dep'`-CYCLE CAN AND CANNOT DO** (swarm `smwf8s5kq`, member m10,
  direction 5: "the Dep'-cycle analysis of the hard case" of the profile / depth target.)

  CONTEXT.  HANDOFF §48 addenda 327-334: the profile target is `wcnt π v ≤ c·n` on shortest plans of
  `NoSelf` tasks; the constant-LAP route is dead; and `M10Cycle.wcnt_le_n_of_noCycle` proves the
  constant `c = 1` on every variable that lies on NO `Dep'`-cycle.  So "the whole difficulty is the
  cyclic case", and the natural next question of direction 5 is:

      does `wcnt π v ≤ c · (length of a Dep'-cycle through v) + O(1)` hold?

  This file answers it in two halves.  Both are axiom-clean.

  ## Part I (NEGATIVE, every `n`).  The length of the cycle is NOT the parameter.

  On the engine family `M10Engine.engTask L` (`n = 5 + L`, from `EngineFamily.lean`) the
  profile-carrying hub cell `4`

  * lies on a `DepV`-cycle of length exactly **2** (`4 → 1 → 4`) at EVERY `L`
    (`min_cycle_length_is_two`), and
  * has its whole `DepV`-strongly-connected component inside the 5-cell hub: there is **no** `DepV`
    edge from a track cell to a hub cell at any `L` (`depV_track_to_hub_false`), so every vertex of
    every `DepV`-cycle through cell `4` is a hub cell (`cycle_vertex_is_hub`) and the cycle vertices
    number at most **5** (`cycle_vertex_card_le_five`), uniformly in `L`; and indeed the dependency
    relation AMONG the hub cells is exactly the one induced by the fixed list `hubList` and does not
    depend on `L` at all (`depV_hub_hub_iff`), so the whole `DepV`-structure visible from cell `4`,
    cycles and all, is the SAME at every `L`;
  * and is nevertheless written `≥ 7 + 8⌊L/2⌋` times by EVERY solving plan (`M8Gate.eng_writes_ge`),
    which is `Θ(n)`.

  Hence for every pair of constants `(c, K)` both `wcnt π 4 ≤ c·2 + K` and `wcnt π 4 ≤ c·5 + K` are
  FALSE for large `L`: `no_constant_cycle_length_profile_bound`,
  `no_constant_scc_size_profile_bound`.  The engine's hub is a CLOSED sub-automaton — the pumping of
  the cycle is driven entirely by the hub's *guard* structure, which is invisible to the dependency
  graph.  This is LITERATURE-C4 §4 (Domshlak 2002: a linear radius is compatible with an exponential
  diameter) specialised to this project: **a `Dep'`-cycle argument cannot see the parameter that
  actually pumps the profile.**  Direction 5 must therefore be retargeted: the cycle length can only
  ever appear as a *denominator* (Part II), never as a bound.

  ## Part II (POSITIVE).  Where the cycle length DOES enter: in the denominator.

  A chain never writes the same variable twice in a row (`justR_wvar_ne`), so along one justification
  chain the occurrences of `v` are at levels at least 2 apart.  Hence

      count_chainVars_le_half :  #occurrences of v on the chain through i ≤ (lev π i + 1) / 2

  (with `g` in place of `2` if every `Dep'`-cycle through `v` has length `≥ g`; the general girth form
  is not formalised here, the case `g = 2` being the one that covers the engines).  With the fibre
  technology of `M16Fiber` this gives the SHARPENED FIBRE BOUND

      fiber_card_le_half_lev :  #(v,terminal)-fibre ≤ (lev π i₀ + 1) / 2 ,

  to be combined with `M16Fiber.fiber_card_le_laps` (`≤ 1 + laps`).  The minimum of the two is what
  the batching consumes:

      wcnt_le_terms_add_sum_min :
          wcnt π v ≤ #terminals + Σ_{i ∈ G} min (laps π i) ((lev π i + 1)/2)

  a STRICT improvement of `M16Fiber.wcnt_le_terms_add_sum_laps` (currency `Σ laps`), and therefore
  `polyPlans_of_sum_min` strictly improves `M16Fiber.polyPlans_of_sum_laps` — the record's standing
  best target (addendum 333).  `sum_min_le_sum_laps` records that the old hypothesis implies the new
  one.

  `half_bound_sharp` shows the new currency is not improvable by this method: on the record's `n = 6`
  engine champion (`M16Lap.plan`, a machine-checked SHORTEST plan of the `NoSelf` task `M16Lap.T6`,
  chain `[4,1,4,2,4,1,4]`, `lev = 7`, `laps = 4`) the new bound is ATTAINED (`(7+1)/2 = 4`
  occurrences of `4`) while the old one gives `1 + laps = 5`.

  ## COMPUTATION (not proved here: member computation, `.scratch/fam.py`)

  On the certified engine family (reconstructed and validated against `EngCert10/11/12`: action and
  goal sets match exactly), with `G` = the deepest `(v,·)`-write of each fibre and `v` the champion
  cell `4`, exact BFS-shortest plans at every `n = 6..20` give the two parity-free laws

      SUM_{i∈G} laps π i                     = 6n - 25    (ratio -> 6)
      SUM_{i∈G} min (laps π i) ((lev π i+1)/2) = 4n - 15    (ratio -> 4)

  with `SumLaps` = 11,17,23,29,35,41,47,53,59,65,71,77,83,89,95 and
  `SumMin` = 9,13,17,21,25,29,33,37,41,45,49,53,57,61,65 at `n = 6..20`.  So (i) in the record's
  currency `c = 6` has only `25` units of slack on this family and `c = 4` is already FALSE there from
  `n = 13` (`6n-25 > 4n`), while (ii) the min currency of Part II is a factor `1.5` smaller and pins the
  target at `c = 4`, i.e. `Sigma min <= 4n` gives `PolyPlans` at `5n` via `polyPlans_of_sum_min 4`.
  Randomised worst-plan search (random tie-breaking in BFS, 12-60 plans per size) lifts `SumLaps` to
  67/93/100 at `n = 14/19/20` but leaves `SumMin` stable (`<= 3.45n`); the dominant fibre at `n = 14`
  is `#w = 22`, `lev = 43`, `laps = 40`, `min = 22 = (43+1)/2` with chain `[4,1,4,2,4,1,4,2,…]`, i.e.
  the `(lev+1)/2` bound is TIGHT on the extremal family.

  Axioms: `propext`, `Classical.choice`, `Quot.sound` for every declaration (printed at the end).
  No `sorry`, no `native_decide`; `decide` is used only on concrete finite objects (membership in the
  explicit hub list of the engine, `4 ≠ 1` in `Fin 5`, and the `Fin 6` chain of `M16Lap`).
-/
import Strips11.M16Fiber
import Strips11.M8Gate
import Strips11.M16Lap

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Strips11
namespace M10Girth

open Strips11.Justify M10Engine

attribute [local instance] Classical.propDecidable

variable {n : ℕ}
variable {L : ℕ}




/-! ## Part II.1  Consecutive chain steps write different variables -/

/-- **Adjacent chain entries differ.**  If `x` and `y` are consecutive elements of the chain through
`i`, their variables differ (`justR_wvar_ne`). -/
theorem wvar_rIter_succ_ne {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ}
    (hk : k + 1 < lev π i) {x y : Fin π.length}
    (hx : rIter π k i = some x) (hy : rIter π (k + 1) i = some y) : wvar π y ≠ wvar π x := by
  have h2 : rIter π (k + 1) i = justR π x := by rw [rIter_succ, hx]; rfl
  rw [h2] at hy
  exact justR_wvar_ne hy

/-! ## Part II.2  A set of pairwise non-adjacent indices has at most half the room -/

/-- **Halving is injective on a set with no two adjacent elements.**  A subset of `Fin m` in which
no two elements are consecutive has at most `(m+1)/2` elements: `k ↦ k/2` is injective there. -/
theorem card_le_half_of_no_adjacent {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m → α)
    (hadj : ∀ (k : Fin m) (hk : k.1 + 1 < m), f k ≠ f ⟨k.1 + 1, hk⟩) (a : α) :
    (Finset.univ.filter (fun k : Fin m => f k = a)).card ≤ (m + 1) / 2 := by
  classical
  set S := Finset.univ.filter (fun k : Fin m => f k = a) with hS
  have hkey : ∀ k ∈ S, ∀ k' ∈ S, k.1 / 2 = k'.1 / 2 → k = k' := by
    intro k hk k' hk' heq
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    by_contra hne
    have hdiff : k'.1 = k.1 + 1 ∨ k.1 = k'.1 + 1 := by
      have h1 : k.1 ≠ k'.1 := fun h => hne (Fin.ext h)
      omega
    rcases hdiff with h | h
    · have hidx : k' = ⟨k.1 + 1, by omega⟩ := Fin.ext h
      have hcontra : f k = f ⟨k.1 + 1, by omega⟩ := by
        rw [hidx] at hk'
        exact hk.trans hk'.symm
      exact absurd hcontra (hadj k (by omega))
    · have hidx : k = ⟨k'.1 + 1, by omega⟩ := Fin.ext h
      have hcontra : f k' = f ⟨k'.1 + 1, by omega⟩ := by
        rw [hidx] at hk
        exact hk'.trans hk.symm
      exact absurd hcontra (hadj k' (by omega))
  have hmaps : Set.MapsTo (fun k : Fin m => k.1 / 2) ↑S ↑(Finset.range ((m + 1) / 2)) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio]
    have hkm : k.1 < m := k.2
    omega
  have hinj : Set.InjOn (fun k : Fin m => k.1 / 2) ↑S := by
    intro k hk k' hk' heq
    exact hkey k (by simpa using hk) k' (by simpa using hk') heq
  have h1 := Finset.card_le_card_of_injOn (fun k : Fin m => k.1 / 2) hmaps hinj
  simpa using h1

/-- **A variable occurs at most `(lev+1)/2` times on a chain.**  Occurrences are at levels at least
two apart (`wvar_rIter_succ_ne`), and there are `lev π i` levels. -/
theorem count_chainVars_le_half (π : List (Action (Fin n))) (i : Fin π.length) (v : Fin n) :
    (chainVars π i).count v ≤ (lev π i + 1) / 2 := by
  rw [chainVars, M7Chain.count_ofFn_eq_card]
  refine card_le_half_of_no_adjacent _ (fun k hk => ?_) v
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (lev_min π i k.2)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (lev_min π i hk)
  have e1 : (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2)) = x :=
    M7Chain.Option.get_eq hx _
  have e2 : (rIter π (k.1 + 1) i).get
      (Option.isSome_iff_ne_none.mpr (lev_min π i hk)) = y := M7Chain.Option.get_eq hy _
  rw [e1, e2]
  exact Ne.symm (wvar_rIter_succ_ne hk hx hy)

/-! ## Part II.3  The combinatorial bound is sharp: the alternating word -/

/-- The alternating word `0 1 0 1 …` of length `m` on two letters. -/
def alt : ℕ → List (Fin 2)
  | 0 => []
  | 1 => [0]
  | (m + 2) => 0 :: 1 :: alt m

theorem alt_length : ∀ m : ℕ, (alt m).length = m
  | 0 => rfl
  | 1 => rfl
  | (m + 2) => by rw [alt, List.length_cons, List.length_cons, alt_length m]

/-- **Sharpness of the combinatorial bound**: the alternating word of length `2m+1` has exactly
`m+1 = ((2m+1)+1)/2` occurrences of `0` and no two adjacent letters are equal, so the bound
`(lev+1)/2` cannot be improved from adjacency alone. -/
theorem alt_count : ∀ m : ℕ, (alt (2 * m + 1)).count 0 = m + 1
  | 0 => rfl
  | (m + 1) => by
      have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h, alt, List.count_cons, List.count_cons, alt_count m]
      simp

/-! ## Part II.4  The sharpened fibre bound and the profile bound -/

/-- **SHARPENED FIBRE BOUND**: a `(v, terminal)` fibre has at most `(lev+1)/2` elements, where `i₀`
is the deepest step of the fibre.  (Compare `M16Fiber.fiber_card_le_laps`: `≤ 1 + laps`.) -/
theorem fiber_card_le_half_lev {π : List (Action (Fin n))} {v : Fin n} {t : Fin π.length}
    {i₀ : Fin π.length}
    (hi₀pair : wvar π i₀ = v ∧ M7Chain.termOf π i₀ = t)
    (hmax : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t → lev π i ≤ lev π i₀) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t)).card
      ≤ (lev π i₀ + 1) / 2 := by
  classical
  set F := Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t)
    with hF
  rcases Finset.eq_empty_or_nonempty F with hemp | hne
  · rw [hemp]; simp
  have hmaxF : ∀ i ∈ F, lev π i ≤ lev π i₀ := by
    intro i hi
    have h := hi; rw [hF] at h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact hmax i h.1 h.2
  set S := Finset.univ.filter (fun k : Fin (lev π i₀) =>
    wvar π ((rIter π k.1 i₀).get (Option.isSome_iff_ne_none.mpr (lev_min π i₀ k.2))) = v) with hS
  have hcard : F.card ≤ S.card := by
    have hinj : Set.InjOn (fun i : Fin π.length => lev π i₀ - lev π i) ↑F := by
      intro i hi i' hi' heq
      have hiF : i ∈ F := by simpa using hi
      have hi'F : i' ∈ F := by simpa using hi'
      have hl : lev π i ≤ lev π i₀ := hmaxF i hiF
      have hl' : lev π i' ≤ lev π i₀ := hmaxF i' hi'F
      have hpair : wvar π i = v ∧ M7Chain.termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hpair' : wvar π i' = v ∧ M7Chain.termOf π i' = t := by
        have h := hi'F; rw [hF] at h; simpa using h
      have heq' : lev π i₀ - lev π i = lev π i₀ - lev π i' := heq
      have hleveq : lev π i = lev π i' := by omega
      exact M7Chain.eq_of_same_term_lev (hpair.2.trans hpair'.2.symm) hleveq
    have hmaps : Set.MapsTo (fun i : Fin π.length => lev π i₀ - lev π i) ↑F
        ↑(S.image (fun k : Fin (lev π i₀) => k.1)) := by
      intro i hi
      have hiF : i ∈ F := by simpa using hi
      have hl : lev π i ≤ lev π i₀ := hmaxF i hiF
      have hpair : wvar π i = v ∧ M7Chain.termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hlt : lev π i₀ - lev π i < lev π i₀ := by have := lev_pos π i; omega
      refine Finset.mem_image.mpr ⟨⟨lev π i₀ - lev π i, hlt⟩, ?_, rfl⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      have hri : rIter π (lev π i₀ - lev π i) i₀ = some i :=
        M7Chain.rIter_self_of_le (hpair.2.trans hi₀pair.2.symm) hl
      show wvar π ((rIter π (lev π i₀ - lev π i) i₀).get _) = v
      rw [M7Chain.Option.get_eq hri]
      exact hpair.1
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_image_of_injective _ (fun a b h => Fin.ext h)] at h1
  have hScard : S.card = (chainVars π i₀).count v := by
    rw [hS, ← M7Chain.count_ofFn_eq_card (fun k : Fin (lev π i₀) =>
      wvar π ((rIter π k.1 i₀).get (Option.isSome_iff_ne_none.mpr (lev_min π i₀ k.2)))) v]
    rfl
  have hfin : (chainVars π i₀).count v ≤ (lev π i₀ + 1) / 2 := count_chainVars_le_half π i₀ v
  omega

/-- **THE PROFILE BOUND IN THE MINIMUM CURRENCY.**  `wcnt π v` is at most the number of chains plus
the SUM, over the deepest `(v,·)`-chain of each fibre, of `min (laps) ((lev+1)/2)`.  This is a
strict improvement of `M16Fiber.wcnt_le_terms_add_sum_laps`, whose summand is `laps` throughout. -/
theorem wcnt_le_terms_add_sum_min {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
        + ∑ i ∈ G, min (laps π i) ((lev π i + 1) / 2) := by
  classical
  set A := Finset.univ.filter (fun i : Fin π.length => wvar π i = v) with hA
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (M7Chain.termOf π) ↑A ↑T := by
    intro i _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π i
  have hfib := Finset.card_eq_sum_card_fiberwise (f := M7Chain.termOf π) (s := A) (t := T) hmaps
  have hwc : M2Delta.wcnt π v = A.card := by rw [M7Chain.wcnt_eq_card, hA]
  rw [hwc, hfib]
  have hbound : ∀ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      1 + ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t),
        min (laps π g) ((lev π g + 1) / 2) := by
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
      have hfeq : {a ∈ A | M7Chain.termOf π a = t}
          = Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) := by
        rw [hA]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfeq]
      have hlaps := M16Fiber.fiber_card_le_laps (π := π) (v := v) (t := t) (i₀ := g)
        ⟨hgw, hgt'⟩ hmaxg
      have hhalf := fiber_card_le_half_lev (π := π) (v := v) (t := t) (i₀ := g)
        ⟨hgw, hgt'⟩ hmaxg
      have hgmem : g ∈ G.filter (fun g => M7Chain.termOf π g = t) := by
        rw [Finset.mem_filter]; exact ⟨hgG, hgt'⟩
      have hle : min (laps π g) ((lev π g + 1) / 2) ≤
          ∑ g' ∈ G.filter (fun g => M7Chain.termOf π g = t),
            min (laps π g') ((lev π g' + 1) / 2) :=
        Finset.single_le_sum (f := fun g => min (laps π g) ((lev π g + 1) / 2))
          (fun _ _ => Nat.zero_le _) hgmem
      have hmin1 : min (laps π g) ((lev π g + 1) / 2) ≤ laps π g := min_le_left _ _
      have hmin2 : min (laps π g) ((lev π g + 1) / 2) ≤ (lev π g + 1) / 2 := min_le_right _ _
      omega
  have hsum : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      T.card + ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t),
        min (laps π g) ((lev π g + 1) / 2) := by
    have h1 : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card
        ≤ ∑ t ∈ T, (1 + ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t),
            min (laps π g) ((lev π g + 1) / 2)) :=
      Finset.sum_le_sum hbound
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  have hcollapse : ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t),
        min (laps π g) ((lev π g + 1) / 2)
      = ∑ g ∈ G, min (laps π g) ((lev π g + 1) / 2) := by
    have hstep : ∀ t : Fin π.length,
        (∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), min (laps π g) ((lev π g + 1) / 2))
        = ∑ g ∈ G, if M7Chain.termOf π g = t then min (laps π g) ((lev π g + 1) / 2) else 0 := by
      intro t
      rw [Finset.sum_filter]
    have hgT : ∀ g ∈ G, M7Chain.termOf π g ∈ T := by
      intro g _
      rw [hT]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact M7Chain.termOf_isTerm π g
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    rw [Finset.sum_ite_eq T (M7Chain.termOf π g)
      (fun _ => min (laps π g) ((lev π g + 1) / 2))]
    exact if_pos (hgT g hg)
  rw [hcollapse] at hsum
  omega

/-- **THE IMPROVED ROUTE TO `PolyPlans`.**  A bound `c·n` on the SUM of
`min (laps) ((lev+1)/2)` over the deepest `(v,·)`-chains gives `wcnt ≤ (c+1)·n`, hence `PolyPlans`.
Since `min (laps) ((lev+1)/2) ≤ laps`, this strictly weakens the hypothesis of
`M16Fiber.polyPlans_of_sum_laps` (addendum 333, the record's best target). -/
theorem polyPlans_of_sum_min (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, min (laps π i) ((lev π i + 1) / 2)) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  have h1 := wcnt_le_terms_add_sum_min (π := π) (v := v) (G := G) hG hcov
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    have h2a := card_terms_le_written π (M16Fiber.justified_of_shortest hsol hlen)
    have h2b := card_written_le π
    omega
  have h3 : (c + 1) * n = n + c * n := by ring
  omega

/-- The summand `min (laps) ((lev+1)/2)` never exceeds `laps`, so the hypothesis of
`polyPlans_of_sum_min` is implied by the hypothesis of `M16Fiber.polyPlans_of_sum_laps`. -/
theorem sum_min_le_sum_laps {π : List (Action (Fin n))} (G : Finset (Fin π.length)) :
    (∑ i ∈ G, min (laps π i) ((lev π i + 1) / 2)) ≤ ∑ i ∈ G, laps π i :=
  Finset.sum_le_sum (fun i _ => min_le_left _ _)

/-! ## Part II.5  Sharpness on the record's `n = 6` engine champion -/

/-- **The new currency is ATTAINED and the old one is not.**  On `M16Lap`'s machine-checked shortest
plan (`M16Lap.plan_shortest`) of the `NoSelf` task `T6` (chain through step `0` equal to
`[4,1,4,2,4,1,4]`, `lev = 7`, `laps = 4`), the number of occurrences of variable `4` on the chain is
`4 = (7+1)/2` — `count_chainVars_le_half` is exact here — whereas `M7Chain.count_chainVars_le_laps`
gives `1 + laps = 5`.  So `(lev+1)/2` is a genuine improvement, not a weakening. -/
theorem half_bound_sharp :
    (chainVars M16Lap.plan M16Lap.i0).count (4 : Fin 6) = (lev M16Lap.plan M16Lap.i0 + 1) / 2 ∧
      1 + laps M16Lap.plan M16Lap.i0 = 5 := by
  rw [M16Lap.chainVars_plan, M16Lap.lev_0, M16Lap.laps_exact]
  exact ⟨by decide, by norm_num⟩





/-! ## I.1  The non-self dependency relation, for an arbitrary variable type -/

/-- **The non-self dependency relation** `u → v` of a task on an arbitrary variable type: some action
reads `u` and writes `v`, and the two variables differ.  For tasks on `Fin n` this is exactly
`SelfRank.Dep'` (`depV_iff_dep'`). -/
def DepV {V : Type*} (T : Task V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ a ∈ T.acts, a.pre.var = u ∧ a.eff.var = v

/-- `DepV` is `SelfRank.Dep'` on a `Fin n` task. -/
theorem depV_iff_dep' {n : ℕ} (T : Task (Fin n)) {u v : Fin n} :
    DepV T u v ↔ SelfRank.Dep' T u v := Iff.rfl

/-! ## I.2  No action of the engine reads a track cell and writes a hub cell -/

/-- **The shape of every action of the engine**: a hub action (hub to hub), one of the two emitters
(hub to track), or a track action (track to track). -/
theorem acts_cases {a : Action (V L)} (hL : 0 < L) (ha : a ∈ (engTask L hL).acts) :
    (∃ p ∈ hubList, a = hAct p) ∨ a = emitP hL ∨ a = emitM hL ∨
      (∃ (i j : Fin L) (b c : Bool), a = tAct i b j c) := by
  have hmem : a ∈ (hubList.map (fun p => hAct p) ++ [emitP hL, emitM hL]) ∨ a ∈ trackActs := by
    have h := ha
    simp only [engTask, List.mem_toFinset] at h
    rw [List.mem_append] at h
    exact h
  rcases hmem with h1 | h3
  · rw [List.mem_append] at h1
    rcases h1 with h1' | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1'
      exact Or.inl ⟨p, hp, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [trackActs, List.mem_flatMap] at h3
    obtain ⟨k, -, hak⟩ := h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hak
    rcases hak with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))

/-- **THE KEY STRUCTURAL FACT (1).**  Every action of `engTask L` whose precondition variable is a
track cell writes a track cell.  (The hub actions read and write hub cells; the two emitters read a
hub cell and write a track cell; the track actions read and write track cells.) -/
theorem acts_pre_track {a : Action (V L)} (hL : 0 < L) (ha : a ∈ (engTask L hL).acts)
    {i : Fin L} (hpre : a.pre.var = Sum.inr i) : ∃ j : Fin L, a.eff.var = Sum.inr j := by
  rcases acts_cases hL ha with ⟨p, -, rfl⟩ | rfl | rfl | ⟨i', j, b, c, rfl⟩
  · exact absurd hpre (by simp [hAct, hb])
  · exact absurd hpre (by simp [emitP, htAct, hb])
  · exact absurd hpre (by simp [emitM, htAct, hb])
  · exact ⟨j, rfl⟩

/-- **THE KEY STRUCTURAL FACT (2): the dependency relation among the hub cells does not depend on
`L`.**  `DepV (inl i) (inl j)` holds exactly when `hubList` (the fixed 12-element hub automaton)
contains an action reading `i` and writing `j`.  So the whole `DepV`-structure visible from the
profile-carrying hub cell `4` — including its strongly connected component and every cycle through
it — is the SAME at every `L`, while `M8Gate.eng_writes_ge` makes its write count grow like `4n`. -/
theorem depV_hub_hub_iff (hL : 0 < L) (i j : Fin 5) :
    DepV (engTask L hL) (Sum.inl i) (Sum.inl j) ↔
      (i ≠ j ∧ ∃ p ∈ hubList, p.pi = i ∧ p.ei = j) := by
  constructor
  · rintro ⟨hne, a, ha, hpre, heff⟩
    rcases acts_cases hL ha with ⟨p, hp, rfl⟩ | rfl | rfl | ⟨i', j', b, c, rfl⟩
    · exact ⟨fun h => hne (by rw [h]), p, hp, by simpa [hAct, hb] using hpre,
        by simpa [hAct, hb] using heff⟩
    · exact absurd heff (by simp [emitP, htAct, tb])
    · exact absurd heff (by simp [emitM, htAct, tb])
    · exact absurd hpre (by simp [tAct, tb])
  · rintro ⟨hne, p, hp, rfl, rfl⟩
    exact ⟨fun h => hne (Sum.inl.inj h), hAct p, mem_acts_hub (L := L) hL hp, rfl, rfl⟩

/-- **There is no `DepV` edge from a track cell to a hub cell**, at any `L`. -/
theorem depV_track_to_hub_false (hL : 0 < L) {i : Fin L} {j : Fin 5} :
    ¬ DepV (engTask L hL) (Sum.inr i) (Sum.inl j) := by
  rintro ⟨-, a, ha, hpre, heff⟩
  obtain ⟨j', hj'⟩ := acts_pre_track hL ha hpre
  rw [hj'] at heff
  exact Sum.inr_ne_inl heff

/-- **A `DepV` walk starting at a track cell stays on the track.** -/
theorem transGen_track (hL : 0 < L) {u v : V L} {i : Fin L} (hu : u = Sum.inr i)
    (h : Relation.TransGen (DepV (engTask L hL)) u v) : ∃ j : Fin L, v = Sum.inr j := by
  induction h with
  | single hstep =>
      obtain ⟨-, a, ha, hpre, heff⟩ := hstep
      obtain ⟨j, hj⟩ := acts_pre_track hL ha (by rw [hpre, hu])
      exact ⟨j, by rw [← heff]; exact hj⟩
  | tail _ hstep ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨-, a, ha, hpre, heff⟩ := hstep
      obtain ⟨j', hj'⟩ := acts_pre_track hL ha (by rw [hpre, hj])
      exact ⟨j', by rw [← heff]; exact hj'⟩

/-- **Every vertex of a `DepV`-cycle through a hub cell is a hub cell.**  So the strongly connected
component of any hub cell of the engine is contained in the 5-cell hub, at EVERY `L`. -/
theorem cycle_vertex_is_hub (hL : 0 < L) {u : V L}
    (h1 : Relation.TransGen (DepV (engTask L hL)) (Sum.inl (4 : Fin 5)) u)
    (h2 : Relation.TransGen (DepV (engTask L hL)) u (Sum.inl (4 : Fin 5))) :
    ∃ j : Fin 5, u = Sum.inl j := by
  rcases u with i | i
  · exact ⟨i, rfl⟩
  · obtain ⟨j, hj⟩ := transGen_track hL rfl h2
    exact absurd hj Sum.inl_ne_inr

/-- **The cycle vertices through hub cell `4` number at most five**, uniformly in `L`. -/
theorem cycle_vertex_card_le_five (hL : 0 < L) :
    (Finset.univ.filter (fun u : V L =>
      Relation.TransGen (DepV (engTask L hL)) (Sum.inl (4 : Fin 5)) u ∧
      Relation.TransGen (DepV (engTask L hL)) u (Sum.inl (4 : Fin 5)))).card ≤ 5 := by
  classical
  set S := Finset.univ.filter (fun u : V L =>
    Relation.TransGen (DepV (engTask L hL)) (Sum.inl (4 : Fin 5)) u ∧
    Relation.TransGen (DepV (engTask L hL)) u (Sum.inl (4 : Fin 5))) with hS
  have hsub : S ⊆ Finset.univ.image (fun j : Fin 5 => (Sum.inl j : V L)) := by
    intro u hu
    rw [hS, Finset.mem_filter] at hu
    obtain ⟨j, rfl⟩ := cycle_vertex_is_hub hL hu.2.1 hu.2.2
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
  have h1 : S.card ≤ (Finset.univ.image (fun j : Fin 5 => (Sum.inl j : V L))).card :=
    Finset.card_le_card hsub
  have h2 : (Finset.univ.image (fun j : Fin 5 => (Sum.inl j : V L))).card = 5 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj h)]
    simp
  omega

/-! ## I.3  The cycle through the profile-carrying cell has length exactly two -/

/-- **A `DepV`-cycle of length 2 through the profile-carrying cell `4`**, at every `L`:
`4 → 1 → 4` (the hub actions `(4,⊤) ↦ (1,⊤)` and `(1,⊤) ↦ (4,⊤)`). -/
theorem depV_two_cycle (hL : 0 < L) :
    DepV (engTask L hL) (Sum.inl (4 : Fin 5)) (Sum.inl (1 : Fin 5)) ∧
      DepV (engTask L hL) (Sum.inl (1 : Fin 5)) (Sum.inl (4 : Fin 5)) := by
  constructor
  · refine ⟨by simp, hAct ⟨4, true, 1, true⟩, mem_acts_hub (L := L) hL (by decide), rfl, rfl⟩
  · refine ⟨by simp, hAct ⟨1, true, 4, true⟩, mem_acts_hub (L := L) hL (by decide), rfl, rfl⟩

/-- Since `DepV` is irreflexive by construction, a `DepV`-cycle has length at least `2`; together
with `depV_two_cycle` this pins the SHORTEST `DepV`-cycle through cell `4` at EXACTLY `2`, for
every `L`. -/
theorem min_cycle_length_is_two (hL : 0 < L) :
    DepV (engTask L hL) (Sum.inl (4 : Fin 5)) (Sum.inl (1 : Fin 5)) ∧
      DepV (engTask L hL) (Sum.inl (1 : Fin 5)) (Sum.inl (4 : Fin 5)) ∧
      ¬ DepV (engTask L hL) (Sum.inl (4 : Fin 5)) (Sum.inl (4 : Fin 5)) :=
  ⟨(depV_two_cycle hL).1, (depV_two_cycle hL).2, fun h => h.1 rfl⟩

/-! ## I.4  The punchline: the profile is unbounded while the cycle does not change -/

/-- **NO CONSTANT BOUND IN TERMS OF THE MINIMAL CYCLE LENGTH.**  The shortest `DepV`-cycle through
the profile-carrying cell `4` has length `2` at every `L` (`min_cycle_length_is_two`), yet every
solving plan writes cell `4` at least `7 + 8⌊L/2⌋` times (`M8Gate.eng_writes_ge`).  Hence for every
pair of constants `(c, K)` the bound `wcnt π 4 ≤ c·2 + K` fails for large `L`: a bound whose only
variable parameter is the length of a `DepV`-cycle is IMPOSSIBLE. -/
theorem no_constant_cycle_length_profile_bound (c K : ℕ) :
    ¬ (∀ (L : ℕ) (hL : 0 < L) (π : List (Action (V L))),
        (engTask L hL).Solves π → M8Gate.wcntE π (Sum.inl (4 : Fin 5)) ≤ c * 2 + K) := by
  intro h
  have hLpos : 0 < 2 * (c * 2 + K + 2) := by omega
  have h1 := h (2 * (c * 2 + K + 2)) hLpos (plan hLpos) (engine_solves hLpos)
  have h2 := M8Gate.eng_writes_ge hLpos (plan hLpos) (engine_solves hLpos)
  have h3 : (2 * (c * 2 + K + 2)) / 2 = c * 2 + K + 2 := by omega
  rw [h3] at h2
  omega

/-- **The same refutation for the size of the strongly connected component**: the component of cell
`4` has at most `5` vertices at every `L` (`cycle_vertex_card_le_five`), so `wcnt ≤ c·5 + K` fails
too. -/
theorem no_constant_scc_size_profile_bound (c K : ℕ) :
    ¬ (∀ (L : ℕ) (hL : 0 < L) (π : List (Action (V L))),
        (engTask L hL).Solves π → M8Gate.wcntE π (Sum.inl (4 : Fin 5)) ≤ c * 5 + K) := by
  intro h
  have hLpos : 0 < 2 * (c * 5 + K + 2) := by omega
  have h1 := h (2 * (c * 5 + K + 2)) hLpos (plan hLpos) (engine_solves hLpos)
  have h2 := M8Gate.eng_writes_ge hLpos (plan hLpos) (engine_solves hLpos)
  have h3 : (2 * (c * 5 + K + 2)) / 2 = c * 5 + K + 2 := by omega
  rw [h3] at h2
  omega


/-! ## Axiom audit -/

#print axioms Strips11.M10Girth.wvar_rIter_succ_ne
#print axioms Strips11.M10Girth.card_le_half_of_no_adjacent
#print axioms Strips11.M10Girth.count_chainVars_le_half
#print axioms Strips11.M10Girth.alt_length
#print axioms Strips11.M10Girth.alt_count
#print axioms Strips11.M10Girth.fiber_card_le_half_lev
#print axioms Strips11.M10Girth.wcnt_le_terms_add_sum_min
#print axioms Strips11.M10Girth.polyPlans_of_sum_min
#print axioms Strips11.M10Girth.sum_min_le_sum_laps
#print axioms Strips11.M10Girth.half_bound_sharp
#print axioms Strips11.M10Girth.depV_iff_dep'
#print axioms Strips11.M10Girth.acts_pre_track
#print axioms Strips11.M10Girth.acts_cases
#print axioms Strips11.M10Girth.depV_hub_hub_iff
#print axioms Strips11.M10Girth.depV_track_to_hub_false
#print axioms Strips11.M10Girth.transGen_track
#print axioms Strips11.M10Girth.cycle_vertex_is_hub
#print axioms Strips11.M10Girth.cycle_vertex_card_le_five
#print axioms Strips11.M10Girth.depV_two_cycle
#print axioms Strips11.M10Girth.min_cycle_length_is_two
#print axioms Strips11.M10Girth.no_constant_cycle_length_profile_bound
#print axioms Strips11.M10Girth.no_constant_scc_size_profile_bound

end M10Girth
end Strips11
